#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Check the A32 decoder (ARMv7A) against llvm-objdump, instruction by
instruction, as text.

    python3 -I isa/armv7a/tools/a32_check.py [--cc gcc,clang] [--opt O0,O1,O2,Os]
        [--random N] [--seed S] [--lib] [--jobs N] [--out DIR] [-v] [files.c ...]

What is decoded:
  - the C files (default: the round trip's corpus) compiled for A32
    (-marm, ARMv7-A, soft float) by each compiler at each level;
  - with --lib, every object of the C library, libm and libgcc of the
    compiler's multilibs in ARM state (hand-written assembly among them);
  - N random words (--random), half of them anywhere, half in the
    conditional space without the coprocessors (where nearly everything is
    an instruction).
Each code section goes through `anamorph disasm ARMv7A` and through
llvm-objdump; the two texts are compared at every address llvm-objdump
shows as an ARM instruction (not data, not Thumb). Whitespace, llvm's
symbols and comments, and our literal comments are left out; nothing else
is.

It fails (exit 1) when a text differs, or when one side decodes a word
that the other does not, except for the words the decoder says are
UNPREDICTABLE (bits an encoding fixes that do not hold, and the like:
llvm takes many of them, and prints some wrong) or not decoded yet (VFP
and Advanced SIMD); these are counted apart (--unpredictable lists them).

Needs arm-none-eabi-gcc, arm-clang ($ARM_CLANG) and llvm-objdump: `nix
develop` has them. The decoder is the built anamorph (`cabal list-bin`), or
$ANAMORPH.
"""
import argparse
import collections
import concurrent.futures
import glob
import os
import random
import re
import shutil
import struct
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
GCC = ['arm-none-eabi-gcc', '-marm', '-march=armv7-a', '-mfloat-abi=soft']
CLANG = [os.environ.get('ARM_CLANG', 'clang'), '--target=armv7a-none-eabi', '-marm', '-mfloat-abi=soft']
CFLAGS = ['-std=gnu11', '-ffreestanding', '-fno-asynchronous-unwind-tables', '-w']
# what ARMv7-A may have besides the base: llvm decodes these only when told
OBJDUMP = ['llvm-objdump', '-d', '--triple=armv7a-none-eabi',
           '--mattr=+virtualization,+mp,+trustzone,+hwdiv-arm,+vfp3,+neon']

LLVM = re.compile(r'^\s*([0-9a-f]+):\s+([0-9a-f]{8})\s+(.*?)\s*$')
OURS = re.compile(r'^([0-9a-f]{8}):\s+([0-9a-f]{4}) ([0-9a-f]{4})\s+(.*?)\s*$')


def sh(cmd, **kw):
    r = subprocess.run(cmd, capture_output=True, text=True, **kw)
    if r.returncode != 0:
        raise RuntimeError(f'{" ".join(cmd)}: {r.stderr.strip()[:2000]}')
    return r.stdout


def anamorph():
    if os.environ.get('ANAMORPH'):
        return os.environ['ANAMORPH']
    return sh(['cabal', 'list-bin', '--offline', 'exe:anamorph'], cwd=ROOT).strip().splitlines()[-1]


def norm(text):
    if text.startswith('<unknown>'):
        return '<unknown>'
    text = text.split('@')[0]                 # llvm's comments
    text = re.sub(r'\s*<[^>]*>', '', text)    # llvm's symbols
    return ' '.join(text.replace(',', ', ').split()).replace(' ,', ',')


def code_sections(obj):
    """The executable sections of a 32-bit little-endian ELF object: name ->
    bytes."""
    with open(obj, 'rb') as f:
        elf = f.read()
    shoff, = struct.unpack_from('<I', elf, 0x20)
    shentsize, shnum, shstrndx = struct.unpack_from('<HHH', elf, 0x2E)
    hdrs = [struct.unpack_from('<IIIIIIIIII', elf, shoff + i * shentsize) for i in range(shnum)]
    strtab = hdrs[shstrndx][4]
    def name(off):
        return elf[strtab + off:elf.index(b'\0', strtab + off)].decode()
    # (type 1: PROGBITS; flag 4: executable)
    return {name(h[0]): elf[h[4]:h[4] + h[5]] for h in hdrs if h[1] == 1 and h[2] & 4 and h[5] > 0}


def llvm_listing(obj):
    """Section -> address -> (word, text), for what llvm shows as ARM
    instructions (not data, not Thumb)."""
    out, sec = collections.defaultdict(dict), None
    for ln in sh([*OBJDUMP, obj]).splitlines():
        if ln.startswith('Disassembly of section '):
            sec = ln[len('Disassembly of section '):].rstrip(':')
            continue
        m = LLVM.match(ln)
        if m and not m.group(3).startswith('.'):
            out[sec][int(m.group(1), 16)] = (m.group(2), norm(m.group(3)))
    return out


def our_listing(exe, data, tmp):
    b = os.path.join(tmp, 'sec.bin')
    with open(b, 'wb') as f:
        f.write(data)
    out = {}
    for ln in sh([exe, 'disasm', 'ARMv7A', b, '--base', '0']).splitlines():
        m = OURS.match(ln)
        if m:
            text, _, note = m.group(4).partition(' ; ')
            out[int(m.group(1), 16)] = (m.group(2) + m.group(3), norm(text), note)
    return out


def llvm_quirk(word):
    """Words llvm decodes that the decoder leaves as undefined, knowingly:
    LDC2 and STC2 on the coprocessors of VFP (10 and 11), which llvm
    refuses too, except unindexed."""
    w = int(word, 16)
    return w >> 25 == 0x7E and (w >> 9) & 7 == 5 and (w >> 21) & 0x9 == 0


class Tally:
    def __init__(self):
        self.same = 0
        self.differ = collections.defaultdict(list)       # (llvm mnemonic, ours) -> examples
        self.only_llvm = collections.defaultdict(list)    # llvm decodes, we do not
        self.only_ours = collections.defaultdict(list)    # we decode, llvm does not
        self.scope = 0                                    # VFP/SIMD, not decoded yet
        self.unpred = collections.defaultdict(list)       # llvm decodes what is UNPREDICTABLE

    def add(self, where, llvm, ours):
        for a in sorted(set(llvm) & set(ours)):
            (w, lt), (_, ot, note) = llvm[a], ours[a]
            unknown_l, unknown_o = lt == '<unknown>', ot.startswith('.word')
            if unknown_l and unknown_o:
                self.same += 1
            elif unknown_o:
                if note == 'not decoded yet':
                    self.scope += 1
                elif note == 'unpredictable' or llvm_quirk(w):
                    self.unpred[lt.split(' ')[0]].append((where, a, w, lt, ot))
                else:
                    self.only_llvm[lt.split(' ')[0]].append((where, a, w, lt, ot))
            elif unknown_l:
                self.only_ours[ot.split(' ')[0]].append((where, a, w, lt, ot))
            elif lt == ot:
                self.same += 1
            else:
                self.differ[(lt.split(' ')[0], ot.split(' ')[0])].append((where, a, w, lt, ot))

    def merge(self, o):
        self.same += o.same
        self.scope += o.scope
        for mine, theirs in ((self.differ, o.differ), (self.only_llvm, o.only_llvm), (self.only_ours, o.only_ours),
                             (self.unpred, o.unpred)):
            for k, v in theirs.items():
                mine[k].extend(v)

    def bad(self):
        return sum(len(v) for d in (self.differ, self.only_llvm, self.only_ours) for v in d.values())

    def report(self, name, nex, unpred):
        nu = sum(map(len, self.unpred.values()))
        total = self.same + self.bad() + self.scope + nu
        print(f'{name}: {total} words, {self.same} the same, {self.bad()} not '
              f'({sum(map(len, self.differ.values()))} differ, '
              f'{sum(map(len, self.only_llvm.values()))} only llvm decodes, '
              f'{sum(map(len, self.only_ours.values()))} only we decode); '
              f'{nu} UNPREDICTABLE that llvm decodes, {self.scope} VFP/SIMD not decoded yet')
        for title, d in (('differ (llvm -> ours)', self.differ), ('only llvm decodes', self.only_llvm),
                         ('only we decode', self.only_ours)) + ((('UNPREDICTABLE, llvm decodes', self.unpred),) if unpred else ()):
            if d:
                print(f'  {title}:')
            for k, v in sorted(d.items(), key=lambda kv: -len(kv[1])):
                print(f'    {len(v):6d}  {k if isinstance(k, str) else " -> ".join(k)}')
                for where, a, w, lt, ot in v[:nex]:
                    print(f'              {w}  llvm: {lt:<40} ours: {ot}   ({where} {a:x})')


def check_object(exe, obj, where):
    t = Tally()
    llvm = llvm_listing(obj)
    with tempfile.TemporaryDirectory() as tmp:
        for sec, data in code_sections(obj).items():
            if llvm.get(sec):
                t.add(f'{where}:{sec}', llvm[sec], our_listing(exe, data, tmp))
    return t


def compile_one(exe, src, cc, opt, out):
    obj = os.path.join(out, f'{os.path.basename(src)[:-2]}.{cc}.{opt}.o')
    sh([*{'gcc': GCC, 'clang': CLANG}[cc], f'-{opt}', *CFLAGS, '-c', src, '-o', obj])
    return check_object(exe, obj, os.path.basename(obj))


def random_words(n, seed):
    rnd = random.Random(seed)
    ws = []
    for i in range(n):
        w = rnd.getrandbits(32)
        if i % 2:      # conditional, not a coprocessor instruction
            w = (w & 0x0FFFFFFF) | (rnd.randrange(15) << 28)
            if (w >> 26) & 3 == 3:
                w ^= 1 << 27
        ws.append(w)
    return ws


def check_random(exe, n, seed, out, jobs):
    ws = random_words(n, seed)
    chunk = 4096
    def one(i):
        s = os.path.join(out, f'random{i}.s')
        with open(s, 'w') as f:
            f.write('.syntax unified\n.arm\n.text\n' + ''.join(f'.inst 0x{w:08x}\n' for w in ws[i:i + chunk]))
        o = s[:-2] + '.o'
        sh(['arm-none-eabi-as', '-march=armv7-a', s, '-o', o])
        return check_object(exe, o, f'random{i}')
    t = Tally()
    with concurrent.futures.ThreadPoolExecutor(jobs) as ex:
        for r in ex.map(one, range(0, n, chunk)):
            t.merge(r)
    return t


def libraries():
    """The C library, its maths and libgcc, of the multilibs in ARM state
    (the one for ARMv7-A is Thumb): ARMv4T, and ARMv5TE with VFP."""
    out = []
    for flags in ([], ['-marm', '-march=armv5te+fp', '-mfloat-abi=softfp']):
        for name in ('libc.a', 'libm.a', 'libgcc.a'):
            p = sh(['arm-none-eabi-gcc', *flags, f'-print-file-name={name}']).strip()
            if os.path.isabs(p):
                out.append(p)
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('files', nargs='*')
    ap.add_argument('--cc', default='gcc,clang', help='gcc, clang, both, or none (--cc=)')
    ap.add_argument('--opt', default='O0,O1,O2,Os')
    ap.add_argument('--random', type=int, default=0)
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--lib', action='store_true')
    ap.add_argument('--jobs', type=int, default=2)
    ap.add_argument('--out')
    ap.add_argument('-v', type=int, default=3, help='examples per group')
    ap.add_argument('--unpredictable', action='store_true', help='list the UNPREDICTABLE words llvm decodes')
    a = ap.parse_args()
    exe = anamorph()
    out = a.out or tempfile.mkdtemp(prefix='a32_')
    os.makedirs(out, exist_ok=True)
    files = a.files if a.files else sorted(glob.glob(os.path.join(ROOT, 'roundtrip', 'corpus', '*.c')))
    bad = 0
    try:
        jobs = [(f, cc, opt) for f in files for cc in a.cc.split(',') if cc for opt in a.opt.split(',') if opt]
        if jobs:
            t = Tally()
            with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex:
                for r in ex.map(lambda j: compile_one(exe, *j, out), jobs):
                    t.merge(r)
            t.report(f'compiled ({len(jobs)} objects)', a.v, a.unpredictable)
            bad += t.bad()
        if a.lib:
            t = Tally()
            for lib in libraries():
                d = os.path.join(out, lib.replace('/', '_'))
                os.makedirs(d, exist_ok=True)
                sh(['arm-none-eabi-ar', 'x', lib], cwd=d)
                objs = sorted(glob.glob(os.path.join(d, '*.o')))
                with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex:
                    for r in ex.map(lambda o: check_object(exe, o, os.path.basename(lib) + ':' + os.path.basename(o)), objs):
                        t.merge(r)
            t.report('libraries', a.v, a.unpredictable)
            bad += t.bad()
        if a.random:
            t = check_random(exe, a.random, a.seed, out, a.jobs)
            t.report(f'random (seed {a.seed})', a.v, a.unpredictable)
            bad += t.bad()
    finally:
        if not a.out:
            shutil.rmtree(out, ignore_errors=True)
    print('a32 check: ' + ('ok' if bad == 0 else f'{bad} FAILED'))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
