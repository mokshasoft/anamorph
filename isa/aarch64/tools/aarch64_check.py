#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Check the A64 decoder (AArch64) against llvm-objdump, instruction by
instruction, as text.

    python3 -I isa/aarch64/tools/aarch64_check.py [--cc gcc,clang] [--opt O0,O1,O2,Os]
        [--fp] [--random N] [--seed S] [--lib] [--jobs N] [--out DIR] [-v N] [files.c ...]
    python3 -I isa/aarch64/tools/aarch64_check.py --self-test

What is decoded:
  - the C files (default: the round trip's corpus) compiled by each compiler
    at each level, without SIMD registers but where the source has floats,
    or all with them (--fp);
  - with --lib, the C library (musl), its assembly included, and libgcc;
  - N random words (--random): half of them from the diagrams of the
    integer instructions below, a sixth from those of floating point and
    SIMD, the rest anywhere.
Each code section goes through `anamorph disasm AArch64` and through
llvm-objdump, and every word llvm-objdump shows as code must be in both.
Case, whitespace, llvm's symbols and comments and ours are left out of the
texts; nothing else is.

llvm-objdump is asked three times, for what is in scope: the integer
instructions of ARMv8.0-A; with floating point and SIMD; with everything.
  - An integer instruction has to be decoded, and to the same text. What is
    CONSTRAINED UNPREDICTABLE (by `unpredictable` below, not by what the
    decoder says) may be refused, with the comment `unpredictable`.
  - One of floating point or SIMD may be refused with the comment `not
    decoded yet`. These are counted.
  - One of a later version may be refused. Of a hint both names are right
    (`hint #25`, `paciasp`).
  - What llvm does not know, the decoder must not.
It fails (exit 1) on anything else, and where too little was compared: a
file without code, or random words of a diagram of which hardly any was an
instruction.

--self-test needs no decoder: llvm's own texts are given as the decoder's,
which must pass, and then with one error at a time, which must not.

Needs aarch64-gcc, aarch64-clang and llvm-objdump: `nix develop` has them.
The decoder is the built anamorph (`cabal list-bin`), or $ANAMORPH.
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
CFLAGS = ['-std=gnu11', '-ffreestanding', '-fno-asynchronous-unwind-tables', '-w']
OBJDUMP = ['llvm-objdump', '-d', '--triple=aarch64']
SCOPES = [('integer', '--mattr=+v8a,-fp-armv8,-neon'), ('fp', '--mattr=+v8a'), ('later', '--mattr=+all')]

LLVM = re.compile(r'^\s*([0-9a-f]+):\s+([0-9a-f]{8})\s+(.*?)\s*$')
OURS = re.compile(r'^([0-9a-f]{8,}):\s+00([0-9a-f]{2}) 00([0-9a-f]{2}) 00([0-9a-f]{2}) 00([0-9a-f]{2})\s+(.*?)\s*$')

# The diagrams of the encodings by class (Arm ARM, C4.1), the highest bit
# first; x is any bit. Not every word of one is an instruction.
INTEGER = {
    'pc-relative': 'xxx10000xxxxxxxxxxxxxxxxxxxxxxxx',
    'add/sub constant': 'xxx100010xxxxxxxxxxxxxxxxxxxxxxx',
    'logical constant': 'xxx100100xxxxxxxxxxxxxxxxxxxxxxx',
    'move wide': 'xxx100101xxxxxxxxxxxxxxxxxxxxxxx',
    'bitfield': 'xxx100110xxxxxxxxxxxxxxxxxxxxxxx',
    'extract': 'x00100111x0xxxxxxxxxxxxxxxxxxxxx',
    'conditional branch': '01010100xxxxxxxxxxxxxxxxxxx0xxxx',
    'exception': '11010100xxxxxxxxxxxxxxxxxxx000xx',
    'hint': '11010101000000110010xxxxxxx11111',
    'barrier': '11010101000000110011xxxxxxx11111',
    'system': '1101010100xxxxxxxxxxxxxxxxxxxxxx',
    'branch to register': '1101011000x11111000000xxxxx00000',
    'branch': 'x00101xxxxxxxxxxxxxxxxxxxxxxxxxx',
    'compare and branch': 'x011010xxxxxxxxxxxxxxxxxxxxxxxxx',
    'test and branch': 'x011011xxxxxxxxxxxxxxxxxxxxxxxxx',
    'exclusive': 'xx001000xxxxxxxxxxxxxxxxxxxxxxxx',
    'load literal': 'xx011000xxxxxxxxxxxxxxxxxxxxxxxx',
    'pair': 'xx10100xxxxxxxxxxxxxxxxxxxxxxxxx',
    'unscaled, post, pre': 'xx111000xx0xxxxxxxxxxxxxxxxxxxxx',
    'register offset': 'xx111000xx1xxxxxxxxx10xxxxxxxxxx',
    'unsigned offset': 'xx111001xxxxxxxxxxxxxxxxxxxxxxxx',
    'two sources': 'x0011010110xxxxx00xxxxxxxxxxxxxx',
    'one source': 'x10110101100000000000xxxxxxxxxxx',
    'logical': 'xxx01010xxxxxxxxxxxxxxxxxxxxxxxx',
    'add/sub shifted': 'xxx01011xx0xxxxxxxxxxxxxxxxxxxxx',
    'add/sub extended': 'xxx01011001xxxxxxxxxxxxxxxxxxxxx',
    'with carry': 'xxx11010000xxxxx000000xxxxxxxxxx',
    'conditional compare': 'xx111010010xxxxxxxxxx0xxxxx0xxxx',
    'conditional select': 'xx011010100xxxxxxxxx0xxxxxxxxxxx',
    'three sources': 'x0011011xxxxxxxxxxxxxxxxxxxxxxxx',
}
FP = {
    'load literal': 'xx011100xxxxxxxxxxxxxxxxxxxxxxxx',
    'pair': 'xx10110xxxxxxxxxxxxxxxxxxxxxxxxx',
    'single': 'xx11110xxxxxxxxxxxxxxxxxxxxxxxxx',
    'multiple': '0x0011000x000000xxxxxxxxxxxxxxxx',
    'one structure': '0x0011010xx00000xxxxxxxxxxxxxxxx',
    'scalar': '000111100x1xxxxxxxxxxxxxxxxxxxxx',
    'integer': 'x00111100x1xxxxx000000xxxxxxxxxx',
    'fixed point': 'x00111100x0xxxxxxxxxxxxxxxxxxxxx',
    'three sources': '000111110xxxxxxxxxxxxxxxxxxxxxxx',
    'three same': '0xx01110xx1xxxxxxxxxx1xxxxxxxxxx',
    'three different': '0xx01110xx1xxxxxxxxx00xxxxxxxxxx',
    'two': '0xx01110xx10000xxxxx10xxxxxxxxxx',
    'across': '0xx01110xx11000xxxxx10xxxxxxxxxx',
    'copy': '0xx01110000xxxxx0xxxx1xxxxxxxxxx',
    'constant, shift': '0xx011110xxxxxxxxxxxx1xxxxxxxxxx',
    'element': '0xx01111xxxxxxxxxxxxx0xxxxxxxxxx',
    'permute': '0x001110xx0xxxxx0xxx10xxxxxxxxxx',
    'scalar SIMD': '01x1111xxxxxxxxxxxxxxxxxxxxxxxxx',
}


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
    text = text.split('//')[0]                # llvm's comments
    text = re.sub(r'\s*<[^>]*>', '', text)    # llvm's symbols
    return ' '.join(text.replace(',', ', ').split()).replace(' ,', ',').lower()


def unpredictable(w):
    """CONSTRAINED UNPREDICTABLE, of the loads and stores: a base written
    back that is loaded or stored, a register loaded twice, a status that is
    another register too; and fields that should be ones and are not."""
    t, n, t2, s = w & 31, w >> 5 & 31, w >> 10 & 31, w >> 16 & 31
    vector = w >> 26 & 1
    if w >> 27 & 7 == 5 and w >> 25 & 1 == 0:                    # pairs
        back = w >> 23 & 1
        return bool(w >> 22 & 1 and t == t2 or back and not vector and n != 31 and n in (t, t2))
    if w >> 27 & 7 == 7 and w >> 24 & 3 == 0 and not w >> 21 & 1 and w >> 10 & 1:    # post, pre
        return not vector and n != 31 and n == t
    if w >> 24 & 0x3F == 8:                                      # exclusives, ordered
        load, ordered, two = w >> 22 & 1, w >> 23 & 1, w >> 21 & 1
        if ordered:
            return s != 31 or t2 != 31
        if load:
            return s != 31 or (t == t2 if two else t2 != 31)
        return s == t or two and s == t2 or s == n != 31 or not two and t2 != 31
    if w >> 24 & 0x7F == 0x1B and w >> 21 & 3 == 2:              # smulh, umulh
        return t2 != 31
    return False


def code_sections(obj):
    """The executable sections of a 64-bit little-endian ELF object: name ->
    bytes."""
    with open(obj, 'rb') as f:
        elf = f.read()
    shoff, = struct.unpack_from('<Q', elf, 0x28)
    shentsize, shnum, shstrndx = struct.unpack_from('<HHH', elf, 0x3A)
    if shnum == 0 or shstrndx == 0xFFFF:    # more than 65280 sections
        _, _, _, _, _, shnum, shstrndx = struct.unpack_from('<IIQQQQI', elf, shoff)
    hdrs = [struct.unpack_from('<IIQQQQIIQQ', elf, shoff + i * shentsize) for i in range(shnum)]
    strtab = hdrs[shstrndx][4]
    def name(off):
        return elf[strtab + off:elf.index(b'\0', strtab + off)].decode()
    # (type 1: PROGBITS; flag 4: executable)
    return {name(h[0]): elf[h[4]:h[4] + h[5]] for h in hdrs if h[1] == 1 and h[2] & 4 and h[5] > 0}


def llvm_listing(obj):
    """Section -> address -> (word, the text in each scope), for what llvm
    shows as instructions (not data)."""
    out = collections.defaultdict(dict)
    for scope, attr in SCOPES:
        sec = None
        for ln in sh([*OBJDUMP, attr, obj]).splitlines():
            if ln.startswith('Disassembly of section '):
                sec = ln[len('Disassembly of section '):].rstrip(':')
                continue
            m = LLVM.match(ln)
            if m and not m.group(3).startswith('.'):
                out[sec].setdefault(int(m.group(1), 16), (int(m.group(2), 16), {}))[1][scope] = norm(m.group(3))
    return out


def our_listing(exe, data, tmp):
    """Address -> (word, text, comment)."""
    b = os.path.join(tmp, 'sec.bin')
    with open(b, 'wb') as f:
        f.write(data)
    out = {}
    for ln in sh([exe, 'disasm', 'AArch64', b, '--base', '0']).splitlines():
        m = OURS.match(ln)
        if m:
            text, _, note = m.group(6).partition(' ; ')
            out[int(m.group(1), 16)] = (int(m.group(5) + m.group(4) + m.group(3) + m.group(2), 16), norm(text), note.strip())
    return out


class Tally:
    def __init__(self):
        self.same = collections.Counter()                 # by scope
        self.differ = collections.defaultdict(list)       # (llvm mnemonic, ours) -> examples
        self.only_llvm = collections.defaultdict(list)    # llvm decodes, we do not
        self.only_ours = collections.defaultdict(list)    # we decode, llvm does not
        self.missing = collections.defaultdict(list)      # not in our listing at all
        self.allowed = collections.Counter()              # refused, and may be
        self.judged = collections.Counter()               # by where: integer words, the same
        self.few = []

    def add(self, where, llvm, ours):
        for a, (w, texts) in sorted(llvm.items()):
            scope = next((s for s, _ in SCOPES if texts[s] != '<unknown>'), 'none')
            lt = texts.get(scope, '<unknown>')
            word, ot, note = ours.get(a, (None, '', ''))
            example = (where, a, w, lt, ot + (f' ; {note}' if note else ''))
            mn = lt.split(' ')[0]
            if word != w:
                self.missing[mn].append(example)
            elif ot.startswith('.'):
                if scope == 'none' or mn == 'udf':
                    self.same['neither'] += 1
                elif scope == 'later':
                    self.allowed['of a later version'] += 1
                elif scope == 'fp' and note == 'not decoded yet':
                    self.allowed['floating point or SIMD, not decoded yet'] += 1
                elif note == 'unpredictable' and unpredictable(w):
                    self.allowed['UNPREDICTABLE'] += 1
                else:
                    self.only_llvm[mn].append(example)
            elif scope == 'none':
                self.only_ours[ot.split(' ')[0]].append(example)
            elif ot in texts.values():
                self.same[scope] += 1
                if scope == 'integer':
                    self.judged[where] += 1
            else:
                self.differ[mn, ot.split(' ')[0]].append(example)

    def merge(self, o):
        self.same += o.same
        self.allowed += o.allowed
        self.judged += o.judged
        self.few += o.few
        for mine, theirs in zip(self.lists(), o.lists()):
            for k, v in theirs.items():
                mine[k].extend(v)

    def lists(self):
        return self.differ, self.only_llvm, self.only_ours, self.missing

    def bad(self):
        return sum(len(v) for d in self.lists() for v in d.values()) + len(self.few)

    def report(self, name, nex):
        n = [sum(map(len, d.values())) for d in self.lists()]
        total = sum(self.same.values()) + sum(self.allowed.values()) + sum(n)
        print(f'{name}: {total} words; the same: ' + (', '.join(f'{v} {k}' for k, v in self.same.items()) or 'none')
              + f'; {n[0]} differ, {n[1]} only llvm decodes, {n[2]} only we decode, {n[3]} not in our listing; '
              + 'refused, as they may be: ' + (', '.join(f'{v} {k}' for k, v in self.allowed.items()) or 'none'))
        for why in self.few[:10]:
            print(f'  too little compared: {why}')
        for title, d in zip(('differ (llvm -> ours)', 'only llvm decodes', 'only we decode', 'not in our listing'), self.lists()):
            if d:
                print(f'  {title}:')
            for k, v in sorted(d.items(), key=lambda kv: -len(kv[1])):
                print(f'    {len(v):6d}  {k if isinstance(k, str) else " -> ".join(k)}')
                for where, a, w, lt, ot in v[:nex]:
                    print(f'              {w:08x}  llvm: {lt:<40} ours: {ot}   ({where} {a:x})')


def check_object(exe, obj, where):
    t = Tally()
    llvm = llvm_listing(obj)
    n = 0
    with tempfile.TemporaryDirectory() as tmp:
        for sec, data in code_sections(obj).items():
            if llvm.get(sec):
                n += len(llvm[sec])
                t.add(f'{where}:{sec}', llvm[sec], our_listing(exe, data, tmp))
    if n == 0:
        t.few.append(f'{where} has no code')
    return t


def compile_one(exe, src, cc, opt, fp, out):
    obj = os.path.join(out, f'{os.path.basename(src)[:-2]}.{cc}.{opt}.o')
    # (without those registers GCC refuses a program that has floats)
    with open(src) as f:
        fp = fp or re.search(r'\b(float|double)\b', f.read())
    sh([f'aarch64-{cc}', f'-{opt}', *CFLAGS, *([] if fp else ['-mgeneral-regs-only']), '-c', src, '-o', obj])
    return check_object(exe, obj, os.path.basename(obj))


def fill(diagram, rnd):
    return int(''.join(rnd.choice('01') if c == 'x' else c for c in diagram), 2)


def random_words(n, seed):
    """(where it is from, word)"""
    rnd = random.Random(seed)
    classes = [(f'integer: {k}', d) for k, d in INTEGER.items()], [(f'fp: {k}', d) for k, d in FP.items()]
    for ds in classes:
        for k, d in ds:
            assert len(d) == 32, k
    ws = []
    for i in range(n):
        ds = classes[0] if i % 2 else classes[1] if i % 6 == 0 else [('anywhere', 'x' * 32)]
        k, d = ds[i // 12 % len(ds)] if len(ds) > 1 else ds[0]
        ws.append((k, fill(d, rnd)))
    return ws


def assemble(ws, out, name):
    s = os.path.join(out, name + '.s')
    with open(s, 'w') as f:
        f.write('.text\n' + ''.join(f'.inst 0x{w:08x}\n' for w in ws))
    o = s[:-2] + '.o'
    sh(['aarch64-gcc', '-c', s, '-o', o])
    return o


def check_words(ws, out, name, ours):
    """Words, compared with a listing of them: bytes, llvm's -> ours."""
    obj = assemble([w for _, w in ws], out, name)
    data, llvm = code_sections(obj)['.text'], llvm_listing(obj)['.text']
    assert len(llvm) == len(ws), 'llvm-objdump left words out'
    listing = ours(data, llvm)
    t = Tally()
    for k in {k for k, _ in ws}:
        t.add(k, {a: v for a, v in llvm.items() if ws[a // 4][0] == k}, listing)
    return t


def enough(t, ws):
    """Of each integer diagram, a twentieth of its words were instructions,
    and the same."""
    for k, n in collections.Counter(k for k, _ in ws if k.startswith('integer')).items():
        if t.judged[k] < max(1, n // 20):
            t.few.append(f'{k}: {t.judged[k]} of {n} words')
    if not ws:
        t.few.append('no random words')


def check_random(exe, n, seed, out, jobs):
    ws = random_words(n, seed)
    chunk = 8192
    def ours(data, _):
        with tempfile.TemporaryDirectory() as tmp:
            return our_listing(exe, data, tmp)
    t = Tally()
    with concurrent.futures.ThreadPoolExecutor(jobs) as ex:
        for r in ex.map(lambda i: check_words(ws[i:i + chunk], out, f'random{i}', ours), range(0, n, chunk)):
            t.merge(r)
    enough(t, ws)
    return t


def libraries(out):
    """The C library and libgcc, each as one object."""
    for name in ('libc.a', 'libgcc.a'):
        p = sh(['aarch64-gcc', f'-print-file-name={name}']).strip()
        if not os.path.isabs(p):
            raise RuntimeError(f'{name} not found')
        o = os.path.join(out, name + '.o')
        sh(['aarch64-gcc', '-r', '-nostdlib', '-Wl,--whole-archive', p, '-o', o])
        yield name, o


def self_test(out):
    """llvm's listing as ours: right, and with an error."""
    ws = random_words(12000, 7)
    def listing(change):
        def ours(_, llvm):
            o = {}
            for a, (w, ts) in llvm.items():
                known = next((ts[s] for s, _ in SCOPES if ts[s] != '<unknown>'), None)
                o[a] = (w, known, '') if known else (w, f'.word 0x{w:08x}', '')
            change(o, llvm)
            return o
        return ours
    def first(o, llvm, which):
        return next(a for a in sorted(o) if which(*o[a], llvm[a][1]))
    integer = lambda w, text, note, ts: ts['integer'] != '<unknown>' and not text.startswith('udf') and not unpredictable(w)
    fp = lambda w, text, note, ts: ts['integer'] == '<unknown>' != ts['fp']
    none = lambda w, text, note, ts: set(ts.values()) == {'<unknown>'}
    def put(which, f):
        def change(o, llvm):
            a = first(o, llvm, which)
            new = f(*o[a])
            if new is None:
                del o[a]
            else:
                o[a] = new
        return change
    def every(f):
        return lambda o, llvm: o.update({a: f(*v) for a, v in o.items()})
    good = [
        ('as it is', lambda o, llvm: None),
        ('one of floating point, not decoded yet', put(fp, lambda w, t, n: (w, '.word', 'not decoded yet'))),
    ]
    planted = [
        ('another register', put(lambda w, t, n, ts: integer(w, t, n, ts) and 'x1' in t, lambda w, t, n: (w, t.replace('x1', 'x2', 1), n))),
        ('another mnemonic', put(integer, lambda w, t, n: (w, 'x' + t, n))),
        ('not decoded', put(integer, lambda w, t, n: (w, '.word', ''))),
        ('not decoded yet, of the integer ones', put(integer, lambda w, t, n: (w, '.word', 'not decoded yet'))),
        ('called unpredictable, and it is not', put(integer, lambda w, t, n: (w, '.word', 'unpredictable'))),
        ('of floating point, refused without a word', put(fp, lambda w, t, n: (w, '.word', ''))),
        ('decoded, and there is no such instruction', put(none, lambda w, t, n: (w, 'nop', ''))),
        ('not in the listing', put(integer, lambda w, t, n: None)),
        ('another word', put(integer, lambda w, t, n: (w ^ 1, t, n))),
        ('a decoder that knows nothing', every(lambda w, t, n: (w, '.word', 'not decoded yet'))),
        ('no listing', lambda o, llvm: o.clear()),
    ]
    bad = 0
    for name, change, ok in [(*g, True) for g in good] + [(*p, False) for p in planted]:
        t = check_words(ws, out, 'self', listing(change))
        enough(t, ws)
        right = (t.bad() == 0) == ok
        bad += not right
        print(f'{"ok" if right else "FAILED"}: {name}: {t.bad()} found' + (f', {sum(t.same.values())} the same' if ok else ''))
        if ok and not right:
            t.report(name, 3)
    return bad


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('files', nargs='*')
    ap.add_argument('--cc', default='gcc,clang', help='gcc, clang, both, or none (--cc=)')
    ap.add_argument('--opt', default='O0,O1,O2,Os')
    ap.add_argument('--fp', action='store_true', help='compile with floating point and SIMD registers')
    ap.add_argument('--random', type=int, default=0)
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--lib', action='store_true')
    ap.add_argument('--jobs', type=int, default=2)
    ap.add_argument('--out')
    ap.add_argument('-v', type=int, default=3, help='examples per group')
    ap.add_argument('--self-test', action='store_true')
    a = ap.parse_args()
    out = a.out or tempfile.mkdtemp(prefix='a64_')
    os.makedirs(out, exist_ok=True)
    bad, ran = 0, 0
    try:
        if a.self_test:
            bad += self_test(out)
            print('aarch64 check, itself: ' + ('ok' if bad == 0 else f'{bad} FAILED'))
            sys.exit(1 if bad else 0)
        exe = anamorph()
        files = a.files if a.files else sorted(glob.glob(os.path.join(ROOT, 'roundtrip', 'corpus', '*.c')))
        jobs = [(f, cc, opt) for f in files for cc in a.cc.split(',') if cc for opt in a.opt.split(',') if opt]
        if jobs:
            t = Tally()
            with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex:
                for r in ex.map(lambda j: compile_one(exe, *j, a.fp, out), jobs):
                    t.merge(r)
            t.report(f'compiled ({len(jobs)} objects)', a.v)
            bad, ran = bad + t.bad(), ran + 1
        if a.lib:
            for name, obj in libraries(out):
                t = check_object(exe, obj, name)
                t.report(name, a.v)
                bad, ran = bad + t.bad(), ran + 1
        if a.random:
            t = check_random(exe, a.random, a.seed, out, a.jobs)
            t.report(f'random (seed {a.seed})', a.v)
            bad, ran = bad + t.bad(), ran + 1
    finally:
        if not a.out:
            shutil.rmtree(out, ignore_errors=True)
    if not ran:
        print('nothing was compared')
    print('aarch64 check: ' + ('ok' if bad == 0 and ran else f'{bad} FAILED'))
    sys.exit(0 if bad == 0 and ran else 1)


if __name__ == '__main__':
    main()
