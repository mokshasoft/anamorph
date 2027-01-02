#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Check the RISC-V decoder against llvm-objdump, instruction by instruction:
text and length, RV32 and RV64.

    python3 -I isa/riscv/tools/riscv_check.py [--width 32,64] [--halves] [--random N]
        [--corpus] [--lib] [--cc gcc,clang] [--opt O0,O1,O2,Os] [--seed S] [--jobs N]
        [--out DIR] [-v N] [files.c ...]
    python3 -I isa/riscv/tools/riscv_check.py --self-test

What is decoded (with none of the options: all four, 200000 random words):
  --halves    every 16-bit word that is an instruction of its own (the two low
              bits not both set: 49152);
  --random N  32-bit words: three of four a row of isa/riscv/test/encodings.txt
              with random fields, one with one of its fixed bits changed or
              any word at all;
  --corpus    the C files (default: the round trip's corpus) compiled by each
              compiler at each level, for IMAC and for IMAFDC;
  --lib       every object of the C library, libm and libgcc.
Each goes through `anamorph disasm` and through `llvm-objdump -d -M no-aliases`.
Whitespace, llvm's symbols and our comments are left out; nothing else is.

It fails when a text or a length differs; when one side decodes a word that the
other does not; when an instruction llvm shows is not where one of ours starts;
and when too little was compared: of the random words each row at least 20
times, of the others a fixed share. Counted apart, and no failure:
  - what llvm decodes only with more extensions than IMAC, Zicsr, Zifencei and
    the privileged instructions (floats, bit manipulation), while we do not. If
    we do, the text must be llvm's;
  - the same of instructions llvm has always on that are not in the two volumes'
    base (OTHER below);
  - the reserved forms of fence and fence.i, which the manual wants executed as
    the plain ones and llvm does not know;
  - 0x0000, which llvm calls c.unimp and the manual an illegal instruction.

--self-test plants errors in llvm's own listing and sees that each is counted;
it needs no decoder.

Needs riscv32- and riscv64- gcc and clang, llvm-mc and llvm-objdump: `nix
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
TABLE = os.path.join(ROOT, 'isa', 'riscv', 'test', 'encodings.txt')
INTEGER = '+m,+a,+c,+zicsr,+zifencei'
# (what an object says of itself is added to what is asked for: taken away again)
BASE = INTEGER + ',-zcf,-zcd,-d,-f,-zba,-zbb,-zbs,-zicond,-zcb'
MORE = INTEGER + ',+f,+d,+zba,+zbb,+zbs,+zicond,+zcb'
MARCH = {32: (('rv32imac_zicsr_zifencei', 'ilp32'), ('rv32gc', 'ilp32d')),
         64: (('rv64imac_zicsr_zifencei', 'lp64'), ('rv64gc', 'lp64d'))}
CFLAGS = ['-std=gnu11', '-ffreestanding', '-fno-asynchronous-unwind-tables', '-w']
# debug mode, the hypervisor, and supervisor extensions of their own
OTHER = re.compile(r'^(dret|mnret|sctrclr|hfence\.|hlv|hsv|hinval\.|sinval\.|sfence\.(w|inval)|wrs\.|pause|cbo\.|prefetch\.)')

LLVM = re.compile(r'^\s*([0-9a-f]+):\s+((?:[0-9a-f]{2})+)\s+(.*?)\s*$')
OURS = re.compile(r'^([0-9a-f]{8,}):\s+((?:[0-9a-f]{4} )*[0-9a-f]{4})\s+(.*?)\s*$')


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
        return None
    text = re.sub(r'\s*<[^>]*>', '', text.split('#')[0])      # llvm's symbols and comments
    text = ' '.join(text.replace(',', ', ').split())
    # (a compressed shift by 0, a hint, has RV128's name in llvm)
    return re.sub(r'^(c\.s(?:ll|rl|ra)i)64 (\w+)$', r'\1 \2, 0x0', text)


def mnemonic(text):
    """The name in the table: an atomic's without its ordering."""
    return re.sub(r'\.(aq|rl|aqrl)$', '', text.split(' ')[0])


# ---------------------------------------------------------------------------
# The two listings: address -> (length, text); the text None: not decoded

def parse_llvm(text):
    """Of each file, in order: section -> listing. Data (.word) is left out."""
    files, sec = [], None
    for ln in text.splitlines():
        if ':\tfile format ' in ln:
            files.append(collections.defaultdict(dict))
            continue
        if ln.startswith('Disassembly of section '):
            sec = ln[len('Disassembly of section '):].rstrip(':')
            continue
        m = LLVM.match(ln)
        if m and not m.group(3).startswith('.'):
            files[-1][sec][int(m.group(1), 16)] = (len(m.group(2)) // 2, norm(m.group(3)))
    return files


def parse_ours(text):
    out = {}
    for ln in text.splitlines():
        m = OURS.match(ln)
        if m:
            t = m.group(3).partition(' ; ')[0]
            out[int(m.group(1), 16)] = (len(m.group(2).split()), None if t.startswith('.') else norm(t))
    return out


def llvm_listings(objs):
    """Of each object: with the extensions we are to decode, and with more."""
    both = [parse_llvm(sh(['llvm-objdump', '-d', '-M', 'no-aliases', f'--mattr={a}', *objs])) for a in (BASE, MORE)]
    if [len(b) for b in both] != [len(objs)] * 2:
        raise RuntimeError(f'llvm-objdump: {len(both[0])} listings of {len(objs)} files')
    return list(zip(*both))


def our_listing(exe, width, data, tmp):
    b = os.path.join(tmp, 'sec.bin')
    with open(b, 'wb') as f:
        f.write(data)
    return parse_ours(sh([exe, 'disasm', f'RV{width}', b, '--base', '0']))


def code_places(elf, obj):
    """The executable sections of a little-endian ELF object: name -> (offset,
    size)."""
    wide = elf[4] == 2
    shoff, = struct.unpack_from('<Q' if wide else '<I', elf, 0x28 if wide else 0x20)
    shentsize, shnum, shstrndx = struct.unpack_from('<HHH', elf, 0x3A if wide else 0x2E)
    form = '<IIQQQQ' if wide else '<IIIIII'         # name, type, flags, address, offset, size
    hdrs = [struct.unpack_from(form, elf, shoff + i * shentsize) for i in range(shnum)]
    strtab = hdrs[shstrndx][4]
    def name(off):
        return elf[strtab + off:elf.index(b'\0', strtab + off)].decode()
    out = {}
    for h in hdrs:
        if h[1] == 1 and h[2] & 4 and h[5] > 0:     # PROGBITS, executable
            if name(h[0]) in out:
                raise RuntimeError(f'{obj}: two sections {name(h[0])}')
            out[name(h[0])] = (h[4], h[5])
    return out


def code_sections(obj):
    """The same: name -> bytes."""
    with open(obj, 'rb') as f:
        elf = f.read()
    return {name: elf[at:at + n] for name, (at, n) in code_places(elf, obj).items()}


# ---------------------------------------------------------------------------
# Comparing

def reserved(w):
    """fence with rd, rs1 or a mode that means nothing; fence.i with fields set."""
    if w & 0x7F != 0x0F:
        return False
    f3 = (w >> 12) & 7
    return f3 == 1 or (f3 == 0 and (w & 0x000F8F80 != 0 or w >> 28 != 0))


class Tally:
    def __init__(self):
        self.same = collections.Counter()                 # mnemonic -> words
        self.neither = 0                                  # neither decodes it
        self.apart = collections.Counter()                # why -> words
        self.bad = collections.defaultdict(list)          # (kind, llvm mnemonic, ours) -> examples

    def add(self, where, data, base, more, ours, at=None):
        """Compare at the addresses given (default: each llvm shows)."""
        for a in sorted(more if at is None else at):
            if a not in more:                             # (bytes of an encoding of 80 bits and more)
                self.apart['no instruction of llvm starts there'] += 1
                continue
            n, lt = more[a]
            in_base = base.get(a, (0, None))[1] is not None
            w = int.from_bytes(data[a:a + min(n, 4)], 'little')
            if a not in ours:
                self.wrong('no instruction of ours starts here', where, a, w, lt, '-')
                continue
            m, ot = ours[a]
            if lt is None and ot is None:
                self.neither += 1
            elif n == 2 and w == 0 and ot in (None, 'c.unimp'):
                self.apart['0x0000'] += 1
            elif lt is None and n == 4 and reserved(w):
                self.apart['reserved fence'] += 1
            elif ot is None and not in_base:
                self.apart['other extensions, not decoded'] += 1
            elif ot is None and OTHER.match(lt):
                self.apart['debug, hypervisor and the like, not decoded'] += 1
            elif ot is None:
                self.wrong('only llvm decodes', where, a, w, lt, '-')
            elif lt is None:
                self.wrong('only we decode', where, a, w, '-', ot)
            elif lt != ot:
                self.wrong('text differs', where, a, w, lt, ot)
            elif n != m:
                self.wrong('length differs', where, a, w, f'{lt} ({n})', f'{ot} ({m})')
            else:
                self.same[mnemonic(lt)] += 1

    def wrong(self, kind, where, a, w, lt, ot):
        self.bad[(kind, lt.split(' ')[0], ot.split(' ')[0])].append((where, a, w, lt, ot))

    def merge(self, o):
        self.same += o.same
        self.neither += o.neither
        self.apart += o.apart
        for k, v in o.bad.items():
            self.bad[k].extend(v)

    def nbad(self):
        return sum(map(len, self.bad.values()))

    def total(self):
        return sum(self.same.values()) + self.neither + sum(self.apart.values()) + self.nbad()

    def lacking(self, share, rows=(), least=20):
        """What makes it no test: too small a share with the same text, or
        rows seen too seldom."""
        n, out = sum(self.same.values()), []
        if n < share * max(1, self.total()):
            out.append(f'only {n} of {self.total()} instructions have the same text (at least {share:.0%} wanted)')
        few = [f'{r} {self.same[r]}' for r in rows if self.same[r] < least]
        if few:
            out.append(f'the same fewer than {least} times: ' + ', '.join(few))
        return out

    def report(self, name, nex, lacks):
        kinds = collections.Counter()
        for (k, _, _), v in self.bad.items():
            kinds[k] += len(v)
        print(f'{name}: {self.total()} words, {sum(self.same.values())} the same ({len(self.same)} mnemonics), '
              f'{self.neither} that neither decodes, {self.nbad()} not'
              + ''.join(f'; {v} {k}' for k, v in sorted({**self.apart, **kinds}.items())))
        for (k, lm, om), v in sorted(self.bad.items(), key=lambda kv: -len(kv[1]))[:40]:
            print(f'    {len(v):6d}  {k}: {lm} / {om}')
            for where, a, w, lt, ot in v[:nex]:
                print(f'              {w:08x}  llvm: {lt:<36} ours: {ot}   ({where} {a:x})')
        for l in lacks:
            print(f'    FAILED: {l}')
        sys.stdout.flush()
        return self.nbad() + len(lacks)


def check_objects(exe, objs, width, at=None):
    """Of each (path, name), every section."""
    t = Tally()
    with tempfile.TemporaryDirectory() as tmp:
        for (obj, where), (base, more) in zip(objs, llvm_listings([o for o, _ in objs])):
            for sec, data in code_sections(obj).items():
                if more.get(sec):
                    t.add(f'{where}:{sec}', data, base[sec], more[sec], our_listing(exe, width, data, tmp), at)
    return t


def merged(jobs, f, xs):
    t = Tally()
    with concurrent.futures.ThreadPoolExecutor(jobs) as ex:
        for r in ex.map(f, xs):
            t.merge(r)
    return t


# ---------------------------------------------------------------------------
# Words

Row = collections.namedtuple('Row', 'name widths ext size mask value conds fields')


def read_table():
    """Rows of encodings.txt. fields: name -> [(bit of the word, bit of the field)]."""
    rows = []
    with open(TABLE) as f:
        for ln in f:
            ln = ln.strip()
            if not ln or ln.startswith('#'):
                continue
            left, _, conds = ln.partition(' ; ')
            name, widths, ext, *parts = left.split()
            bits = []                                     # from the highest: '0', '1' or (field, bit)
            for p in parts:
                m = re.fullmatch(r'(\w+)\[([\d:|]+)\]', p)
                if m:
                    for r in m.group(2).split('|'):
                        hi, _, lo = r.partition(':')
                        bits += [(m.group(1), b) for b in range(int(hi), int(lo or hi) - 1, -1)]
                elif set(p) <= {'0', '1'}:
                    bits += p
                else:
                    bits += [(p, b) for b in range(2 if p.endswith("'") else 4, -1, -1)]
            if len(bits) not in (16, 32):
                raise RuntimeError(f'{name}: {len(bits)} bits')
            bits.reverse()
            fields = collections.defaultdict(list)
            for i, b in enumerate(bits):
                if isinstance(b, tuple):
                    fields[b[0]].append((i, b[1]))
            rows.append(Row(name, [int(w) for w in widths.split(',')], ext, len(bits),
                            sum(1 << i for i, b in enumerate(bits) if isinstance(b, str)),
                            sum(1 << i for i, b in enumerate(bits) if b == '1'), conds.split(), dict(fields)))
    return rows


def random_words(rows, n, seed):
    rnd = random.Random(seed)
    edges = {'imm': (0, 1, -1, 1 << 11, (1 << 11) - 1, 1 << 31), 'csr': (0x001, 0x002, 0x003, 0x300, 0x305, 0x341, 0xC00)}
    def of(r):
        w = r.value
        for name, bits in r.fields.items():
            v = rnd.choice(edges[name]) if name in edges and rnd.random() < 0.25 else rnd.getrandbits(32)
            w |= sum(1 << i for i, b in bits if v >> b & 1)
        return w
    ws = []
    for i in range(n):
        r = rows[i // 4 % len(rows)] if i % 4 == 0 else rnd.choice(rows)
        k = rnd.random()
        if i % 4:
            ws.append(of(r))
        elif k < 0.6:
            fixed = [b for b in range(2, 32) if r.mask >> b & 1]
            ws.append(of(r) ^ 1 << rnd.choice(fixed))
        else:
            ws.append(rnd.getrandbits(32) | 3)
    # (the start of an encoding of 80 bits and more: llvm goes on from it byte
    # by byte and is out of step for long. 'check_long' has those)
    return [w if w & 0x7F != 0x7F else w ^ 4 for w in ws]


def check_long(exe, width, seed):
    """Words that begin an encoding of 80 bits and more (erased flash among
    them): how many we take for an instruction."""
    rnd = random.Random(seed)
    ws = [0xFFFFFFFF] + [rnd.getrandbits(32) | 0x7F for _ in range(255)]
    with tempfile.TemporaryDirectory() as tmp:
        ours = our_listing(exe, width, b''.join(w.to_bytes(4, 'little') + b'\1\0\1\0' for w in ws), tmp)
    return sum(1 for i in range(len(ws)) if ours.get(8 * i, (0, '-'))[1] is not None)


def words_object(width, words, path):
    """An object whose .text is these (size, word), marked as code: made of as
    many c.nop, and written over (an assembler refuses what is no instruction)."""
    data = b''.join(w.to_bytes(n, 'little') for n, w in words)
    with open(path + '.s', 'w') as f:
        f.write(f'.text\n.rept {len(data) // 2}\n.insn 2, 1\n.endr\n')
    sh(['llvm-mc', f'-triple=riscv{width}', '-mattr=+c', '-filetype=obj', path + '.s', '-o', path + '.o'])
    with open(path + '.o', 'r+b') as f:
        at, n = code_places(f.read(), path)['.text']
        if n != len(data):
            raise RuntimeError(f'{path}.o: {n} bytes of code, not {len(data)}')
        f.seek(at)
        f.write(data)
    return path + '.o'


def check_halves(exe, width, out):
    """Each word at an address of its own, no padding: a length read wrong
    leaves the next with no instruction."""
    ws = [w for w in range(65536) if w & 3 != 3]
    o = words_object(width, [(2, w) for w in ws], os.path.join(out, f'halves{width}'))
    return check_objects(exe, [(o, 'halves')], width, range(0, 2 * len(ws), 2))


def check_random(exe, width, n, seed, out, jobs):
    """Each word in 8 bytes, c.nop after it: what one side takes for a shorter
    or longer one, or for none, both are together again before the next."""
    rows = [r for r in read_table() if width in r.widths and r.size == 32]
    ws = random_words(rows, n, seed)
    chunk = 4096
    def one(i):
        part = ws[i:i + chunk]
        o = words_object(width, [x for w in part for x in ((4, w), (2, 1), (2, 1))], os.path.join(out, f'random{width}_{i}'))
        return check_objects(exe, [(o, f'random{i}')], width, range(0, 8 * len(part), 8))
    return merged(jobs, one, range(0, n, chunk)), [r.name for r in rows]


# ---------------------------------------------------------------------------
# Compiled code

def compile_one(exe, width, src, cc, opt, arch, out):
    march, mabi = arch
    obj = os.path.join(out, f'{os.path.basename(src)[:-2]}.{cc}.{opt}.{march}.o')
    # (glibc has its headers for RV32 with the double-float ABI only; clang looks there)
    headers = ['-U__riscv_float_abi_soft', '-D__riscv_float_abi_double'] if cc == 'clang' and mabi == 'ilp32' else []
    sh([f'riscv{width}-{cc}', f'-march={march}', f'-mabi={mabi}', f'-{opt}', *CFLAGS, *headers,
        '-I', os.path.join(ROOT, 'include'), '-c', src, '-o', obj])
    return check_objects(exe, [(obj, os.path.basename(obj))], width)


def library_objects(width, out):
    objs = []
    for name in ('libc.a', 'libm.a', 'libgcc.a'):
        p = sh([f'riscv{width}-gcc', f'-print-file-name={name}']).strip()
        if not os.path.isabs(p):
            for d in re.findall(r'-L(\S+)', sh(['cat', shutil.which(f'riscv{width}-gcc')])):
                if os.path.exists(os.path.join(d, name)):
                    p = os.path.join(d, name)
        if not os.path.isabs(p):
            raise RuntimeError(f'no {name} for RV{width}')
        with open(p, 'rb') as f:
            if not f.read(8).startswith(b'!<arch>'):      # glibc's libm.a is a linker script
                with open(p) as g:
                    p = re.search(r'/\S+libm-\S+\.a', g.read()).group(0)
        d = os.path.join(out, f'{width}_{name}')
        os.makedirs(d, exist_ok=True)
        sh(['llvm-ar', 'x', os.path.realpath(p)], cwd=d)
        objs += [(o, f'{name}:{os.path.basename(o)}') for o in sorted(glob.glob(os.path.join(d, '*.o')) + glob.glob(os.path.join(d, '*.lo')))]
    return objs


# ---------------------------------------------------------------------------

def self_test():
    """Errors planted in llvm's listing, taken as ours: each is counted, and the
    listing itself is clean. And every row of the table is what llvm says."""
    bad = []
    def want(what, ok):
        print(f'  {"ok" if ok else "FAILED"}: {what}')
        if not ok:
            bad.append(what)
    with tempfile.TemporaryDirectory(prefix='riscv_') as out:
        for width in (32, 64):
            rows = [r for r in read_table() if width in r.widths]
            ws = [0x00C58533, 0x00C5A503, 0xFFF58593, 0x0000000B, 0x02B57553]       # add, lw, addi, none, fadd.s
            o = words_object(width, [x for w in ws for x in ((4, w), (2, 1))], os.path.join(out, 'plant'))
            ((base, more),), data = llvm_listings([o]), code_sections(o)['.text']
            base, more = base['.text'], more['.text']
            def tally(change):
                ours = dict(more)
                change(ours)
                t = Tally()
                t.add('plant', data, base, more, ours)
                return t
            def put(a, v):
                return lambda d: d.__setitem__(a, v)
            clean = tally(lambda d: None)
            want(f'RV{width}: llvm against itself is clean', clean.nbad() == 0 and clean.same['add'] == 1 and clean.neither == 1)
            for what, change, kind in (
                    ('another register', put(0, (4, more[0][1].replace('a2', 'a3'))), 'text differs'),
                    ('another length', put(0, (2, more[0][1])), 'length differs'),
                    ('an instruction not decoded', put(6, (2, None)), 'only llvm decodes'),
                    ('an undefined word decoded', put(18, (4, 'add a0, a0, a0')), 'only we decode'),
                    ('no instruction at the address', lambda d: d.pop(12), 'no instruction of ours starts here'),
                    ('a float with another text', put(24, (4, 'fadd.d fa0, fa0, fa1')), 'text differs')):
                t = tally(change)
                want(f'RV{width}: {what}', t.nbad() == 1 and next(iter(t.bad))[0] == kind)
            t = tally(put(24, (2, None)))
            want(f'RV{width}: a float not decoded is counted apart', t.nbad() == 0 and sum(t.apart.values()) == 1)
            t = tally(lambda d: d.update({a: (2, None) for a in d}))
            want(f'RV{width}: a decoder that knows nothing fails', t.nbad() >= 8 and t.lacking(0.5) != [])
            want(f'RV{width}: nothing compared is too little', Tally().lacking(0.5) != [] and clean.lacking(0, ['sub']) != [])
            # the table: each row with its fields set at random is that instruction
            words, names = [], []
            rnd = random.Random(1)
            for r in rows:
                for _ in range(8):
                    vals = {f: rnd.randrange(1, 32) | 4 for f in r.fields}
                    w = r.value | sum(1 << i for f, bits in r.fields.items() for i, b in bits if vals[f] >> b & 1 or (f == 'imm' and b >= 5 and rnd.random() < 0.5))
                    words.append((r.size // 8, w))
                    names.append(r.name)
            o = words_object(width, words, os.path.join(out, 'rows'))
            (_, more), = llvm_listings([o])
            got = [mnemonic(t) if t else '-' for _, (_, t) in sorted(more['.text'].items())]
            off = sorted({(n, g) for n, g in zip(names, got) if n != g})
            want(f'RV{width}: the {len(rows)} rows of the table are what llvm says {off or ""}', len(got) == len(names) and not off)
            # and only these: each 16-bit word is in the table if llvm decodes it
            halves = [w for w in range(1, 65536) if w & 3 != 3]
            o = words_object(width, [(2, w) for w in halves], os.path.join(out, 'halves'))
            listing = parse_llvm(sh(['llvm-objdump', '-d', '-M', 'no-aliases', f'--mattr={INTEGER},+f,+d', o]))[0]['.text']
            def value(r, f, w):
                return sum(1 << b for i, b in r.fields[f] if w >> i & 1)
            def holds(r, w):
                return w & r.mask == r.value and all('!=' not in c or value(r, c.split('!=')[0], w) != int(c.split('!=')[1]) for c in r.conds)
            short = [r for r in rows if r.size == 16]
            off = []
            for i, w in enumerate(halves):
                t = listing[2 * i][1]
                mine = next((r.name for r in short if holds(r, w)), None)
                if (mnemonic(t) if t else None) != mine:
                    off.append((f'{w:04x}', t, mine))
            want(f'RV{width}: all {len(halves)} 16-bit words are in the table what llvm says ({len(off)} not) {off[:5] or ""}', not off)
    print('riscv check, self test: ' + ('ok' if not bad else f'{len(bad)} FAILED'))
    return 1 if bad else 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('files', nargs='*')
    ap.add_argument('--width', default='32,64')
    ap.add_argument('--halves', action='store_true')
    ap.add_argument('--random', type=int, default=0)
    ap.add_argument('--corpus', action='store_true')
    ap.add_argument('--lib', action='store_true')
    ap.add_argument('--cc', default='gcc,clang')
    ap.add_argument('--opt', default='O0,O1,O2,Os')
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--jobs', type=int, default=2)
    ap.add_argument('--out')
    ap.add_argument('-v', type=int, default=3, help='examples per group')
    ap.add_argument('--self-test', action='store_true')
    a = ap.parse_args()
    if a.self_test:
        sys.exit(self_test())
    if not (a.halves or a.random or a.corpus or a.lib or a.files):
        a.halves = a.corpus = a.lib = True
        a.random = 200000
    exe = anamorph()
    out = a.out or tempfile.mkdtemp(prefix='riscv_')
    os.makedirs(out, exist_ok=True)
    files = a.files or sorted(glob.glob(os.path.join(ROOT, 'roundtrip', 'corpus', '*.c')))
    bad = 0
    try:
        for width in map(int, a.width.split(',')):
            if a.halves:
                t = check_halves(exe, width, out)
                rows = [r.name for r in read_table() if width in r.widths and r.size == 16 and r.ext != 'F']
                lacks = t.lacking(0.5, [r for r in rows if r != 'c.ebreak'])
                if t.total() != 49152:
                    lacks.append(f'{t.total()} words, not 49152')
                bad += t.report(f'RV{width}, all 16-bit words', a.v, lacks)
            if a.random:
                t, rows = check_random(exe, width, a.random, a.seed, out, a.jobs)
                lacks = t.lacking(0.5, rows, 20 if a.random >= 20000 else 1)
                long = check_long(exe, width, a.seed)
                if long:
                    lacks.append(f'{long} of 256 words that begin an encoding of 80 bits and more are decoded')
                bad += t.report(f'RV{width}, random (seed {a.seed})', a.v, lacks)
            if a.corpus or a.files:
                todo = [(f, cc, o, m) for f in files for cc in a.cc.split(',') for o in a.opt.split(',') for m in MARCH[width]]
                t = merged(a.jobs, lambda j: compile_one(exe, width, *j, out), todo)
                bad += t.report(f'RV{width}, compiled ({len(todo)} objects)', a.v, t.lacking(0.8))
            if a.lib:
                objs = library_objects(width, out)
                t = merged(a.jobs, lambda i: check_objects(exe, objs[i:i + 50], width), range(0, len(objs), 50))
                bad += t.report(f'RV{width}, libraries ({len(objs)} objects)', a.v, t.lacking(0.5))
    finally:
        if not a.out:
            shutil.rmtree(out, ignore_errors=True)
    print('riscv check: ' + ('ok' if bad == 0 else f'{bad} FAILED'))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
