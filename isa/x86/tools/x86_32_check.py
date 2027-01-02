#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Check the decoder of 32-bit x86 against llvm-objdump and GNU objdump.

    python3 -I isa/x86/tools/x86_32_check.py [--cc gcc,clang] [--opt O0,O1,O2,Os]
        [--lib] [--walk N] [--random N] [--seed S] [--jobs N] [--out DIR]
        [-v N] [--unknown] [--self-test] [files.c ...]

What is decoded:
  - the C files (default: the round trip's corpus) compiled for i686 by each
    compiler at each level: every instruction of the code sections (none
    with --cc=);
  - with --lib, libc, libm and libgcc of i686-gcc (x87, hand-written code);
  - with --walk N, every opcode of one and two bytes with every ModRM byte
    and each of the prefixes none, 66, F2 and F3, N times with other bytes
    after it (524288 cases a time);
  - N cases made from the encodings (--random): several prefixes, mostly
    integer opcodes, every form of address, and one in eight any bytes.
    Each case has a place of its own, so that one wrong length does not
    spoil the next.

The two references write differently, and llvm leaves things out, so all
three texts are read into one form (operation, operands, an address as
segment, base, index, scale and displacement) and compared in that, with
their lengths. Where the references agree, we have to agree with them. Where
they do not, we have to agree with one.

It fails (exit 1) when a text or a length differs, when both references
decode an integer instruction that we do not, when we decode what neither
does, or when too little was compared. What is not known yet outside the
integer instructions (x87, SSE and on, system) is counted, and its length
checked if we give one; --unknown lists it.

--self-test takes GNU's own listing in place of ours, whole and then with
one error at a time put in, and fails unless the first is accepted and each
of the others refused. It needs no decoder.

Needs i686-gcc, i686-clang, llvm-objdump and GNU objdump: `nix develop` has
them. The decoder is the built anamorph (`cabal list-bin`), or $ANAMORPH.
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
CC = {'gcc': 'i686-gcc', 'clang': 'i686-clang'}
CFLAGS = ['-std=gnu11', '-ffreestanding', '-fno-pic', '-fcf-protection=none', '-fno-stack-protector',
          '-fno-asynchronous-unwind-tables', '-w']
LLVM = ['llvm-objdump', '-d', '-z', '--triple=i686', '-M', 'intel', '--print-imm-hex', '--no-leading-headers']
GNU = ['objdump', '-d', '-z', '-w', '-m', 'i386', '-M', 'intel']
SLOT = 32                      # a case and its padding: no instruction is over 15 bytes

REF = re.compile(r'^\s*([0-9a-f]+):\s+((?:[0-9a-f]{2} )*[0-9a-f]{2})\s+(.*?)\s*$')
OURS = re.compile(r'^([0-9a-f]{8}):\s+((?:00[0-9a-f]{2} )*00[0-9a-f]{2})\s+(.*?)\s*$')


def sh(cmd, **kw):
    r = subprocess.run(cmd, capture_output=True, text=True, **kw)
    if r.returncode != 0:
        raise RuntimeError(f'{" ".join(cmd)}: {r.stderr.strip()[:2000]}')
    return r.stdout


def anamorph():
    if os.environ.get('ANAMORPH'):
        return os.environ['ANAMORPH']
    return sh(['cabal', 'list-bin', '--offline', 'exe:anamorph'], cwd=ROOT).strip().splitlines()[-1]


# ---------------------------------------------------------------------------
# One form for the three texts

SIZES = {'byte': 8, 'word': 16, 'dword': 32, 'fword': 48, 'qword': 64, 'tbyte': 80, 'xword': 80,
         'xmmword': 128, 'ymmword': 256, 'zmmword': 512, 'oword': 128}
REGS = {r: 32 for r in ('eax', 'ecx', 'edx', 'ebx', 'esp', 'ebp', 'esi', 'edi')}
REGS.update({r: 16 for r in ('ax', 'cx', 'dx', 'bx', 'sp', 'bp', 'si', 'di')})
REGS.update({r: 8 for r in ('al', 'cl', 'dl', 'bl', 'ah', 'ch', 'dh', 'bh')})
STRINGS = {'movs', 'stos', 'lods', 'cmps', 'scas', 'ins', 'outs'}
SHIFTS = {'rol', 'ror', 'rcl', 'rcr', 'shl', 'shr', 'sal', 'sar'}
PREFIXES = {'lock', 'rep', 'repe', 'repz', 'repne', 'repnz', 'data16', 'addr16', 'cs', 'ds', 'es', 'ss', 'fs', 'gs',
            'bnd', 'notrack', 'xacquire', 'xrelease'}
# the same operation by another name; llvm's 'pushf' is the 16-bit one
ALIAS = {'pushal': 'pusha', 'popal': 'popa', 'pushfd': 'pushf', 'popfd': 'popf', 'iretd': 'iret', 'wait': 'fwait',
         'xlatb': 'xlat', 'sal': 'shl', 'lcall': 'call', 'ljmp': 'jmp', 'pushw': 'push', 'callw': 'call', 'jmpw': 'jmp',
         'setalc': 'salc', 'icebp': 'int1', 'retn': 'ret', 'lret': 'retf', 'setnb': 'setae', 'jnb': 'jae',
         'jz': 'je', 'jnz': 'jne'}
LLVM_ALIAS = {'pushf': 'pushfw', 'popf': 'popfw', 'iret': 'iretw'}


def number(t):
    m = re.fullmatch(r'(-?)(?:0x([0-9a-f]+)|([0-9]+))', t)
    if m:
        v = int(m.group(2), 16) if m.group(2) else int(m.group(3))
        return -v if m.group(1) else v
    return None


def address(text, seg):
    """The inside of the brackets: (seg, base, index, scale, displacement)."""
    base = index = None
    scale, disp = 1, 0
    for sign, term in re.findall(r'([+-]?)\s*([^+\-\s]+)', text):
        k = number(term)
        if k is not None:
            disp += -k if sign == '-' else k
            continue
        fs = term.split('*')
        if len(fs) == 2:
            r, s = (fs[0], fs[1]) if number(fs[0]) is None else (fs[1], fs[0])
            if r != 'eiz':
                index, scale = r, number(s)
        elif term == 'eiz':
            pass
        elif base is None:
            base = term
        else:
            index, scale = term, 1
    return seg, base, index, scale, disp % 2**32


def operand(t, string):
    t = t.strip()
    size = 0
    m = re.match(r'(\w+) ptr (.*)', t)
    if m:
        size, t = SIZES.get(m.group(1), -1), m.group(2).strip()
    m = re.match(r'([c-gs]s):(.*)', t)
    seg = ''
    if m:
        seg, t = m.group(1), m.group(2).strip()
    if t.startswith('[') and t.endswith(']'):
        a = address(t[1:-1], seg)
    elif seg and number(t) is not None:
        a = (seg, None, None, 1, number(t) % 2**32)
    elif size and number(t) is not None:
        a = ('', None, None, 1, number(t) % 2**32)
    else:
        k = number(t)
        if k is not None:
            return ('imm', k)
        return ('text', 'st' if t == 'st(0)' else t)
    # ds where it is the default: GNU writes it for an absolute address and
    # in string instructions, llvm does not
    if a[0] == 'ds' and (string or a[1] is None and a[2] is None):
        a = ('', *a[1:])
    return ('mem', size, a)


def split_operands(t):
    """At the commas outside brackets."""
    out, depth, cur = [], 0, ''
    for ch in t:
        depth += (ch in '[({') - (ch in '])}')
        if ch == ',' and depth == 0:
            out.append(cur)
            cur = ''
        else:
            cur += ch
    return [*out, cur] if cur.strip() or out else []


def parse(text, llvm=False):
    """(prefixes that matter, operation, operands), or None for what is no
    instruction."""
    text = re.sub(r'\s*<[^>]*>\s*$', '', text.split('#')[0].split(' ; ')[0]).strip().lower()
    if not text or '(bad)' in text or text.startswith(('<unknown>', '.')):
        return None
    words = text.split()
    pre = []
    while len(words) > 1 and (words[0] in PREFIXES or words[0].startswith('rex')):
        pre.append(words.pop(0))
    op, rest = words[0], ' '.join(words[1:])
    if op in PREFIXES:
        return None
    if llvm:
        op = LLVM_ALIAS.get(op, op)
    narrow = op in ('pushw', 'callw', 'jmpw')
    far = op in ('lcall', 'ljmp')
    op = ALIAS.get(op, op)
    if op[:-1] in STRINGS and op[-1] in 'bwd' and 'mm' not in rest:
        op = op[:-1]
    string = op in STRINGS and 'mm' not in rest
    if re.match(r'j|call$|loop', op) and re.fullmatch(r'[0-9a-f]+', rest):
        rest = '0x' + rest         # (a target: GNU writes it so where it has a symbol)
    ops = [operand(t, string) for t in split_operands(rest)]
    if far and len(ops) == 2:
        ops = [('text', f'{ops[0][1]:#x}:{ops[1][1]:#x}')]
    if op in SHIFTS and len(ops) == 1:
        ops.append(('imm', 1))
    if op in ('aam', 'aad') and not ops:
        ops = [('imm', 10)]
    if op == 'xlat':           # (only its segment is free)
        ops = [('text', o[2][0]) for o in ops if o[0] == 'mem' and o[2][0] not in ('', 'ds')]
    if op == 'xchg' and all(o == ('text', 'ax') for o in ops):
        op, ops = 'nop', []
    if op in ('xchg', 'test'):
        ops.sort(key=repr)
    keep = []
    if 'lock' in pre:
        keep.append('lock')
    if string:
        keep += ['repne' if p in ('repne', 'repnz') else 'rep' for p in pre if p.startswith('rep')]
    if op.startswith('loop') and 'addr16' in pre:
        keep.append('addr16')
    return tuple(keep), op, ops, narrow


def width(ops, narrow):
    """Of an instruction's constants: its first operand that has one."""
    for o in ops:
        if o[0] == 'text' and o[1] in REGS:
            return REGS[o[1]]
        if o[0] == 'mem' and 0 < o[1] <= 32:
            return o[1]
    return 16 if narrow else 32


def near16(b):
    """A relative jump with 66: the CPU keeps 16 bits of the target (the
    manual: EIP AND 0000FFFFH), the references write all of it."""
    op = bytes.fromhex(opcode(b))
    return 0x66 in b[:len(b) - len(b.lstrip(bytes(LEGACY)))] and (
        op[0] in (*range(0x70, 0x80), *range(0xE0, 0xE4), 0xE8, 0xE9, 0xEB) or op[0] == 0x0F and len(op) == 2 and op[1] in range(0x80, 0x90))


def agree(ref, mine, short=False):
    """Does a text say what the reference does? (A size only where the
    reference gives it; a number's low 16 bits only with `short`.)"""
    if ref is None or mine is None:
        return ref is mine
    if ref[:2] != mine[:2] or len(ref[2]) != len(mine[2]):
        return False
    w = 16 if short else min(width(ref[2], ref[3]), width(mine[2], mine[3]))
    for r, m in zip(ref[2], mine[2]):
        if r[0] != m[0]:
            return False
        if r[0] == 'mem':
            if r[2] != m[2] or r[1] and r[1] != m[1]:
                return False
        elif r[0] == 'imm':
            if (r[1] - m[1]) % 2**w:
                return False
        elif r != m:
            return False
    return True


# ---------------------------------------------------------------------------
# Listings: address -> (length, text)

def reference(cmd, obj, every, llvm):
    """Section -> its listing (of the addresses that are multiples of
    `every`). llvm lists a prefix it cannot place as a line of its own: it is
    put before what follows."""
    out, sec, held = collections.defaultdict(dict), None, None
    p = subprocess.Popen([*cmd, obj], stdout=subprocess.PIPE, text=True, errors='replace')
    for ln in p.stdout:
        if ln.startswith('Disassembly of section '):
            sec, held = ln[len('Disassembly of section '):].strip().rstrip(':'), None
            continue
        m = REF.match(ln)
        if not m:
            continue
        a, n, text = int(m.group(1), 16), len(m.group(2).split()), ' '.join(m.group(3).split())
        if held:
            (a0, n0, t0), held = held, None
            if a0 + n0 == a:
                a, n, text = a0, n0 + n, f'{t0} {text}'
        if llvm and all(w in PREFIXES for w in text.split()):
            held = (a, n, text)
        elif a % every == 0:
            out[sec][a] = (n, text)
    if p.wait():
        raise RuntimeError(f'{cmd[0]} failed on {obj}')
    return out


def our_listing(exe, data, tmp, every):
    b = os.path.join(tmp, 'sec.bin')
    with open(b, 'wb') as f:
        f.write(data)
    out = {}
    p = subprocess.Popen([exe, 'disasm', 'X86_32', b, '--base', '0'], stdout=subprocess.PIPE, text=True)
    for ln in p.stdout:
        m = OURS.match(ln)
        if m and int(m.group(1), 16) % every == 0:
            out[int(m.group(1), 16)] = (len(m.group(2).split()), m.group(3))
    if p.wait():
        raise RuntimeError(f'anamorph failed on {b}')
    return out


def code_sections(obj):
    """The executable sections of a 32-bit ELF object: [(name, bytes)]."""
    with open(obj, 'rb') as f:
        elf = f.read()
    shoff, = struct.unpack_from('<I', elf, 0x20)
    shentsize, shnum, shstrndx = struct.unpack_from('<HHH', elf, 0x2E)
    hdrs = [struct.unpack_from('<IIIIIIIIII', elf, shoff + i * shentsize) for i in range(shnum)]
    strtab = hdrs[shstrndx][4]
    def name(off):
        return elf[strtab + off:elf.index(b'\0', strtab + off)].decode()
    return [(name(h[0]), elf[h[4]:h[4] + h[5]]) for h in hdrs if h[1] == 1 and h[2] & 4 and h[5] > 0]


# ---------------------------------------------------------------------------
# What has to be decoded

LEGACY = {0x66, 0x67, 0xF0, 0xF2, 0xF3, 0x26, 0x2E, 0x36, 0x3E, 0x64, 0x65}
ONE = (set(range(0x100)) - LEGACY - {0x0F, 0x06, 0x07, 0x0E, 0x16, 0x17, 0x1E, 0x1F, 0x62, 0x6C, 0x6D, 0x6E, 0x6F, 0x8C, 0x8E,
                                      0x9A, 0x9B, 0x9C, 0x9D, 0xC4, 0xC5, 0xCA, 0xCB, 0xCD, 0xCE, 0xCF, 0xE4, 0xE5, 0xE6, 0xE7,
                                      0xEA, 0xEC, 0xED, 0xEE, 0xEF, 0xF1, 0xF4, 0xFA, 0xFB} - set(range(0xD8, 0xE0)))
TWO = {0x0B, 0x1F, 0xA2, 0xA3, 0xA4, 0xA5, 0xAB, 0xAC, 0xAD, 0xAF, 0xB0, 0xB1, 0xB3, 0xB6, 0xB7, 0xBA, 0xBB, 0xBC, 0xBD, 0xBE, 0xBF,
       0xC0, 0xC1, *range(0x40, 0x50), *range(0x80, 0xA0), *range(0xC8, 0xD0)}


def opcode(b):
    """Its opcode, without prefixes: '8b', '0faf'."""
    i = 0
    while i < len(b) - 1 and b[i] in LEGACY:
        i += 1
    return b[i:i + 2].hex() if b[i] == 0x0F else b[i:i + 1].hex()


def integer(b):
    """An integer instruction a program can have: one we have to know."""
    op = bytes.fromhex(opcode(b))
    return op[1] in TWO if len(op) == 2 else op[0] in ONE


# ---------------------------------------------------------------------------
# Counting

class Tally:
    BAD = ('length', 'differs', 'only the references decode it', 'only we decode it', 'the references differ, and we from both')
    NOTED = ('not known yet', 'not known yet, but its length')

    def __init__(self):
        self.n = collections.Counter()
        self.groups = {k: collections.defaultdict(list) for k in (*self.BAD, *self.NOTED)}

    def note(self, kind, key, example):
        self.n[kind] += 1
        g = self.groups[kind][key]
        if len(g) < 20:
            g.append(example)
        self.n[kind, key] += 1

    def add(self, where, data, llvm, gnu, ours):
        """Every address at which a reference has an instruction. At one they
        both jump over, ours is not asked."""
        for a in sorted(set(llvm) | set(gnu)):
            (ln, lt), (gn, gt) = llvm.get(a, (0, '')), gnu.get(a, (0, ''))
            lp, gp = parse(lt, True), parse(gt)
            on, ot = ours.get(a, (0, ''))
            raw = data[a:a + max(ln, gn, on, 1)]
            key = opcode(data[a:a + 15])
            ex = f'{raw.hex():<24} llvm: {lt or "-":<44} gnu: {gt or "-":<44} ours: {ot or "nothing starts here"}   ({where} {a:x})'
            if lp is None and gp is None:
                self.n['no instruction'] += 1
                if on and not ot.startswith(('.', '(')):
                    self.note('only we decode it', key, ex)
                continue
            self.n['instructions'] += 1
            refs_agree = ln == gn and agree(gp, lp)
            if not on or ot.startswith('.'):
                if lp is not None and gp is not None and integer(data[a:a + 15]):
                    self.note('only the references decode it', key, ex)
                elif lp is None or gp is None:
                    self.n['one reference decodes it, we do not'] += 1
                else:
                    self.note('not known yet', key, ex)
            elif on not in [n for n, p in ((ln, lp), (gn, gp)) if p is not None]:
                self.note('length', key, ex)
            elif ot.startswith('('):
                if integer(data[a:a + 15]) and lp is not None and gp is not None:
                    self.note('only the references decode it', key, ex)
                else:
                    self.note('not known yet, but its length', key, ex)
            else:
                op, short = parse(ot), near16(data[a:a + 15])
                ok = [on == n and p is not None and agree(p, op, short) for n, p in ((ln, lp), (gn, gp))]
                if all(ok) or refs_agree and any(ok):
                    self.n['the same'] += 1
                elif any(ok):
                    self.n['the same as one'] += 1
                elif refs_agree:
                    self.note('differs', key, ex)
                else:
                    self.note('the references differ, and we from both', key, ex)

    def merge(self, o):
        self.n.update(o.n)
        for k, g in o.groups.items():
            for key, exs in g.items():
                self.groups[k][key] = (self.groups[k][key] + exs)[:20]

    def bad(self):
        return sum(self.n[k] for k in self.BAD)

    def compared(self):
        return self.n['the same'] + self.n['the same as one']

    def report(self, name, v, unknown, least):
        """Prints it; True if it is a failure."""
        few = self.compared() < least
        print(f'{name}: {self.n["instructions"]} instructions, {self.compared()} the same '
              f'({self.n["the same as one"]} as only one reference); '
              + ', '.join(f'{self.n[k]} {k}' for k in (*self.BAD, *self.NOTED, 'one reference decodes it, we do not', 'no instruction') if self.n[k]))
        for k in (*self.BAD, *(self.NOTED if unknown else ())):
            if self.groups[k]:
                print(f'  {k}:')
            for key, exs in sorted(self.groups[k].items(), key=lambda kv: -self.n[k, kv[0]]):
                print(f'    {self.n[k, key]:6d}  {key}')
                for ex in exs[:v]:
                    print(f'              {ex}')
        if few:
            print(f'  too little was compared: {self.compared()}, and at least {least} should be')
        return few or self.bad() > 0


# ---------------------------------------------------------------------------
# What is compared

def references(obj, every):
    return reference(LLVM, obj, every, True), reference(GNU, obj, every, False)


def check_object(ours, obj, where, every=1, refs=None):
    t = Tally()
    llvm, gnu = refs or references(obj, every)
    secs = code_sections(obj)
    if len({n for n, _ in secs}) < len(secs):      # (a name twice: the listings cannot be told apart)
        return t
    with tempfile.TemporaryDirectory() as tmp:
        for sec, data in secs:
            t.add(f'{where}:{sec}', data, llvm[sec], gnu[sec], ours(data, tmp, every, gnu[sec]))
    return t


def compile_one(ours, src, cc, opt, out):
    obj = os.path.join(out, f'{os.path.basename(src)[:-2]}.{cc}.{opt}.o')
    sh([CC[cc], f'-{opt}', *CFLAGS, '-c', src, '-o', obj])
    return check_object(ours, obj, os.path.basename(obj))


def library(ours, name, out):
    lib = sh([CC['gcc'], f'-print-file-name={name}']).strip()
    if not os.path.isabs(lib):
        return Tally()
    d = os.path.join(out, name)
    os.makedirs(d, exist_ok=True)
    sh(['ar', 'x', lib], cwd=d)
    t = Tally()
    for o in sorted(glob.glob(os.path.join(d, '*'))):
        t.merge(check_object(ours, o, f'{name}:{os.path.basename(o)}'))
    return t


def in_slots(cases, name, out):
    """An object with the cases, each in a place of its own. The bytes after
    a case are nops."""
    raw = os.path.join(out, f'{name}.bin')
    with open(raw, 'wb') as f:
        f.write(b''.join(c[:SLOT - 16].ljust(SLOT, b'\x90') for c in cases))
    src = os.path.join(out, f'{name}.s')
    with open(src, 'w') as f:
        f.write(f'.text\n.incbin "{raw}"\n')
    obj = os.path.join(out, f'{name}.o')
    sh([CC['gcc'], '-c', src, '-o', obj])
    os.remove(raw)
    os.remove(src)
    return obj


def slots(ours, cases, name, out):
    obj = in_slots(cases, name, out)
    t = check_object(ours, obj, name, SLOT)
    os.remove(obj)
    return t


def tail(rnd, n=12):
    """What may follow an opcode: small numbers, the edges, anything."""
    k = rnd.randrange(4)
    if k == 0:
        return bytes(rnd.choice((0, 1, 0x7F, 0x80, 0xFF)) for _ in range(n))
    return rnd.randbytes(n)


def walk_cases(i, seed):
    """The i-th part of the walk: one prefix and one half of the opcodes'
    first digit."""
    rnd = random.Random(f'{seed} walk {i}')
    pre = [b'', b'\x66', b'\xf2', b'\xf3'][i % 4]
    page = [b'', b'\x0f'][i // 4 % 2]
    hi = i // 8 % 16
    return [pre + page + bytes([hi * 16 + lo, modrm]) + tail(rnd) for lo in range(16) for modrm in range(256)]


ADDRESSED = [*range(0x00, 0x40, 8), *(b + k for b in range(0, 0x40, 8) for k in (1, 2, 3)), 0x69, 0x6B, *range(0x80, 0x8C), 0x8D, 0x8F,
             0xC0, 0xC1, 0xC6, 0xC7, 0xD0, 0xD1, 0xD2, 0xD3, 0xF6, 0xF7, 0xFE, 0xFF]


def random_cases(n, seed, i):
    rnd = random.Random(f'{seed} random {i}')
    out = []
    for _ in range(n):
        if rnd.randrange(8) == 0:
            out.append(rnd.randbytes(15))
            continue
        pre = bytes(rnd.choice((0x66, 0x66, 0x67, 0xF0, 0xF2, 0xF3, 0x26, 0x2E, 0x36, 0x3E, 0x64, 0x65))
                    for _ in range(rnd.choice((0, 0, 0, 1, 1, 2, 3))))
        pre = bytes(dict.fromkeys(pre))          # (each once: what two of a kind mean, nobody says)
        k = rnd.randrange(8)
        if k < 4:
            op = bytes([rnd.choice(ADDRESSED)])
        elif k < 6:
            op = bytes([0x0F, rnd.choice(sorted(TWO))])
        else:
            op = bytes([rnd.choice(sorted(ONE))])
        out.append(pre + op + tail(rnd))
    return out


# ---------------------------------------------------------------------------
# The check of the check

def spoil(kind, n, text):
    """GNU's text with one error, or None where it has no place for it."""
    if kind == 'nothing':
        return n, text
    if kind == 'a byte too long':
        return n + 1, text
    if kind == 'not decoded':
        return 1, '.byte 0x0'
    if kind == 'another operation':
        ws = text.split(' ', 1)
        return n, ' '.join([{'add': 'adc', 'mov': 'movzx'}.get(ws[0], ws[0] + 'x'), *ws[1:]])
    pats = {'another register': (r'\b(e?)(ax|cx|dx|bx|si|di)\b', lambda m: m.group(1) + {'ax': 'cx', 'cx': 'dx', 'dx': 'bx', 'bx': 'si', 'si': 'di', 'di': 'ax'}[m.group(2)]),
            'high for low': (r'\b([abcd])l\b', r'\1h'),
            'another size': (r'\bDWORD PTR', 'WORD PTR'),
            'another scale': (r'(?<!eiz)\*4', '*2'),
            'the segment lost': (r'\b[fg]s:', ''),
            'the sign of the displacement': (r'(?<=[a-z0-9])-(?=0x[1-9a-f])', '+'),
            'another number': (r'0x([0-9a-f]*[0-9a-f])\b', lambda m: hex(int(m.group(1), 16) ^ 1)),
            'the lock lost': (r'^lock ', ''),
            'the rep lost': (r'^repn?[ze]?(?= (?:movs|stos|lods|cmps|scas))', '')}
    t, k = re.subn(pats[kind][0], pats[kind][1], text, count=1)
    return (n, t) if k else None


KINDS = ['nothing', 'a byte too long', 'not decoded', 'another operation', 'another register', 'high for low', 'another size', 'another scale',
         'the segment lost', 'the sign of the displacement', 'another number', 'the lock lost', 'the rep lost']


def self_test(n, seed, out):
    """Each error in every instruction that has a place for it. (Where the
    references differ, an error may make it the other one's text: one in a
    hundred may go by.)"""
    cases = [c for c in random_cases(n, seed, 0) if integer(c)]
    obj = in_slots(cases, 'self', out)
    refs = references(obj, SLOT)
    bad = 0
    for kind in KINDS:
        put = []
        def ours(data, _tmp, _every, gnu):
            got = {}
            for a, (ln, text) in gnu.items():
                if parse(text) is None:
                    got[a] = (1, '.byte 0x0')
                    continue
                s = spoil(kind, ln, text)
                # (an error that leaves the meaning is none: xchg's order)
                if s and (kind == 'nothing' or s[0] != ln or not agree(parse(text), parse(s[1]))):
                    got[a] = s
                    put.append(a)
                else:
                    got[a] = (ln, text)
            return got
        t = check_object(ours, obj, 'self', SLOT, refs)
        unseen = len(put) - t.bad()
        ok = t.bad() == 0 and t.n['the same'] > n // 3 if kind == 'nothing' else len(put) >= 10 and 100 * unseen <= len(put)
        bad += not ok
        print(f'  {kind}: {len(put)} put in, {t.bad()} refused, {t.n["the same"]} the same: {"ok" if ok else "FAILED"}')
        if kind == 'nothing' and not ok:
            t.report('self-test', 3, False, 0)
    return bad


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('files', nargs='*')
    ap.add_argument('--cc', default='gcc,clang', help='gcc, clang, both, or none (--cc=)')
    ap.add_argument('--opt', default='O0,O1,O2,Os')
    ap.add_argument('--lib', action='store_true')
    ap.add_argument('--walk', type=int, default=0)
    ap.add_argument('--random', type=int, default=0)
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--jobs', type=int, default=2)
    ap.add_argument('--out')
    ap.add_argument('-v', type=int, default=2, help='examples per opcode')
    ap.add_argument('--unknown', action='store_true', help='list what is not known yet')
    ap.add_argument('--self-test', action='store_true')
    a = ap.parse_args()
    for tool in ('i686-gcc', 'llvm-objdump', 'objdump', *(CC[c] for c in a.cc.split(',') if c)):
        if not shutil.which(tool):
            sys.exit(f'x86-32 check: NOT RUN, no {tool} on PATH')
    out = a.out or tempfile.mkdtemp(prefix='x86_32_')
    os.makedirs(out, exist_ok=True)
    bad = 0
    try:
        if a.self_test:
            bad = self_test(max(a.random, 12000), a.seed, out)
            print('x86-32 check, self-test: ' + ('ok' if not bad else f'{bad} FAILED'))
            sys.exit(1 if bad else 0)
        exe = anamorph()
        def ours(data, tmp, every, _gnu):
            return our_listing(exe, data, tmp, every)
        def over(f, jobs):
            t = Tally()
            with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex:
                for r in ex.map(lambda j: f(*j), jobs):
                    t.merge(r)
            return t
        files = a.files or sorted(glob.glob(os.path.join(ROOT, 'roundtrip', 'corpus', '*.c')))
        jobs = [(ours, f, cc, opt, out) for f in files for cc in a.cc.split(',') if cc for opt in a.opt.split(',') if opt]
        if jobs:
            t = over(compile_one, jobs)
            bad += t.report(f'compiled ({len(jobs)} objects)', a.v, a.unknown, max(1, t.n['instructions'] * 9 // 10))
        if a.lib:
            t = over(library, [(ours, n, out) for n in ('libc.a', 'libm.a', 'libgcc.a')])
            bad += t.report('libraries', a.v, a.unknown, max(100000, t.n['instructions'] * 7 // 10))
        if a.walk:
            t = over(lambda s, i: slots(ours, walk_cases(i, s), f'walk{s}.{i}', out), [(a.seed + k, i) for k in range(a.walk) for i in range(128)])
            bad += t.report(f'walk (seed {a.seed})', a.v, a.unknown, 524288 * a.walk // 3)
        if a.random:
            step = 4096
            t = over(lambda i: slots(ours, random_cases(min(step, a.random - i), a.seed, i), f'random{i}', out), [(i,) for i in range(0, a.random, step)])
            bad += t.report(f'random (seed {a.seed})', a.v, a.unknown, a.random // 2)
    finally:
        if not a.out:
            shutil.rmtree(out, ignore_errors=True)
    if not (jobs or a.lib or a.walk or a.random):
        sys.exit('x86-32 check: nothing to compare')
    print('x86-32 check: ' + ('ok' if not bad else 'FAILED'))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
