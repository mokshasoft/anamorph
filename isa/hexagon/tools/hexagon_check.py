#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""The Hexagon decoder against LLVM's (llvm-objdump), text against text.

    python3 -I isa/hexagon/tools/hexagon_check.py corpus --out DIR [--opt O0,O1,O2,O3] [C files]
    python3 -I isa/hexagon/tools/hexagon_check.py random --out DIR [--seed N] [--count N]
    python3 -I isa/hexagon/tools/hexagon_check.py compare OBJDUMP.txt OURS.txt

corpus: the round-trip programs (roundtrip/corpus/*.c), compiled by clang
--target=hexagon at each level to objects (-c; nothing is linked), their
.text disassembled by both, address by address.

random: packets of random words, each packet after a label of its own (so
llvm-objdump starts a packet there, whatever came before), compared packet
by packet. Most words are a random instruction of the table
(isa/hexagon/Disasm/ISA/Hexagon/Tables.hs) with random fields, the rest
random bits; some packets have extenders, duplexes, ends of loops, and the
cases the plan names first: two jumps in one packet, and a conditional jump
before another. A packet counts as agreed when both decode it to the same
text, word by word, or both refuse it. LLVM also refuses packets that
decode but break its rules for whole packets (HexagonMCChecker: two writes of
one register, the slots); this decoder does not check those, so a packet
only LLVM refuses is counted apart and is no failure. A packet only this
decoder refuses, or text that differs, is.

Needs clang ($HEXAGON_CLANG, else $ARM_CLANG, else clang), llvm-mc,
llvm-objcopy and llvm-objdump (the dev shell has them),
and the anamorph executable ($ANAMORPH, else cabal's). Exit status 1 when
anything differs.
"""
import argparse
import collections
import glob
import os
import random
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(HERE)))
MCPU = ['--mcpu=hexagonv79', '--mattr=+audio,+cabac']
NOP = 0x7f00c000

OBJ = re.compile(r'^\s*([0-9a-f]+):\s(.*?)\s*$')
OURS = re.compile(r'^([0-9a-f]{8}):\s+(?:[0-9a-f]{4}\s){2}\s*(.*?)\s*$')


def sh(cmd, **kw):
    r = subprocess.run(cmd, capture_output=True, text=True, **kw)
    if r.returncode != 0:
        raise SystemExit(f'{" ".join(cmd)}: {r.stderr.strip()[:2000]}')
    return r.stdout


def anamorph():
    a = os.environ.get('ANAMORPH', '')
    if not a:
        a = sh(['cabal', 'list-bin', '-v0', '--offline', 'anamorph'], cwd=ROOT).strip()
    return a


def norm(t):
    t = re.sub(r' <[^>]*>', '', t)      # llvm-objdump's <symbol+offset> after a target
    return ' '.join(t.split())


def load_objdump(text):
    out = {}
    for ln in text.splitlines():
        m = OBJ.match(ln)
        if m and not ln.rstrip().endswith('>:'):
            out[int(m.group(1), 16)] = norm(m.group(2))
    return out


def load_ours(text):
    out = {}
    for ln in text.splitlines():
        m = OURS.match(ln)
        if m:
            out[int(m.group(1), 16)] = norm(m.group(2))
    return out


def unknown(t):
    return t == '<unknown>' or t.startswith('.word')


def listings(obj, out, name):
    """Both listings of an object's .text."""
    binf = os.path.join(out, name + '.bin')
    sh(['llvm-objcopy', '-O', 'binary', '--only-section=.text', obj, binf])
    theirs = sh(['llvm-objdump', '-d', '--no-show-raw-insn'] + MCPU + [obj])
    ours = sh([anamorph(), 'disasm', 'hexagon', binf]) if os.path.getsize(binf) else ''
    with open(os.path.join(out, name + '.llvm'), 'w') as f:
        f.write(theirs)
    with open(os.path.join(out, name + '.ours'), 'w') as f:
        f.write(ours)
    return load_objdump(theirs), load_ours(ours)


def compare(theirs, ours, report, label=''):
    """Address by address. Returns (same, total)."""
    same = 0
    common = sorted(set(theirs) & set(ours))
    for a in common:
        if theirs[a] == ours[a]:
            same += 1
        else:
            report.append(f'{label}{a:08x}  llvm: {theirs[a]:<50} ours: {ours[a]}')
    for a in sorted(set(theirs) ^ set(ours)):
        report.append(f'{label}{a:08x}  only {"llvm" if a in theirs else "ours"}')
    return same, len(set(theirs) | set(ours))


def corpus(args):
    os.makedirs(args.out, exist_ok=True)
    files = args.files or sorted(glob.glob(os.path.join(ROOT, 'roundtrip', 'corpus', '*.c')))
    # clang without nixpkgs' wrapper, which adds flags for the host: the dev
    # shell's arm-clang is that ($ARM_CLANG), for any target
    clang = os.environ.get('HEXAGON_CLANG') or os.environ.get('ARM_CLANG') or 'clang'
    same = total = 0
    report = []
    for f in files:
        for o in args.opt.split(','):
            name = os.path.basename(f)[:-2] + '.' + o
            obj = os.path.join(args.out, name + '.o')
            sh([clang, '--target=hexagon', '-' + o, '-ffreestanding', '-fno-builtin', '-w',
                '-I', os.path.join(ROOT, 'include'), '-c', f, '-o', obj])
            theirs, ours = listings(obj, args.out, name)
            s, t = compare(theirs, ours, report, name + ' ')
            same += s
            total += t
    for ln in report[:args.show]:
        print(ln)
    print(f'corpus: {len(files)} programs x {args.opt}: {same}/{total} words the same')
    return same == total


# ---------------------------------------------------------------------------
# Random packets

def table():
    """The rows of Tables.hs: (name, space, value, mask, extendable)."""
    rows = []
    rx = re.compile(r'\(Op\.(\w+), "(\w+) ([0-9a-f]+) ([0-9a-f]+) (\S+) ')
    for ln in open(os.path.join(ROOT, 'isa', 'hexagon', 'Disasm', 'ISA', 'Hexagon', 'Tables.hs')):
        m = rx.search(ln)
        if m:
            rows.append((m.group(1), m.group(2), int(m.group(3), 16), int(m.group(4), 16),
                         m.group(5) != '-'))
    return rows


DUPLEX = {0: ('L1', 'L1'), 1: ('L2', 'L1'), 2: ('L2', 'L2'), 3: ('A', 'A'), 4: ('L1', 'A'),
          5: ('L2', 'A'), 6: ('S1', 'A'), 7: ('S2', 'A'), 8: ('S1', 'L1'), 9: ('S1', 'L2'),
          10: ('S1', 'S1'), 11: ('S2', 'S1'), 12: ('S2', 'L1'), 13: ('S2', 'L2'), 14: ('S2', 'S2')}


def fill(rng, value, mask, width=32):
    return (rng.getrandbits(width) & ~mask | value) & ((1 << width) - 1)


def packets(rng, count):
    rows = table()
    by = collections.defaultdict(list)
    for r in rows:
        by[r[1]].append(r)
    jumps = [r for r in by['N'] if r[0].startswith(('J2_jump', 'J4_', 'J2_call'))]
    ext = [r for r in by['N'] if r[0] == 'A4_ext'][0]

    def insn(kind=None):
        """A word, and whether an extender may stand before it."""
        if kind == 'jump':
            r = rng.choice(jumps)
        elif rng.random() < 0.08:
            return rng.getrandbits(32), rng.random() < 0.5
        else:
            r = rng.choice(by['N'])
        return fill(rng, r[2], r[3]), r[4]

    def duplex():
        c = rng.randrange(15)
        lo, hi = DUPLEX[c]
        a = rng.choice(by[lo])
        b = rng.choice(by[hi])
        w = fill(rng, a[2], a[3], 13) | fill(rng, b[2], b[3], 13) << 16
        return w | (c >> 1) << 29 | (c & 1) << 13          # parse bits 00

    out = []
    for _ in range(count):
        n = rng.randint(1, 4)
        shape = rng.random()
        if shape < 0.15:          # two jumps, or a conditional one before another
            ws = [insn('jump'), insn('jump')] + [insn() for _ in range(n - 2)]
            rng.shuffle(ws)
        else:
            ws = [insn() for _ in range(n)]
        # extenders before some (mostly what can be extended)
        k = 0
        while k < len(ws) and len(ws) < 4:
            if rng.random() < (0.3 if ws[k][1] else 0.03):
                ws.insert(k, (fill(rng, ext[2], ext[3]), False))
                k += 1
            k += 1
        ws = [w & ~0xC000 | 0x4000 for w, _ in ws]
        if rng.random() < 0.25 and len(ws) < 4:
            ws.append(duplex())
        else:
            ws[-1] |= 0xC000
        if len(ws) >= 2 and rng.random() < 0.1:
            ws[0] = ws[0] & ~0xC000 | 0x8000                 # end of loop 0
        if len(ws) >= 3 and rng.random() < 0.1:
            ws[1] = ws[1] & ~0xC000 | 0x8000                 # end of loop 1
        out.append(ws)
    return out


def random_check(args):
    os.makedirs(args.out, exist_ok=True)
    rng = random.Random(args.seed)
    pks = packets(rng, args.count)
    src = os.path.join(args.out, 'random.s')
    with open(src, 'w') as f:
        f.write('\t.text\n')
        # after each, a packet of a nop: llvm-objdump's printer keeps
        # whether the last word it printed was an extender across packets,
        # and after a packet it refused that can be one it started again
        # in the middle
        for i, ws in enumerate(pks):
            f.write(f'p{i}:\n' + ''.join(f'\t.word 0x{w:08x}\n' for w in ws)
                    + f'n{i}:\n\t.word 0x{NOP:08x}\n')
    obj = os.path.join(args.out, 'random.o')
    sh(['llvm-mc', '--triple=hexagon', '--filetype=obj', src, '-o', obj])
    theirs, ours = listings(obj, args.out, 'random')
    counts = collections.Counter()
    report = []
    refused = []
    a = 0
    for ws in pks:
        addrs = [a + 4 * k for k in range(len(ws))]
        a += 4 * len(ws) + 4
        t = [theirs.get(x) for x in addrs]
        o = [ours.get(x) for x in addrs]
        tbad = any(x is None or unknown(x) for x in t)
        obad = any(x is None or unknown(x) for x in o)
        words = ' '.join(f'{w:08x}' for w in ws)
        if tbad and obad:
            counts['both refuse'] += 1
        elif tbad:
            counts['only llvm refuses'] += 1
            refused.append((words, o))
        elif obad:
            counts['only ours refuses'] += 1
            report.append(f'only ours refuses  {words}\n    llvm: {" | ".join(t)}\n    ours: {" | ".join(map(str, o))}')
        elif t == o:
            counts['same'] += 1
            counts['words the same'] += len(ws)
            counts['of them with two jumps'] += sum(len(re.findall(r'\b(jump|call)', x)) for x in t) >= 2
        elif all(x == y or n1_extended(x, y) for x, y in zip(t, o)) and any('immext' in x for x in t):
            counts['llvm drops the extender of a compare with -1'] += 1
        else:
            counts['differ'] += 1
            report.append(f'differ  {words}\n' + ''.join(
                f'    llvm: {x}\n    ours: {y}\n' for x, y in zip(t, o) if x != y))
    why = why_refused(args.out, refused)
    for (words, o), w in zip(refused, why):
        if w is None:
            report.append(f'only llvm-objdump refuses, llvm-mc makes the same words of it  {words}\n    ours: {" | ".join(o)}')
    reasons = collections.Counter(w for w in why if w is not None)
    for ln in report[:args.show]:
        print(ln)
    print('only llvm refuses, as llvm-mc says when given our text:')
    for k, v in reasons.most_common():
        print(f'  {v:6d}  {k}')
    accepted = sum(1 for w in why if w is None)
    print('random: ' + ', '.join(f'{k} {v}' for k, v in sorted(counts.items()))
          + f' (of {len(pks)} packets, seed {args.seed})')
    return counts['differ'] == 0 and counts['only ours refuses'] == 0 and accepted == 0


N1 = re.compile(r'(cmp\.(?:eq|gt)\((?:r\d+|r\d+\.new),#-0x1\)\)?; if \(!?p[01]\.new\) jump:n?t |'
                r'if \(!?cmp\.(?:eq|gt)\(r\d+\.new,#-0x1\)\) jump:n?t )0x[0-9a-f]+')


def n1_extended(theirs, ours):
    """The same but for the target of a compare with -1 and jump: LLVM's
    disassembler adds its operand -1 after the target is decoded, so it looks
    for the extended operand one place too far and drops the extender
    (HexagonDisassembler.cpp, the J4_cmp*n1 cases); here it is applied."""
    return N1.sub(r'\1X', theirs) == N1.sub(r'\1X', ours) and N1.search(ours) is not None


def why_refused(out, refused):
    """For each packet only LLVM refuses, what llvm-mc says when it
    assembles the text this decoder gives (it checks the same rules for whole
    packets as the disassembler): the first error, registers made 'R'; None
    when it takes it."""
    if not refused:
        return []
    src = os.path.join(out, 'refused.s')
    with open(src, 'w') as f:
        f.write('\t.text\n')
        for _, o in refused:
            body = '; '.join(re.sub(r'^\{ |\s*\}(\s*:endloop\d+)?$', '', x) for x in o)
            loop = re.search(r':endloop\d+$', o[-1])
            f.write('{ ' + body + ' }' + (' ' + loop.group(0) if loop else '') + '\n')
    r = subprocess.run(['llvm-mc', '--triple=hexagon'] + MCPU + ['--filetype=null', src],
                       capture_output=True, text=True)
    first = {}
    for ln in r.stderr.splitlines():
        m = re.match(r'.*?:(\d+):\d+: error: (.*)$', ln)
        if m:
            first.setdefault(int(m.group(1)) - 2, re.sub(r"`[^']*'", 'R', m.group(2)))
    # What it takes it may take only as other words (a duplex it does not
    # make, the order changed): then it is no case against this decoder.
    taken = [k for k in range(len(refused)) if k not in first]
    if taken:
        src2 = os.path.join(out, 'taken.s')
        with open(src2, 'w') as f:
            f.write('\t.text\n')
            for k in taken:
                f.write(f'q{k}:\n' + open(src).read().splitlines()[k + 1] + '\n')
        obj = os.path.join(out, 'taken.o')
        sh(['llvm-mc', '--triple=hexagon'] + MCPU + ['--filetype=obj', src2, '-o', obj])
        made = collections.defaultdict(list)
        cur = None
        for ln in sh(['llvm-objdump', '-d'] + MCPU + [obj]).splitlines():
            m = re.match(r'^[0-9a-f]+ <q(\d+)>:', ln)
            if m:
                cur = int(m.group(1))
            m = re.match(r'^\s*[0-9a-f]+:\s+(?:[0-9a-f]{2} ){4}\s*([0-9a-f]{8})', ln)
            if m and cur is not None:
                made[cur].append(m.group(1))
        for k in taken:
            if sorted(made[k]) != sorted(refused[k][0].split()):
                first[k] = 'llvm-mc takes the text, as other words'
    return [first.get(k) for k in range(len(refused))]


def main():
    p = argparse.ArgumentParser()
    sub = p.add_subparsers(dest='cmd', required=True)
    c = sub.add_parser('corpus')
    c.add_argument('--out', required=True)
    c.add_argument('--opt', default='O0,O1,O2,O3')
    c.add_argument('--show', type=int, default=30)
    c.add_argument('files', nargs='*')
    r = sub.add_parser('random')
    r.add_argument('--out', required=True)
    r.add_argument('--seed', type=int, default=1)
    r.add_argument('--count', type=int, default=2000)
    r.add_argument('--show', type=int, default=30)
    r.add_argument('--verbose', action='store_true')
    m = sub.add_parser('compare')
    m.add_argument('objdump')
    m.add_argument('ours')
    m.add_argument('--show', type=int, default=30)
    args = p.parse_args()
    if args.cmd == 'corpus':
        ok = corpus(args)
    elif args.cmd == 'random':
        ok = random_check(args)
    else:
        report = []
        s, t = compare(load_objdump(open(args.objdump).read()), load_ours(open(args.ours).read()), report)
        for ln in report[:args.show]:
            print(ln)
        print(f'{s}/{t} words the same')
        ok = s == t
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
