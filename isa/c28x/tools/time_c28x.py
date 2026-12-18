#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""How much longer the C28x image built from the decompiled C takes than the
original, as roundtrip/time.py says it for x86-64 and ARM. There is no
emulator of the C28x: the lifted instructions of each image are run as
functions_c28x.py runs them, each instruction counted with the cycles
SPRU430 gives it (isa/c28x/tools/c28x_cycles.json), and a function's own
cycles in the new image are divided by the original's, from the same inputs.
The worst come first.

And the accesses to devices: the same in number and order (else it is said),
and between two that come one after the other, how many instructions and
cycles there are in the original and in the new image.

Usage (in the flake's shell, after run_c28x.py --out DIR and
replace.py --arch c28x --out NEW DIR/*):

    time_c28x.py --new NEW [--tests N] [--top N] [--jobs N] [--out W] DIR/*

What is assumed: no wait states (memory and devices answer at once), no
stalls of the pipeline (a register written just before it is used as an
address), what a call out of the image takes is not counted (the same for
both), and an interrupt never comes. A cycle count of the lifted code is of
the code as the lifter reads it: where the lifter is wrong, so is the count.
"""
import argparse
import collections
import concurrent.futures as cf
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
TOP = os.path.dirname(os.path.dirname(os.path.dirname(HERE)))
sys.path.insert(0, os.path.join(TOP, 'roundtrip'))
import functions_c28x as fc  # noqa: E402
import run as common  # noqa: E402

BASE = 0x3d8000
UNC = 0xf
# What ends a block: a jump or a return (a call does not).
ENDS = {'B', 'BF', 'SB', 'SBF', 'LB', 'BANZ', 'BAR', 'XB', 'XBANZ', 'LRET', 'LRETE', 'LRETR', 'IRET', 'XRET', 'XRETC', 'RET', 'RETE', 'FFC',
        'TRAP', 'INTR'}


def table():
    """syntax -> cycles, from c28x_cycles.json."""
    return {e['syntax']: e['cycles'] for e in json.load(open(os.path.join(HERE, 'c28x_cycles.json')))}


CYCLES = table()


def listing(tool, image, base):
    """address -> (syntax, words, raw words, the jump's goal or None)."""
    out = {}
    text = subprocess.run([tool, 'disasm', 'C28x', image, '--base', hex(base)], capture_output=True, text=True, check=True).stdout
    for line in text.splitlines():
        m = re.match(r'([0-9a-f]{8}):\s+((?:[0-9a-f]{4} )+)\s*(.*?) ; (.*)$', line)
        if m:
            raw = [int(w, 16) for w in m[2].split()]
            goal = re.search(r'-> 0x([0-9a-f]+)', m[3])
            # (what is after the syntax: a note, "; switch, N cases")
            out[int(m[1], 16)] = (m[4].split(' ; ')[0].strip(), len(raw), raw, int(goal[1], 16) if goal else None)
    return out


def cost(syntax, raw):
    """(cycles, instructions; taken, not taken) of one instruction as the
    lifter has it: RPT and what it repeats are one."""
    if syntax.startswith('RPT #8bit || '):
        n = raw[0] & 0xff
        x = CYCLES.get(syntax[len('RPT #8bit || '):])
        if x is None or 'once' not in x:
            return None
        return 1 + x['once'] + x['per_repeat'] * n, 2, 0, 0
    if syntax.startswith('RPT loc16 || '):
        # (the turns are a block of their own, at the address after it)
        x = CYCLES.get(syntax[len('RPT loc16 || '):])
        if x is None or 'once' not in x:
            return None
        return 4 + x['once'] - x['per_repeat'], 2, 0, 0
    c = CYCLES.get(syntax)
    if c is None:
        return None
    if 'taken' in c:
        cond = raw[0] & 0xf if syntax.split()[0] in ('B', 'SB', 'BF', 'XB', 'XCALL', 'XRETC') else None
        if cond == UNC:
            return c['taken'], 1, 0, 0
        if syntax.split()[0] == 'XCALL':
            return c['not_taken'], 1, 0, 0
        return 0, 1, c['taken'], c['not_taken']
    return c['once'], 1, 0, 0


def blocks(path):
    """The blocks of lifted.c: [(function, address, label line, [statement lines], terminator)]."""
    out, cur, f = [], None, None
    lines = open(path).read().splitlines()
    for i, l in enumerate(lines, 1):
        if m := re.match(r'void f_([0-9a-f]+)\(void\)$', l):
            f = int(m[1], 16)
        elif m := re.match(r' L_([0-9a-f]+): BLOCK;$', l):
            cur = [f, int(m[1], 16), i, [], None]
            out.append(cur)
        elif cur and l.startswith('  '):
            if re.match(r'  (return;|goto |if \(.*\) goto L_\w+; else goto|switch |HOLE\("end"\))', l) and i < len(lines) and not lines[i].startswith('  '):
                cur[4] = l.strip()
                cur = None
            else:
                cur[3].append((i, l.strip()))
        elif l == '}':
            cur = None
    return out


def per_instruction(tool, image, base, addresses, d):
    """From each instruction to the end of its block, what it lifts to:
    lifted with every instruction an entry. address -> [statements]."""
    args = [x for a in sorted(addresses) for x in ('--func', hex(a))]
    rsp = os.path.join(d, 'each.c')
    p = subprocess.run([tool, 'lifted', 'C28x', image, '--base', hex(base), *args], capture_output=True, text=True)
    if p.returncode:
        return {}
    open(rsp, 'w').write(p.stdout)
    return {a: [s for _i, s in ss] for f, a, _l, ss, _t in blocks(rsp) if f == a}


def make_table(tool, image, base, d):
    """time.table for functions_c28x.c, from d/lifted.c. Returns what could
    not be counted, by why."""
    insns = listing(tool, image, base)
    bs = blocks(os.path.join(d, 'lifted.c'))
    line_of = {}
    for f, a, line, _ss, _t in bs:
        line_of[(f, a)] = line
    starts = collections.defaultdict(set)
    for f, a, *_ in bs:
        starts[f].add(a)
    # the instructions of each block
    of_block, every = {}, set()
    for f, a, line, ss, term in bs:
        run, at = [], a
        while at in insns:
            syntax, n, raw, goal = insns[at]
            run.append(at)
            if syntax.split()[0] in ENDS or syntax.startswith(('RPT loc16 ||', 'LOOPZ', 'LOOPNZ')):
                break
            at += n
            if at in starts[f]:
                break
        of_block[line] = run
        every.update(run)
    alone = per_instruction(tool, image, base, every, d)
    out, missing = [], collections.Counter()
    for f, a, line, ss, term in bs:
        run = of_block[line]
        if a not in insns:
            # inside an instruction: a turn of RPT loc16 || x (one block a
            # turn, after RPT), or what a conditional one does if it does
            # (counted with it)
            inside = next((b for b in range(a - 1, a - 4, -1) if b in insns and b + insns[b][1] > a), None)
            if inside is None:
                missing['a block not at an instruction'] += 1
            rpt = insns[inside][0] if inside is not None else ''
            x = rpt.startswith('RPT loc16 || ') and CYCLES.get(rpt[len('RPT loc16 || '):])
            out.append(f'B {line} {x["per_repeat"] if x else 0} 0 0 0 0')
            continue
        total = ins = 0
        taken = not_taken = taken_line = 0
        stmt_at = []       # (cycles, instructions) before each instruction, with its statements
        for j, at in enumerate(run):
            syntax, n, raw, goal = insns[at]
            c = cost(syntax, raw)
            if c is None:
                missing[syntax] += 1
                c = (1, 1, 0, 0)
            # (its own: those from it on, but for those from the next on)
            mine, rest = alone.get(at), alone.get(run[j + 1]) if j + 1 < len(run) else []
            if mine is not None and rest is not None and len(rest) <= len(mine) and mine[len(mine) - len(rest):] == rest:
                mine = mine[:len(mine) - len(rest)]
            else:
                mine = None
            stmt_at.append((total, ins, mine))
            total, ins = total + c[0], ins + c[1]
            if c[2] or c[3]:
                if term and term.startswith('if ') and goal is not None and (f, goal) in line_of:
                    taken, not_taken, taken_line = c[2], c[3], line_of[(f, goal)]
                elif term and term.startswith('goto ') and goal is not None and term == f'goto L_{goal:x};':
                    total += c[2]
                else:
                    total += c[3]
        out.append(f'B {line} {total} {ins} {taken_line} {taken} {not_taken}')
        # each statement: what is before its instruction. The block's
        # statements are those of its instructions, in order; where they
        # are not, the statements are counted from the block's start.
        k, ok = 0, True
        texts = [s for _i, s in ss]
        for j, (tc, ti, mine) in enumerate(stmt_at):
            if mine is None:
                ok = False
                break
            if j == len(stmt_at) - 1:
                # (alone, a jump to another entry is a call to it: more at the end)
                mine = mine[:len(texts) - k]
            if texts[k:k + len(mine)] != mine:
                ok = False
                break
            # (after the last, the end of a block RPTB repeats: its count)
            n = len(texts) - k if j == len(stmt_at) - 1 else len(mine)
            for i, _s in ss[k:k + n]:
                out.append(f'S {i} {tc} {ti}')
            k += n
        if not ok or k != len(ss):
            missing['statements not matched to instructions'] += 1
            if os.environ.get('TIME_C28X_WHY'):
                print(f'{image} {a:#x}: statements not matched', file=sys.stderr)
    open(os.path.join(d, 'time.table'), 'w').write('\n'.join(out) + '\n')
    return missing


def tested(d, dec):
    """The functions the test program has, and what each takes in registers."""
    good = re.findall(r'\{ 0x([0-9a-f]+), drive_', open(os.path.join(d, 'drives.c')).read())
    head = open(os.path.join(d, 'host.h')).read()
    protos = {m[1]: (m[0], m[2]) for m in fc.PROTOTYPE.findall(head)}
    for n in os.listdir(dec):
        if re.fullmatch(r'0x[0-9a-f]+\.c', n):
            protos.update({m[1]: (m[0], m[2]) for m in fc.PROTOTYPE.findall(open(os.path.join(dec, n)).read())})
    return {f: ','.join([''] + [f'{reg}={(1 << bits) - 1 << at:x}' for _n, _t, _p, reg, at, bits in fc.parameters(protos[f][1]) if reg] + ['']) for f in good}


def measure(tool, image, dec, d, tests, jobs, extra):
    """Per function: {test: (end, own cycles, own instructions, cycles, instructions, [events])}."""
    os.makedirs(d, exist_ok=True)
    p = subprocess.run([sys.executable, '-I', os.path.join(TOP, 'roundtrip', 'functions_c28x.py'), image, '--base', hex(BASE), '--dec', dec,
                        '--out', d, '--tests', str(tests), '--jobs', str(jobs), *extra], capture_output=True, text=True, env=dict(os.environ, ANAMORPH=tool))
    if not os.path.exists(os.path.join(d, 'test')):
        return None, p.stdout + p.stderr[-500:], {}
    missing = make_table(tool, image, BASE, d)
    takes = tested(d, dec)

    def one(f):
        out = os.path.join(d, f'{f}.time')
        try:
            subprocess.run(['./test', image, hex(BASE), f, str(tests), takes[f]], cwd=d, capture_output=True, timeout=300,
                           env=dict(os.environ, RT_TIME=os.path.join(d, 'time.table'), RT_TIME_OUT=out))
        except subprocess.TimeoutExpired:
            return f, {}
        runs, cur = {}, None
        for line in open(out) if os.path.exists(out) else []:
            if line.startswith('test '):
                t, rest = line[5:].split(' ', 1)
                end, nums = rest.rsplit('|', 1)
                cur = runs[int(t)] = (end, *map(int, nums.split()), [])
            elif cur:
                kind, at, bits, cyc, ins = line.split()
                cur[5].append((kind, int(at, 16), int(bits), int(cyc), int(ins)))
        return f, runs
    with cf.ThreadPoolExecutor(jobs) as ex:
        return dict(ex.map(one, sorted(takes))), p.stdout, missing


def spacing(name, f, a, b, notes):
    """The accesses to devices one after the other: (in the original, in the new) instructions and cycles between them."""
    da = [e for e in a if e[0] in ('read', 'write')]
    db = [e for e in b if e[0] in ('read', 'write')]
    if [e[:3] for e in da] != [e[:3] for e in db]:
        notes['not the same accesses'] += 1
        return []
    notes['the same accesses'] += 1
    return [(name, f, x[:3], x2[:3], x2[4] - x[4], y2[4] - y[4], x2[3] - x[3], y2[3] - y[3])
            for x, y, x2, y2 in zip(da, db, da[1:], db[1:])]


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--new', required=True, help='what replace.py --arch c28x left in its --out')
    ap.add_argument('--out', help='where the test programs are made (default: NEW/time)')
    ap.add_argument('--tests', type=int, default=60)
    ap.add_argument('--top', type=int, default=20)
    ap.add_argument('--jobs', type=int, default=os.cpu_count() or 4)
    ap.add_argument('dirs', nargs='+')
    a = ap.parse_args()
    tool = common.find_decompiler()
    work = os.path.abspath(a.out or os.path.join(a.new, 'time'))
    rows, gaps, notes, missing, ends = [], [], collections.Counter(), collections.Counter(), collections.Counter()
    # (a function replace.py refused is the original's code in both)
    put = set()
    for line in open(os.path.join(a.new, 'results.txt')) if os.path.exists(os.path.join(a.new, 'results.txt')) else []:
        if m := re.match(r'(\S+) ([0-9a-f]+): (in place|with a jump)$', line.strip()):
            put.add((m[1], m[2]))
    for d in a.dirs:
        d = os.path.abspath(d.rstrip('/'))
        name = os.path.basename(d)
        new = os.path.join(os.path.abspath(a.new), name + '.c28x')
        if not os.path.exists(os.path.join(new, 'now.bin')):
            print(f'{name}: no new image ({new}/now.bin)')
            continue
        extra = open(os.path.join(new, 'functions.args')).read().split() if os.path.exists(os.path.join(new, 'functions.args')) else []
        got = {}
        for side, image, x in (('orig', os.path.join(d, 'ref.bin'), []), ('new', os.path.join(new, 'now.bin'), extra)):
            runs, said, miss = measure(tool, image, os.path.join(d, 'dec'), os.path.join(work, f'{name}.{side}'), a.tests, a.jobs, x)
            if runs is None:
                print(f'{name} ({side}): not built: {said.strip()[-300:]}')
                break
            missing.update(miss)
            got[side] = runs
        else:
            for f in sorted(set(got['orig']) & set(got['new'])):
                if (name, f) not in put:
                    ends['functions not put back'] += 1
                    continue
                o, n = got['orig'][f], got['new'][f]
                both = [t for t in o if t in n and o[t][0] == n[t][0] == 'returns']
                ends['tests where both return'] += len(both)
                ends['tests where not'] += len(set(o) | set(n)) - len(both)
                if not both:
                    continue
                ca, cb = sum(o[t][1] for t in both), sum(n[t][1] for t in both)
                ia, ib = sum(o[t][2] for t in both), sum(n[t][2] for t in both)
                wa, wb = sum(o[t][3] for t in both), sum(n[t][3] for t in both)
                if ca:
                    rows.append((f'{name} 0x{f}', ca, cb, ia, ib, wa, wb))
                for t in both:
                    gaps += spacing(name, f, o[t][5], n[t][5], notes)
    rows.sort(key=lambda r: -r[2] / r[1])
    for name, ca, cb, *_ in rows[:a.top]:
        print(f'{cb / ca:6.2f}  {ca:9d} {cb:9d}  {name}')
    if rows:
        ratios = sorted(cb / ca for _n, ca, cb, *_ in rows)
        print(f'summary: {len(rows)} functions, median {ratios[len(ratios) // 2]:.2f}, worst {ratios[-1]:.2f}, '
              f'all together {sum(r[2] for r in rows) / sum(r[1] for r in rows):.2f} (cycles, SPRU430)')
        print(f'instructions: all together {sum(r[4] for r in rows) / max(1, sum(r[3] for r in rows)):.2f}; '
              f'cycles with what each calls: {sum(r[6] for r in rows) / max(1, sum(r[5] for r in rows)):.2f}')
        # (run_c28x.py's directories end in the original's -O: the new is -O0)
        by = collections.defaultdict(lambda: [0, 0, 0])
        for r in rows:
            o = by[r[0].split()[0].rsplit('.', 1)[-1]]
            o[0], o[1], o[2] = o[0] + 1, o[1] + r[1], o[2] + r[2]
        if len(by) > 1:
            print('by what the original was compiled with: ' + ', '.join(f'{k} {n} functions {b / a:.2f}' for k, (n, a, b) in sorted(by.items())))
    print('tests: ' + ', '.join(f'{k} {n}' for k, n in ends.most_common()))
    if missing:
        print('not counted as SPRU430 has it: ' + ', '.join(f'{k} {n}' for k, n in missing.most_common(8)))
    # accesses to devices, one after the other
    print('accesses to devices: ' + ', '.join(f'{k} {n} tests' for k, n in notes.most_common()))
    if gaps:
        uniq = {}
        for g in gaps:
            uniq.setdefault((g[0], g[1], g[2][1], g[3][1], g[4], g[5]), g)
        pairs = list(uniq.values())
        same = sum(1 for g in pairs if g[4] == g[5])
        more = sorted((g for g in pairs if g[5] > g[4]), key=lambda g: -(g[5] - g[4]))
        print(f'between two accesses one after the other ({len(pairs)} pairs, each only once): the same instructions {same}, '
              f'more {len(more)}, fewer {sum(1 for g in pairs if g[5] < g[4])}')
        next_to = [g for g in pairs if g[4] <= 1]
        print(f'  next to each other in the original (the same or the next instruction): {len(next_to)}, '
              f'still so in the new: {sum(1 for g in next_to if g[5] <= 1)}')
        by = collections.defaultdict(list)
        for g in more:
            by[(g[0], g[1])].append(g)
        for (name, f), gs in sorted(by.items(), key=lambda kv: -(kv[1][0][5] - kv[1][0][4]))[:a.top]:
            _n, _f, x, y, ia, ib, ca, cb = gs[0]
            print(f'  {name} 0x{f}: {len(gs)} more, the most: {x[0]} {x[1]:#x} then {y[0]} {y[1]:#x}: instructions {ia} -> {ib}, cycles {ca} -> {cb}')


if __name__ == '__main__':
    main()
