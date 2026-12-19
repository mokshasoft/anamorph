#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""How much longer the decompiled C takes than the original: in what run.py
left (its --out), both programs are run again under qemu with a plugin that
counts the instructions each address ran (count.c), and each function's
count in the decompiled program is divided by the original's. The inputs are
the same: those of the round trip. The worst come first.

Usage (in the flake's shell, after run.py --out DIR):
    time.py --arch x86|arm [--top N] DIR/*

count.c is built with the host's cc against qemu's plugin header
(QEMU_PLUGIN_INCLUDE, and glib's headers: GLIB_CFLAGS). A count is of
instructions, not of time: neither x86 nor a Cortex-M3 runs each instruction
in one cycle. The C28x has no emulator here: isa/c28x/tools/time_c28x.py
counts the cycles of its lifted code instead.
"""
import argparse
import os
import re
import shlex
import subprocess
import sys
from collections import defaultdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import run as rt  # noqa: E402

QEMU = {'x86': ['qemu-x86_64'], 'arm': ['qemu-arm', '-cpu', 'cortex-m3']}


def plugin(out):
    so = os.path.join(out, 'count.so')
    inc = os.environ.get('QEMU_PLUGIN_INCLUDE', '')
    rc, _o, e = rt.sh(['cc', '-shared', '-fPIC', '-O1', *([f'-I{inc}'] if inc else []),
                       *shlex.split(os.environ.get('GLIB_CFLAGS', '')), os.path.join(rt.HERE, 'count.c'), '-o', so])
    if rc:
        sys.exit('count.c: ' + e)
    return so


def counts(arch, so, d, exe, extra=()):
    out = os.path.join(d, exe + '.counts')
    subprocess.run([*QEMU[arch], '-plugin', f'{so},out={out}', *extra, os.path.join(d, exe)], cwd=d,
                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=600)
    got = defaultdict(int)
    for line in open(out):
        a, n = line.split()
        got[int(a, 16)] += int(n)
    return got


def per_function(got, fs):
    """The instructions run in each function: [start, start + size)."""
    starts = sorted(fs)
    total = defaultdict(int)
    for a, n in got.items():
        for s in starts:
            if s <= a < s + fs[s][1]:
                total[fs[s][0]] += n
                break
    return total


def functions(path, keep):
    return {v & ~1: (nm, size) for v, size, typ, _b, _f, nm in rt.syms(path) if typ == 2 and size and keep(nm)}


def one(arch, so, d):
    """Per function of the program: its name, the original's count, the new one's."""
    own = {nm for f in ('prog.o',) if os.path.exists(os.path.join(d, f))
           for _v, _s, typ, _b, _f, nm in rt.syms(os.path.join(d, f)) if typ == 2}
    ref = functions(os.path.join(d, 'ref'), lambda nm: nm in own)
    addr = {nm: v for v, (nm, _s) in ref.items()}
    new = functions(os.path.join(d, 'dec.exe'), lambda nm: re.fullmatch(r'sub_[0-9a-f]+', nm) is not None)
    a = per_function(counts(arch, so, d, 'ref'), ref)
    b = per_function(counts(arch, so, d, 'dec.exe'), new)
    name = os.path.basename(d.rstrip('/'))
    return [(f'{name} {nm}', a[nm], b.get(f'sub_{addr[nm]:x}', 0)) for nm in sorted(a) if a[nm]]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--arch', choices=QEMU, default='x86')
    ap.add_argument('--top', type=int, default=20)
    ap.add_argument('dirs', nargs='+')
    args = ap.parse_args()
    out = os.path.dirname(os.path.abspath(args.dirs[0].rstrip('/')))
    so = plugin(out)
    rows = []
    for d in args.dirs:
        if os.path.exists(os.path.join(d, 'dec.exe')):
            rows += one(args.arch, so, d)
    rows.sort(key=lambda r: -r[2] / r[1])
    for name, a, b in rows[:args.top]:
        print(f'{b / a:6.2f}  {a:9d} {b:9d}  {name}')
    if rows:
        ratios = sorted(b / a for _n, a, b in rows)
        print(f'summary: {len(rows)} functions, median {ratios[len(ratios) // 2]:.2f}, worst {ratios[-1]:.2f}, '
              f'all together {sum(b for *_x, b in rows) / sum(a for _n, a, _b in rows):.2f}')


if __name__ == '__main__':
    main()
