#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Whole images built again from their C: each program of the corpus is
decompiled, all its functions are compiled from that C at once (anamorph
rebuild), and the program must do as before. Where its functions were there
are only jumps to the new ones and traps, so the original's code does not
run, but for what anamorph says it kept: that is counted, with the reason.

Usage (in the flake's shell):
    image.py [--arch x86|arm|a32] [--cc gcc,clang] [--opt O0,O2] [--jobs N] [files...]

What becomes of each build:
    whole      all functions from C, and the program does as before
    small      the same, and the old code of a function too small for a jump
               is still there, for who has its address
    kept       the same, and some functions keep their code
    DIFFERS, NOT BUILT, TIMEOUT, no round trip: wrong
    refused    anamorph made nothing (wrong here: no program of the corpus is
               to be refused)
"""
import argparse
import concurrent.futures as cf
import os
import re
import subprocess
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import replace as rp  # noqa: E402
import run as rt  # noqa: E402

GOOD = ('whole', 'small', 'kept')
NUMBER = re.compile(r'\b(?:0x|sub_)?[0-9a-f]*[0-9][0-9a-f]*\b')


def one(arch, src, cc, opt, out, tool, vectors):
    """What became of a build, why, and why functions were kept."""
    r = rt.one(arch, src, cc, opt, out, tool, vectors)
    name = f'{r["name"]}.{cc}.{opt}'
    if r['status'] != 'ok':
        return name, 'no round trip', r['status'], []
    d = r['dir']
    segs = []
    for line in rt.sh([sys.executable, '-I', rt.ELFIMG, 'segs', os.path.join(d, 'ref')])[1].splitlines():
        v, fs, _ms, _fl, off = line.split()
        segs.append((int(v, 16), int(fs), int(off)))
    base = int(r['base'], 16)
    notes = os.path.join(d, 'image.anamorph.toml')
    if os.path.exists(notes):
        os.remove(notes)
    rt.sh([tool, 'init', notes, arch.isa, 'ref.bin', '--base', hex(base)])
    # (the program's functions are there for sure; the C library's start-up
    # code is not listed, and stays)
    rp.list_functions(notes, os.path.join(d, 'dec'))
    syms = rt.syms(os.path.join(d, 'ref'))
    space = next(v for v, _s, _t, _b, _f, nm in syms if nm == 'rt_space')
    new = os.path.join(d, 'image.bin')
    if os.path.exists(new):
        os.remove(new)
    try:
        rc, o, e = rt.sh([tool, 'rebuild', '--notes', notes, '--out', os.path.join(d, 'image'), '--code', f'{space:#x}:{rp.SPACE:#x}',
                          '--image', new, '--', f'-I{os.path.dirname(rt.FWDEC)}', '-w'], timeout=600)
    except subprocess.TimeoutExpired:
        return name, 'TIMEOUT', 'anamorph rebuild took more than 600 s', []
    if rc:
        lines = (o + e).strip().splitlines() or ['?']
        broken = [l for l in lines if rp.BROKEN.search(l)]
        return name, 'NOT BUILT' if broken else 'refused', (broken or lines)[0].strip()[-170:], []
    ref, old, image = (open(p, 'rb').read() for p in (os.path.join(d, 'ref'), os.path.join(d, 'ref.bin'), new))
    if len(image) != len(old):
        return name, 'DIFFERS', f'the image has {len(image)} bytes, not {len(old)}', []
    rp.put_back(ref, segs, base, old, image, os.path.join(d, 'ref.image'))
    want = open(os.path.join(d, 'ref.out')).read()
    irq = any(nm == 'on_irq' for _v, _s, _t, _b, _f, nm in syms)
    try:
        rc, got, e = rt.sh([*(arch.run_irq if irq else arch.run), os.path.join(d, 'ref.image')], cwd=d, timeout=60)
    except subprocess.TimeoutExpired:
        got = 'timeout'
    if got != want:
        return name, 'DIFFERS', next((f'ref "{a}" new "{b}"' for a, b in zip(want.splitlines(), got.splitlines()) if a != b), 'it ended early'), []
    kept = [NUMBER.sub('N', l.split(': ', 2)[2]) for l in o.splitlines() if l.startswith('kept: ')]
    small = sum(l.startswith('too small') for l in o.splitlines())
    return name, 'kept' if kept else 'small' if small else 'whole', f'{len(kept)} kept, {small} small' if kept or small else '', kept


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--arch', default='x86', choices=['x86', 'arm', 'a32'])
    ap.add_argument('--out', required=True)
    ap.add_argument('--cc', default='gcc,clang')
    ap.add_argument('--opt', default='O0,O1,O2,Os')
    ap.add_argument('--jobs', type=int, default=os.cpu_count() or 4)
    ap.add_argument('--vectors', type=int, default=200)
    ap.add_argument('files', nargs='*')
    a = ap.parse_args()
    tool = rt.find_decompiler()
    os.makedirs(a.out, exist_ok=True)
    arch = rt.ARCHS[a.arch]
    arch.cflags = [*arch.cflags, '-DRT_SPACE']
    files = a.files or rt.corpus('') + rt.corpus(a.arch)
    if a.arch in ('arm', 'a32'):
        files = [f for f in files if not rt.needs_floats(open(f).read())]
    results = []
    with cf.ThreadPoolExecutor(a.jobs) as ex:
        futs = [ex.submit(one, arch, f, cc, o, a.out, tool, a.vectors) for f in files for cc in a.cc.split(',') if cc in arch.compilers for o in a.opt.split(',')]
        for fu in cf.as_completed(futs):
            results.append(fu.result())
    results.sort()
    with open(os.path.join(a.out, 'results.txt'), 'w') as f:
        for name, what, why, _kept in results:
            f.write(f'{name}: {what}{": " + why if why else ""}\n')
    for name, what, why, _kept in results:
        if what not in GOOD:
            print(name, what, why)
    print()
    for why, n in Counter(w for *_x, kept in results for w in kept).most_common(12):
        print(f'kept {n}: {why}')
    c = Counter(what for _n, what, _w, _k in results)
    print('summary: ' + ', '.join(f'{k} {n}' for k, n in c.most_common()) + f' (of {len(results)})')
    sys.exit(0 if results and all(what in GOOD for _n, what, _w, _k in results) else 1)


if __name__ == '__main__':
    main()
