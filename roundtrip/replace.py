#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Functions put back into the image: in each program of the corpus, every
function in turn is replaced by its own decompiled C (anamorph replace), and
the program must do as before. What is refused is counted, with the reason.

Usage (in the flake's shell):
    replace.py [--arch x86|arm|a32|hexagon] [--cc gcc,clang] [--opt O0,O2] [--jobs N] [files...]
    replace.py --arch c28x DIRS...     what run_c28x.py left in its --out

Nothing runs a C28x program. There all functions are replaced, in one image,
and what is in it then is compared with the C by functions_c28x.py. Needs
cl2000 ($C2000_CGT). That image keeps a CRC-32 of its code, in the notes:
after each function it must be right.
"""
import argparse
import concurrent.futures as cf
import os
import re
import struct
import subprocess
import sys
import zlib
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import run as rt  # noqa: E402

SPACE = 0x8000
# What a compiler or a linker says, not anamorph: a refusal is anamorph's
# decision, and C it printed that does not build is a failure.
BROKEN = re.compile(r'\berror:|undefined reference|unresolved symbol|ld returned')


def put_back(ref, segs, base, old, new, path):
    """The program with the image's changes in it."""
    b = bytearray(ref)
    for i, (x, y) in enumerate(zip(old, new)):
        if x != y:
            at = next(off + base + i - v for v, fs, off in segs if v <= base + i < v + fs)
            b[at] = y
    open(path, 'wb').write(b)
    os.chmod(path, 0o755)


def functions_of(d, own):
    return [(v, nm) for v, _s, typ, _b, _f, nm in rt.syms(os.path.join(d, 'ref')) if typ == 2 and nm in own]


def list_functions(notes, dec):
    """The functions the round trip decompiled, in the notes: one that is only
    called through a pointer is found in no other way, and the C may name it."""
    with open(notes, 'a') as f:
        for x in sorted(os.listdir(dec)):
            if x.startswith('0x') and x.endswith('.c'):
                f.write(f'\n[function.{x[:-2]}]\ncomment = "in the round trip"\n')


def one(arch, src, cc, opt, out, tool, vectors):
    """Per function: its name, what became of it, why."""
    r = rt.one(arch, src, cc, opt, out, tool, vectors)
    name = f'{r["name"]}.{cc}.{opt}'
    if r['status'] != 'ok':
        return [(name, 'no round trip', r['status'])]
    d = r['dir']

    segs = []
    for line in rt.sh([sys.executable, '-I', rt.ELFIMG, 'segs', os.path.join(d, 'ref')])[1].splitlines():
        v, fs, _ms, _fl, off = line.split()
        segs.append((int(v, 16), int(fs), int(off)))
    base = int(r['base'], 16)
    notes = os.path.join(d, 'r.anamorph.toml')
    if os.path.exists(notes):
        os.remove(notes)
    rt.sh([tool, 'init', notes, arch.isa, 'ref.bin', '--base', hex(base)])
    list_functions(notes, os.path.join(d, 'dec'))
    ref, old = (open(os.path.join(d, n), 'rb').read() for n in ('ref', 'ref.bin'))
    want = open(os.path.join(d, 'ref.out')).read()
    space = next(v for v, _s, _t, _b, _f, nm in rt.syms(os.path.join(d, 'ref')) if nm == 'rt_space')
    own = {nm for f in ('prog.o', 'rt.o') for _v, _s, typ, _b, _f, nm in rt.syms(os.path.join(d, f)) if typ == 2}
    irq = any(nm == 'on_irq' for nm in own)
    res = []
    for v, nm in sorted(set(functions_of(d, own))):
        v = arch.code(v)
        try:
            rc, o, e = rt.sh([tool, 'replace', '--notes', notes, f'sub_{v:x}', os.path.join(d, 'dec', f'0x{v:x}.c'), '--out', os.path.join(d, 'new.bin'),
                              '--free', f'{space:#x}:{SPACE:#x}', '--', f'-I{os.path.dirname(rt.FWDEC)}', '-w'], timeout=300)
        except subprocess.TimeoutExpired:
            # (one slow function is a result, not the end of the run)
            res.append((f'{name} {nm}', 'TIMEOUT', 'anamorph replace took more than 300 s'))
            continue
        if rc:
            why = e.strip().splitlines()
            broken = BROKEN.search(o + e)
            if broken:
                res.append((f'{name} {nm}', 'NOT BUILT', next(l for l in (o + e).splitlines() if BROKEN.search(l)).strip()[-170:]))
                continue
            res.append((f'{name} {nm}', 'refused', re.sub(r'\b(?:0x|sub_)?[0-9a-f]*[0-9][0-9a-f]*\b', 'N', (why or ['?'])[-1 if 'rror' in e else 0])[:150]))
            continue
        put_back(ref, segs, base, old, open(os.path.join(d, 'new.bin'), 'rb').read(), os.path.join(d, 'ref.new'))
        try:
            rc, got, e = rt.sh([*(arch.run_irq if irq else arch.run), os.path.join(d, 'ref.new')], cwd=d, timeout=60)
        except subprocess.TimeoutExpired:
            rc, got = 1, 'timeout'
        how = 'in place' if 'over the original' in o else 'with a jump'
        bad = next((f'ref "{a}" new "{b}"' for a, b in zip(want.splitlines(), got.splitlines()) if a != b), 'it ended early')
        res.append((f'{name} {nm}', how if got == want else 'DIFFERS', '' if got == want else bad))
    return res


def kept(code):
    """A CRC-32 as the C28x keeps it: low word first, words big-endian."""
    v = zlib.crc32(code)
    return struct.pack('>HH', v & 0xffff, v >> 16)


def one_c28x(d, out, tool):
    """The same for the C28x: each function into the image with those before.
    (Compiled with -O0: functions_c28x.py compares the calls a function makes,
    and with more the compiler makes a loop of a call to itself.)"""
    name = os.path.basename(d.rstrip('/'))
    w = os.path.join(out, name + '.c28x')
    os.makedirs(w, exist_ok=True)
    cgt = os.environ['C2000_CGT']
    env = dict(os.environ, PATH=f'{cgt}/bin:' + os.environ['PATH'], C2000_C_DIR=f'{cgt}/include;{cgt}/lib')
    old = open(os.path.join(d, 'ref.bin'), 'rb').read()
    space = 0x3d8000 + len(old) // 2
    notes = os.path.join(w, 'r.anamorph.toml')
    pad = b'\xff' * 0x7ffc
    open(os.path.join(w, 'now.bin'), 'wb').write(old + pad + kept(old))
    if os.path.exists(notes):
        os.remove(notes)
    rt.sh([tool, 'init', notes, 'C28x', 'now.bin', '--base', '0x3d8000'])
    rc, _o, e = rt.sh([tool, 'checksum', '--notes', notes, 'crc32', '0x3d8000', hex(len(old) // 2), hex(0x3d8000 + (len(old) + len(pad)) // 2)])
    if rc:
        return [(name, 'DIFFERS', 'checksum: ' + e.strip()[-150:])]
    # the functions the round trip decompiled, the driver's too: what a
    # function returns is what its callers read
    list_functions(notes, os.path.join(d, 'dec'))
    res = []
    moved = []
    inner = []
    for f in sorted(x for x in os.listdir(os.path.join(d, 'dec')) if x.startswith('0x')):
        v = int(f[2:-2], 16)
        # (or with what it says to compile with)
        for flag in ('-O0', '--opt_level=off'):
            p = subprocess.run([tool, 'replace', '--notes', notes, f'sub_{v:x}', os.path.join(d, 'dec', f), '--out', os.path.join(w, 'new.bin'),
                                '--free', f'{space:#x}:0x1000', '--', f'-I{os.path.dirname(rt.FWDEC)}', '--float_support=fpu32', flag], capture_output=True, text=True, env=env)
            if '-- --opt_level=off keeps it' not in p.stderr + p.stdout:
                break
        if p.returncode:
            why = [l for l in (p.stderr + p.stdout).splitlines() if l.strip()]
            broken = [l for l in why if BROKEN.search(l)]
            if broken:
                res.append((f'{name} {v:x}', 'NOT BUILT', broken[0].strip()[-170:]))
                continue
            why = next((l for l in why if 'error' in l.lower()), (why or ['?'])[0])
            res.append((f'{name} {v:x}', 'refused', re.sub(r'\b(?:0x|sub_)?[0-9a-f]*[0-9][0-9a-f]*\b', 'N', why)[:150]))
            continue
        os.replace(os.path.join(w, 'new.bin'), os.path.join(w, 'now.bin'))
        now = open(os.path.join(w, 'now.bin'), 'rb').read()
        if now[-4:] != kept(now[:len(old)]):
            res.append((f'{name} {v:x}', 'DIFFERS', 'the checksum is not right'))
            continue
        inner += re.findall(r'^with \S+ at 0x([0-9a-f]+) ', p.stdout, re.M)
        if 'with a jump' in p.stdout:
            moved.append(re.search(r', at 0x([0-9a-f]+), with a jump', p.stdout)[1] + f':{v:x}')
            space += int(re.search(r': (\d+) units', p.stdout)[1])
        res.append((f'{name} {v:x}', 'in place' if 'over the original' in p.stdout else 'with a jump', ''))
    # (for isa/c28x/tools/time_c28x.py, which runs the test again)
    open(os.path.join(w, 'functions.args'), 'w').write(' '.join([*[x for m in moved for x in ('--moved', m)], *[x for i in inner for x in ('--inner', i)]]))
    p = subprocess.run([sys.executable, '-I', os.path.join(rt.HERE, 'functions_c28x.py'), os.path.join(w, 'now.bin'), '--base', '0x3d8000',
                        '--dec', os.path.join(d, 'dec'), '--jobs', '1', '--tests', '60', *[x for m in moved for x in ('--moved', m)], *[x for i in inner for x in ('--inner', i)]], capture_output=True, text=True, env=dict(os.environ, ANAMORPH=tool))
    differs = [l for l in p.stdout.splitlines() if 'DIFFERS' in l]
    if 'summary' not in p.stdout:
        differs = [p.stderr[-200:]]
    return res + [(name, 'DIFFERS', l) for l in differs]


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--arch', default='x86', choices=[*sorted(rt.ARCHS), 'c28x'])
    ap.add_argument('--out', default='/tmp/replace')
    ap.add_argument('--cc', default='gcc,clang')
    ap.add_argument('--opt', default='O0,O1,O2,Os')
    ap.add_argument('--jobs', type=int, default=os.cpu_count() or 4)
    ap.add_argument('--vectors', type=int, default=200)
    ap.add_argument('files', nargs='*')
    a = ap.parse_args()
    tool = rt.find_decompiler()
    os.makedirs(a.out, exist_ok=True)
    if a.arch == 'c28x':
        # (run_c28x.py --ffc leaves out the programs that do not divide)
        there = [d for d in a.files if os.path.exists(os.path.join(d, 'ref.bin'))]
        with cf.ThreadPoolExecutor(a.jobs) as ex:
            report([r for rs in ex.map(lambda d: one_c28x(d, a.out, tool), there) for r in rs], a.out)
    arch = rt.ARCHS[a.arch]
    arch.cflags = [*arch.cflags, '-DRT_SPACE']
    files = a.files or rt.corpus('') + rt.corpus(a.arch)
    if a.arch in ('arm', 'a32'):
        files = [f for f in files if not rt.needs_floats(open(f).read())]
    results = []
    with cf.ThreadPoolExecutor(a.jobs) as ex:
        futs = [ex.submit(one, arch, f, cc, o, a.out, tool, a.vectors) for f in files for cc in a.cc.split(',') if cc in arch.compilers for o in a.opt.split(',')]
        for fu in cf.as_completed(futs):
            results += fu.result()
    report(results, a.out)


def report(results, out):
    with open(os.path.join(out, 'results.txt'), 'w') as f:
        for who, what, why in sorted(results):
            f.write(f'{who}: {what}{": " + why if why else ""}\n')
    for who, what, why in sorted(results):
        if what in ('DIFFERS', 'TIMEOUT', 'NOT BUILT', 'no round trip'):
            print(who, what, why)
    print()
    for why, n in Counter(w for _, what, w in results if what == 'refused').most_common(12):
        print(f'refused {n}: {why}')
    c = Counter(what for _, what, _ in results)
    print('summary: ' + ', '.join(f'{k} {n}' for k, n in c.most_common()) + f' (of {len(results)})')
    sys.exit(1 if c['DIFFERS'] or c['TIMEOUT'] or c['NOT BUILT'] or c['no round trip'] else 0)


if __name__ == '__main__':
    main()
