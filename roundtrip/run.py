#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Round-trip test of the decompiler on x86-64 and ARM (Cortex-M3).

For every corpus program, compiler (gcc, clang) and optimisation level:

  1. build the program with a generated driver (driver.c: rt_drive calls
     test function number rt_sel on rt_in0..3, result in rt_sink) and the
     harness: the reference executable `ref`;
  2. flatten `ref` and decompile every function of the program, the driver
     and rt.c with anamorph decompile;
  3. compile the decompiled C with the same harness (-DDEC): `dec`. It maps
     ref's segments at their original addresses before running;
  4. run both and compare: each test function on the same inputs, its
     result and a hash of all the program's variables after each call.

The driver lives in its own file, so the test functions are called for
real (not inlined) and the decompiler sees their call sites, as it would
in firmware.

On ARM both programs are built for the Cortex-M3 and run under qemu-arm, so
the decompiled C has 32-bit pointers as the original did. Needs
arm-none-eabi-gcc (with newlib for v7-M) and qemu-arm; `nix develop` has them.

    run.py [--arch x86|arm] [--out DIR] [--cc gcc,clang] [--opt O0,O1,O2,Os] [--jobs N] [files...]

Prints one line per build and a summary table. Exit status 0 when every
build round-trips.
"""
import argparse
import concurrent.futures as cf
import os
import re
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
DISASM = os.path.dirname(HERE)
ELFIMG = os.path.join(DISASM, 'tools', 'elfimg.py')

# the helpers the decompiler's C uses (shl64, sar64, sext_if, ...)
FWDEC = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'include', 'fwdec.h')
CFLAGS = ['-std=c11', '-fno-pie', '-mgeneral-regs-only', '-fno-stack-protector',
          '-fcf-protection=none', '-fno-asynchronous-unwind-tables', '-w']
ARM_CFLAGS = ['-std=c11', '-mcpu=cortex-m3', '-mthumb', '-ffreestanding', '-fno-asynchronous-unwind-tables', '-w']
ARM_GCC = ['arm-none-eabi-gcc', '-mcpu=cortex-m3', '-mthumb']


class X86:
    isa = 'X86_64'
    compilers = {'gcc': ['gcc'], 'clang': ['clang']}
    cflags = CFLAGS
    cc = ['gcc']                   # builds the decompiled C
    link_ref = ['-no-pie']
    helpers = []
    link_dec = ['-no-pie', '-Wl,-Ttext-segment=0x20000000']
    run = []
    code = staticmethod(lambda v: v)


class Arm:
    isa = 'Thumb2'
    # (an unwrapped clang: nixpkgs' wrapper adds flags for the host)
    compilers = {'gcc': ARM_GCC,
                 'clang': [os.environ.get('ARM_CLANG', 'clang'), '--target=armv7m-none-eabi', '-mcpu=cortex-m3', '-mthumb']}
    cflags = ARM_CFLAGS
    cc = ARM_GCC
    # laid out as the STM32 is: code in flash, variables in RAM. The
    # decompiled program goes elsewhere and maps the original there (below
    # qemu's stack: newlib's heap grows up towards it).
    link_ref = ['--specs=nano.specs', '--specs=rdimon.specs', '-Wl,--section-start=.init=0x08000000',
                '-Wl,-Ttext=0x08001000', '-Wl,-Tdata=0x20000000']
    link_dec = ['--specs=nano.specs', '--specs=rdimon.specs', '-Wl,--section-start=.init=0x30000000',
                '-Wl,-Ttext=0x30001000', '-Wl,-Tdata=0x38000000']
    helpers = ['-lgcc']            # those the program calls, right after it
    run = ['qemu-arm', '-cpu', 'cortex-m3']
    code = staticmethod(lambda v: v & ~1)      # (a function symbol has the Thumb bit)


ARCHS = {'x86': X86, 'arm': Arm}
PROTO = re.compile(r'^(u?int(?:8|16|32)_t|void)\s+(t_\w+)\s*\(([^)]*)\)', re.M)


def sh(cmd, cwd=None, timeout=120):
    p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout)
    return p.returncode, p.stdout, p.stderr


def protos(src):
    out = []
    for ret, name, params in PROTO.findall(src):
        ps = [] if params.strip() in ('', 'void') else [p.strip() for p in params.split(',')]
        out.append((ret, name, [p.rsplit(None, 1)[0] if ' ' in p else p for p in ps], params))
    return out


def driver(tests):
    lines = ['#include <stdint.h>']
    for ret, name, _types, params in tests:
        lines.append(f'{ret} {name}({params});')
    lines += ['volatile uint32_t rt_sel, rt_in0, rt_in1, rt_in2, rt_in3, rt_sink;',
              'void rt_drive(void)', '{',
              '    uint32_t a0 = rt_in0, a1 = rt_in1, a2 = rt_in2, a3 = rt_in3;',
              '    switch (rt_sel) {']
    for i, (ret, name, types, _p) in enumerate(tests):
        args = ', '.join(f'({t})a{k}' for k, t in enumerate(types))
        if ret == 'void':
            lines.append(f'    case {i}: {name}({args}); rt_sink = 0; break;')
        else:
            lines.append(f'    case {i}: rt_sink = (uint32_t){name}({args}); break;')
    lines += ['    }', '}', '']
    return '\n'.join(lines)


def syms(path):
    rc, out, err = sh([sys.executable, '-I', ELFIMG, 'syms', path])
    res = []
    for line in out.splitlines():
        v, size, typ, bind, fname, name = line.split(' ', 5)
        res.append((int(v, 16), int(size), int(typ), int(bind), fname, name))
    return res


def one(arch, src, cc, opt, out, decompiler, nvec):
    name = os.path.splitext(os.path.basename(src))[0]
    d = os.path.join(out, f'{name}.{cc}.{opt}')
    shutil.rmtree(d, ignore_errors=True)
    os.makedirs(d)
    res = {'name': name, 'cc': cc, 'opt': opt, 'dir': d, 'gotos': 0, 'todo': 0}

    def fail(stage, msg=''):
        res['status'] = stage
        res['msg'] = msg.strip().splitlines()[0][:160] if msg.strip() else ''
        return res

    text = open(src).read()
    tests = protos(text)
    if not tests:
        return fail('no-tests')
    shutil.copy(src, os.path.join(d, 'prog.c'))
    shutil.copy(os.path.join(HERE, 'rt.c'), os.path.join(d, 'rt.c'))
    shutil.copy(os.path.join(HERE, 'harness.c'), os.path.join(d, 'harness.c'))
    open(os.path.join(d, 'driver.c'), 'w').write(driver(tests))

    # 1. reference
    # rt.c must not have its loops turned back into calls to itself
    rt_extra = ['-fno-builtin'] + (['-fno-tree-loop-distribute-patterns'] if cc == 'gcc' else [])
    for f, extra in (('prog', []), ('driver', []), ('rt', rt_extra)):
        rc, _o, e = sh([*arch.compilers[cc], f'-{opt}', *arch.cflags, *extra, '-c', f'{f}.c', '-o', f'{f}.o'], cwd=d)
        if rc:
            return fail('ref-compile', e)
    names = {}
    for f in ('prog', 'driver', 'rt'):
        for v, size, typ, bind, fname, nm in syms(os.path.join(d, f + '.o')):
            if typ in (1, 2):
                names.setdefault(f, set()).add((nm, typ, bind))
    linker = arch.cc if arch is Arm else arch.compilers[cc]
    link = [*linker, '-O1', *arch.link_ref, 'prog.o', 'driver.o', 'rt.o', *arch.helpers, 'harness.c', '-o', 'ref']
    rc, _o, e = sh(link, cwd=d)
    if rc:
        return fail('ref-link', e)
    # symbols of the program's own files, at their addresses in ref
    files = {'prog.c', 'driver.c', 'rt.c'}
    own_global = {nm for f in names.values() for (nm, _t, b) in f if b != 0}
    own_local = {(nm, f + '.c') for f, s in names.items() for (nm, _t, b) in s if b == 0}
    funcs, objs = [], []
    for v, size, typ, bind, fname, nm in syms(os.path.join(d, 'ref')):
        mine = (bind != 0 and nm in own_global) or (bind == 0 and fname in files and (nm, fname) in own_local)
        if not mine:
            continue
        if typ == 2:
            funcs.append((arch.code(v), nm))
        elif typ == 1 and size > 0:
            objs.append((v, size, nm))
    addr = {nm: v for v, _s, nm in objs}
    segs, writable = [], []
    rc, o, e = sh([sys.executable, '-I', ELFIMG, 'segs', os.path.join(d, 'ref')])
    for line in o.splitlines():
        v, fs, ms, fl, off = line.split()
        segs.append((int(v, 16), int(fs), int(ms), int(off)))
        if int(fl) & 2:
            writable.append((int(v, 16), int(v, 16) + int(ms)))
    # only variables can change: constant tables are not snapshotted
    objs = [o for o in objs if any(lo <= o[0] < hi for lo, hi in writable)]
    drive = dict((nm, v) for v, nm in funcs)['rt_drive']

    t = [f'TESTS {len(tests)}', f'VECTORS {nvec}', f'REF {os.path.join(d, "ref")}']
    t += [f'G {v:x} {s}' for v, s, _nm in sorted(objs)]
    for k, nm in (('SEL', 'rt_sel'), ('IN0', 'rt_in0'), ('IN1', 'rt_in1'),
                  ('IN2', 'rt_in2'), ('IN3', 'rt_in3'), ('SINK', 'rt_sink')):
        t.append(f'{k} {addr[nm]:x}')
    t += [f'SEG {v:x} {fs} {ms} {off}' for v, fs, ms, off in segs]
    open(os.path.join(d, 'table.txt'), 'w').write('\n'.join(t) + '\n')
    # ENTRIES: every decompiled function's original entry and its new code,
    # so a code pointer the program stores (a table of handlers) still
    # reaches the decompiled function (the harness patches the entries)
    ents = ' '.join(f'X(0x{v:x}, sub_{v:x})' for v, _nm in sorted(funcs))
    open(os.path.join(d, 'drive.h'), 'w').write(
        f'#define DRIVE_PROTO void sub_{drive:x}(void)\n#define DRIVE_CALL sub_{drive:x}()\n'
        f'#define ENTRIES {ents}\n')
    rc, ref_out, e = sh([*arch.run, os.path.join(d, 'ref')], cwd=d)
    if rc:
        return fail('ref-run', e or ref_out[-200:])

    # 2. decompile
    # On ARM the libraries are in the image too, linked after the harness:
    # the decompiler would analyse all of them. It gets what comes before.
    image_end = [hex(min(v for v, _s, typ, _b, f, _n in syms(os.path.join(d, 'ref')) if f == 'harness.c' and typ == 2) & ~1)
                 ] if arch is Arm else []
    rc, base, e = sh([sys.executable, '-I', ELFIMG, 'image', os.path.join(d, 'ref'), os.path.join(d, 'ref.bin'),
                       *image_end])
    base = base.strip()
    os.makedirs(os.path.join(d, 'dec'))
    # the compiler's own helpers (64-bit division on ARM) are called by
    # address; decompile those too, and whatever they call
    libs = {arch.code(v): nm for v, _s, typ, _b, _f, nm in syms(os.path.join(d, 'ref')) if typ == 2}
    while True:
        args = [decompiler, 'decompile', arch.isa, os.path.join(d, 'ref.bin'), '--base', base, '--out', os.path.join(d, 'dec')]
        for v, _nm in sorted(funcs):
            args += ['--func', hex(v)]
        rc, _o, e = sh(args, timeout=300)
        if rc:
            return fail('decompile', e)
        have = {v for v, _nm in funcs}
        called = {int(x, 16) for v in have
                  for x in re.findall(r'\bsub_([0-9a-f]+)\(', open(os.path.join(d, 'dec', f'0x{v:x}.c')).read())}
        if called <= have:
            break
        funcs += [(v, libs.get(v, '?')) for v in sorted(called - have)]
    bodies, sigs = [], []
    for v, nm in sorted(funcs):
        t = open(os.path.join(d, 'dec', f'0x{v:x}.c')).read()
        bodies.append(f'/* {nm} */\n' + t)
        sigs += [l + ';' for l in t.splitlines() if re.match(r'^(void|uint\d+_t|fw_ret) sub_[0-9a-f]+\(.*\)$', l)]
    dec_c = f'#include <stdint.h>\n#include "{FWDEC}"\n\n' + '\n'.join(sigs) + '\n\n' + '\n'.join(bodies)
    open(os.path.join(d, 'dec.c'), 'w').write(dec_c)
    res['gotos'] = len(re.findall(r'\bgoto\b', dec_c))
    res['todo'] = dec_c.count('TODO')
    res['lines'] = dec_c.count('\n')

    # 3. compile the decompiled program
    gl = sorted(set(re.findall(r'\b((?:g|rom)_([0-9a-f]+))\b', dec_c)))
    defs = [f'-Wl,--defsym,{nm}=0x{g}' for nm, g in gl]
    rc, _o, e = sh([*arch.cc, '-O1', '-std=gnu11', '-w', '-fwrapv', '-fno-strict-aliasing', '-c', 'dec.c', '-o', 'dec.o'], cwd=d)
    if rc:
        err = [l for l in e.splitlines() if 'error' in l]
        return fail('dec-compile', err[0] if err else e)
    rc, _o, e = sh([*arch.cc, '-O1', '-w', '-DDEC', *arch.link_dec, 'dec.o', 'harness.c',
                    '-o', 'dec.exe', *defs], cwd=d)
    if rc:
        err = [l for l in e.splitlines() if 'undefined' in l or 'error' in l]
        return fail('dec-link', err[0] if err else e)

    # 4. compare
    try:
        rc, dec_out, e = sh([*arch.run, os.path.join(d, 'dec.exe')], cwd=d, timeout=60)
    except subprocess.TimeoutExpired:
        return fail('dec-timeout')
    open(os.path.join(d, 'ref.out'), 'w').write(ref_out)
    open(os.path.join(d, 'dec.out'), 'w').write(dec_out)
    if dec_out == ref_out:
        res['status'] = 'ok'
        res['msg'] = ''
        return res
    res['culprits'] = localise(arch, d, funcs, sigs, defs, ref_out)
    rl, dl = ref_out.splitlines(), dec_out.splitlines()
    for i, (a, b) in enumerate(zip(rl, dl)):
        if a != b:
            t = int(a.split()[0])
            if b.startswith('CRASH') or b.startswith('TIMEOUT'):
                return fail('dec-' + b.split()[0].lower(), f'{tests[t][1]}: {b}')
            return fail('mismatch', f'{tests[t][1]}: ref "{a}" dec "{b}"')
    return fail('mismatch', f'output length {len(rl)} vs {len(dl)}' + (f': {dl[len(rl)]}' if len(dl) > len(rl) else (f': {dl[-1]}' if dl else '')))


def localise(arch, d, funcs, sigs, defs, ref_out):
    """Which decompiled functions are wrong on their own: build the program
    with one decompiled function and every other function a trampoline into
    the original machine code (mapped executable at its address)."""
    sig_of = {}
    for l in sigs:
        m = re.match(r'^(void|uint\d+_t|fw_ret) sub_([0-9a-f]+)\((.*)\);$', l)
        if m:
            sig_of[int(m.group(2), 16)] = (m.group(1), m.group(3))
    bad = []
    for v, nm in sorted(funcs):
        parts = ['#include <stdint.h>', f'#include "{FWDEC}"', *sigs]
        for w, _n in sorted(funcs):
            if w == v or w not in sig_of:
                continue
            ret, params = sig_of[w]
            ps = [] if params.strip() == 'void' else [p.strip() for p in params.split(',')]
            names = ', '.join(p.split()[-1] for p in ps)
            types = ', '.join(p.rsplit(None, 1)[0] for p in ps) or 'void'
            call = f'(({ret} (*)({types}))0x{w + (arch is Arm):x})({names})'
            parts.append(f'{ret} sub_{w:x}({params}) {{ {"return " if ret != "void" else ""}{call}; }}')
        parts.append(open(os.path.join(d, 'dec', f'0x{v:x}.c')).read())
        src = os.path.join(d, f'one_{v:x}.c')
        open(src, 'w').write('\n'.join(parts) + '\n')
        exe = os.path.join(d, f'one_{v:x}.exe')
        rc, _o, e = sh([*arch.cc, '-O1', '-std=gnu11', '-w', '-fwrapv', '-fno-strict-aliasing', '-DDEC', '-DHYBRID',
                        *arch.link_dec, src, 'harness.c', '-o', exe, *defs], cwd=d)
        if rc:
            bad.append(nm + '(compile)')
            continue
        try:
            rc, out, _e = sh([*arch.run, exe], cwd=d, timeout=60)
        except subprocess.TimeoutExpired:
            out = 'TIMEOUT'
        if out != ref_out:
            bad.append(nm)
    return bad


def find_decompiler():
    """$ANAMORPH names the executable (the nix check sets it); else cabal's."""
    decompiler = os.environ.get('ANAMORPH', '')
    if not decompiler:
        rc, dec, e = sh(['cabal', 'list-bin', '-v0', '--offline', 'anamorph'], cwd=DISASM)
        decompiler = dec.strip()
        if rc or not os.path.exists(decompiler):
            sys.exit('build anamorph first (cabal build): ' + e)
    return decompiler


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--arch', default='x86', choices=sorted(ARCHS))
    ap.add_argument('--out', default=os.environ.get('RT_OUT', '/tmp/roundtrip'))
    ap.add_argument('--cc', default='gcc,clang')
    ap.add_argument('--opt', default='O0,O1,O2,Os')
    ap.add_argument('--jobs', type=int, default=os.cpu_count() or 4)
    ap.add_argument('--vectors', type=int, default=400)
    ap.add_argument('files', nargs='*')
    a = ap.parse_args()
    files = a.files or sorted(os.path.join(HERE, 'corpus', f) for f in os.listdir(os.path.join(HERE, 'corpus')) if f.endswith('.c'))
    decompiler = find_decompiler()
    os.makedirs(a.out, exist_ok=True)
    jobs = [(f, cc, o) for f in files for cc in a.cc.split(',') for o in a.opt.split(',')]
    results = []
    with cf.ThreadPoolExecutor(a.jobs) as ex:
        futs = {ex.submit(one, ARCHS[a.arch], f, cc, o, a.out, decompiler, a.vectors): (f, cc, o) for f, cc, o in jobs}
        for fu in cf.as_completed(futs):
            f, cc, o = futs[fu]
            try:
                r = fu.result()
            except Exception as exc:          # a harness bug, not a decompiler result
                r = {'name': os.path.basename(f), 'cc': cc, 'opt': o, 'status': 'harness-error', 'msg': repr(exc)[:160],
                     'gotos': 0, 'todo': 0}
            results.append(r)
    results.sort(key=lambda r: (r['name'], r['cc'], r['opt']))
    for r in results:
        cul = ' [' + ','.join(r['culprits']) + ']' if r.get('culprits') else ''
        print(f"{r['name']:28} {r['cc']:5} {r['opt']:3} {r['status']:13} gotos={r['gotos']:<3} {r.get('msg', '')}{cul}")
    from collections import Counter
    c = Counter(r['status'] for r in results)
    print()
    print('summary: ' + ', '.join(f'{k} {v}' for k, v in c.most_common()) + f'  (of {len(results)})')
    print(f"gotos total: {sum(r['gotos'] for r in results)}, TODO total: {sum(r['todo'] for r in results)}")
    by = {}
    for r in results:
        k = (r['cc'], r['opt'])
        by.setdefault(k, Counter())[r['status'] == 'ok'] += 1
    print('ok per build: ' + ', '.join(f"{cc}-{o} {v[True]}/{v[True] + v[False]}" for (cc, o), v in sorted(by.items())))
    sys.exit(0 if c.get('ok', 0) == len(results) else 1)


if __name__ == '__main__':
    main()
