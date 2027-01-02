#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Round-trip test of the decompiler on x86-64, ARM (Cortex-M3, A32) and Hexagon.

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

With --arch a32 the same is done in the ARM instruction set (ARMv7-A,
-marm, under qemu's Cortex-A15): the reference is A32 code, and so is the
decompiled program.

With --arch hexagon both are built by clang for Hexagon (Linux, musl) and
run under qemu-hexagon (`nix develop` has hexagon-clang and qemu-hexagon).
Only clang: --cc gcc builds nothing there.

    run.py [--arch x86|arm|a32|hexagon] [--out DIR] [--cc gcc,clang] [--opt O0,O1,O2,Os] [--jobs N] [--assembly] [files...]

With --assembly the functions are printed as assembly in C: those that can
be.

Prints one line per build and a summary table. Exit status 0 when every
build round-trips.
"""
import argparse
import concurrent.futures as cf
import errno
import os
import re
import shutil
import subprocess
import sys
import time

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
    # (the SysV ABI's: a leaf's frame may lie below the stack pointer, which
    # -fstack-usage does not count; the stack metric allows it)
    red_zone = 128
    link_dec = ['-no-pie', '-Wl,-Ttext-segment=0x20000000']
    # (whether `cc` links the reference too, whatever compiled it: where a
    # compiler has no linker or C library of its own)
    link_with_cc = False
    floats = True                  # its floats are lifted: the programs that need them run
    run = run_irq = []
    code = staticmethod(lambda v: v)
    thumb = False
    # (what blanked code is in the image: no instruction, on any target; a
    # return would say that the libraries' functions do nothing)
    blank = 'ff'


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
    link_with_cc = True
    floats = False                 # (the Cortex-M3 has no FPU; A32's VFP is not lifted yet)
    run = ['qemu-arm', '-cpu', 'cortex-m3']
    # (else a signal comes only between two of qemu's blocks)
    run_irq = [*run, '-one-insn-per-tb']
    code = staticmethod(lambda v: v & ~1)      # (a function symbol has the Thumb bit)
    thumb = True
    blank = '00b6'                 # (0xffffffff is mrc2)


A32_GCC = ['arm-none-eabi-gcc', '-mcpu=cortex-a15', '-marm', '-mfloat-abi=soft']


class A32(Arm):
    """ARMv7-A in the ARM instruction set, laid out as on the Cortex-M3."""
    isa = 'ARMv7A'
    compilers = {'gcc': A32_GCC,
                 'clang': [os.environ.get('ARM_CLANG', 'clang'), '--target=armv7a-none-eabi', '-mcpu=cortex-a15', '-marm', '-mfloat-abi=soft']}
    cflags = ['-std=c11', '-mcpu=cortex-a15', '-marm', '-mfloat-abi=soft', '-ffreestanding', '-fno-asynchronous-unwind-tables', '-w']
    # (links with the libraries in A32, which only the default multilib
    # has: those for ARMv7-A are Thumb)
    cc = ['arm-none-eabi-gcc', '-marm']
    run = ['qemu-arm', '-cpu', 'cortex-a15']
    run_irq = [*run, '-one-insn-per-tb']
    code = staticmethod(lambda v: v)
    thumb = False
    blank = 'ff'


class Hexagon:
    """Hexagon (V68, clang's default), Linux and musl under qemu-hexagon:
    `hexagon-clang` is the dev shell's clang with Qualcomm's sysroot."""
    isa = 'Hexagon'
    compilers = {'clang': ['hexagon-clang']}
    cflags = ['-std=c11', '-fno-asynchronous-unwind-tables', '-w']
    cc = ['hexagon-clang']
    link_ref = ['-static']
    # (the reference is linked from 0x10000 on)
    link_dec = ['-static', '-Wl,--image-base=0x40000000']
    helpers = None                 # compiler-rt's builtins, found by asking clang
    # and the maths library: sqrt is a call (and division in it), which
    # after the harness would be blanked. musl's libm.a is empty, its
    # functions are in libc.a; lld takes from it here what the program
    # calls, and what the harness calls only where the harness asks.
    more_helpers = ['-lc']
    link_with_cc = False
    floats = True
    run = ['qemu-hexagon']
    # (a packet at a time: else a signal is only taken where a translated
    # block ends, the same place in a loop every time)
    run_irq = [*run, '-one-insn-per-tb']
    code = staticmethod(lambda v: v)
    thumb = False
    # the constants (jump tables) are linked before the code: the image
    # starts at them
    image_from_data = True
    blank = 'ff'
    # The decompiled C without hardware loops: clang 21 makes a loop with
    # several exits (a counter, a compare, a goto out) a hardware loop of
    # the wrong count (15_mutual_recursion -Os, t_parity: right at -O0 and
    # at -O1 without them, so the C is not what is wrong).
    cflags_dec = ['-mllvm', '-disable-hexagon-hwloops']
    # Clang 21 makes a 16-bit CRC's loop carry-less multiplies that lose its
    # high byte (bugs/llvm/hexagon-loop-idiom-crc16), and no option turns
    # that off alone: C that got one is compiled without LLVM's passes.
    cc_bug = ('pmpyw', ['-Xclang', '-disable-llvm-passes'])
    # And it puts two loads whose values nobody reads in one packet though
    # their registers overlap (r0 and r1:0), which the CPU refuses
    # (bugs/llvm/hexagon-packet-same-register): C that got a packet LLVM's
    # own disassembler does not know is compiled without packets.
    cc_bad_packet = (['llvm-objdump', '-d'], '<unknown>', ['-mno-packets'])


class Cross:
    """The architectures of nix/cross.nix: Linux, static, under qemu-user.
    GCC links everything, whatever compiled it, so both compilers' programs
    are laid out the same."""
    helpers = None                 # libgcc
    link_with_cc = True
    floats = False                 # (until they are lifted)
    link_ref = []
    link_dec = ['-Wl,-Ttext-segment=0x40000000']
    cflags = ['-std=c11', '-fno-stack-protector', '-fno-asynchronous-unwind-tables', '-w']
    code = staticmethod(lambda v: v)
    thumb = False
    blank = 'ff'


def cross(name, qemu=None):
    """The compilers and the emulator of one of them."""
    run = [f'qemu-{qemu or name}']
    return {'compilers': {'gcc': [f'{name}-gcc'], 'clang': [f'{name}-clang']}, 'cc': [f'{name}-gcc'],
            # (else a signal comes only between two of qemu's blocks)
            'run': run, 'run_irq': [*run, '-one-insn-per-tb']}


class AArch64(Cross):
    isa = 'AArch64'
    locals().update(cross('aarch64'))
    # (no SIMD registers: compilers copy and clear with them)
    cflags = [*Cross.cflags, '-mgeneral-regs-only']
    # (from the original entries a `b` has to reach: 128 MB)
    link_dec = ['-Wl,-Ttext-segment=0x04000000']


class RV32(Cross):
    isa = 'RV32'
    locals().update(cross('riscv32'))
    # (the linker turns accesses near gp into ones relative to it, whose
    # value is the image's: not covered yet)
    link_ref = ['-Wl,--no-relax-gp']


class RV64(RV32):
    isa = 'RV64'
    locals().update(cross('riscv64'))


class X8632(Cross):
    isa = 'X86_32'
    locals().update(cross('i686', 'i386'))
    cflags = [*Cross.cflags, '-mgeneral-regs-only', '-fcf-protection=none']


ARCHS = {
    'a32': A32,
    'aarch64': AArch64,
    'arm': Arm,
    'hexagon': Hexagon,
    'rv32': RV32,
    'rv64': RV64,
    'x86': X86,
    'x86-32': X8632,
}
PROTO = re.compile(r'^(u?int(?:8|16|32)_t|void)\s+(t_\w+)\s*\(([^)]*)\)', re.M)


def sh(cmd, cwd=None, timeout=120):
    # A program just written can be busy for a moment: another thread forked
    # while it was open for writing, and the child holds it until its exec.
    for wait in (0.05, 0.2, 1, 3, None):
        try:
            p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout)
            return p.returncode, p.stdout, p.stderr
        except OSError as e:
            if e.errno != errno.ETXTBSY or wait is None:
                raise
            time.sleep(wait)


def libgcc(cc):
    """The compiler's library of helpers (64-bit division ...), as a file."""
    rc, out, _e = sh([*cc, '-print-libgcc-file-name'])
    return [out.strip()] if rc == 0 and out.strip() else []


def protos(src):
    out = []
    for ret, name, params in PROTO.findall(src):
        ps = [] if params.strip() in ('', 'void') else [p.strip() for p in params.split(',')]
        out.append((ret, name, [p.rsplit(None, 1)[0] if ' ' in p else p for p in ps], params))
    return out


def needs_floats(src):
    """For CPUs that compute with floats themselves."""
    return 'Needs: hardware floats' in src


def needs_doubles(src):
    return 'hardware doubles */' in src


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


def one(arch, src, cc, opt, out, decompiler, nvec, assembly=False):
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
    # (these wait for an interrupt)
    nvec = min(nvec, 40) if 'on_irq(void)' in text else nvec
    if not tests:
        return fail('no-tests')
    shutil.copy(src, os.path.join(d, 'prog.c'))
    shutil.copy(os.path.join(HERE, 'rt.c'), os.path.join(d, 'rt.c'))
    shutil.copy(os.path.join(HERE, 'harness.c'), os.path.join(d, 'harness.c'))
    open(os.path.join(d, 'driver.c'), 'w').write(driver(tests))

    # 1. reference
    cflags = [f for f in arch.cflags if f != '-mgeneral-regs-only'] + ['-fno-math-errno'] if needs_floats(text) else arch.cflags
    # rt.c must not have its loops turned back into calls to itself
    rt_extra = ['-fno-builtin'] + (['-fno-tree-loop-distribute-patterns'] if cc == 'gcc' else [])
    # (prog's frame sizes, -fstack-usage: the stack metric's, 'stack_growth')
    for f, extra in (('prog', [*cflags, '-fstack-usage']), ('driver', cflags), ('rt', [*arch.cflags, *rt_extra])):
        rc, _o, e = sh([*arch.compilers[cc], f'-{opt}', *extra, '-c', f'{f}.c', '-o', f'{f}.o'], cwd=d)
        if rc:
            return fail('ref-compile', e)
    names = {}
    for f in ('prog', 'driver', 'rt'):
        for v, size, typ, bind, fname, nm in syms(os.path.join(d, f + '.o')):
            if typ in (1, 2):
                names.setdefault(f, set()).add((nm, typ, bind))
    linker = arch.cc if arch.link_with_cc else arch.compilers[cc]
    # (the helpers before the harness: the decompiler gets the code before it)
    helpers = (arch.helpers if arch.helpers is not None else libgcc(arch.cc)) + getattr(arch, 'more_helpers', [])
    link = [*linker, '-O1', *(['-fno-reorder-functions'] if 'gcc' in linker[0] else []), *arch.link_ref, 'prog.o', 'driver.o', 'rt.o', *helpers, 'harness.c', '-o', 'ref']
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
    # (a program with an interrupt handler)
    t += [f'IRQ {v:x}' for v, nm in funcs if nm == 'on_irq']
    t += [f'SEG {v:x} {fs} {ms} {off}' for v, fs, ms, off in segs]
    open(os.path.join(d, 'table.txt'), 'w').write('\n'.join(t) + '\n')
    # ENTRIES: every decompiled function's original entry and its new code,
    # so a code pointer the program stores (a table of handlers) still
    # reaches the decompiled function (the harness patches the entries)
    ents = ' '.join(f'X(0x{v:x}, sub_{v:x})' for v, _nm in sorted(funcs))
    open(os.path.join(d, 'drive.h'), 'w').write(
        f'#define DRIVE_PROTO void sub_{drive:x}(void)\n#define DRIVE_CALL sub_{drive:x}()\n'
        f'#define ENTRIES {ents}\n')
    run = arch.run_irq if any(nm == 'on_irq' for _v, nm in funcs) else arch.run
    rc, ref_out, e = sh([*run, os.path.join(d, 'ref')], cwd=d)
    if rc:
        return fail('ref-run', e or ref_out[-200:])

    if decompiler is None:         # (--reference)
        res['status'] = 'ok'
        return res

    # 2. decompile
    # The harness (and on ARM the libraries) is in the image too, after the
    # program: the decompiler would analyse all of it. It gets the code
    # before. (-fno-reorder-functions: else gcc puts main first.)
    code_end = [hex(arch.code(min(v for v, _s, typ, _b, f, _n in syms(os.path.join(d, 'ref')) if f == 'harness.c' and typ == 2)))]
    rc, base, e = sh([sys.executable, '-I', ELFIMG, 'image', os.path.join(d, 'ref'), os.path.join(d, 'ref.bin'),
                       *code_end, '--fill', arch.blank, *(['--from-data'] if getattr(arch, 'image_from_data', False) else [])])
    base = res['base'] = base.strip()
    os.makedirs(os.path.join(d, 'dec'))
    # the compiler's own helpers (64-bit division on ARM) are called by
    # address; decompile those too, and whatever they call
    libs = {arch.code(v): nm for v, _s, typ, _b, _f, nm in syms(os.path.join(d, 'ref')) if typ == 2}
    while True:
        args = [decompiler, 'decompile', arch.isa, os.path.join(d, 'ref.bin'), '--base', base, '--out', os.path.join(d, 'dec')]
        for v, _nm in sorted(funcs):
            args += ['--func', hex(v)]
        rc, _o, e = sh(args + ['--assembly'] * assembly, timeout=300)
        if rc:
            return fail('decompile', e)
        have = {v for v, _nm in funcs}
        called = {int(x, 16) for v in have
                  for x in re.findall(r'\bsub_([0-9a-f]+)\b', open(os.path.join(d, 'dec', f'0x{v:x}.c')).read())}
        if called <= have:
            break
        funcs += [(v, libs.get(v, '?')) for v in sorted(called - have)]
    bodies, sigs = [], []
    for v, nm in sorted(funcs):
        t = function(os.path.join(d, 'dec'), v)
        bodies.append(f'/* {nm} */\n' + t)
        sigs += [l.rstrip(';') + ';' for l in t.splitlines() if re.match(r'^(void|uint\d+_t|float|double|fw_ret) sub_[0-9a-f]+\(.*\);?$', l)]
    structs = struct_defs(bodies)
    dec_c = '#include "dec/image.h"\n\n' + '\n'.join(bodies)
    # the program's stack, where a frame's address escapes
    if os.path.exists(os.path.join(d, 'dec', 'stack.c')):
        dec_c += '\n' + open(os.path.join(d, 'dec', 'stack.c')).read()
    open(os.path.join(d, 'dec.c'), 'w').write(dec_c)
    res['gotos'] = len(re.findall(r'\bgoto\b', dec_c))
    res['todo'] = dec_c.count('TODO')
    res['lines'] = dec_c.count('\n')

    # what must be assembly is, and nothing else
    if not assembly:
        got = {nm for (v, nm), b in zip(sorted(funcs), bodies) if '/* Assembly' in b}
        if got != must_be_assembly(text):
            return fail('form', f'printed as assembly: {", ".join(sorted(got)) or "nothing"}')

    # 3. compile the decompiled program
    gl = sorted(set(re.findall(r'\b((?:g|rom)_([0-9a-f]+))\b', dec_c)))
    defs = [f'-Wl,--defsym,{nm}=0x{g}' for nm, g in gl]
    cc_dec = [*arch.cc, '-O1', '-std=gnu11', '-w', '-fwrapv', '-fno-strict-aliasing', '-fno-delete-null-pointer-checks', '-ffp-contract=off', *getattr(arch, 'cflags_dec', []), f'-I{os.path.dirname(FWDEC)}']
    if hasattr(arch, 'cc_bug'):
        insn, around = arch.cc_bug
        rc, asm, _e = sh([*cc_dec, '-S', 'dec.c', '-o', '-'], cwd=d)
        if rc == 0 and insn in asm:
            cc_dec += around
            res['msg'] = f'(compiled around a bug of the compiler: {insn})'
    rc, _o, e = sh([*cc_dec, '-fstack-usage', '-c', 'dec.c', '-o', 'dec.o'], cwd=d)
    if rc:
        err = [l for l in e.splitlines() if 'error' in l]
        return fail('dec-compile', err[0] if err else e)
    if hasattr(arch, 'cc_bad_packet'):
        objdump, unknown, around = arch.cc_bad_packet
        rc, code, e = sh([*objdump, 'dec.o'], cwd=d)
        if rc:
            return fail('dec-compile', f'{objdump[0]}: {e}')
        if unknown in code:
            rc, _o, e = sh([*cc_dec, *around, '-fstack-usage', '-c', 'dec.c', '-o', 'dec.o'], cwd=d)
            if rc:
                return fail('dec-compile', e)
            res['msg'] = ' '.join([res.get('msg', ''), '(compiled around a bug of the compiler: a packet the CPU refuses)']).strip()
    rc, _o, e = sh([*arch.cc, '-O1', '-w', '-DDEC', *arch.link_dec, 'dec.o', 'harness.c',
                    '-o', 'dec.exe', *defs, '-lm'], cwd=d)
    if rc:
        err = [l for l in e.splitlines() if 'undefined' in l or 'error' in l]
        return fail('dec-link', err[0] if err else e)

    # 4. compare
    try:
        rc, dec_out, e = sh([*run, os.path.join(d, 'dec.exe')], cwd=d, timeout=60)
    except subprocess.TimeoutExpired:
        return fail('dec-timeout')
    open(os.path.join(d, 'ref.out'), 'w').write(ref_out)
    open(os.path.join(d, 'dec.out'), 'w').write(dec_out)
    res['stack'] = stack_growth(d, funcs, getattr(arch, 'red_zone', 0))
    if dec_out == ref_out:
        res['status'] = 'ok'
        res.setdefault('msg', '')
        return res
    res['culprits'] = localise(arch, run, d, funcs, structs, sigs, defs, ref_out)
    rl, dl = ref_out.splitlines(), dec_out.splitlines()
    for i, (a, b) in enumerate(zip(rl, dl)):
        if a != b:
            t = int(a.split()[0])
            if b.startswith('CRASH') or b.startswith('TIMEOUT'):
                return fail('dec-' + b.split()[0].lower(), f'{tests[t][1]}: {b}')
            return fail('mismatch', f'{tests[t][1]}: ref "{a}" dec "{b}"')
    return fail('mismatch', f'output length {len(rl)} vs {len(dl)}' + (f': {dl[len(rl)]}' if len(dl) > len(rl) else (f': {dl[-1]}' if dl else '')))


def function(directory, v):
    """The C of a decompiled function, without the header it includes."""
    return open(os.path.join(directory, f'0x{v:x}.c')).read().replace('#include "image.h"\n', '', 1)


def struct_defs(texts):
    """The structs decompiled functions define, once each: a prototype that
    names one must come after it. Two functions printed together must agree
    on what each is."""
    found = {}
    for t in texts:
        for block, tag in re.findall(r'^(#ifndef HAVE_(s_\w+)\n#define .*\nstruct .*\n#endif\n)', t, re.M):
            if found.setdefault(tag, block) != block:
                raise ValueError(f'two layouts for struct {tag}')
    return ''.join(found[k] for k in sorted(found))


def localise(arch, run, d, funcs, structs, sigs, defs, ref_out):
    """Which decompiled functions are wrong on their own: build the program
    with one decompiled function and every other function a trampoline into
    the original machine code (mapped executable at its address). The driver
    is decompiled with it: the original one calls the original functions."""
    drive = next(v for v, nm in funcs if nm == 'rt_drive')
    sig_of = {}
    for l in sigs:
        m = re.match(r'^(void|uint\d+_t|float|double|fw_ret) sub_([0-9a-f]+)\((.*)\);$', l)
        if m:
            sig_of[int(m.group(2), 16)] = (m.group(1), m.group(3))
    bad = []
    for v, nm in sorted(funcs):
        parts = ['#include <stdint.h>', f'#include "{FWDEC}"', structs, *sigs]
        for w, _n in sorted(funcs):
            if w in (v, drive) or w not in sig_of:
                continue
            ret, params = sig_of[w]
            ps = [] if params.strip() == 'void' else [p.strip() for p in params.split(',')]
            split = [re.match(r'(.*?)(\w+)$', p).groups() for p in ps]
            names = ', '.join(n for _t, n in split)
            types = ', '.join(t for t, _n in split) or 'void'
            call = f'(({ret} (*)({types}))0x{w + arch.thumb:x})({names})'
            parts.append(f'{ret} sub_{w:x}({params}) {{ {"return " if ret != "void" else ""}{call}; }}')
        parts += [function(os.path.join(d, 'dec'), w) for w in sorted({v, drive})]
        if os.path.exists(os.path.join(d, 'dec', 'stack.c')):
            parts.append(open(os.path.join(d, 'dec', 'stack.c')).read())
        src = os.path.join(d, f'one_{v:x}.c')
        open(src, 'w').write('\n'.join(parts) + '\n')
        exe = os.path.join(d, f'one_{v:x}.exe')
        rc, _o, e = sh([*arch.cc, '-O1', '-std=gnu11', '-w', '-fwrapv', '-fno-strict-aliasing', '-fno-delete-null-pointer-checks', '-ffp-contract=off', *getattr(arch, 'cflags_dec', []), '-DDEC', '-DHYBRID',
                        *arch.link_dec, src, 'harness.c', '-o', exe, *defs, '-lm'], cwd=d)
        if rc:
            bad.append(nm + '(compile)')
            continue
        try:
            rc, out, _e = sh([*run, exe], cwd=d, timeout=60)
        except subprocess.TimeoutExpired:
            out = 'TIMEOUT'
        if out != ref_out:
            bad.append(nm)
    return bad


def stack_usage(path):
    """A compiler's -fstack-usage file: each function's frame in bytes."""
    if not os.path.exists(path):
        return {}
    out = {}
    for line in open(path):
        parts = line.rstrip('\n').split('\t')
        if len(parts) >= 2 and parts[1].isdigit():
            out[parts[0].rsplit(':', 1)[-1]] = int(parts[1])
    return out


def stack_growth(d, funcs, red_zone=0):
    """The stack metric: each function
    whose recompiled frame is larger than the original's by more than a
    tolerance (16 bytes, or a quarter), as (name, original, recompiled);
    the original's counted with the ABI's red zone, which a leaf uses
    below the stack pointer without -fstack-usage seeing it.
    A test of the output, not a proof: a run that overflows the stack is
    no run on either side of the theorem."""
    ref, dec = stack_usage(os.path.join(d, 'prog.su')), stack_usage(os.path.join(d, 'dec.su'))
    grown = []
    for v, nm in funcs:
        r, n = ref.get(nm), dec.get(f'sub_{v:x}')
        if r is not None and n is not None and n > r + red_zone + max(16, r // 4):
            grown.append((nm, r, n))
    return grown


def must_be_assembly(text):
    """The functions a program says C has no words for."""
    return set(re.findall(r'\w+', ''.join(re.findall(r'^ \* Assembly: (.*?) \*/', text, re.M))))


def corpus(arch):
    """The programs for every CPU (''), or only for one."""
    d = os.path.join(HERE, 'corpus', arch)
    if not os.path.isdir(d):
        return []
    return sorted(os.path.join(d, f) for f in os.listdir(d) if f.endswith('.c'))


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
    ap.add_argument('--assembly', action='store_true', help='functions printed as assembly, not C')
    ap.add_argument('--reference', action='store_true', help='only build and run the original programs: is the toolchain right?')
    ap.add_argument('files', nargs='*')
    a = ap.parse_args()
    # (each once: a program has one directory, run_c28x.py)
    files = list(dict.fromkeys(a.files)) or corpus('') + corpus(a.arch)
    # (only clang has a Hexagon target)
    ccs = [c for c in a.cc.split(',') if c in ARCHS[a.arch].compilers]
    if not ARCHS[a.arch].floats:
        files = [f for f in files if not needs_floats(open(f).read())]
    decompiler = None if a.reference else find_decompiler()
    os.makedirs(a.out, exist_ok=True)
    jobs = [(f, cc, o) for f in files for cc in ccs for o in a.opt.split(',')]
    results = []
    with cf.ThreadPoolExecutor(a.jobs) as ex:
        futs = {ex.submit(one, ARCHS[a.arch], f, cc, o, a.out, decompiler, a.vectors, a.assembly): (f, cc, o) for f, cc, o in jobs}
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
    grown = [(r['name'], r['cc'], r['opt'], g) for r in results for g in r.get('stack', [])]
    print(f"stack: {len(grown)} functions' frames grew past the tolerance"
          + ''.join(f"\n  {n} {cc} {o}: {f} {a} -> {b} bytes" for n, cc, o, (f, a, b) in sorted(grown, key=lambda x: x[3][1] - x[3][2])[:10]))
    by = {}
    for r in results:
        k = (r['cc'], r['opt'])
        by.setdefault(k, Counter())[r['status'] == 'ok'] += 1
    print('ok per build: ' + ', '.join(f"{cc}-{o} {v[True]}/{v[True] + v[False]}" for (cc, o), v in sorted(by.items())))
    sys.exit(0 if c.get('ok', 0) == len(results) else 1)


if __name__ == '__main__':
    main()
