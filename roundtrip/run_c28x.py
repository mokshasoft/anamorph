#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Round-trip test of the decompiler on the C28x, with TI's compiler.

There is no C28x to run code on, and no emulator. But what a corpus
program should do is known without one:

  1. the reference is the source, run on the host, with the C28x's integer
     types: clang's front end for a CPU with a 16-bit int (MSP430), the rest
     of clang for the host;
  2. cl2000 compiles the same source for the C28x. Its image is decompiled,
     and the C is run on the host too, on an array of 16-bit words that is
     the C28x's memory (c28x_mem.h);
  3. results and variables are compared after every call;
  4. cl2000 compiles the decompiled C too, as it is (compile only: there is
     nothing to run it on).

So the lifter is tested against a compiler that did not read the manual
with our eyes. On the C28x a char has 16 bits: (u)int8_t is (u)int16_t in
both programs.

Needs cl2000 (TI's C2000-CGT, unfree; the flake has it as c2000-cgt) and a
clang with the MSP430 target.

    run_c28x.py --cgt DIR [--out DIR] [--opt off,0,1,2] [--jobs N] [files...]
"""
import argparse
import collections
import concurrent.futures as cf
import os
import re
import shutil
import struct
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import run as common  # noqa: E402  (the corpus' test functions and their driver)

FLASH = 0x3d8000
MEM = 0x60000000        # c28x_mem.h
CPU_OPS = ['EALLOW', 'EDIS', 'DINT', 'EINT', 'ESTOP0', 'ASP', 'NASP', 'C28ADDR', 'SETC(x)', 'CLRC(x)']

# The C28x aligns values of two and four words to two words, the MSP430 to
# one.
STDINT = '''
#ifdef __MSP430__
#define WIDE __attribute__((aligned(4)))
#else
#define WIDE
#endif
typedef signed short int16_t; typedef unsigned short uint16_t;
typedef signed short int8_t; typedef unsigned short uint8_t;
typedef signed long int32_t WIDE; typedef unsigned long uint32_t WIDE;
typedef signed long long int64_t WIDE; typedef unsigned long long uint64_t WIDE;
typedef unsigned int uintptr_t; typedef int intptr_t;
#define INT8_MAX 32767
#define INT8_MIN (-32767-1)
#define UINT8_MAX 65535u
#define INT16_MAX 32767
#define INT16_MIN (-32767-1)
#define UINT16_MAX 65535u
#define INT32_MAX 2147483647L
#define INT32_MIN (-2147483647L-1)
#define UINT32_MAX 4294967295UL
'''


class Elf:
    """A 32-bit little-endian ELF file of cl2000: addresses count
    words, sizes bytes."""

    def __init__(self, path):
        self.b = b = open(path, 'rb').read()
        phoff, shoff = struct.unpack_from('<II', b, 28)
        phsz, phn, shsz, shn = struct.unpack_from('<HHHH', b, 42)
        self.segs = [struct.unpack_from('<IIIIIIII', b, phoff + i * phsz) for i in range(phn)]
        secs = [struct.unpack_from('<IIIIIIIIII', b, shoff + i * shsz) for i in range(shn)]
        self.syms = []
        for s in secs:
            if s[1] == 2:
                strs = secs[s[6]][4]
                for o in range(s[4], s[4] + s[5], 16):
                    n, v, size, info, _other, shndx = struct.unpack_from('<IIIBBH', b, o)
                    name = b[strs + n:b.index(b'\0', strs + n)].decode()
                    if shndx:
                        self.syms.append((name, v, size, info & 15, info >> 4))

    def loads(self):
        """(address, words) of everything with contents."""
        for typ, off, vaddr, _pa, filesz, _memsz, _fl, _al in self.segs:
            if typ == 1 and filesz:
                yield vaddr, struct.unpack_from('<%dH' % (filesz // 2), self.b, off)


def spelled_out(text):
    """A string cannot initialise an array of uint16_t: its characters can."""
    def chars(m):
        s = m.group(2).encode().decode('unicode_escape')
        return m.group(1) + '{ ' + ', '.join(str(ord(c)) for c in s + '\0') + ' }'
    return re.sub(r'(uint8_t \w+\[\w*\] = )"((?:[^"\\]|\\.)*)"', chars, text)


def on_host(text):
    """The decompiled C with its memory in MEM."""
    text = re.sub(r'uint16_t frame\[(0x[0-9a-f]+)\];', r'uint16_t *frame FRAME = rt_push(\1);', text)
    text = re.sub(r'\(uintptr_t\)&frame\[(0x[0-9a-f]+)\]', r'ADDR(&frame[\1])', text)
    # an address, in parentheses or a number, right after a pointer cast
    text = re.sub(r'(\*\))(0x[0-9a-f]+)', r'\1W(\2)', text)
    text = re.sub(r'((?:_t|\}) \*\))\(', r'\1W(', text)
    return text


def through_pointers(text):
    """Calls through pointers, (*(T (*)())F)(/*ACC*/ x, /*stk_m4*/ y), as
    rt_call(F, (struct rt_args){ .ACC = x, .stk_m4 = y }): an argument on the
    C28x is in the register it is named for, not in a position."""
    out, names = '', set()
    while True:
        m = re.search(r'\(\*\((\w+) \(\*\)\(\)\)', text)
        if not m:
            return out + text, names
        f, rest = closing(text[m.end():])
        args, rest = closing(rest[1:])
        pairs = re.findall(r'/\*(\w+)\*/ (.*?)(?=, /\*\w+\*/ |$)', args, re.S)
        names |= {n for n, _e in pairs}
        out += text[:m.start()] + f'(({m.group(1)})rt_call({f}, (struct rt_args){{ {", ".join(f".{n} = {e}" for n, e in pairs)} }}))'
        text = rest


def closing(text):
    """What comes before the parenthesis that closes an open one, and after."""
    depth = 1
    for i, c in enumerate(text):
        depth += (c == '(') - (c == ')')
        if depth == 0:
            return text[:i], text[i + 1:]
    raise ValueError('no closing parenthesis')


def dispatch(sigs, names):
    """rt_call: the decompiled function at an address, its parameters taken
    from the registers and stack slots given by name."""
    whole = {'AL': ('ACC', 0), 'AH': ('ACC', 16), 'PL': ('P', 0), 'PH': ('P', 16)}
    whole.update({f'AR{i}': (f'XAR{i}', 0) for i in range(8)})
    cases = ''
    for s in sigs:
        ret, a, params = re.match(r'(\w+) sub_([0-9a-f]+)\((.*)\);', s).groups()
        args = []
        for p in ([] if params == 'void' else params.split(', ')):
            n = p.split()[-1]
            w, sh = (n, 0) if n in names else whole.get(n, (n, 0))
            names.add(w)
            args.append(f'a.{w} >> {sh}')
        call = f'sub_{a}({", ".join(args)})'
        cases += f'    case 0x{a}: ' + (f'{call}; return 0;' if ret == 'void' else f'return {call}{".r[0]" if ret == "fw_ret" else ""};') + '\n'
    return (f'struct rt_args {{ uint32_t {", ".join(sorted(names | {"ACC"}))}; }};\nuint64_t rt_call(uint32_t f, struct rt_args a);\n',
            f'\nuint64_t rt_call(uint32_t f, struct rt_args a)\n{{\n    switch (f & 0x3fffff) {{\n{cases}    }}\n    __builtin_trap();\n}}\n')


def one(src, opt, out, decompiler, cgt, nvec):
    name = os.path.splitext(os.path.basename(src))[0]
    d = os.path.join(out, f'{name}.{opt}')
    shutil.rmtree(d, ignore_errors=True)
    os.makedirs(d)
    res = {'name': name, 'opt': opt, 'gotos': 0, 'todo': 0}

    def fail(stage, msg=''):
        res['status'] = stage
        res['msg'] = msg.strip().splitlines()[0][:150] if msg.strip() else ''
        return res

    def sh(cmd, timeout=120):
        return common.sh(cmd, cwd=d, timeout=timeout)

    def errors(o, e):
        return '\n'.join(l for l in (o + e).splitlines() if 'error' in l or 'undefined' in l) or o + e

    text = open(src).read()
    tests = common.protos(text)
    open(os.path.join(d, 'prog.c'), 'w').write(spelled_out(text))
    open(os.path.join(d, 'driver.c'), 'w').write(common.driver(tests))
    os.makedirs(os.path.join(d, 'inc'))
    open(os.path.join(d, 'inc', 'stdint.h'), 'w').write(STDINT)

    # 1. the C28x program
    cl = [f'{cgt}/bin/cl2000', '-v28', '-ml', '-mt', '--abi=eabi', f'-O{opt}', '--c11', f'-I{cgt}/include',
          '-Duint8_t=uint16_t', '-Dint8_t=int16_t', '-c']
    for f in ('prog', 'driver'):
        rc, o, e = sh([*cl, f + '.c', f'--output_file={f}.obj'])
        if rc:
            return fail('c28x-compile', errors(o, e))
    rc, o, e = sh([f'{cgt}/bin/lnk2000', '--abi=eabi', '--ram_model', '--entry_point=rt_drive', 'prog.obj', 'driver.obj',
                   os.path.join(HERE, 'c28x.cmd'), f'-i{cgt}/lib', '-l', 'rts2800_ml_eabi.lib', '-o', 'c28x.out'])
    if rc or not os.path.exists(os.path.join(d, 'c28x.out')):
        return fail('c28x-link', errors(o, e))
    elf = Elf(os.path.join(d, 'c28x.out'))
    flash = {}
    with open(os.path.join(d, 'ref.mem'), 'wb') as f:
        for a, ws in elf.loads():
            f.write(struct.pack('<II%dH' % len(ws), a, len(ws), *ws))
            if a >= FLASH:
                flash.update((a + i, w) for i, w in enumerate(ws))
    image = [flash.get(a, 0xffff) for a in range(FLASH, max(flash) + 1)]
    open(os.path.join(d, 'ref.bin'), 'wb').write(struct.pack('>%dH' % len(image), *image))

    # 2. the reference
    ir = ['clang', '--target=msp430', '-std=c11', '-O0', '-Xclang', '-disable-O0-optnone', '-ffreestanding', '-w',
          '-nostdinc', '-Iinc', '-S', '-emit-llvm']

    def ref_objects(fill):
        for f in ('prog', 'driver'):
            rc, o, e = sh([*ir, f'-ftrivial-auto-var-init={fill}', f + '.c', '-o', f + '.ll'])
            if rc:
                return errors(o, e)
            ll = open(os.path.join(d, f + '.ll')).read()
            open(os.path.join(d, f + '.ll'), 'w').write(re.sub(r'(?m)^target .*\n', '', ll))
            rc, o, e = sh(['clang', '-O1', '-w', '-fno-pie', '-c', '-x', 'ir', f + '.ll', '-o', f + '.o'])
            if rc:
                return errors(o, e)
        return ''

    bad = ref_objects('zero')
    if bad:
        return fail('ref-compile', bad)
    size = {nm: s for _v, s, typ, bind, _f, nm in
            common.syms(os.path.join(d, 'prog.o')) + common.syms(os.path.join(d, 'driver.o')) if typ == 1 and bind}
    # (the variables of one size in both: a pointer has two words there)
    both = sorted((v, nm, s) for nm, v, s, typ, bind in elf.syms
                  if typ == 1 and bind and v < FLASH and size.get(nm) == s)
    open(os.path.join(d, 'vars.h'), 'w').write(
        '#define VARS ' + ' '.join(f'X(0x{v:x}, {nm}, {s // 2})' for v, nm, s in both) + '\n')
    inc = ['-I.', f'-I{HERE}']
    args = [str(len(tests)), str(nvec)]

    def ref_run(exe):
        rc, o, e = sh(['gcc', '-O1', '-w', '-no-pie', *inc, 'prog.o', 'driver.o', os.path.join(HERE, 'harness_c28x.c'), '-o', exe])
        if rc:
            return fail('ref-link', errors(o, e)), ''
        rc, o, e = sh([f'./{exe}', *args])
        return (fail('ref-run', o[-100:] + e) if rc else None), o

    failed, ref_out = ref_run('ref.exe')
    if failed:
        return failed
    # A program that reads a local it never set has no one right answer, and
    # on the C28x that is easy to write: a uint8_t b[4] is twice as large as
    # the uint32_t it shares a union with. So what locals hold at first must
    # not show.
    bad = ref_objects('pattern')
    if bad:
        return fail('ref-compile', bad)
    failed, other = ref_run('ref-pattern.exe')
    if failed:
        return failed
    if other != ref_out:
        t = next((a.split()[0] for a, b in zip(ref_out.splitlines(), other.splitlines()) if a != b), '0')
        return fail('ref-unset', f'{tests[int(t)][1]}: the result depends on a local that was never set')

    # 3. decompile: the program's functions, and whatever they call
    funcs = {v: nm for nm, v, _s, typ, _b in elf.syms if typ == 2 and v >= FLASH}
    own = {nm for _v, _s, typ, _b, _f, nm in
           common.syms(os.path.join(d, 'prog.o')) + common.syms(os.path.join(d, 'driver.o')) if typ == 2}
    todo = {v for v, nm in funcs.items() if nm in own}
    drive = next(v for v, nm in funcs.items() if nm == 'rt_drive')
    dec = {}
    while True:
        cmd = [decompiler, 'decompile', 'C28x', 'ref.bin', '--base', hex(FLASH), '--out', 'dec']
        os.makedirs(os.path.join(d, 'dec'), exist_ok=True)
        for v in sorted(todo):
            cmd += ['--func', hex(v)]
        rc, _o, e = sh(cmd, timeout=300)
        if rc:
            return fail('decompile', e)
        dec = {v: open(os.path.join(d, 'dec', f'0x{v:x}.c')).read() for v in todo}
        called = {int(x, 16) for t in dec.values() for x in re.findall(r'\bsub_([0-9a-f]+)\(', t)}
        if called <= todo:
            break
        todo |= called
    sigs = [l + ';' for v in sorted(dec) for l in dec[v].splitlines()
            if re.match(r'^(void|u?int\d+_t|fw_ret) sub_[0-9a-f]+\(.*\)$', l)]
    whole = '\n'.join(f'/* {funcs.get(v, "?")} */\n{dec[v]}' for v in sorted(dec))
    res['gotos'] = len(re.findall(r'\bgoto\b', whole))
    res['todo'] = whole.count('TODO')
    body, names = through_pointers(whole)
    rt_args, rt_call = dispatch(sigs, names)
    open(os.path.join(d, 'dec.c'), 'w').write(
        f'#include "{common.FWDEC}"\n#include "c28x_mem.h"\n' + rt_args + '\n'.join(sigs) + '\n\n' + on_host(body) + rt_call)
    defs = [f'-Wl,--defsym,{nm}=0x{MEM + 2 * int(a, 16):x}'
            for nm, a in sorted(set(re.findall(r'\b((?:g|c)_([0-9a-f]+))\b', whole)))]
    rc, o, e = sh(['gcc', '-O1', '-std=gnu11', '-w', '-fwrapv', '-fno-strict-aliasing', '-no-pie', *inc, '-c', 'dec.c', '-o', 'dec.o'])
    if rc:
        return fail('dec-compile', errors(o, e))
    rc, o, e = sh(['gcc', '-O1', '-w', '-no-pie', '-DDEC', f'-DDRIVE=sub_{drive:x}', *inc, 'dec.o',
                   os.path.join(HERE, 'harness_c28x.c'), '-o', 'dec.exe', *defs])
    if rc:
        return fail('dec-link', errors(o, e))

    # 4. is it C that cl2000 takes? (the CPU control operations are the
    # reader's to define)
    open(os.path.join(d, 'again.c'), 'w').write(
        f'#include "{common.FWDEC}"\n' + ''.join(f'#define {m}\n' for m in CPU_OPS) + '\n'.join(sigs) + '\n\n' + whole)
    rc, o, e = sh([*cl, '-O0', f'-I{cgt}/include', 'again.c'])
    if rc:
        return fail('ti-compile', errors(o, e))

    # 5. compare
    rc, dec_out, e = sh(['./dec.exe', *args], timeout=60)
    if dec_out == ref_out:
        res['status'] = 'ok'
        return res
    for a, b in zip(ref_out.splitlines(), dec_out.splitlines()):
        if a != b:
            t, v = a.split()[:2]
            if not b[0].isdigit():
                return fail('dec-' + b.split()[0].lower(), b)
            show = [sh([x, *args, 'show', t, v])[1].splitlines() for x in ('./ref.exe', './dec.exe')]
            bad = [x.split()[0] for x, y in zip(*show) if x != y]
            return fail('mismatch', f'{tests[int(t)][1]}: vector {v} ref {a.split()[2]} dec {b.split()[2]}, differs: {" ".join(bad)}')
    return fail('dec-short', dec_out[-100:] + e)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--cgt', default=os.environ.get('C2000_CGT', ''))
    ap.add_argument('--out', default='/tmp/roundtrip-c28x')
    ap.add_argument('--opt', default='off,0,1,2')
    ap.add_argument('--jobs', type=int, default=os.cpu_count() or 4)
    ap.add_argument('--vectors', type=int, default=400)
    ap.add_argument('files', nargs='*')
    a = ap.parse_args()
    if not os.path.exists(os.path.join(a.cgt, 'bin', 'cl2000')):
        sys.exit("no cl2000: give --cgt DIR (nix build .#c2000-cgt) or $C2000_CGT")
    corpus = os.path.join(HERE, 'corpus')
    files = a.files or sorted(os.path.join(corpus, f) for f in os.listdir(corpus) if f.endswith('.c'))
    files = [os.path.abspath(f) for f in files]
    decompiler = common.find_decompiler()
    results = []
    with cf.ThreadPoolExecutor(a.jobs) as ex:
        futs = {ex.submit(one, f, o, os.path.abspath(a.out), decompiler, a.cgt, a.vectors): (f, o) for f in files for o in a.opt.split(',')}
        for fu in cf.as_completed(futs):
            f, o = futs[fu]
            try:
                results.append(fu.result())
            except Exception as exc:          # a harness bug, not a decompiler result
                results.append({'name': os.path.basename(f), 'opt': o, 'status': 'harness-error', 'msg': repr(exc)[:150], 'gotos': 0, 'todo': 0})
    results.sort(key=lambda r: (r['name'], r['opt']))
    for r in results:
        print(f"{r['name']:28} O{r['opt']:3} {r['status']:13} gotos={r['gotos']:<3} {r.get('msg', '')}")
    c = collections.Counter(r['status'] for r in results)
    print('\nsummary: ' + ', '.join(f'{k} {v}' for k, v in c.most_common()) + f'  (of {len(results)})')
    print(f"gotos total: {sum(r['gotos'] for r in results)}, TODO total: {sum(r['todo'] for r in results)}")
    sys.exit(0 if c.get('ok', 0) == len(results) else 1)


if __name__ == '__main__':
    main()
