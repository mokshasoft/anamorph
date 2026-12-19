#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Is the C of an image's functions what the image does? (TI C28x)

As functions.py for the Cortex-M, but there is no emulator for the C28x. So
one side is the lifted instructions, printed as C that nothing after the
lifter had its hands on (`anamorph lifted`, lifted.h); the other is the
decompiled C. That the lifter reads the instructions right is for the round
trips to show (run_c28x.py). Both run on the host, from the same random
registers and memory, and compared are

  - the result;
  - all memory written, but for the stack;
  - every access to a device, in order: address, width and value;
  - every call the function makes, and every instruction that controls the CPU.

What it calls is run as lifted code by both, so a function is tested alone,
and a wrong one is the one named.

What this cannot show: code no random input reaches (the last number says how
many of the blocks ran), interrupts, time (isa/c28x/tools/time_c28x.py counts
the cycles of the lifted code in this test).

    functions_c28x.py IMAGE.bin --base 0xHEX --dec DIR [--func 0xHEX ...]
                      [--copy FROM:TO:SIZE ...]
                      [--tests N] [--jobs N] [--all] [--show TEST] [--out DIR]

DIR is what `anamorph decompile C28x IMAGE.bin --base 0xHEX --out DIR ...`
wrote. Needs gcc. What it prints is about the image: it belongs where the
image belongs.
"""
import argparse
import collections
import concurrent.futures as cf
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import run as common  # noqa: E402
import run_c28x as c28  # noqa: E402

CC = ['gcc', '-std=gnu11', '-w', '-no-pie', '-fno-pie', '-fwrapv', '-fno-strict-aliasing', '-fno-delete-null-pointer-checks', '-ffp-contract=off',
      f'-I{HERE}', f'-I{os.path.dirname(common.FWDEC)}']
HOOKED = ['-O1', '-fsanitize=thread', '--param', 'tsan-distinguish-volatile=1', '-fsanitize-coverage=trace-pc']
WHOLE = {'AL': ('ACC', 0), 'AH': ('ACC', 16), 'PL': ('P', 0), 'PH': ('P', 16), 'TL': ('XT', 0), 'T': ('XT', 16),
         **{f'AR{i}': (f'XAR{i}', 0) for i in range(8)}}
BITS = {'uint8_t': 16, 'int8_t': 16, 'uint16_t': 16, 'int16_t': 16, 'uint64_t': 64, 'int64_t': 64}
CONTROLS = ('IER', 'IFR', 'ST1', 'DBGIER', 'RPC')
PROTOTYPE = re.compile(r'^(?:__interrupt )?(void|u?int\d+_t|float|fw_ret) sub_([0-9a-f]+)\((.*)\);?$', re.M)


def parameters(params):
    """(name, type, pointer?, register or None, bit or stack slot, bits)"""
    for p in [] if params in ('void', '') else params.split(', '):
        typ, n = p.rsplit(' ', 1)
        ptr, n = n.startswith('*'), n.lstrip('*')
        bits = 32 if ptr else BITS.get(typ.split()[-1], 32)
        if n.startswith('stk_m'):
            yield n, typ, ptr, None, int(n[5:], 16), bits
        else:
            yield n, typ, ptr, *WHOLE.get(n, (n, 0)), 16 if n in WHOLE else bits


def header(dec):
    """image.h for the host: addresses in MEM, the CPU's instructions as
    calls of the test."""
    text = open(os.path.join(dec, 'image.h')).read()
    text = re.sub(r'^#define .*__asm\(.*\n', '', text, flags=re.M)
    text = re.sub(r'(\*\))(0x[0-9a-f]+)', r'\1W(\2)', text)
    cpu = ''.join(f'#undef {i}\n#define {i} rt_cpu("{i}")\n' for i in
                  ('EALLOW', 'EDIS', 'IDLE', 'ABORTI', 'ESTOP0', 'ESTOP1', 'ASP', 'NASP', 'C28ADDR', 'IRET', 'DINT', 'EINT'))
    cpu += ''.join(f'#undef {i}\n#define {i}(...) rt_cpu("{i}(" #__VA_ARGS__ ")")\n' for i in ('SETC', 'CLRC', 'IACK'))
    return ('#include "c28x_mem.h"\n#include "functions_c28x.h"\n#define cregister\n' + ''.join(f'#define {r} R_{r}\n' for r in CONTROLS) + cpu + text)


def results(texts):
    """Where the callers find the result of each function: a register, or
    for one with several (fw_ret) the register of each that they read."""
    votes = collections.defaultdict(collections.Counter)
    fields = collections.defaultdict(lambda: collections.defaultdict(collections.Counter))
    for t in texts:
        for r, f, rest in re.findall(r'\b(ACC|AL|AH|P|PL|PH|XAR4|AR4|R0H)(?:_\d+)? = sub_([0-9a-f]+)\(([^;\n]*)', t):
            if i := re.search(r'\)\.r\[(\d)\]$', rest):
                fields[f][int(i[1])][r] += 1
            else:
                votes[f][r] += 1
        for f, rest in re.findall(r'fw_ret ret_ = sub_([0-9a-f]+)\(.*?\);(.*)\}', t):
            for r, i in re.findall(r'\b([A-Z]+\d?[A-Z]?)(?:_\d+)? = (?:\(\w+\)|as_f32\()?ret_\.r\[(\d)\]', rest):
                fields[f][int(i)][r] += 1
    out = {f: v.most_common(1)[0][0] for f, v in votes.items()}
    out.update({f: tuple(sorted((i, c.most_common(1)[0][0]) for i, c in v.items())) for f, v in fields.items()})
    return out


PLACES = {'ACC': 0, 'AL': 0, 'P': 1, 'PL': 1, 'XAR4': 2, 'AR4': 2, 'R0H': 3, 'AH': 4, 'PH': 5}


def places(ret, f, where):
    """For the test: where each result may be, as bits."""
    w = where.get(f)
    if ret == 'fw_ret':
        regs = dict(w) if isinstance(w, tuple) else {}
        return [1 << PLACES[regs[i]] if regs.get(i) in PLACES else 63 for i in range(8)]
    if ret in ('uint64_t', 'int64_t'):
        return [64]
    if ret == 'float':
        return [1 << PLACES['R0H']]
    if isinstance(w, str):
        return [1 << PLACES[w]]
    return [1 if BITS.get(ret) == 16 else 15]


def on_stack(texts):
    """Functions with results on the stack (the compiler's 64-bit division):
    after those in registers, and in which slots the C does not say. (Or
    all of them there: the caller keeps them in its frame, not registers.)"""
    return {f for t in texts for f in re.findall(r'\bsub_([0-9a-f]+)\([^;\n]*\)\.r\[[2-7]\]', t) + re.findall(r'ret_ = sub_([0-9a-f]+)\(.*ret_\.r\[[2-7]\]', t)
            + [g for x, g in re.findall(r'\b(\w+?)(?:_\d+)? = sub_([0-9a-f]+)\([^;\n]*\)\.r\[\d\];', t) if x.rstrip('_') not in PLACES]
            + [g for g, rest in re.findall(r'fw_ret ret_ = sub_([0-9a-f]+)\(.*?\);(.*)\}', t)
               if any(x.rstrip('_') not in PLACES for x, _ in re.findall(r'\b(\w+?)(?:_\d+)? = (?:\(\w+\)|as_f32\()?ret_\.r\[(\d)\]', rest))]}


def callee(ret, f, params, where):
    """A function as the C under test calls it: the lifted one."""
    out = [f'{ret} sub_{f}({params})', '{', f'    rt_call_begin(0x{f});']
    for n, typ, ptr, reg, at, bits in parameters(params):
        v = f'(uint32_t)ADDR({n})' if ptr else f'as_u32({n})' if typ == 'float' else n
        out.append(f'    rt_set_stack({at}, {bits}, {v});' if reg is None else f'    rt_set("{reg}", {at}, {bits}, {v});')
    out.append(f'    rt_call_run(0x{f});')

    def got(r):
        return 'rt_get("%s", %d, %d)' % (*WHOLE.get(r, (r, 0)), 16 if r in WHOLE else 32)
    w = where.get(f)
    if ret == 'float':
        out.append(f'    return as_f32({got("R0H")});')
    elif ret == 'fw_ret':
        regs = dict(w) if isinstance(w, tuple) else {0: 'ACC', 1: 'XAR4'}
        out.append('    return (fw_ret){ { ' + ', '.join(f'[{i}] = {got(r)}' for i, r in regs.items()) + ' } };')
    elif ret in ('uint64_t', 'int64_t'):
        out.append(f'    return {got("P")} | {got("ACC")} << 32;')
    elif ret != 'void':
        out.append(f'    return {got(w if isinstance(w, str) else "ACC")};')
    return '\n'.join(out + ['}']) + '\n'


def arguments(names):
    """rt_call: a call through a pointer, the arguments by name."""
    fields = ''.join(f'    uint32_t {n}; int has_{n};\n' for n in sorted(names))
    body = ''
    for n in sorted(names):
        reg, at = WHOLE.get(n, (n, 0))
        body += (f'    if (a.has_{n}) rt_set_stack({int(n[5:], 16)}, 16, a.{n});\n' if n.startswith('stk_m')
                 else f'    if (a.has_{n}) rt_set("{reg}", {at}, {16 if n in WHOLE else 32}, a.{n});\n')
    return (f'struct rt_args {{\n{fields}    int none;\n}};\n'
            f'static uint64_t rt_call(uint32_t f, struct rt_args a)\n{{\n    rt_call_begin(f);\n{body}    rt_call_run(f);\n'
            '    return rt_get("P", 0, 32) | rt_get("ACC", 0, 32) << 32;\n}\n')


def unit(text, ret, f, params, where=None):
    """One decompiled function to be tested, and what starts it."""
    body, names = c28.through_pointers(c28.on_host(text.replace('#include "image.h"\n', '', 1)))
    body = re.sub(r'([{,] )\.(\w+) = ', r'\1.has_\2 = 1, .\2 = ', body)
    # the definition alone is the one tested: what it calls is not
    body = re.sub(rf'^((?:__interrupt )?\w+ )sub_{f}(\(.*\))$', rf'\1test_{f}\2', body, flags=re.M)
    args = []
    for _n, typ, ptr, reg, at, bits in parameters(params):
        v = f'rt_start_stack({at}, {bits})' if reg is None else f'rt_start("{reg}", {at}, {bits})'
        args.append(f'W({v})' if ptr else f'as_f32({v})' if typ == 'float' else v)
    call = f'test_{f}({", ".join(args)})'
    if ret == 'void':
        drive = f'{call};'
    elif ret == 'fw_ret':
        n = max((len(m.split(', ')) for m in re.findall(r'return \(fw_ret\)\{\{(.*)\}\};', text)), default=1)
        # (a result its callers take from a register of 16 bits has 16)
        narrow = ''.join(f' v.r[{i}] &= 0xffff;' for i, r in (where if isinstance(where, tuple) else ()) if r in WHOLE)
        drive = f'fw_ret v = {call};{narrow} rt_return({n}, 0, v.r);'
    else:
        drive = f'uint64_t v = {f"as_u32({call})" if ret == "float" else call}; rt_return(1, {BITS.get(ret, 32)}, &v);'
    return ('#include "host.h"\n' + (arguments(names) if names else '') + body
            + f'\nvoid drive_{f}(void) {{ {drive} }}\n')


def sh(cmd, cwd=None, timeout=600):
    p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout)
    return p.returncode, p.stdout, p.stderr


def moved(a):
    """The functions now elsewhere, and what a compiler added, for functions_c28x.c."""
    pairs = [m.split(':') for m in a.moved]
    return ([f'-DRT_MOVED=' + ''.join(f'{{{int(n, 16):#x}, {int(w, 16):#x}}}, ' for n, w in pairs)] if pairs else []) \
        + ([f'-DRT_INNER=' + ''.join(f'{int(x, 16):#x}, ' for x in a.inner)] if a.inner else [])


def build(a, d, funcs):
    """The test program in d. Returns the functions left out, and why."""
    texts = {f: open(os.path.join(a.dec, f'0x{f}.c')).read() for f in funcs}
    # (a function's address as a number is the image's, not that of its C here)
    texts = {f: re.sub(r'\(uint32_t\)sub_([0-9a-f]+)\b(?!\()', r'0x\1', t) for f, t in texts.items()}
    every = [open(os.path.join(a.dec, n)).read() for n in os.listdir(a.dec) if re.fullmatch(r'0x[0-9a-f]+\.c', n)]
    head = header(a.dec)
    open(os.path.join(d, 'host.h'), 'w').write(head)
    protos = {m[1]: (m[0], m[2]) for m in PROTOTYPE.findall(head)}
    protos.update({m[1]: (m[0], m[2]) for t in every for m in PROTOTYPE.findall(t)})
    exe = common.sh(['cabal', 'list-bin', 'anamorph', '--offline'], cwd=common.DISASM)[1].strip() if not os.environ.get('ANAMORPH') else os.environ['ANAMORPH']
    rc, code, e = sh([exe, 'lifted', 'C28x', a.image, '--base', hex(a.base), *[x for c in a.copy for x in ('--copy', c)], *[x for f in [*protos, *(x.removeprefix('0x') for x in a.inner)] for x in ('--func', '0x' + f)]])
    if rc:
        sys.exit(e)
    open(os.path.join(d, 'lifted.c'), 'w').write(code)
    lines, current = {}, None
    for i, l in enumerate(code.splitlines(), 1):
        if m := re.match(r'void f_([0-9a-f]+)\(void\)$', l):
            current = m[1]
            lines[current] = [i, i, 0]
        elif current and ': BLOCK;' in l:
            lines[current][1] = i + 1
            lines[current][2] += 1
    where = results(every)
    open(os.path.join(d, 'callees.c'), 'w').write('#include "host.h"\n' + ''.join(callee(r, f, p, where) for f, (r, p) in sorted(protos.items())))
    stack = on_stack(every)
    left, good = {}, []

    def compiled(f):
        if f not in protos:
            return f, 'no prototype'
        if '/* Assembly' in texts[f]:
            return f, 'printed as assembly'
        if f in stack or any(re.search(rf'\bsub_{g}\(', texts[f]) for g in stack):
            return f, 'results on the stack'
        open(os.path.join(d, f'{f}.c'), 'w').write(unit(texts[f], protos[f][0], f, protos[f][1], where.get(f)))
        rc, _o, e = sh([*CC, *HOOKED, '-c', f'{f}.c', '-o', f'{f}.o'], cwd=d)
        return f, rc and 'does not compile: ' + next((l for l in e.splitlines() if 'error' in l), e[:200])
    jobs = [('lifted', [*CC, '-O0', '-c', 'lifted.c']), ('callees', [*CC, '-O1', '-c', 'callees.c']),
            ('test', [*CC, '-O1', *moved(a), '-c', os.path.join(HERE, 'functions_c28x.c'), '-o', 'test.o'])]
    with cf.ThreadPoolExecutor(a.jobs) as ex:
        base = [ex.submit(sh, cmd, d) for _n, cmd in jobs]
        for f, bad in ex.map(compiled, funcs):
            if bad:
                left[f] = bad
            else:
                good.append(f)
        for b in base:
            rc, _o, e = b.result()
            if rc:
                sys.exit(e[:3000])
    open(os.path.join(d, 'drives.c'), 'w').write(
        '#include "functions_c28x.h"\n' + ''.join(f'void drive_{f}(void);\n' for f in good) + 'const struct drive drives[] = {\n'
        + ''.join(f'  {{ 0x{f}, drive_{f}, {{ {lines[f][0]}, {lines[f][1]} }}, {{ {", ".join(map(str, places(protos[f][0], f, where)))} }} }},\n' for f in good) + '  { 0, 0, { 0, 0 }, { 0 } }\n};\n')
    # (a global low in memory has a short name: g_6)
    declared = set(re.findall(r'^extern [^()\n]*?\b((?:g|c)_([0-9a-f]+)|\w+?_([0-9a-f]{4,}))\b(?:\[\w*\])*;', '\n'.join([*texts.values(), head]), re.M))
    declared = {(n, a or b) for n, a, b in declared}
    defs = [f'--defsym={n}=0x{c28.MEM + 2 * int(x, 16):x}' for n, x in sorted(declared)]
    open(os.path.join(d, 'link.rsp'), 'w').write('\n'.join(defs))
    rc, _o, e = sh([*CC, 'drives.c', 'lifted.o', 'callees.o', 'test.o', *[f'{f}.o' for f in good], '-Wl,@link.rsp', '-lm', '-o', 'test'], cwd=d)
    if rc:
        sys.exit(e[:3000])
    return left, good, protos, lines


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('image')
    ap.add_argument('--base', type=lambda s: int(s, 16), required=True)
    ap.add_argument('--copy', metavar='FROM:TO:SIZE', action='append', default=[], help='as for anamorph decompile')
    ap.add_argument('--dec', required=True)
    ap.add_argument('--func', type=lambda s: f'{int(s, 16):x}', action='append')
    ap.add_argument('--tests', type=int, default=100)
    ap.add_argument('--moved', metavar='NOW:WAS', action='append', default=[], help='a function now elsewhere: calls to it there are to it')
    ap.add_argument('--inner', metavar='ADDR', action='append', default=[], help="a compiler's helper put in with a function: a part of it")
    ap.add_argument('--jobs', type=int, default=os.cpu_count() or 4)
    ap.add_argument('--all', action='store_true', help='a line for every function, not only for those that differ')
    ap.add_argument('--show', type=int, metavar='TEST', help='print all that one test of one function does')
    ap.add_argument('--out', help='where the test program is made, to look at it')
    a = ap.parse_args()
    a.image, a.dec = os.path.abspath(a.image), os.path.abspath(a.dec)
    funcs = a.func or sorted(f[2:-2] for f in os.listdir(a.dec) if re.fullmatch(r'0x[0-9a-f]+\.c', f))
    with tempfile.TemporaryDirectory() as tmp:
        d = os.path.abspath(a.out or tmp)
        os.makedirs(d, exist_ok=True)
        left, good, protos, lines = build(a, d, funcs)
        count, ran, blocks = collections.Counter(), 0, 0

        def test(f):
            takes = ','.join([''] + [f'{reg}={(1 << bits) - 1 << at:x}' for _n, _t, _p, reg, at, bits in parameters(protos[f][1]) if reg] + [''])
            try:
                rc, o, e = sh(['./test', a.image, hex(a.base), f, str(a.tests), takes, *([str(a.show)] if a.show is not None else [])], cwd=d, timeout=300)
            except subprocess.TimeoutExpired:
                return f, 'not tested: takes too long'
            return f, o.strip() or f'DIFFERS: the test ends with {rc}: {e[:200]}'
        with cf.ThreadPoolExecutor(a.jobs) as ex:
            for f, what in [(f, f'not tested: {w}') for f, w in left.items()] + list(ex.map(test, good)):
                kind = what.split('\n')[-1].split(':')[0]
                count[kind] += 1
                if m := re.search(r'blocks (\d+)$', what):
                    ran, blocks = ran + int(m[1]), blocks + lines[f][2]
                    what += f' of {lines[f][2]}'
                if kind != 'same' or a.all or a.show is not None:
                    print(f'0x{f} {what}', flush=True)
    print('summary: ' + ', '.join(f'{k} {n}' for k, n in count.most_common()) + f' (of {len(funcs)}); {100 * ran // max(blocks, 1)}% of the blocks ran')
    sys.exit(1 if count['DIFFERS'] else 0)


if __name__ == '__main__':
    main()
