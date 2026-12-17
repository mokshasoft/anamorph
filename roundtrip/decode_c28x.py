#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""The C28x decoder against TI's disassembler.

Every first word, with several second words where there is one, goes
through dis2000 and through `anamorph disasm`. Where both know an
instruction they must give it the same mnemonic and length. What only TI
knows is counted (the VCU and the 64-bit FPU are not in our table).

    decode_c28x.py --cgt DIR [--out DIR]
"""
import argparse
import collections
import os
import random
import re
import struct
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import run as common  # noqa: E402

NOP = 0x7700
STEP = 5                # words a case takes: two, and NOPs to get in step again
# The same instruction under two names: (TI's, ours).
SAME = {('CLRC', 'C28ADDR'), ('SETC', 'C28MAP'), ('SETC', 'LPADDR'), ('SETC', 'C28OBJ'), ('CLRC', 'C27OBJ'),
        ('CLRC', 'C27MAP'), ('XRETC', 'XRET'), ('MOVL', 'POP'), ('MOVL', 'PUSH'), ('CLRC', 'EINT'), ('SETC', 'DINT'), ('VMOV32', 'MOV32')}
# Second words whose high byte SPRU430 draws as x (any value) and dis2000
# only knows as 0.
ANY_HIGH_BYTE = {0x5611, 0x5621, 0x5640, 0x5653, 0x5659}


def cases():
    rnd = random.Random(1)
    long = [*range(0x5600, 0x5700), *range(0x7600, 0x7700), *range(0xE000, 0xF000)]
    two = set(long)
    yield from ((w, 0 if w in two else NOP) for w in range(0x10000))
    for w in long:
        if w < 0x5700:
            yield from ((w, hi << 8 | lo) for hi in (0, 1, 2, 3, 5, 8, 15, 255) for lo in (0xa8, 0xa9, 0xc4, 0x05, 0xab))
        else:
            yield from ((w, rnd.randrange(0x10000)) for _ in range(4))


def listing(text):
    """Address -> mnemonic ('' for data); a line of only hex goes on with the one before."""
    out = {}
    for line in text.splitlines():
        m = re.match(r'([0-9a-f]{8}):?\s+(?:[0-9a-f]{4}\s+)+(\S+)', line + ' ')
        if m:
            out[int(m[1], 16)] = '' if m[2].startswith('.word') else m[2]
    return out


def length(d, a):
    return next((n for n in range(1, STEP) if a + n in d), STEP)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--cgt', default=os.environ.get('C2000_CGT', ''))
    ap.add_argument('--out', default='/tmp/decode-c28x')
    a = ap.parse_args()
    if not os.path.exists(os.path.join(a.cgt, 'bin', 'dis2000')):
        sys.exit("no dis2000: give --cgt DIR (nix build .#c2000-cgt) or $C2000_CGT")
    os.makedirs(a.out, exist_ok=True)
    cs = list(cases())
    words = [w for c in cs for w in (*c, NOP, NOP, NOP)]
    with open(os.path.join(a.out, 't.asm'), 'w') as f:
        f.write('\t.sect ".text"\n')
        f.writelines(f'\t.word 0{w:04x}h\n' for w in words)
    with open(os.path.join(a.out, 't.bin'), 'wb') as f:
        f.write(struct.pack(f'>{len(words)}H', *words))

    def run(*cmd):
        return subprocess.run(cmd, cwd=a.out, check=True, capture_output=True, text=True, errors='replace').stdout

    run(f'{a.cgt}/bin/cl2000', '-v28', '--float_support=fpu32', '-ml', '--abi=eabi', '-c', 't.asm', '--output_file=t.obj')
    ti = listing(run(f'{a.cgt}/bin/dis2000', '-i', 't.obj'))
    us = listing(run(common.find_decompiler(), 'disasm', 'C28x', 't.bin', '--base', '0'))

    count, wrong = collections.Counter(), []
    for i, (w0, w1) in enumerate(cs):
        at = i * STEP
        t, u = ti.get(at, '?').strip('|'), us.get(at, '?')
        lt, lu = length(ti, at), length(us, at)
        if not t or not u:
            kind = 'neither' if t == u else 'only TI' if t else 'only we'
            ok = kind != 'only we' or w0 in ANY_HIGH_BYTE
        else:
            # (RPT and what it repeats are one instruction to us)
            kind, ok = 'both', (t == u or (t, u) in SAME) and (lt == lu or u == 'RPT')
        count[kind] += 1
        if not ok:
            wrong.append(f'{w0:04x} {w1:04x}: TI {t or "?"} ({lt}), we {u or "?"} ({lu})')
    print('\n'.join(wrong[:50]))
    print('decoder: ' + ', '.join(f'{k} {v}' for k, v in count.most_common()) + f'; disagree {len(wrong)}')
    sys.exit(1 if wrong or not count['both'] else 0)


if __name__ == '__main__':
    main()
