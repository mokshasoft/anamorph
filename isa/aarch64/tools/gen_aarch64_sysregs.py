#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Generate isa/aarch64/Disasm/ISA/AArch64/SysReg.hs: the names of AArch64's
system registers and system instructions, by their encodings, from Arm's
machine-readable description of the architecture (AARCHMRS, 2026-12, schema
3.1.1, build 969; BSD-3-Clause, whose notice the output keeps).

    curl -O https://developer.arm.com/-/cdn-downloads/permalink/Exploration-Tools-OS-Machine-Readable-Data/AARCHMRS_BSD/AARCHMRS_OPENSOURCE_A_profile_FAT-2026-12.tar.gz
    sha256sum: f94cb5d1e849b33bf20a72ad5a0a29db0f161caadfb10e6e035707bc24a337be
    python3 -I isa/aarch64/tools/gen_aarch64_sysregs.py Registers.json > isa/aarch64/Disasm/ISA/AArch64/SysReg.hs

With --check SysReg.hs before the JSON nothing is written: does that file agree?

What is kept: the accessors A64.MRS and A64.MSRregister (one entry for each
register of an array), and of the system instructions AT, DC, IC and TLBI. An
entry is NAME:HEX, where the number is op1:CRn:CRm:op2 (14 bits) and above it
op0 (2 bits); NAME/R:HEX or NAME/W:HEX where a register is only read or only
written at that encoding (one encoding can then have two names). The
instructions' encodings are all of this architecture's description, newer ones
than the decoder decodes: a name does no harm.
"""
import json
import re
import sys
import textwrap

NOTICE = '''-- The names and numbers are of Arm's AARCHMRS (2026-12), and so:
--
-- Copyright (c) 2010-2026 Arm Limited or its affiliates. All rights reserved.
--
-- Redistribution and use in source and binary forms, with or without
-- modification, are permitted provided that the following conditions are met:
-- 1. Redistributions of source code must retain the above copyright notice,
--    this list of conditions and the following disclaimer.
-- 2. Redistributions in binary form must reproduce the above copyright notice,
--    this list of conditions and the following disclaimer in the documentation
--    and/or other materials provided with the distribution.
-- 3. Neither the name of the copyright holder nor the names of its
--    contributors may be used to endorse or promote products derived from this
--    software without specific prior written permission.
-- THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
-- AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
-- IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE
-- ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE
-- LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR
-- CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF
-- SUBSTITUTE GOODS OR SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS
-- INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN
-- CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE)
-- ARISING IN ANY WAY OUT OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE
-- POSSIBILITY OF SUCH DAMAGE.'''

WIDTH = {'op0': 2, 'op1': 3, 'CRn': 4, 'CRm': 4, 'op2': 3}


def bits(v, width, var, k):
    """A field's value, for the k-th register of an array; None: not one value."""
    t = v['_type']
    if t == 'Values.Value':
        s = v['value'].strip("'")
    elif t == 'Values.EquationValue' and v['value'] == var:
        s = ''.join(format(k >> r['start'] & (1 << r['width']) - 1, '0%db' % r['width']) for r in v['slice'])
    elif t == 'Values.Group':
        s = ''
        for p in re.findall(r"'[01]+'|\w+\[[^]]*\]", v['value']):
            m = re.fullmatch(r'(\w+)\[(\d+)(?::(\d+))?\]', p)
            if p.startswith("'"):
                s += p.strip("'")
            elif m and m[1] == var:
                hi, lo = int(m[2]), int(m[3] or m[2])
                s += format(k >> lo & (1 << hi - lo + 1) - 1, '0%db' % (hi - lo + 1))
            else:
                return None
    else:
        return None
    return int(s, 2) if len(s) == width and set(s) <= set('01') else None


def entries(regs, accessor):
    """{(name, number)} of an accessor."""
    out = set()
    for r in regs:
        for a in r.get('accessors', []):
            if a.get('name') != accessor:
                continue
            var = a.get('index_variable')
            ks = [k for i in a.get('indexes') or [] for k in range(i['start'], i['start'] + i['width'])] if var else [0]
            for e in a['encoding']:
                name = e['asmvalue']
                if not name or name.startswith('S3_') or name.startswith('S1_'):
                    continue
                for k in ks:
                    n = 0
                    for f, w in WIDTH.items():
                        b = bits(e['encodings'][f], w, var, k)
                        if b is None:
                            sys.exit(f'{accessor} {name}: {f} is no number')
                        n = n << w | b
                    out.add((name.replace(f'<{var}>', str(k)) if var else name, n))
    return out


def text(name, doc, words):
    body = textwrap.wrap(' '.join(words), 110)
    return f'-- | {doc}\n{name} :: String\n{name} = unwords\n  [ ' + '\n  , '.join(f'"{b}"' for b in body) + '\n  ]\n'


def module(path):
    regs = json.load(open(path))
    meta = regs[0]['_meta']['version']
    if (meta['build'], meta['schema']) != ('969', '3.1.1'):
        sys.exit(f'another version: {meta}')
    rd, wr = entries(regs, 'A64.MRS'), entries(regs, 'A64.MSRregister')
    of = lambda s: {n: sorted(a for a, b in s if b == n) for _, n in s}
    for s in (rd, wr):
        for n, names in of(s).items():
            if len(names) > 1:
                sys.exit(f'two names of {n:x}: {names}')
    words = [f'{a}{"" if (a, n) in rd & wr else "/R" if (a, n) in rd else "/W"}:{n:x}' for a, n in sorted(rd | wr, key=lambda e: (e[1], e[0]))]
    ops = [f'{i}/{a}:{n:x}' for i in ['AT', 'DC', 'IC', 'TLBI'] for a, n in sorted(entries(regs, f'A64.{i}'), key=lambda e: e[1])]
    return ('-- Copyright (C) 2026 Jonas Claeson\n-- SPDX-License-Identifier: AGPL-3.0-or-later\n'
            '-- | The names of AArch64\'s system registers and system instructions: GENERATED\n'
            '-- by isa/aarch64/tools/gen_aarch64_sysregs.py, which says what an entry is. Do\n'
            '-- not edit by hand; regenerate.\n--\n' + NOTICE
            + '\nmodule Disasm.ISA.AArch64.SysReg (sysRegs, sysOps) where\n\n'
            + text('sysRegs', 'NAME:number, NAME/R:number (only read), NAME/W:number (only written).', words)
            + '\n' + text('sysOps', 'INSTRUCTION/OPERATION:number.', ops))


def main():
    args = sys.argv[1:]
    if args[:1] == ['--check'] and len(args) == 3:
        same = open(args[1]).read() == module(args[2])
        print('agrees' if same else 'DIFFERS')
        sys.exit(not same)
    if len(args) != 1:
        sys.exit(__doc__)
    sys.stdout.write(module(args[0]))


main()
