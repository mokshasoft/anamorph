#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Write isa/riscv/Disasm/ISA/RiscV/Rows.hs from riscv-opcodes.

    python3 -I isa/riscv/tools/gen_riscv_rows.py            write it
    python3 -I isa/riscv/tools/gen_riscv_rows.py --check    compare, exit 1 if it differs

The input is isa/riscv/tools/riscv-opcodes: files of
github.com/riscv/riscv-opcodes at commit a97ddb2afb31, unchanged, under its
licence (BSD-3-Clause, LICENSE there). It says which bits an instruction
fixes and where its fields are. It does not say how an immediate's bits are
permuted, nor exactly which field values are reserved (by it c.li has no
rd = 0, which is a hint): both are by hand in Table.hs.

The word of 16 zeros is not in it: the manual defines it to be illegal, and
compilers use it where code must not go (c.unimp).

A line that starts with $pseudo_op is another name for some of an
instruction's words, and is left out, but for the words of one width that are
only there, as RV32's shifts by a constant.
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, 'riscv-opcodes')
OUT = os.path.join(HERE, '..', 'Disasm', 'ISA', 'RiscV', 'Rows.hs')

# lifted or said to be a Todo: files for both widths, for RV32, for RV64
LONG = (['rv_i', 'rv_m', 'rv_a', 'rv_zicsr', 'rv_zifencei', 'rv_system', 'rv_s'], [], ['rv64_i', 'rv64_m', 'rv64_a'])
SHORT = (['rv_c'], ['rv32_c'], ['rv64_c'])
# known to be instructions, and not decoded yet
LATER = (['rv_f', 'rv_d', 'rv_zba', 'rv_zbb', 'rv_zbs', 'rv_zicond', 'rv_zawrs', 'rv_zicbo', 'rv_sdext'], [],
         ['rv64_f', 'rv64_d', 'rv64_zba', 'rv64_zbb', 'rv64_zbs'])
LATER_SHORT = (['rv_c_d', 'rv_zcb'], ['rv32_c_f'], ['rv64_zcb'])
# the words of one width that are $pseudo_op lines
OF32 = {'rv32_i': ['slli', 'srli', 'srai'], 'rv32_c': ['c.srli', 'c.srai', 'c.slli']}
OF32_LATER = {'rv32_zbb': ['zext.h.rv32', 'rev8.rv32', 'rori.rv32'],
              'rv32_zbs': ['bclri.rv32', 'bexti.rv32', 'binvi.rv32', 'bseti.rv32']}
OF64_LATER = {'rv64_zbb': ['zext.h']}
# control registers of extensions that are not ratified, which LLVM 21 has no
# names for either: their numbers may still become others'
NO_NAME = set("""utvt unxti uintstatus uscratchcsw uscratchcswl stvt snxti sintstatus sscratchcsw sscratchcswl
    mtvt mnxti mintstatus mscratchcsw mscratchcswl mtype mpmpdeleg spmpen spmpenh""".split())


def read(name):
    with open(os.path.join(SRC, name)) as f:
        return [t for t in (ln.split('#')[0].strip() for ln in f) if t]


FIELDS = {}
for ln in read('arg_lut.csv'):
    n, hi, lo = (t.strip().strip('"') for t in ln.split(','))
    FIELDS[n] = (int(hi), int(lo))


def row(name, parts, bits):
    """(name, [(lowest bit, length, value or None, field)]), lowest first;
    every bit of the word in one of them."""
    fs = []
    for p in parts:
        m = re.fullmatch(r'(\d+)(?:\.\.(\d+))?=(\w+)', p)
        if m:
            hi = int(m[1])
            lo = int(m[2] or hi)
            fs.append((lo, hi - lo + 1, int(m[3], 0), None))
        else:
            hi, lo = FIELDS[p]
            fs.append((lo, hi - lo + 1, None, p))
    fs.sort()
    at = 0
    for lo, n, v, _ in fs:
        assert lo == at and (v is None or v < 1 << n), (name, parts)
        at = lo + n
    assert at == bits, (name, parts)
    return name, fs


def rows(files, bits):
    return [row(t.split()[0], t.split()[1:], bits) for f in files for t in read(f) if not t.startswith('$')]


def pseudo(which, bits):
    out = []
    for f, names in which.items():
        for n in names:
            # $pseudo_op of::what name fields...
            (parts,) = [t.split()[3:] for t in read(f) if t.startswith('$') and t.split()[2] == n]
            out.append(row(n, parts, bits))
    return out


def sized(files, bits, more=(), more64=()):
    both, x32, x64 = files
    return rows(both, bits), rows(x32, bits) + list(more), rows(x64, bits) + list(more64)


def con(name):
    return name.upper().replace('.', '_')


def pattern(fs):
    return '[' + ', '.join(f'Free {n}' if v is None else f'Fix {n} {v}' for _, n, v, _ in fs) + ']'


def table(name, doc, groups, op=True):
    both, x32, x64 = groups
    typ = '(Op, Pattern)' if op else 'Pattern'
    out = ['', f'-- | {doc}', f'{name} :: Xlen -> [{typ}]', f'{name} x = {name}Both ++ case x of', f'  X32 -> {name}32', f'  X64 -> {name}64', '']
    for suffix, rs in (('Both', both), ('32', x32), ('64', x64)):
        out.append(f'{name}{suffix} :: [{typ}]')
        if not rs:
            out.append(f'{name}{suffix} = []')
        for i, (n, fs) in enumerate(rs):
            what = ' '.join(f for _, _, _, f in fs if f)
            head = f'{name}{suffix} =\n  [ ' if i == 0 else '  , '
            note = (n + ': ' if not op else '') + what
            out.append(head + (f'({con(n)}, {pattern(fs)})' if op else pattern(fs)) + (f'  -- {note}' if note else ''))
        if rs:
            out.append('  ]')
        out.append('')
    return out[:-1]


def csrs(name):
    named = [(int(a, 16), n.strip().strip('"')) for a, n in (ln.split(',') for ln in read(name))]
    return [(a, n) for a, n in named if n not in NO_NAME]


def text():
    long_, short = sized(LONG, 32, pseudo({'rv32_i': OF32['rv32_i']}, 32)), sized(SHORT, 16, pseudo({'rv32_c': OF32['rv32_c']}, 16))
    short[0].append(row('c.unimp', ['15..0=0'], 16))
    ops = list(dict.fromkeys(n for g in (long_, short) for rs in g for n, _ in rs))
    out = ['-- Copyright (C) 2026 Jonas Claeson',
           '-- SPDX-License-Identifier: AGPL-3.0-or-later',
           '-- | The encodings of RISC-V, generated by isa/riscv/tools/gen_riscv_rows.py',
           '-- from riscv-opcodes (a97ddb2afb31, BSD-3-Clause: isa/riscv/tools/riscv-opcodes/LICENSE).',
           '-- Do not edit.',
           'module Disasm.ISA.RiscV.Rows',
           '  ( Op(..)', '  , opName', '  , long', '  , short', '  , laterLong', '  , laterShort', '  , csrs', '  ) where', '',
           'import           Anamorph.Isa.Table (Field(Fix, Free), Pattern)',
           'import           Disasm.ISA.RiscV.Insn (Xlen(X32, X64))', '',
           '-- | The instructions by the names of the manual, a dot written as @_@.',
           'data Op']
    out += [('  = ' if i == 0 else '  | ') + con(n) for i, n in enumerate(ops)]
    out += ['  deriving (Eq, Ord, Enum, Bounded, Show)', '', '-- | As an assembler has it.', 'opName :: Op -> String', 'opName op = case op of']
    out += [f'  {con(n)} -> "{n}"' for n in ops]
    out += table('long', 'The instructions of 32 bits, lowest bits first; beside each, its free fields in that order.', long_)
    out += table('short', 'Those of 16 bits.', short)
    out += table('laterLong', 'Instructions of 32 bits that are known and not decoded yet.', sized(LATER, 32, pseudo(OF32_LATER, 32), pseudo(OF64_LATER, 32)), False)
    out += table('laterShort', 'Those of 16 bits.', sized(LATER_SHORT, 16), False)
    out += ['', '-- | The names of the control and status registers.', 'csrs :: Xlen -> [(Integer, String)]',
            'csrs x = csrsBoth ++ case x of', '  X32 -> csrs32', '  X64 -> []']
    for n, f in (('csrsBoth', 'csrs.csv'), ('csrs32', 'csrs32.csv')):
        out += ['', f'{n} :: [(Integer, String)]', f'{n} =']
        out += [('  [ ' if i == 0 else '  , ') + f'({a}, "{t}")' for i, (a, t) in enumerate(csrs(f))] + ['  ]']
    return '\n'.join(out) + '\n'


def main():
    new = text()
    if sys.argv[1:] == ['--check']:
        with open(OUT) as f:
            same = f.read() == new
        print('riscv rows: ' + ('as generated' if same else 'DIFFER from what the generator gives'))
        sys.exit(0 if same else 1)
    with open(OUT, 'w') as f:
        f.write(new)


if __name__ == '__main__':
    main()
