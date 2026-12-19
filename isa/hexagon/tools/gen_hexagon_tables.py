#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Generate isa/hexagon/Disasm/ISA/Hexagon/Op.hs and Tables.hs from LLVM's
public description of the Hexagon instruction set.

The input is what llvm-tblgen makes of LLVM's Hexagon.td (LLVM 21.1.8,
llvm/lib/Target/Hexagon, Apache-2.0 WITH LLVM-exception; the encodings in it
are Qualcomm's, published in the Hexagon V7x Programmer's Reference Manual):

    cd llvm-21.1.8.src/lib/Target/Hexagon
    llvm-tblgen --dump-json -I ../../../include -I . Hexagon.td -o hexagon.json
    python3 -I isa/hexagon/tools/gen_hexagon_tables.py hexagon.json isa/hexagon/Disasm/ISA/Hexagon

What is kept: every scalar instruction LLVM's disassembler decodes (its
DecoderNamespaces "", MustExtend and the five duplex sub-instruction ones),
for the newest core (V79), with the audio and CABAC extensions. Not kept:
HVX (EXT_mmvec, the UseHVX* predicates), what is only for the compiler or
the assembler (isCodeGenOnly, isPseudo, isAsmParserOnly), and trap1 of
before V65 (PS_trap1, the same bits as J2_trap1). Kept besides, not
decoded: the forms the disassembler renames allocframe, deallocframe and
dealloc_return to when they use r29/r30/r31:30 (`remap` in the decoder).

One row per instruction, a string the decoder reads
(Disasm.ISA.Hexagon.Decode, `parseRow`):

    space value mask ext newop newprod<TAB>asm<TAB>op;op;...

- space: N (normal), M (only with an extender), A L1 L2 S1 S2 (duplex
  halves, 13 bits), R (renamed form, not decoded)
- value, mask: hex; the parse bits (15:14) are not in the mask
- ext: '-' or idx,signed,bits,align[,X]: the operand a constant extender
  extends, as LLVM's opExtendable/isExtentSigned/opExtentBits/
  opExtentAlign; X: always extended (isExtended)
- newop: the operand that reads a new value (isNewValue/opNewValue), or -1
- newprod: the operand whose register is the new value it makes
  (hasNewValue/opNewValue), or -1
- asm: LLVM's AsmString
- op: name:kind:runs. Operands in the order of LLVM's MCInst: outputs, then
  inputs; an input tied to an output repeats it. kind: r.CLASS (register
  class), s.N (signed, N bits), s.x (signed, as many bits as the extent),
  u (unsigned), b (branch target, pc-relative), n1 (the constant -1),
  sgp (the register pair sgp1:0), t.I (tied to operand I). runs: the
  fields bits, inst-bit.length.value-bit, comma separated.
"""
import json
import os
import re
import sys

SPACES = {'': 'N', 'MustExtend': 'M', 'SUBINSN_A': 'A', 'SUBINSN_L1': 'L1',
          'SUBINSN_L2': 'L2', 'SUBINSN_S1': 'S1', 'SUBINSN_S2': 'S2'}

# Renamed forms (HexagonDisassembler.cpp, remapInstruction).
REMAPPED = ['S6_allocframe_to_raw', 'L6_deallocframe_map_to_raw', 'L6_return_map_to_raw',
            'L4_return_map_to_raw_t', 'L4_return_map_to_raw_f',
            'L4_return_map_to_raw_tnew_pt', 'L4_return_map_to_raw_fnew_pt',
            'L4_return_map_to_raw_tnew_pnt', 'L4_return_map_to_raw_fnew_pnt']

REGCLASSES = {'IntRegs', 'DoubleRegs', 'PredRegs', 'GeneralSubRegs', 'GeneralDoubleLow8Regs',
              'ModRegs', 'CtrRegs', 'CtrRegs64', 'GuestRegs', 'GuestRegs64', 'SysRegs',
              'SysRegs64'}

# The widths LLVM's signed decoders extend from (HexagonDepDecoders.inc).
SIGNED = {'s6_0Imm': 6, 's31_1Imm': 12, 's30_2Imm': 13, 's29_3Imm': 14, 's3_0Imm': 3,
          's4_0Imm': 4, 's4_1Imm': 5, 's4_2Imm': 6, 's4_3Imm': 7, 's6_3Imm': 9, 's8_0Imm': 8}


# How LLVM's disassembler reads a register field (HexagonDisassembler.cpp,
# Decode*RegisterClass): the registers by field value ('' where it fails).
# DoubleRegs and SysRegs64 are indexed by the field shifted right by one,
# which the decoder does; the rest by the field.
def _seq(fmt, a, b):
    return [fmt.format(i) for i in range(a, b)]


CLASSES = {
    'IntRegs': _seq('R{}', 0, 32),
    'GeneralSubRegs': _seq('R{}', 0, 8) + _seq('R{}', 16, 24),
    'DoubleRegs': _seq('D{}', 0, 16),
    'GeneralDoubleLow8Regs': ['D0', 'D1', 'D2', 'D3', 'D8', 'D9', 'D10', 'D11'],
    'PredRegs': _seq('P{}', 0, 4),
    'ModRegs': ['M0', 'M1'],
    'CtrRegs': ['SA0', 'LC0', 'SA1', 'LC1', 'P3_0', 'C5', 'M0', 'M1', 'USR', 'PC', 'UGP', 'GP',
                'CS0', 'CS1', 'UPCYCLELO', 'UPCYCLEHI', 'FRAMELIMIT', 'FRAMEKEY', 'PKTCOUNTLO',
                'PKTCOUNTHI'] + [''] * 10 + ['UTIMERLO', 'UTIMERHI'],
    'CtrRegs64': ['C1_0', '', 'C3_2', '', 'C5_4', '', 'C7_6', '', 'C9_8', '', 'C11_10', '',
                  'CS', '', 'UPCYCLE', '', 'C17_16', '', 'PKTCOUNT', ''] + [''] * 10 + ['UTIMER', ''],
    'GuestRegs': ['GELR', 'GSR', 'GOSP', 'G3'] + _seq('G{}', 4, 16)
                 + ['GPMUCNT4', 'GPMUCNT5', 'GPMUCNT6', 'GPMUCNT7', 'G20', 'G21', 'G22', 'G23',
                    'GPCYCLELO', 'GPCYCLEHI', 'GPMUCNT0', 'GPMUCNT1', 'GPMUCNT2', 'GPMUCNT3',
                    'G30', 'G31'],
    'GuestRegs64': [x for i in range(0, 32, 2) for x in (f'G{i + 1}_{i}', '')],
    'SysRegs': ['SGP0', 'SGP1', 'STID', 'ELR', 'BADVA0', 'BADVA1', 'SSR', 'CCR', 'HTID', 'BADVA',
                'IMASK'] + _seq('S{}', 11, 16)
               + ['EVB', 'MODECTL', 'SYSCFG', 'S19', 'S20', 'VID'] + _seq('S{}', 22, 27)
               + ['CFGBASE', 'DIAG', 'REV', 'PCYCLELO', 'PCYCLEHI', 'ISDBST', 'ISDBCFG0',
                  'ISDBCFG1', 'S35', 'BRKPTPC0', 'BRKPTCFG0', 'BRKPTPC1', 'BRKPTCFG1',
                  'ISDBMBXIN', 'ISDBMBXOUT', 'ISDBEN', 'ISDBGPR'] + _seq('S{}', 44, 48)
               + ['PMUCNT0', 'PMUCNT1', 'PMUCNT2', 'PMUCNT3', 'PMUEVTCFG', 'PMUCFG']
               + _seq('S{}', 54, 81),
    'SysRegs64': ['SGP1_0'] + [f'S{i + 1}_{i}' for i in range(2, 80, 2)],
}


def num(bits):
    """A tablegen bits<N> value (a list, least significant first)."""
    return sum(b << i for i, b in enumerate(bits))


def keep(d, n):
    r = d[n]
    if r['DecoderNamespace'] not in SPACES:
        return False
    if r['isCodeGenOnly'] or r['isPseudo'] or r['isAsmParserOnly']:
        return False
    preds = [p['def'] for p in r['Predicates']]
    if any(p.startswith('UseHVX') for p in preds) or 'HasPreV65' in preds:
        return False
    return True


def runs(fields):
    """[(inst bit, var bit)] -> inst.len.var runs."""
    out = []
    for ib, vb in sorted(fields):
        if out and out[-1][0] + out[-1][1] == ib and out[-1][2] + out[-1][1] == vb:
            out[-1][1] += 1
        else:
            out.append([ib, 1, vb])
    return ','.join(f'{a}.{b}.{c}' for a, b, c in out)


def row(d, n, space):
    r = d[n]
    width = 13 if space in ('A', 'L1', 'L2', 'S1', 'S2') else 32
    value = mask = 0
    fields = {}
    for i, b in enumerate(r.get('Inst', [])[:width]):
        if b is None:
            continue
        if isinstance(b, int):
            mask |= 1 << i
            value |= b << i
        else:
            assert b['kind'] == 'varbit', (n, b)
            fields.setdefault(b['var'], []).append((i, b['index']))
    if space != 'R':
        assert mask & 0xC000 == 0 or width == 13, n
    args = [(a[0]['def'], a[1]) for a in r['OutOperandList']['args'] + r['InOperandList']['args']]
    names = [a[1] for a in args]
    ties = {}
    for c in (r.get('Constraints') or '').split(','):
        m = re.match(r'\s*\$(\w+)\s*=\s*\$(\w+)\s*$', c)
        if m:
            ties[m.group(2)] = m.group(1)
        else:
            assert not c.strip(), (n, c)
    ops = []
    ext_bits = num(r['opExtentBits'])
    for ty, name in args:
        if name in ties:
            kind = f't.{names.index(ties[name])}'
            assert name not in fields
        elif ty in REGCLASSES:
            kind = f'r.{ty}'
        elif ty in SIGNED:
            kind = f's.{SIGNED[ty]}'
        elif ty == 's32_0Imm':
            kind = 's.x'
        elif ty in ('b30_2Imm', 'b13_2Imm', 'b15_2Imm', 'a30_2Imm'):
            kind = 'b'
        elif ty == 'n1Const':
            kind = 'n1'
        elif ty == 'sgp10Const':
            kind = 'sgp'
        elif re.match(r'u\d+_\dImm$', ty):
            kind = 'u'
        else:
            raise SystemExit(f'{n}: operand type {ty} not known')
        if kind.split('.')[0] in ('r', 's', 'u', 'b'):
            assert name in fields or space == 'R', (n, name)
        ops.append(f'{name}:{kind}:{runs(fields.get(name, []))}')
    ext = '-'
    if r['isExtendable'][0] or r['isExtended'][0]:
        ext = f"{num(r['opExtendable'])},{r['isExtentSigned'][0]},{ext_bits},{num(r['opExtentAlign'])}"
        if r['isExtended'][0]:
            ext += ',X'
    newop = num(r['opNewValue']) if r['isNewValue'][0] else -1
    newprod = num(r['opNewValue']) if r['hasNewValue'][0] else -1
    asm = r['AsmString']
    assert '\t' not in asm, (n, asm)
    return f'{space} {value:x} {mask:x} {ext} {newop} {newprod}\t{asm}\t' + ';'.join(ops), (value, mask, width)


def con(n):
    """The Op constructor: LLVM's name, its first letter capital (dep_A2_addsat)."""
    return n[0].upper() + n[1:]


def hs(s):
    return '"' + s.replace('\\', '\\\\').replace('"', '\\"').replace('\t', '\\t') + '"'


def main(jpath, outdir):
    d = json.load(open(jpath))
    names = sorted(n for n in d['!instanceof']['HInst'] if keep(d, n))
    rows = []
    for n in names:
        rows.append((n,) + row(d, n, SPACES[d[n]['DecoderNamespace']]))
    for n in REMAPPED:
        rows.append((n,) + row(d, n, 'R'))
    # Two rows of one space that some word matches both of: report them, the
    # decoder takes the one with more fixed bits (LLVM's decoder tree does).
    by = {}
    for n, s, (v, m, _) in rows:
        by.setdefault(s.split(' ')[0], []).append((n, v, m))
    clash = 0
    for sp, rs in by.items():
        if sp == 'R':
            continue
        for i, (a, va, ma) in enumerate(rs):
            for b, vb, mb in rs[i + 1:]:
                common = ma & mb
                if va & common == vb & common:
                    if ma != mb and (ma & mb) in (ma, mb):
                        continue
                    clash += 1
                    print(f'overlap in {sp}: {a} {b}', file=sys.stderr)
    with open(os.path.join(outdir, 'Op.hs'), 'w') as f:
        f.write('''-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | The Hexagon instructions, one constructor each, named as LLVM names them
-- (with a capital first letter):
-- GENERATED by isa/hexagon/tools/gen_hexagon_tables.py from LLVM 21.1.8's Hexagon.td. Do
-- not edit by hand; regenerate.
module Disasm.ISA.Hexagon.Op (Op(..)) where

data Op
''')
        for i, (n, _, _) in enumerate(rows):
            f.write(f'  {"=" if i == 0 else "|"} {con(n)}\n')
        f.write('  deriving (Eq, Ord, Show, Enum, Bounded)\n')
    with open(os.path.join(outdir, 'Tables.hs'), 'w') as f:
        f.write('''-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | The Hexagon encodings: GENERATED by isa/hexagon/tools/gen_hexagon_tables.py from LLVM
-- 21.1.8's Hexagon.td (the encodings of Qualcomm's Hexagon V7x Programmer's
-- Reference Manual, as LLVM has them). Do not edit by hand; regenerate. The
-- format of a row is said in the script.
module Disasm.ISA.Hexagon.Tables (classes, rows) where

import qualified Disasm.ISA.Hexagon.Op as Op

rows :: [(Op.Op, String)]
rows =
''')
        for i, (n, s, _) in enumerate(rows):
            f.write(f'  {"[" if i == 0 else ","} (Op.{con(n)}, {hs(s)})\n')
        f.write('  ]\n\n')
        f.write("""-- | The registers of each class by the value of its field, as LLVM's
-- disassembler has them (HexagonDisassembler.cpp); "" where it fails.
classes :: [(String, [String])]
classes =
""")
        for i, (c, regs) in enumerate(sorted(CLASSES.items())):
            names = [d[r]['AsmName'] if r else '' for r in regs]
            f.write(f'  {"[" if i == 0 else ","} ({hs(c)}, [{", ".join(hs(x) for x in names)}])\n')
        f.write('  ]\n')
    print(f'{len(rows)} rows, {clash} overlaps', file=sys.stderr)


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2])
