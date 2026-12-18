#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Extract the multi-syntax (column-table) C28x encodings from SPRU430F.

A table block starts on a header line containing both "Syntax Options"
and "Opcode". Each following row is "<syntax>  <16-bit pattern>  <obj>
<rpt> <cyc>"; a line that is only a pattern (no syntax) is the second
word of the previous row. The block ends at Operands/Description/Flags.
"""
import json
import re
import sys

GROUP = r'[01A-Za-z]{4}'
PAT = re.compile(r'(%s)\s+(%s)\s+(%s)\s+(%s)' % (GROUP, GROUP, GROUP, GROUP))
PAT_AT = re.compile(r'^(%s)\s+(%s)\s+(%s)\s+(%s)' % (GROUP, GROUP, GROUP, GROUP))
END = ('Operands', 'Description', 'Flags and Modes', 'Restrictions',
       'Repeat', 'Example')


def has_fixed(bits):
    return any(c in '01' for c in bits)


FIELD = set('ABCDFHILMNORSTnmxX')   # legal field letters (SHFT, COND, A, L, C, n, m, B, M, I, R, x)


def find_pattern(line):
    """Return (bits, start_index) for the RIGHTMOST 16-bit pattern whose
    letters are all legal field letters. The opcode column sits to the
    right of the syntax column, so the rightmost valid match is the real
    opcode and avoids matching 4-letter mnemonic words on the left."""
    best = None
    for i in range(len(line)):
        m = PAT_AT.match(line[i:])
        if not m:
            continue
        bits = ''.join(m.groups())
        letters = [c for c in bits if c not in '01']
        if letters and not all(c in FIELD for c in letters):
            continue
        best = (bits, i)      # keep the rightmost valid match
    return best


def main(path):
    lines = open(path, encoding='utf-8', errors='replace').read().splitlines()
    entries = []
    i, n = 0, len(lines)
    while i < n:
        line = lines[i]
        if 'Syntax Options' in line and 'Opcode' in line:
            # enter table mode
            i += 1
            rows = []
            while i < n:
                s = lines[i].strip()
                if any(s.startswith(e) for e in END):
                    break
                found = find_pattern(lines[i])
                if found:
                    bits, start = found
                    syntax = lines[i][:start].strip()
                    if syntax:
                        rows.append({'syntax': syntax, 'words': [bits]})
                    elif has_fixed(bits) is False and rows:
                        rows[-1]['words'].append(bits)   # word2 continuation
                    elif rows and not syntax:
                        rows[-1]['words'].append(bits)
                i += 1
            for r in rows:
                if not (r['words'] and has_fixed(r['words'][0])):
                    continue
                mnem = re.split(r'[ ,]', r['syntax'], maxsplit=1)[0]
                # a real mnemonic is upper-case letters/digits (e.g. MOVL,
                # CLRC, ADDB, C27MAP); reject wrapped operand text like ACC:P
                if not mnem or not re.fullmatch(r'[A-Z][A-Z0-9]*', mnem):
                    continue
                entries.append({'syntax': r['syntax'],
                                'mnemonic': mnem,
                                'words': r['words']})
            continue
        i += 1
    json.dump(entries, sys.stdout, indent=1)
    print('# table-form entries:', len(entries), file=sys.stderr)


if __name__ == '__main__':
    main(sys.argv[1])
