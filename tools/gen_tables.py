#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Generate Disasm/ISA/C28x/Tables.hs from the extracted encodings JSON.

Entries are sorted most-specific-first (by count of fixed 0/1 bits in
word1, descending) so a specific encoding wins over a general one.
"""
import json
import sys


def fixed_bits(words):
    return sum(1 for c in words[0] if c in '01')


def hs_escape(s):
    return s.replace('\\', '\\\\').replace('"', '\\"')


def main(jpath):
    entries = json.load(open(jpath))
    # de-duplicate on (mnemonic, words); keep first syntax seen
    seen = {}
    for e in entries:
        key = (e['mnemonic'], tuple(e['words']))
        if key not in seen:
            seen[key] = e
    uniq = list(seen.values())
    uniq.sort(key=lambda e: fixed_bits(e['words']), reverse=True)

    out = []
    out.append('-- | C28x opcode table — GENERATED from TI SPRU430F by')
    out.append('-- tools/gen_tables.py. Do not edit by hand; regenerate.')
    out.append('--')
    out.append('-- Each row is one confirmed SPRU430 encoding. Sorted')
    out.append('-- most-specific-first (most fixed bits) so specific')
    out.append('-- encodings win over general ones in the first-match decoder.')
    out.append('module Disasm.ISA.C28x.Tables (patterns) where')
    out.append('')
    out.append('import Disasm.ISA.C28x.Pattern (Pattern, mkPattern)')
    out.append('')
    out.append('patterns :: [Pattern]')
    out.append('patterns =')
    for i, e in enumerate(uniq):
        lead = '  [ ' if i == 0 else '  , '
        words = ', '.join('"%s"' % w for w in e['words'])
        out.append('%smkPattern "%s" "%s" [%s]'
                   % (lead, hs_escape(e['syntax']), hs_escape(e['mnemonic']), words))
    out.append('  ]')
    out.append('')
    sys.stdout.write('\n'.join(out))
    print('# wrote %d patterns' % len(uniq), file=sys.stderr)


if __name__ == '__main__':
    main(sys.argv[1])
