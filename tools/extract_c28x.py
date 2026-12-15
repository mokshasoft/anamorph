#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Extract C28x instruction encodings from SPRU430F plain text.

Reads the pdftotext -layout dump and emits JSON entries:
  {"syntax": "...", "mnemonic": "...", "words": ["pattern16", "pattern16?"]}

Handles the simple form:
    Syntax Options   <syntax>
    Opcode           <16-bit pattern>            (+ optional 2nd-word line)

A 16-bit pattern is four groups of 4 chars from [01] plus field letters
(A L C S H F T N n etc.). Fixed bits are 0/1; everything else is a field.
This pass covers the single-syntax entries; the multi-syntax column tables
are extracted separately.
"""
import json
import re
import sys

GROUP = r'[01A-Za-z]{4}'
PAT16 = re.compile(r'^\s*(%s)\s+(%s)\s+(%s)\s+(%s)\s*$' % (GROUP, GROUP, GROUP, GROUP))


def is_pattern_line(line, require_fixed=True):
    m = PAT16.match(line)
    if not m:
        return None
    bits = ''.join(m.groups())
    # word1 must contain some fixed 0/1 bits to be a real opcode pattern;
    # word2 may be a pure immediate (all field letters, e.g. CCCCCCCC...).
    if require_fixed and not any(c in '01' for c in bits):
        return None
    return bits


def main(path):
    lines = open(path, encoding='utf-8', errors='replace').read().splitlines()
    entries = []
    last_syntax = None
    i = 0
    n = len(lines)
    while i < n:
        line = lines[i]
        s = line.strip()
        if s.startswith('Syntax Options') and len(s) > len('Syntax Options'):
            # simple form: "Syntax Options   ADD AX, loc16"
            last_syntax = s[len('Syntax Options'):].strip()
        elif s.startswith('Opcode'):
            rest = s[len('Opcode'):].strip()
            w1 = is_pattern_line('    ' + rest)
            if w1 and last_syntax:
                words = [w1]
                # look ahead for a 2nd-word continuation (next non-blank line
                # that is itself a bare 16-bit pattern)
                j = i + 1
                while j < n and not lines[j].strip():
                    j += 1
                if j < n:
                    w2 = is_pattern_line(lines[j], require_fixed=False)
                    if w2:
                        words.append(w2)
                mnem = re.split(r'[ ,]', last_syntax, 1)[0]
                entries.append({'syntax': last_syntax,
                                'mnemonic': mnem,
                                'words': words})
                last_syntax = None  # consume
        i += 1
    json.dump(entries, sys.stdout, indent=1)
    print()
    print('# count:', len(entries), file=sys.stderr)


if __name__ == '__main__':
    main(sys.argv[1])
