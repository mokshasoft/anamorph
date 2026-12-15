#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Canonical import lists (checked by tools/scope-gate.py).

Every import's name list is sorted (types and constructors before
functions, then alphabetically; the same inside T(...)). An import that
fits in 100 columns stays on one line; a longer one gets one entry per
line:

    import           Disasm.IR.Typed
      ( Expr(Const, MemE, RegE)
      , Reg(regName)
      , widthOf
      )

and an entry's own list wraps below it when the entry is still too long.

Usage: tools/fmt-imports.py file.hs ...   (rewrites the files in place)
"""

import re
import sys

WIDTH = 100
DECL = re.compile(r'^import\s+(qualified\s+)?([A-Z][\w.]*)\s*(as\s+[A-Z][\w.]*)?\s*(\((.*)\))?\s*$', re.S)


def split_top(s):
    """Split on commas outside parentheses."""
    out, depth, cur = [], 0, ''
    for ch in s:
        if ch == '(':
            depth += 1
        elif ch == ')':
            depth -= 1
        if ch == ',' and depth == 0:
            out.append(cur.strip())
            cur = ''
        else:
            cur += ch
    if cur.strip():
        out.append(cur.strip())
    return out


def key(name):
    """Types and constructors first, then operators, then functions."""
    bare = name.split('(', 1)[0].strip()
    if bare.startswith('('):
        return (1, bare)
    return (0 if bare[:1].isupper() else 2, bare.lower(), bare)


def entry(e):
    """An entry with its own list sorted: T(b, a) -> T(a, b)."""
    m = re.match(r'^(type\s+|pattern\s+)?(\([^)]*\)|[\w\']+)\s*\((.*)\)$', e, re.S)
    if not m:
        return re.sub(r'\s+', ' ', e)
    subs = sorted(split_top(m.group(3)), key=key)
    return f'{m.group(1) or ""}{m.group(2)}({", ".join(subs)})'


def wrap_entry(e, indent):
    """An entry too long for a line: its list below it, filled to WIDTH."""
    m = re.match(r'^(.*?\()(.*)\)$', e, re.S)
    if not m or len(indent) + len(e) <= WIDTH:
        return [e]
    head, subs = m.group(1), split_top(m.group(2))
    lines, cur = [head.rstrip('(')], indent + '    ( '
    for i, s in enumerate(subs):
        piece = s + (', ' if i < len(subs) - 1 else '')
        if len(cur) + len(piece) > WIDTH and cur.strip() not in ('(', ''):
            lines.append(cur.rstrip())
            cur = indent + '      '
        cur += piece
    lines.append(cur.rstrip() + ' )')
    return [lines[0]] + [l[len(indent):] for l in lines[1:]]


def fmt(decl):
    """The canonical form of one import declaration, or None when it does
    not parse (the scope gate reports that)."""
    m = DECL.match(re.sub(r'\s+', ' ', decl).strip())
    if not m:
        return None
    qual, mod, alias, lst = m.group(1), m.group(2), m.group(3), m.group(5)
    head = ('import qualified ' if qual else 'import           ') + mod + (' ' + alias if alias else '')
    if lst is None:
        return head
    entries = sorted((entry(e) for e in split_top(lst)), key=key)
    one = f'{head} ({", ".join(entries)})'
    if len(one) <= WIDTH:
        return one
    out = [head]
    for i, e in enumerate(entries):
        lead = '  ( ' if i == 0 else '  , '
        parts = wrap_entry(e, '    ')
        out.append(lead + parts[0])
        out += ['    ' + p for p in parts[1:]]
    out.append('  )')
    return '\n'.join(out)


def import_end(lines, i):
    """The line after the import declaration starting at line i: it runs
    on over every indented line, blank ones included."""
    j = i + 1
    while j < len(lines) and lines[j][:1] in (' ', '\t'):
        j += 1
    while j > i + 1 and not lines[j - 1].strip():
        j -= 1
    return j


def main(files):
    for path in files:
        lines = open(path).read().split('\n')
        out, i = [], 0
        while i < len(lines):
            if lines[i].startswith('import '):
                j = i + 1
                j = import_end(lines, i)
                decl = '\n'.join(lines[i:j])
                out.append(fmt(decl) or decl)
                i = j
            else:
                out.append(lines[i])
                i += 1
        open(path, 'w').write('\n'.join(out))


if __name__ == '__main__':
    main(sys.argv[1:])
