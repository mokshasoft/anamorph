#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Every module under Anamorph/ is one that formal/check.sh checks.

Everything.agda is a list kept by hand: a module no root imports, by any
way, would be in the repository and never checked, and nothing would say
so. Prints those, and fails if there are any.
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ROOTS = ['Everything', 'Anamorph.Prim.Agrees']
IMPORT = re.compile(r'^\s*(?:open\s+)?import\s+(Anamorph[\w.]*)', re.M)


def path(module):
    return os.path.join(HERE, *module.split('.')) + '.agda'


def main():
    seen, work = set(), list(ROOTS)
    while work:
        m = work.pop()
        if m in seen:
            continue
        seen.add(m)
        with open(path(m), encoding='utf-8') as f:
            work += IMPORT.findall(f.read())
    there = {os.path.relpath(os.path.join(d, f), HERE)[:-len('.agda')].replace(os.sep, '.')
             for d, _, fs in os.walk(os.path.join(HERE, 'Anamorph')) for f in fs if f.endswith('.agda')}
    left = sorted(there - seen)
    for m in left:
        print(f'{m}: no root of formal/check.sh reaches it (add it to Everything.agda)')
    return 1 if left else 0


if __name__ == '__main__':
    sys.exit(main())
