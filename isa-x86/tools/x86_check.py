#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Compare our x86-64 listing with GNU objdump (Intel syntax), per address.

    x86_check.py <objdump -d -M intel --no-show-raw-insn output> <our listing>

Both are normalised: whitespace collapsed, "# ..." comments and "<sym>"
annotations dropped. NOP forms (multi-byte nops, cs/data16 prefixes) are
skipped. Prints the mismatches and a summary.
"""
import re
import sys


def norm(t):
    t = re.sub(r'#.*', '', t)
    t = re.sub(r'<[^>]*>', '', t)
    t = re.sub(r'\s+', ' ', t).strip()
    t = re.sub(r' ?, ?', ',', t)
    return t


def objdump(path):
    out = {}
    for line in open(path, errors='replace'):
        m = re.match(r'\s*([0-9a-f]+):\t(.*)', line)
        if m and m.group(2).strip():
            out[int(m.group(1), 16)] = norm(m.group(2))
    return out


def ours(path):
    out = {}
    for line in open(path, errors='replace'):
        m = re.match(r'([0-9a-f]+):\s+(?:[0-9a-f]{4} )*\s*(.*)', line)
        if m:
            out[int(m.group(1), 16)] = norm(re.sub(r';.*', '', m.group(2)))
    return out


def main():
    ref, mine = objdump(sys.argv[1]), ours(sys.argv[2])
    total = same = skipped = 0
    bad = []
    lo = min(mine) if mine else 0
    for a, t in sorted(ref.items()):
        if a < lo:              # .init/.plt before the swept range
            continue
        if 'nop' in t or t.startswith('(bad)') or t.startswith('data16'):
            skipped += 1
            continue
        total += 1
        u = mine.get(a)
        if u == t:
            same += 1
        else:
            bad.append((a, t, u))
    for a, t, u in bad[:60]:
        print(f'{a:x}: objdump: {t}\n{"":{len(f"{a:x}")}}  ours:    {u}')
    print(f'{same}/{total} identical ({100.0 * same / max(1, total):.3f}%), {skipped} nop lines skipped')


if __name__ == '__main__':
    main()
