#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Branch self-consistency check.

Parse the linear disassembly, collect instruction start addresses, then
for every 16-bit-offset branch (B ...,COND) test several PC-reference
hypotheses and report how often the computed target lands on an
instruction boundary. A correct decode + endianness should score high;
random/mis-decoded data should not.
"""
import re
import sys

LINE = re.compile(r'^([0-9a-f]{8}):\s+((?:[0-9a-f]{4}\s)+)\s*(\S+)(.*)$')


def parse(path):
    boundaries = set()
    branches = []           # (addr, words[])
    for ln in open(path):
        m = LINE.match(ln)
        if not m:
            continue
        addr = int(m.group(1), 16)
        words = [int(x, 16) for x in m.group(2).split()]
        mnem = m.group(3)
        boundaries.add(addr)
        if mnem == 'B' and len(words) == 2:      # B 16bitOffset,COND
            branches.append((addr, words))
    return boundaries, branches


def s16(x):
    return x - 0x10000 if x & 0x8000 else x


def main(path):
    bnd, br = parse(path)
    print('instructions: %d   16-bit B branches: %d' % (len(bnd), len(br)))
    hyp = {
        'addr+off':        lambda a, w: a + s16(w[1]),
        'addr+1+off':      lambda a, w: a + 1 + s16(w[1]),
        'addr+2+off':      lambda a, w: a + 2 + s16(w[1]),
    }
    for name, f in hyp.items():
        hit = sum(1 for a, w in br if f(a, w) in bnd)
        print('  %-12s %5d/%d on boundary = %.1f%%'
              % (name, hit, len(br), 100 * hit / max(1, len(br))))


if __name__ == '__main__':
    main(sys.argv[1])
