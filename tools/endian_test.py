#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Compare little- vs big-endian word packing by how many image words
match a fixed-bit C28x opcode mask. Pure bytes in, no Haskell rebuild."""
import json
import sys


def masks(jpath):
    out = []
    for e in json.load(open(jpath)):
        w1 = e['words'][0]
        m = v = 0
        for i, c in enumerate(w1):
            bit = 15 - i
            if c == '0':
                m |= 1 << bit
            elif c == '1':
                m |= 1 << bit
                v |= 1 << bit
        out.append((m, v))
    return out


def words(data, big):
    for i in range(0, len(data) - 1, 2):
        lo, hi = data[i], data[i + 1]
        yield (hi << 8 | lo) if not big else (lo << 8 | hi)


def density(data, big, ms):
    hit = tot = 0
    for w in words(data, big):
        if w in (0xFFFF, 0x0000):   # erased / padding: ignore
            continue
        tot += 1
        if any((w & m) == v for (m, v) in ms):
            hit += 1
    return hit, tot


def main(binp, jp):
    data = open(binp, 'rb').read()
    ms = masks(jp)
    for big in (False, True):
        hit, tot = density(data, big, ms)
        print('%s: %d/%d words match a fixed-bit opcode = %.1f%%'
              % ('BE' if big else 'LE', hit, tot, 100 * hit / tot))


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2])
