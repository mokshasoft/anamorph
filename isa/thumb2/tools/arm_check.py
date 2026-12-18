#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Compare our Thumb2 listing with a capstone listing, instruction by
instruction (aligned by address).

    python3 -I isa/thumb2/tools/arm_check.py capstone.asm ours.asm [examples-per-group]

Reports exact text matches over addresses both listings decode, mismatches
grouped by (capstone mnemonic -> our mnemonic) with examples, and addresses
only one side has (where the two sweeps fall out of step, usually inside
data). Whitespace is normalised; nothing else is.
"""
import collections
import re
import sys

CAP = re.compile(r'^0x([0-9A-Fa-f]{8}):\s+([0-9a-f]+)\s+(.*?)\s*$')
OURS = re.compile(r'^([0-9a-f]{8}):\s+((?:[0-9a-f]{4}\s)+)\s*(.*?)\s*$')


def norm(t):
    t = t.split(' ; ')[0]          # our listing's "; =0x..." literal comments
    return ' '.join(t.split())


def load(path, rx):
    out = {}
    for ln in open(path):
        m = rx.match(ln)
        if m:
            out[int(m.group(1), 16)] = (m.group(2).strip(), norm(m.group(3)))
    return out


def main():
    cap = load(sys.argv[1], CAP)
    ours = load(sys.argv[2], OURS)
    nex = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    common = sorted(set(cap) & set(ours))
    groups = collections.defaultdict(list)
    same = 0
    for a in common:
        c, o = cap[a][1], ours[a][1]
        if c == o:
            same += 1
        else:
            groups[(c.split(' ')[0], o.split(' ')[0])].append((a, cap[a][0], c, o))
    print(f'capstone {len(cap)}  ours {len(ours)}  common addresses {len(common)}')
    print(f'exact match {same}/{len(common)} = {100.0 * same / max(1, len(common)):.3f}%')
    print(f'only capstone: {len(set(cap) - set(ours))}   only ours: {len(set(ours) - set(cap))}')
    print('\nmismatch groups (count, capstone -> ours):')
    for (k, v) in sorted(groups.items(), key=lambda kv: -len(kv[1])):
        print(f'{len(v):6d}  {k[0]} -> {k[1]}')
        for a, raw, c, o in v[:nex]:
            print(f'          {a:08x} {raw:<9} cap: {c:<40} ours: {o}')


if __name__ == '__main__':
    main()
