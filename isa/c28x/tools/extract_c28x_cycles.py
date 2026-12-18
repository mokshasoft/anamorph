#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""The cycles of each C28x instruction, from SPRU430F (the CPU) and SPRUEO2C
(its FPU), for the entries of tools/c28x_encodings.json.

    pdftotext -layout spru430f.pdf spru430f.txt
    pdftotext -layout sprueo2c.pdf sprueo2c.txt
    extract_c28x_cycles.py spru430f.txt sprueo2c.txt tools/c28x_encodings.json \
        > isa-c28x/tools/c28x_cycles.json

The manual gives each form a CYC: a number; N+k or aN+b where N is the
repeat count of RPT (or, for LOOPZ/LOOPNZ, the loops); t/n for what branches
or returns on a condition (the manual's own: the first when the condition
holds, the second when not); "1, 2" for SETC/CLRC of several bits, whose
own rows say which (2 with INTM or DBGM, else 1). The FPU's manual has no
CYC but a sentence: single-cycle, two-cycle, or 2p (issued in one cycle, its
result there one cycle later: "latency": 2; the compiler fills that cycle,
and what it fills it with is counted as itself); RPTB: what its first
iteration takes; MACF32 ..., *XAR7++ under RPT: 3 + the times it runs. The
forms are found by their opcode bits (the first word,
and the second if there is one), as the encodings were extracted, and else
by their syntax. What it writes:

    {"syntax", "words", "cycles": {"once": c, "per_repeat": r}}     c + r * N
    {"syntax", "words", "cycles": {"taken": t, "not_taken": n}}
    {"syntax", "words", "cycles": {"once": 1, "per_repeat": 0, "latency": 2}}
    {"syntax", "words", "cycles": {"once": 1, "per_repeat": 0, "intm_dbgm": 2}}
    {"syntax", "words", "cycles": null, "why": "..."}               none found

Assumed (and not in the numbers): no wait states, no pipeline stalls for a
register written just before it is used as an address, no prefetch effects
beyond what the branch numbers already have.
"""
import json
import re
import sys

G = r'[01A-Za-z]{4}'
PAT = re.compile(rf'({G}) ({G}) ({G}) ({G})')
ROW = re.compile(rf'^(?P<syn>.*?)\s*(?P<pat>{G} {G} {G} {G})\s+(?P<obj>[01X])\s+(?P<rpt>\S+)\s+(?P<cyc>\S.*?)\s*$')
CONT = re.compile(rf'^(?P<syn>.*?)\s*(?P<pat>{G} {G} {G} {G})\s*$')


def bits(m):
    return m.replace(' ', '')


def cycles(text):
    """A CYC of the manual as numbers: once, per repeat; or taken, not."""
    t = text.replace(' ', '')
    if m := re.fullmatch(r'(\d+)/(\d+)', t):
        return {'taken': int(m[1]), 'not_taken': int(m[2])}
    if m := re.fullmatch(r'(\d*)N\+(\d+)', t):
        per = int(m[1] or 1)
        return {'once': int(m[2]), 'per_repeat': per}
    if re.fullmatch(r'\d+', t):
        return {'once': int(t), 'per_repeat': 0}
    return None


def norm(s):
    return re.sub(r'[\s\u2212\u2013{}-]+', '', s).upper()


def by_syntax_alone(lines):
    """Syntax Options X ... CYC v, whatever the opcode looks like."""
    out, syntax = {}, None
    for line in lines:
        s = line.strip()
        if s.startswith('Syntax Options') and 'CYC' not in s and len(s) > len('Syntax Options'):
            syntax = s[len('Syntax Options'):].strip()
        elif s.startswith(('Operands', 'Description')):
            syntax = None
        elif syntax and s.startswith('CYC'):
            out.setdefault(norm(syntax), s[3:].strip())
            syntax = None
    return out


def fpu(lines):
    """{syntax as norm: cycles} from the FPU manual's sentences."""
    out = {}
    starts = []
    for i, line in enumerate(lines):
        if line.startswith('Operands'):
            j = i - 1
            while j > 0 and not lines[j].strip():
                j -= 1
            # (a heading of two lines: its first is the syntax)
            if not re.match(r'^[A-Z0-9]+\b', lines[j]) or re.match(r'^[A-Z][a-z]', lines[j]):
                j -= 1
                while j > 0 and not lines[j].strip():
                    j -= 1
            starts.append(j)
    for k, j in enumerate(starts):
        end = starts[k + 1] if k + 1 < len(starts) else len(lines)
        head = re.split(r'\s{2,}| (?=\d+-bit |Convert |Move |Load |Conditional |Fractional |Zero |Push |Pop |Repeat |Restore |Save |Set |Test )', lines[j].strip())[0]
        text = ''
        for t in range(j, end):
            if lines[t].startswith('Pipeline'):
                u, parts = t + 1, [lines[t][8:].strip()]
                while u < end and lines[u].startswith(' ') and lines[u].strip():
                    parts.append(lines[u].strip())
                    u += 1
                text = ' '.join(parts)
                break
        if 'takes 3 + N cycles' in text:
            got = {'once': 4, 'per_repeat': 1}
        elif m := re.search(r'takes (one|four) cycles? on the first iteration', text):
            got = {'once': {'one': 1, 'four': 4}[m[1]], 'per_repeat': 0}
        elif re.search(r'two-cycle|\b2 cycle', text):
            got = {'once': 2, 'per_repeat': 0}
        elif re.search(r'2 ?p|2 pipeline', text):
            got = {'once': 1, 'per_repeat': 0, 'latency': 2}
        elif 'single-cycle' in text:
            got = {'once': 1, 'per_repeat': 0}
        else:
            continue
        out.setdefault(norm(head), got)
        # (an optional operand: the form without it too)
        out.setdefault(norm(re.sub(r'\{.*?\}', '', head)), got)
    return out


def found(lines):
    """(syntax, words, CYC text) of every form in the manual."""
    out = []
    i, n = 0, len(lines)
    syntax = None
    while i < n:
        s = lines[i].strip()
        if s.startswith('Syntax Options') and 'CYC' not in s and len(s) > len('Syntax Options'):
            syntax = s[len('Syntax Options'):].strip()
        elif s.startswith('Opcode') and syntax and (m := PAT.search(s)):
            words = [bits(m[0])]
            j = i + 1
            while j < n and not lines[j].strip():
                j += 1
            if j < n and (c := CONT.match(lines[j])) and not c['syn'].strip():
                words.append(bits(c['pat']))
            k = j
            while k < n and not lines[k].strip().startswith(('CYC', 'Syntax Options', 'Operands')):
                k += 1
            if k < n and lines[k].strip().startswith('CYC'):
                out.append((syntax, words, lines[k].strip()[3:].strip()))
            syntax = None
        elif s.startswith('Syntax Options') and 'CYC' in s:
            # a table of forms: a row, and the second word under it
            j = i + 1
            last = None
            while j < n and not lines[j].strip().startswith(('Operands', 'Description')):
                line = lines[j]
                if r := ROW.match(line):
                    last = [r['syn'].strip(), [bits(r['pat'])], r['cyc']]
                    out.append(last)
                elif (c := CONT.match(line)) and last is not None and len(last[1]) == 1:
                    last[1].append(bits(c['pat']))
                    if c['syn'].strip():
                        last[0] = (last[0] + ' ' + c['syn'].strip()).strip()
                elif line.strip() and last is not None and not PAT.search(line) and len(line.strip()) < 30:
                    last[0] = (last[0] + ' ' + line.strip()).strip()
                j += 1
            i = j - 1
        i += 1
    return out


def main(text, fpu_text, encodings):
    lines = open(text, encoding='utf-8', errors='replace').read().splitlines()
    manual = found(lines)
    alone = by_syntax_alone(lines)
    floats = fpu(open(fpu_text, encoding='utf-8', errors='replace').read().splitlines())
    by_words, by_first, by_syntax = {}, {}, {}
    for syn, words, cyc in manual:
        by_words.setdefault(tuple(words), []).append((syn, cyc))
        by_first.setdefault(words[0], []).append((syn, cyc))
        by_syntax.setdefault(norm(syn), []).append(cyc)
    out, none = [], 0
    for e in json.load(open(encodings)):
        key = tuple(e['words'])
        cands = by_words.get(key) or by_first.get(e['words'][0]) or []
        # (one pattern, several forms: INTR, SETC/CLRC mode: the one of this syntax)
        same = [c for s, c in cands if norm(s) == norm(e['syntax'])]
        cyc = (same or [c for _s, c in cands] or by_syntax.get(norm(e['syntax'])) or [alone.get(norm(e['syntax']))])[0]
        got = cycles(cyc) if cyc else floats.get(norm(e['syntax']))
        if got is None and cyc and re.fullmatch(r'1, ?2', cyc):
            got = {'once': 1, 'per_repeat': 0, 'intm_dbgm': 2}
        row = {'syntax': e['syntax'], 'words': e['words'], 'cycles': got}
        if got is None:
            none += 1
            row['why'] = f'the manual says "{cyc}"' if cyc else 'not found in the manual'
        out.append(row)
    # (a line each: diffs of one form are one line)
    print('[\n' + ',\n'.join(json.dumps(r, ensure_ascii=False) for r in out) + '\n]')
    print(f'# {len(manual)} forms in the manual; {len(out)} encodings, {len(out) - none} with cycles, {none} without', file=sys.stderr)
    for r in out:
        if r['cycles'] is None:
            print(f'#   {r["syntax"]}: {r["why"]}', file=sys.stderr)


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2], sys.argv[3])
