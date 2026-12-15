#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Scope gate: every name on a line can be traced from that line and the
module header alone.

Fails (exit 1, one line per finding) when a Haskell module tracked by git
  * imports a module open: unqualified with no name list (the implicit
    Prelude is the one exception);
  * imports with `hiding`;
  * imports `qualified` without an alias;
  * re-exports: `module X` in its export list, or exports a name it does
    not define;
  * has its imports out of order (sorted by module name; for one module,
    the list form before the qualified one) or repeated;
  * has an import not in canonical form (name lists sorted, long lists one
    entry per line): what tools/fmt-imports.py writes, and fixes;
  * lists a name that only newer compilers' Prelude exports (`foldl'`):
    needed with GHC 9.6, an unused import (an error) with the flake's, so
    it is used qualified (`L.foldl'`), which both accept;
and when the cabal file re-exports modules (`reexported-modules`).

GHC checks the rest (-Werror=missing-import-lists, unused-imports,
dodgy-imports). Zero tolerance: there is no baseline.

Usage: tools/scope-gate.py [file.hs ...]   (default: every tracked .hs)
"""

import importlib.util
import os
import re
import subprocess
import sys

# the formatter defines the canonical form; loaded by path (python -I)
_spec = importlib.util.spec_from_file_location(
    'fmt_imports', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'fmt-imports.py'))
fmt_imports = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(fmt_imports)

# exported by the Prelude of some supported compilers, not of others
NEW_PRELUDE = ["foldl'"]

IMPORT = re.compile(r'^import\s+(?P<q>qualified\s+)?(?P<mod>[A-Z][\w.]*)\s*(?P<rest>.*)$', re.S)


def header_imports(lines):
    """The import declarations, each joined across its continuation lines,
    with their line numbers."""
    out, cur, start = [], None, 0
    for i, line in enumerate(lines, 1):
        if line.startswith('import '):
            if cur is not None:
                out.append((start, cur))
            cur, start = line.rstrip('\n'), i
        elif cur is not None and (line.startswith((' ', '\t')) and line.strip()):
            cur += ' ' + line.strip()
        else:
            if cur is not None:
                out.append((start, cur))
                cur = None
    if cur is not None:
        out.append((start, cur))
    return out


def strip_comments(s):
    s = re.sub(r'\{-.*?-\}', ' ', s, flags=re.S)
    return re.sub(r'--[^\n]*', ' ', s)


def export_list(text):
    """The names in the module's export list, or None (exports everything)."""
    m = re.search(r'^module\s+[\w.]+\s*(\((?P<ex>.*?)\))?\s*where', text, re.S | re.M)
    if not m or m.group('ex') is None:
        return None
    ex, depth, cur, items = strip_comments(m.group('ex')), 0, '', []
    for ch in ex:
        if ch == '(':
            depth += 1
        elif ch == ')':
            depth -= 1
        if ch == ',' and depth == 0:
            items.append(cur.strip())
            cur = ''
        else:
            cur += ch
    if cur.strip():
        items.append(cur.strip())
    return items


def defined_names(text):
    """Top-level names the module defines: functions, types, classes,
    constructors and fields of its types, pattern synonyms."""
    names = set()
    for line in strip_comments(text).split('\n'):
        for f in re.findall(r'^\s+[{,]\s*([a-z_][\w\']*(?:\s*,\s*[a-z_][\w\']*)*)\s*::', line):   # record fields
            names.update(x.strip() for x in f.split(','))
        m = re.match(r'^(data|newtype|type family|type|class)\s+(?:.*=>\s*)?\(?([A-Z][\w\']*|\([^)]*\))', line)
        if m:
            names.add(m.group(2).strip('()'))
            continue
        m = re.match(r'^pattern\s+([A-Z][\w\']*)', line)
        if m:
            names.add(m.group(1))
            continue
        m = re.match(r'^\(?([a-z_][\w\']*|[!#$%&*+./<=>?@^|~:\\-]+)\)?\s*(::|=|\s)', line)
        if m and m.group(1) not in ('import', 'module', 'where', 'instance', 'deriving', 'infixl', 'infixr', 'infix'):
            names.add(m.group(1))
        m = re.match(r'^\(?([a-z_][\w\']*)\)?\s*,', line)   # f, g :: T
        if m:
            for n in re.findall(r'[a-z_][\w\']*', line.split('::')[0]):
                names.add(n)
    return names


def check_file(path):
    found = []
    with open(path) as f:
        text = f.read()
    lines = text.split('\n')
    keys = []
    for ln, imp in header_imports([l + '\n' for l in lines]):
        imp = strip_comments(imp).strip()
        m = IMPORT.match(imp)
        if not m:
            continue
        mod, qual, rest = m.group('mod'), bool(m.group('q')), m.group('rest').strip()
        has_as = rest.startswith('as ')
        has_list = '(' in rest
        if 'hiding' in rest.split('(')[0]:
            found.append(f'{path}:{ln}: hiding: {imp}')
        if qual and not has_as:
            found.append(f'{path}:{ln}: qualified without an alias: {imp}')
        if not qual and not has_list and mod != 'Prelude':
            found.append(f'{path}:{ln}: open import (no name list, not qualified): {imp}')
        for name in NEW_PRELUDE:
            if not qual and has_list and re.search(r"(?<![\w'])" + re.escape(name) + r"(?![\w'])", rest):
                found.append(f'{path}:{ln}: {name} is in newer Preludes, use it qualified: {imp}')
        keys.append((ln, (mod, 1 if qual else 0), imp))
    for (ln0, k0, _), (ln, k, imp) in zip(keys, keys[1:]):
        if k == k0:
            found.append(f'{path}:{ln}: repeated import: {imp}')
        elif k < k0:
            found.append(f'{path}:{ln}: import out of order (after line {ln0}): {imp}')
    i = 0
    while i < len(lines):
        if lines[i].startswith('import '):
            j = fmt_imports.import_end(lines, i)
            decl = '\n'.join(lines[i:j])
            canon = fmt_imports.fmt(decl)
            if canon is None:
                found.append(f'{path}:{i + 1}: import does not parse: ' + re.sub(r'\s+', ' ', decl)[:80])
            elif canon != decl:
                found.append(f'{path}:{i + 1}: import not in canonical form (tools/fmt-imports.py): '
                             + re.sub(r'\s+', ' ', decl)[:80])
            i = j
        else:
            i += 1
    exports = export_list(text)
    if exports is not None:
        defined = defined_names(text)
        for e in exports:
            if e.startswith('module '):
                found.append(f'{path}: re-exports a module: {e}')
                continue
            name = re.sub(r'\(.*\)', '', e).replace('type ', '').replace('pattern ', '').strip().strip('()')
            if name and name not in defined:
                found.append(f'{path}: exports a name it does not define (a re-export?): {name}')
    return found


def main(argv):
    files = argv or subprocess.run(['git', 'ls-files', '*.hs'], capture_output=True, text=True,
                                   check=True).stdout.split()
    found = []
    for p in files:
        found += check_file(p)
    for cabal in subprocess.run(['git', 'ls-files', '*.cabal'], capture_output=True, text=True,
                                check=True).stdout.split():
        with open(cabal) as f:
            for i, line in enumerate(f, 1):
                if re.match(r'^\s*reexported-modules\s*:', line):
                    found.append(f'{cabal}:{i}: re-exports modules (a package-level re-export)')
    for line in found:
        print(line)
    print(f'scope gate: {len(found)} finding(s) in {len(files)} file(s)', file=sys.stderr)
    return 1 if found else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
