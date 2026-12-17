#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Modules are the same program: the functions of an ARM image are dealt out
to modules at random (some in folders), each module is compiled on its own,
and every function must become the same machine code as from a file of its own.

Usage (in the flake's shell):
    modules.py NOTES.anamorph.toml [--modules 12] [--seed 1] [--keep DIR]

The notes are not changed: the test works on a copy. $ANAMORPH is the program
to use.
"""
import argparse
import os
import random
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import run as common

# (not optimised, as a compiler may use what it knows of a function's neighbours)
CC = ['arm-none-eabi-gcc', '-mcpu=cortex-m3', '-mthumb', '-std=gnu11', '-O0', '-w', '-ffunction-sections', '-fno-common',
      f'-I{os.path.dirname(common.FWDEC)}']


def run(cmd, **kw):
    r = subprocess.run(cmd, capture_output=True, text=True, **kw)
    if r.returncode:
        sys.exit(f'{" ".join(cmd[:8])}: {r.stderr[:2000]}')
    return r.stdout


def machine_code(d):
    """Each function's section, disassembled with its relocations."""
    out = {}
    for at, _dirs, names in os.walk(d):
        for n in sorted(names):
            if not n.endswith('.c'):
                continue
            obj = os.path.join(at, n + '.o')
            run([*CC, '-c', n, '-o', obj], cwd=at)
            listing = run(['arm-none-eabi-objdump', '-dr', '--no-show-raw-insn', obj])
            for m in re.finditer(r'^Disassembly of section \.text\.(\w+):\n(.*?)(?=^Disassembly|\Z)', listing, re.M | re.S):
                # (the assembler's own labels are numbered by file, and what is
                # called is in the relocation: objdump's <name> is a guess)
                out[m[1]] = re.sub(r'\.L\w+| <[^>]*>', '', m[2]).strip()
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('notes')
    ap.add_argument('--modules', type=int, default=12)
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--keep', help='leave the files here')
    a = ap.parse_args()
    tool = os.environ.get('ANAMORPH') or run(['cabal', 'list-bin', '--offline', 'anamorph'], cwd=common.DISASM).strip()
    rnd = random.Random(a.seed)
    with tempfile.TemporaryDirectory() as tmp:
        d = a.keep or tmp
        os.makedirs(d, exist_ok=True)
        # the image is found from where the notes are
        text = open(a.notes).read()
        image = re.search(r'^file = "(.*)"$', text, re.M)
        notes = os.path.join(d, 'dealt.anamorph.toml')
        whole = os.path.join(os.path.dirname(os.path.abspath(a.notes)), image[1])
        text = text[:image.start(1)] + whole + text[image.end(1):]
        open(notes, 'w').write(re.sub(r'^file = "(?!/).*"\n', '', text, flags=re.M))

        def anamorph(cmd, *args):
            return run([tool, cmd, '--notes', notes, *args])
        anamorph('show', '--out', os.path.join(d, 'alone'))
        functions = [l.split()[1] for l in anamorph('todo', 'file').splitlines() if l.startswith('function ')]
        # (some stay without a module)
        names = [['', 'sub/', 'a/b/'][i % 3] + f'mod{i}' for i in range(a.modules)] + ['']
        where = {f: rnd.choice(names) for f in functions}
        for m in names[:-1]:
            if fs := [f for f in functions if where[f] == m]:
                anamorph('file', m, *fs)
        anamorph('show', '--out', os.path.join(d, 'modules'))
        alone, dealt = (machine_code(os.path.join(d, x)) for x in ('alone', 'modules'))
    bad = [f for f in sorted(alone.keys() | dealt.keys()) if alone.get(f) != dealt.get(f)]
    for f in bad:
        print(f, 'DIFFERS' if f in alone and f in dealt else 'is missing')
    print(f'summary: {len(alone) - len(bad)} of {len(alone)} functions the same from {a.modules} modules')
    sys.exit(bool(bad) or len(alone) < len(functions))


if __name__ == '__main__':
    main()
