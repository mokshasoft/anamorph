#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""The proofs, and agda2hs's library, as Agda's --safe can check them.

    safe_copy.py <library-dir (agda2hs-base)> <out-dir>

--safe refuses two things the sources need, neither of them part of a proof:
the COMPILE pragmas, which say what becomes Haskell, and agda2hs's library,
which postulates IO and its instances and has a trustMe that nothing uses.
This writes to <out-dir> the library without those (base/) and the proofs
without the pragmas (proofs/), each file of as many lines as it had, so that
a message names the line of the source. Every theorem is word for word the
source's: only pragmas are taken from it. A file that would be the same is
not written again, so that what was checked stays checked.

It fails where a piece of the library it takes out is not found once: the
library has changed, and what is left is to be looked at again.
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
# a pragma of its own line (or lines), not the word in a comment; a FOREIGN
# one may hold pragmas of GHC's
PRAGMA = re.compile(r'^[ \t]*\{-# (?:COMPILE|FOREIGN) AGDA2HS\b(?:\{-#.*?#-\}|(?!\{-#).)*?#-\}', re.M | re.S)
FLAGS = '--erasure --safe'


def blank(text):
    return '\n' * text.count('\n')


def without(text, start, end, where):
    """The text less what goes from start up to end (None: to its end)."""
    if text.count(start) != 1:
        sys.exit(f'safe_copy.py: {where}: {start!r} found {text.count(start)} times, not once')
    i = text.index(start)
    j = len(text) if end is None else text.index(end, i + len(start))
    return text[:i] + blank(text[i:j]) + text[j:]


# The library's assumptions: file, from, up to.
TAKEN = [
    ('Haskell/Prim/IO.agda', 'postulate IO :', 'FilePath = String'),
    ('Haskell/Prim/IO.agda', 'postulate\n  -- Input functions', None),
    ('Haskell/Prim/Functor.agda', 'instance postulate iFunctorIO : Functor IO', '\n'),
    ('Haskell/Prim/Applicative.agda', 'instance postulate iApplicativeIO : Applicative IO', '\n'),
    ('Haskell/Prim/Monad.agda', "-- For 'Monad IO', we only postulate", '-------'),
    ('Haskell/Law/Equality.agda', 'open import Agda.Builtin.TrustMe', '\n'),
    ('Haskell/Law/Equality.agda', 'trustMe :', '-------'),
    ('Haskell/Law/Ord/Maybe.agda', ' hiding ( trustMe )', '\n'),
]


def put(path, text):
    try:
        with open(path, encoding='utf-8') as f:
            if f.read() == text:
                return
    except FileNotFoundError:
        os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w', encoding='utf-8') as f:
        f.write(text)


def copy(src, dst, names, change):
    wanted = set()
    for name in names:
        with open(os.path.join(src, name), encoding='utf-8') as f:
            text = f.read()
        put(os.path.join(dst, name), PRAGMA.sub(lambda m: blank(m.group()), change(name, text)))
        wanted.add(name)
    # (a module that is no more: not left behind)
    for name in agda_in(dst, '.'):
        if name not in wanted:
            os.remove(os.path.join(dst, name))


def agda_in(root, sub):
    return [os.path.normpath(os.path.relpath(os.path.join(d, f), root))
            for d, _, fs in os.walk(os.path.join(root, sub)) if '_build' not in d.split(os.sep)
            for f in fs if f.endswith('.agda')]


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    library, out = sys.argv[1:]

    def take(name, text):
        for f, start, end in TAKEN:
            if f == name:
                text = without(text, start, end, name)
        return text

    names = agda_in(library, '.')
    for f, _, _ in TAKEN:
        if f not in names:
            sys.exit(f'safe_copy.py: the library has no {f}')
    copy(library, os.path.join(out, 'base'), names, take)
    with open(os.path.join(library, 'base.agda-lib'), encoding='utf-8') as f:
        lib = f.read()
    if lib.count('--erasure') != 1:
        sys.exit('safe_copy.py: base.agda-lib: --erasure not found once')
    put(os.path.join(out, 'base', 'base.agda-lib'), lib.replace('--erasure', FLAGS))

    copy(HERE, os.path.join(out, 'proofs'), ['Everything.agda', *agda_in(HERE, 'Anamorph')], lambda _, text: text)
    with open(os.path.join(HERE, 'anamorph.agda-lib'), encoding='utf-8') as f:
        lib = f.read()
    if lib.count('flags: --erasure\n') != 1:
        sys.exit('safe_copy.py: anamorph.agda-lib: its flags are not --erasure alone')
    put(os.path.join(out, 'proofs', 'anamorph.agda-lib'), lib.replace('--erasure', FLAGS))


if __name__ == '__main__':
    main()
