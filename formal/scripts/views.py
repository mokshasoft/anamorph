#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Views of the functions of an Agda module that match on patterns.

Agda checks a catch-all clause once, with its own patterns: a proof about

    rAddAdd f (Bin Add x (Const _ p)) (Const _ q) _ = ...
    rAddAdd _ _ _ next = next

cannot say "otherwise, next" in one clause, since rAddAdd f a b next does
not reduce while a is a variable. The cases it falls through in must be
written out, constructor by constructor. This writes them, once a function:

    data rAddAdd-V : Fuel → Expr → Expr → Expr → Set where
      rAddAdd-1 : ∀ f x w1 p w2 q n → rAddAdd-V f (Bin Add x (Const w1 p)) (Const w2 q) n
      rAddAdd-2 : ∀ f a b next → rAddAdd f a b next ≡ next → rAddAdd-V f a b next
    rAddAdd-v : ∀ f a b next → rAddAdd-V f a b next
    rAddAdd-v f (Bin Add x (Const w1 p)) (Const w2 q) n = rAddAdd-1 ...
    rAddAdd-v f (Const w k) b next = rAddAdd-2 f (Const w k) b next refl
    ...

One constructor a clause, indexed by the clause's patterns. A clause that
also takes arguments more specific than its patterns (a catch-all, or
`bin (More f) o a b` after the clauses for Add..Xor) carries the equation
of its right-hand side, which there holds by computation (refl), and which
a proof uses where the function does not reduce. A proof then matches on
the view: a case a clause of the definition.

The covering function splits as Agda's case trees do: on the first
constructor pattern of the first clause that can still match, left to
right, a constructor's arguments in its place.

Usage: views.py MODULE.agda OUT.agda VIEWMODULE   (the views of every
function of two clauses or more)
"""
import re
import sys

# constructor: argument types, by type
TYPES = {
    'Expr': [('Const', ['W', 'Integer']), ('RegE', ['Reg']), ('MemE', ['W', 'Expr']),
             ('Bin', ['BinOp', 'Expr', 'Expr']), ('Shift', ['ShOp', 'Expr', 'Expr']),
             ('Rel', ['RelOp', 'Expr', 'Expr']), ('Logic', ['LogOp', 'Expr', 'Expr']),
             ('Not', ['Expr']), ('Un', ['UnOp', 'Expr']), ('ZExt', ['W', 'Expr']),
             ('SExt', ['W', 'Expr']), ('Trunc', ['W', 'Expr']),
             ('Sel', ['Expr', 'Expr', 'Expr']), ('Unk', ['W', 'String'])],
    'BinOp': [(c, []) for c in 'Add Sub Mul And Or Xor UDiv UMod SDiv SMod UMulHi SMulHi'.split()]
             + [('Fp', ['FpOp'])],
    'ShOp': [(c, []) for c in 'Shl Shr Sar'.split()],
    'RelOp': [(c, []) for c in 'Eq Ne Lt Gt Le Ge ULt UGt ULe UGe'.split()] + [('FpIs', ['FpRel'])],
    'LogOp': [('LAnd', []), ('LOr', [])],
    'UnOp': [(c, []) for c in 'Neg Inv Popcnt Ctz Clz Sat32'.split()] + [('FpTo', ['FpFun'])],
    'W': [(c, []) for c in 'W1 W8 W16 W32 W64'.split()],
    'FpOp': [(c, []) for c in 'FAdd FSub FMul FDiv'.split()],
    'FpRel': [(c, []) for c in 'FEq FLt FLe'.split()],
    'FpFun': [(c, []) for c in ('F32ToF64 F64ToF32 S64ToF32 S64ToF64 F64ToS64 F64ToS32 '
                                'F64SatS16 F64SatU16 F64SatS32 F64SatU32 F32Sqrt F64Sqrt').split()],
    'Fuel': [('Done', []), ('More', ['Fuel'])],
    'Bool': [('True', []), ('False', [])],
}
CONS = {c for cs in TYPES.values() for c, _ in cs} | {'Just', 'Nothing', ','}


def constructors(ty):
    """The constructors of a type, with their argument types."""
    ty = strip(ty)
    if ty in TYPES:
        return TYPES[ty]
    if ty.startswith('Maybe '):
        return [('Nothing', []), ('Just', [ty[len('Maybe '):]])]
    parts = split_top(ty, '×')
    if len(parts) == 2:
        return [(',', parts)]
    raise SystemExit(f'views.py: no constructors known for the type {ty!r}')


def strip(s):
    s = s.strip()
    while s.startswith('(') and s.endswith(')') and balanced(s[1:-1]):
        s = s[1:-1].strip()
    return s


def balanced(s):
    d = 0
    for ch in s:
        d += ch == '('
        d -= ch == ')'
        if d < 0:
            return False
    return d == 0


def split_top(s, sep):
    out, d, cur = [], 0, ''
    i = 0
    while i < len(s):
        ch = s[i]
        if ch == '(':
            d += 1
        elif ch == ')':
            d -= 1
        if d == 0 and s.startswith(sep, i):
            out.append(cur.strip())
            cur = ''
            i += len(sep)
            continue
        cur += ch
        i += 1
    out.append(cur.strip())
    return out


# --- patterns: ('v', name, type) | ('c', name, [args], type)

def tokens(s):
    return re.findall(r'\(|\)|,|[^\s(),]+', s)


def parse_atoms(toks):
    """A clause's argument patterns."""
    pats, i = [], 0
    while i < len(toks):
        p, i = atom(toks, i)
        pats.append(p)
    return pats


def atom(toks, i):
    t = toks[i]
    if t == '(':
        p, i = pattern(toks, i + 1)
        if toks[i] == ',':
            q, i = pattern(toks, i + 1)
            p = ('c', ',', [p, q], None)
        assert toks[i] == ')', toks
        return p, i + 1
    if t in CONS:
        return ('c', t, [], None), i + 1
    return ('v', t, None), i + 1


def pattern(toks, i):
    t = toks[i]
    if t in CONS and t != ',':
        args, i = [], i + 1
        while i < len(toks) and toks[i] not in (')', ','):
            a, i = atom(toks, i)
            args.append(a)
        return ('c', t, args, None), i
    return atom(toks, i)


def typed(p, ty):
    """The pattern with each node's type."""
    if p[0] == 'v':
        return ('v', p[1], ty)
    cs = dict(constructors(ty))
    if p[1] not in cs:
        raise SystemExit(f'views.py: {p[1]} is not a constructor of {ty}')
    return ('c', p[1], [typed(a, t) for a, t in zip(p[2], cs[p[1]])], ty)


def show(p, top=False):
    if p[0] == 'v':
        return p[1]
    if p[1] == ',':
        return '(' + show(p[2][0], True) + ' , ' + show(p[2][1], True) + ')'
    if not p[2]:
        return p[1]
    s = p[1] + ' ' + ' '.join(show(a) for a in p[2])
    return s if top else '(' + s + ')'


def compatible(p, q):
    if p[0] == 'v' or q[0] == 'v':
        return True
    return p[1] == q[1] and all(compatible(a, b) for a, b in zip(p[2], q[2]))


def instance(p, q):
    """p is an instance of q: every constructor of q is in p."""
    if q[0] == 'v':
        return True
    if p[0] == 'v':
        return False
    return p[1] == q[1] and all(instance(a, b) for a, b in zip(p[2], q[2]))


def exact(p, q):
    """p is q up to the names of variables."""
    if q[0] == 'v':
        return p[0] == 'v'
    return p[0] == 'c' and p[1] == q[1] and all(exact(a, b) for a, b in zip(p[2], q[2]))


def first_split(leaf, row):
    """The first place, left to right, where row has a constructor and leaf
    a variable: a path of argument indices."""
    def go(p, q, path):
        if q[0] == 'v':
            return None
        if p[0] == 'v':
            return path
        for k, (a, b) in enumerate(zip(p[2], q[2])):
            r = go(a, b, path + [k])
            if r is not None:
                return r
        return None
    for k, (p, q) in enumerate(zip(leaf, row)):
        r = go(p, q, [k])
        if r is not None:
            return r
    return None


def at(leaf, path):
    p = leaf[path[0]]
    for k in path[1:]:
        p = p[2][k]
    return p


def replace(leaf, path, new):
    def go(p, rest):
        if not rest:
            return new
        args = list(p[2])
        args[rest[0]] = go(args[rest[0]], rest[1:])
        return ('c', p[1], args, p[3])
    leaf = list(leaf)
    leaf[path[0]] = go(leaf[path[0]], path[1:])
    return leaf


class Fresh:
    def __init__(self, taken):
        self.taken, self.n = set(taken), 0

    def __call__(self, ty):
        base = {'Expr': 'e', 'W': 'w', 'Integer': 'k', 'BinOp': 'o', 'ShOp': 'o', 'RelOp': 'o',
                'LogOp': 'o', 'UnOp': 'o', 'Fuel': 'f', 'String': 's', 'Reg': 'r',
                'FpOp': 'o', 'FpRel': 'o', 'FpFun': 'o', 'Bool': 'b'}.get(strip(ty or ''), 'x')
        while True:
            self.n += 1
            name = f'{base}{self.n}'
            if name not in self.taken:
                self.taken.add(name)
                return name


def leaves(rows, leaf, fresh):
    """The case tree's leaves: (leaf patterns, clause index)."""
    live = [(i, r) for i, r in rows if all(compatible(a, b) for a, b in zip(leaf, r))]
    i, row = live[0]
    path = first_split(leaf, row)
    if path is None:
        return [(leaf, i)]
    var = at(leaf, path)
    out = []
    for c, argtys in constructors(var[2]):
        new = ('c', c, [('v', fresh(t), t) for t in argtys], var[2])
        out += leaves(live, replace(leaf, path, new), fresh)
    return out


def names(p):
    if p[0] == 'v':
        return [p[1]]
    return [n for a in p[2] for n in names(a)]


def definitions(text):
    """name -> (argument types, result type, clauses as (patterns, rhs, indent))."""
    sigs, clauses = {}, {}
    lines = text.split('\n')
    i = 0
    while i < len(lines):
        line = lines[i]
        m = re.match(r'^(\s*)([^\s:]+(?: [^\s:]+)*) : (.*)$', line)
        if m and not line.strip().startswith('--') and '=' not in line.split(':')[0]:
            ty = m.group(3)
            j = i + 1
            while j < len(lines) and lines[j].startswith(m.group(1) + ' ') and lines[j].strip() \
                    and not re.match(r'^\s*[^\s]+ .*=', lines[j]):
                ty += ' ' + lines[j].strip()
                j += 1
            for n in m.group(2).split():
                sigs[n] = ty
            i = j
            continue
        i += 1
    for n in sigs:
        pat = re.compile(r'^(\s*)' + re.escape(n) + r'((?: [^=]*)?) =(?: (.*))?$')
        for k, line in enumerate(lines):
            m = pat.match(line)
            if not m or line.strip().startswith('--'):
                continue
            ind = len(m.group(1))
            rhs = [m.group(3) or '']
            for nxt in lines[k + 1:]:
                if nxt.strip() and (len(nxt) - len(nxt.lstrip())) > ind:
                    rhs.append(nxt.strip())
                else:
                    break
            clauses.setdefault(n, []).append((m.group(2).strip(), ' '.join(rhs).strip()))
    out = {}
    for n, cs in clauses.items():
        if len(cs) < 2:
            continue
        parts = split_top(sigs[n], '→')
        out[n] = (parts[:-1], parts[-1], cs)
    return out


def view(name, argtys, cs):
    rows = []
    for i, (lhs, rhs) in enumerate(cs):
        pats = parse_atoms(tokens(lhs))
        assert len(pats) == len(argtys), (name, lhs)
        rows.append((i, [typed(p, t) for p, t in zip(pats, argtys)], rhs))
    taken = {n for _, r, _ in rows for p in r for n in names(p)}
    fresh = Fresh(taken)
    # each clause's patterns, with every `_` named
    named = []
    for i, r, rhs in rows:
        def nm(p):
            if p[0] == 'v':
                return ('v', fresh(p[2]) if p[1] == '_' else p[1], p[2])
            return ('c', p[1], [nm(a) for a in p[2]], p[3])
        named.append((i, [nm(p) for p in r], rhs))
    top = [('v', fresh(t), t) for t in argtys]
    ls = leaves([(i, r) for i, r, _ in named], top, fresh)
    needs_eq = {i: any(not all(exact(a, b) for a, b in zip(l, named[i][1])) for l, j in ls if j == i)
                for i, _, _ in named}
    V = f'{name}-V'
    out = [f'data {V} : {" → ".join(argtys)} → Set where']
    for i, r, rhs in named:
        vs = [n for p in r for n in names(p)]
        bind = f'∀ {" ".join(vs)} → ' if vs else ''
        lhs = ' '.join(show(p) for p in r)
        eq = f'{name} {lhs} ≡ ({rhs}) → ' if needs_eq[i] else ''
        out.append(f'  {name}-{i + 1} : {bind}{eq}{V} {lhs}')
    out.append(f'{name}-v : ∀ {" ".join(p[1] for p in top)} → {V} {" ".join(p[1] for p in top)}')
    for l, i in ls:
        r = named[i][1]
        # the clause's variables, as the leaf has them
        sub = {}

        def bind(p, q):
            if q[0] == 'v':
                sub[q[1]] = show(p)
            else:
                for a, b in zip(p[2], q[2]):
                    bind(a, b)
        for p, q in zip(l, r):
            bind(p, q)
        args = ' '.join(sub[n] if ' ' not in sub[n] or sub[n].startswith('(') else f'({sub[n]})'
                        for p in r for n in names(p))
        eq = ' refl' if needs_eq[i] else ''
        out.append(f'{name}-v {" ".join(show(p) for p in l)} = {name}-{i + 1} {args}{eq}'.rstrip())
    return '\n'.join(out)


def main():
    src, dst, modname = sys.argv[1:4]
    text = open(src, encoding='utf-8').read()
    srcmod = re.search(r'^module\s+(\S+)', text, re.M).group(1)
    defs = definitions(text)
    body = [view(n, a, cs) for n, (a, _r, cs) in defs.items()]
    head = f'''-- Written by formal/scripts/views.py from {srcmod}: do not edit.
--
-- A view of each function of {srcmod} that matches on patterns: a proof
-- matches on the view, a case a clause (see views.py).
module {modname} where

open import Haskell.Prelude hiding (Eq)
open import Agda.Builtin.Equality using (_≡_; refl)

open import Anamorph.Fuel
open import Anamorph.IR.Expr
open import Anamorph.IR.Equal
open import Anamorph.IR.EvalI
open import Anamorph.Prim
open import {srcmod}
'''
    open(dst, 'w', encoding='utf-8').write(head + '\n' + '\n\n'.join(body) + '\n')
    print(f'views.py: {len(body)} views, {dst}')


main()
