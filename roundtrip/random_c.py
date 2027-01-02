#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Random C programs for the round trips (run.py, run_c28x.py).

    random_c.py --out DIR [--seed N] [--count N] [--pointers]

writes DIR/rN.c, DIR/rN+1.c, ... The same seed gives the same program.
With --pointers a program is made to call through pointers: always a table
of functions, with up to ten parameters, called often, and given what
another call returns.

Every program has one meaning whatever the compiler and the size of int
(16 bits on the C28x), as run_c28x.py compares with the source run on the
host: arithmetic that can wrap is done unsigned, every result is cast to
its type, shift counts and indices are masked, divisors are never 0 or -1,
locals are set where they are declared, loops count, and a call is a
statement of its own, its result stored by the next one (in which order C
reads an index on the left and makes the call on the right is open).
"""
import argparse
import os
import random

UNSIGNED = ['uint8_t', 'uint16_t', 'uint32_t', 'uint64_t']
SIGNED = ['int8_t', 'int16_t', 'int32_t', 'int64_t']
TYPES = UNSIGNED + SIGNED
WEIGHTS = [3, 4, 5, 2, 2, 4, 5, 2]
BUDGET = 3000           # steps of one test function, calls included


def bits(t):
    return int(''.join(c for c in t if c.isdigit()))


def unsigned(t):
    return t if t[0] == 'u' else 'u' + t


def literal(r, t):
    n = bits(t)
    v = r.choice([0, 1, 2, 3, 5, 7, 10, 100, 2 ** (n - 1) - 1, 2 ** (n - 1), 2 ** n - 1, 2 ** (n // 2), r.getrandbits(n), r.getrandbits(n // 2)])
    if t[0] == 'u':
        # (an unsigned int has 16 bits on the C28x, and an unsigned long 64 here)
        return f'({t}){v}u' if n <= 16 else f'({t}){v}ul' if n == 32 else f'{v}ull'
    # (a uint8_t has 16 bits on the C28x: what is written must fit 7)
    return f'({t}){v % 2 ** (n - 1)}' if n <= 16 else f'({t}){v % 2 ** (n - 1)}{"l" if n == 32 else "ll"}'


class Func:
    def __init__(self, name, ret, params, cost=0):
        self.name, self.ret, self.params, self.cost = name, ret, params, cost


class Program:
    def __init__(self, seed, pointers=False):
        self.r = random.Random(seed)
        self.via = pointers
        r = self.r
        self.seed = seed
        self.fields = [(self.type(), f'f{i}') for i in range(r.randint(2, 6))]
        self.globals = [(self.type(), f'v{i}') for i in range(r.randint(3, 7))]
        self.arrays = [(self.type(), f'a{i}', r.choice([4, 8, 16])) for i in range(r.randint(1, 3))]
        self.structs = [('gs', None), ('gt', r.choice([2, 4]))]
        self.volatile = {n for _t, n in self.globals if r.random() < 0.2}
        self.funcs = []
        self.table = None

    def type(self, most=64):
        while True:
            t = self.r.choices(TYPES, WEIGHTS)[0]
            if bits(t) <= most:
                return t

    # -- expressions: text whose type is t, whatever int is ----------------

    def index(self, n, depth):
        return f'({self.expr("uint16_t", depth)}) & {n - 1}u'

    def place(self, depth):
        """Something in memory or a local, with its type; for reading or writing."""
        r = self.r
        kind = r.random()
        if kind < 0.55 and self.locals:
            return r.choice(self.locals)
        if kind < 0.7:
            return r.choice(self.globals)
        if kind < 0.85:
            t, n, k = r.choice(self.arrays + self.larrays)
            return t, f'{n}[{self.index(k, depth)}]'
        t, f = r.choice(self.fields)
        if self.pointers and r.random() < 0.6:
            return t, f'{r.choice(self.pointers)}->{f}'
        if r.random() < 0.5:
            return t, f'gs.{f}'
        return t, f'gt[{self.index(self.structs[1][1], depth)}].{f}'

    def leaf(self, t):
        if self.r.random() < 0.25:
            return literal(self.r, t)
        u, p = self.place(0)
        return p if u == t else f'({t}){p}'

    def expr(self, t, depth):
        r = self.r
        if depth <= 0 or r.random() < 0.15:
            return self.leaf(t)
        u, n, d = unsigned(t), bits(t), depth - 1
        kind = r.random()
        if kind < 0.40:
            op = r.choice(['+', '-', '*', '+', '-', '&', '|', '^'])
            a, b = self.expr(u, d), self.expr(u, d)
            one = '1u * ' if op == '*' and n <= 16 else ''
            e = f'({one}({a}) {op} ({b}))'
            if op == '+' and n >= 32 and any(f'({w})' in x for w in ('uint8_t', 'uint16_t') for x in (a, b)):
                # cl2000 22.6.1 adds a 16-bit number to one cut to 16 bits
                # from 32 as if it had not been cut (ADDU ACC, AR4 with the
                # whole value in ACC): a + b as a - ~b - 1
                e = f'(({a}) - ~({b}) - 1u)'
            return f'({t}){e}' if u == t else f'({t})({u}){e}'
        if kind < 0.52:
            # (8 bits: the count of the narrower machine)
            count = f'(({self.expr("uint16_t", d)}) & {n - 1}u)' if r.random() < 0.4 else f'{r.randrange(n)}'
            if r.random() < 0.5:
                return f'({t})(({self.expr(t, d)}) >> {count})'
            one = '1u * ' if n <= 16 else ''
            e = f'({one}({self.expr(u, d)}) << {count})'
            return f'({t}){e}' if u == t else f'({t})({u}){e}'
        if kind < 0.60:
            op = r.choice(['/', '%'])
            if r.random() < 0.5:
                k = r.choice([2, 3, 5, 7, 10, 16, 60, 100])
                return f'({t})(({self.expr(t, d)}) {op} {"-" if t[0] != "u" and r.random() < 0.2 else ""}{k})'
            b = self.expr(u, d)
            if t[0] == 'u':
                return f'({t})(({self.expr(t, d)}) {op} ({t})(({b}) | 1u))'
            return f'({t})(({self.expr(t, d)}) {op} ({t})((({b}) & 31u) + 1u))'
        if kind < 0.68:
            return f'({t})(({self.cond(d)}) ? ({self.expr(t, d)}) : ({self.expr(t, d)}))'
        if kind < 0.74:
            return f'({t})({self.cond(d)})'
        if kind < 0.79:
            return f'({t})({u})~({self.expr(u, d)})' if n > 16 else f'({t})({u})(({self.expr(u, d)}) ^ {2 ** n - 1}u)'
        if kind < 0.86 and t in ('int32_t', 'int64_t'):
            # a wider product or sum of signed ones: no overflow. (Computed
            # unsigned: cl2000 22.6.1 with optimisation takes the low half
            # of a signed one as a product of that width that does not
            # overflow, and (int16_t)(5 * (int32_t)p) > 2 as p > 0.)
            n, u = ('int16_t', 'uint32_t') if t == 'int32_t' else ('int32_t', 'uint64_t')
            return f'({t})(({u})({t})({self.expr(n, d)}) {r.choice("*+-")} ({u})({t})({self.expr(n, d)}))'
        # from another type
        return f'({t})({self.expr(self.type(), d)})'

    def cond(self, depth):
        r = self.r
        kind = r.random()
        if depth > 0 and kind < 0.3:
            return f'({self.cond(depth - 1)}) {r.choice(["&&", "||"])} ({self.cond(depth - 1)})'
        if kind < 0.38:
            return f'!({self.cond(depth - 1)})' if depth > 0 else '1'
        t = self.type()
        if kind < 0.5:
            return f'({self.expr(t, depth)}) {r.choice(["!=", "=="])} 0'
        b = literal(r, t) if r.random() < 0.4 else self.expr(t, depth)
        return f'({self.compared(t, self.expr(t, depth))}) {r.choice(["<", "<=", ">", ">=", "==", "!="])} ({self.compared(t, b)})'

    def compared(self, t, e):
        """An operand of a comparison, but no plain conversion to a wider
        signed type: cl2000 22.6.1 without optimisation compares (long)x with
        a constant as if the unsigned x were signed."""
        if t in ('int32_t', 'int64_t') and e.startswith(f'({t})'):
            return f'({t})(({unsigned(t)})({e}) + 1u)'
        return e

    # -- statements: lists of lines ----------------------------------------

    def call(self, times):
        r = self.r
        if self.via and self.table and r.random() < 0.6:
            return self.handed(times)
        able = [f for f in self.funcs if (f.cost + 2) * times + self.cost < BUDGET]
        if not able:
            return None
        f = r.choice(able)
        args = []
        for t in f.params:
            if t == 'struct rec *':
                args.append(r.choice([*self.pointers, '&gs', f'&gt[{self.index(self.structs[1][1], 1)}]']))
            elif t.endswith('*'):
                like = [n for u, n, k in self.arrays + self.larrays if f'{u} *' == t and k >= 4]
                if not like:
                    return None
                args.append(r.choice(like))
            else:
                args.append(self.expr(t, 1))
        self.cost += (f.cost + 2) * times
        name = f.name
        if self.table and f.name in self.table[1] and r.random() < 0.7:
            name = f'{self.table[0]}[{self.index(len(self.table[1]), 1)}]'
            self.cost += times * max(g.cost for g in self.funcs if g.name in self.table[1])
        e = f'{name}({", ".join(args)})'
        if f.ret == 'void':
            return [e + ';']
        t, p = self.place(0)
        return [f'{{ {f.ret} y = {e}; {p} = {"" if t == f.ret else f"({t})"}y; }}']

    def handed(self, times):
        """A call through the table, one of its arguments what another call
        returns. (What else the statement reads is no memory: it is open
        whether that call is made before.)"""
        r = self.r
        table = [f for f in self.funcs if f.name in self.table[1]]
        inner = [f for f in self.funcs if f.ret != 'void' and not any(t.endswith('*') for t in f.params)]
        f = r.choice(inner)
        cost = (max(g.cost for g in table) + f.cost + 4) * times
        if self.cost + cost > BUDGET:
            return None
        self.cost += cost

        def own(t):
            like = [(u, n) for u, n in self.locals]
            if not like or r.random() < 0.2:
                return literal(r, t)
            u, n = r.choice(like)
            return n if u == t else f'({t}){n}'
        to = table[0]
        given = r.randrange(len(to.params))
        args = [own(t) for t in to.params]
        call = f'{f.name}({", ".join(own(t) for t in f.params)})'
        args[given] = call if f.ret == to.params[given] else f'({to.params[given]}){call}'
        t, p = self.place(0)
        return [f'{{ {to.ret} y = {self.table[0]}[({own("uint16_t")}) & {len(table) - 1}u]({", ".join(args)}); {p} = {"" if t == to.ret else f"({t})"}y; }}']

    def simple(self, times):
        r = self.r
        self.cost += times
        if r.random() < (0.5 if self.via else 0.25):
            c = self.call(times)
            if c:
                return c
        if r.random() < 0.04:
            a, b = r.choice([*self.pointers, '&gs']), f'&gt[{self.index(self.structs[1][1], 1)}]'
            return [f'*({a}) = *({b});' if r.random() < 0.5 else f'*({b}) = *({a});']
        t, p = self.place(1)
        if r.random() < 0.25:
            op = r.choice(['&', '|', '^'] + (['+', '-'] if t[0] == 'u' else []))
            return [f'{p} {op}= {self.expr(t, 2)};']
        return [f'{p} = {self.expr(t, r.randint(1, 3))};']

    def block(self, depth, times, inloop, count=None):
        out = []
        for _ in range(count or self.r.randint(1, 3)):
            out += self.stmt(depth, times, inloop)
        return ['    ' + line for line in out]

    def stmt(self, depth, times, inloop):
        r = self.r
        kind = r.random()
        if depth <= 0 or kind < 0.5:
            return self.simple(times)
        if kind < 0.68:
            out = [f'if ({self.cond(2)}) {{', *self.block(depth - 1, times, inloop)]
            if r.random() < 0.5:
                out += ['} else {', *self.block(depth - 1, times, inloop)]
            return out + ['}']
        if kind < 0.84 and times <= 64:
            n = r.choice([2, 3, 4, 8, 10])
            i = f'i{self.fresh}'
            self.fresh += 1
            t = r.choice(['uint16_t', 'uint32_t', 'int16_t', 'int32_t', 'uint8_t'])
            self.decls.append(f'{t} {i} = 0;')
            body = self.block(depth - 1, times * n, True)
            # (the body reads the counter, never writes it)
            shown = f'{r.choice(self.globals)[1]} ^= {i};'
            body.insert(0, '    ' + shown)
            form = r.random()
            if form < 0.6:
                return [f'for ({i} = 0; {i} < {n}; {i}++) {{', *body, '}']
            if form < 0.8:
                return [f'{i} = {n};', f'while ({i} > 0) {{', f'    {i}--;', *body, '}']
            return [f'{i} = 0;', 'do {', f'    {i}++;', *body, f'}} while ({i} < {n});']
        if kind < 0.92:
            t = r.choice(['uint8_t', 'uint16_t', 'uint32_t', 'int16_t', 'int32_t'])
            few = r.randint(3, 7)
            if r.random() < 0.7:
                labels = list(range(few))
                on = f'({t})(({self.expr(unsigned(t), 1)}) & 7u)'
            else:
                labels = sorted(r.sample(range(0, 120), few))
                on = f'({t})(({self.expr(unsigned(t), 1)}) & 127u)'
            out = [f'switch ({on}) {{']
            for c in labels:
                out += [f'case {c}:', *self.block(0, times, False, r.randint(1, 2))]
                if r.random() < 0.85:
                    out.append('    break;')
            if r.random() < 0.7:
                out += ['default:', *self.block(0, times, False, 1)]
            return out + ['}']
        if kind < 0.96 and inloop:
            return [f'if ({self.cond(1)}) {r.choice(["break", "continue"])};']
        return [f'if ({self.cond(1)}) {{', *self.block(0, times, False, 1), f'    {self.ret_stmt()}', '}']

    def ret_stmt(self):
        return 'return;' if self.ret == 'void' else f'return {self.expr(self.ret, 2)};'

    def function(self, name, ret, params, static):
        r = self.r
        self.ret, self.cost, self.fresh, self.decls = ret, 0, 0, []
        self.locals, self.larrays, self.pointers = [], [], []
        shown = []
        for i, t in enumerate(params):
            p = f'p{i}'
            if t == 'struct rec *':
                self.pointers.append(p)
            elif t.endswith('*'):
                self.larrays.append((t[:-2], p, 4))
            else:
                self.locals.append((t, p))
            shown.append(f'{t}{p}' if t.endswith('*') else f'{t} {p}')
        for i in range(r.randint(1, 4)):
            t = self.type()
            self.decls.append(f'{t} x{i} = {self.expr(t, 1)};')
            self.locals.append((t, f'x{i}'))
        if r.random() < 0.3:
            t, k = self.type(), r.choice([4, 8])
            self.decls.append(f'{t} b[{k}] = {{ {", ".join(self.expr(t, 1) for _ in range(k))} }};')
            self.larrays.append((t, 'b', k))
        first = []
        if r.random() < 0.25:
            # (a copy first: what is between the fields has to be something)
            self.decls.append('struct rec s = gs;')
            first = [f's.{f} = {self.expr(t, 1)};' for t, f in self.fields]
            self.pointers.append('(&s)')
        body = first
        for _ in range(r.randint(2, 6)):
            body += self.stmt(3, 1, False)
        if self.via and self.table and not static:
            body += [line for _ in range(2) for line in self.handed(1) or []]
        body.append(self.ret_stmt())
        return Func(name, ret, params, self.cost + 5), [
            f'{"static " if static else ""}{ret} {name}({", ".join(shown) or "void"})', '{',
            *('    ' + line for line in self.decls + body), '}', '']

    def text(self):
        r = self.r
        out = ['#include <stdint.h>', '', 'struct rec {', *(f'    {t} {f};' for t, f in self.fields), '};',
               'struct rec gs;', f'struct rec gt[{self.structs[1][1]}];']
        out += [f'{"volatile " if n in self.volatile else ""}{t} {n};' for t, n in self.globals]
        out += [f'{t} {n}[{k}];' for t, n, k in self.arrays]
        if r.random() < 0.6:
            t, k = self.type(), r.choice([4, 8, 16])
            out.append(f'static const {t} ct[{k}] = {{ {", ".join(literal(r, t) for _ in range(k))} }};')
            table = (t, 'ct', k)
        else:
            table = None
        out.append('')
        for i in range(r.randint(1, 5)):
            params = []
            for _ in range(r.choices(range(9), [2, 4, 5, 5, 4, 2, 2, 1, 1])[0]):
                kind = r.random()
                params.append('struct rec *' if kind < 0.12 else f'{r.choice(self.arrays)[0]} *' if kind < 0.22 else self.type())
            f, lines = self.function(f'h{i}', r.choice(['void', self.type(), self.type()]), params, r.random() < 0.5)
            out += self.reading(lines, table)
            self.funcs.append(f)
        if self.via or r.random() < 0.5:
            ret, params = self.type(), [self.type() for _ in range(r.randint(1, 10 if self.via else 4))]
            names = []
            for i in range(r.choice([2, 4])):
                f, lines = self.function(f'c{i}', ret, params, True)
                out += self.reading(lines, table)
                names.append(f)
            self.funcs += names
            self.table = ('ft', [f.name for f in names])
            out += [f'{ret} (*const ft[{len(names)}])({", ".join(params)}) = {{ {", ".join(f.name for f in names)} }};', '']
        for i in range(r.randint(2, 4)):
            ret = r.choice(['void', self.type(32), self.type(32), self.type(32)])
            _f, lines = self.function(f't_{i}', ret, [self.type(32) for _ in range(r.randint(1, 4))], False)
            out += self.reading(lines, table)
        return f'/* random_c.py, seed {self.seed} */\n' + '\n'.join(out)

    def reading(self, lines, table):
        """Half the functions read the constant table, if there is one."""
        if table and self.r.random() < 0.5:
            t, n, k = table
            g, v = self.r.choice(self.globals)
            lines = lines[:-3] + [f'    {v} = ({g}){n}[{self.index(k, 1)}];'] + lines[-3:]
        return lines


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--out', required=True)
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--count', type=int, default=10)
    ap.add_argument('--pointers', action='store_true', help='calls through pointers, with many arguments')
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    for s in range(a.seed, a.seed + a.count):
        with open(os.path.join(a.out, f'r{s}.c'), 'w') as f:
            f.write(Program(s, a.pointers).text())


if __name__ == '__main__':
    main()
