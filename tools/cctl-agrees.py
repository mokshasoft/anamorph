#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Anamorph.C.Run against C (plan 0.16, section 4, C7): the control.

Random structured bodies of Anamorph.C.Tree (ifs; while, do-while, for(;;)
and for loops; break, continue and their conditional forms; gotos to labels
further on; returns; switches whose arms fall through; conditions with &&,
|| and a statement before them), their statements and tests those
tools/cstmt-agrees.py makes, printed as C. Each body is the function f of a
C program that prints the variables and arrays after f; it runs under
clang with UBSan and, with --cerberus PATH, in Cerberus. Agda checks each
answer against C5's run (`runK`) of the tree, a statement run as
Anamorph.C.Exec's `execC` and a test valued as Anamorph.C.Int's `eval`
(each statement and test is the tree's by a key: a comment, a constant).
Each loop has a counter of its own that ends it (a test first, a decrement
before anything that could skip it), so each run ends.

  nix develop -c python3 -I tools/cctl-agrees.py [N] [SEED] [--cerberus PATH]
"""
import concurrent.futures
import importlib.util
import os
import random
import sys
import tempfile

_spec = importlib.util.spec_from_file_location("cstmt", os.path.join(os.path.dirname(os.path.abspath(__file__)), "cstmt-agrees.py"))
cs = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(cs)

PART = 25
FUEL = 3000


class Gen:
    def __init__(self, gs, vs):
        self.gs, self.vs = gs, vs
        self.stmts = []    # (Agda CS, C statement text without the ';')
        self.tests = []    # (Agda CE, C expression)
        self.loops = 0
        self.labels = 0

    def stmt(self):
        a, c = cs.stmt(self.gs, self.vs)
        return self.key_stmt(a, c.strip().rstrip(";"))

    def key_stmt(self, a, c):
        self.stmts.append((a, c))
        return '(Comment (toList "s%d"))' % (len(self.stmts) - 1), c

    def key_test(self, a, c):
        self.tests.append((a, c))
        return "(Test (Const W32 (+ %d)))" % (len(self.tests) - 1), c

    def test(self):
        a, c = cs.gen(self.gs, self.vs, random.randrange(0, 3))
        return self.key_test(a, c)

    def cond(self, d=2):
        r = random.random()
        if d == 0 or r < 0.6:
            return self.test()
        if r < 0.75:
            a, ca = self.cond(d - 1)
            b, cb = self.cond(d - 1)
            return "(Both %s %s)" % (a, b), "(%s && %s)" % (ca, cb)
        if r < 0.9:
            a, ca = self.cond(d - 1)
            b, cb = self.cond(d - 1)
            return "(OneOf %s %s)" % (a, b), "(%s || %s)" % (ca, cb)
        s, c = self.stmt()
        d2, cd = self.cond(d - 1)
        return "(After %s %s)" % (s, d2), "(%s, %s)" % (c, cd)

    # a loop's counter: n_j, 3 rounds at most
    def counter(self):
        j = self.loops
        self.loops += 1
        n = "n%d" % j
        cnt = ("(EVar (toList \"%s\") (Ty true (+ 32)))" % n)
        pos = self.key_test("(EBin CGt %s (ELit (+ 0) (Ty true (+ 32))))" % cnt, "(%s > 0)" % n)
        dec = self.key_stmt('SSet (toList "%s") (EBin CSub %s (ELit (+ 1) (Ty true (+ 32))))' % (n, cnt), "%s = %s - 1" % (n, n))
        ini = self.key_stmt('SSet (toList "%s") (ELit (+ 3) (Ty true (+ 32)))' % n, "%s = 3" % n)
        return pos, dec, ini

    def block(self, d, ctx, later):
        """A list of statements: ctx says what break and continue may leave
        (loop, switch); later, the labels a goto may go to."""
        out = []
        for _ in range(random.randrange(1, 4)):
            out.append(self.tree(d, ctx, later))
        return out

    def tree(self, d, ctx, later):
        r = random.random()
        if d == 0 or r < 0.35:
            q = random.random()
            if "loop" in ctx and q < 0.15:
                return ("CBreak", "break;") if random.random() < 0.5 else ("CContinue", "continue;") if ctx[-1] == "loop" else ("CBreak", "break;")
            if "loop" in ctx and q < 0.25 and ctx[-1] == "loop":
                c, cc = self.cond(1)
                return "(CIfBreak %s)" % c, "if (%s) break;" % cc
            if later and q < 0.35:
                l = random.choice(later)
                if random.random() < 0.5:
                    return "(CGoto (+ %d))" % l, "goto L_%d;" % l
                c, cc = self.cond(1)
                return "(CIfGoto %s (+ %d))" % (c, l), "if (%s) goto L_%d;" % (cc, l)
            if 0.35 <= q < 0.4:
                return "(CRet [])", "return;"
            s, c = self.stmt()
            return "(CStmt %s)" % s, c + ";"
        if r < 0.5:
            c, cc = self.cond()
            a = self.block(d - 1, ctx, later)
            b = self.block(d - 1, ctx, later) if random.random() < 0.6 else []
            return ("(CIf %s %s %s)" % (c, alist([x for x, _ in a]), alist([x for x, _ in b])),
                    "if (%s) { %s } else { %s }" % (cc, " ".join(y for _, y in a), " ".join(y for _, y in b)))
        if r < 0.85:
            (pos, cpos), (dec, cdec), (ini, cini) = self.counter()
            kind = random.choice(["While", "DoWhile", "Forever", "For"])
            body = self.block(d - 1, ctx + ["loop"], later)
            bt = [x for x, _ in body]
            bc = " ".join(y for _, y in body)
            if kind == "Forever":
                code = "(CStmt %s) ∷ (CLoop Forever %s)" % (ini, alist(["(CIfBreak %s)" % neg(self, pos), "(CStmt %s)" % dec] + bt))
                return code, "%s; for (;;) { if (!%s) break; %s; %s }" % (cini, cpos, cdec, bc)
            c, cc = self.cond(1)
            if kind == "While":
                return ("(CStmt %s) ∷ (CLoop (While (Both %s %s)) %s)" % (ini, pos, c, alist(["(CStmt %s)" % dec] + bt)),
                        "%s; while (%s && %s) { %s; %s }" % (cini, cpos, cc, cdec, bc))
            if kind == "DoWhile":
                return ("(CStmt %s) ∷ (CLoop (DoWhile (Both %s %s)) %s)" % (ini, pos, c, alist(["(CStmt %s)" % dec] + bt)),
                        "%s; do { %s; %s } while (%s && %s);" % (cini, cdec, bc, cpos, cc))
            return ("(CLoop (For %s (Both %s %s) %s) %s)" % (ini, pos, c, dec, alist(bt)),
                    "for (%s; %s && %s; %s) { %s }" % (cini, cpos, cc, cdec, bc))
        # a switch on a variable's low bits, its arms falling through
        n, t = random.choice(self.vs)
        e, ce = self.key_test('(EBin CAnd (EVar (toList "%s") %s) (ELit (+ 3) (Ty false (+ 32))))' % (n, cs.aty(t)), "(%s & 3u)" % n)
        vals = random.sample([0, 1, 2, 3, "d"], random.randrange(1, 4))
        arms, carms = [], []
        for v in vals:
            body = self.block(d - 1, ctx + ["switch"], later)
            lab = "Default" if v == "d" else "(Is (+ %d))" % v
            arms.append("((%s ∷ []) , %s)" % (lab, alist([x for x, _ in body])))
            carms.append(("default:" if v == "d" else "case %du:" % v) + " " + " ".join(y for _, y in body))
        key = e.replace("(Test ", "", 1)[:-1]
        return "(CSwitchS %s %s)" % (key, alist(arms)), "switch (%s) { %s }" % (ce, " ".join(carms))


def neg(g, pos):
    """A test that the counter is spent: its own key."""
    k = int(pos.split("(+ ")[1].split(")")[0])
    a, c = g.tests[k]
    return g.key_test("(EUn CNot %s)" % a, "(!%s)" % c)[0]


def alist(xs):
    """An Agda list (an item may be two, joined by ∷: a loop's counter set
    before it)."""
    return "(" + " ∷ ".join(list(xs) + ["[]"]) + ")"


def body_of(g, top):
    """The function's top-level list, labels among it: a goto goes only
    to a label after it."""
    items = []
    n = random.randrange(2, 6)
    labels = sorted(random.sample(range(1, n + 1), random.randrange(0, 3)))
    for i in range(n):
        later = [l for l in labels if l > i]
        items.append(g.tree(2, [], later))
        if i + 1 in labels:
            items.append(("(CLabel (+ %d))" % (i + 1), "L_%d: ;" % (i + 1)))
    return items


def main():
    args = sys.argv[1:]
    cerb = None
    if "--cerberus" in args:
        k = args.index("--cerberus")
        cerb = args[k + 1]
        del args[k:k + 2]
    n = int(args[0]) if len(args) > 0 else 50
    random.seed(int(args[1]) if len(args) > 1 else 1)
    runs = []
    for _ in range(n):
        vs = [("v%d" % j, random.choice(cs.TYPES)) for j in range(cs.NV)]
        gs = [("g%d" % j, random.choice(cs.TYPES)) for j in range(2)]
        vals = {nm: cs.edge(t[1]) for nm, t in vs}
        g = Gen(gs, vs)
        items = body_of(g, True)
        src = ["#include <stdint.h>", "#include <stdio.h>"]
        src += ["%s %s[%d];" % (cs.ctype(t), gn, cs.LEN) for gn, t in gs]
        src += ["%s %s = (%s)%dULL;" % (cs.ctype(t), nm, cs.ctype(t), vals[nm]) for nm, t in vs]
        src += ["int32_t n%d;" % j for j in range(g.loops)]
        src += ["%s *p = %s;" % (cs.ctype(gs[1][1]), gs[1][0])]
        src += ["void f(void) {"] + ["  " + c for _, c in items] + ["}", "int main(void) {", "  f();"]
        outs = ["(unsigned long long)(%s)%s" % (cs.utype(t), nm) for nm, t in vs]
        outs += ["(unsigned long long)(%s)%s[%d]" % (cs.utype(t), gn, k) for gn, t in gs for k in range(cs.LEN)]
        src += ['  printf("%s\\n", %s);' % (" ".join(["%llu"] * len(outs)), ", ".join(outs)), "  return 0;", "}"]
        runs.append((vs, gs, vals, g, items, "\n".join(src) + "\n"))
    with tempfile.TemporaryDirectory() as d:
        with concurrent.futures.ThreadPoolExecutor(os.cpu_count() or 4) as ex:
            kgot = list(ex.map(lambda ir: cs.clang(d, ir[0], ir[1][5]), enumerate(runs)))
            cgot = list(ex.map(lambda ir: cs.cerberus(cerb, d, ir[0], ir[1][5]), enumerate(runs))) if cerb else []
    judges = "clang's answers" + (" and Cerberus's" if cerb else "")
    head = ["open import Data.Bool.Base using (true; false; if_then_else_)",
            "open import Data.Maybe.Base using (just; nothing; _>>=_; map)",
            "import Data.Maybe.Base as DM",
            "open import Data.List.Base using (List; []; _∷_)",
            "open import Data.Nat.Base using (ℕ)",
            "open import Data.Integer.Base using (ℤ; +_)",
            "open import Haskell.Prelude using (String; _==_; Either; Left; Right; _,_; Integer)",
            "import Haskell.Prelude as HP",
            "open import Data.String.Base using (toList)",
            "open import Relation.Binary.PropositionalEquality using (_≡_; refl)",
            "open import Anamorph.Word using (mod2)",
            "open import Anamorph.IR.Expr using (Expr; Const; W32)",
            "open import Anamorph.IR.Stmt using (Stmt; Comment)",
            "open import Anamorph.C.Syntax",
            "open import Anamorph.C.Stmt using (CS; SSet; SStore)",
            "open import Anamorph.C.Int using (num)",
            "open import Anamorph.C.Exec",
            "open import Anamorph.C.Tree",
            "open import Anamorph.C.Cont using (Pos; At; Kstop)",
            "open import Anamorph.C.Run using (runK; Ends; ERet; EEnd; EOut; EBad; EFuel)",
            "open import Anamorph.C.StmtAgrees using (F0; allJ)",
            "open import Anamorph.C.CtlAgrees"]
    base = os.path.join(os.path.dirname(__file__), "..", "formal", "Anamorph", "C")
    shared = ["-- Generated by tools/cctl-agrees.py: what its parts share.",
              "module Anamorph.C.CtlAgrees where", "",
              "open import Data.Maybe.Base using (just; nothing)",
              "import Data.Maybe.Base as DM",
              "open import Data.List.Base using (List)",
              "open import Data.Nat.Base using (ℕ; zero; suc)",
              "open import Haskell.Prelude using (String; Either; Left; Right; _,_; Integer)",
              "import Haskell.Prelude as HP",
              "open import Data.String.Base using (toList)",
              "open import Anamorph.IR.Simplify using (Fuel; Done; More)",
              "open import Anamorph.C.Exec using (CSt)",
              "open import Anamorph.C.Run using (Ends; ERet; EEnd; EOut; EBad; EFuel)", "",
              "fuelN : ℕ → Fuel",
              "fuelN zero    = Done",
              "fuelN (suc n) = More (fuelN n)", "",
              "-- (a statement made: the state after it, no events)",
              "made : DM.Maybe CSt → Either String (CSt HP.× List ℕ)",
              "made (just σ) = Right (σ , HP.[])",
              'made nothing  = Left (toList "undefined")', "",
              "-- (a test's number)",
              "toH : DM.Maybe Integer → HP.Maybe Integer",
              "toH (just i) = HP.Just i",
              "toH nothing  = HP.Nothing", "",
              "-- (the state the run ends in: f returned, or fell off its end)",
              "endOf : Ends CSt ℕ → DM.Maybe CSt",
              "endOf (ERet _ σ _) = just σ",
              "endOf (EEnd σ _)   = just σ",
              "endOf (EOut _ _ _) = nothing",
              "endOf (EBad _)     = nothing",
              "endOf EFuel        = nothing"]
    with open(os.path.join(base, "CtlAgrees.agda"), "w") as f:
        f.write("\n".join(shared) + "\n")
    os.makedirs(os.path.join(base, "CtlAgrees"), exist_ok=True)
    for old in os.listdir(os.path.join(base, "CtlAgrees")):
        os.remove(os.path.join(base, "CtlAgrees", old))
    parts = []
    nub = [0, 0]
    for i, (vs, gs, vals, g, items, _) in enumerate(runs):
        if i % PART == 0:
            parts.append(["-- Generated by tools/cctl-agrees.py: " + judges + ", checked against the model.",
                          "module Anamorph.C.CtlAgrees.P%d where" % (i // PART), ""] + head + [""])
        out = parts[-1]
        ty = dict(vs + gs)
        names = [nm for nm, _ in vs + gs]
        adr = {gn: cs.BASE + 64 * j for j, (gn, _) in enumerate(gs)}
        cnts = ["n%d" % j for j in range(g.loops)]
        out += ["module R%d where" % i,
                "  vty : String → CTy",
                "  vty s = " + " ".join('if s == toList "%s" then %s else' % (nm, cs.aty(ty[nm])) for nm in names)
                + " ".join(' if s == toList "%s" then (Ty true (+ 32)) else' % c for c in cnts) + " (Ty false (+ 8))",
                "  adr : String → ℕ",
                "  adr s = " + " ".join('if s == toList "%s" then %d else' % (gn, adr[gn]) for gn, _ in gs) + " 0",
                "  σ0 : CSt",
                "  σ0 = cst (λ s → " + " ".join('if s == toList "%s" then %d else' % (nm, vals[nm]) for nm, _ in vs)
                + ' if s == toList "p" then %d else 0) (λ _ → + 0)' % adr[gs[1][0]],
                "  open ExecC %d F0 vty adr" % cs.IB,
                "  exe : Stmt → CSt → Either String (CSt HP.× List ℕ)",
                "  exe (Comment s) σ = " + " ".join('if s == toList "s%d" then made (execC σ (%s)) else' % (k, a) for k, (a, _) in enumerate(g.stmts))
                + ' Left (toList "no such statement")',
                '  exe _ σ = Left (toList "no such statement")',
                "  val : Expr → CSt → HP.Maybe Integer",
                "  val (Const _ k) σ = " + " ".join('if k == (+ %d) then toH (map (num (tyC σ (%s))) (evalC σ (%s))) else' % (k, a, a) for k, (a, _) in enumerate(g.tests))
                + " HP.Nothing",
                "  val _ σ = HP.Nothing",
                "  elt : CSt → ℕ → CE → DM.Maybe ℕ",
                "  elt σ w e = map (λ x → mod2 w (num (tyC σ e) x)) (evalC σ e)",
                "  outs : CSt → List (DM.Maybe ℕ)",
                "  outs σ = " + " ∷ ".join(['just (cvars σ (toList "%s"))' % nm for nm, _ in vs]
                                           + ['elt σ %d (EIx (toList "%s") (+ 64) (ELit (+ %d) (Ty false (+ 32))) (+ %d) (+ 0) ADeref %s)' % (t[1], gn, k, t[1] // 8, cs.aty(t))
                                              for gn, t in gs for k in range(cs.LEN)]) + " ∷ []",
                "  body : List CTree",
                "  body = " + alist([x for x, _ in items]),
                "  obs : DM.Maybe (List ℕ)",
                "  obs = endOf (runK (fuelN %d) body exe val (At body Kstop) σ0) >>= λ σ → allJ (outs σ)" % FUEL]
        for tag, got, k in (("t", kgot, 0), ("c", cgot, 1)):
            if tag == "c" and not cerb:
                continue
            gv = got[i]
            nub[k] += gv is None
            want = "nothing" if gv is None else "just " + cs.agda_list(gv)
            out += ["  %s%d : obs ≡ %s" % (tag, i, want), "  %s%d = refl" % (tag, i)]
        out += [""]
    for k, part in enumerate(parts):
        with open(os.path.join(base, "CtlAgrees", "P%d.agda" % k), "w") as f:
            f.write("\n".join(part) + "\n")
    print("parts %d (Everything.agda imports each)" % len(parts))
    print("runs %d, undefined %d" % (n, nub[0]) + (", Cerberus undefined %d" % nub[1] if cerb else ""))


if __name__ == "__main__":
    main()
