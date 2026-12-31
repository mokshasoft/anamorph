#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Anamorph.C.Exec against C (plan 0.16, section 4, C7): statements and memory.

Random runs of the printed statements Anamorph.C.Exec gives a meaning (an
assignment to a variable, converting to its type; a store to an element of
a global array, of the element's type, at a constant or a computed index,
by the array's name or through a pointer variable to it)
over variables of the model's integer types and two global arrays. Each run
is a C program that prints, after the run, each variable's bits and each
element's; it runs under clang with UBSan (int of 32 bits) and, with
--cerberus PATH, in Cerberus (the Cambridge C semantics, executable). What
each gives (the numbers, or undefined behaviour) is written into
formal/Anamorph/C/StmtAgrees.agda, one `refl` a run and judge, which Agda
checks against the model's run (`execC`, its memory the machine's bytes,
little-endian). A run Agda refuses is a place where the model is not C.

  nix develop -c python3 -I tools/cstmt-agrees.py [N] [SEED] [--cerberus PATH]
  (Cerberus: nix build --inputs-from . nixpkgs#cerberus)
"""
import concurrent.futures
import os
import random
import re
import subprocess
import sys
import tempfile

IB = 32
TYPES = [(s, w) for w in (8, 16, 32, 64) for s in (True, False)]
PROM = [(True, 32), (False, 32), (True, 64), (False, 64)]
BINS = {"CAdd": "+", "CSub": "-", "CMul": "*", "CAnd": "&", "COr": "|", "CXor": "^",
        "CShl": "<<", "CShr": ">>", "CLt": "<", "CEq": "=="}
LEN = 4          # each array's elements
BASE = 4096      # the first array's address in the model; the next 64 on
NV = 4           # variables
PART = 50        # runs a module (Agda's memory and the 60 s rule)


def ctype(t):
    return ("int" if t[0] else "uint") + str(t[1]) + "_t"


def utype(t):
    return "uint" + str(t[1]) + "_t"


def aty(t):
    return "(Ty %s (+ %d))" % ("true" if t[0] else "false", t[1])


def edge(w):
    r = random.random()
    m = 1 << w
    if r < 0.3:
        return random.choice([0, 1, 2, m - 1, m - 2, m >> 1, (m >> 1) - 1, (m >> 1) + 1]) % m
    if r < 0.5:
        return random.randrange(0, 40)
    return random.randrange(0, m)


def lit(t):
    s, w = t
    if s:
        k = random.choice([random.randrange(0, 40), edge(w - 1)])
        text = str(k) if w == 32 else str(k) + "LL"
    else:
        k = random.choice([random.randrange(0, 40), edge(w)])
        text = str(k) + ("u" if w == 32 else "ULL")
    return ("(ELit (+ %d) %s)" % (k, aty(t)), text)


def index(vs):
    """An index in bounds: a constant, or a variable's low bits."""
    if random.random() < 0.6:
        k = random.randrange(LEN)
        return ("(ELit (+ %d) (Ty false (+ 32)))" % k, str(k) + "u")
    n, t = random.choice(vs)
    return ('(EBin CAnd (EVar (toList "%s") %s) (ELit (+ %d) (Ty false (+ 32))))' % (n, aty(t), LEN - 1),
            "(%s & %du)" % (n, LEN - 1))


def element(gs, vs):
    """An element: of an array by its name, or through p, which points at
    the second array."""
    i, ci = index(vs)
    if random.random() < 0.3:
        t = gs[1][1]
        return ('(EPIx (toList "p") (+ 64) %s (+ %d) %s)' % (i, t[1] // 8, aty(t)), "p[%s]" % ci)
    g, t = random.choice(gs)
    return ('(EIx (toList "%s") (+ 64) %s (+ %d) (+ 0) ADeref %s)' % (g, i, t[1] // 8, aty(t)),
            "%s[%s]" % (g, ci))


def gen(gs, vs, d):
    r = random.random()
    if d == 0 or r < 0.25:
        q = random.random()
        if q < 0.4:
            n, t = random.choice(vs)
            return ('(EVar (toList "%s") %s)' % (n, aty(t)), n)
        if q < 0.7:
            return element(gs, vs)
        return lit(random.choice(PROM))
    if r < 0.4:
        t = random.choice(TYPES)
        a, c = gen(gs, vs, d - 1)
        return ("(ECast %s %s)" % (aty(t), a), "((%s)%s)" % (ctype(t), c))
    o = random.choice(list(BINS))
    a, ca = gen(gs, vs, d - 1)
    if o in ("CShl", "CShr"):
        k = random.randrange(0, 8)
        b, cb = "(ELit (+ %d) (Ty true (+ 32)))" % k, str(k)
    else:
        b, cb = gen(gs, vs, d - 1)
    return ("(EBin %s %s %s)" % (o, a, b), "(%s %s %s)" % (ca, BINS[o], cb))


def stmt(gs, vs):
    e, ce = gen(gs, vs, random.randrange(0, 3))
    if random.random() < 0.5:
        n, _ = random.choice(vs)
        return ('SSet (toList "%s") %s' % (n, e), "  %s = %s;" % (n, ce))
    p, cp = element(gs, vs)
    return ("SStore %s %s" % (p, e), "  %s = %s;" % (cp, ce))


def program(gs, vs, vals, body):
    lines = ["#include <stdint.h>", "#include <stdio.h>"]
    lines += ["%s %s[%d];" % (ctype(t), g, LEN) for g, t in gs]
    lines += ["int main(void) {"]
    lines += ["  %s %s = (%s)%dULL;" % (ctype(t), n, ctype(t), vals[n]) for n, t in vs]
    lines += ["  %s *p = %s;" % (ctype(gs[1][1]), gs[1][0])]
    lines += body
    outs = ["(unsigned long long)(%s)%s" % (utype(t), n) for n, t in vs]
    outs += ["(unsigned long long)(%s)%s[%d]" % (utype(t), g, k) for g, t in gs for k in range(LEN)]
    lines += ['  printf("%s\\n", %s);' % (" ".join(["%llu"] * len(outs)), ", ".join(outs)), "  return 0;", "}"]
    return "\n".join(lines) + "\n"


def clang(d, i, src):
    """The run under UBSan: the numbers, or None for undefined behaviour."""
    c = os.path.join(d, "k%d.c" % i)
    exe = os.path.join(d, "k%d" % i)
    with open(c, "w") as f:
        f.write(src)
    subprocess.run(["clang", "-std=gnu11", "-w", "-O0", "-fsanitize=undefined", "-fsanitize-recover=all", c, "-o", exe],
                   check=True, env=dict(os.environ, NIX_HARDENING_ENABLE=""))
    p = subprocess.run([exe], capture_output=True, text=True)
    if "runtime error" in p.stderr:
        return None
    return [int(x) for x in p.stdout.split()]


def cerberus(path, d, i, src):
    """The run in Cerberus (it stops at the first undefined behaviour)."""
    c = os.path.join(d, "c%d.c" % i)
    with open(c, "w") as f:
        f.write(src)
    env = {k: v for k, v in os.environ.items() if not k.startswith("NIX_")}
    env["PATH"] = os.environ.get("CERBERUS_PATH", "/usr/bin:/bin")
    p = subprocess.run([path, "--exec", "--batch", c], capture_output=True, text=True, timeout=600, env=env)
    m = re.search(r'Defined \{value: "[^"]*", stdout: "([\d ]+)\\n"', p.stdout)
    if m:
        return [int(x) for x in m.group(1).split()]
    if p.stdout.startswith("Undefined"):
        return None
    raise SystemExit("run %d: Cerberus gives neither numbers nor undefined behaviour: %s %s" % (i, p.stdout[:300], p.stderr[:300]))


def agda_list(xs):
    return "(" + " ∷ ".join(str(x) for x in xs) + " ∷ [])"


def main():
    args = sys.argv[1:]
    cerb = None
    if "--cerberus" in args:
        k = args.index("--cerberus")
        cerb = args[k + 1]
        del args[k:k + 2]
    n = int(args[0]) if len(args) > 0 else 100
    random.seed(int(args[1]) if len(args) > 1 else 1)
    runs = []
    for _ in range(n):
        vs = [("v%d" % j, random.choice(TYPES)) for j in range(NV)]
        gs = [("g%d" % j, random.choice(TYPES)) for j in range(2)]
        vals = {nm: edge(t[1]) for nm, t in vs}
        body = [stmt(gs, vs) for _ in range(random.randrange(1, 6))]
        runs.append((vs, gs, vals, body, program(gs, vs, vals, [c for _, c in body])))
    with tempfile.TemporaryDirectory() as d:
        with concurrent.futures.ThreadPoolExecutor(os.cpu_count() or 4) as ex:
            kgot = list(ex.map(lambda ir: clang(d, ir[0], ir[1][4]), enumerate(runs)))
            cgot = list(ex.map(lambda ir: cerberus(cerb, d, ir[0], ir[1][4]), enumerate(runs))) if cerb else []
    judges = "clang's answers" + (" and Cerberus's" if cerb else "")
    head = ["open import Data.Bool.Base using (true; false; if_then_else_)",
            "open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; map)",
            "open import Data.List.Base using (List; []; _∷_)",
            "open import Data.Nat.Base using (ℕ)",
            "open import Data.Integer.Base using (ℤ; +_)",
            "open import Haskell.Prelude using (String; _==_)",
            "open import Data.String.Base using (toList)",
            "open import Relation.Binary.PropositionalEquality using (_≡_; refl)",
            "open import Anamorph.Word using (mod2)",
            "open import Anamorph.Flow.Sem using (Floats)",
            "open import Anamorph.C.Syntax",
            "open import Anamorph.C.Stmt using (CS; SSet; SStore)",
            "open import Anamorph.C.Int using (num)",
            "open import Anamorph.C.Exec"]
    out = ["-- Generated by tools/cstmt-agrees.py: what its parts share.",
           "module Anamorph.C.StmtAgrees where", "",
           "open import Data.Bool.Base using (true; false; if_then_else_)",
           "open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; map)",
           "open import Data.List.Base using (List; []; _∷_)",
           "open import Data.Nat.Base using (ℕ)",
           "open import Data.Integer.Base using (ℤ; +_)",
           "open import Haskell.Prelude using (String; _==_)",
           "open import Data.String.Base using (toList)",
           "open import Relation.Binary.PropositionalEquality using (_≡_; refl)",
           "open import Anamorph.Word using (mod2)",
           "open import Anamorph.Flow.Sem using (Floats)",
           "open import Anamorph.C.Syntax",
           "open import Anamorph.C.Stmt using (CS; SSet; SStore)",
           "open import Anamorph.C.Int using (num)",
           "open import Anamorph.C.Exec", "",
           "-- (no floats here)",
           "F0 : Floats 7",
           "F0 = record { fpArith = λ _ _ _ _ → nothing ; fpRel = λ _ _ _ _ → nothing ; fpFun = λ _ _ → nothing",
           "            ; fpArith-< = λ () ; fpFun-< = λ () }", "",
           "-- (each statement in turn)",
           "runAll : (CSt → CS → Maybe CSt) → CSt → List CS → Maybe CSt",
           "runAll ex σ []       = just σ",
           "runAll ex σ (s ∷ ss) = ex σ s >>= λ σ′ → runAll ex σ′ ss", "",
           "allJ : List (Maybe ℕ) → Maybe (List ℕ)",
           "allJ []       = just []",
           "allJ (m ∷ ms) = m >>= λ x → allJ ms >>= λ xs → just (x ∷ xs)", ""]
    base = os.path.join(os.path.dirname(__file__), "..", "formal", "Anamorph", "C")
    with open(os.path.join(base, "StmtAgrees.agda"), "w") as f:
        f.write("\n".join(out) + "\n")
    os.makedirs(os.path.join(base, "StmtAgrees"), exist_ok=True)
    for old in os.listdir(os.path.join(base, "StmtAgrees")):
        os.remove(os.path.join(base, "StmtAgrees", old))
    parts = []
    nub = [0, 0]
    for i, (vs, gs, vals, body, _) in enumerate(runs):
        if i % PART == 0:
            parts.append(["-- Generated by tools/cstmt-agrees.py: " + judges + ", checked against the model.",
                          "module Anamorph.C.StmtAgrees.P%d where" % (i // PART), ""] + head
                         + ["open import Anamorph.C.StmtAgrees", ""])
        out = parts[-1]
        ty = dict(vs + gs)
        names = [nm for nm, _ in vs + gs]
        adr = {g: BASE + 64 * j for j, (g, _) in enumerate(gs)}
        out += ["module R%d where" % i,
                "  vty : String → CTy",
                "  vty s = " + " ".join('if s == toList "%s" then %s else' % (nm, aty(ty[nm])) for nm in names) + " (Ty false (+ 8))",
                "  adr : String → ℕ",
                "  adr s = " + " ".join('if s == toList "%s" then %d else' % (g, adr[g]) for g, _ in gs) + " 0",
                "  σ0 : CSt",
                "  σ0 = cst (λ s → " + " ".join('if s == toList "%s" then %d else' % (nm, vals[nm]) for nm, _ in vs) + ' if s == toList "p" then %d else 0) (λ _ → + 0)' % adr[gs[1][0]],
                "  open ExecC %d F0 vty adr" % IB,
                "  -- (an element's bits: its value is promoted)",
                "  elt : CSt → ℕ → CE → Maybe ℕ",
                "  elt σ w e = map (λ x → mod2 w (num (tyC σ e) x)) (evalC σ e)",
                "  outs : CSt → List (Maybe ℕ)",
                "  outs σ = " + " ∷ ".join(['just (cvars σ (toList "%s"))' % nm for nm, _ in vs]
                                           + ['elt σ %d (EIx (toList "%s") (+ 64) (ELit (+ %d) (Ty false (+ 32))) (+ %d) (+ 0) ADeref %s)' % (t[1], g, k, t[1] // 8, aty(t))
                                              for g, t in gs for k in range(LEN)]) + " ∷ []",
                "  obs : Maybe (List ℕ)",
                "  obs = runAll execC σ0 (" + " ∷ ".join("(%s)" % s for s, _ in body) + " ∷ []) >>= λ σ → allJ (outs σ)"]
        for tag, got, k in (("t", kgot, 0), ("c", cgot, 1)):
            if tag == "c" and not cerb:
                continue
            g = got[i]
            nub[k] += g is None
            want = "nothing" if g is None else "just " + agda_list(g)
            out += ["  %s%d : obs ≡ %s" % (tag, i, want), "  %s%d = refl" % (tag, i)]
        out += [""]
    for k, part in enumerate(parts):
        with open(os.path.join(base, "StmtAgrees", "P%d.agda" % k), "w") as f:
            f.write("\n".join(part) + "\n")
    print("parts %d (Everything.agda imports each)" % len(parts))
    print("runs %d, undefined %d" % (n, nub[0]) + (", Cerberus undefined %d" % nub[1] if cerb else ""))


if __name__ == "__main__":
    main()
