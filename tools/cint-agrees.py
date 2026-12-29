#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""Anamorph.C.Int against a C compiler (plan 0.16, section 4, C6a).

Random integer expressions of the model's syntax are compiled with clang
and UBSan (int of 32 bits), each on its own line, and run: what each gives
(its value as a uint64_t, or a report of undefined behaviour on its line)
is written into formal/Anamorph/C/IntAgrees.agda, one `refl` a case, which
Agda checks against the model's `eval`. A case Agda refuses is a place
where the model is not C.

With --cerberus PATH, Cerberus (the Cambridge C semantics, executable) is
the second judge (plan 0.16, C7): each case runs alone in it, and what it
gives (a value, or undefined behaviour) is checked against the model's
C11 reading too (`obs`, no sanitizer's rule), one more `refl` a case.

  nix develop -c python3 -I tools/cint-agrees.py [N] [SEED] [--cerberus PATH]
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
BINS = ["CAdd", "CSub", "CMul", "CDiv", "CMod", "CShl", "CShr", "CAnd", "COr", "CXor",
        "CLt", "CLe", "CGt", "CGe", "CEq", "CNe", "CLAnd", "CLOr"]
CSYM = {"CAdd": "+", "CSub": "-", "CMul": "*", "CDiv": "/", "CMod": "%", "CShl": "<<", "CShr": ">>",
        "CAnd": "&", "COr": "|", "CXor": "^", "CLt": "<", "CLe": "<=", "CGt": ">", "CGe": ">=",
        "CEq": "==", "CNe": "!=", "CLAnd": "&&", "CLOr": "||"}
UNS = {"CNeg": "-", "CInv": "~", "CNot": "!"}


def ctype(t):
    s, w = t
    return ("int" if s else "uint") + str(w) + "_t"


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
    """A literal of the promoted type t, as C writes one of that type."""
    s, w = t
    if s:
        k = random.choice([random.randrange(0, 40), edge(w - 1)])
        text = str(k) if w == 32 else str(k) + "LL"
    else:
        k = random.choice([random.randrange(0, 40), edge(w)])
        text = str(k) + ("u" if w == 32 else "ULL")
    return ("(ELit (+ %d) %s)" % (k, aty(t)), text)


def gen(vs, d):
    """An expression; every operator over a variable (clang folds what is
    closed, and its sanitizer sees nothing of it)."""
    while True:
        a, c = gen1(vs, d)
        if closed_ok(c):
            return a, c


def closed_ok(c):
    # each parenthesised operation reads a variable (the C text's parentheses
    # are the operations'; a literal or cast alone has none)
    stack = []
    for i, ch in enumerate(c):
        if ch == "(":
            stack.append(i)
        elif ch == ")":
            j = stack.pop()
            inner = c[j:i + 1]
            if "_t)" not in inner[-4:] and "v" not in inner:
                return False
    return True


def gen1(vs, d):
    r = random.random()
    if d == 0 or r < 0.2:
        if random.random() < 0.5:
            n, t = random.choice(vs)
            return ('(EVar (toList "%s") %s)' % (n, aty(t)), n)
        return lit(random.choice(PROM))
    if r < 0.3:
        t = random.choice(TYPES)
        a, c = gen(vs, d - 1)
        return ("(ECast %s %s)" % (aty(t), a), "((%s)%s)" % (ctype(t), c))
    if r < 0.4:
        o = random.choice(list(UNS))
        a, c = gen(vs, d - 1)
        return ("(EUn %s %s)" % (o, a), "(%s%s)" % (UNS[o], c))
    if r < 0.45:
        x, cx = gen(vs, d - 1)
        a, ca = gen(vs, d - 1)
        b, cb = gen(vs, d - 1)
        return ("(ESel %s %s %s)" % (x, a, b), "(%s ? %s : %s)" % (cx, ca, cb))
    o = random.choice(BINS)
    a, ca = gen(vs, d - 1)
    b, cb = gen(vs, d - 1)
    if o in ("CShl", "CShr") and random.random() < 0.7:
        k = random.randrange(0, 70)
        b, cb = "(ELit (+ %d) (Ty true (+ 32)))" % k, str(k)
    return ("(EBin %s %s %s)" % (o, a, b), "(%s %s %s)" % (ca, CSYM[o], cb))


def cerberus(path, d, i, decls, c):
    """Case i in Cerberus alone (it stops at the first undefined behaviour):
    its value, None for undefined behaviour, or an error."""
    src = os.path.join(d, "c%d.c" % i)
    with open(src, "w") as f:
        f.write("\n".join(["#include <stdint.h>", "#include <stdio.h>", "int main(void) {", *decls,
                           '  printf("%%llu\\n", (unsigned long long)(uint64_t)(%s));' % c, "  return 0;", "}"]) + "\n")
    # (its own preprocessor, not under the dev shell's compiler flags)
    env = {k: v for k, v in os.environ.items() if not k.startswith("NIX_")}
    env["PATH"] = os.environ.get("CERBERUS_PATH", "/usr/bin:/bin")
    p = subprocess.run([path, "--exec", "--batch", src], capture_output=True, text=True, timeout=600, env=env)
    m = re.search(r'Defined \{value: "[^"]*", stdout: "(\d+)\\n"', p.stdout)
    if m:
        return int(m.group(1))
    if p.stdout.startswith("Undefined"):
        return None
    raise SystemExit("case %d: Cerberus gives neither a value nor undefined behaviour: %s %s" % (i, p.stdout[:300], p.stderr[:300]))


def main():
    args = sys.argv[1:]
    cerb = None
    if "--cerberus" in args:
        k = args.index("--cerberus")
        cerb = args[k + 1]
        del args[k:k + 2]
    n = int(args[0]) if len(args) > 0 else 400
    random.seed(int(args[1]) if len(args) > 1 else 1)
    vs = [("v%d" % i, random.choice(TYPES)) for i in range(6)]
    vals = {nm: edge(t[1]) for nm, t in vs}
    cases = [gen(vs, random.randrange(1, 4)) for _ in range(n)]
    lines = ["#include <stdint.h>", "#include <stdio.h>", "#include <unistd.h>", "#include <sys/wait.h>",
             "int main(void) {"]
    decls = ["  volatile %s %s_ = (%s)%dULL; %s %s = %s_;" % (ctype(t), nm, ctype(t), vals[nm], ctype(t), nm, nm) for nm, t in vs]
    lines += decls
    first = len(lines) + 1
    for i, (_, c) in enumerate(cases):
        lines.append('  if (fork() == 0) { printf("%d %%llu\\n", (unsigned long long)(uint64_t)(%s)); fflush(stdout); _exit(0); } wait(0);' % (i, c))
    lines += ["  return 0;", "}"]
    with tempfile.TemporaryDirectory() as d:
        src = os.path.join(d, "t.c")
        exe = os.path.join(d, "t")
        with open(src, "w") as f:
            f.write("\n".join(lines) + "\n")
        subprocess.run(["clang", "-std=gnu11", "-w", "-O0", "-fsanitize=undefined", "-fsanitize-recover=all",
                        src, "-o", exe], check=True,
                       # (nix's cc-wrapper adds -fwrapv, which turns signed overflow's checks off)
                       env=dict(os.environ, NIX_HARDENING_ENABLE=""))
        p = subprocess.run([exe], capture_output=True, text=True)
        cgot = {}
        if cerb:
            with concurrent.futures.ThreadPoolExecutor(os.cpu_count() or 4) as ex:
                cgot = dict(zip(range(n), ex.map(lambda ic: cerberus(cerb, d, ic[0], decls, ic[1][1]), enumerate(cases))))
    ub = set()
    for l in p.stderr.splitlines():
        if "runtime error" in l:
            ub.add(int(l.split(":")[1]) - first)
    got = {}
    for l in p.stdout.splitlines():
        i, v = l.split()
        got[int(i)] = int(v)
    out = [           "-- Generated by tools/cint-agrees.py: clang's answers" + (" and Cerberus's" if cerb else "") + ", checked against the model.",
           "module Anamorph.C.IntAgrees where", "",
           "open import Data.Bool.Base using (true; false; if_then_else_)",
           "open import Data.Maybe.Base using (Maybe; just; nothing; map)",
           "open import Data.Nat.Base using (ℕ)",
           "open import Data.Integer.Base using (+_)",
           "open import Haskell.Prelude using (String; _==_)",
           "open import Data.String.Base using (toList)",
           "open import Relation.Binary.PropositionalEquality using (_≡_; refl)",
           "open import Anamorph.Word using (mod2)",
           "open import Anamorph.C.Syntax", "open import Anamorph.C.Int", "",
           "vr : String → ℕ"]
    body = "vr s = " + " ".join('if s == toList "%s" then %d else' % (nm, vals[nm]) for nm, _ in vs) + " 0"
    out += [body, "", "ρ : CEnv", "ρ = record { var = vr ; load = λ _ _ → 0 ; addr = λ _ → 0 }", "",
            "module M = Sem %d ρ" % IB, "module L = SemWith %d ρ true" % IB, "",
            "-- (C11's model where clang finds undefined behaviour; where it gives a",
            "-- value, the model with the sanitizers' rule of a signed left shift)",
            "obs obsL : CE → Maybe ℕ", "obs e = map (λ x → mod2 64 (num (M.tyOf e) x)) (M.eval e)",
            "obsL e = map (λ x → mod2 64 (num (L.tyOf e) x)) (L.eval e)", ""]
    nub = 0
    for i, (a, _) in enumerate(cases):
        if i not in ub and i not in got:
            raise SystemExit("case %d: no answer and no report" % i)
        nub += i in ub
        if i in ub:
            out += ["t%d : obs %s ≡ nothing" % (i, a), "t%d = refl" % i]
        else:
            out += ["t%d : obsL %s ≡ just %d" % (i, a, got[i]), "t%d = refl" % i]
        if cerb:
            # (Cerberus's answer, against the model's C11 reading)
            if cgot[i] is None:
                out += ["c%d : obs %s ≡ nothing" % (i, a), "c%d = refl" % i]
            else:
                out += ["c%d : obs %s ≡ just %d" % (i, a, cgot[i]), "c%d = refl" % i]
    path = os.path.join(os.path.dirname(__file__), "..", "formal", "Anamorph", "C", "IntAgrees.agda")
    with open(path, "w") as f:
        f.write("\n".join(out) + "\n")
    print("cases %d, undefined %d" % (n, nub) + (", Cerberus undefined %d" % sum(v is None for v in cgot.values()) if cerb else ""))


main()
