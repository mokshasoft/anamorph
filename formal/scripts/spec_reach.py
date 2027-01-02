#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
# spec_reach.py: what Anamorph.Spec reaches, the modules one must read to
# know what the theorem claims. It fails where that is more than the modules
# named here: a claim whose words are taken from a pass or a proof is one a
# reader cannot check without them. A new one is added here on purpose.
import os
import re
import sys

MEANING = {
    "Anamorph.Spec",
    # the program: expressions, statements, widths, words
    "Anamorph.IR.Expr", "Anamorph.IR.Stmt", "Anamorph.IR.Typing",
    "Anamorph.IR.Eval", "Anamorph.IR.EvalI", "Anamorph.Word",
    # the target, and the machine's runs and calls
    "Anamorph.Flow.Target", "Anamorph.Flow.Sem", "Anamorph.Flow.Sem.Graph",
    "Anamorph.Flow.Sem.Prog", "Anamorph.Flow.Sem.Ends",
    # the C: its text's tree, and its runs
    "Anamorph.C.Tree", "Anamorph.C.Cont", "Anamorph.C.Sem",
    "Anamorph.C.Prog", "Anamorph.C.Steps", "Anamorph.C.Printed",
    "Anamorph.C.Syntax", "Anamorph.C.Stmt", "Anamorph.C.Int",
    "Anamorph.C.Place", "Anamorph.C.Exec",
    # maps and primitives
    "Anamorph.Prim", "Anamorph.Prim.Names", "Anamorph.Prim.Names.Member",
}

formal = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def imports(module):
    path = os.path.join(formal, module.replace(".", "/") + ".agda")
    with open(path, encoding="utf-8") as f:
        return re.findall(r"^\s*(?:open )?import (Anamorph\.[^\s]+)", f.read(), re.M)


came = {"Anamorph.Spec": None}
todo = ["Anamorph.Spec"]
while todo:
    m = todo.pop()
    for n in imports(m):
        if n not in came:
            came[n] = m
            todo.append(n)

bad = sorted(set(came) - MEANING)
for m in bad:
    print(f"formal: Anamorph.Spec reaches {m}, by {came[m]}: no module of the meaning")
for m in sorted(MEANING - set(came)):
    print(f"formal: scripts/spec_reach.py names {m}, which Anamorph.Spec does not reach")
    bad.append(m)
sys.exit(1 if bad else 0)
