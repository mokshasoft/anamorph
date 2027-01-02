#!/usr/bin/env python3
# Copyright (C) 2026 Jonas Claeson
# SPDX-License-Identifier: AGPL-3.0-or-later
"""How close the round trip's decompiled C is to the C written: its control
structure, function by function.

The round trips (run.py, run_c28x.py) check behaviour: the same outputs.
This compares form. Each decompiled function is matched to the original by
the reference binary's symbols (`sub_<addr>` to the symbol at <addr>), and
both are reduced by clang's AST to the nesting of their control statements:
if (with its else), loop (for, while and do alike), switch, case, default,
return, break, continue, goto, label. A `?:` counts as an if, and one that
is returned as either `if (c) return a; return b;` or `if (c) r = a; else
r = b;`. A return ending a function counts as none. The structure is the
same when those strings are equal.

usage:
  structure.py OUT...            per function, tab separated: the program's
                                 directory, the function, SAME or DIFF, the
                                 original's structure, the decompiled one's
  structure.py --summary OUT...  the share of functions and of programs
                                 (every function the same), by set,
                                 compiler and optimisation level

  structure.py --before TABLE OUT...  the same table, then how the share of each
                                 group changed since TABLE, one of these
                                 tables kept (roundtrip/structure.txt: main's)

OUT is a round trip's --out directory (one directory per program, with
prog.c, dec.c and ref, or c28x.out on the C28x), or one program's.
Needs clang and llvm-nm (`nix develop` has them).
"""
import argparse
import collections
import json
import multiprocessing
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
KIND = {"IfStmt": "if", "ForStmt": "loop", "WhileStmt": "loop", "DoStmt": "loop",
        "SwitchStmt": "switch", "CaseStmt": "case", "DefaultStmt": "default",
        "ReturnStmt": "ret", "BreakStmt": "brk", "ContinueStmt": "cont",
        "GotoStmt": "goto", "LabelStmt": "label"}


def ast(path):
    d = os.path.dirname(path)
    r = subprocess.run(["clang", "-fsyntax-only", "-w", "-Xclang", "-ast-dump=json",
                        "-I", d, "-I", os.path.join(d, "dec"), "-I", HERE,
                        "-I", os.path.join(HERE, "..", "include"), path],
                       capture_output=True, text=True)
    return json.loads(r.stdout) if r.stdout else None


written = {}    # the functions of the last source read: one source is built
                # many times, and its programs come one after the other


def source(path):
    """The functions of a prog.c, or None."""
    with open(path, "rb") as f:
        text = f.read()
    if text not in written:
        tree = ast(path)
        written.clear()
        written[text] = None if tree is None else funcs(tree)
    return written[text]


def control(node, early):
    """The control statements under a node, as a list of (kind, a list of
    what is in it); an if as ("if", then, else or None). What a return
    chooses by ?: is, if early, returned where it is chosen."""
    k = node.get("kind")
    inner = node.get("inner", []) or []
    if k in ("ConditionalOperator", "IfStmt"):
        kids = [control(c, early) for c in inner]      # the condition, then, else
        return [("if", kids[1] if len(kids) > 1 else [], kids[2] if len(kids) > 2 else None)]
    if k == "ReturnStmt":
        body = [x for c in inner for x in control(c, early)]
        if early:
            return returned(body)
        return [*body, ("ret", bool(inner))]
    body = [x for c in inner for x in control(c, early)]
    if k in ("CaseStmt", "DefaultStmt", "LabelStmt"):   # (the first statement after
        return [(KIND[k], []), *body]                   # it is in it, in the AST)
    return [(KIND[k], body)] if k in KIND else body


def returned(body):
    """What a ?: in a return says: if (c) return a; return b;"""
    if len(body) == 1 and body[0][0] == "if" and body[0][2] is not None:
        return [("if", returned(body[0][1]), None), *returned(body[0][2])]
    return [*body, ("ret", True)]


def ended(body):
    """Without the returns that say nothing: one of no value where the
    function ends anyway."""
    if not body:
        return body
    *before, x = body
    if x == ("ret", False):
        return ended(before)
    if x[0] == "if":
        return [*before, ("if", ended(x[1]), x[2] and ended(x[2]))]
    return body


def text(body):
    def one(x):
        if x[0] == "if":
            return "if(" + text(x[1]) + ")" + ("" if x[2] is None else "else(" + text(x[2]) + ")")
        return x[0] + ("(" + text(x[1]) + ")" if x[0] != "ret" and x[1] else "")
    return "".join(map(one, body))


def funcs(tree):
    """Each function's structure, in the one or two ways to say it: the same
    but for a ?: that is returned."""
    return {n["name"]: [re.sub(r"ret$", "", text(ended(control(n, early)))) for early in (True, False)]
            for n in tree.get("inner", [])
            if n.get("kind") == "FunctionDecl"
            and any(c.get("kind") == "CompoundStmt" for c in n.get("inner", []) or [])}


def names(ref):
    m = {}
    out = subprocess.run(["llvm-nm", ref], capture_output=True, text=True).stdout
    for line in out.splitlines():
        p = line.split()
        if len(p) == 3 and p[1] in "Tt":
            a = int(p[0], 16)
            m["sub_%x" % a] = p[2]
            m["sub_%x" % (a & ~1)] = p[2]       # a Thumb function's address
    return m


def program(d):
    """(function, same, original, decompiled) of one program's directory,
    or None if it has none or does not parse."""
    p, q, ref = (os.path.join(d, x) for x in ("prog.c", "dec.c", "ref"))
    if not os.path.exists(ref):
        ref = os.path.join(d, "c28x.out")
    if not all(os.path.exists(x) for x in (p, q, ref)):
        return None
    fp, tq = source(p), ast(q)
    if fp is None or tq is None:
        return "parse-fail"
    fq, nm = funcs(tq), names(ref)
    return [(nm[s], bool(set(fp[nm[s]]) & set(b)), fp[nm[s]][0], b[0]) for s, b in fq.items() if nm.get(s) in fp]


def programs(outs):
    for o in outs:
        o = o.rstrip("/")
        if os.path.exists(os.path.join(o, "dec.c")):
            yield o
        else:
            for e in sorted(os.listdir(o)):
                if os.path.isdir(os.path.join(o, e)):
                    yield os.path.join(o, e)


def group(d):
    # the set (the out directory's name), then .compiler.level
    m = re.match(r".*\.(gcc|clang)\.(O\w+)$", os.path.basename(d))
    return os.path.basename(os.path.dirname(d)) + ("." + m.group(1) + "." + m.group(2) if m else "")


def main():
    ap = argparse.ArgumentParser(description="control structure of the round trip's decompiled C vs the original")
    ap.add_argument("--summary", action="store_true")
    ap.add_argument("--before", metavar="TABLE", help="a --summary of before, to compare with")
    ap.add_argument("--jobs", type=int, default=min(4, os.cpu_count() or 1))
    ap.add_argument("outs", nargs="+")
    a = ap.parse_args()
    a.summary = a.summary or bool(a.before)
    fn, fs, pn, ps = (collections.Counter() for _ in range(4))
    ds = list(programs(a.outs))
    with multiprocessing.Pool(a.jobs) as pool:
        results = pool.map(program, ds, chunksize=8)
    for d, r in zip(ds, results):
        if r is None:
            continue
        if r == "parse-fail":
            print(f"{d}\tPARSE-FAIL", file=sys.stderr)
            continue
        if not a.summary:
            for name, same, x, y in r:
                print(f"{d}\t{name}\t{'SAME' if same else 'DIFF'}\t{x}\t{y}")
        g = group(d)
        fn[g] += len(r); fs[g] += sum(s for _, s, _, _ in r); pn[g] += 1; ps[g] += all(s for _, s, _, _ in r)
    if a.summary:
        print(f"{'group':26} {'functions the same':>20} {'programs the same':>18}")
        t = [0, 0, 0, 0]
        for g in sorted(fn):
            print(f"{g:26} {fs[g]:5}/{fn[g]:<5} {100 * fs[g] / max(fn[g], 1):4.0f}%  {ps[g]:4}/{pn[g]:<4} {100 * ps[g] / max(pn[g], 1):4.0f}%")
            t = [t[0] + fs[g], t[1] + fn[g], t[2] + ps[g], t[3] + pn[g]]
        print(f"{'all':26} {t[0]:5}/{t[1]:<5} {100 * t[0] / max(t[1], 1):4.0f}%  {t[2]:4}/{t[3]:<4} {100 * t[2] / max(t[3], 1):4.0f}%")
        if a.before:
            fs["all"], fn["all"] = t[0], t[1]
            changed(a.before, fs, fn)


def changed(table, same, of):
    print("\nsince " + table + ", functions the same:")
    old = {m[1]: (int(m[2]), int(m[3])) for m in re.finditer(r"(?m)^(\S+) +(\d+)/(\d+) ", open(table).read())}
    for g in [*sorted(set(same) - {"all"}), "all"]:
        if g in old and (same[g], of[g]) != old[g]:
            print(f"{g:26} {old[g][0]}/{old[g][1]} -> {same[g]}/{of[g]}")
    if all((same[g], of[g]) == old.get(g) for g in same):
        print("no group changed")


if __name__ == "__main__":
    main()
