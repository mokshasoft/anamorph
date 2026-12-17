# MERGE: merging a plan branch into `main`

Each plan (`plans/0.N-*.md`) is worked on its own branch, `plan-0.N`, and
lands on `main` as **three commits**: the plan in its final state, the work
squashed into one commit, and the deletion of the plan. This file states the
rules; it names no particular plan.

## Why squash

History is not documentation. Anything a reader needs in order to understand
the code (an invariant, the reason a check exists, why a simpler approach was
wrong) goes in the code, as a comment or a module header. It does not go in
a commit message, in the order of commits, or in the plan: the plan is
deleted when it is done. Nobody should have to dig through history to find
out why the code is the way it is.

The squash is also a checkpoint: the whole plan has to read as one coherent
change, which a series of small commits never forces.

So the work commits on a branch are scratch. Commit there as often as is
useful, and never rely on them being kept.

## Gates

Three levels, so the slow checks run where they matter. What has to work is
the squashed commit on `main`.

| When | Gate | Time |
|---|---|---|
| Every commit on the branch | `./build.sh scope` (the scope gate, `tools/scope-gate.py`: no open imports, no `hiding`, no re-exports, imports sorted; zero tolerance); `./build.sh` warning-free (and `-Werror=incomplete-patterns` still on); all properties (`./build.sh props <name> <count>`: simplifyE 100k, passes 30k, stays small 3k, C printer 100, CPU 300, typed IR 100k, register file 30k, graphs are closed 100k, Thumb-2 lifter 100, notes 3000, switches from comparisons 600); surveys unchanged or every difference understood (a bug fixed, a deliberate change); round trip on a subset (`./build.sh roundtrip --jobs 4 roundtrip/corpus/0*.c roundtrip/corpus/1*.c`) and in full on ARM (`./build.sh roundtrip --arch arm --jobs 4`, about 2 min) and the C28x (`./build.sh roundtrip-c28x --jobs 4`, about 2 min) | ~12 min |
| End of a plan step | The above, with the full round trip: 488/488 on x86 (`./build.sh roundtrip --jobs 4`), 464/464 on ARM, 244/244 on the C28x; and every function of the two images against its original (`roundtrip/functions.py`, `functions_c28x.py`) | ~15 min |
| Before the merge | The above, plus `nix flake check` (the three round trips with the flake's pinned, newer gcc and clang) | ~30 min |

Build only with `./build.sh` (it caps memory), and never run two builds or
gates at once.

## Before merging

Read `git diff main..plan-0.N` as a whole, and check:

- **Everything durable is in the code.** Read the plan for anything a
  reader of the code would need (invariants, why a design was chosen, what a
  pass relies on) and move it into comments and module headers. Work that
  belongs to a later plan moves into that plan.
- **The plan is in its final state.** Its status says what was done, and
  what was not done is said as such.
- **Every output change is understood.** Each survey difference since `main`
  is a bug fixed or a deliberate change, or a regression to fix before
  merging.
- **Every bug fixed on the branch went through `BUGS.md`**: its root cause,
  the structural question, and a test that reaches its class.
- **Nothing derived from proprietary firmware is in the tree.** No listings,
  no decompiled firmware C, no binaries, no quoted excerpts. Docs use the
  x86 test corpus or placeholders.
- **README and `docs/` describe the code as it now is.**
- `HANDOFF.md` is untracked working notes and never enters a commit.

## Merge

Three commits on `main`, in this order:

1. **The plan in its final state** (`plans/0.N-*.md` only), so what was set
   out and what was done can be read once, at that point in history.
2. **The work**, squashed into one commit: code, tests, docs, other plans.
3. **The deletion of the plan.** The plan is done; history is its record.

```
git checkout main
git checkout plan-0.N -- plans/0.N-*.md && git commit -m "Plan 0.N: final state"
git merge --squash plan-0.N && git commit     # what the plan did, in a few lines
git rm plans/0.N-*.md && git commit -m "Plan 0.N done"
```

The final tree has the branch's code without the plan. Each commit message
ends with its own last line: no session or provenance trailers. Then delete
the branch (`git branch -D plan-0.N`), and branch the
next plan from the new `main`. Pushing to GitHub is done by hand, after
review.
