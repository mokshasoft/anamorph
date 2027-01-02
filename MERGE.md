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

Two levels. Nearly every commit is made in **fast dev mode**; the full gate
runs once, for the squash merge. What has to work is the squashed commit on
`main`.

### Fast dev mode: every commit on the branch

`./build.sh fast`, three minutes or less:

- the build, warning-free, and the scope gate (`tools/scope-gate.py`: no open
  imports, no `hiding`, no re-exports, imports sorted; zero tolerance);
- the properties about whole functions, signatures, devices and notes, and
  the passes 2000 times;
- a sample of the round trip on each CPU;
- the proofs (`formal/check.sh`), seconds.

Besides it, only what the change is about: the test written for it, and where
the output of real images can change, their survey, with each difference
understood. A commit that touches only documents needs no check. Do not wait
for anything longer between two commits; what the sample misses, the full
gate finds before `main` sees it.

### Full gate: once, at the squash merge

| What | How |
|---|---|
| Scope, build | `./build.sh scope`; `./build.sh` (`-Werror=incomplete-patterns` still on) |
| Properties | `./build.sh props <name> <count>`: simplifyE 100k, passes 30k, stays small 3k, C printer 100, CPU 300, typed IR 100k, register file 30k, graphs are closed 100k, Thumb-2 lifter 100, A32 lifter 100, Hexagon lifter 100, notes 3000, switches from comparisons 600 |
| Round trips in full | `./build.sh roundtrip --jobs 4`, the same with `--arch arm`, `--arch a32` and `--arch hexagon`, and `./build.sh roundtrip-c28x --jobs 4`; and printed as assembly (`--assembly`, not A32 or Hexagon) |
| The functions of an image in modules: the same machine code | `roundtrip/modules.py` |
| Every function of the two images against its original | `roundtrip/functions.py`, `roundtrip/functions_c28x.py` |
| Every function of every round-trip program replaced in turn | `roundtrip/replace.py --arch x86`, the same with `--arch arm`, and `--arch c28x` on what `roundtrip-c28x --out DIR` left. No `DIFFERS`, no `TIMEOUT`, no `NOT BUILT`; and the same, with the round trips on the C28x and, by clang, in A32, on the random programs of `roundtrip/random_c.py --seed 918 --count 12` |
| The proofs | `formal/check.sh`: every proof checked, the extracted Haskell compiled with `-Wall -Werror` |
| The A32 decoder against llvm-objdump | `isa/armv7a/tools/a32_check.py --lib --random 200000`: no text differs, nothing only one side decodes |
| The Hexagon decoder against llvm-objdump | `isa/hexagon/tools/hexagon_check.py corpus` (the corpus at four levels) and `random --seed 2 --count 25000`: no text differs, nothing only this decoder refuses |
| How close the C is to the C written | `roundtrip/structure.py --before roundtrip/structure.txt` on what the round trips left: no limit, but read ("Did it get better?") |
| The flake | `nix flake check` (the three round trips with the flake's pinned, newer gcc and clang) |

`tools/gate.sh OUTDIR NOTES.anamorph.toml...` runs every row but the flake's,
in the flake's shell, the image rows on the images the notes name; then
`nix flake check`. It takes several hours (each row's time is in
progress.txt). If it finds something: fix it in fast dev mode, then
run again what failed and what the fix can reach; the whole gate again only
if the fix is in the generic passes.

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
- **Every bug the branch found is in `bugs/`**, in anamorph or in another
  tool, before the plan's final state. A tool's bug has a `repro.c` (or
  `repro.s`) that was run and shows it, with the commands and the output
  in its README (`bugs/README.md`). The plan's last section, **Bugs
  found**, lists them (or says there were none), so that the final-state
  commit records them.
- **Nothing derived from proprietary firmware is in the tree.** No listings,
  no decompiled firmware C, no binaries, no quoted excerpts. Docs use the
  x86 test corpus or placeholders.
- **README and `docs/` describe the code as it now is.**
- `HANDOFF.md` is untracked working notes and never enters a commit.

### Did it get better?

Tests passing says that nothing known broke, not that the plan was worth it.
Answer both in the plan's final state, with numbers from before and after.
"No" is an answer too, but it is said, with the reason.

**1. Did the assurance of the project increase?**

- What is proved that was not? What was proved and is no longer?
- What is newly trusted? Every item is in `formal/TRUSTED.md`.
- Which silent errors can no longer happen, or are marked now?
- Which inputs are tested that were not, and what did they find?

**2. Did the decompiled code come closer to how it was probably written?**

- The share of functions with the structure of their source
  (`roundtrip/structure.py`, in the gate). Commit its new table as
  `roundtrip/structure.txt`, so that the next plan compares with it.
- Gotos, TODOs and functions printed as assembly, in the corpus and in the
  images.
- The three functions that changed the most, read beside their source.

Where the two pull apart (a correct form that reads worse), correct comes
first, and how to have both goes into a plan.

## Merge

`main` is a straight line of commits: no merge commits on it, ever. Other
work has probably landed while the plan was in development, so first
`git fetch`, and if `origin/main` has moved, put the plan on top of it:

- rebase the branch on `origin/main`; or, where its many scratch commits
  would each conflict, squash it first and rebase the one commit;
- read what landed: two changes that do not conflict as text may still
  contradict each other (a cost taken away here and brought back there);
- run again what the two together can reach: always fast dev mode, the C of
  the corpus and the images against that of the gate, and `nix flake check`;
  the full gate again only if the other work is in the generic passes too;
- plan numbers: the one that lands later gives way.

If `main` moves again before the push, do this again. Never force `main`.

Then three commits on it, in this order:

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
