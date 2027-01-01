# BUGS: what to do when a bug is found

Every bug goes through the same five steps, in order. A bug is evidence
that the design let something wrong be written, and fixing only the
instance throws that evidence away. Use it to remove the whole class.

## 1. Find the root cause

Find the first place where something goes wrong, not where it shows. A
wrong C line is usually a symptom: trace it back through the printer,
the structurer and the passes to the lifter, until you reach the
statement or rule that first holds a wrong value or makes a wrong
assumption. Write it down in one sentence: "X assumes Y, but Z."

Reproduce it with the smallest input you can: a property counterexample,
one round-trip program, or a single instruction.

## 2. Look for the structural problem

Ask what allowed the bug to be written:

- Which other code makes the same assumption, or could? Search for it.
  The bug is rarely alone.
- Is there a representation in which it **cannot be expressed**? A type
  that tells two things apart (a width, a signed offset against an
  address, a label against a function entry). A constructor that replaces
  a convention. One place that computes something every caller now
  recomputes. A total function where today there is a partial one.
- If it cannot be made unexpressible, can it be made **detectable**: a
  check that fails at build time, or a property that generates the whole
  class (not just this input)?

Prefer them in that order: unexpressible, then caught at compile time,
then caught by a property.

So for every bug, ask: **which invariant would have caught it at type
checking?** Write the answer in the bug's line: the invariant and the type
that now holds it, or why it has none.

## 3. Change the structure

If step 2 found such a change, make it before the fix, or as the fix.
Making the bug unexpressible usually fixes the instance too, and it often
turns up other instances of the class. Each of those is a bug in its own
right, found for free.

If the change is too big for now, add it to the plan it belongs to, with
the bug as its motivation, and still do the next step.

## 4. Fix the bug, and keep it fixed

- Fix it at the root cause, not at the symptom.
- Add a test that fails without the fix: preferably by widening a
  property's generator so it reaches the whole class, otherwise a
  round-trip program or a unit case.
- Write down why the code is the way it is, as a comment at the place of
  the fix (or the structural change). History and plans don't count: see
  `MERGE.md`.

A fix that only patches the symptom, or that skips step 2, is not done.

## 5. Write it into `bugs/`

- A bug of anamorph: a line in `bugs/anamorph.md`, its place, what found
  it, its kind and the plan; then the counts at the top made again.
- A bug of another tool (a compiler, a disassembler, an emulator): a folder
  `bugs/<tool>/<name>/` with a `repro.c` (or `repro.s`, for a disassembler)
  whose `main` checks the result and prints `BUG` or `OK`, and a README
  with what is wrong, the versions, the exact commands to build and run it,
  the output seen, how anamorph goes around it and a status. A bug with no
  reproduction that shows it is not one yet: it is listed as looked at.
  Steps 1 and 4 apply to the way around it; filing is done by hand.
- Either way the plan's last section, **Bugs found**, names it.

`bugs/README.md` says what each column means, and what is not a tool's
bug (what is documented, or allowed by the standard).

