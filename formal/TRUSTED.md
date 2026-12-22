# What the proofs trust (plan 0.16, section 6)

The proofs in `formal/` hold if what is listed here holds. Nothing else is
assumed: `check.sh` refuses any postulate, any pragma that turns a check off
(`TERMINATING`, `NO_POSITIVITY_CHECK`, ...) and any option that weakens
Agda (`--type-in-type`, `--rewriting`, `--cubical`, ...) in every module of
the library; there is none. Each entry says how it is tested.

## The tools

- **Agda 2.8.0.2 and its standard library 2.4.1** check the proofs. Trusted
  as a checker. The flake pins both.
- **agda2hs 1.4** writes the Haskell that runs (`formal/hs`, committed) from
  the Agda that is proved. Trusted to translate faithfully. Tested: GHC
  compiles the output with `-Wall -Werror`, and the round trips run it (the
  decompiler's propagation and liveness are this Haskell).
- **GHC** compiles that Haskell, and everything else.

## What takes the place of an Agda definition in the Haskell

`agda2hs.yaml` replaces some Agda definitions with GHC functions.

- **The integer primitives** of `Anamorph.Prim` (`addI`, `divI`, `modI`,
  `pow2`, ...): each GHC function gives, on every input, what the Agda
  definition gives. Tested on edge cases (zero, negatives, 2^64 and its
  neighbours) by `ghc/Agrees.hs`, whose results `check.sh` writes into
  `Anamorph/Prim/Agrees.agda` and checks against the Agda.
- **Sets of names and maps by address or name** (`Anamorph.Prim.Names`):
  lists in Agda, `Data.Set` and `Data.Map` in Haskell. Trusted: each
  operation, read as a set or a map, is the Agda one. The proofs never look
  at a list's order, and where a list has a name twice they hold for every
  entry (`Has`), not only the one a lookup finds, so they hold for the map
  too.

## The Haskell that is modelled, not extracted

- **The rest of the decompiler.** Only what `formal/hs` holds is proved: the
  liveness and dead code (`Flow.Live`), propagation and the modes' pass
  (`Flow.Prop`), the passes on the control flow (`Flow.Control`) and the
  folding of temporaries (`Flow.Fold`). The
  other passes, the lifters, and the C printer are tested by the round
  trips and the property tests, not proved (plan 0.16, sections 3 to 5).
- **The glue** `core/Disasm/Decompile/Propagate.hs`, the liveness's wrapper
  and `Flow.hs`'s `controlPass` build the configurations (`PropCfg`,
  `LiveCfg`) from the register model, convert the typed statements to and
  from the Agda's (`Bridge.hs`: a switch's cases follow its targets), and
  call the extracted functions. Tested by the round trips (x86 244, ARM 232, A32 114,
  Hexagon 60) and the property tests.

## The machine: premises of the theorems

What a register model, a configuration or a call must meet. Each is a
parameter of the module whose theorem needs it.

- **The register file** (`Flow.Sem.RegFile`): a write leaves what it does not
  overlap (`frame`) and changes each name it touches from that name alone
  (`local`), and changes what it wholly covers from nothing (`covers`). A
  register that is exactly its parts is what its parts are (`halves`). A part
  at its offset reads as those bits of the register (`part-read`), and writing
  the register gives a part what writing it those bits gives (`part-write`). A
  register written reads as what was written (`write-read`), and written what
  it reads is unchanged (`write-self`). A part of a register no parts exactly
  make up is its low bits (`low-read`: the C28x's ARn of XARn). The register
  file is a parameter of `Flow.Sem` because `core/Disasm/IR/Eval.hs` leaves
  overlapping names out; the laws are what the machine manuals say of the
  registers, not tested apart from the round trips. That
  every register no parts make up has at most one part, narrower than it,
  which `low-read` needs, is tested on every model (`test/Regs.hs`, "a
  register parts do not make up has one part"). Propagation would be wrong
  for a model with two such parts: it gives each the low bits.
- **Floats** (`FloatsOK`): the evaluator's float operations are the model's.
- **Calls.** For liveness (`CallSpec`): what a call reads and which
  registers it may change, by its convention; of the function its target
  names where the target is read. For propagation (`CallOK`): a
  call changes only what its convention says it may (`c-keep`), it depends
  only on memory and real registers (`c-mem`, `c-dep`), it leaves the modes
  the convention fixes (`c-mode`), and it changes no name propagation makes
  (`c-fresh`). Tested by the round trips, whose callees are the real ones.
- **The configurations agree** (`Links`, `pcMachine pc ≡ lcMachine cfg`): the
  register model's overlaps, parts, splits and registers are the same in the
  propagation's configuration and the liveness's. A virtual register's write
  changes it alone. A split's parts are registers, and their widths add up to
  the whole's (`rmSplit` takes only such). Both are built from one
  `RegModel` in `Propagate.hs`.
- **Names.** The names propagation makes (a flag's variable `cc_b`, the
  `_was` and copy names) are not the code's, are virtual, overlap nothing
  but themselves, and differ from each other (`FreshOK`). The register
  model's registers have their own name and are not such names (`c-reg`,
  `c-rnf`, `c-rnr`, and the same three as `n-reg`, `n-rnf`, `n-rnr` for
  `withSplits`). Tested by the names the register models use (no `_was`, no
  `cc_`).

## The function: premises of propagation's theorem

`Flow.Prop.Theorem` (`Fn.propagate-checked-sim`). Where these hold, a run of
the function and the run of what `propagateChecked` gives make the same
calls and end alike.

- **Checked as it runs, not trusted:** `widthsOK`, `modesOK` and `cleanOut`
  of every output block. Where they fail, the function is left as it was.
- **No two blocks at one address** (`NoDupK`). The lifters make one block
  per start.
- **The input is well typed** (`StmtIn`, `TermIn`). The typed IR gives this:
  the statements come from the GADT.
- **On entry**, the modes the convention fixes at calls hold, and the two
  states agree but for the virtual registers the function sets, with every
  flag in its variable.
- **As it runs** (`Prop.Modes`, `propagateModes`): where the checks refuse,
  propagation runs again on the model with its modes real registers
  (`modesReal`), and the theorem is that model's. Its premises
  (`FreshOK`, `Links`, `CallOK`, the registers' names) are asked of it as
  of the model; each follows from the model's, not written down.

## The control flow: premises of its passes' theorems

`Flow.Control.Sim`. Where these hold, a run of the function from its entry
is a run of what the pass gives, with the same calls and the same end.

- **The conditions are of one bit** (`CondsT`): the GADT's `TTIf` takes an
  `Expr W1`.
- **For `foldConds`, one block per start** (`NoDupK`): the lifters make one
  block per start.

## The modes' pass: premises of its theorem

`Flow.Prop.Select` (`Fun.select-checked-sim`). Where these hold, a run of
the function from its entry is a run of what `selectChecked` gives, with
the same calls and the same end, in a state that reads the same.

- **Checked as it runs, not trusted:** `widthsOK` and `modesOK`, as for
  propagation. Where they fail, the function is left as it was.
- **The input is well typed** (`StmtIn`, `TermIn`), as for propagation.
- **On entry**, the modes the convention fixes at calls hold, and there is
  a state propagation's relation holds with (`Keeps`, `InvF`: the
  registers but the virtual ones the function sets, every flag in its
  variable). The pass does not run that state; what holds of the modes
  along a run is proved through it.

## foldTemps: premises of its theorem

`Flow.Fold.Graph` (`Theorem.foldTemps-ok`). Where these hold, what the
blocks do from a state, what `foldTemps` makes of them does from it: the
same calls in the same order, ending alike (`FMatch`: at a return, the same
registers with the same values where the original's are defined, agreeing
on what every return keeps; else on `lcAll`; all of memory).

- **Checked as it runs, not trusted:** `validLive`, each round: where the
  liveness is no solution, the round leaves the blocks as they are.
- **Calls, of the world** (`FoldWorld`, `OwnWorld`): a call by the
  convention depends on memory, on the slots its target may read
  (`lcCallRd` of the target, read to that value) and on nothing else (its
  arguments are passed by value): it changes the registers it kills from
  that alone, and leaves the others (`fw-reg`, `fw-mem`); a helper with its
  own convention depends on the machine's registers and memory, and leaves
  a register or changes it from those (`ow-call`). From states that agree
  everywhere, any call gives states that agree (`fw-ext`). The register
  file stays one it can be in (`fw-ok`). These are what `CallSpec` asks of
  each call, stated once for every call a round makes.
- **The configuration** (`ResCfg`, `RetCfg`): the results `lcResults`
  gives a call by the convention are registers it kills, and those of a
  helper with its own convention are machine registers (`lcAll`). What a
  return keeps is what every return keeps and the registers its values read
  (`Decompile.hs`'s `lcAtRet`: `keptAtRet` and `returned`).
- **The statements** (`ProgOK`, `Good`): every expression typed and every
  register written at its width (the typed IR gives this); a call's results
  as the configuration's; a helper with its own convention passed only
  machine registers. Each round keeps these (dse's statements, and the
  folds).
- **The memory reads** need no order: reading memory changes nothing in the
  semantics, so `fcInOrder` is not needed by the proof (a device read is
  outside it, as for every theorem here).

## What a run is

`Flow.Sem.Graph`, the meaning every theorem is stated in: from a block,
its statements run and its end picks where to go on. What is seen is the
calls in order and how the run ends: at a return, at an end, in a jump out
of the function, or cut, at the start of a block or after its statements.
A switch goes to any of its targets: the cases pick one of them, so what is
proved for any holds for the cases' (the cases themselves are not in the
Agda's IR). The statements' meaning is `core/Disasm/IR/Eval.hs`'s on the
typed IR, with the register file a parameter.

## Not proved yet

- What propagation gives where its checks fail: the function as it was,
  which needs no proof but the identity (not written down).
- The frame (`Frame.hs`), the
  storage of overlapping registers (`Storage.hs`), the
  switches made from tests (`Cases.hs`), the bounds of jump tables
  (`Tables.hs`) and the pointers (`Pointers.hs`).
- The C semantics and the printer (section 4), the bytes to the IR
  (section 5).
