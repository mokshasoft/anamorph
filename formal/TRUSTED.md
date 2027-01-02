# What the proofs trust

(Where things are, and the words used here: `README.md`.)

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
- **A function kept as a table** (`Anamorph.Prim.Table.tabulate`): in Agda
  the function itself, whatever the names given; in Haskell its values at
  those names are kept in a `Data.Map` and any other name is asked of the
  function. Trusted: both give the same value at every name.
- **Sets of names and maps by address or name** (`Anamorph.Prim.Names`):
  lists in Agda, `Data.Set` and `Data.Map` in Haskell. Trusted: each
  operation, read as a set or a map, is the Agda one. The proofs never look
  at a list's order, and where a list has a name twice they hold for every
  entry (`Has`), not only the one a lookup finds, so they hold for the map
  too.

## The Haskell that is modelled, not extracted

- **The rest of the decompiler.** Only what `formal/hs` holds is proved: the
  simplifier, the passes of `Flow.Pipeline` and of `Flow.Frame.Pass`
  (framePass, all its steps), the check of the structured C (`C.Check`), and
  the printer of expressions, assignments, stores and tests (`C.PrintE`,
  `C.PrintS`). The lifters, the analyses, the structurer itself, and the
  rest of the printing (calls, returns, floats, declarations) are tested by
  the round trips and the property tests, not proved. Of calls, trusted so:
  which word of the stack is which of C's parameters (`Frame.hs`'s
  `cellsOf`, `laidOut`), and which functions may be called through a
  pointer (`Addressed.hs`): one with several results that is, and is not
  seen to be, is called wrong with nothing said.
- **What the theorem from the lifted program to the printed C asks**
  (`Anamorph.Whole`, which joins the passes', the check's and the
  printer's). That a trusted text does what its statement does (`txs`,
  `tks`, `tvs` of `C.PrintLink`: calls, comments, intrinsics, operations
  no printer is proved of), that a function's C starts where the call
  enters it (`enters`), and in another function after a tail call
  (`tails`). Its premises are not yet shown to hold together of a given
  program: each is met as its section here says.
- **The glue** `core/Disasm/Decompile/Propagate.hs`, the liveness's wrapper,
  `Flow.hs`'s `controlPass`, `Storage.hs`'s `separate`, `Webs.hs`'s
  `splitPointers`, `Cases.hs`'s `casesFromTests`, `Tables.hs`'s
  `boundSwitches` and `Frame.hs`'s `framePass` (its first step) build the configurations (`PropCfg`, `LiveCfg`, `SepCfg`,
  `WebCfg`) from the register model, convert the typed statements to and
  from the Agda's (`Bridge.hs`: back, a switch's arms of one target are
  made one, as `byTarget` does, which keeps where each value goes as no
  value is listed twice: the jump tables and `casesFromTests` list each
  once), and
  call the extracted functions. Tested by the round trips and the property
  tests.

- **The frames of (2) as they are printed.** framePass (all three
  steps, `framePassA`) is proved; a frame of (2) (on the shared stack: one
  an address of whose incoming arguments or home area escapes,
  Frame.hs's `argEscapes`, a superset of the Agda's `homeEdge`; one step
  3's check refuses; and their callers) the whole program's
  theorem keeps as it is. What runs is `framePassA` with the frame's saves
  as its only regions, where step 3's check takes it, and Frame.hs's own
  rewrite in Haskell where it does not (in the corpus on 2026-12-29: x86
  42 frames, C28x 12, Hexagon 2, ARM and A32 none). Either way outside
  the whole program's theorem: the saves hidden, and the stack arguments
  and results given and taken back in the printing. Tested by the round
  trips.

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
  overlapping names out. The laws are no longer premises of the machine:
  `Flow.Model.RegFile` builds a register
  file from the model's rows and each name's width and proves every law of
  it (`write-self` and the part laws for a register that fits its name's
  width; `Proved`). Its premises are two. The rows pass `Flow.Model.rowsOk`,
  extracted, run before the passes (`Decompile.hs`'s gate with check (1):
  where they fail, no pass runs) and tested on every model (`test/Regs.hs`,
  "register model rows well formed", with a row given twice refused). And
  the configuration's views are the rows' (`cfg-split`, `cfg-parts`, and
  `lcOverlaps` as `overlapsOf`): `liveCfgA` (`core/Disasm/Decompile/Flow.hs`)
  sets them to the extracted `overlapsOf`, `partsOf` and `splitOf` of the
  rows, an assignment read, not proved. The semantics now has `Fits`: an
  assignment, and a call's results, write a register only where it fits
  its name's width (a premise of the run rule, as CompCert's `Val.has_type`
  on a register write), and `Sem.RegFile`'s laws ask for it where the
  concrete file does. The passes take it from the source run, or from
  premises that say where new names fit: propagation's copies and the
  model's registers (`FreshOK.fresh-fit`, `reg-fit`), webs' names
  (`defFit`), separation's variables (`f-fit-w`, `f-fit-p`, `f-fit`, and
  the return registers in `RetOK`), a call's results machine registers
  (`ResRegsOf`). Each function has its own file (`Sem.Prog`'s `RFof`, by
  entry: its names' widths are its own, as a C function's locals' types
  are): it runs over it, a callee starts in a state its file can be in and
  the caller resumes in one its own can be in. Linking's relations are
  each function's (the caller's at a call and after it, the function's at
  its entry, return and tail call), and so are the laws the passes take of
  the file (`okMixF`, `wFrame`, `spCanon`, `flagFit`, ...: for every
  function's file). The width check gives them:
  `Flow.Model.widthsOne`, extracted, run on every version of a function
  (`Decompile.hs`'s `oneWidth`: where it fails the run stops, no unproved
  C), asks one width per name over the versions' registers and the names
  propagation may make of them and of the machine's, and the machine's
  registers at the model's; `basesOk` asks that a name webs gives in place
  of another (`guardDef`'s list) has that one's width. `Flow.Model.Widths`
  proves that where they pass every register of the code fits the file
  whose widths are the table's, as do the machine's registers, the names
  propagation makes of a register not its own (`fresh-fit`, now of such a
  register), a machine flag's copy (`flagFit`) and webs' names
  (`web-fit`). Webs' `wcDef` is `guardDef` of its list and the Haskell's
  naming (an assignment read, as the views are). Tested in
  `test/Functions.hs` (the check refuses two widths, a machine register
  not at its own, a web's name not at its own's; a result on the stack
  reads `sp0` at the function's width: it was read at 64 bits on 32-bit
  machines, found by the check). The model's file is a value of the
  semantics' `RegFile` (`Proved.regFile`), and a function's is it with
  the table's widths (`Widths.FileOf`). Of the laws the passes take of
  the file, proved of the model: `okMix` (`ok-mix`), `wFrame` in the
  flat model (`flat-frame`), and `spCanon` (`sp-canon`) where the stack
  pointer, if a part of a register, is of one its parts make exactly
  (`PartOK`: Hexagon's `r29` of `r29:28`), which `Flow.hs`'s `spPartOk`,
  through the extracted `splitOf`, asks of every model (`test/Regs.hs`;
  the model is fixed, so a test, not a gate). Until each function's
  file is set to the model's with these widths in the theorem, the laws,
  and these, are premises of the theorems.
- **Floats** (`FloatsOK`): the evaluator's float operations are the model's.
- **The memory's cell is the ISA's address unit.** Every theorem is of a
  machine whose memory has a cell of cp + 1 bits at each address
  (`Floats cp`: `Meaning.load`, `storeAt`, `Env cp`); step 3's check and
  rewrite (the extracted `Anamorph.Flow.Frame.Slots`, of the cell's bits
  `u`) are run with `unitBits`, the ISA's `isaUnit` (8; 16 on the
  word-addressed C28x: `Frame.hs`, `Program.hs`), and the theorems are
  read at cp = unitBits - 1. That the ISA's memory is so (an address a
  cell, an access of w bits its w/cell cells little-endian) is the
  lifter's model of the machine, trusted as the lifters are.
- **The stack's direction is the convention's.** Step 3's check and
  rewrite (the extracted `Slots`, of `down`) are run with `rmStackDown`
  of the register model (`Frame.hs`, `Program.hs`); its link theorems take
  `pDown P ≡ dn`, the semantics' direction (`Proto`'s `pDown`: where a
  call's push goes, `entrySp`, `raAt`, `Above`) the check's. That the
  register model's direction is the machine's is trusted as the
  convention is.
- **Calls.** For liveness (`CallSpec`): what a call reads and which
  registers it may change, by its convention; of the function its target
  names where the target is read. For propagation (`CallOK`): a
  call changes only what its convention says it may (`c-keep`), it depends
  only on memory and real registers (`c-mem`, `c-dep`), it leaves the modes
  the convention fixes (`c-mode`), and it changes no name propagation makes
  (`c-fresh`). Tested by the round trips, whose callees are the real ones.
  Of each call's results: for liveness (`ResFacts`), every register is
  among its own overlaps and parts (`rf-ov`, `rf-part`: the models'
  `rmParts r = r : …`), and a result that gives a register to itself comes
  before one that overlaps it (`SelfFirst`; dse's output and framePass's
  keep it); for propagation (`ResAfter`, Link's `ResAW` in `FnTy`), a
  result is read from a register the call changes and set in a variable
  over no mode the convention fixes at calls. Of the models' conventions,
  not checked as the code runs (a convention checker would).
  A C28x helper called by FFC, which has no convention of C's, is given the
  usual one where its code, and that of what it calls, writes no register
  that one keeps (`Program.hs`'s `helpersOf`, `asUsual`): computed from the
  lifted code, not proved. Tested by `run_c28x.py --ffc`.
- **The configurations agree** (`Links`, `pcMachine pc ≡ lcMachine cfg`): the
  register model's overlaps, parts, splits and registers are the same in the
  propagation's configuration and the liveness's. A virtual register's write
  changes it alone. A split's parts are registers, and their widths add up to
  the whole's (`rmSplit` takes only such). Both are built from one
  `RegModel` in `Propagate.hs`.
- **Names.** The names propagation makes (a flag's variable `cc_b`, the
  `_was` and copy names) are not the code's, are virtual, overlap nothing
  but themselves (`FreshOK`). That the three kinds differ from each other is
  proved (`Flow.Prop.Apart`). The register model's registers have their own
  name and are not such names (`c-reg`, `c-rnf`, and the same two as `n-reg`,
  `n-rnf` for `withSplits`). Tested by the names the register models use (no `_was`, no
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
  arguments are passed by value): what the input's world gives from one
  state, the output's gives from a state alike there, changing the
  registers it kills from that alone and leaving the others (`fw-std`,
  `StdGives`; cut alike, `fw-std-cut`); a helper with its own convention
  depends on the machine's registers and memory, and leaves a register or
  changes it from those (`ow-call`, `ow-cut`). From states that agree
  everywhere, any call gives states that agree (`fw-ext`, `fw-ext-cut`).
  The register file stays one it can be in (`fw-ok₁`, `fw-ok₂`). These are what `CallSpec` asks of
  each call, stated once for every call a round makes.
- **The configuration** (`ResCfg`, `RetCfg`): the results `lcResults`
  gives a call are machine registers (`lcAll`); every
  register is among its own overlaps and parts (`rs-ov`, `rs-pt`). What a
  return keeps is what every return keeps and the registers its values read
  (`Decompile.hs`'s `lcAtRet`: `keptAtRet` and `returned`).
- **The statements** (`ProgOK`, `Good`): every expression typed and every
  register written at its width (the typed IR gives this); a call's results
  as the configuration's, and what `lcResults` gives a call by the
  convention registers that call changes, those it keeps left out (`Gives`:
  of its own target, or of any while the target is not an address;
  `Decompile/Program.hs`'s `mayChange`); a helper with its own convention passed only
  machine registers. Each round keeps these (dse's statements, and the
  folds).
- **The memory reads** need no order: reading memory changes nothing in the
  semantics, so `fcInOrder` is not needed by the proof (a device read is
  outside it, as for every theorem here).

## separate: premises of its theorem

`Flow.Sep.Graph` (`Separate.separate-entry`). A run of the blocks on the
machine, whose registers overlap (a part is bits of its whole), from the
entry, and the run of what `separate` gives on variables, each name its
own, from a state related to it (`SRel`: each part's variable or its
whole's holds the part, as the holders say), make the same calls in the
same order and end alike (`SMatch`: at a return the same registers with the
same values and memory alike; else related). From any block whose holders
hold, too (`separate-ok`): the holders the table gives a block need not be
a fixpoint, as every block's end syncs to what its successors start from.

- **The two register files** (`SepModel`, a field of `SepWorld`): the variables' write changes
  its own name alone (`f-frame`); the machine's laws as liveness's, for the
  views: a part reads as its whole's bits at its place (`view-read`, the
  register file's part-read and low-read), the parts lie within the whole
  (`fits`), a write to a whole changes it and its parts alone, a part's it
  and its whole alone, another register's itself alone (`o-wframe`,
  `o-pframe`, `o-oframe`), writing a part keeps the whole's other bits
  (`part-set`), and a register no view names is written alike in both
  (`own-write`). What the manuals say of the registers, as for the register
  file above, not tested apart from the round trips (`low-read` is, in
  `test/Regs.hs`).
- **The names** (`whole-uniq`, `part-uniq`, `part-whole`): a whole is of
  one view, a part is in one place of one view, no part is a whole. The
  models' views (`views`, from `rmViews`) are made so: each model's are
  not nested and not shared (x86's xmm halves and singles, the C28x's ACC,
  P, XT and XARn, Hexagon's pairs and `p3_p0`). Read off the models, not
  checked as it runs.
- **Calls, of the world**: a call keeps the register files' laws
  (`c-okO`, `c-okF`); changes only what its convention clobbers
  (`callClobbers`: `c-keepF`, `c-keepO`, `c-keepO-part`, `c-keepO-bits`); and
  what the input's world gives, memory and the registers it clobbers, the
  output's gives alike when they see alike (`c-step`, `SepGives`: `sp-mem`,
  `sp-give`, `sp-part`, `sp-whole`; cut alike, `c-cut`): the same memory, and for a helper with its own
  convention, which may read any register, every register alike (`Sees`);
  each call sees the stack pointer and sp0 alike (`callNames`, no view's:
  `call-nv`), and is given a state the variables' file can be in. In the
  whole program (below) these are proved of the program's calls.
- **The statements** (`StmtOK`, `TermOK`): every expression typed; every
  register read or written at its view's width (`WOK`: a part at its own,
  a whole at the whole's; the lifters write each register at its width);
  a call's results (`ResOKs`) each read from a register its convention
  clobbers, the register and its variable read and written at their views'
  widths (`WOK`), which a call sets after the clobbers (`afterStmt`; the
  configurations give a call's results from what it kills); a return's
  registers each typed and read at its view's width, and none of them the
  whole of a view another of them is a part of (`RetOK`, `RetApart`: so
  writing them all in turn leaves each as written).
- **The entry**: the parameters are in the variables the signature names
  (`SRel` of `atEntry`).
- **The floats** as for liveness (`FloatLaws`, `FloatsAgree`).

### The whole program (`Flow.Sep.Link`, `Linked.Whole`)

Each function separated with its own configuration (`scOf`), the
program's runs and the output's make the same calls in the same order and
end alike (linking's `Theorem`, `Sem.Link`'s `Link2` over the two
register files). Separation's world premises are proved of the program's
calls at each depth; a callee starts from the very state, and what a call
gives back is put together name by name. Premises, besides each
function's above (`SepFn`: its model, entry, blocks, `RetsIn`):

- **The register files**: a state of the machine's file is one of the
  variables' (`okOF`); the variables' file takes any names from one state
  and the rest from another (`okMixF`); a state holds a view's registers'
  bits and no more, in both (`rangeOp`, `rangeOw`, `rangeFp`, `rangeFw`,
  the width check's `inRangeW`); the registers a jump hands on in the variables'
  are among the machine's (`allSub`).
- **What a call clobbers**: the convention lists the same names in both
  (`clobOF`, `clob`). In the variables' file a call's writes reach only
  the names it lists (`listedF`, `touchF`), each a register that fits
  (`clobFitF`), each name among its own parts (`selfPartF`). In the
  machine's they reach a name no view lists only by its own write
  (`touchNV`), a view's part only by its own or its whole's (`touchPart`),
  a view's whole only by its own or a part's (`touchWhole`), and a part's
  write leaves its whole's other bits (`partBits`).
- **Every return covers the function's returns** (`RetsIn`), and **a tail
  call returns at least its caller's** (`tailSub`): the convention
  checker's, as for propagation.
- **The stack pointer and sp0 are no view's** (`spNV`, `sp0NV`).

## splitPointers: premises of its theorem

`Flow.Webs.Graph` (`WebsGraph.webs-ok`). Where `webs` gives blocks (its
check passed), a run of the input from the entry, and the run of the
output from the same state, make the same calls in the same order and end
alike (`WMatch`: at a return the same registers with the same values and
memory alike; at an end, and in a jump out of the function, the machine's
registers at their widths and memory alike), in `Flow.Sem`'s meaning,
where a call sets its results.

The names, which definition gets which, come from the Haskell's web
analysis (`webs` in `Webs.hs`) and are not trusted: the theorem holds for
any `wcDef`. The Agda renames each read by what is known of each name, and
checks that every read resolves, that calls and ends see the registers
they read, and that what is known at a block's end holds of what each of
its successors starts from; where the check fails the glue keeps the
input. The table of what each block starts from need not be a fixpoint.

- **The variables' file and the world** (`WebWorld`): a write changes its
  own name alone (`w-frame`, as `separate`'s `f-frame`: splitPointers runs
  on its variables); a call keeps the file's laws (`w-ok`), changes only
  what its convention clobbers (`callClobbers`, `w-keep`), and gives what it
  clobbers, and memory, alike where it sees alike (`w-give`, `w-mem`): the
  same memory, the registers its target reads (`wcCallRd`: none for a
  constant target, for another every variable, at its width), and for a
  helper with its own convention every register (`Sees`).
- **The statements** (`STyped`): an assignment's expression has its
  register's width.
- **The entry**: the two runs start from the same state.
- **Linked** (`Webs.Link`, `WebsLink.Fun.webs-fun`), besides the world's
  premises (`Sem.Worlds`) and check (1): a state that can be holds no more
  of a register than its width (`inRangeW`, of webs's registers, a law of
  the register file as the machine has it); what a function jumped to is
  given (the machine's registers some interface has) is among webs's
  registers (`outCov`: Decompile gives it the model's registers and sp0);
  the stack pointer is real (`spNV`, as for every link).

## casesFromTests: premises of its theorem

`Flow.Cases.Sound` (`CasesSound.cases-ok`). Where `casesStep` gives blocks
(its check passed), what a run of the input from a block does, a run of
the output does from the same state: the same calls in the same order,
ending alike on what is live there (Dse's `Done`). The switch, its root
and its cases come from the Haskell's search (`Cases.hs`) and are not
trusted: the theorem holds for any. The Agda builds the region's tree
from the root (its tests with the root's and the region's assignments
substituted, as tests on x), checks that at each point where a test or
the cases may change their answer the tree leaves where the cases send
that value, that what the region's blocks set is dead where the switch
goes (by a liveness of the output, checked a solution), and that x reads
no memory and is typed; where the check fails the glue keeps the input.

- **The statements and the calls** (`AllCalls`), as for dse: an
  assignment's expression has its register's width; what a call reads and
  changes is its convention's.
- **The floats** of the simplifier's evaluator, the model's (`FloatsOK`),
  as for dse.
- **The state**: the run starts in a state whose registers are in range
  (`Ok`).

## boundSwitches: premises of its theorem

`Flow.Bound.Sound` (`BoundSound.bound-sound`). Run from the entry, the
blocks `boundStep` gives (the jump tables without the keys dropped) run
as the input does: the same run, the same calls, the same end and state.
The keys come from the Haskell's symbolic run (`proposed` in
`Tables.hs`) and are not trusted: the Agda drops one only where the
index's width cannot hold it, or, at a block not the entry, where every
block that may go there ends in a test that, with what it and the block
set substituted and the index's register the key, is a constant going
elsewhere. Premises: as for dse (`AllCalls`, `FloatsOK`); the run starts
in a state whose registers are in range (`Ok`).

The same trimming in `functionCode`, which decides where a function's
code ends (a table read past its end), is not checked: it is part of
the lifting, before the IR the passes are proved on (plan 0.18).

## framePass, the stack pointer: premises of its theorem

`Flow.Frame.Sp.Sound` (`SpSound.sp-sound`). Where `spRewrite`'s check
passes, a run of the blocks from the entry, the stack pointer at s0, is
matched by a run of the rewritten blocks (each read of the stack pointer,
or of a register known to hold sp plus k, made `sp0 + k`; its writes
dropped; each call given its depth as one more argument) from a state
where sp0 is s0: the same calls in the same order, each with its depth
added, and the same end (the registers that are not the stack pointer's,
and memory, equal; a return's values equal). The offsets come from the
Haskell's analysis (`spOffsets` in `Frame.hs`) and are not trusted: the
Agda checks that each block's offset is what its predecessors leave and
that every register read is known or plain, else the function is left as
it was. The check also asks of each call's results (`resOk`): read from
a register no frame write holds (plain), set in a variable over neither
the stack pointer nor sp0. Two checks the whole program needs (2026-12-23):
a jump out of the function (a tail call) is from offset 0, so the stack
pointer there is where it was at the entry (`outsOk`); and no call of the
input already has an argument named `@sp` (`argsOk`), so the depth the
step adds is the only one. The theorem also says that the output's stack
pointer stays at s0 (the output never writes it) and that both states can
be (`Ok`), which the link needs at each call. Premises:

- **What a call does** (`CallFrame`, for each call): told its depth (the
  argument `@sp`), what the input's world gives it the output's world gives
  it too, where the stack pointer is sp0 plus that depth, with the same
  events (`Told`), and a call cut inside is cut alike (`ToldCut`); it keeps
  the registers its convention does not clobber and that are not its
  results (`Keeps`); and it leaves the registers in range (`OkC`).
- **The frame does not wrap** (`InFrame`): each offset the code reads
  through a widening (`spPoints`: a 16-bit sp widened to an address),
  added to s0, stays in the stack pointer's range. A frame that wrapped
  around address 0 would be a different address once widened. (Of the
  s0 a run gives: the link's `frameIn` below.)
- As for dse, `FloatsOK`; the run starts with its registers in range
  (`Ok`). The configuration's machine and the stack pointer's overlaps
  are the liveness's (`mi≡`, `ov≡`: `Frame.hs` builds them so).

### The whole program (`Flow.Frame.Sp.Link`, `Linked.Whole`)

Each function rewritten where `spRewrite`'s check passes, else as it was
(`spFun`): the program's runs and the output's make the same calls in the
same order and end alike (linking's `Theorem`). A call from a rewritten
function is told its depth, and the call rule's base (sp0 plus the depth)
is the input's stack pointer, so the callee starts from the very state;
what a call gives back is put together name by name (`Sem.CallDep`), its
clobbers and returns the input's, the rest each caller's own. `Told`,
`ToldCut`, `Keeps` and `OkC` above are proved of the program's calls at
each depth, so they are no longer premises. Premises:

- **The register file**: a state is its registers' bits, so what overlaps the stack pointer is fixed by its
  bits and the other registers (`spCanon`).
- **What a call clobbers**, as for the other passes' links (`selfPart`),
  and the liveness's overlaps: a name overlaps
  itself (`ovSelf`). No call's writes reach the stack pointer or sp0
  (`spKept`, `sp0Kept`: proved of the model, `Model.Conv`'s `kept-touch`,
  where the clobbers are `Model.clobbersOf`, which the configuration and
  `IR.hs`'s `callClobbers` are, and its law `keptOk` holds, asked of
  every model in `test/Regs.hs`), what a function
  returns overlaps neither (`retsPlain`: proved of Program.hs's program
  check, `retsPlainIn`, `Pipeline.FrameModel`'s `retsPlain-of`).
- **sp0 is no machine register** (`sp0Virt`): it is one of the world's
  virtual names (`Proto`'s `pVirtual`, as the flags are), which a jump
  does not give its target. sp0 is the C code's frame base, which the
  rewritten code reads the stack pointer through; no machine has it.
  (It was `sp0Out`, sp0 among no configuration's names, which
  propagation's configuration, of the code's names, breaks.)
- **The stack pointer is at most 64 bits** (`B64`), the depth's width.
- **The stack keeps every frame inside the address space** (`frameIn`:
  the `InFrame` above, for every function entered at an s0 in the
  stack). The stack is the world's (`Proto`'s `pStack`, the stack
  pointers a function may be entered with: unknown, as the target's
  memory is), and the semantics enters a function only with its entry
  stack pointer in it (`Enter`, `TailEnter`): a run that overflows the
  stack is no run, as a C program that exhausts its stack has no defined
  behaviour. Chosen with the user (2026-12-23) over folding a frame
  address only where the fold is exact, which needs nothing but prints
  the C28x's frame as `((sp0 + 4) & 0xffff) - 4` (its compiler adds to
  the widened 16-bit stack pointer: 13 of 244 round trips lost).
- **A tail call returns at least its caller's** (`tailSub`).

## framePass, the frame addresses no longer read: premises

The second step drops a write of a frame address (`sp0 + c`, or a load
from the frame) to a register nothing reads any more: the frame
pointer's setup, an epilogue's `mov sp, r7`, a `pop` that only frees
space. It is the Agda's dse (`Flow.Live`, `Dse.dse-sound`), proved, with
`lcDrop` letting it drop only such writes; the liveness is the
function's: at a return the results and what the caller expects kept,
everything at an end or unknown code. Its premises are dse's: what a
call reads is its target and its arguments (here the parameters
`annotateCalls` gave it) and memory, what it changes its convention's
(`AllCalls`); `FloatsOK`; registers in range (`Ok`). What is seen at a
return is the state on what is live there.

### dse, the whole program (`Flow.Live.Link`, `ByCfg.Whole`)

Both dse runs, the program's (the analysis's configuration is the
program's) and framePass's second step (its own: `cfgD`), are linked by
one theorem: the program's runs and the output's make the same calls in
the same order and end alike. The analysis's configuration need not be
the program's; it must name the registers as the program's does: the
same overlaps, parts, splits, registers, simplifier's machine and call
clobbers (`ovA`, `partsA`, `splitA`, `regAtA`, `miA`, `clobA`), and keep at
a jump out at least the program's machine registers (`allA`). Then the
program's register file is one of it (`Sem.CfgTr`: the same writes) and
a function's runs are the same in both. `Frame.hs` builds `cfgD` from the
register model as the program's configuration is built (the
configurations are trusted, above). `AllCalls` is proved of the
program's calls (`Sem.CallSpecs`) but for what the configuration says of
each call (`facts`: it reads its target, arguments, the stack pointer and
sp0, its results are registers it clobbers; an assignment's types), which
a check that runs decides (`Sem.FactsB`'s `blocksB`; the code does not run
it, so of a real program these facts are still a premise).
Further premises: the convention's `selfPart`,
as for the other links; check
(1), every return writes the function's results (`kept`); what a return
reads the configuration keeps (`RN`); a tail call returns at least its
caller's (`tailSub`).

### The passes of each function, the whole program (`SameLink.MappedWhole`)

The passes that keep a function's calls as they are (the control
passes', `boundSwitches`, `casesFromTests`, `foldTemps`, `splitPointers`)
are linked by one module: given each function's theorem, the whole
program's runs and the output's make the same calls in the same order and
end alike. Its premises: each function's (as in that pass's section; an
analysis's choices, such as where `casesFromTests` looks or each
function's `WebCfg`, are inputs, not trusted, as the pass is checked), a
tail call returns at least its caller's (`TailSub`), and for the passes
that use liveness's premise, what the configuration says of each call
(`facts`, as for dse) and the convention's `selfPart`.

### Check (1): the returns give the results (`Flow.Rets`)

`retsKept`, extracted, says every return of a function writes each of
its results. `Rets.Sound.rets-kept` proves that this is the premise
`RetsKept` of dse, foldTemps, casesFromTests and splitPointers.
Decompile.hs runs it on each of those passes' inputs, and on each step of
casesFromTests. Where it fails, the pass leaves the blocks as they are,
which is the identity and so trivially sound. On the corpus it never
fails (2026-12-23, every target). That premise is no longer assumed.

### The passes in sequence (`Flow.Sem.Compose`)

Each pass's linking theorem is also stated as its callers see the program
(`callKeeps`): from caller states and arguments related, a call into the
output makes the same events, and after its return the states are related.
Two such in sequence are one (`calls-trans`). Seen by one caller of both
programs, every pass's relation after a call gives the same end
(`EndKept`, `SameEnd`): memory, and each register the call gives back,
which is each one it clobbers that is not a stack slot's own variable
(`backOf`), so its results are among them. Every pass relates a caller to
itself where the caller's state can be and its arguments are machine
registers (`asPass`). So a chain of passes (`Chain`) gives the end-to-end
statement: called from the same state as the first program, the last one
makes the same events (the same calls, in the same order, the same device
accesses), leaves the same memory and returns the same values
(`chain-done`); a cut run stays a cut run (`chain-cut`). Nothing is
assumed here beyond each pass's own premises.

### The pipeline, from bound to splitPointers (`Flow.Pipeline`, `Pipeline.Sound`)

The passes from dse in the machine's file to foldConds are one extracted
function, `midVersions`, which Decompile.hs calls with each function's
configurations (the machine's and the variables' liveness, separation's,
foldTemps's). Those configurations are inputs and not trusted: each pass
is proved for any configuration that names the registers as the program
does (`Sem.CfgTr.Names`). `Pipeline.Sound.MidReal` is the theorem of that
code. Each version is a program, a map of the first, and each function
uses the configurations of its entry. In sequence, as `Sem.Compose`
chains them, a call into the last version makes the same events as one
into the first and ends the same (`mid-done`, `mid-cut`).
`versions-real` shows that these versions are the ones `midVersions`
computes (by `refl`). The theorem is stated over any passes equal to the
real ones (`Passes`), so a proof never unfolds a pass applied to symbolic
blocks.

casesFromTests's driver and the dse after it are extracted as well
(`tailVersions`, `tail-real`). The analysis that picks where to look for
a switch is an input, of a kind of its own for each function. The
driver's theorem (`Pipeline.Cases`) puts its steps in sequence in one
world, and the first step taken gives check (1) of the function as
given. Liveness's facts of each call are asked of every block list the
steps can reach (`Reach`).

splitPointers's guard is extracted too (`websTry`, `orKeep`; `webs-real`):
its webs run where check (1) of its input holds, by a configuration of
each function's blocks (the analysis's, an input). Its theorem is
Webs.Link's (`Pipeline.Webs`), the last step of the chain.

Before dse, bound and prune are extracted (`preVersion`, `pre-real`):
what each switch keeps is the analysis's (Tables.boundKept, an input),
and the step runs by a configuration of the function's own
(`Pipeline.Bound`), the step after those two: propagation
(Prop.Link's asPass) and fixCall (FixCall.Link's) come first in the chain.

Its premises, besides the program's files' laws: each pass's premises of
each function, asked only where the guard lets the pass run (`DsePrem`,
`FoldPrem`, separation's `SepFn`, the control passes' `CondsT` and
`NoDupK`); and one property of the first version's targets
(`Sem.Tails`' `TailsOK`): a tail call to the function's entry or to a
target one of its blocks names returns at least what the function
returns. Every later version's (each pass's link takes it of its input,
SameLink's `TailSub`) follows (`Pipeline.Tails`): a run leaves its
function only for its entry or a named target (`runs-out`), and no step
names a target its input did not (`Pipeline.Targets`,
`Control.Targets`). casesFromTests's driver is made so: it takes a
switch only where each case target is the entry or a target already
named (`knownT`, in its guard; the corpus unchanged), since the
analysis's switch could name any address. Each step is given the
function's own entry and results (the versions are of the function).

## framePass, the slots to variables (step 3): premises of its theorem

`Flow.Frame.Slots.Link.Final` (`SlotsFinal.progSimFinal`,
`outsideFinal`; `Link.TopComp` before the names). Where the extracted program check `progSlotsOk` passes
(Program.hs's final gate: every function's jumps out only of (2), to
the entry of one of (2) (`closedTo` of `outOk`), call targets canonical,
no call argument named as a region, each function of (1) passing
`linkOk` with the program's entries, own slots and functions of (2), no
call from (2) reaching a function with own slots, entries distinct),
each function of (1) has its frame's slots made variables and each other
function is as it was. A run of the input program from a function, and a
call into it from outside, is matched by a run of the output: the same
calls in the same order and the same end. Frame.hs's frames, offsets and
choice of (1) are inputs, not trusted: the Agda checks them. What the
link would otherwise ask of each call (`StatC`, `SlotsIn`, `TgtIn`,
`NegC`, `closed`, `ownEq`) the check gives (`Link.Comp`,
`Link.Clean.slotsIn`, lifted to the runs by `Link.Lift`, `Link.Clean`,
`Sem.LinkMono`). Premises:

- **The stack discipline** (`Link.Top.RunC`, of each function's run):
  no store reaches what a caller keeps of its frame, and at each call
  what the caller keeps is at or above the callee's base and the
  callee's entry writes miss it (`Disc`, `CallK`); of a function of (1),
  each access through `sp0 + c` and each slot a call passes in the
  address space and not wrapping (`AccR`, `SlotAcc`, `NoWrapS`), and its
  frame in the address space and below its callers' (`FrameFits`,
  `FrameDisc`), an access through `sp0 + c` in none of its regions
  missing the stale set (`AccAt`: its own frame, below its callers'); of
  a function of (2), every access missing the stale set (`AvR`). A
  function on the shared stack is of (1) for the link with its saves as
  its only regions, so a function of (2) may run above one of (1): it
  then never reaches its callers' saves (the ABI's: a callee neither reads
  nor writes what its caller saved; broken by stack walkers, whose callers
  get the strict printing, and by `--no-object-bounds`'s choice). This
  corrects the shared stack's discipline for frames that never escape;
  tested by `propFrame` and the corpus round trip.
  A frame on the shared stack (in the closure, pReached) is checked with
  `scShared` (Sp.agda's SpCfg): an access in none of its regions may be
  on its callers' side (Slots.agda's `sideOk`, `ownAcc`). The check's
  sides guard nothing the proofs use (no proof reads `ownSide` or
  `blockOwn`); they make `AccAt` plausible: on the shared stack its
  callers are on it too, their regions only their saves, which the ABI
  keeps from callees. Such a frame keeps its calls' stack arguments and
  results, its own and those it leaves, in memory (no slot in its
  FrameIO); printing only, outside the proof (Frame.hs `withStk`,
  `withResults`, as the raw frame's): its prototype takes its stack
  arguments as C parameters and its entry stores them in their slots,
  each call gives its callee's from the slots, and each return its
  results. A plain frame the check refuses, given its saves as its only
  regions again (the fallback), is not on the shared stack: no
  `scShared` there. Of a frame whose
  address escapes (step 3 takes one where only its saves and, if no
  address above sp0 or in the home area escapes, its incoming slots are
  regions; the home area: the argument registers the entry stores next to
  sp0, `va_start`'s on ARM, one object with the incoming slots) the same
  premise is the decision of fork G3, "a pointer stays in its object":
  code given a pointer into the frame reaches only the object it points
  into, never the saves, the return address or the incoming slots (C's own
  rule; broken by undefined C and by stack walkers). Not assumed with
  `--no-object-bounds`, nor for a function calling a stack walker the
  notes name (`backtrace`, `getcontext`/`setcontext`/`swapcontext`/
  `makecontext`, `_Unwind_*`, `__gcc_personality*`, `unw_*`): then every
  frame whose address escapes seeds the shared-stack closure and each
  function of it is printed as framePassA keeps it with no regions (steps
  1 and 2 only, no save hidden: Program.hs `pRaw`). Its callee-saved
  registers that it saves are mirrored in globals `reg_<r>` at its entry,
  returns and calls (Frame.hs `mirrorRegs`, printing only, outside the
  proof): what it saves on the shared stack is its caller's value.
- **The configuration's names** (`Link.Names`, `Link.Final`): for the
  register model's configuration (`cfg ≡ liveCfgOf md p`, as the
  pipeline's), the check also asks that no name of `ns` (Model.Cfg's
  `modelNames`: the rows', the caller-save and machine registers; and the
  convention's stack pointer, link and mode registers, Program.hs's
  `modelNs`) is a slot's, and that no region of (1) is named as one of
  them. The link's premises of names are then theorems (`ovR`, `ovV`,
  `sigNV`, `sigNS`, `pfresh`, `spNS`, `lkNS`, `mdNS`, `retNV`,
  `selfPart`, `slotNC`, `clobNV`, `slotSelf`). So are the signatures'
  parameters, the convention's registers and each function's results
  (but slots) among those names (`sigIn`, `retIn` of the check's
  `sigsIn`, `retsIn` over the signatures the semantics reads; `protoIn`,
  the convention's names among `ns`: `Pipeline.FrameModel`), and each
  region's variable fitting its function's file (`fitsV`: Decompile.hs
  checks a version naming every region, `regionsVersion`, at one width
  per name with the others). So too room in the target's file for each
  slot a call of (1) passes (`roomS`, of each call statement and each
  target the link may meet: `Pipeline.FrameRoomComp`'s `roomSite`), of
  three checks over a table per function of its slots' widths, data the
  proof does not trust (Program.hs's `slotTableOf`): each function's
  versions name a slot only at its table's width and no machine register
  is a slot (`Frame.Slots.Room`'s `slotsAt`, `machsNS`, Decompile.hs's
  `oneWidth`), and each call of a function of (1) passes a slot with
  room in the table of each target the link may meet: those of (1) among
  its `callTargets`, every function of (2) (`progRoomOk`, in
  `progFails`). Left as premises: the stack pointer's width and push the
  convention's (`scW`, `pushP`, `spW21`).
- **A slot is no machine register** (`virtNS`): every slot name is one
  of the world's virtual names (`pVirtual`), which a jump does not give
  its target, as for sp0 above: the slots are the C code's. (It was
  `allNS`, no slot among the configuration's names, which propagation's
  configuration, of the code's names, breaks.)
- **The code's configuration**: Frame.hs runs framePass with a
  configuration of no signatures and no names (`liveCfgA`), the theorem
  with propagation's; framePass reads the model's fields alone, the same
  in both (`Frame.Same`, `FrameModel.framePassA-model`), so the theorem
  is of the code as run (`FrameWhole`'s `frame-eqH`).
- **What a tail call returns** (`tails`, `Sem.Tails`' `TailsOK` of the
  input program): as every pass's link takes it (the pipeline's one
  property of its first version's targets, above). A function of (2) may
  jump out to the entry of another of (2) (Program.hs: such functions and
  their targets are of (2)); a run of the target then returns for
  both (`Link.Jumps`, `tailE`, `tailR`). A body outside the program is
  reached only by a jump out to a target no function's entry, which the
  check refuses (`ExtTailP` empty).
- Where `progSlotsOk` fails, no function is of (1): the program is as it
  was (the identity).

## The structured C: its check and its interpreter

The C's meaning is `Anamorph.C.Sem` (Clight's way: positions in the
tree with continuations, a goto finding its label in the body). Proved
(`C.Check.Sound`, `Top.struct-sound`): where `checkStruct` passes, each run
of the blocks from the entry is a run of the tree, with no premise on
callees, the register file or floats; and (`C.Run.Sound`) each step and
end of the interpreter `runK` is `C.Sem`'s where the statements it is given
run as Flow.Sem's and its values are `evalS`'s.
- **Checked as it runs, not trusted:** the table of positions
  (`Checked.hs`'s `tableOf`, found with the check's own steps). Where the
  check fails, `Decompile.hs` prints the function as its blocks (labels
  and gotos, `plainC`), with a comment saying so; that the check passes
  that form is tested (`propChecked`), not checked as it runs.
- **Trusted:** the conversion of the structurer's typed tree to the
  model's (`Checked.hs`'s `treeU`, `Bridge.hs`'s `stmtU`, `toU`), that the
  check reads; what the printer prints from the typed tree without a
  proved printer (the next section). In `RunC.hs` (the tests' meaning of
  the tree): each statement and value is `Eval.hs`'s, of the model's statement converted
  back (`stmtB`, `exprB`) and lowered as the printer lowers it; tested by
  the property tests against the blocks' run.

- **C's implementation-defined integers** (`C.Int`): a number converted
  to a signed type it does not fit is reduced modulo 2^bits, and `>>` of
  a negative number is arithmetic, as GCC, Clang and TI's compiler
  document. Everything C11 leaves undefined the model leaves undefined
  (a signed left shift into the sign bit included, which the compilers
  define). Tested against clang's UBSan and against Cerberus, the Cambridge C
  semantics (`tools/cint-agrees.py --cerberus`).

## The expression printer (`Anamorph.C.PrintE`)

Proved (`PrintE.Sound.Top`: `prE-ok`, `prP-ok`): a value the IR evaluates
(`IR.Eval`) prints, where `prE` gives a text, as a C expression whose value
in the model's C (`C.Int`) has the IR value's low bits of its width (`Ok`),
and the value exactly when cut by `exactP` (`Exact`); a pointer target
prints as an expression of the pointer the IR address is. Print.hs prints
through it every assignment, store, test, switch, return and call argument
it can (`emitSet`, `exactText`, `retText`, `callText`'s `formal`,
`asPointerT`), with these premises, which `cfgOf` and the guards there
supply:

- **The declarations agree with the configuration:** a variable is
  declared of the C type of its width (`cBits`), signed where `pSgned`
  says; a pointer variable points at what `pAt`/`pElem` say; a global is
  named only where it is declared of the width read and is no float; an
  array is named only where `arrayDecls` declares it, a record field only
  as `recordsOf` lays it out. The hint of where an array or a record
  starts (`pIxB`, from noted and inferred ones) needs no premise: the
  printer checks that the address is the base plus a whole number of
  elements (`jOk`, `mOk`) and names it only through `pIx`'s premise. A variable holds exactly its register's
  value: an assignment of a narrower value prints it exact (`exactP`). Every
  variable a printed value reads is declared: the declarations are made of
  the typed values too (`usedRegs`, `typedIn`), which can read one the
  lowered statement does not.
- **Whole values where C reads them whole:** a test, a switch and a field
  of `fw_ret` print `exactP` of the value (the low bits are not enough
  there); an assignment, a store, a return and an argument rely on C's
  conversion to the type (modular for a signed one, as above).
- **Flat memory:** an address computed as a number and converted to a
  pointer (`toPointer`) designates the object at that address; a printed
  load used as the place of a store designates the object it reads; `v[i]`
  of a pointer variable v reads at v's address plus i times the size of
  what v points at (`EPIx`), wherever that lands (C defines it only within
  one array). An index that may reach the address width's top bit is
  printed signed at that width (`ixIdx`), so `a[i]` and `v[i]` step back
  for an address below the base, as the IR's wrapping address does.
- **The target has the model's types** (integers of 8, 16, 32 and 64
  bits): where the smallest unit is wider than 8 bits (C2000) no text
  naming an 8-bit type is used (`units`).
- **The helpers of `include/fwdec.h` compute the model's operators:**
  `fw_clz`, `fw_ctz`, `fw_popcnt` (`CClz`, `CCtz`, `CPop`), `fw_sat32`
  (`CSat`), `fw_umulhi`, `fw_smulhi` (`CMulHi`), `fw_shl`, `fw_shr`,
  `fw_sar` (`CShv`), plain C of 64-bit unsigned arithmetic (`fw_sar`: and
  `>>` of a negative `int64_t` arithmetic, as the compilers do it), are
  what `C.Int` says those operators give. Tested, not proved: the formal
  printer's random test (P3, under UBSan) and a test of the high
  multiplies, the saturation and the shifts against the IR's definitions
  (`Anamorph.Word`) on 200,000 inputs each, of every width, with UBSan.
- **A result in a pair of registers** (`rmPair`) is the integer whose high
  half is the high register's value, `hi << n | lo` (`pairFE`, constants
  folded): printed by the formal printer as that IR expression.
- **The float printer** (Print.hs's `fltOf`, `fltVal`, `fltPlace`: the
  configuration's `pFlt`, premise `flts` of `PrintE.Sound.Top`): a float,
  or a value computed of floats (the IR's `Fp`, `FpIs`, `FpTo`; a variable,
  an object that holds a float), prints as C text that the formal printer
  reads as a variable holding the IR's value of it: the float's bits
  (`as_u32`, `as_u64`), a comparison's 0 or 1, a conversion's integer of the
  helper's type (`f64_to_s64`; `f64_to_s32`, `sat_s16`, `sat_u16`,
  `sat_s32`, `sat_u32` cast to 64 bits). That the text has that value is
  trusted: C's float arithmetic (IEEE 754, to nearest) and these helpers
  are the model's float operations (`FloatsOK`), and a float of 32 bits is
  in the low half of 64 as `Disasm.IR.Float` holds it. Its integer parts
  (an index, an integer converted, bits read as a float) it prints by the
  formal printer.
- **Statements:** Print.hs prints an assignment
  or a store as a statement of `Anamorph.C.Stmt` (CText's `csText`). An
  assignment to a variable, to a pointer variable, by a setter, and a store
  to a place PrintE prints are the compiled statement printer's
  (`Anamorph.C.PrintS`: prSet, prSetP, prSetter, prStore), proved to run as
  the IR statement does where the C state holds the IR state
  (`Anamorph.C.PrintS.Assign`, `.Store`); Print.hs only refuses some (the
  target's types, `typedS`). Trusted there: the text of `SSetT`/`SStoreT`'s
  value (a float's, the float printer's; a constant pointer's, a symbol's
  address) and `SText`, every statement not yet in the syntax (calls and
  their results, intrinsics, comments, TODOs, a store to a place PrintE
  does not print).
- **Calls and returns in the printed C (plan 0.23):** `printed-runs`
  (`Anamorph.C.PrintS.Run`) is of statements with a proved printer; a
  call's text (its target, its arguments' order and types, the variables
  its results go to) and a return's are Print.hs's. After a call the IR's
  registers hold what the callee left and the C's variables their old
  values: that no bit of such a variable reaches the function's behaviour
  is trusted. Tested by the round trips; measured on 100 programs
  (2026-12-31), 5 functions read one, none to an effect.
- **Not through the formal printer:** code addresses
  and symbols' addresses (`codeConst`, `rmPtrSym`). A control register's
  value is the formal printer's; that it is read and set as written is
  trusted: a variable the CPU's model declares (`Declared`, volatile) holds
  the register; else its getter (`Accessors`, printed in the place of the
  variable's name, `cText`) returns it and its setter sets it. What the
  formal printer refuses (no text) Print.hs prints as
  `FW_REFUSED`, which does not compile: the older printer `cP` is gone,
  and a round trip finds every such place.

## What a run is

`Flow.Sem.Graph`, the meaning every theorem is stated in: from a block,
its statements run and its end picks where to go on. What is seen is the
calls in order and how the run ends: at a return, at an end, in a jump out
of the function, or cut, at the start of a block or after its statements.
A switch goes where its cases send the value (`caseFor`: the first arm
that lists it, else the default); a value they do not list, with no
default, goes nowhere (the run is cut). The statements' meaning is `core/Disasm/IR/Eval.hs`'s on the
typed IR, with the register file a parameter.

**An unspecified value has no meaning, so the theorems are silent after
one.** `Unk`, which the lifters write for a value the manual leaves
unspecified (a flag after some shifts) and for a fault (a division whose
quotient does not fit), evaluates to nothing: a statement that needs one
has no step, and a run that reaches it does not exist for the theorems. Of
the first 405 x86 functions of the corpus, 50 (12%) had no run at all
(2026-12-24): of those the theorems hold, and say nothing. The machine does
go on there, with some value. Tested only, by the round trips; giving `Unk`
a meaning is plan 0.26's.

What a call does is a relation, the `World`: which end states and events a
call may give (`done`), and which events it may give before it is cut
inside (`cut`), from the value of its target, its arguments' registers and
values, its convention and the caller's state. The call's results are
the caller's: after the callee, each result's variable is set in turn to
its register's value as the callee left it, read at the register's width
(`afterCall`, `Sem.Results`; a result that gives a register to itself
changes nothing). A run cut inside a call
(`rStopIn`) is matched by a run cut alike. A theorem between two programs
takes the input's world and the output's: the premises on calls listed
above relate them (what one gives, the other can give). A pass that
iterates (foldTemps) or only restructures (cases, control, bounds, webs)
is proved in the output's world, plus one crossing from the input's
(`SameWorld`: from states alike, what the input's world gives, the output's
can give alike). Of the program's own calls these are theorems
(`Flow.Sem.Worlds`, `Flow.Sem.CallSpecs`), from what each section says.

The program's semantics (`Flow.Sem.Prog`) trusts its environment (`Env`):
the return addresses the IR's calls do not carry yet (`raOf`), and what an
external call does within the ABI (`ext`, from its target, arguments,
entry stack pointer and memory), which depends on memory's contents alone
(`ext-cong`). At a call the ABI is the interface: the callee is given its
arguments, the stack pointer, sp0, the link register and memory, and
anything else as any value (`Enter`). The caller gets back its own
registers with each register the convention clobbers written, by the
register file's write, with any value (`CallRegs`, `clobWrites`): a
register a write does not reach keeps its value, a part of a clobbered
whole changes with it, and a whole one of whose parts is clobbered keeps
its other bits. Of those the call wholly clobbers, what the callee
returns (its `fRets`) is the callee's; a register it returns that the
call's convention keeps is the caller's, as the ABI promises (CompCert's
`return_regs`: the semantics excludes no run where they differ). Memory is the callee's
at and above the caller's stack pointer (`Leave`; an external call
alike, `ExtLeave`). The mode registers the convention fixes (`pModes`:
the C28x's pm and ovm, the model's `rmModesAtCalls`) read as it fixes them
on entry to a function (`ModesIn`, in `Enter`, `TailEnter`) and after a
call, those it clobbers (`ModesAfter`, in `Leave` and `ExtLeave`): one
the call's convention keeps is as the caller left it (the C28x's `TRAP`
and interrupts keep every register: the handler returns with the
caller's modes). What the callee returns is what its return statement
says: each value written to its register by the register file's write,
the rest of its registers as it left them (`retWrites`); a return with a
value that has none gives no result. A function jumped to (a tail call) starts from the
machine's registers (`lcAll`) that some interface has (not `pVirtual`:
the flags, which no convention passes) and memory as they are, sp0 at the
stack pointer, and any value for every other name: the code's own
variables are not the machine's (`TailEnter`). That this is the machine's meaning for the code
anamorph lifts is trusted, but for check (1).

Of the program's calls, liveness's premise (`CallSpec`) is proved
(`Sem.CallSpecs`, from `Sem.CallDep`). What it still needs is the
register model's and the convention's laws (`Flow.Model`) and check (1):
each name is among its own parts (`selfPart`); the
rest follows from the register file's laws of a write. For each call it also
needs: it reads the stack pointer and sp0 (`callReadsOf`), it sees what it
reads, and its results are registers it clobbers.

The passes' other premises of the world (`FoldWorld`, `OwnWorld`,
`WebWorld`) are proved of the program's calls too (`Sem.Worlds`), from the
same laws and these: the stack pointer and sp0 are read by every call and
are machine registers (`lcAll`); the variables' file writes its own name
alone; the webs' clobbers are liveness's; a clobbered register's parts are
listed; and a function's results are among what a call to it clobbers.

## Not proved yet

- What propagation gives where its checks fail: the function as it was,
  which needs no proof but the identity (not written down).
- The frames of (2) in the whole program as they are printed (above, "The
  Haskell that is modelled"), and the pointers (`Pointers.hs`, typing for
  the printer). Where a
  function's code ends (`functionCode`, with its table bounds).
- The rest of the printer: statements' layout, the
  declarations themselves, and what the expression printer does not print
  (listed above), and calls and returns in the printed C (plan 0.23); the
  bytes to the IR (plan 0.18).
