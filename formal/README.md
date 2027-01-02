# The proofs: where things are

Read in this order: what is claimed (`Spec`), what a program means, what the passes do, that they
keep the meaning. What is assumed is `TRUSTED.md`.

## What a program means

| What | Module |
|---|---|
| The claim: the lifted program's calls are its printed C's | `Spec` |
| The target: registers, convention, signatures | `Flow.Target` |
| Two calls that end the same | `Flow.Sem.Ends` |
| Words, and the integer primitives the code runs on | `Word`, `Prim` |
| The IR: expressions, statements, their types | `IR.Expr`, `IR.Stmt`, `IR.Typing` |
| An expression's value | `IR.Eval` (`IR.EvalI`: the same on integers, as it runs) |
| A statement's and a block's run, the register file's laws | `Flow.Sem` |
| A function's run, over its blocks | `Flow.Sem.Graph` |
| A program's run: calls, the calling convention, the stack | `Flow.Sem.Prog` |
| The structured C: its tree, positions and run, of a function and of a program | `C.Tree`, `C.Cont`, `C.Sem`, `C.Prog` |
| The printed C: its syntax, integers, places and statements | `C.Syntax`, `C.Stmt`, `C.Int`, `C.Place`, `C.Exec` |
| The printed C's run, of a function and of a program | `C.Steps`, `C.Printed` |

These are the definitions a theorem's statement is read by, and `Spec`
reaches no others: `scripts/spec_reach.py` names them, and `check.sh` fails
where a pass or a proof comes among them. Their facts are beside them
(`Flow.Sem.Laws`, `Flow.Sem.Prog.Laws`, `Prim.Names.Laws`, `Word.Laws`).

## What runs

A module with `COMPILE AGDA2HS` pragmas is code: agda2hs writes it to `hs/`
and the decompiler calls it. `Flow.Live`, `Flow.Prop` and so on each hold
one pass; `Flow.Pipeline` and `Flow.Frame.Pass` put them in order.
`C.Check` checks the structurer's output and `C.PrintE`, `C.PrintS` print.
The analyses that choose what a pass does stay in Haskell and are not
trusted: a pass checks its input, or is proved for any.

## That the meaning is kept

Beside a pass's module, in the directory of its name, are its proofs:
`Sound` or `Sim` for one function, `Link` for the whole program. The
theorems are simulations: each run of the input is matched by one of the
output, with the same events and the same memory. They go one way, as the
input's undefined behaviour may become anything.

- `Flow.Sem.Compose`: passes in sequence (`Pass`, `Chain`).
- `Flow.Pipeline.Sound`: the chain from propagation to `splitPointers`.
- `Flow.Pipeline.FrameWhole`: framePass, and that chain after it.
- `C.Check.Sound`: the structured C does what the blocks do.
- `C.PrintE.Sound.Top`, `C.PrintS.Run`: the printed C does what the
  structured C does, where a proved printer printed it.

- `Whole`: these joined, from a call into the lifted program to the printed
  C of its last version, returned or cut (`right`, which is `Spec`'s claim).
  By `C.Link` (the check, of a whole program), `C.Steps.Sim` and
  `C.Printed.Sim` (the printed C of a whole program) and `C.PrintLink` (the proved printer).

What `Whole` asks that no proof gives is named in `C.Whole`'s header: how
calls, returns and the other trusted texts are printed. `Example` applies
`C.Whole`'s part to a small program, every premise met. Of the same program
as it is lifted, with its frames (`Example.Lifted`), framePass's premises
are met (`Example.Prem1`, `Example.Prem3b`); those of the passes after it
are not all shown of a program yet (`Example.Prop` has propagation's): they are met by checks as the code runs, by
the register model, or are assumed, and `TRUSTED.md` says which.

## Words the comments use

- **Check (1)**: every return of a function writes each of its results
  (`Flow.Rets`). A pass that reads a return through what is live runs only
  where it holds.
- **The width check**: one width for each name of a function
  (`Flow.Model.Widths`).
- **framePass's steps**: 1, the stack pointer as `sp0` plus an offset
  (`Flow.Frame.Sp`); 2, dead writes of frame addresses dropped
  (`Flow.Live`'s `dse`); 3, the frame's slots as variables. Of step 3, 3a
  is the rewrite (`Flow.Frame.Slots`), 3b the dead code after it (`dse`
  twice), 3c the dead stores to memory (`Flow.Frame.MemDse`).
- **A function of (1)** has its frame's slots made variables by step 3; **a
  function of (2)** is left as it was. A function of (2) may jump out only
  to the entry of another of (2).
- **The shared stack**: one C array, laid out as the machine's stack, for
  the frames whose address escapes and their callers.
- **A region**: a part of a frame that is one variable.
