# Adding an architecture

How to add a CPU, from the five there are. `docs/development.md` says what
each part of the tree is and how to build and test. This says what to write,
in which order, and what goes wrong.

A CPU is one `Isa` value (`core/Disasm/Core.hs`): a decoder, a lifter to the
IR, a register model, and how C and assembly are built for it. The passes,
the structurer and the printer know no CPU. If a CPU seems to need a change
there, make that a commit of its own, tested on every architecture.

## Modules

A library `isa-NAME` in `isa/NAME/`:

| File | Holds |
|---|---|
| `Disasm/ISA/NAME.hs` | the `Isa` value; what needs the image (constants near the code, jump tables, entries); the listing; `Assembler`, `Builder` |
| `NAME/Insn.hs` | the decoded instruction: sum types for operations, registers, conditions |
| `NAME/Table.hs` | the encodings, one row each, and from fields to an `Insn` |
| `NAME/Sem.hs` | the lifter, the `RegModel`, `semantics = mkSemantics lift regModel` |
| `NAME/CHIP.hs` | a chip's registers by name, if there is one (`STM32F1.hs`, `F2806x.hs`) |
| `isa/NAME/tools/` | the generator of the table, the comparison with another disassembler |
| `isa/NAME/test/` | the test against the CPU and its oracle, as `isa/armv7a/test/` |

The older five differ: `Decode.hs` and `Mn.hs` (x86-64 and ARM), `Op.hs` and
`Tables.hs` (Hexagon, C28x). Do not take a second decoder's output through
another CPU's lifter unless the two share their operations and flags, as A32
and Thumb-2 do.

## The decoder

It **never guesses**. A word that is undefined, reserved or not yet known is a
placeholder of the smallest instruction size, with a mnemonic that starts with
a dot (`isUnknown`), and the sweep goes on after it. Say why, as ARMv7-A's
`Why` does (`Undefined`, `Unpredictable`, `NotYet`): then the comparison with
another disassembler can count each apart.

- **A table written by hand**, where encodings are regular and some hundreds.
- **A generated table**, where a description for machines exists, or there are
  a thousand and more (Hexagon from LLVM's, the C28x from the manual). Keep the
  script in `tools/`, with the version of its input and the command in its
  header. Nothing runs the two scripts again and compares today; for a new
  table, do. If the table is made from LLVM, comparing with `llvm-objdump`
  says only that the script is right: check the meaning elsewhere.
- **A parser**, where encodings are no table (x86: prefixes, ModRM).

**Nothing read is dropped in silence.** What the decoder reads from the bits is
a constructor or a field of the `Insn`, and the lifter takes every one or says
why not. x86's `fs:` was read, printed and never lifted: the operand was a
record, the lifter took the fields it knew of, and no compiler says which are
left. So give a part that changes the meaning a type of its own (`Seg`: `Flat`
or `Based`), make an address in one function, and match a whole constructor by
position, where a new field is an error at every use.

Let the lifter match constructors, never text. C28x rows matched by their text
never matched at all. Thumb-2 finds the condition of an instruction in its
printed mnemonic: do not copy that.

Rows from the most specific to the least, taking the first that matches, work.
Better is that no two rows match one word: that can be computed (below).

What an instruction means by where it is, the plugin finds in the image and
adds as a `Field` operand: `literal`, `case`, `index`. The core itself reads
`after`, `until`, `again`, `starts:K` and `ends:K` (`Decompile/CFG.hs`).
`after` says that the instruction was decoded with the one at that address in
mind; if that did not run before it, it is decoded again without.

- **Calls of two instructions** must lift to `Call (Const t)`. Functions are
  found from single instructions, lifted one at a time over the whole image
  (`sites0` in `Decompile/Program.hs`); nothing is propagated there.
- **Jump tables** are found by looking back from the jump: `switchTable` in
  `isa/armv7a/Disasm/ISA/ARMv7A.hs`. Look for what wrote the register, not for
  fixed neighbours. A table has no length. End it at the code it leads to, at
  a word that leads nowhere, and at the next table. Not found is an honest
  indirect call.

## The lifter

- **One statement list per instruction.** Every value is of the state before
  the instruction. Statements run in order, so a result that an operand or a
  flag still needs goes into a temporary first. `together` (below) does that.
- **Widths are types.** Say at each narrow write whether the rest of the
  register is kept, zeroed or sign-extended, in one function (`wr` in
  `X86_64/Operands.hs`). Same for shift counts: the IR gives 0 (or the sign)
  for a count of the width or more, a CPU often masks it.
- **What the IR gives no value**, say yourself: division by 0 and the least
  number by -1 have none, and CPUs differ. So do conversions of a NaN.
- **Flags are conditions.** Keep what the compilers test (equal, below, less),
  each a 1-bit register made from the operands, not N, Z, C and V to be
  joined again. The C then has `a < b`.
- **Memory is read once.** `mkSemantics` sees to it, but write it so.
- **Not lifted** is a `Todo` with the registers it reads, and it must be
  complete: a register left out looks dead. `ReadsAny` if it is not known.
  If it also ends the function, a `Ret` follows. An `Intrinsic` is text with
  no effect on data. An atomic as a plain load and store would be wrong in
  silence: `Todo`.
- **No wildcard** over operations. x86's `lift` has none and makes
  incomplete patterns an error, so a new one does not build until it is lifted
  or said to be a `Todo`.
- **Jumps.** A jump to the return address is `Ret`; a jump through another
  register is `Call`, then `Ret`; a known table is `Switch`.
- **The program counter as a destination** is a jump in every instruction that
  can write it, loads of a constant near the code too.

## The register model

`RegModel` in `core/Disasm/IR.hs`, filled in from the calling convention.

| Field | Says | Mind |
|---|---|---|
| `rmRegs` | every register, with its width | the temporaries and flags of the lifter too. The laws look only at names that are in it: one left out is not found |
| `rmViews` | a whole and its parts, low bits first | a register in one row only. Fewest rows is best: a 32-bit write that clears the rest is a write of the whole, no part |
| `rmVirtual` | flags and the like, never printed | all other names must be C identifiers |
| `rmModes`, `rmModesAtCalls` | registers that change what an instruction means, and their value at calls | a constant of the CPU, not of an image |
| `rmArgRegs`, `rmArgOrder` | arguments, and which come before which | one list per kind, the widest name first; leave out a register whose order says nothing |
| `rmRareArgs` | arguments only where the callee is seen to read them | floats on x86-64, a struct's address |
| `rmPointerArgs` | registers for pointers only | empty but for the C28x |
| `rmRetRegs`, `rmRareRets` | results, the usual one first | the rare ones only where a caller reads them |
| `rmPair` | an integer in two result registers | `Nothing` if it would be 128 bits |
| `rmFloatReg` | registers for floats and nothing else | `const False` where floats go in integer registers |
| `rmCallerSave` | what a call may change | flags, temporaries and the link register too; never the stack pointer |
| `rmSP`, `rmStackDown`, `rmCallPush` | the stack, and what a call pushes | a call is taken to leave the stack pointer as it was |
| `rmLinkReg` | the return address, if in a register | |
| `rmCodePtr`, `rmCodeBits` | a constant that must be code, and the bits it has set | `const Nothing`, unless the value says so (Thumb's bit 0 in flash) |
| `rmAddrBits`, `rmIntBits` | widths of an address and of C's `int` | `int` is 32 on a 64-bit CPU too |
| `rmMemSym`, `rmPtrSym`, `rmDevice` | names of fixed addresses | of a chip, not of the CPU |
| `rmControl`, `rmDeclares` | registers C reaches by a function or a name, and the C that declares them | writing one is an effect, never dead |
| `rmHandler` | how C writes an interrupt handler | `Nothing` if it is a plain function |

## In step with the proofs

`formal/Anamorph/Isa/` proves the way from bytes to the IR, with a part of A32
as its example. Library `formal` has its Haskell. A new architecture is
written in its shape, so that its proof is later a transcription:

- **Encodings are `Row`s** of `Anamorph.Isa.Table`: fixed and free fields,
  lowest bits first. A test computes what `tableOk` asks: numbers fit their
  fields, and each two patterns `clash`. And `decodeBy` after `fill` gives the
  fields back. Test the other way too: an encoder of the `Insn` gives back the
  word that was decoded, but for bits listed as ignored. The first law alone
  holds for a decoder that throws a field away; the second does not.
  If `decodeBy` is too slow for a sweep, put an index over the
  same rows, and test that the two agree. Never a second table.
- **An instruction is a list of `Write`s** (`Anamorph.Isa.Writes`), all values
  from the state before. `together` orders them and adds temporaries.
  `stmtB` (`core/Disasm/Decompile/Bridge.hs`) makes the decompiler's
  statements. Loads and stores are writes; calls, jumps and `Todo` have no
  shape there yet: keep them small and apart, after the writes.
- **Flags and bits come from `Anamorph.Isa.Build`**. A builder that is missing
  gets a name, one place and its meaning in a comment. `exactAddB` and its
  like hold for operands up to 32 bits only.
- **Plain Haskell** in `Insn`, the table and the lifter: total, first order, no
  GADTs, no `error`.
- **Names as in the manual**, so that an official model can be compared.

`formal/hs` is generated: never edit it. Do not change `toBlocks` in
`Decompile/CFG.hs`, which `Anamorph.Isa.Cut` is to replace. x86 is no table
and keeps its own decoder and lifter.

## Tests

**The decoder** against another disassembler, text and length: the corpus
compiled at each level, the C library, random words. `a32_check.py` is the one
to copy: it counts apart what only one side decodes. Where there are 65536
encodings or fewer, take them all.

**The lifter** against the CPU: `isa/armv7a/test/CpuA32.hs` and its oracle, a
program under qemu that reads a state and an instruction, runs it and prints
the state after. QuickCheck lifts the same and compares.

- Make random words from the rows, not from all words, and aim the addresses.
- Force one register to be source and destination, and the base of a load.
- Named cases at the edges: 0, the sign bit, the largest, counts past the
  width, division by 0, NaNs, infinities, both zeros.
- What cannot be judged is counted, and passes. `tabulate` the outcomes, read
  them, and fail if fewer than a fixed share were compared. In Hexagon's
  random test even an oracle that died is only skipped. `NOT RUN` passes too.

**What the listing tells** (`test/Told.hs`), for every CPU in the registry: two
words one bit apart with different listings must lift differently. A pair that
is rightly the same has a line in `excused`, with the reason. Read each new one
before it goes there: of the first runs, most were hints, and the others were
bugs that no other test had found.

**Shapes**, without a CPU: what each jump, call and return lifts to
(`propJumps` in `CpuA32.hs`), and each form of jump table, from real code.

**The round trip** (`roundtrip/run.py`): the corpus compiled, decompiled,
compiled again and compared. A class there says the compilers, flags, emulator
and linking. Mind:

- `helpers`: the compiler's library must be linked before the harness.
- `image_from_data` where the linker puts constants before the code.
- `blank` must be no instruction.
- `run_irq` with `-one-insn-per-tb`, or a signal comes only between blocks.
- `patch_entries` in `harness.c` writes a jump of the CPU over each original
  function. What has no case of its own must not get x86's.
- 64-bit results are only seen through variables: `PROTO` takes 8, 16 and 32.

**Assembly and `replace`**: `run.py --assembly`, then `replace.py`. `asInsn`
refuses (`Left`) what reads its own address. `asPassed` says whether C passes
the arguments where the function takes them: cases in `test/Passing.hs`.
`inSlots` aligns an argument to its own size, which is wrong for i386.
`bdJump` has its property there too. Read how many were refused: they pass.

**Random programs**: `random_c.py`, then `run.py` on them, `--pointers` too.

## The flake

Toolchains come from nixpkgs, pinned by the flake. What it does not have is a
fixed download by hash in `isa/NAME/nix/` (`hexagon-sysroot.nix`). Use clang
without nixpkgs' wrapper, which adds flags for the host, in a script with a
plain name (`arm-clang`, `hexagon-clang`). A new file must be known to git
before the flake sees it.

## Where to wire it in

The places that list the architectures:

- `anamorph.cabal`: the library; the main library's and `props`'s
  `build-depends`; `props`'s `hs-source-dirs` and `other-modules`. A library
  that uses the proofs' shapes depends on `formal`.
- `src/Disasm/Registry.hs`: an import and an entry. The laws of `test/Regs.hs`
  then run on it.
- `test/Props.hs`: the CPU test, in `main`. `test/Passing.hs`: its cases.
- `roundtrip/run.py`: a class and `ARCHS`. `harness.c`: the jump.
  `roundtrip/corpus/NAME/`: programs only for it.
  `roundtrip/functions.py`: `CPUS`, if unicorn has the CPU.
- `flake.nix`: `testTools` and a check.
- `tools/fast.sh` and `tools/gate.sh`: decoder, lifter, round trip, assembly,
  replace, random programs, the `random-ptr` loop, the `structure` step.
- `README.md` (what is covered and what is not), `docs/usage.md` (two places),
  `docs/development.md`, `docs/structure.md`, `CHANGELOG.md`.

## The order of work

Each step ends with its check. Do not start the next without it.

1. **Toolchain.** Every program of the corpus builds and its reference runs,
   with both compilers at each level. No Haskell is needed for this.
2. **Decoder.** The comparison has no difference that is not explained.
3. **Register model and lifter**, integers first. The laws of `test/Regs.hs`
   and the test against the CPU pass, and enough was compared.
4. **Calls, returns, tables.** The shape tests pass, and the functions found
   in a program are those of its symbol table.
5. **Round trip** at `O0`, then `O1`, `Os`, `O2`: `ok N (of N)`.
6. **Assembly and `replace`**: no difference, and the refusals read.
7. **Random programs.** Each failure becomes a small test.
8. **Floats**, the same steps again.
9. **Flake check, gate, README**, and a row in `bugs/anamorph.md` for each bug.

Then a real image. It finds what no corpus has: where functions begin, and
what crosses a call.

## What went wrong before

From `bugs/anamorph.md`. Of the 67 bugs of the lifters and decoders, the round
trip found 19, the CPU 18, random programs 14. None of the three is enough.

| Bug | Example | Test that catches it |
|---|---|---|
| Upper half of a narrow write | x86 `xchg r32,r32` did not clear it | CPU test |
| Sign or zero extension | Hexagon's halves, `cmpb.eq` against `cmph.eq` | CPU test |
| A value read after it was overwritten | flags of `add`; `ldrd` and its own base; the old carry | CPU test with equal registers; round trip |
| Undefined encodings decoded | Thumb-2 `MLA`, `SSAT`, bit fields | CPU test, random words |
| Edge with no value in the IR | `sdiv` by 0, NaNs, rounding an infinity | named cases |
| Flags with no value | conditions after a logical operation, `adc` | CPU test, random programs |
| `Todo` that reads a name no register has | `r1!` of a write-back | the laws, by names |
| Length of a jump table | read on into the next table, or cut at a case before the jump | random programs |
| Form of a jump table not known | each compiler, each level has its own | round trip |
| Bytes of one instruction read as another | a word inside a packet; data read as an `IT` | round trip, random programs |
| Order of accesses in one instruction | a store and a load of it in a packet | CPU test with equal addresses |
| Read by the decoder, not used by the lifter | x86 `fs:`, `ret n`; Thumb-2 `cpsie if`; C28x `LRETE` | `test/Told.hs` |
| The test itself | helpers after the harness; constants not in the image; an address past the data | reading what was analysed |

## Several at a time

The rule is one build or gate at a time (`MERGE.md`): memory is the limit. More
is an exception to it, for a machine with memory for all of them. Each
architecture then has a tree of its own (`git worktree`).

- First land what they share, once: the lists above, the harness, the core.
  Then each branch changes little outside `isa/NAME`.
- A build takes up to 2500 MB and 1 GB of swap (`tools/safe.sh`). Count a cap
  for each tree and leave room for the rest. With 8 cores and 16 GB that is
  three trees at most, and two if an editor or a browser is open.
- Give each its own `--out` (the default is one directory in `/tmp`) and
  `--jobs 2`.
- Give each its own `XDG_CACHE_HOME`. An entry of the analysis cache
  (`~/.cache/anamorph`) is for one build of anamorph: two that share it stay
  right, but write over each other's.
- Tests have time limits. A timeout on a busy machine is not yet a bug: run it
  alone before looking for one.
- The gate, and anything measured, runs alone.
- Within one architecture, toolchain and decoder share nothing. The lifter
  needs only the type in `Insn.hs`: settle that first.
