# Anamorph

A layered, typed decompiler, written in Haskell. It lifts machine code to a
width-typed intermediate representation, runs meaning-preserving passes over
it (each checked by property tests against an interpreter), and prints C.

- **x86-64**: decompiled C recompiles and behaves like the original for a
  corpus of 60 programs × gcc/clang × -O0/-O1/-O2/-Os (488/488), three of
  them with floats and doubles (SSE).
- **ARM Thumb-2** (ARMv7-M, Cortex-M3): the same on an emulated Cortex-M3,
  which has no floats (464/464), and used on real firmware.
- **TI C28x** (TMS320F28x DSPs): the same programs compiled by TI's compiler
  at four levels, and two more with floats for its FPU, checked against the
  source (244/244), and used on real firmware.

The design, and what "correct" means for each layer, is in
`docs/structure.md`. Work is planned in `plans/`.

## Why this exists

It started with the firmware of a solar inverter: an STM32F103 (ARM
Thumb-2) on the display board, and a TI TMS320F28067 (**C28x** DSP) on the
power board. There was no open disassembler for the C28x (capstone's
`TMS320C64X` is the unrelated C6000 VLIW family), so this project began as
one, and grew into a decompiler. Table-driven, so it is *lookup*
against the real TI SPRU430 encodings — no tool required, just a correct table.

## Layout

One cabal package, five libraries; each has its own source directory:

```
core/        library core: CPU-agnostic
  Disasm.Core          types: Image, Instruction, Operand, Isa, Semantics
  Disasm.Image         load a raw .bin (byte- or word-addressed)
  Disasm.Chip          a chip's devices and registers: their names in the C, and its declarations
  Disasm.Sweep         linear sweep with resync-on-unknown
  Disasm.IR.Typed      the width-typed IR (GADT Expr w, typed registers)
  Disasm.IR.Typed.Eval its reference semantics
  Disasm.IR.Lower      lowering to the 64-bit-pattern IR the C printer reads
  Disasm.IR, IR.Eval   that IR and its interpreter
  Disasm.Decompile.*   whole-image analysis, CFG, data flow, structuring, C printer
isa-x86/     library isa-x86:    Disasm.ISA.X86_64.*  (decoder, lifter)
isa-thumb2/  library isa-thumb2: Disasm.ISA.Thumb2.*  (decoder, lifter, STM32F1 map)
isa-c28x/    library isa-c28x:   Disasm.ISA.C28x.*    (table-driven decoder, lifter, F2806x map)
src/         main library: Disasm.Registry, the one list of known ISAs, and the notes' file
app/         the anamorph executable
```

Adding a CPU = implement one `Isa` value (name, address unit, endianness,
`decode`, `format`, and optionally `isaSem` for decompiler support) and add
it to `Disasm.Registry.registry`. Nothing else enumerates architectures:
the decompiler takes everything CPU-specific from `isaSem`: a `Semantics`
built by `mkSemantics` from the instruction lifter and the `RegModel`
(register overlap, mode registers, calling convention, stack, chip address
map). `mkSemantics` also applies the rules the core relies on to every
lifted instruction (each memory operand read once). Three plugins exist:
x86-64, C28x and ARM Thumb-2.

### Imports

Where a name on a line comes from is readable from that line and the
module header: every unqualified import lists the names it brings in, a
qualified import has an alias, nothing is re-exported, and there is no
`hiding`. Import lists are sorted (`tools/fmt-imports.py` writes them).
GHC enforces the lists and unused imports (`-Werror`), `./build.sh scope`
the rest.

### Key choice: resync, don't guess

The C28x is word-addressed (1 address = one 16-bit word) and instructions are
1 or 2 words. If a length is guessed wrong, every instruction after it
desynchronises. So the decoder **never guesses**: an opcode not yet confirmed
in the table decodes to a one-word `.word 0xXXXX ; ???` placeholder, and the
sweep steps forward exactly one word. Bad alignment then shows up as an
obvious run of `???` lines instead of plausible-looking garbage.

## Build & run

```sh
./build.sh                     # cabal build under a memory cap (tools/safe.sh)
cabal run -v0 anamorph -- disasm C28x <image.bin> [--base 0xHEX] [--start 0xHEX]
```

Addresses are in the ISA's units (words for C28x).

## Reproducing the C28x table

The opcode table is generated, not hand-written (`tools/`):

```sh
# from TI SPRU430F plain text (pdftotext -layout spru430f.pdf spru430f.txt):
python3 -I tools/extract_c28x.py  spru430f.txt > simple.json   # single-syntax
python3 -I tools/extract_tables.py spru430f.txt > tables.json  # multi-syntax
# combine, then:
python3 -I tools/gen_tables.py tools/c28x_encodings.json > isa-c28x/Disasm/ISA/C28x/Tables.hs
```

`tools/c28x_encodings.json` is the combined, checked-in result (so the PDF is
not needed to rebuild). It also carries hand fixes for extractor mistakes
(see Status) — re-extracting from the PDF would reintroduce them, so diff
against the checked-in JSON if you ever do. `tools/branch_check.py` and `tools/endian_test.py`
validate a listing.

## Status

- [x] Core framework, image loader, registry, sweep — building, running.
- [x] C28x opcode table: 428 encodings generated from TI SPRU430F,
      and `RPT || PREAD` as one (a row of two words, before plain `RPT`).
      Extraction errors fixed and re-verified against the manual (2026-12-14):
      Objmode-0 (C27x) alternates had been merged in as extra words
      (`MOV ACC,loc16<<#0`, `SUB ACC,loc16<<#0`, `MOV/MOVH loc16,ACC<<2..8`),
      two syntaxes were truncated to their first word (`MOV`/`SUB
      ACC,loc16<<#1..15`), DMAC/IMACL/QMACL lost their second word, and
      `POP XARn` rows were labelled just `XARn`. Each caused a decode
      desync; ~650 instructions in the listing changed. Branch check still
      602/602.
- [x] Endianness locked: **big-endian** 16-bit words (≥12-fixed-bit opcode
      match 21% BE vs 1.4% LE; 15× gap).
- [x] **Decodes a real F28067 image.** 94.8% coverage over non-blank
      words; **602/602 16-bit branch targets land on instruction boundaries**
      → decode + endianness proven self-consistent.
- [ ] Operand pretty-printing: resolve `loc16`/addressing modes and the full
      22-bit `MOVL` immediate (currently raw `name=0xHEX` fields).
- [x] **ARM Thumb-2 plugin** (`Disasm.ISA.Thumb2`, ARMv7-M / Cortex-M3,
      the STM32F103 COM board). Hand-written from the ARMv7-M decode tables;
      IT blocks are found by looking back from the instruction (so
      per-address decoding works, as the decompiler needs). Output uses
      capstone's syntax and is checked against the capstone listings with
      `tools/arm_check.py`: **99.984%** (SK114.03) and **99.98%** (SK114.01,
      an image not used while developing) exact text match over ~80k
      instructions each. Every remaining difference is explained: capstone
      ran without M-class mode, so it misses real `mrs`/`msr` (we decode
      them); a handful of coprocessor/VFP/DSP/ARMv8-M encodings, all in
      data and UNDEFINED on a Cortex-M3.

      cabal run -v0 anamorph -- disasm Thumb2 <image.bin> --base 0x08005000 --start <addr>

      (The parity check runs both tools at base 0x08000000; text is
      base-independent except branch targets, which shift together.)
      PC-relative literal loads are annotated with the loaded value
      (`; =0x40004c00`) and passed to the semantics as a constant.

## Decompiler

`anamorph decompile` turns functions into C. Several functions at once
share one whole-image analysis, so that is much faster than one per run:

```sh
cabal run -v0 anamorph -- decompile C28x   <image.bin> --base 0x3d8000   --func <addr>
cabal run -v0 anamorph -- decompile Thumb2 <image.bin> --base 0x08005000 --func <addr> [--func ...] [--out DIR]
tools/decompile_survey.sh C28x   <image.bin> 0x3d8000   <listing.asm> [outdir]
tools/decompile_survey.sh Thumb2 <image.bin> 0x08005000 <listing.asm> [outdir]
```

The survey decompiles every direct call target found in a listing (from
`anamorph disasm`) in a few seconds and counts what is left (TODO holes,
gotos, loops).

### Notes: names, types, structs, comments

What only a person knows is kept in a file next to the image, not in edited
C. The output is made again from both, so a better decompiler loses nothing:

```sh
anamorph init fw.anamorph.toml C28x fw.bin --base 0x3d8000
anamorph copy 0x3f2000 0x8000 0x400            # code the program copies to RAM and runs there
anamorph name sub_3e1234 read_channel          # a function, as it prints
anamorph name read_channel:AL index            # its parameter or local
anamorph name g_9000 channels g_9100 count     # globals; any number of pairs at once
anamorph struct channel 0x20 2:u16:gain 3:i16:offset   # size, offset:type:name ...
anamorph type channels 'struct channel[8]'     # or u8 u16 u32 i8 i16 i32, u8[256] ...
anamorph type read_channel:XAR4 'struct channel *'   # what a pointer points at
anamorph comment read_channel "one channel's settings"
anamorph show read_channel                     # its C, with the notes
anamorph show --out c                          # every function, to c/0xADDR.c and c/image.h
anamorph file motor/pid read_channel count     # the module a function, global or struct belongs to
anamorph show motor/pid                        # that module
anamorph todo                                  # how much has no name, file, type or comment yet
anamorph todo name function motor/pid          # which of it, the most used first
anamorph skip sub_3e1300                       # ... but not this: it is to stay as it is
anamorph orphans                               # entries the image has nothing for
```

```c
/* one channel's settings */
uint32_t read_channel(uint16_t index)
{
    return channels[index].gain;
}
```

A pointer's type holds for everything the pointer is handed to and comes
from: the parameter of one function gives its callers and callees, and the
variables in between, the same struct.

`show --out` writes a `.c` and a `.h` for each module, with the functions in
the order of their addresses, and one file for each function that is in none.
A global or a struct that nobody placed goes to the only module that uses it,
or else to `image.h`. The tool never guesses a module: compilers and linkers
put functions where they like, so their order in the image says nothing.

The file (TOML) is sorted, so it works well under git. An entry is keyed by
what does not change: an entry address, a global's address, the register or
stack slot of a variable. A name that is already used in the same scope, a
C keyword or a register is refused; if a later version of the decompiler
makes one clash, the old name is printed and the clash reported.
`anamorph decompile ... --notes FILE` uses the notes too.

These commands keep the analysis of the whole image, which takes some
seconds, in the user's cache directory (`~/.cache/anamorph`), for this image
and this build of the tool. It can be deleted at any time.

The tool rewrites the file after a change, and TOML comments in it are
lost: use `comment`. A key it does not know is an error, and so is a struct
or a type C cannot have, however it got into the file.

### Modules

- `Disasm.IR.Typed`: the width-typed IR the lifters produce and every pass
  works on. Every expression has its width in its type; registers carry
  their widths. It is lowered to `Disasm.IR` only for the printer and the
  interpreter.
- `Disasm.IR`: CPU-agnostic IR (`Expr`, `Stmt`, memory sizes in bits) and
  `RegModel`, everything the decompiler knows about a CPU: register
  overlap and halves (ACC = AH:AL), mode registers, argument/return/
  caller-save registers, stack pointer and direction, link register,
  registers whose writes are effects (interrupt masks), code-pointer
  constants, and the chip's address map (`rmMemSym`/`rmPtrSym`).
- Per plugin: `Disasm.ISA.<cpu>.Sem` (lifter + `RegModel`, exported as the
  `Semantics` in `isaSem`) and a chip table (`Disasm.ISA.C28x.F2806x`,
  `Disasm.ISA.Thumb2.STM32F1`).
- `Disasm.Decompile.Program`: whole-image facts. `CFG`: lifting and basic
  blocks. `Flow`: frame, propagation, liveness, folding. `Storage`: which
  parts of a register hold values of their own. `Cases`: a switch from a
  tree of comparisons. `Layout`: the order of the blocks. `Structure`:
  loops/if/switch and sugar; `RunC` is its interpreter, `Cond` its
  conditions (which may call functions, in order). `Disasm.Decompile`: the pipeline and the C
  emitter. None of these know any CPU.
- `Disasm.Notes`: what a person noted. Types and structs go into the
  printer; names are given last, by `Disasm.Decompile.Rename`, on the
  finished text. `Disasm.Notes.File` is the TOML, `Disasm.Notes.Edit` the
  changes.

### Pipeline

Everything is exact or marked: a function with an instruction that is not
modelled, or that changes stacks, is printed as assembly in C (its C beside
it, in `#if 0`), and where that cannot be done it keeps a `/* TODO */`;
unknown values stay visible, shapes not proven stay `goto`.

1. **Whole image** (`Program`): a sweep at every aligned address collects
   direct call sites and code-pointer constants: these are the functions.
   - *Parameters* (callee side): argument registers live on entry, after
     the frame pass. Calls inside read their callee's parameters, iterated
     to a fixpoint over the call graph. Stack arguments too: incoming stack
     slots read before being written.
   - *Return values* (caller side): a return register counts when some
     caller reads it after the call, in one fixpoint with the parameters.
     No direct callers (interrupt
     handlers, callbacks) means unknown, and the last write stays visible.
2. **Lift + CFG** by recursive descent: only code something branches to is
   decoded. A jump to a known function is a tail call. A jump table
   (`tbb`/`tbh`) becomes a switch. Its length comes from the bounds check
   before it or before a jump to it, or else from the guard on every path into it; cases that
   guard excludes, and blocks nothing reaches, are dropped.
3. **Frame**: the stack pointer becomes entry-SP + constant at every
   point. Adjustments disappear; a callee-saved register's save on entry
   and restores before return are hidden when the slot is used for nothing
   else. If no pointer into the frame is ever formed, each slot used at one
   offset and width becomes a variable (`local_N`; `stk_N` for incoming
   arguments). A caller's stores into the callee's argument slots become
   call arguments.
4. **Propagation** (copy/constant): DP/SXM/PM dataflow over the whole CFG.
   A block whose predecessors all come earlier starts from the bindings
   they agree on, which lets a compare feed a chain of branches. Calls keep
   what the ABI says they preserve. Constant halves combine
   (AL = 8, AH = 1 give ACC = 0x10008). Memory reads are never duplicated
   or moved.
5. **Liveness + dead code**, global: only return registers (and
   unsaved callee-saved ones) are live at a return. Device-register reads
   are kept even when unused (reading can clear flags). Call results are
   shown where used (`r0 = f(...)`).
6. **Temporaries**: `r = e; ...; x = f(r)` becomes `x = f(e)` when r is used
   once and dead after, without moving any memory access past another.
   That turns `r0 = RCC->CR; r0 |= 1; RCC->CR = r0` into
   `RCC->CR = RCC->CR | 1`.
7. **Short-circuit**: a branch block that does nothing but test is merged
   into its only predecessor, giving `&&` / `||`.
8. **Switches from comparisons** (`Cases`): blocks that only test one value
   against constants (a compiler's binary search, with jump tables in it)
   become one `switch`. Which values reach each exit is computed, so the
   tree's shape does not matter. Jumps to a block that only jumps go where
   it goes.
9. **Structuring**:
   - the blocks are first put in an order that can be structured (`Layout`):
     code that stands before what enters it goes after it;
   - loops with `break` and `continue` (`do`/`while`/`for`, rotated loops entered at their
     test);
   - if/else, plus nested ifs folded to `&&`, also when a call or an
     assignment stands between the tests: `a && (r = f()) == 0`;
   - `switch` with `case`/`default`/`break`, ending at the join that leaves
     the fewest gotos;
   - jumps to a shared return become `return`; a jump to where control
     goes anyway (the end of an enclosing if, loop or switch arm) goes
     away, and so does a branch on a constant;
   - `return f(...)`.
10. **Pointers** (`Webs`, `Pointers`): a register that holds one pointer
    after another becomes a variable for each (`XAR4`, `XAR4_2`). What the
    functions printed together do with a pointer, through assignments,
    arguments, results and globals, gives what it points at: a value, an
    array (one width, indexed or stepped through), or a struct (its size from the step).
    An access that does not fit the layout stays one through a number. A struct is named for
    where it was seen (`struct s_ADDR_XAR4`), so functions that go into one
    C file must be printed by one command.
11. **Emit**:
    - the signature comes from step 1;
    - globals are named (`g_ADDR` in RAM) and peripheral registers get the
      vendor names (`RCC->CR`, `GpioDataRegs.GPBSET`);
    - a fixed address plus a whole number of elements prints as
      `arr_ADDR[i]`, and accesses with one stride as `rec_ADDR[i].fN`;
    - a variable mostly read as signed is declared signed;
    - known compiler idioms print as C: `x - (x/k)*k` as `x % k`, `RPT ||
      SUBCU(L)` as `/` and `%`, shift-and-add as `*`;
    - expressions keep the IR's meaning (every value a 64-bit pattern, see
      `Disasm.IR.Eval`). Each printed subexpression carries its C type and
      a bound on its value; an operator prints in its natural C type when
      that provably computes the same value, else one operand is widened
      (`uint32_t` when only the low 32 bits are kept, e.g. an assignment
      to a 32-bit variable, otherwise `uint64_t`). A shift whose count may
      reach the width prints as `shl64`/`shr64`/`sar64`. The output
      includes `include/fwdec.h`, which defines these, `sext_if`, and
      `fw_ret`: what a function returning several registers returns
      (x86-64 `rax:rdx`; but a 64-bit integer in two registers, as the
      C28x's `ACC:P`, is a `uint64_t`); callers unpack the ones they read.
      Checked by property P3 (random expressions compiled with UBSan);
    - with `--out DIR` the functions come with `DIR/image.h`: the devices
      they use, the CPU's instructions C has no word for (as CMSIS and TI
      name them), and all prototypes. Each `DIR/0xADDR.c` then compiles on
      its own with the CPU's compiler (`-I include` for `fwdec.h`). A
      register's name stands for its whole width; an access to part of it
      says so.

### Tests

```sh
./build.sh props                 # all properties
./build.sh props CPU 300         # one, with a case count
./build.sh roundtrip --out DIR --jobs 4
./build.sh roundtrip-c28x --jobs 4      # with $C2000_CGT, see below
```

- P1 `simplifyE keeps the value`, P2 `passes keep the meaning`: random
  expressions and programs run through the IR interpreter before and
  after.
- P3 `C printer matches the IR`: random expressions printed, compiled
  with clang `-fsanitize=undefined`, compared with the interpreter.
- `notes`: renaming can be undone and never joins two names; the file reads
  back as written.
- P4 `x86 lifter matches the CPU`: random instructions run natively
  (`test/cpu/oracle.c`) and lifted. `Thumb-2 lifter matches the CPU`: the
  same on qemu's Cortex-M3 (`test/cpu/oracle_arm.c`), with and without an IT.
- `lowering keeps the value`: random well-typed expressions, typed
  interpreter against the lowered expression in the 64-bit-pattern one.
- P6 `propagation stays small`: no exponential growth when values are
  substituted (an unrolled CRC once took the decompiler minutes).
- `register file`: per CPU, the register model only names declared
  registers, and lifters use them at their declared widths.
- `structured code`: random structured code before and after the goto
  rewrites. `from comparisons`: a switch takes the exit the comparisons
  took, for every value. `jump tables`, `signatures`, `propagation`: the bound of a
  Thumb-2 table, parameters and results, modes a call leaves fixed.
- `whole functions`, `whole C28x functions`, `whole x86 functions`: small functions in machine
  code, and what their C must and must not say.
- `function graphs are closed`: every jump goes to a block of the function,
  for any lifted code (gaps, overlaps, targets that were not lifted).
- Round trip (`roundtrip/`): 60 C programs x gcc/clang x O0/O1/O2/Os,
  decompiled and recompiled; results and globals compared. On x86-64, and
  with `--arch arm` on a Cortex-M3 under qemu. One program shares its
  variables with an interrupt handler, called from a timer. Each CPU has a
  program with a context switch, which must come out as assembly;
  `--assembly` prints every function so.
- Random programs (`roundtrip/random_c.py --out DIR --seed N --count N`):
  C without undefined behaviour, for any size of `int`, to give to either
  round trip (`./build.sh roundtrip --out DIR2 DIR/*.c`).
- The functions of any ARM image (`roundtrip/functions.py IMAGE --base ADDR
  --dec DIR`): each one runs in an emulator beside its C compiled again, from
  the same random registers and memory; results, memory and the accesses to
  devices are compared. Needs Python's `unicorn` (`nix develop` has it).
  For the C28x, which no emulator runs, `roundtrip/functions_c28x.py` does it
  with the lifted instructions (`anamorph lifted` prints them as C to run).
- C28x round trip (`roundtrip/run_c28x.py`): the same programs compiled by
  TI's `cl2000` at its four lowest levels. There is no C28x to run them on,
  so the decompiled C runs on the host, on an array that is the C28x's
  memory, and is compared with the source, compiled for a 16-bit `int`.
  `cl2000` must also accept the decompiled C.

The C28x round trip needs TI's C2000 compiler. It is unfree (TI's licence)
and not part of this repository: the flake fetches it from TI, for this test
only (`nix build .#c2000-cgt`, then `C2000_CGT=result ./build.sh
roundtrip-c28x`).

The ARM tests need `arm-none-eabi-gcc` (with newlib) and `qemu-arm`, which
`nix develop` has; without them the property says it was not run.

Builds and tests run under a cgroup memory cap (`tools/safe.sh`).

### History

- [x] Increments 1-3 (C28x): leaf functions; all AMODE=0 addressing modes,
      ALU/multiplier semantics with SXM; CFG, DP/SXM dataflow, loops,
      if/else, calls with arguments.
- [x] ARM (Thumb-2) as a pure plugin, no ARM code in the decompiler.
- [x] Readability pass (2026-12-14): steps 1, 3, 5-8 above, chip address
      maps, switch tables, the RPT division idiom, the C28x instruction
      tail. Survey totals before → after:

      | | TODO | gotos | lines | loops |
      |---|---|---|---|---|
      | C28x (364 functions) | 88 → 17 | 1411 → 660 | 24466 → 20880 | 166 → 158 |
      | ARM (521 functions) | 6 → 0 | 1255 → 820 | 36707 → 27080 | 129 → 67 |

      Fewer "loops" is correct: the old count included phantom loops (jumps
      back to a shared return or tail block, and switch-table bytes decoded
      as code).
- [ ] Next ideas: names for the remaining ARM flags at loop heads (12
      lines), call results folded into their single use, function names
      from the STM32 StdPeriph/CMSIS signatures.

## License

Copyright (C) 2026 Jonas Claeson.

Anamorph is free software: you can redistribute it and/or modify it under
the terms of the GNU Affero General Public License as published by the Free
Software Foundation, either version 3 of the License, or (at your option) any
later version. See `LICENSE`. Every source file carries the SPDX identifier
`AGPL-3.0-or-later`.

The C28x encoding table (`tools/c28x_encodings.json`, and the code generated
from it) and the peripheral register names are facts transcribed from TI's
and ST's public manuals (SPRU430, the F2806x and STM32F1 reference manuals).
