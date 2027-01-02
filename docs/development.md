# Developing Anamorph

How the source is laid out, how C is made from machine code, and how it is
tested. What "correct" means for each layer is in `docs/structure.md`; how
work is planned, merged and how bugs are handled is in `plans/`, `MERGE.md`
and `BUGS.md`; the bugs found so far, anamorph's and the tools', are in
`bugs/`.

## Why it exists

It started with the firmware of a solar inverter: an STM32F103 (ARM
Thumb-2) on the display board, and a TI TMS320F28067 (**C28x** DSP) on the
power board. There was no open disassembler for the C28x (capstone's
`TMS320C64X` is the unrelated C6000 VLIW family), so this project began as
one, and grew into a decompiler. Table-driven, so it is *lookup*
against the real TI SPRU430 encodings — no tool required, just a correct table.

## Building

```sh
./build.sh                       # library, executable and tests, under a memory cap
./build.sh fast                  # the check before each commit (MERGE.md, "Gates")
./build.sh scope                 # the import rules below
nix develop                      # the test tools: cross compilers, qemu, unicorn
```

Builds and tests run under a cgroup memory cap (`tools/safe.sh`; caps in
`build.sh`). Never run two builds or gates at once.

## Layout

One cabal package; each library has its own source directory:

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
isa/x86/     library isa-x86:    Disasm.ISA.X86_64.*  (decoder, lifter)
isa/thumb2/  library isa-thumb2: Disasm.ISA.Thumb2.*  (decoder, lifter, STM32F1 map)
isa/c28x/    library isa-c28x:   Disasm.ISA.C28x.*    (table-driven decoder, lifter, F2806x map)
isa/armv7a/  library isa-armv7a: Disasm.ISA.ARMv7A.*  (A32 decoder; its lifter is Thumb-2's)
isa/hexagon/ library isa-hexagon: Disasm.ISA.Hexagon.* (table-driven decoder of packets, lifter)
formal/      the proofs (Agda) and library formal: hs/, the Haskell agda2hs writes from them,
             which the decompiler runs (below, "The proofs")
src/         main library: Disasm.Registry, the one list of known ISAs, and the notes' file
app/         the anamorph executable
```

Adding a CPU = implement one `Isa` value (name, address unit, endianness,
`decode`, `format`, and optionally `isaSem` for decompiler support) and add
it to `Disasm.Registry.registry`. A CPU whose instructions run in packets
(Hexagon) also gives `isaPacket`: the decompiler then decodes and lifts a
packet as one instruction (`unitAt`), the listing still a word at a time. Nothing else enumerates architectures:
the decompiler takes everything CPU-specific from `isaSem`: a `Semantics`
built by `mkSemantics` from the instruction lifter and the `RegModel`
(register overlap, mode registers, calling convention, stack, chip address
map). `mkSemantics` also applies the rules the core relies on to every
lifted instruction (each memory operand read once). Four plugins exist:
x86-64, C28x, ARM Thumb-2 and Hexagon.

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
  conditions (which may call functions, in order). `Disasm.Decompile`: the
  pipeline and the C emitter. None of these know any CPU.
- `Disasm.Decompile.Place`: whether a function can be replaced by C, and
  where. `Disasm.Checksum`: the checksums an image keeps.
- `Disasm.Notes`: what a person noted. Types and structs go into the
  printer; names are given last, by `Disasm.Decompile.Rename`, on the
  finished text. `Disasm.Notes.File` is the TOML, `Disasm.Notes.Edit` the
  changes.

## Pipeline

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
   - guard clauses: where a branch leaves the function, what follows is not
     in an else; a `case` returns itself where the code after the switch only
     returns;
   - code that one jump goes to, and that leaves the function, stands where
     the jump is;
   - `return f(...)`, `return e;`; a branch whose sides only set 1 or 0 is a
     value, `return a && b;` (`Flow.Control`, proved).

   What comes out is checked against the blocks (`C.Check`, proved); a tree
   that fails is printed as its blocks.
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
      reach the width prints as `fw_shl`/`fw_shr`/`fw_sar`, ARM's division
      (0 by 0) as `fw_udiv`/`fw_sdiv`. The output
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

## Tests

```sh
./build.sh props                 # all properties
./build.sh props CPU 300         # one, with a case count
./build.sh roundtrip --out DIR --jobs 4
./build.sh roundtrip-c28x --jobs 4      # with $C2000_CGT, see below
./build.sh roundtrip-c28x --jobs 4 --ffc   # the division helpers called as TI's older ABI does (FFC)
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
  `A32 lifter matches the CPU`: the same in the ARM instruction set, on
  qemu's Cortex-A15 (`isa/armv7a/test/`), after named cases of what only
  A32 has; what jumps (interworking among it) by the statements it lifts to.
  `Hexagon lifter matches the CPU`: random packets (new values, extenders,
  duplexes, two jumps) under qemu-hexagon (`test/cpu/oracle_hexagon.c`),
  after the cases the plan names (both arms of a predicate, the ends of
  hardware loops, ...). The oracle is built by the dev shell's
  `hexagon-clang`: nixpkgs' clang and lld with Qualcomm's musl sysroot for
  Hexagon (`isa/hexagon/nix/hexagon-sysroot.nix`).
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
- A32 decoder (`isa/armv7a/tools/a32_check.py`): the listing of `anamorph disasm
  ARMv7A` against llvm-objdump's, as text, at every address: the corpus
  compiled for A32 by gcc and clang at four levels, the ARM-state objects
  of the C library and libgcc (`--lib`), and random words (`--random N`).
  Words the decoder calls UNPREDICTABLE (llvm decodes many of them) and
  VFP/Advanced SIMD (not decoded yet) are counted apart.
- `image reads only itself`: loading an image, for addresses anywhere.
- `function graphs are closed`: every jump goes to a block of the function,
  for any lifted code (gaps, overlaps, targets that were not lifted).
- Round trip (`roundtrip/`): 60 C programs x gcc/clang x O0/O1/O2/Os,
  decompiled and recompiled; results and globals compared. On x86-64, and
  with `--arch arm` on a Cortex-M3 under qemu, with `--arch a32` in
  the ARM instruction set on a Cortex-A15 under qemu, and with `--arch
  hexagon` by clang, static against musl, under qemu-hexagon (the decompiled
  C built with `-mllvm -disable-hexagon-hwloops`: plan 0.10, "Bugs found").
  One program shares its
  variables with an interrupt handler, called from a timer. Each CPU has a
  program with a context switch, which must come out as assembly;
  `--assembly` prints every function so. `--no-object-bounds` drops the
  premise that a pointer into a frame stays in its object (formal/TRUSTED.md):
  every frame whose address escapes is on the shared stack as the proved
  pass keeps it, callee-saved registers mirrored in `reg_<r>` globals.
- Random programs (`roundtrip/random_c.py --out DIR --seed N --count N`):
  C without undefined behaviour, for any size of `int`, to give to either
  round trip (`./build.sh roundtrip --out DIR2 DIR/*.c`).
- The functions of any ARM image (`roundtrip/functions.py IMAGE --base ADDR
  --dec DIR`): each one runs in an emulator beside its C compiled again, from
  the same random registers and memory; results, memory and the accesses to
  devices are compared. Needs Python's `unicorn` (`nix develop` has it).
  For x86-64, `--arch x86 --programs DIR2/*.O2` does it with what the round
  trip left.
  For the C28x, which no emulator runs, `roundtrip/functions_c28x.py` does it
  with the lifted instructions (`anamorph lifted` prints them as C to run).
  There a callee that runs on (it waits for memory nobody here changes)
  counts as having returned, in both alike.
- C28x round trip (`roundtrip/run_c28x.py`): the same programs compiled by
  TI's `cl2000` at its four lowest levels. There is no C28x to run them on,
  so the decompiled C runs on the host, on an array that is the C28x's
  memory, and is compared with the source, compiled for a 16-bit `int`.
  `cl2000` must also accept the decompiled C.
- Replacing (`roundtrip/replace.py`): in every program of the round trips
  each function is replaced in turn (`anamorph replace`) and the program
  runs (natively, under qemu, or on the host for the C28x) and must do what
  it did. A refusal passes; C that does not build fails.
- Time (`roundtrip/time.py --arch x86|arm DIR/*`, on what `run.py --out DIR`
  left): both programs run again under qemu with a plugin that counts the
  instructions each address runs (`roundtrip/count.c`); each function's
  count in the decompiled program over the original's, the worst first. A
  count of instructions, not cycles.
- Time on the C28x (`isa/c28x/tools/time_c28x.py --new NEW DIR/*`, on what
  `run_c28x.py --out DIR` and `replace.py --arch c28x --out NEW DIR/*`
  left): the lifted code of the original image and of the image with its
  functions put back, run by `functions_c28x.py` from the same inputs, each
  instruction counted with the cycles SPRU430 gives it
  (`isa/c28x/tools/c28x_cycles.json`); each function's own cycles in the new
  image over the original's, as `time.py` prints them. And the accesses to
  devices: the same in number and order, and the instructions and cycles
  between two that come one after the other, in both.

Round trips at the last count:

- **x86-64**: 63 programs × gcc/clang × -O0/-O1/-O2/-Os (504/504), three of
  them with floats and doubles (SSE).
- **ARM Thumb-2**: the same but the three with floats, on an emulated
  Cortex-M3, which has none (480/480); also used on real firmware.
- **ARMv7-A** (A32): the same but one in assembly (472/472).
- **Hexagon**: 62 programs by clang at four levels under qemu-hexagon
  (248/248), with floats and doubles.
- **TI C28x**: 62 programs compiled by TI's compiler at four levels, two of
  them with floats for its FPU, checked against the source (248/248); also
  used on real firmware.

The C28x round trip needs TI's C2000 compiler. It is unfree (TI's licence)
and not part of this repository: the flake fetches it from TI, for this test
only (`nix build .#c2000-cgt`, then `C2000_CGT=result ./build.sh
roundtrip-c28x`). In `nix develop`, set `NIX_HARDENING_ENABLE=` for it: the
shell's wrapped clang adds `-fzero-call-used-regs`, which the MSP430 target
its reference build uses refuses (the flake check uses the unwrapped one).

The ARM tests need `arm-none-eabi-gcc` (with newlib) and `qemu-arm`, which
`nix develop` has; without them the property says it was not run.

## Reproducing the C28x table

The opcode table is generated, not hand-written (`isa/c28x/tools/`):

```sh
# from TI SPRU430F plain text (pdftotext -layout spru430f.pdf spru430f.txt):
python3 -I isa/c28x/tools/extract_c28x.py  spru430f.txt > simple.json   # single-syntax
python3 -I isa/c28x/tools/extract_tables.py spru430f.txt > tables.json  # multi-syntax
# combine, then:
python3 -I isa/c28x/tools/gen_tables.py isa/c28x/tools/c28x_encodings.json > isa/c28x/Disasm/ISA/C28x/Tables.hs
```

The cycles of each instruction (`isa/c28x/tools/c28x_cycles.json`, a line
for every entry of the encodings) come from the same manual and, for the
FPU, from SPRUEO2C (`pdftotext -layout sprueo2c.pdf sprueo2c.txt`):

```sh
python3 -I isa/c28x/tools/extract_c28x_cycles.py spru430f.txt sprueo2c.txt \
    isa/c28x/tools/c28x_encodings.json > isa/c28x/tools/c28x_cycles.json
```

`isa/c28x/tools/c28x_encodings.json` is the combined, checked-in result (so the PDF is
not needed to rebuild). It also carries hand fixes for extractor mistakes
(see `CHANGELOG.md`, plan 0.1) — re-extracting from the PDF would reintroduce
them, so diff against the checked-in JSON if you ever do.
`isa/c28x/tools/branch_check.py` and `isa/c28x/tools/endian_test.py` validate a listing.

## Reproducing the Hexagon table

Also generated, from LLVM's description of the instruction set (its
encodings are those of Qualcomm's manual): `llvm-tblgen` turns LLVM
21.1.8's `Hexagon.td` into JSON, `isa/hexagon/tools/gen_hexagon_tables.py` that into
`isa/hexagon/Disasm/ISA/Hexagon/Op.hs` and `Tables.hs` (the script says how,
and what it keeps). The decoder is checked against `llvm-objdump` by
`isa/hexagon/tools/hexagon_check.py`: the corpus compiled by clang `--target=hexagon` at
-O0..-O3 (objects; nothing is linked), and random packets (`./build.sh fast`
runs a sample of both, and the property `Hexagon decoder`). LLVM's own
disassembler drops the extender of a compare with -1 and jump (it adds the
-1 after it decodes the target, so it looks one operand too far); this one
applies it, and the script counts those apart.

## The proofs

`formal/` holds the decompiler's passes from the IR to the C, written in
Agda and proved; agda2hs writes them as Haskell (`formal/hs`, committed),
and that is what runs. `formal/check.sh` checks every proof and compiles the
Haskell; run it after a change there and commit `formal/hs` with it.

- **Proved:** the simplifier; the passes on a whole program, from the lifted
  functions to the last version (`Anamorph.Flow.Pipeline.FrameWhole`,
  `whole-mid`: the same events, the same memory); the structured C against
  the graph it came from (`Anamorph.C.Check`, run on every function); the
  expressions, assignments, stores and tests as printed
  (`Anamorph.C.PrintE`, `Anamorph.C.PrintS`), against a semantics of the C
  subset that clang and Cerberus were run against
  (`tools/cint-agrees.py`, `cstmt-agrees.py`, `cctl-agrees.py`).
- **Not proved:** that these three join into one theorem, from the lifted
  program to the printed C; calls as printed, any run that reaches a value
  the manual leaves unspecified, and some frames that use a frame pointer
  (plan 0.23); the lifters and decoders (plan 0.18); notes and `replace`
  (plan 0.22).
- **`formal/README.md`** says where the meaning, the code and the proofs
  are. **`formal/TRUSTED.md`** lists every premise and what tests it. A postulate
  or a pragma that turns a check off fails `check.sh`.
- **Checking cost.** Agda runs under a memory cap, and no module may take
  more than 60 s of its own. What makes one slow is mostly the application
  of a module with many arguments, which copies its definitions with all of
  them: use its theorems as functions, or give its premises as one value (a
  record generic in its fields' types, as `Pipeline/Frame.agda`'s
  `Prem1R`). `using` on a module's application copies only what is named.

## Known gaps

- Operand pretty-printing on the C28x: `loc16`/addressing modes and the full
  22-bit `MOVL` immediate print as raw `name=0xHEX` fields.
- Names for the remaining ARM flags at loop heads, call results folded into
  their single use, function names from the STM32 StdPeriph/CMSIS
  signatures.
