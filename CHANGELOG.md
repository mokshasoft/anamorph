# Changelog

One entry for each plan merged into `main`, newest first, and for fixes merged
before their plan. Each plan's file in
`plans/` says in full what it did and what it left.

## Silent errors, found while reading for plan 0.27

- x86-64: `fs:` and `gs:` count in an address. `mov rax, fs:0x28` was printed
  as a read of address 0x28.
- Also dropped in silence, and not any more: the bytes `ret n` takes off the
  stack (x86-64), one of the two masks of `cpsie if` and `cpsid if`
  (Thumb-2), and the interrupts `LRETE` lets in again (C28x). A32 no longer
  decodes a load of a byte or a halfword into the pc. A test looks for the
  class on every architecture.
- Thumb-2: `mrs r0, ipsr` reads the number of the exception that runs, where
  it gave 0, and `msr apsr_nzcvq` sets the flags. The other system registers
  C has no name for are marked as not lifted.
- A function called by name with its result unused, and through a pointer
  with it used, no longer loses the result.
- A function that only a pointer reaches is found where its address is made
  by two instructions, or stored without a register.
- A register read by an accessor is printed by it where a pointer is read
  through it too.

## Plan 0.11: what use showed

- Calls through a pointer: arguments on the stack are in C's order, each of
  its own width, and results that only such a call takes are not lost.
- `anamorph replace` works for A32 and Hexagon too. It takes functions that
  call a C28x helper by FFC, and (ARM, C28x) functions whose callers keep a
  caller-save register across the call.
- Random programs that call through pointers, on every target: they found
  jump tables that ended in the wrong place, Hexagon packets that store
  twice to one address, and two silent bugs of the C28x. An unknown jump is
  marked, where it was printed as a tail call.
- A function with several results that may be called through a pointer too is
  printed as assembly: C calls the two in different ways.
- ARM's division by 0 gives 0 in the C, as the CPU does.
- A parameter's register used again for another value is a variable of its
  own. `(x << 25) >> 24` is `(x << 1) & 0xff` (proved).
- Function by function against an emulator on x86-64 as well.

## Plan 0.17: what labelling a whole firmware showed

- Commands about a whole image take seconds (`todo`: 50 s before, 3 s now):
  each function is kept as decompiled up to where the notes come in. What is
  decompiled is done on all cores.
- `anamorph lifted --out DIR`: in several files, only those that change
  written; the largest compile of a whole image takes 0.3 GB, not 2.5.
- `todo` has the variables of functions without a name too, last.
- `anamorph unclear`: what was looked at and not understood; `todo unclear`
  lists it.
- `type` and `orphans` say what a type covers: globals with notes of their
  own, and accesses that are no element or field of it.
- `docs/reversing.md`: from an unknown firmware to a new one that does the
  same.

## Plan 0.16: the passes from the IR to the C, proved

- The simplifier, every pass on the IR, the frame's rewrite and the check of
  the structured C are written in Agda (`formal/`), proved to keep a
  program's events and memory, and run as the Haskell agda2hs extracts.
- Expressions, assignments, stores and tests are printed by a proved
  printer; the C subset's semantics is checked against clang and Cerberus.
- A frame whose address escapes is on one shared stack in the C;
  `--no-object-bounds` drops the premise that a pointer stays in its object.
  Put back into an image (`replace`), a function has a frame of its own.
- Decompiling takes two to four and a half times the CPU time it did (plan
  0.23).
- What the proofs trust is `formal/TRUSTED.md`. Not proved: one theorem
  from the lifted program to the printed C (each part has its own), the
  printed calls, runs that reach an unspecified value, some frame-pointer
  frames (plan 0.23), the lifters (0.18).

## Plan 0.9 (2026-12-18): from the C back to an image

- `anamorph replace`: one function's C compiled and put back into the image,
  over the original or in free space with a jump to it; calls and globals
  go to their addresses in the image. Refused when C cannot say how the
  function is called or calls.
- `anamorph checksum`: the checksums an image keeps of itself, made right
  again by `replace`.
- `roundtrip/replace.py` (every function of every round-trip program
  replaced in turn) and `roundtrip/time.py` (instructions counted under qemu,
  the original's and the new).

## Plan 0.12 (2026-12-17): modules and a todo list

- `anamorph file NAME FILE`: a function, global or struct in a file of its
  own choosing; `anamorph show FILE` prints that module. Nothing is guessed
  from addresses.
- `anamorph todo` lists what still lacks a name, a file, a type or a
  comment, the most used first; `skip` takes something off it.
- `roundtrip/modules.py`: the functions of an image dealt out to random
  modules compile to the same machine code.

## Plan 0.11, first part (2026-12-17): what naming two real images showed

Tasks, interrupt handlers and code that is copied before it runs; functions
by name where their address is a number; two arguments of 16 bits on the
C28x; jump tables their bounds check jumps to; arrays of numbers in the
notes; the analysis kept between runs.

## Plan 0.8 (2026-12-17): types for pointers, assembly where C cannot say it

- What pointers point at, from the accesses of all the functions printed
  together: structs, arrays, floats, signs, the chip's devices.
- What C cannot say is printed as assembly; interrupt handlers as such.
- C28x: the FPU, the overflow counter and modes, ARP and the C2xLP
  instructions. x86-64: SSE for floats and doubles.
- Each function compiles alone. The functions of any image run beside their
  C; random C programs.

## Plan 0.7 (2026-12-16): a C28x round trip with TI's compiler

`roundtrip/run_c28x.py`: `cl2000` compiles the corpus, the decompiled C runs
on the host against the source. Conditions that call functions
(`a && (r = f()) == 0`), and what the round trip found in the C28x lifter and
in frames.

## Plan 0.6 (2026-12-16): switches from comparison trees, fewer gotos

A compiler's binary search over one value prints as one switch; loops have
`continue`; the last C28x instructions. On the two firmware images, C28x /
ARM: gotos 130 / 364 → 23 / 29, TODOs 9 / 0 → 0 / 0.

## Plan 0.5 (2026-12-16): notes

Names, types, structs and comments kept in a file next to the image.

## Plan 0.4 (2026-12-16): round trips on ARM

The round trip on a Cortex-M3 under qemu; the Thumb-2 lifter tested against
a CPU.

## Plan 0.3 (2026-12-16): readable C for real firmware

## Plan 0.2 (2026-12-15): typed IR end to end

Every expression carries its width in its type from lifting to the C tree;
one register model per architecture; closed function graphs.

## Plan 0.1 (2026-12-15): a layered, typed decompiler

- The core framework, image loader, registry and sweep.
- C28x: 428 encodings generated from TI SPRU430F, and `RPT || PREAD` as one.
  Extraction errors fixed and re-verified against the manual (2026-12-14):
  Objmode-0 (C27x) alternates had been merged in as extra words
  (`MOV ACC,loc16<<#0`, `SUB ACC,loc16<<#0`, `MOV/MOVH loc16,ACC<<2..8`),
  two syntaxes were truncated to their first word (`MOV`/`SUB
  ACC,loc16<<#1..15`), DMAC/IMACL/QMACL lost their second word, and `POP
  XARn` rows were labelled just `XARn`. Each caused a decode desync; ~650
  instructions in the listing changed. Branch check still 602/602.
- C28x words are **big-endian** (≥12-fixed-bit opcode match 21% BE vs 1.4%
  LE). A real F28067 image decodes: 94.8% coverage over non-blank words, and
  602/602 16-bit branch targets land on instruction boundaries.
- ARM Thumb-2 (ARMv7-M, Cortex-M3), hand-written from the ARMv7-M decode
  tables; checked against capstone's listings (`isa/thumb2/tools/arm_check.py`):
  99.984% and 99.98% exact text match over ~80k instructions each, every
  remaining difference explained.
- The decompiler in increments (C28x): leaf functions; all AMODE=0
  addressing modes, ALU/multiplier semantics with SXM; CFG, DP/SXM dataflow,
  loops, if/else, calls with arguments. Then ARM as a pure plugin, with no
  ARM code in the decompiler.
- A readability pass (2026-12-14): chip address maps, switch tables, the RPT
  division idiom, the C28x instruction tail. Survey totals before → after:

  | | TODO | gotos | lines | loops |
  |---|---|---|---|---|
  | C28x (364 functions) | 88 → 17 | 1411 → 660 | 24466 → 20880 | 166 → 158 |
  | ARM (521 functions) | 6 → 0 | 1255 → 820 | 36707 → 27080 | 129 → 67 |

  Fewer "loops" is correct: the old count included phantom loops (jumps back
  to a shared return or tail block, and switch-table bytes decoded as code).
