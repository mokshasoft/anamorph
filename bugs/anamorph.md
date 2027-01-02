# Anamorph's bugs, by place, by what found them and by kind

Wrong output, crashes and endless loops of anamorph, recorded in the
commits and plans since plan 0.1. One line is one root cause, not one
failing build. Features that were missing (an instruction nobody had
lifted) are lines of their own kind. Classified by hand from the records;
some could be put one row over. The columns are said in `README.md`.

Bugs of other tools are not here: each has a folder (`README.md`).

## Summary

276 root causes. A row with two finders counts for the first, which found
it first; a row counts for each architecture it names. Counts only from the
table below (`README.md` says how to make them again).

By place: conv 63, lift 62, pass 54, print 42, test 36, simp 6, build 9,
struct 4.

By what found them: trip 70, random 48, cpu 22, prop 27, replace 27, read
20, proof 24, survey 11, use 13, image 10, type 3, objdump 1.

By kind: assume 76, missing 55, width 44, extent 30, name 19, order 14,
unknown 11, twice 9, cost 8, undefined 10.

By plan: 0.1 33, 0.2 14, 0.3 8, 0.4 11, 0.6 1, 0.7 20, 0.8 33, 0.9 17,
0.10 33, 0.11 25, 0.12 2, 0.13 16, 0.16 56, 0.17 2; not known 5. Plans 0.5 and 0.15 found
none.

By architecture: C28x 87, all 95, Thumb-2 40, x86 37, Hexagon 31, ARMv7-A 9.

Place and what found them:

| | trip | random | cpu | prop | replace | read | survey | use | image | type | objdump | proof | all |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| lift | 19 | 14 | 18 | 2 | 1 | 4 | 1 |  |  | 2 | 1 |  | 62 |
| conv | 18 | 12 |  | 2 | 4 | 2 | 6 | 6 | 6 |  |  | 7 | 63 |
| pass | 16 | 11 |  | 4 | 1 | 3 | 4 | 2 |  | 1 |  | 12 | 54 |
| struct |  |  |  | 3 |  |  |  | 1 |  |  |  |  | 4 |
| print | 7 | 4 |  | 12 | 3 | 7 |  | 3 | 3 |  |  | 3 | 42 |
| simp |  |  | 1 | 2 |  | 1 |  |  |  |  |  | 2 | 6 |
| build |  | 1 |  |  | 7 |  |  | 1 |  |  |  |  | 9 |
| test | 10 | 6 | 3 | 2 | 11 | 3 |  |  | 1 |  |  |  | 36 |
| all | 70 | 48 | 22 | 27 | 27 | 20 | 11 | 13 | 10 | 3 | 1 | 24 | 276 |

Kind and what found them:

| | trip | random | cpu | prop | replace | read | survey | use | image | type | objdump | proof | all |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| missing | 20 | 14 | 1 | 4 | 5 | 4 | 1 | 3 | 2 |  |  | 1 | 55 |
| assume | 14 | 10 | 9 | 4 | 10 | 8 | 2 | 2 | 3 |  |  | 14 | 76 |
| width | 9 | 5 | 7 | 11 | 2 | 3 |  | 2 |  | 2 | 1 | 2 | 44 |
| extent | 10 | 8 | 1 | 1 |  | 1 | 3 | 4 | 2 |  |  |  | 30 |
| name | 5 | 1 |  | 3 | 2 | 2 | 2 | 2 |  | 1 |  | 1 | 19 |
| order | 4 | 2 | 3 | 1 | 1 | 1 |  |  |  |  |  | 2 | 14 |
| unknown | 1 | 3 |  |  | 2 |  | 3 |  | 2 |  |  |  | 11 |
| undefined | 2 | 3 |  | 2 |  | 1 |  |  |  |  |  | 2 | 10 |
| twice | 2 | 2 |  |  | 2 |  |  |  | 1 |  |  | 2 | 9 |
| cost | 3 |  | 1 | 1 | 3 |  |  |  |  |  |  |  | 8 |
| all | 70 | 48 | 22 | 27 | 27 | 20 | 11 | 13 | 10 | 3 | 1 | 24 | 276 |

What they say:

- The lifters have 62, just behind what crosses a call (63):
  Hexagon's lifter alone added 14. With the passes, the printer and the
  rest, 178 of the 276 are in the generic part (all but `lift` and
  `test`).
- What runs code finds bugs: the three kinds of round trip (trip, random,
  replace) found 145. Each new one found many at once: x86-64 in 0.1, ARM
  in 0.4, the C28x in 0.7, the random programs in 0.8, replace in 0.9,
  Hexagon in 0.10.
- Finders find kinds. The properties and the CPU found many of the widths
  and signs (18 of 44), and those are 18 of the 49 they found. The CPU
  found lifter bugs (18 of 22; the others a rewrite loop and three in the
  tests' own random cases). The round trips found most cases not
  handled (39 of 55). Real images (use, image) found where functions begin
  and end and what crosses a call, and no lifter bug.
- A guess taken as a fact (`unknown`, 11) is mostly in what crosses a call
  (6), found by the round trips, the surveys and the images: never by a
  property or the CPU, whose programs have no code that is not lifted and
  no callers that are not known.
- One thing decided in two places (`twice`, 8): three of them came with
  `replace`, the C printed with one analysis and the image checked with
  another.
- The structurer had 4, three found by the property of random trees and
  one by use; no round trip found one.
- The two architectures of plan 0.10 found 33, of which 6 are in the
  generic part (four in the passes, two in the printer); 19 are in their
  lifters, 8 in the tests. When that plan was written it counted 58 of 83
  in the generic part. A new architecture now finds mostly its own bugs:
  the core is close to general, and the first random programs on
  Hexagon (plan 0.11) found five more in its lifter and loops, one in the
  core.
- The proofs (`proof`, 24) found bugs in code every round trip passed: 12 in
  the passes, 7 in what crosses a call. 14 are a wrong assumption.
- The test programs and the harness are 36: a round trip is code too, and
  wrong in the same ways (a width, a name, an unspecified order), and in
  assuming where an interrupt can come (three of plan 0.10's eight).

## The bugs

| Place | Arch | Found by | Kind | Plan | Bug |
|---|---|---|---|---|---|
| lift | x86 | trip | missing | 0.1 | missing: 8/16-bit mul and div, rol by cl, btc, rep |
| lift | x86 | trip | missing | 0.1 | overflow and parity flags had no value |
| lift | x86 | cpu | assume | 0.1 | rotate flags |
| lift | x86 | cpu | width | 0.1 | xchg r32,r32 did not zero the upper half |
| lift | x86 | cpu | assume | 0.1 | 16-bit bswap (its result is undefined on the CPU) |
| lift | x86 | cpu | width | 0.1 | bsf and bsr of 0 did not leave all 64 bits of the destination as they were |
| lift | x86 | cpu | order | 0.1 | flags of add and sub read an operand already overwritten |
| lift | x86, C28x | read, prop | order | 0.2 | a memory operand read more than once: the flags read it again after the store, a load for each flag (x86), one for `%` and one for `/`, the flags of a reverse subtract (C28x) |
| lift | x86 | random | missing | 0.13 | missing: the flags of adc and sbb (a branch on them read an unknown value) |
| lift | x86 | trip | extent | 0.8 | after an unknown instruction, its other bytes were read as instructions |
| lift | Thumb-2 | prop | assume | 0.2 | decoder took bit-field encodings that are undefined |
| lift | Thumb-2 | cpu | assume | 0.4 | decoder took undefined MLA, STRH, SSAT, USAT |
| lift | Thumb-2 | survey | extent | 0.3 | length of a jump table reached by a jump |
| lift | Thumb-2 | trip | missing | 0.4 | condition of the last instructions of an IT block lost |
| lift | Thumb-2 | cpu | order | 0.4 | ldrd and ldm overwrote their base before the last load |
| lift | Thumb-2 | cpu | missing | 0.4 | conditions without a value after ADDS and logic |
| lift | Thumb-2 | random | missing | 0.13 | a return under an IT that gives back the frame (`itt cc; addcc sp, #4; popcc {.., pc}`) left the stack pointer two offsets on one path: the function came out as assembly |
| lift | ARMv7-A | cpu | order | 0.10 | a post-indexed load whose index register is the one it loads wrote the base back with the value loaded (the shared lifter; Thumb has no such form) |
| lift | ARMv7-A | trip | assume | 0.10 | PUSH stored sp as it is after the push; A32's STMDB sp! may store it, as it was before (GCC's __aeabi_uldivmod passes where the remainder goes so) |
| lift | ARMv7-A | trip | missing | 0.10 | missing: A32's jumps by a table (GCC's through whole addresses and by byte offsets, clang's through whole addresses in three forms) |
| test | ARMv7-A | cpu | width | 0.10 | the evaluator took all 64 bits of an address where the IR means its low 32: a base plus a subtracted index (its negation) read far above memory |
| lift | C28x | type | name | 0.2 | SUBL loc32,ACC, ORB AX,#8bit and SUBB AX,#8bitSigned never matched their encodings (the lifter matched them by their text) |
| lift | C28x | read | assume | ? | fixed bits of an encoding's second word not checked |
| lift | C28x | trip | missing | 0.7 | missing: about 50 instructions |
| lift | C28x | trip | missing | 0.7 | carry not tracked |
| lift | C28x | trip | missing | 0.7 | read-modify-write set no flags |
| lift | C28x | trip | assume | 0.7 | RPT repeated only two instructions |
| lift | C28x | trip | assume | 0.7 | MOVX TL left T as it was |
| lift | C28x | trip | assume | 0.7 | MPY ACC,loc16,#16bit left T as it was |
| lift | C28x | trip | missing | 0.7 | jump tables not followed |
| lift | C28x | trip, read | order | 0.7 | a result that needs the old carry got the new one (ADDCL, found by a program with 64-bit sums; then ROL, ROR, ADDCU and SBBU, read against the manual) |
| lift | C28x | read | missing | 0.8 | overflow mode ignored: ACC did not saturate |
| lift | x86 | random | missing | 0.8 | 64-bit remainder alone had no value, and its name was printed |
| lift | x86 | random | extent | 0.11 | a jump table without a bounds check (clang knows the index's range) was read on into the function's next table: cases that are not, and where those had another stack depth the whole function was marked as not analysed. A table ends where code near the jump names another |
| lift | Thumb-2 | random | extent | 0.8 | data before a function read as the IT of its first instruction |
| lift | Thumb-2 | random | assume | 0.8 | ADDW from pc at an address that is no multiple of 4 |
| lift | Thumb-2 | random | missing | 0.8 | missing: LDR pc from a table of addresses |
| lift | C28x | random | missing | 0.8 | repeated SUBCUL with a remainder in ACC (64-bit division) was unknown |
| lift | Hexagon | cpu | width | 0.10 | halves added (`add(Rt.L,Rs.H)`) were not sign-extended |
| lift | Hexagon | cpu | width | 0.10 | `cmpb.eq` against a constant is unsigned, `cmph.eq` signed, and an extended constant is compared whole |
| lift | Hexagon | cpu | width | 0.10 | a 16x16 product into a pair was not extended |
| lift | Hexagon | cpu | assume | 0.10 | a predicate two compares write is their AND, for a `.new` read before the second one too |
| lift | Hexagon | cpu | width | 0.10 | `rol` of a pair rotated 32 bits |
| lift | Hexagon | cpu | assume | 0.10 | `Rd = vasrw(Rss,#u5)` (into one register: the low half of each word) gave the pair's low word |
| lift | Hexagon | trip | order | 0.10 | a load after a store in one packet read memory as before the packet: slot 1 runs first, and its store is seen |
| lift | Hexagon | trip | missing | 0.10 | missing: jump tables (`jumpr` through a register was a tail call into the original code) |
| lift | Hexagon | trip | extent | 0.10 | a jump table's length was read from the words after it: targets in the middle of packets split the function |
| lift | Hexagon | trip | extent | 0.10 | a word inside a packet decoded as a packet of its own: a call read without its extender made code of a function a function, the jump to it a tail call |
| lift | C28x | replace | missing | 0.9 | a jump table with a move between its comparison and its branch was a jump through a pointer |
| lift | all | objdump | width | 0.10 | reading an image at an address far above it (one computed below 0) crashed: the offset became a negative index |
| lift | all | type | width | 0.2 | the registers' widths in the name tables were wrong: 1-bit flags of 64 bits (x86) and 32 (Thumb-2); C28x had two tables that disagreed (`sxm` and `tc` 1 bit, `cmp.w` and `pm` 8, and 32 in the one the printer used) |
| lift | Thumb-2, ARMv7-A | prop | name | 0.10 | an unlifted ldm or stm whose base is written back read the register `r1!`, a name the register file does not have, so the base looked unread (the property that every name the lifter uses is a C identifier found it) |
| lift | Hexagon | cpu | assume | 0.10 | `Rx += sfmpy(Rs,Rt)` whose sum is infinite: the rounding to odd tested TwoSum's error, infinity minus infinity, a NaN (no value in the IR) |
| lift | Hexagon | trip | missing | 0.10 | missing: `sffixupn`, `sffixupd`, `sffixupr` (the library's division and square root of singles) |
| lift | Hexagon | cpu | assume | 0.10 | `sfmpy` `:lib` and `:scale` with a product of zero left an Rx that is a NaN as it was: the CPU makes its own NaN |
| lift | Hexagon | cpu | assume | 0.10 | `Rx += sfmpy(Rs,Rt,Pu):scale` with a product of zero left Rx unscaled |
| lift | Hexagon | random | order | 0.16 | a packet with a conditional store and a load of the address it stores (`if (!p1) memw(r13++#12) = r10; r0 = memub(r13+r26<<#2)`): the store, jumped over at the packet's end when its condition fails, came after the load, which read the memory before it; the CPU's load reads what the store wrote. Such a store is now written as a store of what is there unless its condition holds, before the packet's register writes |
| lift | Hexagon | random | order | 0.11 | two stores to one address in a packet, the first conditional (`if (!p1) memw(r1) = #7; memw(r1) = #10`): the conditional one was done last, and its value stayed. The random packets almost never stored twice to one place; a share of them does now, and finds it in the first batch of 300 |
| lift | Hexagon | random | extent | 0.11 | a table without a bounds check (the index is masked) was read to its first word that leads nowhere, past its end into the next table or the code after it |
| lift | Hexagon | random | twice | 0.11 | a jump by a table looked back eight packets for the table's load, and the load only three ahead for the jump: with more between them the load did not keep the index, and the jump switched on the index of the switch before |
| lift | Hexagon | random | missing | 0.11 | a jump table whose address is made more than eight packets before its load, or outside the loop the switch is in, was not found. It is now, where the function puts no other table's address in that register; one kept in the frame is still not, and is marked |
| pass | Hexagon | random | extent | 0.11 | a hardware loop whose body has two ways through ends at two packets; only the nearest was given the loop's start, and the other marked as not known |
| pass | all | random | unknown | 0.11 | a jump through a register that is no table the lifter knows was printed as a tail call, with nothing said, though the function's stack frame is still there: then it is a jump within the function, and is marked (TODO). None in the two images; 3 of 48 random builds on Hexagon had one |
| conv | all | trip | unknown | 0.1 | an instruction not lifted read nothing: parameters lost |
| conv | x86 | trip | width | 0.1 | partial register writes became parameters |
| conv | x86 | trip | assume | 0.1 | stack arguments pushed before a call taken for saves |
| conv | all | trip | missing | 0.1 | second result register dropped |
| conv | all | trip | assume | 0.1 | called through a pointer: result dropped, parameters lost |
| conv | x86 | trip | width | 0.1 | stack arguments 16 bytes off |
| conv | all | trip | assume | 0.1 | every call said to change all caller-save registers |
| conv | C28x | prop | width | 0.1 | result widened to ACC when the caller read AL |
| conv | C28x | read | missing | 0.2 | helper calls (FFC) had no results |
| conv | C28x | survey | name | 0.3 | AL read after a write to ACC gave the old AL |
| conv | C28x | survey | name | 0.3 | one of the two scans of what is read after a call did not know that writing AL and AH writes ACC |
| conv | all | survey | unknown | 0.3 | what code that is not lifted, or callers not known, might read was followed through every caller and callee: functions returned pairs, and halves nobody set |
| conv | all | survey | unknown | 0.3 | parameters and results justified each other |
| conv | all | survey | missing | 0.4 | a parameter that only reached a callee's stack was lost |
| conv | all | prop | missing | 0.4 | result passed on from a callee lost behind a pointer |
| conv | Thumb-2 | trip | twice | 0.4 | what a function known only through a pointer returns was decided in two places, which disagreed |
| conv | Thumb-2 | trip | missing | 0.4 | stack arguments of a callee with its frame in memory |
| conv | Thumb-2 | trip | width | 0.4 | 64-bit value for a 32-bit argument through a pointer |
| conv | C28x | trip | width | 0.7 | a callee writing half a register changed all of it |
| conv | C28x | trip | missing | 0.7 | data page a callee leaves unknown |
| conv | C28x | trip | missing | 0.7 | ACC:P results and the struct address in XAR6 unknown |
| conv | C28x | trip | missing | 0.7 | stack arguments of calls through pointers |
| conv | C28x | survey | assume | 0.7 | FFC said to push a return address |
| conv | all | read | missing | ? | address of a read kept only for its effect was no parameter |
| conv | x86, C28x | trip | twice | 0.8 | float on the stack declared as one by the callee only |
| conv | x86, C28x | trip | missing | 0.8 | float lost in a call through a pointer |
| conv | Thumb-2 | image | assume | 0.8 | a push that only makes room was a use of the register, so r3 and all before it became parameters, and results of what was called before |
| pass | all | trip | order | ? | a read put back into the expression that uses it could change places with another read, or be skipped behind `&&` |
| conv | all | trip | cost | ? | parameters and results were looked for again in every function each round, and after every call past the point where nothing of its result was left: 12 s for 1 KB |
| print | all | image | missing | 0.8 | a function that changes stacks was printed as C that does something else, an instruction not lifted as a comment |
| conv | C28x | image | assume | 0.8 | a function that changes stacks was given results, as if it returned to its caller |
| print | all | read | undefined | 0.8 | variables were not volatile: a wait for an interrupt handler or another task never ended when compiled again |
| conv | Thumb-2, C28x | image | unknown | 0.8 | what an earlier call left in a register was passed on as an argument, and returned |
| pass | x86 | random | extent | 0.8 | jump table read past its end: the next table, or functions, as cases |
| conv | Thumb-2 | random | missing | 0.8 | results in r2 and r3 (the remainder of a 64-bit division) lost |
| conv | all | random | missing | 0.8 | stack arguments of a call through a pointer lost when the frame is in memory |
| conv | Thumb-2 | random | assume | 0.8 | a stack argument in place of a register the function does not use |
| conv | C28x | random | missing | 0.8 | the low half of a 64-bit argument, in P, not passed through a pointer |
| conv | all | random | unknown | 0.8 | all callers said to be known of a function whose address is in a table |
| conv | Thumb-2, C28x | random | width | 0.8 | half of a 64-bit result lost when the function is called through a pointer |
| conv | C28x | random | assume | 0.8 | the low half of a 64-bit sum not passed through a pointer, as its carry is read |
| conv | C28x | random | assume | 0.8 | results a helper leaves in the slots its stack arguments came in |
| pass | x86 | trip | extent | 0.1 | loop header taken for a function |
| pass | x86 | trip | extent | 0.1 | label outside the function |
| pass | x86 | trip | width | 0.1 | negative frame offset read as unsigned |
| pass | x86 | trip | missing | 0.1 | assignments in both branches deleted |
| pass | all | prop | order | 0.1 | copies of flags broken by dead-store elimination |
| pass | x86 | trip | cost | 0.1 | expressions doubled at each step: no end |
| pass | all | type | width | 0.2 | values held as 64-bit patterns were not cut to their width: a C28x -1 compared as 64 bits took the wrong branch, a 32-bit register held 0x100000001, ARM 32-bit products and shifts were computed in 64 bits, 16-bit differences were compared without wrapping |
| pass | x86 | trip | extent | 0.2 | frame sized without accesses through pointers |
| pass | x86 | trip | missing | 0.2 | frame pointer set after an early return lost |
| pass | x86 | trip | undefined | 0.2 | register read before written was undefined in C |
| pass | all | prop | assume | 0.2 | core variable dropped across a helper call |
| pass | Thumb-2 | survey | extent | 0.2 | gotos to labels never defined |
| pass | Thumb-2 | trip | assume | 0.4 | frame register restored in the epilogue kept the frame in memory |
| pass | C28x | survey | unknown | 0.6 | modes trusted after an instruction not lifted |
| pass | C28x | trip | name | 0.7 | flag without a dot in its name lost |
| pass | C28x | trip | order | 0.7 | device register read once per use of its flag |
| pass | C28x | trip | width | 0.7 | slot used at two widths made the frame memory |
| pass | Thumb-2 | prop | cost | 0.7 | flags that read each other copied for ever |
| pass | C28x | survey | assume | 0.7 | control register's value carried to a later read |
| pass | all | read | missing | 0.7 | slot read only by a block's branch not counted |
| pass | all | survey | extent | 0.10 | a hardware loop took the end of the next loop of its counter laid out after its start, not its own (a loop laid out rotated) |
| pass | all | read | extent | 0.10 | a constant that is an address of the function's own code (a loop's start, in sa0) was taken for another function when the code there calls one: the loop would become a tail call |
| conv | C28x | use | extent | 0.11 | interrupt handlers not found, though the program writes their addresses to the vector table |
| conv | C28x | use | extent | 0.11 | tasks not found, whose addresses a function is given, and so all that only they call without a caller |
| conv | C28x | use | extent | 0.11 | the second half of a branch taken for a call, in code that nothing was known to reach |
| print | C28x, Thumb-2 | use | name | 0.11 | a function's address printed as a number, so that its name did not show |
| conv | C28x | use | width | 0.11 | two arguments of 16 bits printed as one of 32 |
| print | all | read | name | 0.12 | an array's name is a macro in the C, and a struct's field with that name did not compile |
| print | all | read | name | 0.12 | a function with a name that is called but not printed was declared by its old name |
| print | all | use | name | 0.11 | a name refused because a struct has a member of that name |
| conv | C28x | use | missing | 0.11 | a jump table printed as a call through a pointer, where the comparison jumps to it |
| print | all | use | missing | 0.11 | an array of numbers could not be said to be one: a message buffer printed as a variable for each byte |
| conv | C28x | use | extent | 0.11 | erased flash taken for functions: data read as a call led there |
| conv | all | replace | assume | 0.9 | a caller that keeps a caller-save register across a call (its compiler saw the callee) was not seen to need the callee as it is |
| conv | C28x | replace | assume | 0.9 | TI's calling convention: values of 32 bits and pointers first, those of 16 in what is left, then the stack; it was taken as AL, AH or ACC and no stack |
| conv | C28x | random | missing | 0.13 | a function called through a pointer, whose 64-bit result came from a call in a block of its own before a return that other ways reach too, was taken to return 32 bits |
| conv | C28x | random | assume | 0.13 | the low half of a 64-bit argument, in P, copied to another register before a call through a pointer, was taken as used up and not passed |
| conv | all | replace | missing | 0.9 | the parameters of a function nobody calls were not checked against the calling convention |
| pass | all | use | missing | 0.11 | missing: code that is copied before it runs, at the address where it runs |
| pass | C28x | use | width | 0.11 | a crash: whether a device is at an address was asked of an access smaller than an address unit |
| pass | C28x | random | unknown | 0.8 | a value unknown in one case only was dropped whole, its register printed |
| pass | C28x | random | assume | 0.13 | a register stored in the frame and never loaded back was taken for the save of a callee-saved one and left out, though the frame's address was known and a pointer read the slot (a local array) |
| pass | C28x | read | assume | 0.9 | a call through XAR7 just before a return was taken for an FFC helper's return (`LB *XAR7`), and left out |
| struct | x86 | prop | missing | 0.1 | failing && fell out of the \|\| after it |
| struct | all | prop | extent | 0.1 | break and goto out of a loop confused |
| struct | all | prop | missing | 0.16 | the check of the tree refused `return f(…)` whose call ends in a test that goes one way either way: the function printed as gotos |
| print | x86 | trip | width | 0.1 | C narrower than the IR: shifts and products cut |
| print | all | prop | width | 0.16 | a shift of a uint16_t kept as uint16_t: C gives it the promoted type, an int where int has 32 bits, which a next shift overflowed |
| print | all | prop | name | 0.1 | parentheses of a statement expression dropped |
| print | all | prop | name | 0.1 | -- printed for the negative of a negative constant |
| print | all | prop | width | 0.1 | shift guard compared the count as signed |
| print | all | prop | width | 0.1 | the type `sext_if` was said to have was not the one C gives it |
| print | all | prop | width | 0.1 | a signed 64-bit operand decided the type of a narrow computation |
| print | all | prop | width | 0.1 | a `?:` was said to have a type narrower than C's |
| print | all | prop | width | 0.2 | -2^31 printed as a negated literal |
| print | x86 | trip | width | 0.1 | constant shift past its C type |
| print | all | prop | width | 0.3 | 64-bit shift said to fit 32 bits |
| print | all | prop | width | 0.3 | wide unsigned literal said to fit 32 bits |
| print | all | trip | name | 0.3 | struct defined twice in one file |
| print | Thumb-2 | trip | name | 0.4 | global whose address alone is used not declared |
| print | Thumb-2, C28x | random | width | 0.8 | an array index wider than an address kept its upper bits |
| print | C28x, Thumb-2 | read | width | 0.8 | a device register printed the same whatever part of it was accessed |
| print | C28x, Thumb-2 | read | assume | 0.8 | an offset into a device was scaled by the size of its struct |
| print | Thumb-2, ARMv7-A, Hexagon, C28x | read | width | 0.11 | a call through a pointer gave each argument on the stack 64 bits, whatever its slot has: on a 32-bit target that is two slots, and the callee read the second argument from the first one's upper half. Each has its slot's width now. 9 calls in the two images; the corpus had one stack argument at most |
| print | all | trip | missing | 0.11 | a function that does not read one of its stack arguments had the ones after it declared a place too early: right when called by name, where the call left it out too, wrong through a pointer. Every word from the first to the last read is a parameter now (`cellsOf`), in the function, its calls and `replace`'s question whether C puts them so. Found by the test of the line above |
| print | Thumb-2 | read | assume | 0.8 | bit-band alias: the byte of the bit counted twice |
| print | C28x | replace | width | 0.9 | int has 16 bits on the C28x: arithmetic printed for one of 32 overflowed or wrapped where TI's compiler compiles it |
| print | C28x | replace | assume | 0.9 | a call through a pointer had no prototype: its arguments went where C's default promotions put them, not in the registers they are in |
| print | C28x | replace | assume | 0.9 | a signed value of 8 bits was a cast to int8_t, which TI's compiler does not have (the round trip defined it away) |
| print | all | prop | undefined | 0.9 | a compiler may make one operation of a multiplication and an addition of floats, which the machine rounds apart |
| print | Hexagon | trip | name | 0.10 | register pairs were named `r31:30`, no C identifier: undeclared in the C once not the frame's own |
| print | all | trip | width | 0.10 | sp0 was read as 64 bits on every CPU but declared `uintptr_t`, 32 bits on a 32-bit one: `(sp0 - k) << 32` (a frame address into the high half of a pair) lost it |
| print | all | proof | undefined | 0.16 | the older printer `cP` printed an operation with a 64-bit literal in the literal's type (`int64_t`, the literal being below 2^63) where the other operand's bound did not keep the result in range: a product could overflow the signed type, which C leaves undefined (the binary's wraps). No round trip showed one; found writing the formal printer's case for it (`inW`), whose proof needs the common type wide enough. `cP` is gone; the formal printer casts to an unsigned type where the bound does not fit |
| print | all | prop | undefined | 0.16 | an index of an array or through a pointer (`a[i]`, `v[i]`) was printed unsigned, as wide as the address: an index the machine's wrapping address makes negative (an access below the base) was a huge unsigned one in C, and the pointer arithmetic overflowed, which C leaves undefined (UBSan's pointer-overflow), in `cP` and in the formal printer alike. Found by the arrays-and-records test once ported to the formal printer, under UBSan. Such an index is now printed signed at the address's width where it may reach the top bit (`ixIdx`) |
| print | all | proof | width | 0.16 | the formal printer's proof took as its premise that each C variable holds its register's value at every width the IR may read the register at (`regs`, over all registers of all widths), which a state meets only where every register is 0 or 1: the theorem said almost nothing. The printer did print a register read at another width than its variable's as the variable, right only by that premise. No output had one (160 sampled programs of the four sets unchanged); found stating what a printed assignment leaves (C6c), whose C state after could not meet the premise. A register is now printed only where it is read at its variable's width (`regAt`, PCfg's `pVW`), and the premise is of those alone |
| print | x86, C28x | proof | undefined | 0.16 | a register a call may change, read after the call where it is not the call's result, was declared with no value: the upper bits around a byte or halfword written after the call (`(rcx & ~0xff) \| x` stored as a byte), never written before, read an indeterminate C variable (C11 6.3.2.1p2), though no bit of it reached the result. Found measuring, for the call proofs (C6c), which caller-save registers are read after a call: 5 functions in 100 sampled programs (4 x86, 1 Hexagon); of them 2 read such a value (x86's `rcx`), the others the callee leaving the register alone or ignoring it as an argument; the C28x round trip had one more (`P`, 27_stack_array_escape). Such a register is now set to 0 where it is declared, as one read before it is written already was |
| simp | all | read | width | 0.1 | rewrite rules dropped a sign extension |
| simp | all | cpu | cost | 0.2 | rewrite loop on 2^(w-1) |
| simp | all | prop | width | 0.2 | sub-byte load lowered without a mask |
| simp | all | prop | width | ? | merged shift count did not fit its width |
| simp | all | proof | order | 0.16 | `(q \|\| r) && p`, q the opposite of p, became `r && p`: r, which the original read only where p held, was read first, a load p guards among them (`(ptr == 0 \|\| *ptr == 5) && ptr != 0`); `(q && r) \|\| p` likewise. Now `p && r`, for a p with a value wherever the registers have one |
| simp | all | proof | order | 0.16 | `(x == x) && x < y` became `x < y` for any y: where x is a NaN the original reads no further, and a y with no value (a division by zero, or a float product that is a NaN) left the whole with none |
| build | C28x | replace | missing | 0.9 | no runtime library was linked, so a function that divides could not be put back |
| build | Thumb-2 | replace | unknown | 0.9 | a function was put back that a caller relies on to leave a register alone, as the caller was code no known function contains (reached through a pointer): only callers known as functions were asked |
| build | x86 | replace | assume | 0.9 | the linker put `.text` where its constants' alignment allowed, after the address asked for: the jump went to padding |
| build | all | replace | twice | 0.9 | C whose prototype was not the image's (another return, other parameters) was built and put in, passing them otherwise |
| build | all | random | twice | 0.13 | C that declared a function it calls otherwise than the image has it was built: printed with an analysis that knew one caller more, it said `fw_ret` (returned in memory) for a function that returns one register, and called it with its arguments in the wrong registers |
| conv | x86, Thumb-2 | random | assume | 0.13 | stack parameters counted as where C puts them at any offset: a function that reads only its second stack argument, declared with one, gets it where C puts the first |
| pass | Thumb-2 | random | extent | 0.13 | a target in the table of addresses of a switch was taken for a function only reached through the data (plan 0.13, section 1): its function was cut in two, and the whole program crashed |
| pass | all | trip | cost | 0.10 | the switch from comparisons put every value of a block into the next without a bound: values that read each operand many times (`sfmpy:lib`, four in a row in the library's division) grew exponentially, out of memory |
| pass | all | trip | extent | 0.10 | a call read in data (outside known code) into the middle of a known function made a function there: the function's own jump to it became a tail call, and what follows was lost (Hexagon's constants come before its code, and nearly every word of them decodes) |
| pass | C28x | proof | assume | 0.16 | a mode's binding (`sxm := 1`, `arp := 4`) was dropped before an instruction not lifted (`Todo`), which forgot every binding: what followed read the mode the function was entered with, not the one set (an `LPADDR` function of the C28x library). Found by the check propagation is now proved under: such a function is left unpropagated |
| pass | C28x | proof | assume | 0.16 | propagation took the modes (pm, ovm) as the convention fixes them after every call, also after a `TRAP` or an interrupt instruction, a call that keeps every register (the handler returns with the caller's ST0 and ST1): a function that set a mode and then trapped read the mode it had not set. The semantics hid it, with a law that every call clobbers the modes (`modesClob`), false of the C28x. No output changed (no round trip traps with a mode set). Now fixed after a call only where it clobbers them, in the semantics and in propagation (a test now) |
| pass | C28x | trip | assume | 0.16 | propagation's checks (this plan) refused a function that read a mode it set elsewhere but not on the way there (SXM, at one case of a switch, as the caller left it): left unpropagated, its compare's virtual registers were printed as they were, C that does not compile (6 of the C28x round trip, which was not run when the checks came in). A function refused so is now propagated again with its modes real registers, which the same theorem covers |
| pass | all | proof | assume | 0.16 | a flag bound to its copy was kept bound across a call that may change it (flags are caller-save on every target): read after the call, it was the value from before, not what the callee left (ARM's `__aeabi_cdcmple` returns in the flags). No output of the round trips read one; found proving the call. A flag the call may change is now copied right after it, from the register |
| pass | all | proof | assume | 0.16 | a flag the code did not look at in a block (a loop head, which starts from no bindings) was left uncopied across a call there that may change it: a block after read it from its variable, the value from before the call (a test now). Found proving what holds between blocks. Every flag a call may change is now copied right after it |
| pass | all | proof | assume | 0.16 | the modes' check passed a block the modes' dataflow had not reached (its fuel, `visits`, ran out first) without looking at it: the blocks it jumps to start from modes nobody checked it leaves, and what it gives was not checked to read only what it may. No output had one; found proving the whole function. Such a block is now checked as starting from no modes |
| pass | all | proof | width | 0.16 | a branch on a constant took the side of its literal, not of its value: a literal not cut to the condition's one bit (2, or -2: both false) jumped as if true. No output had one; found proving `constBranches`, which now takes the value the evaluator gives |
| pass | C28x | proof | assume | 0.16 | foldTemps folded a frame slot written once and read once into its use, dropping the write, though an indirect call at the use or after it may read any slot of the frame (`lcCallRd`, by which dse keeps such a write): the callee would read what the slot held before. Found proving foldTemps: 5 outputs of the C28x round trip had one (`local_N = AL` before a call through a pointer). The fold is now refused there (a property test) |
| pass | C28x | prop | missing | 0.16 | liveness (the extracted `Live`'s `callBefore`) counted a call with its own convention (the C28x's FFC) as reading every machine register but not its target and arguments, so dse could drop the write of a variable such a call is given as an argument (framePass's step 3 passes a slot as its variable: dse with framePass's configuration dropped `local_2 := ACC` before `FFC` given `stk.m2 = local_2`). dse's proof had it as a premise (`CallFacts`: the arguments' names among what the call reads), which framePass's configuration did not meet. Now such a call reads its target and arguments as any call does (found widening step 3's dse to every region's variable: the FFC unit test) |
| pass | all | proof | assume | 0.16 | `splitPointers` renamed a register read after a call that clobbers it by the web of the register's last definition before the call: the value from before the call, not what the callee left. No output had one; found proving the call. The renaming now runs from the Agda, which knows a clobbered name as itself after a call (a test now) |
| pass | all | proof | assume | 0.16 | dse dropped a call's result that gives a machine register to another variable (`r1 := r0` after the call) as one that gives a register to itself, when the register was not live after: the variable, live, kept the value from before the call. Only a result given to itself changes nothing; no output had another (the round trips give the same C). Found proving the call once the semantics' call set its results (`Flow.Sem` had left them out, so the proofs were in a meaning that is not the program's). Such a result is now kept (`keptRes`, a test now) |
| pass | all | proof | name | 0.16 | the name propagation gave a flag's copy (`flagVar`: the flag, its dots made `_`) could be a name of the program: a local's flag `local.10` was copied to `local_10`, a frame slot's variable, and propagation took the slot for its own copy and did not keep it equal (Keeps leaves its fresh names free). No round trip output had a flag of such a name; found proving the call rule, where no name of the program may be propagation's. A copy's name now ends in `_` (`cc_eq_`), which no name of the program does (`freshShaped`, the Props tests' expected copies changed) |
| pass | all | proof, trip | assume | 0.16 | a frame whose address escapes was printed as a C array of its own (`frame[...]`), right only if no pointer into it ever left it, which the binary does not promise: a function's stack arguments were the slots it read at `sp0 + c`, but `va_arg` reads them through a pointer, so a variadic callee's were too few and its caller dropped the stores of the rest (x86 8 builds of 8). Found planning the convention's check (item 5: a pointer made of sp0 may reach anything), the round trip of a variadic program written for it (`61_varargs_sum`) failed. The stack where a frame's address escapes, or a callee's does, is now one C array laid out as the machine's (`stack.c`, `stack_sp` told at each call, plan 0.16 item 5) |
| pass | all | random | width | 0.16 | framePass's temporary for a write that covers several slot variables (`local_18_w`) had one name at every width the slot was written at: a frame written there at 64 bits and at 32 had one name of two widths, which the typed IR forbids (the proofs take one width per name) and an interpreter that wraps at a name's width read wrong. No round trip output had such a temporary (later passes fold it). Found by a random interpreter test of framePass written before proving its step 3 (`propFrame`). The temporary's name now says its width (`local_18_w32`) |
| pass | all | proof | missing | 0.16 | framePass's step 3a (the slots as variables, `Slots.agda`) rewrote a store's value but not its address: a store through a pointer read from a slot that is a variable (`*(uint64_t *)local = v`, the slot's load inside the address) still read the slot's memory, which holds what it held before the variable was written. Found writing step 3a's proof (the store's address is an expression of the run like any other). No round trip output had one: lifted code loads a pointer into a register first. `propFrame` now stores through a pointer a slot holds, and fails without the fix. The address is rewritten too |
| pass | all | random | missing | 0.16 | framePass took the accesses of a store from its value only: a slot read inside the store's address (a pointer the slot holds, `*(uint64_t *)frame[2] = v`) was no read, so the slot looked written and never read, and a register stored there at entry was taken for a save the convention keeps and its store dropped. Found by `propFrame` once it stored through a pointer a slot holds (the case step 3a's proof raised). No round trip output had one (lifted code loads the pointer into a register first). The address's loads are accesses too |
| conv | Thumb-2, C28x | image, replace | unknown | 0.13 | the guess that a function whose callers are not all known returns a pair (r0:r1, ACC:P) took one way to its return that leaves one as enough, and was taken as a read at its return: callees that leave no pair were taken to return the second register alone, printed as their C value (shown when plan 0.13 section 1 made functions of code pointers in data) |
| conv | Thumb-2 | image | assume | 0.13 | a register compared just before the return, the flag tested by the branch to it, was taken for the high half of a result left for the caller: the flags were skipped as readers, tested or not |
| conv | all | proof | assume | 0.16 | after a call that clobbers a part of a register but not the register it is part of, `separate` held the part as in both variables, as for a part clobbered with its whole: a read of the whole after the call read the whole's variable, the part's bits in it from before the call, not what the callee left. The models' conventions clobber every part of a register when they clobber one, so only bits that hold no value differed, and no output showed one; found proving the call. Such a part is now held in its own variable (a test now) |
| conv | all | proof | assume | 0.16 | before a call to a helper with its own convention, which may read any register, `separate` merged only the wholes the call's target and arguments read: the helper could see a whole without the part written just before it. The property tests' calls read only their arguments, so none showed one; found proving the call. Every register's two variables are now made the same before such a call (a test now) |
| conv | all | proof | assume | 0.16 | what a call reads (the configuration's `lcCallRd`) did not name the stack pointer, though the callee's frame starts there: dse took a write of it before a call, read by no statement after (the stack pointer set again from another register, as x86's `leave` does), as dead, which moves the callee's frame. Only a function framePass leaves as it was keeps such writes, and no output changed; found proving the call premises from the program's semantics. A call now reads the stack pointer and sp0 (`callReadsOf`, a test now) |
| conv | all | proof | assume | 0.16 | what a call reads for `splitPointers` (Decompile's `callRd`) did not name the stack pointer or sp0 either: a stack pointer set from another register (an epilogue's `sp = fp`), memory accessed at it, was split into a variable of its own (`r3_2`), and a call after it read the stack pointer's old value, which moves the callee's frame. No output changed; found proving splitPointers's call premise from the program's semantics. A call now reads both (`websCallRd`, a test now) |
| conv | Hexagon | proof | assume | 0.16 | the formal semantics (`Flow.Sem.Prog`, the meaning the proofs are in, not the decompiler) returned from a call with every register the convention neither lists nor holds as a part of a listed one kept from the caller: on Hexagon the pairs (`r29:28`, `r31:30`) are wholes of halves listed one by one, so the pair was kept and with it the clobbered half (`r28`, `r31`), and the semantics had no run of nearly any Hexagon call. Every theorem was silent there; the C was unchanged. Found instantiating the law the proofs took (`clobClosed`) on the models. A return now writes each clobbered register by the register file's own write (`clobWrites`), and the law is gone |
| conv | C28x | proof | twice | 0.16 | a call with a convention of its own (`FFC`, `Own [dp]`) was taken to change the stack pointer by what reads the convention (`callClobbers`: liveness, propagation), while framePass kept the stack pointer's offset across every call: one fact in two places that disagreed, and framePass's theorem held of no C28x function with such a call. No output changed (the C28x round trip the same). A call now returns with the stack pointer and sp0 as they were: `callClobbers` is the proved `Model.clobbersOf`, and `spKept` is proved of every model that passes `keptOk` (tests now) |
| conv | Hexagon | proof | twice | 0.16 | what a call of its own convention clobbers was worked out from the rows of the model at hand: the passes before storage had the model's, those after it `flatModel`'s (no rows), so on Hexagon the pair `r29_r28`, which meets the stack pointer `r29`, was kept by the one and changed by the other. The pipeline's theorem takes the two to agree (`clobOF`), false there. No output changed (only the C28x makes such calls, and its two agree). Found by a test of that premise written before proving it. The clobbers are now of the machine's rows, which `flatModel` keeps (`viewMach`), and the test is of both configurations |
| test | C28x | replace | assume | 0.9 | the comparison took the library's division, linked in with a function put back, for a call the C does not make |
| test | x86 | trip | assume | 0.1 | code pointers led to the original code |
| test | C28x | trip | undefined | 0.7 | program read bytes it never set |
| test | all | random | undefined | 0.8 | random programs read the padding of a struct they never set |
| test | all | prop | assume | 0.16 | the printer's property of arrays and records at fixed addresses asked that some access be printed as the notes' array, but its random addresses could make no access of a whole element there (about one case in a hundred, all of them bytes, words or off an element): the printer was right. Three whole elements of that array are now among the accesses |
| test | Thumb-2 | random | extent | 0.8 | the image given to the decompiler had no constants |
| test | C28x | random | undefined | 0.8 | random programs stored a call's result at an index the call changes |
| test | C28x | random | width | 0.8 | random programs shifted an `unsigned int`, which has 16 bits there |
| test | C28x | random | missing | 0.13 | a function printed as assembly calls a helper that its C writes as an operator (64-bit `%`): the test gave the linker no address for it |
| test | C28x | random | width | 0.8 | a stack argument read in halves by a function called through a pointer lost one |
| test | C28x | replace | twice | 0.9 | the replace test analysed other functions than the round trip, and so disagreed on what a function returns |
| test | C28x | replace | assume | 0.13 | a function whose results the 64-bit division helper leaves only in the caller's frame, and the helper, were tested as if the results were in registers |
| test | C28x | replace | unknown | 0.13 | a test that did not count (it read a value not known) still narrowed down where the result may be, and a later test that agreed was reported as differing |
| test | C28x | replace | name | 0.13 | the field a caller read of a direct call's results (`sub_x(...).r[1]`) was taken for the place of the whole result |
| test | C28x | replace | width | 0.13 | a result of 16 bits among several was compared with all its bits, sign-extended on the host |
| test | C28x | replace | name | 0.13 | a global low in memory, with a short name (`g_6`), had no address in the test's link |
| test | all | replace | order | 0.9 | a program just written could not be run: another thread had forked while it was open for writing (ETXTBSY) |
| test | all | replace | cost | 0.9 | one slow `anamorph replace` ended the whole run instead of counting as a result |
| test | Hexagon | trip | extent | 0.10 | the compiler's helpers were linked after the harness, whose end blanks the code after it: functions calling them analysed garbage, slowly |
| test | Hexagon | trip | extent | 0.10 | the image began at the code; the constants linked before it, jump tables among them, were not in it |
| test | Hexagon | trip | assume | 0.10 | 60_interrupt_shared's two stores in a row are one packet on Hexagon, which no interrupt comes between: the reference never ended |
| test | Hexagon | trip | assume | 0.10 | qemu-hexagon ran the program with interrupts a translated block at a time, and takes a signal only where one ends: the same place in a loop every time |
| test | Hexagon | trip | extent | 0.10 | sqrt was linked after the harness, which blanks it: musl's libm.a is empty, its functions are in libc.a |
| test | Hexagon | cpu | assume | 0.10 | the random packets took `dfmpyhh` alone, which has a value only after the partial products it rounds |
| test | x86 | trip | assume | 0.10 | an interrupt program's loop ended only when the timer came between two reads six loads apart; x86-64 takes interrupts where it likes, so a run often waited seconds and the reference ran out of its 20 (60_interrupt_shared, `t_twice`, 4 runs of 10 at gcc -Os); the earlier gates passed by luck |
| test | Thumb-2 | cpu | extent | 0.16 | the random instructions put a scaled index's address past the data area (a base at up to 188 bytes in, plus an index up to 15 shifted by 3): the IR read 0 there and the CPU what was beyond, a failure about one run in many (`ldrh.w [r0, r2, lsl #3]`). The index is now kept under 16 once shifted |
| test | C28x | trip | assume | 0.16 | the C28x round trip passed a pointer to a call through a pointer (`rt_call`, `through_pointers`) as the host's address cut to 32 bits, `(uint32_t)(uintptr_t)(p)`, not the C28x's (`ADDR`, as `on_host` makes every other pointer read as a number): the callee saw a wrong address. It hid where no callee read the register, and showed when option A's prototype kept `XAR4` a pointer variable up to an indirect call (`38_fnptr_filters`, `chan_state`). Each call's pointers are now its own function's. |
| test | C28x | read | assume | 0.16 | the IR's reference semantics (`IR/Eval.hs`, and the proofs' `Meaning.load`, `storeAt`) read a w-bit access as w/8 bytes at a, a + 1, ..., but the IR's addresses are in the ISA's units and the C28x's are 16-bit words: a 16-bit store at word a showed its high byte at word a + 1, and every theorem about the C28x's memory spoke of a machine that is not it (found generalising framePass step 3 to the C28x). Memory is now of cells of the ISA's unit (`Floats cp`, `stCell`) |
| test | C28x | read | assume | 0.16 | the proofs' semantics of a call (`Sem.Prog`'s `enterMem`) put the pushed return address at the callee's entry stack pointer, as on a stack growing down; on one growing up (the C28x: LCR writes RPC at SP, then adds 2) it is below it, in the push's cells: the callee's first local held the return address in the model and the cells below sp0 the caller's old bytes (found generalising framePass step 3 to stacks growing up). Now `raAt`: the push's cells between the caller's base and the entry stack pointer, either way |
| test | all | prop | assume | 0.16 | the test interpreter (`IR/Eval.hs`) gave an external call's event, and the values that stand for its results, every argument of the call: the callee's entry stack pointer (`@sp`) and the slot arguments (`stk.c`) too, where the semantics gives the real ones (`Sem.Prog`'s `realArgs`). Hidden while framePass dropped `@sp` before the passes (found keeping it, as the semantics reads it: propFrame's events differed) |
| conv | all | image | extent | 0.16 | a call through a register that holds a function's address (startup code: `ldr r3, =f; blx r3`) was given, while its target was still unknown, every stack argument any function of the program takes, and kept them once the address was known: a call of `f(void)` with two arguments, C that does not compile. Printed now with the arguments that function has (`Decompile.hs`, `declaredArgs`). The register arguments were never wrong. The class: what is assumed of an unknown callee is asked again when it is known. Test: "a call through a register that holds a function has that one's arguments" |
| print | all | image | extent | 0.16 | an access at a constant address was matched to a record that only an indexed access suggests, however far past it (up to 65536 records): the low byte of a 16-bit global printed as `rec_20000101[0x7f].f1`, and the record, declared for the indexed accesses only, was not declared: 65 functions of an image did not compile. No such match any more (`cfgWith`'s `ixb`), only to the records and arrays the notes give, which have a length. Test: "an address after some records is none of them" |
| test | Thumb-2, C28x | image | missing | 0.16 | the checks of an image's functions against its code (`roundtrip/functions.py`, `functions_c28x.py`) did not give the C the shared stack (`stack_`, `stack_sp`) that item 5 of the plan introduced: no function on it linked, 310 of an image's 595 were not tested and the C28x's test did not build. Seen only by the full gate, whose image rows are not in fast dev mode |
| pass | x86, all | replace | cost | 0.16 | propagation's check that no block reads a virtual register looked each read up in a list with one entry per assignment, not per name: quadratic in a function's length, 32 of 4490 replacements over 300 s (an image's 32 KB of zeros are thousands of `add [rax], al`) |
| struct | all | use | assume | 0.16 | a struct named after the field that points at it, with the field's offset in hex: before the start of its record (`[r30 - 8]`) the offset is negative, and `show` ended with an error of `showHex` |
| test | Thumb-2, x86 | replace | cost | 0.16 | the round trips' images had all ones for the libraries' blanked code, on Thumb-2 an instruction that goes on to the next (`mrc2`), and `replace.py` zeros for free space, instructions on both: functions of thousands of lines in every run, over 80 % of the time on Thumb-2; one seemed to read r1 after `memset`, printed with 64 bits of result |
| build | all | replace | missing | 0.16 | C on the shared stack (item 5) declares `stack_` and `stack_sp`, which `decompile` defines and no image has: `anamorph replace` of such a function did not link (an image's 370 of 595 functions; 12 of 24 tried that the version before replaced). Put back into an image a function has a frame of its own now (`Decompile.hs`, `prInImage`); refused, and said so, where an address of its stack arguments escapes, or of those it passes (`va_arg`) |
| print | all | random | missing | 0.16 | a record array named in the text and not declared: the formal printer sees an index the scan for the declarations (`stridedAccess`) does not. What the text names is declared now (`recordsIn`). Test: "a record its text names is declared" |
| conv | all | replace | assume | 0.16 | a function the notes name dropped out of the analysis: only those it does not find itself are given to the second analysis, and there another of them, which jumps into it, had it as a part of itself (`__aeabi_memset` and `memset`): "the analysis was not made for a function at". Now all are given if one is lost (`app/Cli/Analysis.hs`) |
| conv | Thumb-2, ARMv7-A, Hexagon, C28x | trip | missing | 0.11 | a result that only a call through a pointer is given was no result: `(*p)(b, f(a))`, where the caller copies it into the argument's register, and `(*p)(f(a), b)`, where it is there already and no instruction reads it; then the argument of `f` that only the result needs was lost too. A copy in an argument register at such a call is passed (`putFor`), and so is what a function leaves that wrote it for somebody (`leavesIn`), on the C28x also P, the low half of 64 bits. None in the two images; `62_stack_widths.c` has them now |
| conv | C28x | random | missing | 0.11 | a call through a pointer was not given the low half of a 64-bit argument (P) where the caller also kept it in its frame just before: a store of it counted as what it was computed for. At the stack pointer it is a copy for later now, as into a register |
| conv | all | proof | assume | 0.23 | a second value a function returns in a register the convention has for no result was lost, and nothing said so: `isResult` (Program.hs) took as results only the registers of the convention's results and its rare ones, so a caller that reads another one "is not reading something the function returned", and the C had 0 there (`liveAtEntry`, Decompile.hs). True of what compilers make (5 such reads in 100 sampled programs, none of a value the callee gave), not of code written by hand: `call two; add rax, rcx` was `rax + 0` in C. Found asking what the premise of the calls' text (`txs`, C.PrintLink) says of such a register: it does not hold there, as the spec lets the register have any value after the call. The invariant: after a call, each bit that reaches a result, a store, a test or another call is of a register the callee leaves alone or of one of the call's results; a check of each function, which the proof of the calls takes in place of `txs`. What a known callee changes and its caller reads, by bits, is a result now (`otherReads`); the check is still to be made, and a register the convention says is kept, which the callee changes all the same, is not seen before it. Tests: the two of `two` in test/FunctionsX86.hs, `x86/02_results_of_its_own.c` |
| print | x86 | trip | name | 0.23 | a flag read after the call that sets it (`call odd; jc`) is a variable of its own, and it was printed by its name in the IR, `cc.b`, without a declaration: no C. Hidden until a flag could be a result. Printed as `cc_b` now, and declared. The invariant: every variable of the printed C is an identifier and is declared, of which the C's model in Agda, where a name is any string, asks neither |
| pass | all | read | order | 0.23 | `trimBits` takes what is needed of no bit out of an expression, and stood after `foldTemps`, which by then had put the byte write into the sum that reads it: `rax + (uint8_t)((rcx & ~0xff) \| 5)`, and it does not look into a sum. The needless read stayed, as `rcx = 0` or a result nobody uses; no wrong value. Before the first dse of the variables now, where each value still has a statement of its own. Its theorem says that what is left runs alike, which a pass that does nothing meets too: no proof catches it, the test does (`rcx` must not be in the text; it had asked only for no second result) |
| conv | x86 | trip | assume | 0.23 | a register of which a function reads no bit that reaches anything was a parameter of it: `mov cx, dx` keeps the upper bits of `rcx`, and parameters were found by name (`paramsOf`). Harmless, until results were found by bits: such a parameter, passed on in a loop, made the callee return it (12 functions of 2695). Found by bits too now (`askedAtEntry`). The invariant: a parameter has a bit that matters at the entry, which is the checked liveness by bits asked there |
| build | all | use | missing | 0.23 | a module of `formal/hs` that `anamorph.cabal` does not name was compiled, and missing only when a program was linked. A warning that says it is an error now (`-Werror=missing-home-modules`), which is the invariant |
| test | all | read | assume | 0.16 | `replace.py` counted C that does not build as a refusal, and refusals pass: 813 of the 15965 replacements of the gate, many of them the missing `stack_sp` above; others call a function only known through a pointer, which the notes did not name on x86 and ARM. Build errors fail now, and the notes name every function |
| build | C28x | replace | assume | 0.16 | a function that only calls another with what it was given did not link: cl2000 also marks it as that one's other name (`.symalias`), and lnk2000 drops its code. Counted as a refusal since plan 0.9. `replace` says what it is now, and that `--opt_level=off` keeps the code (`bdHint`); `replace.py` does so |
| build | all | use | assume | 0.16 | `formal/check.sh` needs a UTF-8 locale to write Haskell with names outside ASCII, which a shell has and the flake's sandbox not: the flake's check failed. It sets one now |
| print | all | random | assume | 0.16 | a value was refused by the printer (`FW_REFUSED`, C that does not compile) where its typed form reads a variable its lowered one does not: `c ? sext(r) : r` stored at 16 bits is `r` lowered. The check was that every variable is declared, made of one expression and not of the function. The declarations count the typed values' variables now (`usedRegs`), and the check is gone. One of 96 builds of random programs on ARM; none of the corpus or the two images. Test: "a value reads what only its typed form does" |
| print | all | image | twice | 0.17 | a global that has a name and is a field of another one's struct too: a function that reads a part of it has it as a variable, and another one that writes the field then said that name without declaring it, so its C did not compile (`roundtrip/modules.py` on an image with notes). What a function may say by name was taken from all the functions, what it declares from itself. Now what may be said by name is a type of its own, made from what the function declares (`Declared`): the other functions' sizes in its place do not type-check |
| pass | all | random | name | 0.16 | a function that calls two others which take one stack slot at different widths crashed the decompiler ("a name at two widths"): the arguments shown at its calls, where its frame is on the shared stack, named the slot without its width. Named with it in the passes now, and plainly again for printing (`slotArg`, `slotPlain`); the error says the name and its widths (`widthsTwo`). 8 of 80 builds of random programs on ARM, 12 of 48 on the C28x; the corpus had no such function: `62_stack_widths.c` |
| pass | all | random | undefined | 0.16 | after a call through a pointer, what any function of the program leaves in its caller's slots was stored in the frame from variables never set (`got_m8`): C's call gives back one value. It wrote over locals, a wrong result. What such a call leaves stays in memory now, where the callee puts it (`leftBy`). 7 of 48 builds of random programs on the C28x |
| pass | all | random | assume | 0.11 | where the proved check refused a function its new variable names (`webs`), a variable with a pointer among its values was declared a pointer, whatever the others were: an integer kept in it went wrong |
| build | x86 | replace | assume | 0.16 | a function that takes a square root did not link: gcc keeps a call of `sqrt` for `errno`, and with `-ffreestanding` knows no `sqrt` at all. Compiled with `-fbuiltin -fno-math-errno` |
| lift | ARMv7-A | random | extent | 0.16 | a jump table of addresses was read up to its first case before the jump (clang's `continue` out of a switch in a loop): the cases after it were missing with nothing said, or with the first case one, the switch was a call through a pointer. Only a case after the table bounds it now (`switchTable`). 4 of 96 builds of random programs in A32, which the gate had none of; it has now |
| lift | Thumb-2, ARMv7-A | read | assume | 0.11 | `sdiv` and `udiv` were `a / b`, which C leaves undefined for a division by 0 (ARM gives 0) and for the least number by -1 (ARM gives it back): a compiler drops a later test for 0. The CPU properties skipped such a case as one the lifter leaves undefined. 27 divisions by a variable in one image; all 8 A32 builds of the program that has it now were wrong |
| test | C28x | replace | missing | 0.16 | `functions_c28x.py` finds where a function's results are by how its callers take them, and did not know one taken as a pointer (`XAR4 = (volatile uint16_t *)(ret_.r[2])`): the callee it stands in for gave 0 there, and the C under test handed the 0 on. A difference that was none (random program r927 at -Ooff); hidden while another register was 0 too |
| print | all | random | assume | 0.11 | a function with several results returns a struct, and a call of it through a pointer was printed with a type of one result: C passes the address of a large struct as an argument, so the callee stored its results through another argument. Nothing said so. Where its address is a value anywhere it is printed as assembly (`Addressed.hs`). 1 of 32 builds of random programs on x86-64, no function of the two images |
| test | C28x | trip | name | 0.17 | `run_c28x.py` given a program twice (`fast.sh`'s two patterns both have `51_fnptr_chain.c`) ran it twice at a time in one directory, and the two took each other's files: a harness error now and then. Each is run once now, in `run.py` too. No type holds it: the programs are a list of paths in Python; the invariant is one directory for one run |
| test | all | proof | assume | 0.23 | foldTemps's theorem asked of the configuration that what it gives any call as results (`lcResults`) is changed by that call whatever registers the call keeps (`rs-std`, for every `ks`): false of every configuration that gives a result, so the theorem said nothing of a program with one. The code is right (`mayChange`: only what the callee may change is returned). Found applying the theorems to a program (part 7), which is also what catches the class: a premise nobody has met. Now of each call, its target and what it keeps (`Gives`), and kept by every fold |
| test | all | proof | missing | 0.23 | the theorem of the whole pipeline did not say that a call returns the same: its conclusion was the events and the memory, and one that returned 0 for every function met it (no bug was found in the code by it). Each pass's relation had the registers; the chain kept of it only what was asked, `MemKept`. Found applying the theorem to a program whose one effect is the value it returns (part 7). A statement too weak type-checks: what catches the class is a use of it, here `Example.Versioned`'s `last-sum`, which the old conclusion cannot give. Now the end a pass must keep is one record (`SameEnd`), and memory alone is no longer one |
| test | all | read | missing | 0.23 | `formal/check.sh` checks the modules `Everything.agda` names and what they import, and that list is kept by hand: a module not on it, and imported by none, was in the repository unchecked and the check passed (three, for an hour; each had been checked alone). The invariant is of the check, not of a type: every module under `Anamorph/` is reached from a root (`formal/scripts/all_reached.py`, run by `check.sh`) |
