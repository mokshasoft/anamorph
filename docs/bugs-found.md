# Bugs found so far, by place and by what found them

Wrong output, crashes and endless loops recorded in the commits and plans
0.1 to 0.8, and since. One line is one root cause, not one failing build. Features that
were missing (an instruction nobody had lifted) are lines of their own kind.
Classified by hand from the records; some could be put one row over.

Places: `lift` an architecture's decoder or lifter; `conv` what crosses a
call (parameters, results, clobbers, stack arguments, registers that
overlap); `pass` propagation, frames, control-flow graph, dead code;
`struct` ifs, loops, gotos; `print` the C printer; `simp` rewrite rules and
lowering; `build` putting C back into an image; `test` the test programs or harness.

Found by: `trip` a round trip, `random` a round trip of random C programs,
`prop` a property test, `cpu` random
instructions against a CPU, `survey` firmware output read or counted,
`read` reading the code, `image` the functions of a real image run beside
their C (`roundtrip/functions.py`, `functions_c28x.py`), `use` naming things in a real image, `type` a stronger type or a generated table,
`replace` a function of an image put back as its own C, compiled (`roundtrip/replace.py`),
`objdump` a decoder's listing against llvm-objdump's (`isa/armv7a/tools/a32_check.py`).

| Place | Arch | Found by | Bug |
|---|---|---|---|
| lift | x86 | trip | missing: 8/16-bit mul and div, rol by cl, btc, rep |
| lift | x86 | trip | overflow and parity flags had no value |
| lift | x86 | cpu | rotate flags |
| lift | x86 | cpu | xchg r32,r32 did not zero the upper half |
| lift | x86 | cpu | 16-bit bswap |
| lift | x86 | cpu | flags of add and sub read an operand already overwritten |
| lift | x86 | read | flags read the memory operand again after the store |
| lift | x86 | random | missing: the flags of adc and sbb (a branch on them read an unknown value) |
| lift | x86 | trip | after an unknown instruction, its other bytes were read as instructions |
| lift | Thumb-2 | prop | decoder took bit-field encodings that are undefined |
| lift | Thumb-2 | cpu | decoder took undefined MLA, STRH, SSAT, USAT |
| lift | Thumb-2 | survey | length of a jump table reached by a jump |
| lift | Thumb-2 | trip | condition of the last instructions of an IT block lost |
| lift | Thumb-2 | cpu | ldrd and ldm overwrote their base before the last load |
| lift | Thumb-2 | cpu | conditions without a value after ADDS and logic |
| lift | Thumb-2 | random | a return under an IT that gives back the frame (`itt cc; addcc sp, #4; popcc {.., pc}`) left the stack pointer two offsets on one path: the function came out as assembly |
| lift | ARMv7-A | cpu | a post-indexed load whose index register is the one it loads wrote the base back with the value loaded (the shared lifter; Thumb has no such form) |
| lift | ARMv7-A | trip | PUSH stored sp as it is after the push; A32's STMDB sp! may store it, as it was before (GCC's __aeabi_uldivmod passes where the remainder goes so) |
| lift | ARMv7-A | trip | missing: A32's jumps by a table (GCC's through whole addresses and by byte offsets, clang's through whole addresses in three forms) |
| lift | Thumb-2, ARMv7-A | prop | an unlifted ldm or stm whose base is written back read the register `r1!`, a name the register file does not have, so the base looked unread (the property that every name the lifter uses is a C identifier found it) |
| test | ARMv7-A | cpu | the evaluator took all 64 bits of an address where the IR means its low 32: a base plus a subtracted index (its negation) read far above memory |
| lift | C28x | type | SUBL loc32,ACC never matched its encoding |
| lift | C28x | read | fixed bits of an encoding's second word not checked |
| lift | C28x | trip | missing: about 50 instructions |
| lift | C28x | trip | carry not tracked |
| lift | C28x | trip | read-modify-write set no flags |
| lift | C28x | trip | RPT repeated only two instructions |
| lift | C28x | trip | MOVX TL left T as it was |
| lift | C28x | trip | MPY ACC,loc16,#16bit left T as it was |
| lift | C28x | trip | jump tables not followed |
| lift | C28x | read | a result that needs the old carry got the new one |
| lift | C28x | read | overflow mode ignored: ACC did not saturate |
| lift | x86 | random | 64-bit remainder alone had no value, and its name was printed |
| lift | Thumb-2 | random | data before a function read as the IT of its first instruction |
| lift | Thumb-2 | random | ADDW from pc at an address that is no multiple of 4 |
| lift | Thumb-2 | random | missing: LDR pc from a table of addresses |
| lift | C28x | random | repeated SUBCUL with a remainder in ACC (64-bit division) was unknown |
| lift | Hexagon | cpu | halves added (`add(Rt.L,Rs.H)`) were not sign-extended |
| lift | Hexagon | cpu | `cmpb.eq` against a constant is unsigned, `cmph.eq` signed, and an extended constant is compared whole |
| lift | Hexagon | cpu | a 16x16 product into a pair was not extended |
| lift | Hexagon | cpu | a predicate two compares write is their AND, for a `.new` read before the second one too |
| print | Hexagon | trip | register pairs were named `r31:30`, no C identifier: undeclared in the C once not the frame's own |
| test | Hexagon | trip | the compiler's helpers were linked after the harness, whose end blanks the code after it: functions calling them analysed garbage, slowly |
| pass | all | survey | a hardware loop took the end of the next loop of its counter laid out after its start, not its own (a loop laid out rotated) |
| lift | Hexagon | cpu | `rol` of a pair rotated 32 bits |
| lift | Hexagon | cpu | `Rd = vasrw(Rss,#u5)` (into one register: the low half of each word) gave the pair's low word |
| lift | Hexagon | trip | a load after a store in one packet read memory as before the packet: slot 1 runs first, and its store is seen |
| lift | Hexagon | trip | missing: jump tables (`jumpr` through a register was a tail call into the original code) |
| lift | Hexagon | trip | a jump table's length was read from the words after it: targets in the middle of packets split the function |
| pass | all | read | a constant that is an address of the function's own code (a loop's start, in sa0) was taken for another function when the code there calls one: the loop would become a tail call |
| lift | Hexagon | trip | a word inside a packet decoded as a packet of its own: a call read without its extender made code of a function a function, the jump to it a tail call |
| test | Hexagon | trip | the image began at the code; the constants linked before it, jump tables among them, were not in it |
| test | Hexagon | trip | clang 21's hardware loops miscompiled a decompiled loop with several exits: the C was right at -O0 |
| lift | Hexagon | cpu | `Rx += sfmpy(Rs,Rt)` whose sum is infinite: the rounding to odd tested TwoSum's error, infinity minus infinity, a NaN (no value in the IR) |
| print | all | trip | sp0 was read as 64 bits on every CPU but declared `uintptr_t`, 32 bits on a 32-bit one: `(sp0 - k) << 32` (a frame address into the high half of a pair) lost it |
| pass | all | trip | the switch from comparisons put every value of a block into the next without a bound: values that read each operand many times (`sfmpy:lib`, four in a row in the library's division) grew exponentially, out of memory |
| test | Hexagon | trip | 60_interrupt_shared's two stores in a row are one packet on Hexagon, which no interrupt comes between: the reference never ended |
| test | Hexagon | trip | qemu-hexagon ran the program with interrupts a translated block at a time, and takes a signal only where one ends: the same place in a loop every time |
| test | Hexagon | trip | sqrt was linked after the harness, which blanks it: musl's libm.a is empty, its functions are in libc.a |
| lift | Hexagon | trip | missing: `sffixupn`, `sffixupd`, `sffixupr` (the library's division and square root of singles) |
| pass | all | trip | a call read in data (outside known code) into the middle of a known function made a function there: the function's own jump to it became a tail call, and what follows was lost (Hexagon's constants come before its code, and nearly every word of them decodes) |
| test | Hexagon | cpu | the random packets took `dfmpyhh` alone, which has a value only after the partial products it rounds |
| lift | Hexagon | cpu | `sfmpy` `:lib` and `:scale` with a product of zero left an Rx that is a NaN as it was: the CPU makes its own NaN |
| lift | Hexagon | cpu | `Rx += sfmpy(Rs,Rt,Pu):scale` with a product of zero left Rx unscaled |
| lift | C28x | replace | a jump table with a move between its comparison and its branch was a jump through a pointer |
| lift | all | objdump | reading an image at an address far above it (one computed below 0) crashed: the offset became a negative index |
| conv | all | trip | an instruction not lifted read nothing: parameters lost |
| conv | x86 | trip | partial register writes became parameters |
| conv | x86 | trip | stack arguments pushed before a call taken for saves |
| conv | all | trip | second result register dropped |
| conv | all | trip | called through a pointer: result dropped, parameters lost |
| conv | x86 | trip | stack arguments 16 bytes off |
| conv | all | trip | every call said to change all caller-save registers |
| conv | C28x | prop | result widened to ACC when the caller read AL |
| conv | C28x | read | helper calls (FFC) had no results |
| conv | C28x | survey | AL read after a write to ACC gave the old AL |
| conv | all | survey | parameters and results justified each other |
| conv | all | survey | a parameter that only reached a callee's stack was lost |
| conv | all | prop | result passed on from a callee lost behind a pointer |
| conv | Thumb-2 | trip | stack arguments of a callee with its frame in memory |
| conv | Thumb-2 | trip | 64-bit value for a 32-bit argument through a pointer |
| conv | C28x | trip | a callee writing half a register changed all of it |
| conv | C28x | trip | data page a callee leaves unknown |
| conv | C28x | trip | ACC:P results and the struct address in XAR6 unknown |
| conv | C28x | trip | stack arguments of calls through pointers |
| conv | C28x | survey | FFC said to push a return address |
| conv | all | read | address of a read kept only for its effect was no parameter |
| conv | x86, C28x | trip | float on the stack declared as one by the callee only |
| conv | x86, C28x | trip | float lost in a call through a pointer |
| conv | Thumb-2 | image | a push that only makes room was a use of the register, so r3 and all before it became parameters, and results of what was called before |
| pass | all | trip | a read put back into the expression that uses it could change places with another read, or be skipped behind `&&` |
| conv | all | trip | parameters and results were looked for again in every function each round, and after every call past the point where nothing of its result was left: 12 s for 1 KB |
| print | all | image | a function that changes stacks was printed as C that does something else, an instruction not lifted as a comment |
| conv | C28x | image | a function that changes stacks was given results, as if it returned to its caller |
| print | all | read | variables were not volatile: a wait for an interrupt handler or another task never ended when compiled again |
| conv | Thumb-2, C28x | image | what an earlier call left in a register was passed on as an argument, and returned |
| pass | x86 | random | jump table read past its end: the next table, or functions, as cases |
| conv | Thumb-2 | random | results in r2 and r3 (the remainder of a 64-bit division) lost |
| conv | all | random | stack arguments of a call through a pointer lost when the frame is in memory |
| conv | Thumb-2 | random | a stack argument in place of a register the function does not use |
| conv | C28x | random | the low half of a 64-bit argument, in P, not passed through a pointer |
| conv | all | random | all callers said to be known of a function whose address is in a table |
| conv | Thumb-2, C28x | random | half of a 64-bit result lost when the function is called through a pointer |
| conv | C28x | random | the low half of a 64-bit sum not passed through a pointer, as its carry is read |
| conv | C28x | random | results a helper leaves in the slots its stack arguments came in |
| pass | x86 | trip | loop header taken for a function |
| pass | x86 | trip | label outside the function |
| pass | x86 | trip | negative frame offset read as unsigned |
| pass | x86 | trip | assignments in both branches deleted |
| pass | all | prop | copies of flags broken by dead-store elimination |
| pass | x86 | trip | expressions doubled at each step: no end |
| pass | x86 | trip | frame sized without accesses through pointers |
| pass | x86 | trip | frame pointer set after an early return lost |
| pass | x86 | trip | register read before written was undefined in C |
| pass | all | prop | core variable dropped across a helper call |
| pass | Thumb-2 | survey | gotos to labels never defined |
| pass | Thumb-2 | trip | frame register restored in the epilogue kept the frame in memory |
| pass | C28x | survey | modes trusted after an instruction not lifted |
| pass | C28x | trip | flag without a dot in its name lost |
| pass | C28x | trip | device register read once per use of its flag |
| pass | C28x | trip | slot used at two widths made the frame memory |
| pass | Thumb-2 | prop | flags that read each other copied for ever |
| pass | C28x | survey | control register's value carried to a later read |
| pass | all | read | slot read only by a block's branch not counted |
| conv | C28x | use | interrupt handlers not found, though the program writes their addresses to the vector table |
| conv | C28x | use | tasks not found, whose addresses a function is given, and so all that only they call without a caller |
| conv | C28x | use | the second half of a branch taken for a call, in code that nothing was known to reach |
| print | C28x, Thumb-2 | use | a function's address printed as a number, so that its name did not show |
| conv | C28x | use | two arguments of 16 bits printed as one of 32 |
| print | all | read | an array's name is a macro in the C, and a struct's field with that name did not compile |
| print | all | read | a function with a name that is called but not printed was declared by its old name |
| print | all | use | a name refused because a struct has a member of that name |
| conv | C28x | use | a jump table printed as a call through a pointer, where the comparison jumps to it |
| print | all | use | an array of numbers could not be said to be one: a message buffer printed as a variable for each byte |
| conv | C28x | use | erased flash taken for functions: data read as a call led there |
| conv | all | replace | a caller that keeps a caller-save register across a call (its compiler saw the callee) was not seen to need the callee as it is |
| conv | C28x | replace | TI's calling convention: values of 32 bits and pointers first, those of 16 in what is left, then the stack; it was taken as AL, AH or ACC and no stack |
| conv | C28x | random | a function called through a pointer, whose 64-bit result came from a call in a block of its own before a return that other ways reach too, was taken to return 32 bits |
| conv | C28x | random | the low half of a 64-bit argument, in P, copied to another register before a call through a pointer, was taken as used up and not passed |
| conv | all | replace | the parameters of a function nobody calls were not checked against the calling convention |
| pass | all | use | missing: code that is copied before it runs, at the address where it runs |
| pass | C28x | use | a crash: whether a device is at an address was asked of an access smaller than an address unit |
| pass | C28x | random | a value unknown in one case only was dropped whole, its register printed |
| pass | C28x | random | a register stored in the frame and never loaded back was taken for the save of a callee-saved one and left out, though the frame's address was known and a pointer read the slot (a local array) |
| pass | C28x | read | a call through XAR7 just before a return was taken for an FFC helper's return (`LB *XAR7`), and left out |
| struct | x86 | prop | failing && fell out of the || after it |
| struct | all | prop | break and goto out of a loop confused |
| print | x86 | trip | C narrower than the IR: shifts and products cut |
| print | all | prop | parentheses of a statement expression dropped |
| print | all | prop | -- printed for the negative of a negative constant |
| print | all | prop | shift guard compared the count as signed |
| print | all | prop | -2^31 printed as a negated literal |
| print | x86 | trip | constant shift past its C type |
| print | all | prop | 64-bit shift said to fit 32 bits |
| print | all | prop | wide unsigned literal said to fit 32 bits |
| print | C28x | survey | struct defined twice in one file |
| print | Thumb-2 | trip | global whose address alone is used not declared |
| print | Thumb-2, C28x | random | an array index wider than an address kept its upper bits |
| print | C28x, Thumb-2 | read | a device register printed the same whatever part of it was accessed |
| print | C28x, Thumb-2 | read | an offset into a device was scaled by the size of its struct |
| print | Thumb-2 | read | bit-band alias: the byte of the bit counted twice |
| print | C28x | replace | int has 16 bits on the C28x: arithmetic printed for one of 32 overflowed or wrapped where TI's compiler compiles it |
| print | C28x | replace | a call through a pointer had no prototype: its arguments went where C's default promotions put them, not in the registers they are in |
| print | C28x | replace | a signed value of 8 bits was a cast to int8_t, which TI's compiler does not have (the round trip defined it away) |
| print | all | prop | a compiler may make one operation of a multiplication and an addition of floats, which the machine rounds apart |
| simp | all | read | rewrite rules dropped a sign extension |
| simp | all | cpu | rewrite loop on 2^(w-1) |
| simp | all | prop | sub-byte load lowered without a mask |
| simp | all | prop | merged shift count did not fit its width |
| build | C28x | replace | no runtime library was linked, so a function that divides could not be put back |
| build | Thumb-2 | replace | a function was put back that a caller relies on to leave a register alone, as the caller was code no known function contains (reached through a pointer): only callers known as functions were asked |
| test | C28x | replace | the comparison took the library's division, linked in with a function put back, for a call the C does not make |
| test | x86 | trip | code pointers led to the original code |
| test | C28x | trip | program read bytes it never set |
| test | all | random | random programs read the padding of a struct they never set |
| test | Thumb-2 | random | the image given to the decompiler had no constants |
| test | C28x | random | random programs stored a call's result at an index the call changes |
| test | C28x | random | random programs shifted an `unsigned int`, which has 16 bits there |
| test | C28x | random | TI's compiler, without optimisation, compares a widened unsigned number as signed |
| test | C28x | random | TI's compiler adds a number of 16 bits to one of 32 cut to 16 as if it had not been cut (`ADDU ACC,AR4` with all of it in ACC) |
| test | C28x | random | TI's compiler, with optimisation, takes the low half of a signed product of a wider type for a product of that width that does not overflow (`(int16_t)(5 * (int32_t)p) > 2` as `p > 0`) |
| test | C28x | random | a function printed as assembly calls a helper that its C writes as an operator (64-bit `%`): the test gave the linker no address for it |
| test | C28x | random | a stack argument read in halves by a function called through a pointer lost one |
| test | C28x | replace | the replace test analysed other functions than the round trip, and so disagreed on what a function returns |
| test | C28x | replace | a function whose results the 64-bit division helper leaves only in the caller's frame, and the helper, were tested as if the results were in registers |
| test | C28x | replace | a test that did not count (it read a value not known) still narrowed down where the result may be, and a later test that agreed was reported as differing |
| test | C28x | replace | the field a caller read of a direct call's results (`sub_x(...).r[1]`) was taken for the place of the whole result |
| test | C28x | replace | a result of 16 bits among several was compared with all its bits, sign-extended on the host |
| test | C28x | replace | a global low in memory, with a short name (`g_6`), had no address in the test's link |
| test | all | replace | a program just written could not be run: another thread had forked while it was open for writing (ETXTBSY) |
| test | all | replace | one slow `anamorph replace` ended the whole run instead of counting as a result |
| test | x86 | trip | an interrupt program's loop ended only when the timer came between two reads six loads apart; x86-64 takes interrupts where it likes, so a run often waited seconds and the reference ran out of its 20 (60_interrupt_shared, `t_twice`, 4 runs of 10 at gcc -Os); the earlier gates passed by luck |
| build | x86-64 | replace | the linker put `.text` where its constants' alignment allowed, after the address asked for: the jump went to padding |
| build | all | replace | C whose prototype was not the image's (another return, other parameters) was built and put in, passing them otherwise |
| build | all | random | C that declared a function it calls otherwise than the image has it was built: printed with an analysis that knew one caller more, it said `fw_ret` (returned in memory) for a function that returns one register, and called it with its arguments in the wrong registers |
| conv | x86-64, Thumb-2 | random | stack parameters counted as where C puts them at any offset: a function that reads only its second stack argument, declared with one, gets it where C puts the first |
| pass | Thumb-2 | random | a target in the table of addresses of a switch was taken for a function only reached through the data (plan 0.13, section 1): its function was cut in two, and the whole program crashed |
| conv | Thumb-2, C28x | image, replace | the guess that a function whose callers are not all known returns a pair (r0:r1, ACC:P) took one way to its return that leaves one as enough: on its other ways what a callee left in the second register was returned, and the guess, taken as a read at its return, made those callees return the second register alone, printed as their C value. Now a way that leaves a callee's second register rules the pair out, the guess reaches only callees that leave a pair themselves, and the second register read alone is the pair after a function that leaves one, else no result (shown when plan 0.13 section 1 made functions of code pointers in data) |
| conv | Thumb-2 | image | a register compared just before the return, the flag tested by the branch to it, was taken for the high half of a result left for the caller: the flags were skipped as readers, tested or not |
