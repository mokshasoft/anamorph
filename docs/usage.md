# Using Anamorph

`anamorph --help` lists every command. Addresses are in the ISA's
units (16-bit words for the C28x, bytes otherwise). The ISAs are `X86_64`,
`Thumb2` and `C28x`.

## Disassembling

```sh
cabal run -v0 anamorph -- disasm C28x   <image.bin> [--base 0xHEX] [--start 0xHEX]
cabal run -v0 anamorph -- disasm Thumb2 <image.bin> --base 0x08005000 --start <addr>
```

The C28x decoder never guesses an instruction's length: an opcode not in
its table prints as `.word 0xXXXX ; ???`, and the sweep goes on one word
later, so bad alignment shows as a run of `???`. Thumb-2 output uses
capstone's syntax; PC-relative literal loads are annotated with the loaded
value (`; =0x40004c00`).

## Decompiling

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

With `--out DIR` the functions come with `DIR/image.h`: the devices they
use, the CPU's instructions C has no word for (as CMSIS and TI name them),
and all prototypes. Each `DIR/0xADDR.c` then compiles on its own with the
CPU's compiler (`-I include` for `include/fwdec.h`).

What cannot be said in C is marked, never guessed: a function with an
instruction that is not modelled, or that changes stacks, is printed as
assembly in C (its C beside it, in `#if 0`); where that cannot be done it
keeps a `/* TODO */`; shapes not proven stay `goto`.

## Running the code: lifted

```sh
anamorph lifted C28x fw.bin --base 0x3d8000 --func 0x3e1234 --func ... --out lifted
```

prints the functions as C that does what the instructions do, one after
another, to be run where the CPU has no emulator (`docs/reversing.md` says
how). Without `--out` it is one file on stdout, which for a whole image takes
gcc gigabytes. With it there are `functions.h`, `tables.c` and a file for each
0x1000 addresses of code, `code_ADDR.c`; one that stays the same is not written
again, so `make` compiles only what changed. Each defines `PART`, its address:
with `__LINE__` it says which block runs (`BLOCK`, `roundtrip/lifted.h`).

## Notes: names, types, structs, comments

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
anamorph unclear g_9100                        # looked at and not understood; --undo takes it back
anamorph todo unclear                          # those, with their comments
anamorph orphans                               # entries the image has nothing for
```

```c
/* one channel's settings */
uint32_t read_channel(uint16_t index)
{
    return channels[index].gain;
}
```

`todo name` has the variables of functions without a name last, and says so:
nobody has read those functions yet, but it is all that is left. An empty
list says that everything has a name, not that it is understood; that is
what `unclear` is for.

A type that covers other globals hides them: an array given too many
elements, for one. `type` says so at once, for globals with notes of their
own and for accesses that are no element or field of the type, and `orphans`
says it of all types.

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

The first command about an image analyses all of it, which takes up to a
minute or two, and the first about all its functions decompiles them, on all
the processor's cores. Both are kept in the user's cache directory
(`~/.cache/anamorph`), for this image and this build of the tool, and after
that a command takes seconds, whatever changed in the notes. The directory
can be deleted at any time.

The tool rewrites the file after a change, and TOML comments in it are
lost: use `comment`. A key it does not know is an error, and so is a struct
or a type C cannot have, however it got into the file.

## Where a function's stack is

A stack slot is a C variable where the code only reads and writes it. Where
the frame's address is used, the frame is memory: an array of the function's
own (`frame[]`, with `sp0` the stack pointer on entry), or, where a function
may reach its caller's frame (one that walks over its stack arguments, as
`va_arg` does), a part of one stack that the program's functions share:

```c
extern uint8_t stack_[];
extern volatile uint32_t stack_sp;
uint32_t sp0 = stack_sp;  /* ... and why it is on the shared stack */
stack_sp = sp0 - 0x10;
```

Its callers are on it too, and every function of the program with a frame in
memory. `decompile` writes `stack.c`, which defines the two.

## One function replaced

A function's C can be changed and put back into the image; the rest of the
image stays as it is, bit for bit.

```sh
anamorph show read_channel > read_channel.c    # change it, keep its name
anamorph replace read_channel read_channel.c --out new.bin
anamorph replace read_channel read_channel.c --out new.bin --free 0x3f0000:0x800 -- -O2
anamorph checksum crc32 0x3d8000 0x7ff0 0x3dfff0   # one the image keeps: from, how many units, where
```

The function is compiled (GCC for x86 and ARM, in both of its instruction
sets, TI's cl2000 for the C28x, `hexagon-clang` for Hexagon), with the other
functions and the globals at their addresses in the image.
It goes over the original if it fits in what is only the original's (up to
the first instruction that other code runs too), else to the free space
given, with a jump where the original starts. It says which addresses
changed. Nothing is written when anything is not certain: when C cannot say
how the function is called or how it calls (arguments where no C compiler
puts them; on the C28x also a call through a pointer with arguments on the
stack), or when
the new code has variables of its own. Where a caller keeps a caller-save
register across the call, a few instructions before the new code save it and
put it back (ARM and C28x; refused on the others, and where the function has
arguments on the stack). An image has no shared stack: there the two
`extern` lines of a function on it (above; leave them as they are) become an
array of its own, and a function that walks over its stack arguments, or
calls one that does, is refused. The C must be correct where `int` has 16 bits, as
the printed C is.

Checksums that the image keeps of itself are in the notes (`sum16`, `sum32`
or `crc32`). `checksum` refuses one that the image does not have; `replace`
makes each right again, in their order, and without any says that one the
image keeps is wrong now.

A changed image that passes the tests (`roundtrip/replace.py`, see
`docs/development.md`) is not shown to be safe on a device: the tests know
no peripherals, no interrupts at random moments and no real time. Do not
run one on hardware that can do harm.
