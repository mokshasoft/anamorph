# Anamorph

A layered, typed decompiler, written in Haskell. It lifts machine code to a
width-typed intermediate representation, runs meaning-preserving passes over
it (each checked by property tests against an interpreter), and prints C.

> **Warning:** nothing built from Anamorph's output is shown to be safe on a
> device, neither the decompiled C compiled again nor an image changed by
> `anamorph replace`: the tests know no peripherals, no interrupts at random
> moments and no real time. Do not run either on hardware that can do harm.

## The name

A compiler `c : C → B` forgets names, types and the shape of loops, so it has
no inverse; a decompiler `d : B → C` can only be a section up to behaviour:
`⟦c(d(b))⟧ = ⟦b⟧`, while `d(c(s)) ≠ s` in general. Compiling folds a tree of
statements into a flat list of instructions (a catamorphism); decompiling
unfolds it back (an anamorphism), hence the name. The round-trip tests check
the equation: for every program `s` of a corpus, with `b = c(s)`,
`⟦c(d(b))⟧(x) = ⟦b⟧(x)` on many inputs `x`. (More in `docs/structure.md`.)

## Supported architectures

- **x86-64**
- **ARM Thumb-2** (ARMv7-M, Cortex-M3)
- **ARM A32** (ARMv7-A, without VFP and NEON yet)
- **TI C28x** (TMS320F28x DSPs)
- **Qualcomm Hexagon** (V79 scalar, packets; without HVX, saturating and
  vector forms yet)

For each, the round trip passes on the whole test corpus at every
optimisation level (see `docs/development.md`, "Tests").

## Example

Your knowledge of an image lives in a notes file beside it (TOML, made by
`init`), not in edited C: names, types, structs, comments, modules. The C is
printed again from the image and the notes, so a newer decompiler loses none
of it.

```sh
anamorph init fw.anamorph.toml C28x fw.bin --base 0x3d8000
anamorph name sub_3e1234 read_channel          # a function, as it prints
anamorph name read_channel:AL index            # its parameter
anamorph name g_9000 channels                  # a global
anamorph struct channel 0x20 2:u16:gain 3:i16:offset
anamorph type channels 'struct channel[8]'
anamorph comment read_channel "one channel's settings"
anamorph show read_channel
```

```c
/* one channel's settings */
uint32_t read_channel(uint16_t index)
{
    return channels[index].gain;
}
```

A changed function can be put back into the image (`anamorph replace`); see
`docs/usage.md` for all commands.

## Install, build, run

Needs GHC 9.6 and cabal; the test tools (cross compilers, qemu) come with
`nix develop`.

```sh
./build.sh                                   # build, under a memory cap
cabal run -v0 anamorph -- decompile Thumb2 fw.bin --base 0x08005000 --func 0x08005120
cabal run -v0 anamorph -- disasm C28x fw.bin --base 0x3d8000
```

`nix build` gives the same executable as `result/bin/anamorph`.

## Documentation

- `docs/usage.md`: every command, the notes file, replacing a function.
- `docs/reversing.md`: from an unknown firmware to a new one that does the same:
  reading it, a rig that runs it (also without an emulator), comparing the two.
- `docs/development.md`: the source layout, the pipeline, the tests.
- `docs/structure.md`: what "correct" means for each layer, and why.
- `formal/TRUSTED.md`: what is proved in Agda, and what the proofs trust.
- `CHANGELOG.md`: what each plan added. `plans/`: what comes next.

## License

Copyright (C) 2026 Jonas Claeson.

Anamorph is free software: you can redistribute it and/or modify it under
the terms of the GNU Affero General Public License as published by the Free
Software Foundation, either version 3 of the License, or (at your option) any
later version. See `LICENSE`. Every source file carries the SPDX identifier
`AGPL-3.0-or-later`.

The C28x encoding table (`isa/c28x/tools/c28x_encodings.json`, and the code generated
from it) and the peripheral register names are facts transcribed from TI's
and ST's public manuals (SPRU430, the F2806x and STM32F1 reference manuals).
