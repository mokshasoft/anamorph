# cl2000 adds a 16-bit number to a 32-bit one cut to 16 bits as if it had not been cut

Status: not filed.

## What is wrong

In a 32-bit sum of a 32-bit value cut to 16 bits and a 16-bit value,
cl2000 adds the 16-bit value to the whole 32 bits (`ADDU ACC,AR4` with all
of the 32-bit value still in ACC), so the bits above the cut are kept.

## Tool and versions

TI's C2000 code generation tools, cl2000 22.6.1.LTS (the flake's
`c2000-cgt`, `isa/c28x/nix/c2000-cgt.nix`), as `roundtrip/run_c28x.py`
calls it (`-v28 -ml -mt --abi=eabi -O<n> --c11`). At which levels was not
written down.

## Reproduction

Not run. `repro.c` is written from the record: the shape the random
programs avoid. Whether so small a function shows it is not known. With
the flake's compiler (`nix build .#c2000-cgt`):

```sh
cl2000 -v28 -ml -mt --abi=eabi -O2 --c11 --keep_asm -c repro.c
```

and read `repro.asm`: `f(0x12345, 1)` must return `0x2346`, and the sum
must not be made of all of `a`.

What showed it: the random programs of `roundtrip/random_c.py --seed 918
--count 12` as the script was before the change (`git show
ef5f0a8^:roundtrip/random_c.py`), in the C28x round trip
(`roundtrip/run_c28x.py`). Which program and function was not written
down.

## How anamorph goes around it

`roundtrip/random_c.py`, `expr`: such a sum is written `a - ~b - 1`, which
is the same number.

## Found

Plan 0.13, section 4, by the C28x round trip of the random programs. Before
this folder it was a `test` row of `docs/bugs-found.md`.
