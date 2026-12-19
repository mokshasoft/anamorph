# cl2000 without optimisation compares an unsigned number widened to a signed type as if it were signed

Status: not filed.

## What is wrong

Without optimisation, cl2000 compares `(long)x`, where `x` is unsigned, with
a constant as if `x` were signed. On the C28x `unsigned int` has 16 bits
and `long` 32, so `(long)x` is never negative; for `x = 0x8000` it is
32768, not -32768.

## Tool and versions

cl2000 22.6.1.LTS (the flake's `c2000-cgt`), without optimisation, as
`roundtrip/run_c28x.py` calls it. Whether that was `-Ooff` or `-O0` (both
are among `run_c28x.py`'s levels) the record does not say.

## Reproduction

Not run. `repro.c` is written from the record (the plan of the time
names no program):

```sh
cl2000 -v28 -ml -mt --abi=eabi -Ooff --c11 --keep_asm -c repro.c
```

`f(0x8000)` must return 1; in `repro.asm` the comparison must not be a
signed one of the 16-bit `x`.

## How anamorph goes around it

`roundtrip/random_c.py`, `compared`: an operand of a comparison is not a
plain conversion to a wider signed type; it is written
`(int32_t)((uint32_t)(e) + 1u)` and the like.

## Found

Plan 0.8, by the C28x round trip of the random programs. Before this folder
it was a `test` row of `docs/bugs-found.md`.
