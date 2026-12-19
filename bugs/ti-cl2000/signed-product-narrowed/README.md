# cl2000 with optimisation narrows a signed product of a wider type and takes it as not overflowing

Status: not filed; to check first (below).

## What is wrong

With optimisation, cl2000 takes the low half of a signed product computed
in a wider type for a product of the narrow type that does not overflow:
`(int16_t)(5 * (int32_t)p) > 2` is compiled as `p > 0`. In C the product is
computed in 32 bits without overflow; converted to `int16_t` by keeping its
low 16 bits, for `p = 8192` it is -24576, and the comparison is false.

To check before filing: that conversion of a value out of range is
implementation-defined. If cl2000 saturates there, `p > 0` is right; the
commit that found it took it as keeping the low bits. What TI's manual
says of it was not looked up here.

## Tool and versions

cl2000 22.6.1.LTS (the flake's `c2000-cgt`), at -O1 and -O2, as
`roundtrip/run_c28x.py` calls it. Not at -O0 and without optimisation, as
far as the record says.

## Reproduction

Not run. `repro.c` has the expression of the record:

```sh
cl2000 -v28 -ml -mt --abi=eabi -O2 --c11 --keep_asm -c repro.c
```

`f(8192)` must return 0; in `repro.asm` the comparison must not be of `p`
with 0.

What showed it: `roundtrip/random_c.py --seed 918 --count 12` as it was
before the change (`git show b456f5b^:roundtrip/random_c.py`), in the C28x
round trip.

## How anamorph goes around it

`roundtrip/random_c.py`, `expr`: a wider sum or product of signed numbers
is computed unsigned and converted back, which is the same where there is
no overflow.

## Found

Plan 0.13, section 4, by the C28x round trip of the random programs. Before
this folder it was a `test` row of `docs/bugs-found.md`.
