# cl2000 with optimisation takes a signed product of a wider type, cut to 16 bits, as one that does not overflow

Status: not filed. Reproduced in the compiler's listing (2026-12-19); not
run, as there is no C28x here to run it on.

## What is wrong

`(int16_t)(5 * (int32_t)p) > 2` is compiled at -O0, -O1 and -O2 as
`p > 0`. The product is computed in 32 bits, where it does not overflow,
and then converted to `int16_t`. TI's manual says what that conversion
does (SPRU514Z, v22.6.0.LTS, section 6.1.1, J.3.5 "Integers"): "When an
integer is converted to a signed integer type which cannot represent the
value, the value is truncated (without raising a signal) by discarding the
bits which cannot be stored in the destination type; the lowest bits are
not modified." So for `p = 8192` the product is 40960, its low 16 bits are
-24576, and `f(8192)` is 0; `p > 0` gives 1. Without optimisation (-Ooff)
it is right.

## Tool and versions

cl2000 22.6.1.LTS (the flake's `c2000-cgt`), with the options of
`roundtrip/run_c28x.py`.

## Reproduction

`repro.c`: `f` and a `main` that prints `OK` or `BUG`.

On the host:

```sh
clang -std=c11 -O1 -fsanitize=undefined -fno-sanitize-recover repro.c -o host && ./host
```

```
f(8192) = 0, expected 0: OK
```

For the C28x (`CGT` as in `../cut-sum-added-uncut/README.md`):

```sh
for o in off 0 1 2; do
  $CGT/bin/cl2000 -v28 -ml -mt --abi=eabi -O$o --c11 -I$CGT/include -n repro.c
  mv repro.asm repro.O$o.asm
  echo "== -O$o"; sed -n '/^||f||:/,/LRETR/p' repro.O$o.asm | grep -E '^\s+[A-Z]' | sed 's/;.*//'
done
```

```
== -Ooff
        ADDB      SP,#2
        MOV       *-SP[1],AL
        MOVB      XAR6,#0
        MOV       T,*-SP[1]
        MPYB      ACC,T,#5
        CMPB      AL,#2
        B         ||$C$L1||,LEQ
        MOVB      XAR6,#1
        MOV       AL,AR6
        SUBB      SP,#2
        LRETR
== -O0
        MOVB      AH,#0
        CMPB      AL,#0
        B         ||$C$L1||,LEQ
        MOVB      AH,#1
        MOV       AL,AH
        LRETR
== -O1
        MOVB      AH,#0
        CMPB      AL,#0
        B         ||$C$L1||,LEQ
        MOVB      AH,#1
        MOV       AL,AH
        LRETR
== -O2
        MOVB      AH,#0
        CMPB      AL,#0
        MOVB      AH,#1,GT
        MOV       AL,AH
        LRETR
```

At -Ooff the product is made (`MPYB`) and its low half compared with 2; at
-O0 to -O2 `p` itself (in AL) is compared with 0. (The record said -O1 and
-O2; -O0 does it too.)

The program links for the C28x as the other folders' do; it was not run.

## How anamorph goes around it

`roundtrip/random_c.py`, `expr`: a wider sum or product of signed numbers
is computed unsigned and converted back, which is the same where there is
no overflow.

## Found

Plan 0.13, section 4, by the C28x round trip of the random programs. It was
a `test` line of `anamorph.md` before this folder.
