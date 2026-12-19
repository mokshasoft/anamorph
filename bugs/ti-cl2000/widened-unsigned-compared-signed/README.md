# cl2000 without optimisation compares an unsigned number widened to a signed type as if it were signed

Status: not filed. Reproduced in the compiler's listing (2026-12-19); not
run, as there is no C28x here to run it on.

## What is wrong

`(int32_t)x > 5`, with `x` a `uint16_t`, is compiled without optimisation
(-Ooff) to a 16-bit compare of `x` with 5 and a signed condition (`LEQ`),
so `x = 0x8000` counts as -32768 and `f(0x8000)` gives 0. `(int32_t)x` is
32768, so it must be 1. At -O0 to -O2 the condition is the unsigned one
(`LO`, `HIS`), and right.

## Tool and versions

cl2000 22.6.1.LTS (the flake's `c2000-cgt`), at -Ooff, with the options of
`roundtrip/run_c28x.py`.

## Reproduction

`repro.c`: `f` and a `main` that prints `OK` or `BUG`.

On the host:

```sh
clang -std=c11 -O1 -fsanitize=undefined -fno-sanitize-recover repro.c -o host && ./host
```

```
f(0x8000) = 1, expected 1: OK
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
        MOVB      AL,#0
        MOV       AH,*-SP[1]
        CMPB      AH,#5
        B         ||$C$L1||,LEQ
        MOVB      AL,#1
        SUBB      SP,#2
        LRETR
== -O0
        MOVB      AH,#0
        CMPB      AL,#6
        B         ||$C$L1||,LO
        MOVB      AH,#1
        MOV       AL,AH
        LRETR
== -O1
        MOVB      AH,#0
        CMPB      AL,#6
        B         ||$C$L1||,LO
        MOVB      AH,#1
        MOV       AL,AH
        LRETR
== -O2
        MOVB      AH,#0
        CMPB      AL,#6
        MOVB      AH,#1,HIS
        MOV       AL,AH
        LRETR
```

`LEQ` is the signed "less or equal" of SPRU430, the condition cl2000 uses
for signed comparisons; `LO`/`HIS` are the unsigned ones it uses at -O0 and
above for the same C.

The program links for the C28x as the other folders' do; it was not run.

## How anamorph goes around it

`roundtrip/random_c.py`, `compared`: an operand of a comparison is not a
plain conversion to a wider signed type; it is written
`(int32_t)((uint32_t)(e) + 1u)` and the like.

## Found

Plan 0.8, by the C28x round trip of the random programs. It was a `test`
line of `anamorph.md` before this folder.
