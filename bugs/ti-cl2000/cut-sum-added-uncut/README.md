# cl2000 adds a 16-bit number to a 32-bit one cut to 16 bits as if it had not been cut

Status: not filed. Reproduced in the compiler's listing (2026-12-19); not
run, as there is no C28x here to run it on.

## What is wrong

`(uint32_t)(uint16_t)a + b`, with `a` of 32 bits and `b` of 16, is
compiled at -O0, -O1 and -O2 to `ADDU ACC,AR4` with all of `a` still in
ACC: the high half of `a` is not cleared, so `f(0x12345, 1)` gives
`0x12346`, not `0x2346`. Without optimisation (-Ooff) it is right.

## Tool and versions

TI's C2000 code generation tools, cl2000 22.6.1.LTS (the flake's
`c2000-cgt`, `isa/c28x/nix/c2000-cgt.nix`), with the options of
`roundtrip/run_c28x.py`.

## Reproduction

`repro.c`: `f` and a `main` that prints `OK` or `BUG`.

On the host, which says what the C means (and that it has no undefined
behaviour):

```sh
clang -std=c11 -O1 -fsanitize=undefined -fno-sanitize-recover repro.c -o host && ./host
```

```
f(0x12345, 1) = 0x2346, expected 0x2346: OK
```

For the C28x, with `CGT` the compiler (`nix build .#c2000-cgt`; here
`/nix/store/p9227x34d4yng2nznzgh7zcs889c89ha-ti-cgt-c2000-22.6.1.LTS`):

```sh
for o in off 0 1 2; do
  $CGT/bin/cl2000 -v28 -ml -mt --abi=eabi -O$o --c11 -I$CGT/include -n repro.c
  mv repro.asm repro.O$o.asm
  echo "== -O$o"; sed -n '/^||f||:/,/LRETR/p' repro.O$o.asm | grep -E '^\s+[A-Z]' | sed 's/;.*//'
done
```

```
== -Ooff
        ADDB      SP,#4
        MOV       *-SP[3],AR4
        MOVL      *-SP[2],ACC
        MOVU      ACC,*-SP[2]
        ADDU      ACC,*-SP[3]
        SUBB      SP,#4
        LRETR
== -O0
        ADDU      ACC,AR4
        LRETR
== -O1
        ADDU      ACC,AR4
        LRETR
== -O2
        ADDU      ACC,AR4
        LRETR
```

`a` comes in ACC and `b` in AR4 (TI's convention: 32 bits first). At -Ooff
`MOVU ACC,*-SP[2]` loads the low half of `a` alone, zero-extended; at -O0
to -O2 nothing clears AH before `ADDU`.

The program links for the C28x (`cl2000 ... -O2 -c repro.c`, then
`lnk2000 --abi=eabi --ram_model -i$CGT/lib repro.obj ../../../roundtrip/c28x.cmd -l
rts2800_ml_eabi.lib -o repro.out`), but there is no C28x or simulator here
to run it: on one it should print `BUG` at -O0 to -O2.

## How anamorph goes around it

`roundtrip/random_c.py`, `expr`: such a sum is written `a - ~b - 1`, which
is the same number.

## Found

Plan 0.13, section 4, by the C28x round trip of the random programs. It was
a `test` line of `anamorph.md` before this folder.
