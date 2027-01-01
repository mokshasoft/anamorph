# [Hexagon] A 16-bit CRC loop made polynomial multiplies loses its high byte

Status: not filed. Reproduced (2026-12-31), under qemu-hexagon.

## What is wrong

The bitwise loop of a reflected CRC-16 (`c = c & 1 ? 0xa001 ^ (c >> 1) : c >> 1`,
eight times a byte) is recognised by `HexagonLoopIdiomRecognitionPass`
(`hexagon-loop-idiom`) and replaced by two carry-less multiplies (`pmpyw`).
The eight turns also shift the upper byte of the CRC down; the replacement
keeps only the lower byte (`r4 = and(r4,#255)` before the first `pmpyw`),
so the result is wrong for every message whose CRC's upper byte is not 0 on
the way. At -Og, -O1, -O2 and -Os; right at -O0.

## Tool and versions

clang 21.1.8 for `--target=hexagon-unknown-linux-musl`, as anamorph's flake
has it (`hexagon-clang`), for V5, V60, V68 (the default) and V73 alike; run
under qemu-hexagon of qemu-user 11.1.2.

## Reproduction

`repro.c` computes the CRC-16/Modbus of `123456789`, whose published value
is 0x4b37. In the dev shell (`nix develop`):

```sh
for v in -O0 -O1 -O2 -Os; do
  hexagon-clang -std=c11 -static $v repro.c -o r.exe && echo "$v: $(qemu-hexagon ./r.exe)"
done
clang -std=c11 -O1 -fsanitize=undefined,address repro.c -o rh && ./rh
```

```
-O0: crc = 0x4b37, should be 0x4b37: ok
-O1: crc = 0x12c0, should be 0x4b37: BUG
-O2: crc = 0x12c0, should be 0x4b37: BUG
-Os: crc = 0x12c0, should be 0x4b37: BUG
```

and on the host, with the sanitizers (nothing undefined), and with gcc -O2:

```
crc = 0x4b37, should be 0x4b37: ok
```

`-S` shows the multiplies; `-mllvm -print-changed` the pass that makes them.
No option of 21.1.8 turns that pass off alone (tried: -fno-builtin,
-fno-unroll-loops, -disable-loop-idiom-vectorize-all, the memcpy idioms'
switches, -hexagon-noopt); `-Xclang -disable-llvm-passes` does with the rest.

## How anamorph goes around it

`roundtrip/run.py`, class `Hexagon`, `cc_bug`: decompiled C whose compiled
code has a `pmpyw` is compiled again without LLVM's passes, and the build's
line says so (2 of the corpus's 244: `18_crc8` and `19_crc16_modbus` at
-O0). The reference is not changed: compiled by the same clang at -O1 and up
its CRC is wrong too, and the decompiled C must do what it does.

## Found

Plan 0.16, by the Hexagon round trip of its full gate (`19_crc16_modbus`
-O0, `t_crc16`): the printer's C for the loop had become the plain one
the pass recognises.
