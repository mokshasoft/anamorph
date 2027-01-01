# [Hexagon] Two loads nobody reads are put in one packet with overlapping registers

Status: not filed. Reproduced (2027-01-01), under qemu-hexagon.

## What is wrong

Two volatile loads whose values are not used, one of 16 bits and one of 64,
are given the registers `r0` and `r1:0` and put in the same packet. A packet
that writes a register twice is invalid: the CPU refuses it, and so does
LLVM's own disassembler (`<unknown>`). At -Og, -O1, -O2 and -Os; not at -O0,
and not with `-mno-packets`.

```
loads:
	{
		jumpr r31
		r0 = memuh(r0+#0)
		r1:0 = memd(r1+#0)
	}
```

## Tool and versions

clang 21.1.8 for `--target=hexagon-unknown-linux-musl`, as anamorph's flake
has it (`hexagon-clang`), for V5, V60, V68 (the default) and V73 alike; run
under qemu-hexagon of qemu-user 11.1.2.

## Reproduction

`repro.c` makes the two loads and prints `ok`, or `BUG` from the handler of
the signal. In the dev shell (`nix develop`):

```sh
for v in -O0 -Og -O1 -O2 -Os '-O1 -mno-packets'; do
  hexagon-clang -std=c11 -static $v repro.c -o r.exe && echo "$v: $(qemu-hexagon ./r.exe)"
done
clang -std=c11 -O1 -fsanitize=undefined,address repro.c -o rh && ./rh
```

```
-O0: ok
-Og: signal 4: BUG
-O1: signal 4: BUG
-O2: signal 4: BUG
-Os: signal 4: BUG
-O1 -mno-packets: ok
```

and on the host, with the sanitizers: `ok`.

## How anamorph goes around it

`roundtrip/run.py`, class `Hexagon`, `cc_bad_packet`: decompiled C whose
compiled code has a packet llvm-objdump does not know is compiled again with
`-mno-packets`, and the build's line says so.

## Found

Plan 0.16, by random programs on Hexagon (seeds 20270203, 20270206 and
20270211 at -O0): the decompiler keeps a load of memory as volatile where
nothing reads its value.
