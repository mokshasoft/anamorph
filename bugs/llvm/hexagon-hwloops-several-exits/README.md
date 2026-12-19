# [Hexagon] clang makes a loop with several exits a hardware loop of the wrong count

Status: not filed. Not confirmed: no reduced case was kept, and the C was
not checked for undefined behaviour that only the hardware loop would show.

## What is wrong

clang compiles a loop with several exits (a counter, a compare, a goto
out) to a Hexagon hardware loop (`loop0`) whose count is wrong, so the
program computes another result. Without hardware loops
(`-mllvm -disable-hexagon-hwloops`) the same C is right.

## Tool and versions

clang 21 for `--target=hexagon-unknown-linux-musl`: nixpkgs' clang, as
`hexagon-clang` in the flake of the Hexagon branch (plan 0.10, section 3).
The minor version was not written down.

## Reproduction

None kept. Where it showed: the round trip on Hexagon (`roundtrip/run.py
--arch hexagon`, on the Hexagon branch), corpus program
`15_mutual_recursion` compiled at -Os, function `t_parity`. Its decompiled
C, compiled with clang -O1 as `run.py` compiles `dec.c`, gave the wrong
result; at -O0, and at -O1 with hardware loops disabled, it was right.

To do: make that C again (it needs a build of anamorph on the Hexagon
branch), reduce it to a loop of a few lines, run it under qemu-hexagon at
-O1 with and without `-mllvm -disable-hexagon-hwloops`, and check it with
`-fsanitize=undefined` on the host before calling it clang's.

## How anamorph goes around it

`roundtrip/run.py`, class `Hexagon`: `cflags_dec = ['-mllvm',
'-disable-hexagon-hwloops']`, for the decompiled C only (on the Hexagon
branch; the comment there says why).

## Found

Plan 0.10, section 3, by the Hexagon round trip.
