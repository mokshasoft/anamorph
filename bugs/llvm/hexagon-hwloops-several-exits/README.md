# [Hexagon] clang makes a loop with several exits a hardware loop of the wrong count

Status: not filed. Reproduced (2026-12-19), under qemu-hexagon.

## What is wrong

A loop `while (i != end) { ...; i += 2; if (n <= 1) return 1; n--; }`
whose `i` steps by 2 is made a hardware loop (`loop0`) with the count
`end / 2`, as if `i != end` were its only exit and `end` even. When `end`
is odd, `i` never equals it and the loop ends by its other exit; the
hardware loop stops it after `end / 2` turns instead, and the function
returns what the end of the loop returns. At -O1 and -Os; not at -O2 (which
lays the loop out otherwise), and not with `-mllvm
-disable-hexagon-hwloops`.

## Tool and versions

clang 21.1.8 for `--target=hexagon-unknown-linux-musl`, as the flake of the
Hexagon branch has it (`hexagon-clang`: nixpkgs' clang and lld 21.1.8 with
Qualcomm's musl sysroot 23.1.6); run under qemu-hexagon of qemu-user 11.1.2
(and the same with qemu 8.2.7 and 10.1.2).

## Reproduction

`repro.c`: `g` and the same C as `g_ref`, which is not optimised
(`optnone`); `main` compares them for `k` from 2 to 63 and prints `OK` or
`BUG`. With the Hexagon branch's dev shell (`nix develop`; here the store
paths of its `hexagon-clang` and qemu-user were called directly):

```sh
for v in "-O0" "-O1" "-O1 -mllvm -disable-hexagon-hwloops" "-O2" "-Os" "-Os -mllvm -disable-hexagon-hwloops"; do
  echo "== hexagon-clang $v"; hexagon-clang -std=c11 -static $v repro.c -o r.exe && qemu-hexagon ./r.exe
done
clang -std=c11 -O1 -fsanitize=undefined -fno-sanitize-recover repro.c -o rh && ./rh
```

```
== hexagon-clang -O0
0 of 62 differ: OK
== hexagon-clang -O1
g(5) = 0, expected 1
g(7) = 0, expected 1
g(9) = 0, expected 1
g(11) = 0, expected 1
g(13) = 0, expected 1
9 of 62 differ: BUG
== hexagon-clang -O1 -mllvm -disable-hexagon-hwloops
0 of 62 differ: OK
== hexagon-clang -O2
0 of 62 differ: OK
== hexagon-clang -Os
(the same 9 as -O1)
9 of 62 differ: BUG
== hexagon-clang -Os -mllvm -disable-hexagon-hwloops
0 of 62 differ: OK
```

and on the host, with UBSan (only unsigned arithmetic: nothing undefined):

```
0 of 62 differ: OK
```

`hexagon-clang -O1 -S repro.c` shows the count: `r0 = lsr(r2,#1)` with
`r2 = add(r0,#-2)`, that is `(k - 2) >> 1`, then `loop0(.LBB0_2,r0)`.

`t_parity.c` is the C that showed it, kept as it was decompiled: the same
compare, 384 of 1024 differ at -O1 and none with
`-mllvm -disable-hexagon-hwloops`. `repro.c` is its second loop, reduced.

## How anamorph goes around it

`roundtrip/run.py`, class `Hexagon`: `cflags_dec = ['-mllvm',
'-disable-hexagon-hwloops']`, for the decompiled C only (on the Hexagon
branch; the comment there says why).

## Found

Plan 0.10, section 3, by the Hexagon round trip (corpus program
`15_mutual_recursion` at -Os, function `t_parity`).
