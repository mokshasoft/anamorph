# [Hexagon] A store is not done after a conditional store that was not

Status: not filed. Reproduced (2027-01-01).

## What is wrong

After a conditional store whose condition is false, a later packet with a
store in slot 1 and something conditional in slot 0 (`if (p3) r20 =
sxtb(r10)`, or a compare and jump on its new predicate) does not do its
store, whatever its own condition is. Nothing is said.

Most likely the mark qemu keeps of a slot's cancelled store: it seems to be
cleared only at some packets, and looked at by others. (From the outside,
not from qemu's source.) With the first store done, without it, or with the
second packet's store alone, all is right.

Compiled code rarely meets it: an assembler puts a packet's only store in
slot 0. Random packets do, 1 of 600.

## Tool and versions

qemu-hexagon of qemu-user 11.1.2, as anamorph's flake has it.

## Reproduction

In the dev shell (`nix develop`):

```sh
hexagon-clang -std=c11 -static -O1 repro.c -o r.exe && qemu-hexagon ./r.exe
```

```
BUG: a = 1 (1), b = 1 (7)
```

## Who met it

The Hexagon lifter's property (`test/CpuHexagon.hs`), which runs 300 random
packets in one machine: now and then one differed that did not differ alone.
`test/cpu/oracle_hexagon.c` now does a conditional store before each packet,
which clears the mark.
