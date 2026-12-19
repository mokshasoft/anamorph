# [Hexagon] llvm-objdump drops the constant extender of compare-with-#-1-and-jump

Status: not yet filed. No existing issue found (searched llvm-project issues for
"hexagon disassembler immext", "hexagon cmp n1 extender", "hexagon extender
objdump" on 2026-12-18).

## In anamorph

- What is wrong: llvm-objdump drops the constant extender of Hexagon's
  compare-with-#-1-and-jump, and prints a wrong target.
- Tool: LLVM 21.1.8 (`llvm-mc`, `llvm-objdump`), as below.
- Reproduction: `repro.s`, run by this folder's flake (`nix run .` in this
  folder, "Reproduce with Nix" below). Run again here on 2026-12-19: LLVM
  21.1.8, the listing under "Actual" below, and the last line
  `BUG: the extender of the compare with -1 is dropped (expected jump:nt
  0x12345678 at 0x4)`, exit 1.
- How anamorph goes around it: its Hexagon decoder applies the extender as
  `Hexagon.td` says; `isa/hexagon/tools/hexagon_check.py` counts the
  packets that differ only so apart, and they are no failure (on the
  Hexagon branch, plan 0.10, section 3).
- Found: plan 0.10, section 3, by the decoder against llvm-objdump on random
  packets.
- Status: not filed (below).

## Where to file it

LLVM tracks bugs as GitHub issues: https://github.com/llvm/llvm-project/issues/new
(choose the bug report). Use the title above, paste everything from "Summary"
on as the body, and ask for the labels `backend:Hexagon` and `llvm:mc` (people
without triage rights cannot set labels; the title prefix `[Hexagon]` gets it
seen). Search https://github.com/llvm/llvm-project/issues once more just before
filing, in case someone reported it since.

## Reproduce with Nix

```sh
nix run .                                  # LLVM 21.1.8, as pinned in flake.lock
nix run . --override-input nixpkgs github:NixOS/nixpkgs/nixos-unstable   # a newer LLVM
```

It assembles `repro.s`, disassembles it, and ends with `BUG: ...` (exit 1)
while the extender is dropped, `FIXED: ...` once it is applied. The issue body
does not need this; without Nix, the two commands under "Reproducer" do the
same.

## Summary

The Hexagon disassembler ignores a constant extender (`immext`) in front of the
compare-with-minus-one-and-jump instructions (`J4_cmpeqn1_*`, `J4_cmpgtn1_*`,
including the `.new`-value forms). The branch target is printed from the low
bits of the encoded offset only, so the disassembly is wrong. llvm-mc assembles
the same instructions correctly, and the same packet with `#0` instead of `#-1`
disassembles correctly.

## Version

LLVM 21.1.8 (nixpkgs `llvmPackages.llvm`), `llvm-mc` and `llvm-objdump`.

## Reproducer

`n1.s`:

```asm
	.text
	.globl f
f:
	{ p0 = cmp.eq(r1,#-1); if (p0.new) jump:nt ##0x12345678 }
	{ p0 = cmp.eq(r1,#0);  if (p0.new) jump:nt ##0x12345678 }
	{ p1 = cmp.eq(r1,#-1); if (!p1.new) jump:t ##0x12345678 }
	{ p0 = cmp.gt(r2,#-1); if (p0.new) jump:nt ##0x12345678 }
	{ p0 = cmp.gt(r2,#-1); if (p0.new) jump:nt 0x40 }
	{ r1 = r0
	  if (cmp.eq(r1.new,#-1)) jump:nt ##0x12345678 }
	{ jumpr r31 }
```

```sh
llvm-mc -triple=hexagon -filetype=obj n1.s -o n1.o
llvm-objdump -d --no-show-raw-insn n1.o
```

## Actual

```
00000000 <f>:
       0: {     immext(#0x12345640)
       4:       p0 = cmp.eq(r1,#-0x1); if (p0.new) jump:nt 0xe0 <f+0xe0> }
       8: {     immext(#0x12345640)
       c:       p0 = cmp.eq(r1,#0x0); if (p0.new) jump:nt 0x12345680 <f+0x12345680> }
      10: {     immext(#0x12345640)
      14:       p1 = cmp.eq(r1,#-0x1); if (!p1.new) jump:t 0xf0 <f+0xf0> }
      18: {     immext(#0x12345640)
      1c:       p0 = cmp.gt(r2,#-0x1); if (p0.new) jump:nt 0xf8 <f+0xf8> }
      20: {     p0 = cmp.gt(r2,#-0x1); if (p0.new) jump:nt 0x60 <f+0x60> }
      24: {     r1 = r0
      28:       immext(#0x12345640)
      2c:       if (cmp.eq(r1.new,#-0x1)) jump:nt 0x104 <f+0x104> }
      30: {     jumpr r31 }
```

## Expected

Every extended jump goes to its packet's address plus `0x12345678`, as the
`#0` packet at `0x8` does (`0x8 + 0x12345678 = 0x12345680`). So the
packet at `0x0` should print `jump:nt 0x12345678`, the one at `0x10`
`0x12345688`, the one at `0x18` `0x12345690`, and the `.new`-value jump in
the packet at `0x24` `0x1234569c`. The unextended jump at `0x20` is right
(`0x20 + 0x40 = 0x60`).

## Likely cause

In `llvm/lib/Target/Hexagon/Disassembler/HexagonDisassembler.cpp`,
`fullValue()` applies the current extender only when the operand being decoded
is the instruction's extendable operand, and it tells that by the number of
operands decoded so far:

```cpp
  if (!Disassembler.CurrentExtender ||
      MI.size() != HexagonMCInstrInfo::getExtendableOp(MCII, MI))
    return Value;
```

The `#-1` of these instructions has no encoding bits. It is added by
`n1ConstDecoder`, which appends an immediate `-1` operand. If the generated
decoder adds it after the branch target (`brtargetDecoder` calls `fullValue`),
then when the target is decoded `MI.size()` is one less than its operand
index. The check fails and the extender is skipped without any error. This is
consistent with what is seen: only the `n1` forms are affected, and the `#0`
form of the same instruction (where the immediate is encoded) is not.

A fix could decode the `n1` operand in operand order, or have `fullValue`
compare against the operand's index rather than `MI.size()`. Not verified
against the generated `HexagonGenDisassemblerTables.inc`.

## How it was found

By Anamorph's Hexagon decoder (an independent, table-driven decoder generated
from `Hexagon.td`), compared word by word with llvm-objdump on 25,000 random
packets; 126 packets differed only in this way. Anamorph applies the extender
as the `.td` describes.
