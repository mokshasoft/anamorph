# Unicorn sometimes executes a read of a device twice

Status: not filed. Not confirmed as Unicorn's: no reproduction was kept, and
the record does not say which instruction or hook.

## What is wrong

Running a function of an ARM image under Unicorn, a read of a device
register (an address `roundtrip/functions.py` answers from its random
stream of device values) was sometimes made twice for one instruction,
depending on what the emulator had run before. The same function on a
new emulator read it once.

## Tool and versions

Unicorn, Python's `unicorn` from the flake's dev shell (`flake.nix`). The
version was not written down.

## Reproduction

None kept. To do: run one function that reads a device in a loop on one
`Uc` many times, with a read hook counting the calls per instruction, and
find what run before makes the count two.

## How anamorph goes around it

`roundtrip/functions.py`, `one`: a difference between the original and its
C counts only if it is there again on two new machines (`fresh`).

## Found

Plan 0.11, by the functions of a real image run beside their C
(`functions.py`), commit `4ca45e9`.
