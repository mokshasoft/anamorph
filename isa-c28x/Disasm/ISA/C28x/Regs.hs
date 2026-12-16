-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds #-}
-- | The C28x registers, each declared once with its width.
--
-- Real registers: ACC, P, XT, XAR0-7 are 32 bits; their halves AH/AL,
-- PH/PL, T/TL, the AR0-7 low halves, SP, DP and the interrupt
-- registers IER and IFR are 16 bits. (The overlap,
-- ACC = AH:AL and so on, is the register model's business:
-- 'Disasm.IR.rmOverlaps'.)
--
-- Virtual registers, which the lifter uses to carry state from one
-- instruction to the next:
--
--  * @cmp.w@ (8 bits): the width, 16 or 32, of the last compare or
--    flag-setting result; @cmp.lhs@, @cmp.rhs@ (32 bits): its operands,
--    zero-extended. They give N and Z, as @lhs < rhs@ and @lhs == rhs@.
--  * @cmp.c@ (1 bit): the carry; after a subtraction, 1 for no borrow. It
--    is a flag of its own because loads, moves and logic set N and Z and
--    leave it. (@cmp.cnew@ holds the next one while a result that needs the
--    old one is stored.) A conditional branch is read from these
--    ("Disasm.ISA.C28x.Cond").
--  * @cmp.tc@ (1 bit): the test/control flag (TBIT).
--  * @sxm@ (1 bit): sign-extension mode; @pm@ (8 bits): the product shift.
--  * @cmp.q@ (32 bits): scratch, for a result that is set after the registers
--    it is computed from; the index of a switch, from the load of the target
--    to the jump.
module Disasm.ISA.C28x.Regs
  ( r16, r32
  , acc, p, xt, t, sp, dp, ier, ifr, st1, rpc
  , xar, ar, rh, stf, rb
  , cmpW, cmpL, cmpR, cmpQ, cf, cfNew, tc, sxm, pm
  , someReg
  , registers
  ) where

import           Disasm.IR.Typed (Reg, SomeReg(SomeReg), W(W1, W16, W32, W8), reg)

r16 :: String -> Reg 'W16
r16 = reg

r32 :: String -> Reg 'W32
r32 = reg

acc, p, xt, cmpL, cmpR, cmpQ :: Reg 'W32
acc = r32 "ACC"
p = r32 "P"
xt = r32 "XT"
cmpL = r32 "cmp.lhs"
cmpR = r32 "cmp.rhs"
cmpQ = r32 "cmp.q"

t, sp, dp, ier, ifr, st1 :: Reg 'W16
t = r16 "T"
sp = r16 "SP"
dp = r16 "DP"
ier = r16 "IER"
ifr = r16 "IFR"
st1 = r16 "ST1"

-- | The return address (LCR pushes the old one, LRETR jumps to it).
rpc :: Reg 'W32
rpc = r32 "RPC"

-- | The FPU registers R0H-R7H and the FPU's status register; RB, the
-- FPU's repeat block register.
rh :: Integer -> Reg 'W32
rh n = r32 ("R" ++ show n ++ "H")

stf, rb :: Reg 'W32
stf = r32 "STF"
rb = r32 "RB"

xar :: Integer -> Reg 'W32
xar n = r32 ("XAR" ++ show n)

ar :: Integer -> Reg 'W16
ar n = r16 ("AR" ++ show n)

cmpW, pm :: Reg 'W8
cmpW = reg "cmp.w"
pm = reg "pm"

tc, sxm, cf, cfNew :: Reg 'W1
cf = reg "cmp.c"
cfNew = reg "cmp.cnew"
tc = reg "cmp.tc"
sxm = reg "sxm"

-- | The register file ('Disasm.IR.rmRegs'): every register the register
-- model names, at the width the lifter uses ('someReg').
registers :: [SomeReg]
registers = map someReg $
  ["ACC", "AL", "AH", "P", "PL", "PH", "XT", "T", "TL", "SP", "DP", "IER", "IFR", "ST1", "RPC"]
  ++ concat [ ["XAR" ++ show n, "AR" ++ show n] | n <- [0 .. 7 :: Int] ]
  ++ [ "R" ++ show n ++ "H" | n <- [0 .. 7 :: Int] ] ++ ["STF", "RB"]
  ++ ["cmp.tc", "sxm", "pm", "cmp.w", "cmp.lhs", "cmp.rhs", "cmp.c", "cmp.cnew", "cmp.q"]

-- | The width of a register, by name.
regBits :: String -> Int
regBits n
  | n `elem` ["AL", "AH", "PL", "PH", "T", "TL", "SP", "DP", "IER", "IFR", "ST1"] || take 2 n == "AR" = 16
  | n `elem` ["cmp.tc", "sxm", "cmp.c", "cmp.cnew"] = 1
  | n `elem` ["cmp.w", "pm"] = 8
  | otherwise = 32

-- | A register by name, at its width.
someReg :: String -> SomeReg
someReg n = case regBits n of
  16 -> SomeReg (r16 n)
  1 -> SomeReg (reg n :: Reg 'W1)
  8 -> SomeReg (reg n :: Reg 'W8)
  _ -> SomeReg (r32 n)
