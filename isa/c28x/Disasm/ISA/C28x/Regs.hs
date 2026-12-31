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
--  * @cmp.w@ (16 bits): the width, 16 or 32, of the last compare or
--    flag-setting result; @cmp.lhs@, @cmp.rhs@ (32 bits): its operands,
--    zero-extended. They give N and Z, as @lhs < rhs@ and @lhs == rhs@.
--  * @cmp.c@ (1 bit): the carry; after a subtraction, 1 for no borrow. It
--    is a flag of its own because loads, moves and logic set N and Z and
--    leave it. (@cmp.cnew@ holds the next one while a result that needs the
--    old one is stored.) A conditional branch is read from these
--    ("Disasm.ISA.C28x.Cond").
--  * @cmp.v@ (1 bit): the overflow flag, set until a condition tests it
--    (@cmp.vwas@ is what that condition saw); @cmp.ovc@ (16 bits, of which the
--    CPU has 6): the overflow counter, signed.
--  * @cmp.fl@, @cmp.fr@ (32 bits): the operands of the FPU's last compare, as
--    floats; they give its flags NF and ZF. (A value loaded is compared with
--    0.) @cmp.fi@: the value that NI and ZI are of, as an integer. @cmp.ftf@
--    (1 bit): the FPU's test flag. MOVST0 moves them to N and Z; then @cmp.w@
--    is 1 and @cmp.lhs@, @cmp.rhs@ are floats.
--  * @cmp.tc@ (1 bit): the test/control flag (TBIT).
--  * @sxm@ (1 bit): sign-extension mode; @pm@ (16 bits): the product shift;
--    @ovm@ (1 bit): overflow mode, in which ACC saturates; @arp@ (16 bits, of
--    which the CPU has 3): the auxiliary register that @*@ means, which is
--    the last one an access went through.
--  * @cmp.q@ (32 bits): scratch, for a result that is set after the registers
--    it is computed from; the index of a switch, from the load of the target
--    to the jump.
module Disasm.ISA.C28x.Regs
  ( r16, r32
  , acc, p, xt, t, sp, dp, ier, ifr, st1, dbgier, rpc
  , xar, ar, rh, stf, rb, rc
  , cmpFL, cmpFR, cmpFI, ftf
  , cmpW, cmpL, cmpR, cmpQ, cf, cfNew, vf, vfWas, ovc, tc, sxm, pm, ovm, arp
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

t, sp, dp, ier, ifr, st1, dbgier :: Reg 'W16
t = r16 "T"
dbgier = r16 "DBGIER"
sp = r16 "SP"
dp = r16 "DP"
ier = r16 "IER"
ifr = r16 "IFR"
st1 = r16 "ST1"

-- | The return address (LCR pushes the old one, LRETR jumps to it).
rpc :: Reg 'W32
rpc = r32 "RPC"

cmpFL, cmpFR, cmpFI :: Reg 'W32
cmpFL = r32 "cmp.fl"
cmpFR = r32 "cmp.fr"
cmpFI = r32 "cmp.fi"

ftf :: Reg 'W1
ftf = reg "cmp.ftf"

-- | The FPU registers R0H-R7H and the FPU's status register; RB, the
-- FPU's repeat block register.
rh :: Integer -> Reg 'W32
rh n = r32 ("R" ++ show n ++ "H")

-- (RC is ours: how many more times the block runs.)
stf, rb, rc :: Reg 'W32
rc = r32 "RC"
stf = r32 "STF"
rb = r32 "RB"

xar :: Integer -> Reg 'W32
xar n = r32 ("XAR" ++ show n)

ar :: Integer -> Reg 'W16
ar n = r16 ("AR" ++ show n)

cmpW, pm, ovc, arp :: Reg 'W16
arp = reg "arp"
ovc = reg "cmp.ovc"
cmpW = reg "cmp.w"
pm = reg "pm"

tc, sxm, cf, cfNew, vf, vfWas, ovm :: Reg 'W1
vf = reg "cmp.v"
vfWas = reg "cmp.vwas"
ovm = reg "ovm"
cf = reg "cmp.c"
cfNew = reg "cmp.cnew"
tc = reg "cmp.tc"
sxm = reg "sxm"

-- | The register file ('Disasm.IR.rmRegs'): every register the register
-- model names, at the width the lifter uses ('someReg').
registers :: [SomeReg]
registers = map someReg $
  ["ACC", "AL", "AH", "P", "PL", "PH", "XT", "T", "TL", "SP", "DP", "IER", "IFR", "ST1", "DBGIER", "RPC"]
  ++ concat [ ["XAR" ++ show n, "AR" ++ show n] | n <- [0 .. 7 :: Int] ]
  ++ [ "R" ++ show n ++ "H" | n <- [0 .. 7 :: Int] ] ++ ["STF", "RB", "RC"]
  ++ ["cmp.tc", "sxm", "pm", "ovm", "arp", "cmp.v", "cmp.vwas", "cmp.ovc", "cmp.w", "cmp.lhs", "cmp.rhs", "cmp.c", "cmp.cnew", "cmp.q"]
  ++ ["cmp.fl", "cmp.fr", "cmp.fi", "cmp.ftf"]

-- | The width of a register, by name.
regBits :: String -> Int
regBits n
  | n `elem` ["AL", "AH", "PL", "PH", "T", "TL", "SP", "DP", "IER", "IFR", "ST1", "DBGIER"] || take 2 n == "AR" = 16
  | n `elem` ["cmp.tc", "sxm", "ovm", "cmp.c", "cmp.cnew", "cmp.v", "cmp.vwas", "cmp.ftf"] = 1
  | n `elem` ["cmp.w", "cmp.ovc", "pm", "arp"] = 16
  | otherwise = 32

-- | A register by name, at its width.
someReg :: String -> SomeReg
someReg n = case regBits n of
  16 -> SomeReg (r16 n)
  1 -> SomeReg (reg n :: Reg 'W1)
  8 -> SomeReg (reg n :: Reg 'W8)
  _ -> SomeReg (r32 n)
