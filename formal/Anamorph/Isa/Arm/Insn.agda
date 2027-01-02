-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: COMPILE pragmas; formal/check.sh refuses what --safe would.)
--
-- ARM's instructions once decoded, A32's and Thumb-2's alike: what the
-- spec (Anamorph.Isa.Arm.Spec) gives a meaning and the lifter
-- (Anamorph.Isa.Arm.Lift) statements.
module Anamorph.Isa.Arm.Insn where

open import Haskell.Prelude hiding (Eq)

data Rn : Set where
  R0 R1 R2 R3 R4 R5 R6 R7 R8 R9 R10 R11 R12 SP LR PC : Rn
{-# COMPILE AGDA2HS Rn #-}

-- | The conditions, in the order of their codes (0 to 14).
data Cond : Set where
  CEq CNe CCs CCc CMi CPl CVs CVc CHi CLs CGe CLt CGt CLe CAl : Cond
{-# COMPILE AGDA2HS Cond #-}

data ShiftK : Set where
  Lsl Lsr Asr Ror : ShiftK
{-# COMPILE AGDA2HS ShiftK #-}

-- | The second operand: a constant, with the carry a rotated one leaves; a
-- register; one shifted by a constant (lsr #32 as 32, never ror #0, which
-- is the next); rotated by one through the carry; or shifted by the low
-- byte of another.
data Op2 : Set where
  Imm   : Integer → Maybe Bool → Op2
  Plain : Rn → Op2
  ByImm : Rn → ShiftK → Integer → Op2
  Rrx   : Rn → Op2
  ByReg : Rn → ShiftK → Rn → Op2
{-# COMPILE AGDA2HS Op2 #-}

data Dp : Set where
  OAnd OEor OSub ORsb OAdd OAdc OSbc ORsc OOrr OMov OBic OMvn : Dp
{-# COMPILE AGDA2HS Dp #-}

-- | How much a load or a store moves.
data Size : Set where
  SByte SHalf SWord : Size
{-# COMPILE AGDA2HS Size #-}

-- | [rn, #o], [rn, #o]! and [rn], #o: whether the sum is the address, and
-- whether it is written back.
data Mode : Set where
  Off Pre Post : Mode
{-# COMPILE AGDA2HS Mode #-}

-- | The base, whether the offset is added (else subtracted), the offset.
data Addr : Set where
  At : Rn → Bool → Op2 → Mode → Addr
{-# COMPILE AGDA2HS Addr #-}

data Insn : Set where
  -- op{s} rd, rn, op2 (mov and mvn read no rn)
  DataP : Dp → Bool → Rn → Rn → Op2 → Insn
  -- tst, teq, cmp, cmn: and, eor, sub, add, for the flags alone
  Test  : Dp → Rn → Op2 → Insn
  -- mul{s} rd, rn, rm; mla with what is added
  MulA  : Bool → Rn → Rn → Rn → Maybe Rn → Insn
  -- mls rd, rn, rm, ra: ra less the product
  MulS  : Rn → Rn → Rn → Rn → Insn
  -- umull, smull (signed), umlal, smlal (to what the pair has): signed,
  -- added, flags, low, high, rn, rm
  Long  : Bool → Bool → Bool → Rn → Rn → Rn → Rn → Insn
  -- umaal low, high, rn, rm: both added
  Maal  : Rn → Rn → Rn → Rn → Insn
  -- movt rd, #v: the high half
  Top   : Rn → Integer → Insn
  -- clz rd, rm
  Zeros : Rn → Rn → Insn
  -- n bits from bit o of the operand, signed or not, and a register added:
  -- ubfx, sbfx; uxtb, sxth, uxtab... (from bit 0, of a rotated register)
  Bits : Bool → Integer → Integer → Rn → Maybe Rn → Op2 → Insn
  -- bfi: n bits at o replaced by a register's low ones; or (bfc) by 0
  Insert : Integer → Integer → Rn → Maybe Rn → Insn
  -- ldr, ldrh, ldrb; signed: ldrsh, ldrsb
  Ldr   : Size → Bool → Rn → Addr → Insn
  Str   : Size → Rn → Addr → Insn
  -- ldm, stm (pop, push), in all four directions: words from the base and
  -- an offset up, a register each; and what is added to the base after
  Ldm Stm : Rn → Integer → Maybe Integer → List Rn → Insn
  -- b: to the pc and an offset
  Jump  : Integer → Insn
  -- bx lr; and the return that loads the pc, after (above) the registers of
  -- a load of several
  Back  : Insn
  Leave : Rn → Integer → Maybe Integer → List Rn → Insn
  -- bl: a call, of the pc and an offset
  Link  : Integer → Insn
{-# COMPILE AGDA2HS Insn #-}
