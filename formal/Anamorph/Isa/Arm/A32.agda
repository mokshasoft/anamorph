-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: COMPILE pragmas; formal/check.sh refuses what --safe would.)
--
-- A32's encodings (ARM DDI 0406C, A5), as a table (Anamorph.Isa.Table): of
-- each class the fields, lowest first, when a word is of it, and the
-- instruction its fields say. So far: data processing (A5.2.1 to A5.2.3).
--
-- What is no instruction of these is Nothing: what the manual calls
-- UNPREDICTABLE, a result to the pc (a jump), and the condition 15 (other
-- instructions).
module Anamorph.Isa.Arm.A32 where

open import Haskell.Prelude hiding (Eq)

open import Anamorph.Isa.Arm.Insn
open import Anamorph.Isa.Table
open import Anamorph.Prim using (addI; mulI; subI; divI; modI; pow2; eqI)

-- ---------------------------------------------------------------------------
-- Fields

-- | One of a list, by its number; the last, past it.
pick : {a : Set} → a → List a → Integer → a
pick d []       _ = d
pick d (x ∷ xs) n = if eqI n 0 then x else pick d xs (subI n 1)
{-# COMPILE AGDA2HS pick #-}

regOf : Integer → Rn
regOf = pick PC (R0 ∷ R1 ∷ R2 ∷ R3 ∷ R4 ∷ R5 ∷ R6 ∷ R7 ∷ R8 ∷ R9 ∷ R10 ∷ R11 ∷ R12 ∷ SP ∷ LR ∷ [])
{-# COMPILE AGDA2HS regOf #-}

condOf : Integer → Cond
condOf = pick CAl (CEq ∷ CNe ∷ CCs ∷ CCc ∷ CMi ∷ CPl ∷ CVs ∷ CVc ∷ CHi ∷ CLs ∷ CGe ∷ CLt ∷ CGt ∷ CLe ∷ [])
{-# COMPILE AGDA2HS condOf #-}

shiftOf : Integer → ShiftK
shiftOf = pick Ror (Lsl ∷ Lsr ∷ Asr ∷ [])
{-# COMPILE AGDA2HS shiftOf #-}

-- ---------------------------------------------------------------------------
-- The second operand

-- | A32ExpandImm_C (A5.2.4): eight bits, rotated to the right by twice r;
-- the carry is the top bit then, and is left alone where r is 0.
expandImm : Integer → Integer → Op2
expandImm r i =
  if eqI r 0 then Imm i Nothing
  else Imm (rotated i (mulI 2 r)) (Just (eqI (divI (rotated i (mulI 2 r)) (pow2 31)) 1))
  where
  rotated : Integer → Integer → Integer
  rotated x n = modI (addI (divI x (pow2 n)) (mulI x (pow2 (subI 32 n)))) (pow2 32)
{-# COMPILE AGDA2HS expandImm #-}

-- | DecodeImmShift (A8.4.3): by 0 is no shift (lsl), 32 (lsr and asr) or
-- rrx (ror).
immShift : Rn → ShiftK → Integer → Op2
immShift m k n = if eqI n 0 then none k else ByImm m k n
  where
  none : ShiftK → Op2
  none Lsl = Plain m
  none Lsr = ByImm m Lsr 32
  none Asr = ByImm m Asr 32
  none Ror = Rrx m
{-# COMPILE AGDA2HS immShift #-}

-- ---------------------------------------------------------------------------
-- Data processing: the operation (A5.2, tables A5-3 and A5-4)

data OpK : Set where
  -- writes rd; a test; a move, that reads no rn
  ToRd Tests Moves : Dp → OpK
{-# COMPILE AGDA2HS OpK #-}

opOf : Integer → OpK
opOf = pick (Moves OMvn)
  (ToRd OAnd ∷ ToRd OEor ∷ ToRd OSub ∷ ToRd ORsb ∷ ToRd OAdd ∷ ToRd OAdc ∷ ToRd OSbc ∷ ToRd ORsc
   ∷ Tests OAnd ∷ Tests OEor ∷ Tests OSub ∷ Tests OAdd ∷ ToRd OOrr ∷ Moves OMov ∷ ToRd OBic ∷ [])
{-# COMPILE AGDA2HS opOf #-}

-- | Of the fields op, S, Rn, Rd. A test without S is another instruction;
-- its Rd, and a move's Rn, should be 0.
dataOf : OpK → Integer → Integer → Integer → Op2 → Maybe Insn
dataOf (ToRd o)  s n d b = if eqI d 15 then Nothing else Just (DataP o (eqI s 1) (regOf d) (regOf n) b)
dataOf (Moves o) s n d b = if eqI d 15 || not (eqI n 0) then Nothing else Just (DataP o (eqI s 1) (regOf d) R0 b)
dataOf (Tests o) s n d b = if eqI s 1 && eqI d 0 then Just (Test o (regOf n) b) else Nothing
{-# COMPILE AGDA2HS dataOf #-}

-- ---------------------------------------------------------------------------
-- The table

data Form : Set where
  DImm DShift DByReg : Form
{-# COMPILE AGDA2HS Form #-}

-- | Lowest bits first. The last four are the condition.
pImm pShift pByReg : Pattern
pImm   = Free 8 ∷ Free 4 ∷ Free 4 ∷ Free 4 ∷ Free 1 ∷ Free 4 ∷ Fix 3 1 ∷ Free 4 ∷ []
pShift = Free 4 ∷ Fix 1 0 ∷ Free 2 ∷ Free 5 ∷ Free 4 ∷ Free 4 ∷ Free 1 ∷ Free 4 ∷ Fix 3 0 ∷ Free 4 ∷ []
pByReg = Free 4 ∷ Fix 1 1 ∷ Free 2 ∷ Fix 1 0 ∷ Free 4 ∷ Free 4 ∷ Free 4 ∷ Free 1 ∷ Free 4 ∷ Fix 3 0 ∷ Free 4 ∷ []
{-# COMPILE AGDA2HS pImm #-}
{-# COMPILE AGDA2HS pShift #-}
{-# COMPILE AGDA2HS pByReg #-}

anyFields : List Integer → Bool
anyFields _ = True
{-# COMPILE AGDA2HS anyFields #-}

table : List (Row Form)
table = MkRow pImm anyFields DImm ∷ MkRow pShift anyFields DShift ∷ MkRow pByReg anyFields DByReg ∷ []
{-# COMPILE AGDA2HS table #-}

withCond : Integer → Maybe Insn → Maybe (Cond × Insn)
withCond _ Nothing  = Nothing
withCond c (Just i) = if eqI c 15 then Nothing else Just (condOf c , i)
{-# COMPILE AGDA2HS withCond #-}

-- | No operand is the pc, where the count is a register's.
noPc : Integer → Integer → Integer → Integer → Maybe Insn → Maybe Insn
noPc m r d n i = if eqI m 15 || (eqI r 15 || (eqI d 15 || eqI n 15)) then Nothing else i
{-# COMPILE AGDA2HS noPc #-}

build : Form → List Integer → Maybe (Cond × Insn)
build DImm   (i ∷ r ∷ d ∷ n ∷ s ∷ o ∷ c ∷ [])         = withCond c (dataOf (opOf o) s n d (expandImm r i))
build DShift (m ∷ k ∷ h ∷ d ∷ n ∷ s ∷ o ∷ c ∷ [])     = withCond c (dataOf (opOf o) s n d (immShift (regOf m) (shiftOf k) h))
build DByReg (m ∷ k ∷ r ∷ d ∷ n ∷ s ∷ o ∷ c ∷ [])     = withCond c (noPc m r d n (dataOf (opOf o) s n d (ByReg (regOf m) (shiftOf k) (regOf r))))
build _      _                                        = Nothing
{-# COMPILE AGDA2HS build #-}

built : Maybe (Form × List Integer) → Maybe (Cond × Insn)
built Nothing         = Nothing
built (Just (f , vs)) = build f vs
{-# COMPILE AGDA2HS built #-}

-- | An instruction word.
decode : Integer → Maybe (Cond × Insn)
decode x = built (decodeBy table x)
{-# COMPILE AGDA2HS decode #-}
