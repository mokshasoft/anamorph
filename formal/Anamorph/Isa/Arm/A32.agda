-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: COMPILE pragmas; formal/check.sh refuses what --safe would.)
--
-- A32's encodings (ARM DDI 0406C, A5), as a table (Anamorph.Isa.Table): of
-- each class the fields, lowest first, when a word is of it, and the
-- instruction its fields say. So far: data processing (A5.2.1 to A5.2.3),
-- multiplies, movw, movt and clz.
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

-- | Of the fields op, S, Rn, Rd. A test's Rd, and a move's Rn, should be 0.
dataOf : OpK → Integer → Integer → Integer → Op2 → Maybe Insn
dataOf (ToRd o)  s n d b = if eqI d 15 then Nothing else Just (DataP o (eqI s 1) (regOf d) (regOf n) b)
dataOf (Moves o) s n d b = if eqI d 15 || not (eqI n 0) then Nothing else Just (DataP o (eqI s 1) (regOf d) R0 b)
dataOf (Tests o) _ n d b = if eqI d 0 then Just (Test o (regOf n) b) else Nothing
{-# COMPILE AGDA2HS dataOf #-}

-- ---------------------------------------------------------------------------
-- Multiplies (A5.2.5): the operation by its number, of the fields from bit
-- 16 (d), 12 (a), 8 (m) and 0 (n)

data MulK : Set where
  MMul MMla MUmaal MMls : MulK
  MLong : Bool → Bool → MulK
{-# COMPILE AGDA2HS MulK #-}

mulOf : Integer → MulK
mulOf = pick (MLong True True) (MMul ∷ MMla ∷ MUmaal ∷ MMls ∷ MLong False False ∷ MLong False True ∷ MLong True False ∷ [])
{-# COMPILE AGDA2HS mulOf #-}

-- | Two registers for a result: not one.
twoOf : Integer → Integer → Insn → Maybe Insn
twoOf lo hi i = if eqI hi lo then Nothing else Just i
{-# COMPILE AGDA2HS twoOf #-}

multiply : MulK → Bool → Integer → Integer → Integer → Integer → Maybe Insn
multiply MMul          s     d a m n = if eqI a 0 then Just (MulA s (regOf d) (regOf n) (regOf m) Nothing) else Nothing
multiply MMla          s     d a m n = Just (MulA s (regOf d) (regOf n) (regOf m) (Just (regOf a)))
multiply MUmaal        False d a m n = twoOf a d (Maal (regOf a) (regOf d) (regOf n) (regOf m))
multiply MUmaal        True  _ _ _ _ = Nothing
multiply MMls          False d a m n = Just (MulS (regOf d) (regOf n) (regOf m) (regOf a))
multiply MMls          True  _ _ _ _ = Nothing
multiply (MLong sg ac) s     d a m n = twoOf a d (Long sg ac s (regOf a) (regOf d) (regOf n) (regOf m))
{-# COMPILE AGDA2HS multiply #-}

-- ---------------------------------------------------------------------------
-- The table

-- | Data processing's op, with S, in three parts, so that what is left (a
-- test without S: other instructions) is of no row: 0xxx, 11xx, 10xx with S.
data Group : Set where
  Low High Flag : Group
{-# COMPILE AGDA2HS Group #-}

data Form : Set where
  DImm DShift DByReg : Group → Form
  DMul DWide DClz : Form
{-# COMPILE AGDA2HS Form #-}

-- | From bit 20: S and op.
groupBits : Group → Pattern
groupBits Low  = Free 1 ∷ Free 3 ∷ Fix 1 0 ∷ []
groupBits High = Free 1 ∷ Free 2 ∷ Fix 2 3 ∷ []
groupBits Flag = Fix 1 1 ∷ Free 2 ∷ Fix 2 2 ∷ []
{-# COMPILE AGDA2HS groupBits #-}

-- | Lowest bits first. The last four are the condition.
pImm pShift pByReg : Group → Pattern
pImm g   = Free 8 ∷ Free 4 ∷ Free 4 ∷ Free 4 ∷ (groupBits g ++ Fix 3 1 ∷ Free 4 ∷ [])
pShift g = Free 4 ∷ Fix 1 0 ∷ Free 2 ∷ Free 5 ∷ Free 4 ∷ Free 4 ∷ (groupBits g ++ Fix 3 0 ∷ Free 4 ∷ [])
pByReg g = Free 4 ∷ Fix 1 1 ∷ Free 2 ∷ Fix 1 0 ∷ Free 4 ∷ Free 4 ∷ Free 4 ∷ (groupBits g ++ Fix 3 0 ∷ Free 4 ∷ [])
{-# COMPILE AGDA2HS pImm #-}
{-# COMPILE AGDA2HS pShift #-}
{-# COMPILE AGDA2HS pByReg #-}

-- | Multiplies; movw and movt (by bit 22); clz.
pMul pWide pClz : Pattern
pMul  = Free 4 ∷ Fix 4 9 ∷ Free 4 ∷ Free 4 ∷ Free 4 ∷ Free 1 ∷ Free 3 ∷ Fix 4 0 ∷ Free 4 ∷ []
pWide = Free 12 ∷ Free 4 ∷ Free 4 ∷ Fix 2 0 ∷ Free 1 ∷ Fix 5 6 ∷ Free 4 ∷ []
pClz  = Free 4 ∷ Fix 4 1 ∷ Fix 4 15 ∷ Free 4 ∷ Fix 4 15 ∷ Fix 8 22 ∷ Free 4 ∷ []
{-# COMPILE AGDA2HS pMul #-}
{-# COMPILE AGDA2HS pWide #-}
{-# COMPILE AGDA2HS pClz #-}

anyFields : List Integer → Bool
anyFields _ = True
{-# COMPILE AGDA2HS anyFields #-}

rowOf : Pattern → Form → Row Form
rowOf p f = MkRow p anyFields f
{-# COMPILE AGDA2HS rowOf #-}

table : List (Row Form)
table =
  rowOf (pImm Low) (DImm Low) ∷ rowOf (pImm High) (DImm High) ∷ rowOf (pImm Flag) (DImm Flag)
  ∷ rowOf (pShift Low) (DShift Low) ∷ rowOf (pShift High) (DShift High) ∷ rowOf (pShift Flag) (DShift Flag)
  ∷ rowOf (pByReg Low) (DByReg Low) ∷ rowOf (pByReg High) (DByReg High) ∷ rowOf (pByReg Flag) (DByReg Flag)
  ∷ rowOf pMul DMul ∷ rowOf pWide DWide ∷ rowOf pClz DClz ∷ []
{-# COMPILE AGDA2HS table #-}

-- ---------------------------------------------------------------------------
-- The instruction of a row's fields

withCond : Integer → Maybe Insn → Maybe (Cond × Insn)
withCond _ Nothing  = Nothing
withCond c (Just i) = if eqI c 15 then Nothing else Just (condOf c , i)
{-# COMPILE AGDA2HS withCond #-}

-- | None of four operands is the pc.
noPc : Integer → Integer → Integer → Integer → Maybe Insn → Maybe Insn
noPc m r d n i = if eqI m 15 || (eqI r 15 || (eqI d 15 || eqI n 15)) then Nothing else i
{-# COMPILE AGDA2HS noPc #-}

-- | The fields from bit 20 up, with what the lower ones make: all but the
-- condition.
grouped : Group → (OpK → Integer → Maybe Insn) → List Integer → Maybe (Cond × Insn)
grouped Low  k (s ∷ o ∷ c ∷ []) = withCond c (k (opOf o) s)
grouped High k (s ∷ o ∷ c ∷ []) = withCond c (k (opOf (addI 12 o)) s)
grouped Flag k (o ∷ c ∷ [])     = withCond c (k (opOf (addI 8 o)) 1)
grouped _    _ _                = Nothing
{-# COMPILE AGDA2HS grouped #-}

wide : Integer → Integer → Integer → Maybe Insn
wide h d v = if eqI d 15 then Nothing else Just (if eqI h 1 then Top (regOf d) v else DataP OMov False (regOf d) R0 (Imm v Nothing))
{-# COMPILE AGDA2HS wide #-}

build : Form → List Integer → Maybe (Cond × Insn)
build (DImm g)   (i ∷ r ∷ d ∷ n ∷ vs)     = grouped g (λ o s → dataOf o s n d (expandImm r i)) vs
build (DShift g) (m ∷ k ∷ h ∷ d ∷ n ∷ vs) = grouped g (λ o s → dataOf o s n d (immShift (regOf m) (shiftOf k) h)) vs
build (DByReg g) (m ∷ k ∷ r ∷ d ∷ n ∷ vs) = grouped g (λ o s → noPc m r d n (dataOf o s n d (ByReg (regOf m) (shiftOf k) (regOf r)))) vs
build DMul  (n ∷ m ∷ a ∷ d ∷ s ∷ o ∷ c ∷ []) = withCond c (noPc n m a d (multiply (mulOf o) (eqI s 1) d a m n))
build DWide (v ∷ d ∷ u ∷ h ∷ c ∷ [])         = withCond c (wide h d (addI v (mulI 4096 u)))
build DClz  (m ∷ d ∷ c ∷ [])                 = withCond c (noPc m m d d (Just (Zeros (regOf d) (regOf m))))
build _     _                                = Nothing
{-# COMPILE AGDA2HS build #-}

built : Maybe (Form × List Integer) → Maybe (Cond × Insn)
built Nothing         = Nothing
built (Just (f , vs)) = build f vs
{-# COMPILE AGDA2HS built #-}

-- | An instruction word.
decode : Integer → Maybe (Cond × Insn)
decode x = built (decodeBy table x)
{-# COMPILE AGDA2HS decode #-}
