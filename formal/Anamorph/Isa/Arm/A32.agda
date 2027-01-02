-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: COMPILE pragmas; formal/check.sh refuses what --safe would.)
--
-- A32's encodings (ARM DDI 0406C, A5), as a table (Anamorph.Isa.Table): of
-- each class the fields, lowest first, when a word is of it, and the
-- instruction its fields say. So far: data processing (A5.2.1 to A5.2.3),
-- multiplies, movw, movt and clz, loads and stores of one register (A5.3,
-- A5.2.8), bit fields and extensions (A5.4),
-- loads and stores of several registers (A5.5), b, bl (A8.8.18, 25) and bx lr
-- (A8.8.27).
--
-- What is no instruction of these is Nothing: what the manual calls
-- UNPREDICTABLE, a result to the pc (a jump), the pc stored (what it gives
-- is the implementation's) and the condition 15 (other instructions).
module Anamorph.Isa.Arm.A32 where

open import Haskell.Prelude hiding (Eq)

open import Anamorph.Isa.Arm.Insn
open import Anamorph.Isa.Table
open import Anamorph.Prim using (addI; mulI; subI; divI; modI; pow2; eqI; leI)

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
-- Loads and stores of one register

-- | Of P and W. Neither P nor not W: the access of an unprivileged program,
-- another instruction.
modeOf : Integer → Integer → Maybe Mode
modeOf p w = if eqI p 1 then Just (if eqI w 1 then Pre else Off) else (if eqI w 1 then Nothing else Just Post)
{-# COMPILE AGDA2HS modeOf #-}

-- | Of L; no store is of a signed number.
access : Size → Bool → Integer → Rn → Addr → Maybe Insn
access sz sg l t a = if eqI l 1 then Just (Ldr sz sg t a) else (if sg then Nothing else Just (Str sz t a))
{-# COMPILE AGDA2HS access #-}

-- | A base written back is not the pc, nor the register moved.
based : Integer → Integer → Maybe Mode → (Mode → Maybe Insn) → Maybe Insn
based _ _ Nothing    _ = Nothing
based _ _ (Just Off) k = k Off
based n t (Just m)   k = if eqI n 15 || eqI n t then Nothing else k m
{-# COMPILE AGDA2HS based #-}

-- | Of the fields Rt, Rn, L, W, U and P.
transfer : Size → Bool → Op2 → Integer → Integer → Integer → Integer → Integer → Integer → Maybe Insn
transfer sz sg b t n l w u p =
  if eqI t 15 then Nothing else based n t (modeOf p w) (λ m → access sz sg l (regOf t) (At (regOf n) (eqI u 1) b m))
{-# COMPILE AGDA2HS transfer #-}

-- | An offset in a register, not the pc.
offsetReg : Integer → Maybe Insn → Maybe Insn
offsetReg m i = if eqI m 15 then Nothing else i
{-# COMPILE AGDA2HS offsetReg #-}

-- ---------------------------------------------------------------------------
-- Bit fields and extensions

-- | A register, or none for 15.
maybeReg : Integer → Maybe Rn
maybeReg n = if eqI n 15 then Nothing else Just (regOf n)
{-# COMPILE AGDA2HS maybeReg #-}

-- | n bits from o, if they are in the register.
within : Integer → Integer → Insn → Maybe Insn
within o n i = if leI (addI o n) 32 then Just i else Nothing
{-# COMPILE AGDA2HS within #-}

-- | bfi, of its last bit: not one before its first.
bitsTo : Integer → Integer → Integer → Integer → Maybe Insn
bitsTo l o d n = if leI o l then Just (Insert o (addI (subI l o) 1) (regOf d) (maybeReg n)) else Nothing
{-# COMPILE AGDA2HS bitsTo #-}

-- | A register rotated to the right by r bytes.
turned : Integer → Integer → Op2
turned m r = if eqI r 0 then Plain (regOf m) else ByImm (regOf m) Ror (mulI 8 r)
{-# COMPILE AGDA2HS turned #-}

-- ---------------------------------------------------------------------------
-- Several registers

lowRegs : List Rn
lowRegs = R0 ∷ R1 ∷ R2 ∷ R3 ∷ R4 ∷ R5 ∷ R6 ∷ R7 ∷ R8 ∷ R9 ∷ R10 ∷ R11 ∷ R12 ∷ SP ∷ LR ∷ []
{-# COMPILE AGDA2HS lowRegs #-}

-- | Those of the list whose bits are 1, from the lowest.
chosen : List Rn → Integer → List Rn
chosen []       _ = []
chosen (r ∷ rs) x = if eqI (modI x 2) 1 then r ∷ chosen rs (divI x 2) else chosen rs (divI x 2)
{-# COMPILE AGDA2HS chosen #-}

-- | Four times as many.
bytesOf : List Rn → Integer
bytesOf []       = 0
bytesOf (_ ∷ rs) = addI 4 (bytesOf rs)
{-# COMPILE AGDA2HS bytesOf #-}

numOf : Rn → Integer
numOf R0  = 0
numOf R1  = 1
numOf R2  = 2
numOf R3  = 3
numOf R4  = 4
numOf R5  = 5
numOf R6  = 6
numOf R7  = 7
numOf R8  = 8
numOf R9  = 9
numOf R10 = 10
numOf R11 = 11
numOf R12 = 12
numOf SP  = 13
numOf LR  = 14
numOf PC  = 15
{-# COMPILE AGDA2HS numOf #-}

-- | Is the register numbered n of the list, and is it its first?
among isFirst : Integer → List Rn → Bool
among _ []       = False
among n (r ∷ rs) = eqI (numOf r) n || among n rs
isFirst _ []      = False
isFirst n (r ∷ _) = eqI (numOf r) n
{-# COMPILE AGDA2HS among #-}
{-# COMPILE AGDA2HS isFirst #-}

-- | Where the first word is, and what the base changes by: of U and P (up;
-- the base's own word left out), and the bytes moved.
startOf : Bool → Bool → Integer → Integer
startOf True  p _ = if p then 4 else 0
startOf False p k = if p then subI 0 k else subI 4 k
{-# COMPILE AGDA2HS startOf #-}

changeOf : Bool → Integer → Integer
changeOf u k = if u then k else subI 0 k
{-# COMPILE AGDA2HS changeOf #-}

-- | Loaded (or stored), from Rn; w: and it changed; of U and P. A base that
-- is changed is not loaded, and is stored only as the lowest (as it was;
-- else what is stored is not said).
several : Bool → Integer → Bool → Bool → Bool → List Rn → Maybe Insn
several b n w u p rs =
  if eqI n 15 || (null rs || (w && (among n rs && (b || not (isFirst n rs))))) then Nothing
  else Just ((if b then Ldm else Stm) (regOf n) (startOf u p (bytesOf rs)) (if w then Just (changeOf u (bytesOf rs)) else Nothing) rs)
{-# COMPILE AGDA2HS several #-}

-- | The pc loaded after these, from Rn; w, U and P as above.
leaving : Integer → Bool → Bool → Bool → List Rn → Maybe Insn
leaving n w u p rs =
  if eqI n 15 || (w && among n rs) then Nothing
  else Just (Leave (regOf n) (startOf u p (addI 4 (bytesOf rs))) (if w then Just (changeOf u (addI 4 (bytesOf rs))) else Nothing) rs)
{-# COMPILE AGDA2HS leaving #-}

-- | The pc alone, popped: ldr pc, [sp], #4. Another load of the pc is not
-- decoded.
popped : Integer → Integer → Integer → Integer → Integer → Integer → Integer → Maybe Insn
popped i n l w b u p =
  if eqI n 13 && (eqI i 4 && (eqI l 1 && (eqI w 0 && (eqI b 0 && (eqI u 1 && eqI p 0))))) then Just (Leave SP 0 (Just 4) []) else Nothing
{-# COMPILE AGDA2HS popped #-}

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
  -- words and bytes; halves; signed: the offset a number, or a register
  DLoadI DLoadR DHalfI DHalfR DSignI DSignR : Form
  -- ubfx and sbfx; bfi and bfc; uxtb to sxtah
  DField DInsert DExt : Form
  -- ldm and stm, without the pc
  DSeveral : Form
  -- b; bx lr; a load of several with the pc; bl
  DJump DBack DLeave DLink : Form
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

-- | Loads and stores: from bit 20 L, W, (B, or whether the offset is a
-- number), U, P.
pLoadI pLoadR pHalfI pHalfR pSignI pSignR : Pattern
pLoadI = Free 12 ∷ Free 4 ∷ Free 4 ∷ Free 1 ∷ Free 1 ∷ Free 1 ∷ Free 1 ∷ Free 1 ∷ Fix 3 2 ∷ Free 4 ∷ []
pLoadR = Free 4 ∷ Fix 1 0 ∷ Free 2 ∷ Free 5 ∷ Free 4 ∷ Free 4 ∷ Free 1 ∷ Free 1 ∷ Free 1 ∷ Free 1 ∷ Free 1 ∷ Fix 3 3 ∷ Free 4 ∷ []
pHalfI = Free 4 ∷ Fix 4 11 ∷ Free 4 ∷ Free 4 ∷ Free 4 ∷ Free 1 ∷ Free 1 ∷ Fix 1 1 ∷ Free 1 ∷ Free 1 ∷ Fix 3 0 ∷ Free 4 ∷ []
pHalfR = Free 4 ∷ Fix 4 11 ∷ Fix 4 0 ∷ Free 4 ∷ Free 4 ∷ Free 1 ∷ Free 1 ∷ Fix 1 0 ∷ Free 1 ∷ Free 1 ∷ Fix 3 0 ∷ Free 4 ∷ []
pSignI = Free 4 ∷ Fix 1 1 ∷ Free 1 ∷ Fix 2 3 ∷ Free 4 ∷ Free 4 ∷ Free 4 ∷ Free 1 ∷ Free 1 ∷ Fix 1 1 ∷ Free 1 ∷ Free 1 ∷ Fix 3 0 ∷ Free 4 ∷ []
pSignR = Free 4 ∷ Fix 1 1 ∷ Free 1 ∷ Fix 2 3 ∷ Fix 4 0 ∷ Free 4 ∷ Free 4 ∷ Free 1 ∷ Free 1 ∷ Fix 1 0 ∷ Free 1 ∷ Free 1 ∷ Fix 3 0 ∷ Free 4 ∷ []
{-# COMPILE AGDA2HS pLoadI #-}
{-# COMPILE AGDA2HS pLoadR #-}
{-# COMPILE AGDA2HS pHalfI #-}
{-# COMPILE AGDA2HS pHalfR #-}
{-# COMPILE AGDA2HS pSignI #-}
{-# COMPILE AGDA2HS pSignR #-}

pField pInsert pExt : Pattern
pField  = Free 4 ∷ Fix 3 5 ∷ Free 5 ∷ Free 4 ∷ Free 5 ∷ Fix 1 1 ∷ Free 1 ∷ Fix 5 15 ∷ Free 4 ∷ []
pInsert = Free 4 ∷ Fix 3 1 ∷ Free 5 ∷ Free 4 ∷ Free 5 ∷ Fix 7 62 ∷ Free 4 ∷ []
pExt    = Free 4 ∷ Fix 4 7 ∷ Fix 2 0 ∷ Free 2 ∷ Free 4 ∷ Free 4 ∷ Free 1 ∷ Fix 1 1 ∷ Free 1 ∷ Fix 5 13 ∷ Free 4 ∷ []
{-# COMPILE AGDA2HS pField #-}
{-# COMPILE AGDA2HS pInsert #-}
{-# COMPILE AGDA2HS pExt #-}

-- | (The pc loaded is a jump; stored, the implementation's. Bit 22 is for
-- the registers of another mode.)
pSeveral : Pattern
pSeveral = Free 15 ∷ Fix 1 0 ∷ Free 4 ∷ Free 1 ∷ Free 1 ∷ Fix 1 0 ∷ Free 1 ∷ Free 1 ∷ Fix 3 4 ∷ Free 4 ∷ []
{-# COMPILE AGDA2HS pSeveral #-}

-- | b, and bl, and the offset, in words; bx lr; several and the pc, from bit 21 W, U
-- and P.
pJump pBack pLeave pLink : Pattern
pJump = Free 24 ∷ Fix 4 10 ∷ Free 4 ∷ []
pLink = Free 24 ∷ Fix 4 11 ∷ Free 4 ∷ []
pBack = Fix 4 14 ∷ Fix 4 1 ∷ Fix 12 4095 ∷ Fix 8 18 ∷ Free 4 ∷ []
pLeave = Free 15 ∷ Fix 1 1 ∷ Free 4 ∷ Fix 1 1 ∷ Free 1 ∷ Fix 1 0 ∷ Free 1 ∷ Free 1 ∷ Fix 3 4 ∷ Free 4 ∷ []
{-# COMPILE AGDA2HS pJump #-}
{-# COMPILE AGDA2HS pLink #-}
{-# COMPILE AGDA2HS pBack #-}
{-# COMPILE AGDA2HS pLeave #-}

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
  ∷ rowOf pMul DMul ∷ rowOf pWide DWide ∷ rowOf pClz DClz
  ∷ rowOf pLoadI DLoadI ∷ rowOf pLoadR DLoadR ∷ rowOf pHalfI DHalfI ∷ rowOf pHalfR DHalfR
  ∷ rowOf pSignI DSignI ∷ rowOf pSignR DSignR ∷ rowOf pField DField ∷ rowOf pInsert DInsert
  ∷ rowOf pExt DExt ∷ rowOf pSeveral DSeveral ∷ rowOf pJump DJump ∷ rowOf pBack DBack
  ∷ rowOf pLeave DLeave ∷ rowOf pLink DLink ∷ []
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

-- | The offset of a b or a bl, from its 24 bits: signed, in words.
jumpBy : Integer → Integer
jumpBy x = mulI 4 (if leI 8388608 x then subI x 16777216 else x)
{-# COMPILE AGDA2HS jumpBy #-}

build : Form → List Integer → Maybe (Cond × Insn)
build (DImm g)   (i ∷ r ∷ d ∷ n ∷ vs)     = grouped g (λ o s → dataOf o s n d (expandImm r i)) vs
build (DShift g) (m ∷ k ∷ h ∷ d ∷ n ∷ vs) = grouped g (λ o s → dataOf o s n d (immShift (regOf m) (shiftOf k) h)) vs
build (DByReg g) (m ∷ k ∷ r ∷ d ∷ n ∷ vs) = grouped g (λ o s → noPc m r d n (dataOf o s n d (ByReg (regOf m) (shiftOf k) (regOf r)))) vs
build DMul  (n ∷ m ∷ a ∷ d ∷ s ∷ o ∷ c ∷ []) = withCond c (noPc n m a d (multiply (mulOf o) (eqI s 1) d a m n))
build DWide (v ∷ d ∷ u ∷ h ∷ c ∷ [])         = withCond c (wide h d (addI v (mulI 4096 u)))
build DClz  (m ∷ d ∷ c ∷ [])                 = withCond c (noPc m m d d (Just (Zeros (regOf d) (regOf m))))
build DLoadI (i ∷ t ∷ n ∷ l ∷ w ∷ b ∷ u ∷ p ∷ c ∷ []) =
  withCond c (if eqI t 15 then popped i n l w b u p else transfer (if eqI b 1 then SByte else SWord) False (Imm i Nothing) t n l w u p)
build DLoadR (m ∷ k ∷ h ∷ t ∷ n ∷ l ∷ w ∷ b ∷ u ∷ p ∷ c ∷ []) =
  withCond c (offsetReg m (transfer (if eqI b 1 then SByte else SWord) False (immShift (regOf m) (shiftOf k) h) t n l w u p))
build DHalfI (i ∷ j ∷ t ∷ n ∷ l ∷ w ∷ u ∷ p ∷ c ∷ []) =
  withCond c (transfer SHalf False (Imm (addI i (mulI 16 j)) Nothing) t n l w u p)
build DHalfR (m ∷ t ∷ n ∷ l ∷ w ∷ u ∷ p ∷ c ∷ []) =
  withCond c (offsetReg m (transfer SHalf False (Plain (regOf m)) t n l w u p))
build DSignI (i ∷ h ∷ j ∷ t ∷ n ∷ l ∷ w ∷ u ∷ p ∷ c ∷ []) =
  withCond c (transfer (if eqI h 1 then SHalf else SByte) True (Imm (addI i (mulI 16 j)) Nothing) t n l w u p)
build DSignR (m ∷ h ∷ t ∷ n ∷ l ∷ w ∷ u ∷ p ∷ c ∷ []) =
  withCond c (offsetReg m (transfer (if eqI h 1 then SHalf else SByte) True (Plain (regOf m)) t n l w u p))
build DField (m ∷ o ∷ d ∷ k ∷ u ∷ c ∷ []) =
  withCond c (noPc m m d d (within o (addI k 1) (Bits (not (eqI u 1)) o (addI k 1) (regOf d) Nothing (Plain (regOf m)))))
build DInsert (n ∷ o ∷ d ∷ l ∷ c ∷ []) = withCond c (noPc d d d d (bitsTo l o d n))
build DExt (m ∷ r ∷ d ∷ n ∷ h ∷ u ∷ c ∷ []) =
  withCond c (noPc m m d d (Just (Bits (not (eqI u 1)) 0 (if eqI h 1 then 16 else 8) (regOf d) (maybeReg n) (turned m r))))
build DSeveral (x ∷ n ∷ l ∷ w ∷ u ∷ p ∷ c ∷ []) = withCond c (several (eqI l 1) n (eqI w 1) (eqI u 1) (eqI p 1) (chosen lowRegs x))
build DJump (x ∷ c ∷ [])                     = withCond c (Just (Jump (jumpBy x)))
build DLink (x ∷ c ∷ [])                     = withCond c (Just (Link (jumpBy x)))
build DBack (c ∷ [])                         = withCond c (Just Back)
build DLeave (x ∷ n ∷ w ∷ u ∷ p ∷ c ∷ [])   = withCond c (leaving n (eqI w 1) (eqI u 1) (eqI p 1) (chosen lowRegs x))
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
