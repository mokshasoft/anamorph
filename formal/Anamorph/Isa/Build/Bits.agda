-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: COMPILE pragmas; formal/check.sh refuses what --safe would.)
--
-- The IR of what the instruction sets do with the bits of a word: a bit
-- alone (what a shift moves out last), a rotation, the low bits and a field,
-- signed or not, a field written, two words joined, the nearest number in a
-- range. Each proved in Anamorph.Isa.Build.Parts. (Anamorph.Isa.Build has
-- the additions'.)
module Anamorph.Isa.Build.Bits where

open import Haskell.Prelude hiding (Eq)

open import Anamorph.IR.Expr
open import Anamorph.IR.Simplify using (cnst; kOf)
open import Anamorph.Prim using (mulI; negI; pow2; subI)

-- | Bit c of a: 0 from the width up, or (asBit) the sign.
bitB : Expr → Expr → Expr
bitB a c = Trunc W1 (Shift Shr a c)
{-# COMPILE AGDA2HS bitB #-}

asBit : Expr → Expr → Expr
asBit a c = Trunc W1 (Shift Sar a c)
{-# COMPILE AGDA2HS asBit #-}

-- | To the right by c, with the rest of the width to the left: for a
-- rotation to the left, the two counts the other way round.
rotB : Expr → Expr → Expr → Expr
rotB a c rest = Bin Or (Shift Shr a c) (Shift Shl a rest)
{-# COMPILE AGDA2HS rotB #-}

-- | The low n bits, and the n from bit o.
lowB : Integer → Expr → Expr
lowB n a = Bin And a (kOf a (subI (pow2 n) 1))
{-# COMPILE AGDA2HS lowB #-}

fieldB : Integer → Integer → Expr → Expr
fieldB o n a = lowB n (Shift Shr a (kOf a o))
{-# COMPILE AGDA2HS fieldB #-}

-- | The low n bits as a signed number: of any n, and of a width.
signB : Integer → Expr → Expr
signB n a = Bin Sub (Bin Xor (lowB n a) (kOf a (pow2 (subI n 1)))) (kOf a (pow2 (subI n 1)))
{-# COMPILE AGDA2HS signB #-}

signW : W → Expr → Expr
signW v a = SExt (widthOf a) (Trunc v a)
{-# COMPILE AGDA2HS signW #-}

-- | x with its n bits from o replaced by v's low n.
insertB : Integer → Integer → Expr → Expr → Expr
insertB o n v x =
  Bin Or (Bin And x (kOf x (subI (negI (mulI (subI (pow2 n) 1) (pow2 o))) 1))) (Shift Shl (lowB n v) (kOf v o))
{-# COMPILE AGDA2HS insertB #-}

-- | Two words in one of width w, the second n bits wide.
joinB : W → Integer → Expr → Expr → Expr
joinB w n hi lo = Bin Or (Shift Shl (ZExt w hi) (cnst w n)) (ZExt w lo)
{-# COMPILE AGDA2HS joinB #-}

-- | The nearest to a, as signed, from lo to hi.
clampB : Integer → Integer → Expr → Expr
clampB lo hi a = Sel (Rel Lt a (kOf a lo)) (kOf a lo) (Sel (Rel Gt a (kOf a hi)) (kOf a hi) a)
{-# COMPILE AGDA2HS clampB #-}
