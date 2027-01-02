-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: COMPILE pragmas; formal/check.sh refuses what --safe would.)
--
-- The bits of each register an expression needs, given the bits needed of
-- it. Machine code writes a byte of a register and leaves the others as
-- they are, so that what an expression names is not what it depends on:
-- of `(rcx & ~0xff) | x` only the low byte may be needed, and that is
-- x's. (Flow.Bits.Sound: two states alike on the bits needed give values
-- alike on the bits asked for.)
module Anamorph.Flow.Bits where

open import Haskell.Prelude hiding (Eq)

open import Anamorph.IR.Expr
open import Anamorph.IR.EvalI using (bitsI; mod2I)
open import Anamorph.Prim using (andI; bitLenI; divI; ltI; mulI; pow2; subI; xorI)

-- What is asked of a value: all of it, or the bits of a mask (not
-- negative).
data Ask : Set where
  Every : Ask
  Only  : Integer → Ask
{-# COMPILE AGDA2HS Ask #-}

-- The registers needed by name, each with the bits of it.
Need : Set
Need = List (String × Integer)
{-# COMPILE AGDA2HS Need #-}

maskW : W → Integer
maskW w = subI (pow2 (bitsI w)) 1
{-# COMPILE AGDA2HS maskW #-}

-- What is asked, as a mask of a value of this width.
atW : W → Ask → Integer
atW w Every    = maskW w
atW _ (Only m) = m
{-# COMPILE AGDA2HS atW #-}

-- Every bit up to the highest of m: what a carry into m can come from.
belowI : Integer → Integer
belowI m = subI (pow2 (bitLenI m)) 1
{-# COMPILE AGDA2HS belowI #-}

constAt : Expr → Maybe Integer
constAt (Const w k) = Just (mod2I (bitsI w) k)
constAt _           = Nothing
{-# COMPILE AGDA2HS constAt #-}

both : (Ask → Need) → (Ask → Need) → Ask → Need
both f g a = f a ++ g a
{-# COMPILE AGDA2HS both #-}

-- A constant settles the bits it clears (`&`) or sets (`|`).
andNeed : Maybe Integer → (Ask → Need) → (Ask → Need) → Integer → Need
andNeed (Just k) f _ m = f (Only (andI m k))
andNeed Nothing  f g m = both f g (Only m)
{-# COMPILE AGDA2HS andNeed #-}

orNeed : Maybe Integer → (Ask → Need) → (Ask → Need) → Integer → Need
orNeed (Just k) f _ m = f (Only (xorI m (andI m k)))
orNeed Nothing  f g m = both f g (Only m)
{-# COMPILE AGDA2HS orNeed #-}

binNeed : BinOp → W → Maybe Integer → (Ask → Need) → (Ask → Need) → Ask → Need
binNeed And    w k f g a = andNeed k f g (atW w a)
binNeed Or     w k f g a = orNeed k f g (atW w a)
binNeed Xor    w _ f g a = both f g (Only (atW w a))
binNeed Add    w _ f g a = both f g (Only (belowI (atW w a)))
binNeed Sub    w _ f g a = both f g (Only (belowI (atW w a)))
binNeed Mul    w _ f g a = both f g (Only (belowI (atW w a)))
binNeed UDiv   _ _ f g _ = both f g Every
binNeed UMod   _ _ f g _ = both f g Every
binNeed SDiv   _ _ f g _ = both f g Every
binNeed SMod   _ _ f g _ = both f g Every
binNeed UMulHi _ _ f g _ = both f g Every
binNeed SMulHi _ _ f g _ = both f g Every
binNeed (Fp _) _ _ f g _ = both f g Every
{-# COMPILE AGDA2HS binNeed #-}

-- A shift by a constant below the width moves the bits.
shlNeed : Bool → Integer → (Ask → Need) → Integer → Need
shlNeed True  k f m = f (Only (divI m (pow2 k)))
shlNeed False _ f _ = f Every
{-# COMPILE AGDA2HS shlNeed #-}

shrNeed : Bool → Integer → (Ask → Need) → Ask → Need
shrNeed True  k f (Only m) = f (Only (mulI m (pow2 k)))
shrNeed True  _ f Every    = f Every
shrNeed False _ f _        = f Every
{-# COMPILE AGDA2HS shrNeed #-}

shNeed : ShOp → W → Maybe Integer → (Ask → Need) → (Ask → Need) → Ask → Need
shNeed Shl w (Just k) f _ a = shlNeed (ltI k (bitsI w)) k f (atW w a)
shNeed Shr w (Just k) f _ a = shrNeed (ltI k (bitsI w)) k f a
shNeed Sar _ (Just _) f g _ = both f g Every
shNeed _   _ Nothing  f g _ = both f g Every
{-# COMPILE AGDA2HS shNeed #-}

unNeed : UnOp → W → (Ask → Need) → Ask → Need
unNeed Neg      w f a = f (Only (belowI (atW w a)))
unNeed Inv      w f a = f (Only (belowI (atW w a)))
unNeed Popcnt   _ f _ = f Every
unNeed Ctz      _ f _ = f Every
unNeed Clz      _ f _ = f Every
unNeed Sat32    _ f _ = f Every
unNeed (FpTo _) _ f _ = f Every
{-# COMPILE AGDA2HS unNeed #-}

needs : Expr → Ask → Need
needs (Const _ _)   _   = []
needs (RegE r)      ask = (regName r , andI (atW (regW r) ask) (maskW (regW r))) ∷ []
needs (MemE _ a)    _   = needs a Every
needs (Bin o a b)   ask = binNeed o (widthOf a) (constAt b) (needs a) (needs b) ask
needs (Shift o a b) ask = shNeed o (widthOf a) (constAt b) (needs a) (needs b) ask
needs (Rel _ a b)   _   = both (needs a) (needs b) Every
needs (Logic _ a b) _   = both (needs a) (needs b) Every
needs (Not a)       _   = needs a Every
needs (Un o a)      ask = unNeed o (widthOf a) (needs a) ask
needs (ZExt _ a)    ask = needs a ask
needs (SExt _ a)    _   = needs a Every
needs (Trunc w a)   ask = needs a (Only (andI (atW w ask) (maskW w)))
needs (Sel c a b)   ask = needs c Every ++ both (needs a) (needs b) ask
needs (Unk _ _)     _   = []
{-# COMPILE AGDA2HS needs #-}
