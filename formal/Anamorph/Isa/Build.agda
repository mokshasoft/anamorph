-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: COMPILE pragmas; formal/check.sh refuses what --safe would.)
--
-- The operations the instruction sets share (Anamorph.Isa.Op), as the IR
-- the lifters build for them, compiled by agda2hs. Each is a function of
-- expressions, proved in Anamorph.Isa.Build.Flags to have the operation's
-- value wherever its operands have one. An operation has more than one
-- spelling here where the decompiled C reads better with one or the other:
-- a compare from its operands, an addition with a carry from a wider sum.
--
-- All read the state before the instruction; that they are written after it
-- is the framework's.
module Anamorph.Isa.Build where

open import Haskell.Prelude hiding (Eq)

open import Anamorph.IR.Expr
open import Anamorph.IR.Simplify using (cnst; kOf)

-- ---------------------------------------------------------------------------
-- Of one value

-- | Z and N.
zeroB : Expr → Expr
zeroB a = Rel Eq a (kOf a 0)
{-# COMPILE AGDA2HS zeroB #-}

negB : Expr → Expr
negB a = Rel Lt a (kOf a 0)
{-# COMPILE AGDA2HS negB #-}

-- ---------------------------------------------------------------------------
-- a + b and a - b: the carry, the borrow

carryAdd : Expr → Expr → Expr
carryAdd a b = Rel ULt (Bin Add a b) a
{-# COMPILE AGDA2HS carryAdd #-}

-- | x86's carry after a - b, and ARM's and the C28x's.
borrow : Expr → Expr → Expr
borrow a b = Rel ULt a b
{-# COMPILE AGDA2HS borrow #-}

unborrowed : Expr → Expr → Expr
unborrowed a b = Rel UGe a b
{-# COMPILE AGDA2HS unborrowed #-}

-- ---------------------------------------------------------------------------
-- Overflow, from the operands and the result r

overAdd : Expr → Expr → Expr → Expr
overAdd a b r = negB (Bin And (Bin Xor a r) (Bin Xor b r))
{-# COMPILE AGDA2HS overAdd #-}

overSub : Expr → Expr → Expr → Expr
overSub a b r = negB (Bin And (Bin Xor a b) (Bin Xor a r))
{-# COMPILE AGDA2HS overSub #-}

-- ---------------------------------------------------------------------------
-- With a carry in, or a borrow (one bit)

addC : Expr → Expr → Expr → Expr
addC a b c = Bin Add (Bin Add a b) (ZExt (widthOf a) c)
{-# COMPILE AGDA2HS addC #-}

subC : Expr → Expr → Expr → Expr
subC a b c = Bin Sub (Bin Sub a b) (ZExt (widthOf a) c)
{-# COMPILE AGDA2HS subC #-}

-- | The carry, from the result r; the borrow, from the operands.
carryAddC : Expr → Expr → Expr → Expr
carryAddC a r c = Sel c (Rel ULe r a) (Rel ULt r a)
{-# COMPILE AGDA2HS carryAddC #-}

borrowC : Expr → Expr → Expr → Expr
borrowC a b c = Sel c (Rel ULe a b) (Rel ULt a b)
{-# COMPILE AGDA2HS borrowC #-}

-- ---------------------------------------------------------------------------
-- Exact, in 64 bits: of operands of at most 32, as signed

exactAddB : Expr → Expr → Expr
exactAddB a b = Bin Add (SExt W64 a) (SExt W64 b)
{-# COMPILE AGDA2HS exactAddB #-}

exactSubB : Expr → Expr → Expr
exactSubB a b = Bin Sub (SExt W64 a) (SExt W64 b)
{-# COMPILE AGDA2HS exactSubB #-}

exactAddCB : Expr → Expr → Expr → Expr
exactAddCB a b c = Bin Add (exactAddB a b) (ZExt W64 c)
{-# COMPILE AGDA2HS exactAddCB #-}

exactSubCB : Expr → Expr → Expr → Expr
exactSubCB a b c = Bin Sub (exactSubB a b) (ZExt W64 c)
{-# COMPILE AGDA2HS exactSubCB #-}

-- | Below 0, and not above it: N xor V of the sum, and Z or that.
belowZero : Expr → Expr
belowZero e = Rel Lt e (kOf e 0)
{-# COMPILE AGDA2HS belowZero #-}

notAboveZero : Expr → Expr
notAboveZero e = Rel Le e (kOf e 0)
{-# COMPILE AGDA2HS notAboveZero #-}
