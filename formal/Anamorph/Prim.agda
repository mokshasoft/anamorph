{-# OPTIONS --safe #-}
-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- The integer operations the extracted code uses (plan 0.16, section 2).
--
-- Each is defined here on the standard library's ℤ (which is agda2hs's
-- Integer: both are Agda's builtin Int), and that definition is what the
-- proofs compute with. In the Haskell, a rewrite rule of
-- formal/agda2hs.yaml puts GHC's own function in its place. That file is
-- the trusted list: for every input, GHC's function is the definition
-- here. So each is total on both sides: where GHC would fail (a division
-- by zero, a negative power), the Haskell side is a function of
-- formal/ghc/Anamorph/Prim/GHC.hs that gives what is defined here.
--
-- Nothing here is compiled itself; only its uses are, rewritten.
module Anamorph.Prim where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; _xor_; if_then_else_)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
open import Data.Integer.DivMod using (_/ℕ_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; _^_; _≡ᵇ_; _%_; _/_)

open import Anamorph.Word using (tdiv; tmod)

-- ---------------------------------------------------------------------------
-- Arithmetic and comparison (GHC: +, -, *, negate, ==, <, <=, min, max)

addI subI mulI minI maxI : ℤ → ℤ → ℤ
addI = ℤ._+_
subI = ℤ._-_
mulI = ℤ._*_
-- As GHC's min and max, by a comparison: the standard library's ℤ._⊓_ and
-- ℤ._⊔_ go through ℕ._⊓_ and ℕ._⊔_, which are no builtins and take one suc
-- at a time, so near 2^64 Agda cannot compute them (Once's
-- docs/performance-patterns.md A10; 2026-12-21, 1.5 GB was not enough).
minI x y = if x ℤ.≤ᵇ y then x else y
maxI x y = if x ℤ.≤ᵇ y then y else x

negI : ℤ → ℤ
negI = ℤ.-_

eqI : ℤ → ℤ → Bool
eqI (+ m)    (+ n)    = m ≡ᵇ n
eqI -[1+ m ] -[1+ n ] = m ≡ᵇ n
eqI _        _        = false

ltI leI : ℤ → ℤ → Bool
ltI = ℤ._<ᵇ_
leI = ℤ._≤ᵇ_

-- ---------------------------------------------------------------------------
-- Bits (GHC: Data.Bits .&., .|., xor, on two's complement integers)

-- Of naturals, a bit at a time from the bottom until both are 0 (no
-- operation here sets a bit where both are clear). The fuel, m + n, is
-- never what stops it (a number m has at most m bits); it only shows Agda that
-- it stops. No with and no where (Once's docs/performance-patterns.md A1,
-- A2): the stop is decided by bitsAt, given the value of x + y.
odd : ℕ → Bool
odd n = n % 2 ≡ᵇ 1

bit : Bool → ℕ
bit b = if b then 1 else 0

bitsOf : (Bool → Bool → Bool) → ℕ → ℕ → ℕ → ℕ
bitsAt : (Bool → Bool → Bool) → ℕ → ℕ → ℕ → ℕ → ℕ

bitsOf f zero    x y = 0
bitsOf f (suc k) x y = bitsAt f k x y (x ℕ.+ y)

-- s is x + y: 0 exactly when both are.
bitsAt f k x y zero    = 0
bitsAt f k x y (suc _) = bit (f (odd x) (odd y)) ℕ.+ 2 ℕ.* bitsOf f k (x / 2) (y / 2)

andN orN xorN : ℕ → ℕ → ℕ
andN m n = bitsOf _∧_ (m ℕ.+ n) m n
orN  m n = bitsOf _∨_ (m ℕ.+ n) m n
xorN m n = bitsOf _xor_ (m ℕ.+ n) m n

-- -[1+ m ] is the complement of m (every bit of m flipped, and the
-- infinitely many above set).
andI orI xorI : ℤ → ℤ → ℤ
andI (+ a)    (+ b)    = + andN a b
andI (+ a)    -[1+ m ] = + (a ∸ andN a m)          -- a and not m
andI -[1+ m ] (+ b)    = + (b ∸ andN b m)
andI -[1+ m ] -[1+ n ] = -[1+ orN m n ]            -- not (m or n)
orI  (+ a)    (+ b)    = + orN a b
orI  (+ a)    -[1+ m ] = -[1+ m ∸ andN m a ]       -- not (m and not a)
orI  -[1+ m ] (+ b)    = -[1+ m ∸ andN m b ]
orI  -[1+ m ] -[1+ n ] = -[1+ andN m n ]           -- not (m and n)
xorI (+ a)    (+ b)    = + xorN a b
xorI (+ a)    -[1+ m ] = -[1+ xorN a m ]
xorI -[1+ m ] (+ b)    = -[1+ xorN m b ]
xorI -[1+ m ] -[1+ n ] = + xorN m n

-- ---------------------------------------------------------------------------
-- Powers and division (GHC: Anamorph.Prim.GHC, guarded)

-- 2^k; 0 for a negative k (GHC's ^ fails there).
pow2 : ℤ → ℤ
pow2 (+ k)    = + (2 ^ k)
pow2 -[1+ _ ] = + 0

-- Division rounding down (Haskell's div) and its remainder (mod); by 0,
-- 0 and x (GHC's fail).
divI modI : ℤ → ℤ → ℤ
divI x (+ zero)   = + 0
divI x (+ suc n)  = x /ℕ suc n
divI x -[1+ n ]   = (ℤ.- x) /ℕ suc n
modI x d = x ℤ.- d ℤ.* divI x d

-- Division toward zero (quot) and its remainder (rem); by 0, 0 and x.
quotI remI : ℤ → ℤ → ℤ
quotI = tdiv
remI  = tmod
