{-# OPTIONS --safe #-}
-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- What the instruction sets have in common: the operations their manuals
-- describe, each said once, for the specs of the machines (x86-64, ARM, the
-- C28x, Hexagon) to be written with. They are definitions to be read beside
-- a manual: each is the textbook one, in the integers, and never the trick
-- a lifter computes it by. That the tricks give the same is
-- Anamorph.Isa.Op.Laws'; that the IR a lifter builds does, is
-- Anamorph.Isa.Build.Sound's.
--
-- A word of w bits is a natural number below 2^w (Anamorph.Word), a flag a
-- Bool. Where the manuals differ the operation takes no side: a subtraction
-- gives the borrow, which is x86's carry and the opposite of ARM's and the
-- C28x's (`noBorrow`); a shift gives what it shifts out last, and the spec
-- says what a count of 0 or one past the width does to the flags.
module Anamorph.Isa.Op where

open import Data.Bool.Base using (Bool; true; false; if_then_else_; not; _∧_; _∨_; _xor_)
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _∸_; _^_; _<ᵇ_; _≤ᵇ_; _≡ᵇ_)

open import Anamorph.Word using (mod2; modulus; signed; odd; bit; shiftRℕ; shiftRℤ)

-- ---------------------------------------------------------------------------
-- Of one word

-- Bit i.
bitOf : ℕ → ℕ → Bool
bitOf x i = odd (shiftRℕ x i)

-- Zero, and the sign: a word read as signed is below 0.
isZero : ℕ → Bool
isZero x = x ≡ᵇ 0

isNeg : ℕ → ℕ → Bool
isNeg w x = signed w x ℤ.<ᵇ + 0

-- Whether an integer is a signed number of w bits.
fits : ℕ → ℤ → Bool
fits w z = (ℤ.- + (2 ^ (w ∸ 1)) ℤ.≤ᵇ z) ∧ (z ℤ.<ᵇ + (2 ^ (w ∸ 1)))

-- ---------------------------------------------------------------------------
-- Add and subtract, with a carry or a borrow in

-- A result, and what it says besides: whether it was too large for an
-- unsigned word (too small, of a subtraction), and for a signed one.
record Sum : Set where
  constructor sum
  field
    value : ℕ
    carry : Bool
    over  : Bool
open Sum public

-- x + y + c, as it is, and signed.
exactAdd : ℕ → ℕ → Bool → ℕ
exactAdd x y c = x + y + bit c

exactAddS : ℕ → ℕ → ℕ → Bool → ℤ
exactAddS w x y c = signed w x ℤ.+ signed w y ℤ.+ + bit c

addWith : ℕ → ℕ → ℕ → Bool → Sum
addWith w x y c = record
  { value = mod2 w (+ exactAdd x y c)
  ; carry = modulus w ≤ᵇ exactAdd x y c
  ; over  = not (fits w (exactAddS w x y c)) }

-- x - y - b: its carry is the borrow.
exactSub : ℕ → ℕ → Bool → ℤ
exactSub x y b = + x ℤ.- + y ℤ.- + bit b

exactSubS : ℕ → ℕ → ℕ → Bool → ℤ
exactSubS w x y b = signed w x ℤ.- signed w y ℤ.- + bit b

subWith : ℕ → ℕ → ℕ → Bool → Sum
subWith w x y b = record
  { value = mod2 w (exactSub x y b)
  ; carry = exactSub x y b ℤ.<ᵇ + 0
  ; over  = not (fits w (exactSubS w x y b)) }

-- The carry of ARM and the C28x after a subtraction.
noBorrow : Sum → Bool
noBorrow s = not (carry s)

-- ---------------------------------------------------------------------------
-- Shifts: the value is the word's (Anamorph.Word's shl, shr and sar, which
-- shift everything out for a count of w or more); here, the last bit
-- shifted out, for a count of 1 or more.

-- to the left: the bit just above the word
shlOut : ℕ → ℕ → ℕ → Bool
shlOut w x n = bitOf (x * 2 ^ n) w

-- to the right: the bit just below it, of the word (0 above it) and of the
-- word read as signed (its sign above it)
shrOut : ℕ → ℕ → Bool
shrOut x n = bitOf x (n ∸ 1)

sarOut : ℕ → ℕ → ℕ → Bool
sarOut w x n = odd (mod2 1 (shiftRℤ (signed w x) (n ∸ 1)))

-- A rotation to the right by n, below w, and to the left.
rotr rotl : ℕ → ℕ → ℕ → ℕ
rotr w x n = mod2 w (+ (shiftRℕ x n + x * 2 ^ (w ∸ n)))
rotl w x n = mod2 w (+ (x * 2 ^ n + shiftRℕ x (w ∸ n)))

-- ---------------------------------------------------------------------------
-- Parts of a word

-- (The n bits from bit o up are Anamorph.Word.Slice's `slice o n x`, and the
-- word with them replaced by v's low n Anamorph.Word.Insert's `insert o n v x`.)

-- The low n bits as a signed number, at w bits.
signBits : ℕ → ℕ → ℕ → ℕ
signBits w n x = mod2 w (signed n (mod2 n (+ x)))

-- Two words as one, the first above the second, of n bits.
join : ℕ → ℕ → ℕ → ℕ
join n hi lo = lo + 2 ^ n * hi

-- ---------------------------------------------------------------------------
-- The nearest number of n bits, signed or not, as a word of w

clampZ : ℤ → ℤ → ℤ → ℤ
clampZ lo hi z = if z ℤ.<ᵇ lo then lo else (if hi ℤ.<ᵇ z then hi else z)

satS satU : ℕ → ℕ → ℤ → ℕ
satS w n z = mod2 w (clampZ (ℤ.- + (2 ^ (n ∸ 1))) (+ (2 ^ (n ∸ 1)) ℤ.- + 1) z)
satU w n z = mod2 w (clampZ (+ 0) (+ (2 ^ n) ℤ.- + 1) z)

-- ---------------------------------------------------------------------------
-- The flags, and the conditions on them

record Flags : Set where
  constructor flags
  field
    N Z C V : Bool
open Flags public

-- What both of ARM's instruction sets and x86 test. (`lowerC`: of a carry
-- that is a borrow; `lowerNC`: of one that is its opposite.)
less lessEq : Flags → Bool
less f   = N f xor V f
lessEq f = Z f ∨ less f

belowEqB higherC : Flags → Bool
belowEqB f = C f ∨ Z f            -- x86's BE: borrow, or zero
higherC f  = C f ∧ not (Z f)      -- ARM's HI, the C28x's

-- The flags of a compare of x with y, the carry a borrow.
cmpFlags : ℕ → ℕ → ℕ → Flags
cmpFlags w x y = record
  { N = isNeg w (value s) ; Z = isZero (value s) ; C = carry s ; V = over s }
  where s = subWith w x y false
