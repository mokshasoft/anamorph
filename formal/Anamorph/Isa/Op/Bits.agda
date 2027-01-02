-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: Anamorph.Word.Halves is not; formal/check.sh refuses what
-- --safe would.)
--
-- Signs and bits shifted out, as single bits of a word: what the lifters'
-- bit tricks compute (the sign of an & of two ^s; the bit a shift by one
-- less, or by the rest of the width, leaves lowest).
module Anamorph.Isa.Op.Bits where

open import Data.Bool.Base using (Bool; true; false; T; if_then_else_; not; _∧_; _∨_; _xor_)
import Data.Bool.Properties as BP
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _∸_; _^_; _<_; _≤_; _<ᵇ_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Anamorph.Isa.Op
open import Anamorph.Isa.Op.Sum
open import Anamorph.Isa.Op.Laws
open import Anamorph.Word using (mod2; odd; bit; andN; orN; xorN; shl; shr; sar; shiftRℕ; shiftRℤ; signed)
import Anamorph.Word as Word
open import Anamorph.Word.Bits using (bitAt; bitAt-0; div-bit; mod-bit; mul-bit; below-bit; andN-bit; orN-bit; xorN-bit)
open import Anamorph.Word.Halves using (high-div)

-- ---------------------------------------------------------------------------
-- A bit, by either name

bitOf≡ : ∀ x i → bitOf x i ≡ bitAt x i
bitOf≡ x i = trans (div-bit i x 0) (cong (bitAt x) (NP.+-identityʳ i))

-- the low bit of a shift's result
odd-shr : ∀ x n → odd (shiftRℕ x n) ≡ bitAt x n
odd-shr = bitOf≡

-- | The sign is the top bit.
isNeg-bit : ∀ v x → x < 2 ^ suc v → isNeg (suc v) x ≡ bitAt x v
isNeg-bit v x lx = by (halvesOf (2 ^ v) x (subst (x <_) (dbl v) lx))
  where
  h = 2 ^ v
  topBit : ∀ b t → t < h → bitAt (t + top h b) v ≡ b
  topBit b t lt = trans (sym (bitOf≡ (t + top h b) v)) (trans (cong (λ n → odd (shiftRℕ (t + n) v)) (mulTop b))
                    (trans (cong odd (high-div v t (bit b) lt)) (oddBit b)))
    where mulTop : ∀ b → top h b ≡ h * bit b
          mulTop true  = sym (NP.*-identityʳ h)
          mulTop false = sym (NP.*-zeroʳ h)
          oddBit : ∀ b → odd (bit b) ≡ b
          oddBit true  = refl
          oddBit false = refl
  by : Halves h x → isNeg (suc v) x ≡ bitAt x v
  by (halves b t lt e) = trans (cong (isNeg (suc v)) e) (trans (isNeg-top v b t lt) (sym (trans (cong (λ n → bitAt n v) e) (topBit b t lt))))

private
  inside : ∀ v x → bitAt (mod2 (suc v) (+ x)) v ≡ bitAt x v
  inside v x = trans (mod-bit (suc v) x v) (trans (cong (bitAt x v ∧_) (lt-t (NP.n<1+n v))) (BP.∧-identityʳ (bitAt x v)))

-- | The sign of a bitwise operation: the operation on the signs.
isNeg-and : ∀ w x y → 0 < w → x < 2 ^ w → y < 2 ^ w → isNeg w (Word.and w x y) ≡ (isNeg w x ∧ isNeg w y)
isNeg-and (suc v) x y _ lx ly =
  trans (isNeg-bit v _ (mod2-<′ (andN x y))) (trans (inside v (andN x y)) (trans (andN-bit x y v)
    (sym (cong₂ _∧_ (isNeg-bit v x lx) (isNeg-bit v y ly)))))
  where open import Anamorph.Word.Laws using (mod2-<)
        mod2-<′ : ∀ n → mod2 (suc v) (+ n) < 2 ^ suc v
        mod2-<′ n = mod2-< (suc v) (+ n)

isNeg-xor : ∀ w x y → 0 < w → x < 2 ^ w → y < 2 ^ w → isNeg w (Word.xor w x y) ≡ (isNeg w x xor isNeg w y)
isNeg-xor (suc v) x y _ lx ly =
  trans (isNeg-bit v _ (mod2-<′ (xorN x y))) (trans (inside v (xorN x y)) (trans (xorN-bit x y v)
    (sym (cong₂ _xor_ (isNeg-bit v x lx) (isNeg-bit v y ly)))))
  where open import Anamorph.Word.Laws using (mod2-<)
        mod2-<′ : ∀ n → mod2 (suc v) (+ n) < 2 ^ suc v
        mod2-<′ n = mod2-< (suc v) (+ n)

-- ---------------------------------------------------------------------------
-- The last bit shifted out

private
  above : ∀ w x k → x < 2 ^ w → w ≤ k → bitAt x k ≡ false
  above w x k lx le = trans (cong (bitAt x) (sym (NP.m+[n∸m]≡n le))) (below-bit w x (k ∸ w) lx)

-- | The low bit of a shift to the right, by any count: that bit of the word.
odd-shr-w : ∀ w x k → x < 2 ^ w → odd (shr w x k) ≡ bitAt x k
odd-shr-w w x k lx = by (k <ᵇ w) refl
  where
  by : ∀ b → (k <ᵇ w) ≡ b → odd (if b then shiftRℕ x k else 0) ≡ bitAt x k
  by true  e = odd-shr x k
  by false e = sym (above w x k lx (NP.≮⇒≥ (λ l → no (trans (sym (lt-t l)) e))))
    where no : true ≡ false → _
          no ()

-- | To the right, by n from 1: what a shift by n - 1 leaves lowest.
shrOut-shr : ∀ w x n → x < 2 ^ w → shrOut x n ≡ odd (shr w x (n ∸ 1))
shrOut-shr w x n lx = trans (bitOf≡ x (n ∸ 1)) (sym (odd-shr-w w x (n ∸ 1) lx))

-- | To the left, by n up to the width: what a shift to the right by the
-- rest of the width leaves lowest (and for no shift, 0).
shlOut-shr : ∀ w x n → x < 2 ^ w → n ≤ w → shlOut w x n ≡ odd (shr w x (w ∸ n))
shlOut-shr w x n lx le =
  trans (bitOf≡ (x * 2 ^ n) w) (trans (mul-bit n x w) (trans (cong (λ b → if b then false else bitAt x (w ∸ n)) (lt-f le)) (sym (odd-shr-w w x (w ∸ n) lx))))

-- | To the left by more than the width: 0.
shlOut-big : ∀ w x n → w < n → shlOut w x n ≡ false
shlOut-big w x n lt = trans (bitOf≡ (x * 2 ^ n) w) (trans (mul-bit n x w) (cong (λ b → if b then false else bitAt x (w ∸ n)) (lt-t lt)))
