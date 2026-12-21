-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# OPTIONS --safe #-}
-- Arithmetic modulo 2^w: a reduction inside a sum, difference or product
-- can be left out (the simplifier's constant chains: (x + p) + q is
-- x + (p + q) at w bits). Plan 0.16, section 2.
module Anamorph.Word.Arith where

open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.Integer.DivMod using (a≡a%ℕn+[a/ℕn]*n)
import Data.Integer.Properties as ℤP
open import Data.Nat.Base using (ℕ)
open import Data.Nat.Properties using (m^n≢0)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

open import Anamorph.Word using (mod2; modulus)
open import Anamorph.Word.Laws using (mod2-id; mod2-<)
open import Anamorph.Word.Residue using (%ℕ-+ℤkd)

private
  q : ℕ → ℤ → ℤ
  q w a = (a ℤ./ℕ modulus w) ⦃ m^n≢0 2 w ⦄

  -- a is its residue and a multiple of 2^w
  parts : ∀ w a → a ≡ + mod2 w a ℤ.+ q w a ℤ.* + modulus w
  parts w a = a≡a%ℕn+[a/ℕn]*n a (modulus w) ⦃ m^n≢0 2 w ⦄

  -- a multiple of 2^w makes no difference
  drop : ∀ w z k → mod2 w (z ℤ.+ k ℤ.* + modulus w) ≡ mod2 w z
  drop w z k = %ℕ-+ℤkd z k (modulus w) ⦃ m^n≢0 2 w ⦄

  -- (r + m) + b = (r + b) + m
  swap : ∀ r m b → (r ℤ.+ m) ℤ.+ b ≡ (r ℤ.+ b) ℤ.+ m
  swap r m b = trans (ℤP.+-assoc r m b) (trans (cong (λ z → r ℤ.+ z) (ℤP.+-comm m b)) (sym (ℤP.+-assoc r b m)))

mod2-mod2 : ∀ w a → mod2 w (+ mod2 w a) ≡ mod2 w a
mod2-mod2 w a = mod2-id w (mod2-< w a)

-- | In a sum, a reduced operand is as good as the operand.
mod2-+ˡ : ∀ w a b → mod2 w (+ mod2 w a ℤ.+ b) ≡ mod2 w (a ℤ.+ b)
mod2-+ˡ w a b = sym (trans (cong (λ z → mod2 w (z ℤ.+ b)) (parts w a))
  (trans (cong (mod2 w) (swap (+ mod2 w a) (q w a ℤ.* + modulus w) b)) (drop w (+ mod2 w a ℤ.+ b) (q w a))))

mod2-+ʳ : ∀ w a b → mod2 w (a ℤ.+ + mod2 w b) ≡ mod2 w (a ℤ.+ b)
mod2-+ʳ w a b = trans (cong (mod2 w) (ℤP.+-comm a (+ mod2 w b)))
                      (trans (mod2-+ˡ w b a) (cong (mod2 w) (ℤP.+-comm b a)))

-- | In a difference.
mod2--ʳ : ∀ w a b → mod2 w (a ℤ.- + mod2 w b) ≡ mod2 w (a ℤ.- b)
mod2--ʳ w a b = sym (trans (cong (λ z → mod2 w (a ℤ.- z)) (parts w b))
  (trans (cong (λ z → mod2 w (a ℤ.+ z)) (ℤP.neg-distrib-+ (+ mod2 w b) (q w b ℤ.* + modulus w)))
  (trans (cong (mod2 w) (sym (ℤP.+-assoc a (ℤ.- + mod2 w b) (ℤ.- (q w b ℤ.* + modulus w)))))
  (trans (cong (λ z → mod2 w ((a ℤ.- + mod2 w b) ℤ.+ z)) (ℤP.neg-distribˡ-* (q w b) (+ modulus w)))
         (drop w (a ℤ.- + mod2 w b) (ℤ.- q w b))))))

mod2--ˡ : ∀ w a b → mod2 w (+ mod2 w a ℤ.- b) ≡ mod2 w (a ℤ.- b)
mod2--ˡ w a b = mod2-+ˡ w a (ℤ.- b)

-- | In a product.
mod2-*ˡ : ∀ w a b → mod2 w (+ mod2 w a ℤ.* b) ≡ mod2 w (a ℤ.* b)
mod2-*ˡ w a b = sym (trans (cong (λ z → mod2 w (z ℤ.* b)) (parts w a))
  (trans (cong (mod2 w) (ℤP.*-distribʳ-+ b (+ mod2 w a) (q w a ℤ.* + modulus w)))
  (trans (cong (λ z → mod2 w (+ mod2 w a ℤ.* b ℤ.+ z)) (rearr (q w a) (+ modulus w) b))
         (drop w (+ mod2 w a ℤ.* b) (q w a ℤ.* b)))))
  where
  -- (k * d) * b = (k * b) * d
  rearr : ∀ k d b → k ℤ.* d ℤ.* b ≡ k ℤ.* b ℤ.* d
  rearr k d b = trans (ℤP.*-assoc k d b) (trans (cong (λ z → k ℤ.* z) (ℤP.*-comm d b)) (sym (ℤP.*-assoc k b d)))

mod2-*ʳ : ∀ w a b → mod2 w (a ℤ.* + mod2 w b) ≡ mod2 w (a ℤ.* b)
mod2-*ʳ w a b = trans (cong (mod2 w) (ℤP.*-comm a (+ mod2 w b)))
                      (trans (mod2-*ˡ w b a) (cong (mod2 w) (ℤP.*-comm b a)))
