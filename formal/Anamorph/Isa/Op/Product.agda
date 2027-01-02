-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: Anamorph.Word.Halves, below it, is not; formal/check.sh
-- refuses what --safe would.)
--
-- The halves of an exact result (a product, signed or not, or one with a
-- sum added), from a word twice as wide: of an integer z, reduced to 2n
-- bits, the low n bits are z's, and the high n are z / 2^n's, rounded down.
module Anamorph.Isa.Op.Product where

open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.Integer.DivMod using (_/ℕ_; _%ℕ_; a≡a%ℕn+[a/ℕn]*n)
import Data.Integer.Properties as ℤP
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _^_; _<_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Anamorph.Isa.Op.Sar using (shift-more)
open import Anamorph.Isa.Op.Sum using (lt-t)
open import Anamorph.Word using (mod2; modulus; shr; shiftRℕ; shiftRℤ; signed; sext)
open import Anamorph.Word.Arith using (mod2-*ˡ; mod2-*ʳ)
open import Anamorph.Word.Laws using (mod2-mod2ℤ)
open import Anamorph.Word.Residue using (%ℕ-+ℤkd)

-- | The halves of an integer of 2n bits, as the manuals say them.
loHalf hiHalf : ℕ → ℤ → ℕ
loHalf n z = mod2 n z
hiHalf n z = mod2 n (shiftRℤ z n)

lo-wide : ∀ n z → mod2 n (+ mod2 (n + n) z) ≡ loHalf n z
lo-wide n z = mod2-mod2ℤ (NP.m≤m+n n n) z

hi-wide : ∀ n z → 0 < n → mod2 n (+ shr (n + n) (mod2 (n + n) z) n) ≡ hiHalf n z
hi-wide n z p =
  trans (cong (λ b → mod2 n (+ (Data.Bool.Base.if b then shiftRℕ r n else 0))) (lt-t (NP.m<m+n n p)))
    (sym (trans (cong (λ y → mod2 n (shiftRℤ y n)) split)
      (trans (cong (mod2 n) (shift-more r (q ℤ.* + (2 ^ n)) n))
        (%ℕ-+ℤkd (+ shiftRℕ r n) q (2 ^ n) ⦃ NP.m^n≢0 2 n ⦄))))
  where
  import Data.Bool.Base
  nz = NP.m^n≢0 2 (n + n)
  r = mod2 (n + n) z
  q = (z /ℕ 2 ^ (n + n)) ⦃ nz ⦄
  split : z ≡ + r ℤ.+ (q ℤ.* + (2 ^ n)) ℤ.* + (2 ^ n)
  split = trans (a≡a%ℕn+[a/ℕn]*n z (2 ^ (n + n)) ⦃ nz ⦄)
            (cong (λ y → + r ℤ.+ y) (trans (cong (λ m → q ℤ.* m) (trans (cong +_ (NP.^-distribˡ-+-* 2 n n)) (ℤP.pos-* (2 ^ n) (2 ^ n))))
              (sym (ℤP.*-assoc q (+ (2 ^ n)) (+ (2 ^ n))))))

-- | A product of sign-extended words: the exact signed one, reduced.
mul-sext : ∀ n w x y → mod2 w (+ sext n w x ℤ.* + sext n w y) ≡ mod2 w (signed n x ℤ.* signed n y)
mul-sext n w x y = trans (mod2-*ˡ w (signed n x) (+ sext n w y)) (mod2-*ʳ w (signed n x) (signed n y))
