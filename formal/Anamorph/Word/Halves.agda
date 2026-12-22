-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- A register put together from its parts and taken apart (plan 0.16,
-- section 3; Prop's withSplits): on natural numbers, a part's bits are a
-- slice of the whole, the lowest part the low bits, the rest above them.
module Anamorph.Word.Halves where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _<_; _≤_; _∸_; NonZero)
open import Data.Nat.DivMod using (_/_; _%_; [m+kn]%n≡m%n; m<n⇒m%n≡m; m/n/o≡m/[n*o]; n/1≡n; +-distrib-/; m<n⇒m/n≡0; m*n/n≡m; m*n%n≡0)
open import Data.Nat.Properties using (m^n≢0; m*n≢0; ^-distribˡ-+-*; *-comm; +-assoc; +-identityʳ; *-suc; +-monoˡ-≤; *-monoʳ-≤; ≤-trans; m+[n∸m]≡n; m+n∸m≡n)
open import Data.Integer.Base using (+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Anamorph.Word using (mod2; modulus; shiftRℕ)
open import Anamorph.Word.Slice using (slice)

-- Shifting by nothing, and by two amounts one after the other.
shift-0 : ∀ x → shiftRℕ x 0 ≡ x
shift-0 x = n/1≡n x

div-cong : ∀ x {n o} .⦃ _ : NonZero n ⦄ .⦃ _ : NonZero o ⦄ → n ≡ o → x / n ≡ x / o
div-cong x refl = refl

shift-+ : ∀ x a b → shiftRℕ x (a + b) ≡ shiftRℕ (shiftRℕ x a) b
shift-+ x a b =
  trans (div-cong x {2 ^ (a + b)} {2 ^ a * 2 ^ b} ⦃ m^n≢0 2 (a + b) ⦄ ⦃ m*n≢0 (2 ^ a) (2 ^ b) ⦃ m^n≢0 2 a ⦄ ⦃ m^n≢0 2 b ⦄ ⦄ (^-distribˡ-+-* 2 a b))
        (sym (m/n/o≡m/[n*o] x (2 ^ a) (2 ^ b) ⦃ m^n≢0 2 a ⦄ ⦃ m^n≢0 2 b ⦄ ⦃ m*n≢0 (2 ^ a) (2 ^ b) ⦃ m^n≢0 2 a ⦄ ⦃ m^n≢0 2 b ⦄ ⦄))

-- A slice of what is shifted: a slice further up.
slice-shift : ∀ k b m a → slice k b (shiftRℕ m a) ≡ slice (a + k) b m
slice-shift k b m a = cong (λ z → mod2 b (+ z)) (sym (shift-+ m a k))

-- The lowest slice: the low bits.
slice-0 : ∀ b m → slice 0 b m ≡ mod2 b (+ m)
slice-0 b m = cong (λ z → mod2 b (+ z)) (shift-0 m)

-- The low bits, of a low part with something above it.
low-mod : ∀ a n y → n < 2 ^ a → mod2 a (+ (n + 2 ^ a * y)) ≡ n
low-mod a n y lt =
  trans (cong (λ z → mod2 a (+ (n + z))) (*-comm (2 ^ a) y))
        (trans ([m+kn]%n≡m%n n y (2 ^ a) ⦃ m^n≢0 2 a ⦄) (m<n⇒m%n≡m ⦃ m^n≢0 2 a ⦄ lt))

low-part : ∀ a n y → n < 2 ^ a → slice 0 a (n + 2 ^ a * y) ≡ n
low-part a n y lt = trans (slice-0 a (n + 2 ^ a * y)) (low-mod a n y lt)

-- What is above the low part.
high-lt : ∀ a n y → n < 2 ^ a → (n % 2 ^ a) ⦃ m^n≢0 2 a ⦄ + ((y * 2 ^ a) % 2 ^ a) ⦃ m^n≢0 2 a ⦄ < 2 ^ a
high-lt a n y lt =
  subst (λ z → z < 2 ^ a) (sym (cong₂ _+_ (m<n⇒m%n≡m ⦃ m^n≢0 2 a ⦄ lt) (m*n%n≡0 y (2 ^ a) ⦃ m^n≢0 2 a ⦄)))
        (subst (λ z → z < 2 ^ a) (sym (+-identityʳ n)) lt)

high-div : ∀ a n y → n < 2 ^ a → shiftRℕ (n + 2 ^ a * y) a ≡ y
high-div a n y lt =
  trans (cong (λ z → shiftRℕ (n + z) a) (*-comm (2 ^ a) y))
        (trans (+-distrib-/ n (y * 2 ^ a) ⦃ m^n≢0 2 a ⦄ (high-lt a n y lt))
               (trans (cong (λ z → z + ((y * 2 ^ a) / 2 ^ a) ⦃ m^n≢0 2 a ⦄) (m<n⇒m/n≡0 ⦃ m^n≢0 2 a ⦄ lt)) (m*n/n≡m y (2 ^ a) ⦃ m^n≢0 2 a ⦄)))

high-part : ∀ a k b n y → n < 2 ^ a → slice (a + k) b (n + 2 ^ a * y) ≡ slice k b y
high-part a k b n y lt = trans (sym (slice-shift k b (n + 2 ^ a * y) a)) (cong (slice k b) (high-div a n y lt))

-- A low part and what is above it: below the two widths.
comb-< : ∀ a b n y → n < 2 ^ a → y < 2 ^ b → n + 2 ^ a * y < 2 ^ (a + b)
comb-< a b n y ln ly =
  ≤-trans (+-monoˡ-≤ (2 ^ a * y) ln)
    (subst (λ z → z ≤ 2 ^ (a + b)) (*-suc (2 ^ a) y)
       (subst (λ z → 2 ^ a * suc y ≤ z) (sym (^-distribˡ-+-* 2 a b)) (*-monoʳ-≤ (2 ^ a) ly)))

-- An offset past a part: the part's width, then the rest.
∸-split : ∀ base b0 o → base + b0 ≤ o → o ∸ base ≡ b0 + (o ∸ (base + b0))
∸-split base b0 o le =
  trans (cong (_∸ base) (sym (m+[n∸m]≡n le)))
        (trans (cong (_∸ base) (+-assoc base b0 (o ∸ (base + b0)))) (m+n∸m≡n base (b0 + (o ∸ (base + b0)))))
