{-# OPTIONS --safe #-}
-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- Laws of the words (Anamorph.Word) that the simplifier's rules need: what
-- every operation gives is a word of its width, a word is its own residue,
-- and the width rules of core/Disasm/IR/Typed/Simplify.hs (a ZExt, SExt or
-- Trunc of another) keep the value, at every width.
module Anamorph.Word.Laws where

open import Anamorph.Word
open import Data.Bool.Base using (true; false; T; if_then_else_)
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.Integer.DivMod using (n%ℕd<d)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; _^_; _<_; _≤_; _<ᵇ_; _+_; _*_; _%_; _/_; z≤n; s≤s)
open import Data.Nat.DivMod using (m<n⇒m%n≡m; m≡m%n+[m/n]*n; [m+kn]%n≡m%n)
open import Data.Nat.Properties
  using (m^n≢0; ^-monoʳ-≤; <⇒<ᵇ; <-≤-trans; ≤-trans; ≤-refl; ^-distribˡ-+-*; m∸n+n≡m; *-assoc;
         <⇒≤)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

-- ---------------------------------------------------------------------------
-- Words are below 2^w, and their own residue

mod2-< : ∀ w z → mod2 w z < modulus w
mod2-< w z = n%ℕd<d z (modulus w) ⦃ m^n≢0 2 w ⦄

mod2-id : ∀ w {x} → x < modulus w → mod2 w (+ x) ≡ x
mod2-id w lt = m<n⇒m%n≡m ⦃ m^n≢0 2 w ⦄ lt

-- 2^u ≤ 2^w for u ≤ w: a word of u bits is one of w bits.
modulus-mono : ∀ {u w} → u ≤ w → modulus u ≤ modulus w
modulus-mono u≤w = ^-monoʳ-≤ 2 u≤w

widen : ∀ {u w x} → u ≤ w → x < modulus u → x < modulus w
widen u≤w lt = <-≤-trans lt (modulus-mono u≤w)

-- ---------------------------------------------------------------------------
-- Residues of residues: x mod 2^v mod 2^w is x mod 2^w, for w ≤ v.

-- m % (k * d) % d ≡ m % d.
%-of-multiple : ∀ m k d .⦃ _ : ℕ.NonZero d ⦄ .⦃ _ : ℕ.NonZero (k * d) ⦄ →
                m % (k * d) % d ≡ m % d
%-of-multiple m k d =
  sym (trans (cong (_% d) (m≡m%n+[m/n]*n m (k * d)))
             (trans (cong (λ t → (m % (k * d) + t) % d) (sym (*-assoc (m / (k * d)) k d)))
                    ([m+kn]%n≡m%n (m % (k * d)) (m / (k * d) * k) d)))

-- 2^v = 2^(v ∸ w) * 2^w, for w ≤ v.
modulus-split : ∀ {w v} → w ≤ v → modulus v ≡ modulus (v ∸ w) * modulus w
modulus-split {w} {v} w≤v =
  trans (cong (2 ^_) (sym (m∸n+n≡m w≤v))) (^-distribˡ-+-* 2 (v ∸ w) w)

-- The same, for any divisor that is a multiple of d.
%-of-multiple′ : ∀ x m k d → m ≡ k * d → .⦃ _ : ℕ.NonZero m ⦄ .⦃ _ : ℕ.NonZero d ⦄ →
                 x % m % d ≡ x % d
%-of-multiple′ x .(k * d) k d refl = %-of-multiple x k d

mod2-mod2 : ∀ {w v} → w ≤ v → ∀ x → mod2 w (+ mod2 v (+ x)) ≡ mod2 w (+ x)
mod2-mod2 {w} {v} w≤v x =
  %-of-multiple′ x (modulus v) (modulus (v ∸ w)) (modulus w) (modulus-split w≤v)
    ⦃ m^n≢0 2 v ⦄ ⦃ m^n≢0 2 w ⦄

-- ---------------------------------------------------------------------------
-- Reading as signed

-- A word below half of 2^v reads as itself.
signed-small : ∀ v x → x < 2 ^ (v ∸ 1) → signed v x ≡ + x
signed-small v x lt with x <ᵇ 2 ^ (v ∸ 1) | <⇒<ᵇ lt
... | true | _ = refl

-- A word of u bits, u < v, is below half of 2^v.
below-half : ∀ {u v x} → u < v → x < modulus u → x < 2 ^ (v ∸ 1)
below-half {u} {suc v} (s≤s u≤v) lt = widen u≤v lt

-- ---------------------------------------------------------------------------
-- The width rules of simplifyT (core/Disasm/IR/Typed/Simplify.hs). x is a
-- word of u bits throughout; the outer node's width is w, the inner's v.

-- ZExt (ZExt x) = ZExt x: "twice is once".
zext-zext : ∀ u v w x → zext v w (zext u v x) ≡ zext u w x
zext-zext u v w x = refl

-- SExt (ZExt x) = ZExt x: "its sign bit is 0" (u < v ≤ w).
sext-zext : ∀ {u v w x} → u < v → v ≤ w → x < modulus u →
            sext v w (zext u v x) ≡ zext u w x
sext-zext {u} {v} {w} {x} u<v v≤w lt =
  trans (cong (mod2 w) (signed-small v x (below-half u<v lt)))
        (mod2-id w (widen (≤-trans (<⇒≤ u<v) v≤w) lt))

-- Trunc (ZExt x) = x's low w bits: as it was, if w ≥ u ...
trunc-zext-wide : ∀ {u v w x} → u ≤ w → x < modulus u → trunc v w (zext u v x) ≡ zext u w x
trunc-zext-wide {u} {v} {w} u≤w lt = mod2-id w (widen u≤w lt)

-- ... and x truncated, if w < u.
trunc-zext-narrow : ∀ u v w x → trunc v w (zext u v x) ≡ trunc u w x
trunc-zext-narrow u v w x = refl

-- Trunc (Trunc x) = Trunc x (w ≤ v).
trunc-trunc : ∀ {u v w} → w ≤ v → ∀ x → trunc v w (trunc u v x) ≡ trunc u w x
trunc-trunc {u} {v} {w} w≤v x = mod2-mod2 w≤v x
