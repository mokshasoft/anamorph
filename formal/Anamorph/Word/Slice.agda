{-# OPTIONS --safe #-}
-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- The bits of a word from o, w of them (plan 0.16, section 3: the parts of
-- a register written in place of the whole): a slice of and, or, xor and
-- complement is the operation on the slices, where the slice lies within
-- the word (o + w ≤ W). By bits, as Anamorph.Word.BitLaws.
module Anamorph.Word.Slice where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; _xor_; not; T)
import Data.Bool.Properties as BP
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Data.Nat.Base
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _^_; _<_; _≤_; _<ᵇ_; NonZero)
open import Data.Nat.DivMod using (_%_; _/_; m<n⇒m%n≡m; n%n≡0; m<n*o⇒m/o<n)
open import Data.Nat.Properties as NP
  using (m^n≢0; m∸n+n≡m; m+n∸n≡m; +-identityʳ; +-suc; *-suc; *-distribˡ-+; *-comm; n∸n≡0;
         m≤n⇒m<n∨m≡n; <ᵇ⇒<; <⇒<ᵇ; +-monoʳ-<; <-≤-trans)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Anamorph.Word using (andN; orN; xorN; and; or; xor; inv; mod2; modulus; shiftRℕ; odd)
open import Anamorph.Word.Bits
open import Anamorph.Word.Laws using (mod2-<)
open import Anamorph.Word.Residue using (negRes; negRes-%ℕ)

-- | w bits of v from bit o.
slice : ℕ → ℕ → ℕ → ℕ
slice o w v = mod2 w (+ shiftRℕ v o)

slice-bit : ∀ o w v i → bitAt (slice o w v) i ≡ (bitAt v (o + i) ∧ (i <ᵇ w))
slice-bit o w v i = trans (mod-bit w (shiftRℕ v o) i) (cong (_∧ (i <ᵇ w)) (div-bit o v i))

slice-< : ∀ o w v → slice o w v < 2 ^ w
slice-< o w v = mod2-< w (+ shiftRℕ v o)

-- ---------------------------------------------------------------------------
-- Within the word

T-≡ : ∀ {b} → T b → b ≡ true
T-≡ {true} _ = _≡_.refl

≡-T : ∀ {b} → b ≡ true → T b
≡-T refl = _

-- Below w, from o: below W.
lt-at : ∀ o w W i → o + w ≤ W → (i <ᵇ w) ≡ true → (o + i <ᵇ W) ≡ true
lt-at o w W i le h = T-≡ (<⇒<ᵇ (<-≤-trans (+-monoʳ-< o (<ᵇ⇒< i w (≡-T h))) le))

-- ---------------------------------------------------------------------------
-- and, or, xor

bin-bits : ∀ (g : Bool → Bool → Bool) a b c d → (c ≡ true → d ≡ true) → ((g a b ∧ d) ∧ c) ≡ (g (a ∧ c) (b ∧ c) ∧ c)
bin-bits g a b false d h = trans (BP.∧-zeroʳ (g a b ∧ d)) (sym (BP.∧-zeroʳ (g (a ∧ false) (b ∧ false))))
bin-bits g a b true  d h =
  trans (cong (λ z → (g a b ∧ z) ∧ true) (h refl))
    (trans (BP.∧-identityʳ (g a b ∧ true))
      (trans (BP.∧-identityʳ (g a b))
        (sym (trans (BP.∧-identityʳ (g (a ∧ true) (b ∧ true))) (cong₂ g (BP.∧-identityʳ a) (BP.∧-identityʳ b))))))

module _ (g : Bool → Bool → Bool) (opN : ℕ → ℕ → ℕ)
         (op-bit : ∀ m n i → bitAt (opN m n) i ≡ g (bitAt m i) (bitAt n i)) where

  op-slice-bit : ∀ o w W x y → o + w ≤ W → ∀ i
               → bitAt (slice o w (mod2 W (+ opN x y))) i ≡ bitAt (mod2 w (+ opN (slice o w x) (slice o w y))) i
  op-slice-bit o w W x y le i =
    trans (slice-bit o w (mod2 W (+ opN x y)) i)
      (trans (cong (_∧ (i <ᵇ w)) (trans (mod-bit W (opN x y) (o + i)) (cong (_∧ (o + i <ᵇ W)) (op-bit x y (o + i)))))
        (trans (bin-bits g (bitAt x (o + i)) (bitAt y (o + i)) (i <ᵇ w) (o + i <ᵇ W) (lt-at o w W i le))
          (sym (trans (mod-bit w (opN (slice o w x) (slice o w y)) i)
                 (cong (_∧ (i <ᵇ w)) (trans (op-bit (slice o w x) (slice o w y) i)
                                          (cong₂ g (slice-bit o w x i) (slice-bit o w y i))))))))

  op-slice : ∀ o w W x y → o + w ≤ W → slice o w (mod2 W (+ opN x y)) ≡ mod2 w (+ opN (slice o w x) (slice o w y))
  op-slice o w W x y le = bit-ext _ _ (op-slice-bit o w W x y le)

and-slice : ∀ o w W x y → o + w ≤ W → slice o w (and W x y) ≡ and w (slice o w x) (slice o w y)
and-slice = op-slice _∧_ andN andN-bit

or-slice : ∀ o w W x y → o + w ≤ W → slice o w (or W x y) ≡ or w (slice o w x) (slice o w y)
or-slice = op-slice _∨_ orN orN-bit

xor-slice : ∀ o w W x y → o + w ≤ W → slice o w (xor W x y) ≡ xor w (slice o w x) (slice o w y)
xor-slice = op-slice _xor_ xorN xorN-bit

-- ---------------------------------------------------------------------------
-- Complement: inv W x is 2^W - 1 - x, its bits those of x flipped

neg-suc : ∀ x → ℤ.- (+ x) ℤ.- (+ 1) ≡ -[1+ x ]
neg-suc zero    = refl
neg-suc (suc n) = cong (λ m → -[1+ suc m ]) (+-identityʳ n)

neg-res-by : ∀ d x .⦃ _ : NonZero d ⦄ → suc x < d ⊎ suc x ≡ d → negRes d (suc x % d) ≡ d ∸ suc x
neg-res-by d x (inj₁ l) = cong (negRes d) (m<n⇒m%n≡m l)
neg-res-by d x (inj₂ e) =
  trans (cong (λ z → negRes d (z % d)) e) (trans (cong (negRes d) (n%n≡0 d)) (sym (trans (cong (d ∸_) e) (n∸n≡0 d))))

inv-eq : ∀ W x → x < 2 ^ W → inv W x ≡ 2 ^ W ∸ suc x
inv-eq W x lt =
  trans (cong (λ z → (z ℤ.%ℕ modulus W) ⦃ m^n≢0 2 W ⦄) (neg-suc x))
    (trans (negRes-%ℕ x (2 ^ W) ⦃ m^n≢0 2 W ⦄) (neg-res-by (2 ^ W) x ⦃ m^n≢0 2 W ⦄ (m≤n⇒m<n∨m≡n lt)))

-- 2^(W+1) is the halves of 2^(W+1) - 1 - x and of x, with 1.
tot : ∀ b p h → 2 * (p + suc h) ≡ (bitN (not b) + 2 * p) + suc (bitN b + 2 * h)
tot true  p h = trans (*-distribˡ-+ 2 p (suc h)) (cong (λ z → 2 * p + z) (*-suc 2 h))
tot false p h = trans (*-distribˡ-+ 2 p (suc h)) (trans (cong (λ z → 2 * p + z) (*-suc 2 h)) (+-suc (2 * p) (suc (2 * h))))

shape : ∀ W b h → h < 2 ^ W → 2 ^ suc W ∸ suc (bitN b + 2 * h) ≡ bitN (not b) + 2 * (2 ^ W ∸ suc h)
shape W b h lt =
  trans (cong (λ z → 2 * z ∸ suc (bitN b + 2 * h)) (sym (m∸n+n≡m lt)))
    (trans (cong (_∸ suc (bitN b + 2 * h)) (tot b (2 ^ W ∸ suc h) h))
           (m+n∸n≡m (bitN (not b) + 2 * (2 ^ W ∸ suc h)) (suc (bitN b + 2 * h))))

half-< : ∀ W x → x < 2 ^ suc W → x / 2 < 2 ^ W
half-< W x lt = m<n*o⇒m/o<n (subst (x <_) (*-comm 2 (2 ^ W)) lt)

mutual
  comp-bit : ∀ W x i → x < 2 ^ W → bitAt (2 ^ W ∸ suc x) i ≡ (not (bitAt x i) ∧ (i <ᵇ W))
  comp-bit zero    zero i lt = trans (bitAt-0 i) (sym (BP.∧-zeroʳ (not (bitAt zero i))))
  comp-bit zero    (suc x) i (Data.Nat.Base.s≤s ())
  comp-bit (suc W) x i lt =
    subst (λ z → bitAt (2 ^ suc W ∸ suc z) i ≡ (not (bitAt z i) ∧ (i <ᵇ suc W))) (sym (split x))
          (comp-sh W (odd x) (x / 2) i (half-< W x lt))

  comp-sh : ∀ W b h i → h < 2 ^ W
          → bitAt (2 ^ suc W ∸ suc (bitN b + 2 * h)) i ≡ (not (bitAt (bitN b + 2 * h) i) ∧ (i <ᵇ suc W))
  comp-sh W b h i lt = trans (cong (λ z → bitAt z i) (shape W b h lt)) (comp-at W b h i lt)

  comp-at : ∀ W b h i → h < 2 ^ W
          → bitAt (bitN (not b) + 2 * (2 ^ W ∸ suc h)) i ≡ (not (bitAt (bitN b + 2 * h) i) ∧ (i <ᵇ suc W))
  comp-at W b h zero lt =
    trans (low (not b) (2 ^ W ∸ suc h)) (sym (trans (BP.∧-identityʳ _) (cong not (low b h))))
  comp-at W b h (suc i) lt =
    trans (cong (λ z → bitAt z i) (half (not b) (2 ^ W ∸ suc h)))
      (trans (comp-bit W h i lt) (cong (λ z → not (bitAt z i) ∧ (i <ᵇ W)) (sym (half b h))))

inv-bit : ∀ W x i → x < 2 ^ W → bitAt (inv W x) i ≡ (not (bitAt x i) ∧ (i <ᵇ W))
inv-bit W x i lt = trans (cong (λ z → bitAt z i) (inv-eq W x lt)) (comp-bit W x i lt)

inv-bits : ∀ a c d → (c ≡ true → d ≡ true) → ((not a ∧ d) ∧ c) ≡ (not (a ∧ c) ∧ c)
inv-bits a false d h = trans (BP.∧-zeroʳ (not a ∧ d)) (sym (BP.∧-zeroʳ (not (a ∧ false))))
inv-bits a true  d h =
  trans (cong (λ z → (not a ∧ z) ∧ true) (h refl))
    (trans (BP.∧-identityʳ (not a ∧ true))
      (trans (BP.∧-identityʳ (not a)) (sym (trans (BP.∧-identityʳ (not (a ∧ true))) (cong not (BP.∧-identityʳ a))))))

inv-slice-bit : ∀ o w W x → o + w ≤ W → x < 2 ^ W → ∀ i → bitAt (slice o w (inv W x)) i ≡ bitAt (inv w (slice o w x)) i
inv-slice-bit o w W x le lt i =
  trans (slice-bit o w (inv W x) i)
    (trans (cong (_∧ (i <ᵇ w)) (inv-bit W x (o + i) lt))
      (trans (inv-bits (bitAt x (o + i)) (i <ᵇ w) (o + i <ᵇ W) (lt-at o w W i le))
        (sym (trans (inv-bit w (slice o w x) i (slice-< o w x)) (cong (λ z → not z ∧ (i <ᵇ w)) (slice-bit o w x i))))))

inv-slice : ∀ o w W x → o + w ≤ W → x < 2 ^ W → slice o w (inv W x) ≡ inv w (slice o w x)
inv-slice o w W x le lt = bit-ext _ _ (inv-slice-bit o w W x le lt)
