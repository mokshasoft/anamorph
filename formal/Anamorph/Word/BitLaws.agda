-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# OPTIONS --safe #-}
-- Laws of andN, orN and xorN, each a law of Bool at every bit
-- (Anamorph.Word.Bits), and of them with masks: what the simplifier's
-- bitwise rules need (plan 0.16, section 2).
module Anamorph.Word.BitLaws where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; _xor_; not; if_then_else_)
import Data.Bool.Properties as BP
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _^_; _<_; _<ᵇ_; z≤n; s≤s)
open import Data.Nat.Properties as NP using (m^n>0; m∸n+n≡m; +-comm)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Anamorph.Word using (andN; orN; xorN; mod2; modulus)
open import Anamorph.Word.Bits
open import Anamorph.Word.Laws using (mod2-id)

-- ---------------------------------------------------------------------------
-- Laws of Bool, at every bit

andN-comm : ∀ x y → andN x y ≡ andN y x
andN-comm x y = bit-ext _ _ λ i → trans (andN-bit x y i) (trans (BP.∧-comm (bitAt x i) (bitAt y i)) (sym (andN-bit y x i)))

orN-comm : ∀ x y → orN x y ≡ orN y x
orN-comm x y = bit-ext _ _ λ i → trans (orN-bit x y i) (trans (BP.∨-comm (bitAt x i) (bitAt y i)) (sym (orN-bit y x i)))

xorN-comm : ∀ x y → xorN x y ≡ xorN y x
xorN-comm x y = bit-ext _ _ λ i → trans (xorN-bit x y i) (trans (BP.xor-comm (bitAt x i) (bitAt y i)) (sym (xorN-bit y x i)))

andN-assoc : ∀ x y z → andN (andN x y) z ≡ andN x (andN y z)
andN-assoc x y z = bit-ext _ _ λ i →
  trans (andN-bit (andN x y) z i) (trans (cong (_∧ bitAt z i) (andN-bit x y i))
    (trans (BP.∧-assoc (bitAt x i) (bitAt y i) (bitAt z i))
      (sym (trans (andN-bit x (andN y z) i) (cong (bitAt x i ∧_) (andN-bit y z i))))))

orN-assoc : ∀ x y z → orN (orN x y) z ≡ orN x (orN y z)
orN-assoc x y z = bit-ext _ _ λ i →
  trans (orN-bit (orN x y) z i) (trans (cong (_∨ bitAt z i) (orN-bit x y i))
    (trans (BP.∨-assoc (bitAt x i) (bitAt y i) (bitAt z i))
      (sym (trans (orN-bit x (orN y z) i) (cong (bitAt x i ∨_) (orN-bit y z i))))))

andN-idem : ∀ x → andN x x ≡ x
andN-idem x = bit-ext _ _ λ i → trans (andN-bit x x i) (BP.∧-idem (bitAt x i))

orN-idem : ∀ x → orN x x ≡ x
orN-idem x = bit-ext _ _ λ i → trans (orN-bit x x i) (BP.∨-idem (bitAt x i))

xorN-self : ∀ x → xorN x x ≡ 0
xorN-self x = bit-0 _ λ i → trans (xorN-bit x x i) (BP.xor-same (bitAt x i))

orN-0 : ∀ x → orN x 0 ≡ x
orN-0 x = bit-ext _ _ λ i → trans (orN-bit x 0 i) (trans (cong (bitAt x i ∨_) (bitAt-0 i)) (BP.∨-identityʳ (bitAt x i)))

xorN-0 : ∀ x → xorN x 0 ≡ x
xorN-0 x = bit-ext _ _ λ i → trans (xorN-bit x 0 i) (trans (cong (bitAt x i xor_) (bitAt-0 i)) (BP.xor-identityʳ (bitAt x i)))

andN-0 : ∀ x → andN x 0 ≡ 0
andN-0 x = bit-0 _ λ i → trans (andN-bit x 0 i) (trans (cong (bitAt x i ∧_) (bitAt-0 i)) (BP.∧-zeroʳ (bitAt x i)))

-- (x | y) & q = (x & q) | (y & q)
andN-orN : ∀ x y q → andN (orN x y) q ≡ orN (andN x q) (andN y q)
andN-orN x y q = bit-ext _ _ λ i →
  trans (andN-bit (orN x y) q i) (trans (cong (_∧ bitAt q i) (orN-bit x y i))
    (trans (BP.∧-distribʳ-∨ (bitAt q i) (bitAt x i) (bitAt y i))
      (sym (trans (orN-bit (andN x q) (andN y q) i) (cong₂ _∨_ (andN-bit x q i) (andN-bit y q i))))))

-- (x & p) | (x & q) = x & (p | q)
orN-andN : ∀ x p q → orN (andN x p) (andN x q) ≡ andN x (orN p q)
orN-andN x p q = bit-ext _ _ λ i →
  trans (orN-bit (andN x p) (andN x q) i) (trans (cong₂ _∨_ (andN-bit x p i) (andN-bit x q i))
    (trans (sym (BP.∧-distribˡ-∨ (bitAt x i) (bitAt p i) (bitAt q i)))
      (sym (trans (andN-bit x (orN p q) i) (cong (bitAt x i ∧_) (orN-bit p q i))))))

-- ---------------------------------------------------------------------------
-- Below 2^w

-- | The mask of w bits, 2^w - 1: bit i set when i < w.
ones-bit : ∀ w i → bitAt (2 ^ w ∸ 1) i ≡ (i <ᵇ w)
ones-bit zero    i = bitAt-0 i
ones-bit (suc w) i = onesS w i (2 ^ w ∸ 1) (m∸n+n≡m (m^n>0 2 w)) (ones-bit w)
  where
  -- 2^(w+1) - 1 is 1 and twice 2^w - 1
  onesS : ∀ w i p → p + 1 ≡ 2 ^ w → (∀ i → bitAt p i ≡ (i <ᵇ w)) → bitAt (2 ^ suc w ∸ 1) i ≡ (i <ᵇ suc w)
  onesS w i p eq ih = trans (cong (λ z → bitAt z i) (shape w p eq)) (bits w i p ih)
    where
    shape : ∀ w p → p + 1 ≡ 2 ^ w → 2 ^ suc w ∸ 1 ≡ bitN true + 2 * p
    shape w p eq = trans (cong (λ z → 2 * z ∸ 1) (sym eq)) (dbl p)
      where dbl : ∀ p → 2 * (p + 1) ∸ 1 ≡ suc (2 * p)
            dbl p = trans (cong (λ z → z ∸ 1) (NP.*-distribˡ-+ 2 p 1))
                          (trans (cong (_∸ 1) (+-comm (2 * p) 2)) refl)
    bits : ∀ w i p → (∀ i → bitAt p i ≡ (i <ᵇ w)) → bitAt (bitN true + 2 * p) i ≡ (i <ᵇ suc w)
    bits w zero    p _  = low true p
    bits w (suc i) p ih = trans (cong (λ z → bitAt z i) (half true p)) (ih i)

-- (bit i of x when x < 2^w, for i ≥ w: clear)
bitAt-below : ∀ w x i → x < 2 ^ w → (i <ᵇ w) ≡ false → bitAt x i ≡ false
bitAt-below w x i lt ge = by (below-or w i)
  where by : _ → bitAt x i ≡ false
        by (inj₁ p) = ⊥-bool (trans (sym p) ge)
          where ⊥-bool : true ≡ false → bitAt x i ≡ false
                ⊥-bool ()
        by (inj₂ (j , refl)) = below-bit w x j lt

-- every bit of x, and below w
bit-mask : ∀ w x i → x < 2 ^ w → (bitAt x i ∧ (i <ᵇ w)) ≡ bitAt x i
bit-mask w x i lt = by (i <ᵇ w) refl
  where by : ∀ b → (i <ᵇ w) ≡ b → (bitAt x i ∧ (i <ᵇ w)) ≡ bitAt x i
        by true  p = trans (cong (bitAt x i ∧_) p) (BP.∧-identityʳ (bitAt x i))
        by false p = trans (cong (bitAt x i ∧_) p) (trans (BP.∧-zeroʳ (bitAt x i)) (sym (bitAt-below w x i lt p)))

-- | x & (2^w - 1) = x, for x < 2^w.
andN-ones : ∀ w x → x < 2 ^ w → andN x (2 ^ w ∸ 1) ≡ x
andN-ones w x lt = bit-ext _ _ λ i → trans (andN-bit x (2 ^ w ∸ 1) i) (trans (cong (bitAt x i ∧_) (ones-bit w i)) (bit-mask w x i lt))

-- | x mod 2^w = x & (2^w - 1).
mod2-andN : ∀ w x → mod2 w (+ x) ≡ andN x (2 ^ w ∸ 1)
mod2-andN w x = bit-ext _ _ λ i → trans (mod-bit w x i) (sym (trans (andN-bit x (2 ^ w ∸ 1) i) (cong (bitAt x i ∧_) (ones-bit w i))))

-- of two numbers below 2^w: below 2^w
andN-<ˡ : ∀ w x y → x < 2 ^ w → andN x y < 2 ^ w
andN-<ˡ w x y lt = bit-below w _ λ j → trans (andN-bit x y (w + j)) (cong (_∧ bitAt y (w + j)) (below-bit w x j lt))

andN-<ʳ : ∀ w x y → y < 2 ^ w → andN x y < 2 ^ w
andN-<ʳ w x y lt = subst (_< 2 ^ w) (andN-comm y x) (andN-<ˡ w y x lt)

orN-< : ∀ w x y → x < 2 ^ w → y < 2 ^ w → orN x y < 2 ^ w
orN-< w x y lx ly = bit-below w _ λ j → trans (orN-bit x y (w + j)) (cong₂ _∨_ (below-bit w x j lx) (below-bit w y j ly))

xorN-< : ∀ w x y → x < 2 ^ w → y < 2 ^ w → xorN x y < 2 ^ w
xorN-< w x y lx ly = bit-below w _ λ j → trans (xorN-bit x y (w + j)) (cong₂ _xor_ (below-bit w x j lx) (below-bit w y j ly))

-- the operators of Anamorph.Word on values below 2^w: no reduction needed
and-id : ∀ w x y → x < 2 ^ w → mod2 w (+ andN x y) ≡ andN x y
and-id w x y lt = mod2-id w (andN-<ˡ w x y lt)

or-id : ∀ w x y → x < 2 ^ w → y < 2 ^ w → mod2 w (+ orN x y) ≡ orN x y
or-id w x y lx ly = mod2-id w (orN-< w x y lx ly)

xor-id : ∀ w x y → x < 2 ^ w → y < 2 ^ w → mod2 w (+ xorN x y) ≡ xorN x y
xor-id w x y lx ly = mod2-id w (xorN-< w x y lx ly)
