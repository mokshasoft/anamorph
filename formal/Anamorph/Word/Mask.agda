{-# OPTIONS --safe #-}
-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- Two numbers alike on the bits a mask names, and what an operation needs
-- of its operands for its result to be alike on a mask: bit by bit the
-- same bits, less those a constant settles (`&`, `|`); of a sum, a
-- difference or a product every bit below the highest asked for, as
-- carries only go up; of a shift by a constant the bits moved back.
-- (Flow.Bits asks for these; Flow.Bits.Sound is made of them.)
module Anamorph.Word.Mask where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
open import Data.Bool.Base using () renaming (_xor_ to _xorB_)
import Data.Bool.Properties as BP
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ℤP
open import Data.Integer.DivMod using (a≡a%ℕn+[a/ℕn]*n; _/ℕ_)
open import Data.Nat.Base as ℕ using (ℕ; suc; _∸_; _^_; _<_; _≤_; _<ᵇ_)
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Anamorph.Word using (add; and; andN; inv; mod2; modulus; mul; neg; or; orN; shiftRℕ; sub; xor; xorN)
open import Anamorph.Word.Arith using (mod2-*ʳ; mod2-*ˡ; mod2-+ʳ; mod2-+ˡ; mod2--ʳ; mod2--ˡ)
open import Anamorph.Word.BitLaws using (bitAt-below; mod2-andN; ones-bit)
open import Anamorph.Word.Bits using (andN-bit; bit-ext; bitAt; div-bit; mod-bit; mul-bit; orN-bit; xorN-bit)
open import Anamorph.Word.Laws using (modulus-split)
open import Anamorph.Word.Residue using (%ℕ-+ℤkd)
open import Anamorph.Word.Slice using (T-≡; ≡-T)

-- | Alike on the bits of m.
On : ℕ → ℕ → ℕ → Set
On m x y = ∀ i → bitAt m i ≡ true → bitAt x i ≡ bitAt y i

on-refl : ∀ m x → On m x x
on-refl m x i _ = refl

on-≡ : ∀ m {x y} → x ≡ y → On m x y
on-≡ m e i _ = cong (λ z → bitAt z i) e

-- (on fewer bits)
on-sub : ∀ {m n x y} → (∀ i → bitAt m i ≡ true → bitAt n i ≡ true) → On n x y → On m x y
on-sub s p i h = p i (s i h)

private
  T≢F : ∀ {A : Set} → true ≡ false → A
  T≢F ()

  below : ∀ n m i → m < 2 ^ n → bitAt m i ≡ true → (i <ᵇ n) ≡ true
  below n m i lt h = by (i <ᵇ n) refl
    where by : ∀ b → (i <ᵇ n) ≡ b → (i <ᵇ n) ≡ true
          by true  e = e
          by false e = T≢F (trans (sym h) (bitAt-below n m i lt e))

-- ---------------------------------------------------------------------------
-- Bit by bit

and-bit : ∀ w x y i → bitAt (and w x y) i ≡ ((bitAt x i ∧ bitAt y i) ∧ (i <ᵇ w))
and-bit w x y i = trans (mod-bit w (andN x y) i) (cong (_∧ (i <ᵇ w)) (andN-bit x y i))

or-bit : ∀ w x y i → bitAt (or w x y) i ≡ ((bitAt x i ∨ bitAt y i) ∧ (i <ᵇ w))
or-bit w x y i = trans (mod-bit w (orN x y) i) (cong (_∧ (i <ᵇ w)) (orN-bit x y i))

xor-bit : ∀ w x y i → bitAt (xor w x y) i ≡ ((bitAt x i xorB bitAt y i) ∧ (i <ᵇ w))
xor-bit w x y i = trans (mod-bit w (xorN x y) i) (cong (_∧ (i <ᵇ w)) (xorN-bit x y i))

module _ (w m : ℕ) {x x′ y y′ : ℕ} (p : On m x x′) (q : On m y y′) where
  on-and : On m (and w x y) (and w x′ y′)
  on-and i h = trans (and-bit w x y i) (trans (cong₂ (λ a b → (a ∧ b) ∧ (i <ᵇ w)) (p i h) (q i h)) (sym (and-bit w x′ y′ i)))

  on-or : On m (or w x y) (or w x′ y′)
  on-or i h = trans (or-bit w x y i) (trans (cong₂ (λ a b → (a ∨ b) ∧ (i <ᵇ w)) (p i h) (q i h)) (sym (or-bit w x′ y′ i)))

  on-xor : On m (xor w x y) (xor w x′ y′)
  on-xor i h = trans (xor-bit w x y i) (trans (cong₂ (λ a b → (a xorB b) ∧ (i <ᵇ w)) (p i h) (q i h)) (sym (xor-bit w x′ y′ i)))

-- The bits of m that k does not have.
less : ℕ → ℕ → ℕ
less m k = xorN m (andN m k)

less-bit : ∀ m k i → bitAt m i ≡ true → bitAt k i ≡ false → bitAt (less m k) i ≡ true
less-bit m k i h e = trans (xorN-bit m (andN m k) i) (trans (cong₂ _xorB_ h (trans (andN-bit m k i) (cong₂ _∧_ h e))) refl)

-- `& k`: of the bits k has; `| k`: of those it does not.
on-andk : ∀ w m k {x x′} → On (andN m k) x x′ → On m (and w x k) (and w x′ k)
on-andk w m k {x} {x′} p i h = trans (and-bit w x k i) (trans (cong (_∧ (i <ᵇ w)) (by (bitAt k i) refl)) (sym (and-bit w x′ k i)))
  where by : ∀ b → bitAt k i ≡ b → (bitAt x i ∧ bitAt k i) ≡ (bitAt x′ i ∧ bitAt k i)
        by true  e = cong (_∧ bitAt k i) (p i (trans (andN-bit m k i) (cong₂ _∧_ h e)))
        by false e = trans (cong (bitAt x i ∧_) e) (trans (BP.∧-zeroʳ (bitAt x i)) (sym (trans (cong (bitAt x′ i ∧_) e) (BP.∧-zeroʳ (bitAt x′ i)))))

on-ork : ∀ w m k {x x′} → On (less m k) x x′ → On m (or w x k) (or w x′ k)
on-ork w m k {x} {x′} p i h = trans (or-bit w x k i) (trans (cong (_∧ (i <ᵇ w)) (by (bitAt k i) refl)) (sym (or-bit w x′ k i)))
  where by : ∀ b → bitAt k i ≡ b → (bitAt x i ∨ bitAt k i) ≡ (bitAt x′ i ∨ bitAt k i)
        by false e = cong (_∨ bitAt k i) (p i (less-bit m k i h e))
        by true  e = trans (cong (bitAt x i ∨_) e) (trans (BP.∨-zeroʳ (bitAt x i)) (sym (trans (cong (bitAt x′ i ∨_) e) (BP.∨-zeroʳ (bitAt x′ i)))))

-- A truncation: of the bits below the width.
on-trunc : ∀ w m {x x′} → On (andN m (2 ^ w ∸ 1)) x x′ → On m (mod2 w (+ x)) (mod2 w (+ x′))
on-trunc w m {x} {x′} p i h = trans (mod-bit w x i) (trans (by (i <ᵇ w) refl) (sym (mod-bit w x′ i)))
  where by : ∀ b → (i <ᵇ w) ≡ b → (bitAt x i ∧ (i <ᵇ w)) ≡ (bitAt x′ i ∧ (i <ᵇ w))
        by true  e = cong (_∧ (i <ᵇ w)) (p i (trans (andN-bit m _ i) (cong₂ _∧_ h (trans (ones-bit w i) e))))
        by false e = trans (cong (bitAt x i ∧_) e) (trans (BP.∧-zeroʳ (bitAt x i)) (sym (trans (cong (bitAt x′ i ∧_) e) (BP.∧-zeroʳ (bitAt x′ i)))))

-- ---------------------------------------------------------------------------
-- Carries go up: below n

-- alike on the low n bits: the same number of n bits, and back
low-≡ : ∀ n {x x′} → On (2 ^ n ∸ 1) x x′ → mod2 n (+ x) ≡ mod2 n (+ x′)
low-≡ n {x} {x′} p = bit-ext _ _ λ i → trans (mod-bit n x i) (trans (by i (i <ᵇ n) refl) (sym (mod-bit n x′ i)))
  where by : ∀ i b → (i <ᵇ n) ≡ b → (bitAt x i ∧ (i <ᵇ n)) ≡ (bitAt x′ i ∧ (i <ᵇ n))
        by i true  e = cong (_∧ (i <ᵇ n)) (p i (trans (ones-bit n i) e))
        by i false e = trans (cong (bitAt x i ∧_) e) (trans (BP.∧-zeroʳ (bitAt x i)) (sym (trans (cong (bitAt x′ i ∧_) e) (BP.∧-zeroʳ (bitAt x′ i)))))

≡-low : ∀ n {x x′} i → mod2 n (+ x) ≡ mod2 n (+ x′) → (i <ᵇ n) ≡ true → bitAt x i ≡ bitAt x′ i
≡-low n {x} {x′} i e lt = trans (sym (at x)) (trans (cong (λ z → bitAt z i) e) (at x′))
  where at : ∀ z → bitAt (mod2 n (+ z)) i ≡ bitAt z i
        at z = trans (mod-bit n z i) (trans (cong (bitAt z i ∧_) lt) (BP.∧-identityʳ (bitAt z i)))

-- an integer's low k bits, from its low w (k ≤ w)
mod2-low : ∀ {k w} → k ≤ w → ∀ z → mod2 k (+ mod2 w z) ≡ mod2 k z
mod2-low {k} {w} le z = sym (trans (cong (mod2 k) eq) (%ℕ-+ℤkd (+ mod2 w z) (q ℤ.* + 2 ^ (w ∸ k)) (2 ^ k) ⦃ NP.m^n≢0 2 k ⦄))
  where
  q : ℤ
  q = (z /ℕ modulus w) ⦃ NP.m^n≢0 2 w ⦄
  eq : z ≡ + mod2 w z ℤ.+ (q ℤ.* + 2 ^ (w ∸ k)) ℤ.* + 2 ^ k
  eq = trans (a≡a%ℕn+[a/ℕn]*n z (modulus w) ⦃ NP.m^n≢0 2 w ⦄)
         (cong (λ v → + mod2 w z ℤ.+ v) (trans (cong (q ℤ.*_) (trans (cong +_ (modulus-split le)) (ℤP.pos-* (2 ^ (w ∸ k)) (2 ^ k))))
           (sym (ℤP.*-assoc q (+ 2 ^ (w ∸ k)) (+ 2 ^ k)))))

-- Two integers alike below n: reduced to any width, alike on a mask below n.
on-low : ∀ w m n {z z′} → m < 2 ^ n → mod2 n z ≡ mod2 n z′ → On m (mod2 w z) (mod2 w z′)
on-low w m n {z} {z′} lt e i h = by (i <ᵇ w) refl
  where
  i<n : suc i ≤ n
  i<n = NP.<ᵇ⇒< i n (≡-T (below n m i lt h))
  -- (the low i + 1 bits, of either)
  at : mod2 (suc i) z ≡ mod2 (suc i) z′
  at = trans (sym (mod2-low i<n z)) (trans (cong (λ v → mod2 (suc i) (+ v)) e) (mod2-low i<n z′))
  by : ∀ b → (i <ᵇ w) ≡ b → bitAt (mod2 w z) i ≡ bitAt (mod2 w z′) i
  by true  l = ≡-low (suc i) i (trans (mod2-low i<w z) (trans at (sym (mod2-low i<w z′)))) (T-≡ (NP.<⇒<ᵇ (NP.n<1+n i)))
    where i<w : suc i ≤ w
          i<w = NP.<ᵇ⇒< i w (≡-T l)
  by false l = trans (bitAt-below w _ i (mod2-< w z) l) (sym (bitAt-below w _ i (mod2-< w z′) l))
    where open import Anamorph.Word.Laws using (mod2-<)

module _ (w m n : ℕ) (lt : m < 2 ^ n) {x x′ y y′ : ℕ} (p : On (2 ^ n ∸ 1) x x′) (q : On (2 ^ n ∸ 1) y y′) where
  private
    ex : mod2 n (+ x) ≡ mod2 n (+ x′)
    ex = low-≡ n p
    ey : mod2 n (+ y) ≡ mod2 n (+ y′)
    ey = low-≡ n q

  on-add : On m (add w x y) (add w x′ y′)
  on-add = on-low w m n {+ x ℤ.+ + y} {+ x′ ℤ.+ + y′} lt
    (trans (sym (mod2-+ˡ n (+ x) (+ y))) (trans (cong (λ v → mod2 n (+ v ℤ.+ + y)) ex) (trans (mod2-+ˡ n (+ x′) (+ y))
      (trans (sym (mod2-+ʳ n (+ x′) (+ y))) (trans (cong (λ v → mod2 n (+ x′ ℤ.+ + v)) ey) (mod2-+ʳ n (+ x′) (+ y′)))))))

  on-minus : On m (sub w x y) (sub w x′ y′)
  on-minus = on-low w m n {+ x ℤ.- + y} {+ x′ ℤ.- + y′} lt
    (trans (sym (mod2--ˡ n (+ x) (+ y))) (trans (cong (λ v → mod2 n (+ v ℤ.- + y)) ex) (trans (mod2--ˡ n (+ x′) (+ y))
      (trans (sym (mod2--ʳ n (+ x′) (+ y))) (trans (cong (λ v → mod2 n (+ x′ ℤ.- + v)) ey) (mod2--ʳ n (+ x′) (+ y′)))))))

  on-mul : On m (mul w x y) (mul w x′ y′)
  on-mul = on-low w m n {+ x ℤ.* + y} {+ x′ ℤ.* + y′} lt
    (trans (sym (mod2-*ˡ n (+ x) (+ y))) (trans (cong (λ v → mod2 n (+ v ℤ.* + y)) ex) (trans (mod2-*ˡ n (+ x′) (+ y))
      (trans (sym (mod2-*ʳ n (+ x′) (+ y))) (trans (cong (λ v → mod2 n (+ x′ ℤ.* + v)) ey) (mod2-*ʳ n (+ x′) (+ y′)))))))

-- ---------------------------------------------------------------------------
-- Shifts by a constant: the bits moved back

on-shl : ∀ w m k {x x′} → On (shiftRℕ m k) x x′ → On m (mod2 w (+ (x ℕ.* 2 ^ k))) (mod2 w (+ (x′ ℕ.* 2 ^ k)))
on-shl w m k {x} {x′} p i h = trans (at x) (trans (cong (_∧ (i <ᵇ w)) (by (i <ᵇ k) refl)) (sym (at x′)))
  where
  at : ∀ z → bitAt (mod2 w (+ (z ℕ.* 2 ^ k))) i ≡ ((if i <ᵇ k then false else bitAt z (i ∸ k)) ∧ (i <ᵇ w))
  at z = trans (mod-bit w (z ℕ.* 2 ^ k) i) (cong (_∧ (i <ᵇ w)) (mul-bit k z i))
  by : ∀ b → (i <ᵇ k) ≡ b → (if i <ᵇ k then false else bitAt x (i ∸ k)) ≡ (if i <ᵇ k then false else bitAt x′ (i ∸ k))
  by true  e = trans (cong (if_then false else bitAt x (i ∸ k)) e) (sym (cong (if_then false else bitAt x′ (i ∸ k)) e))
  by false e = cong (if i <ᵇ k then false else_) (p (i ∸ k) (trans (div-bit k m (i ∸ k)) (trans (cong (bitAt m) (NP.m+[n∸m]≡n k≤i)) h)))
    where k≤i : k ≤ i
          k≤i = NP.≮⇒≥ λ l → T≢F (trans (sym (T-≡ (NP.<⇒<ᵇ l))) e)

on-shr : ∀ m k {x x′} → On (m ℕ.* 2 ^ k) x x′ → On m (shiftRℕ x k) (shiftRℕ x′ k)
on-shr m k {x} {x′} p i h = trans (div-bit k x i) (trans (p (k ℕ.+ i) up) (sym (div-bit k x′ i)))
  where
  ge : (k ℕ.+ i <ᵇ k) ≡ false
  ge = by (k ℕ.+ i <ᵇ k) refl
    where by : ∀ b → (k ℕ.+ i <ᵇ k) ≡ b → (k ℕ.+ i <ᵇ k) ≡ false
          by false e = e
          by true  e = ⊥-elim (NP.<⇒≱ (NP.<ᵇ⇒< (k ℕ.+ i) k (≡-T e)) (NP.m≤m+n k i))
            where open import Data.Empty using (⊥-elim)
  up : bitAt (m ℕ.* 2 ^ k) (k ℕ.+ i) ≡ true
  up = trans (mul-bit k m (k ℕ.+ i)) (trans (cong (if_then false else bitAt m (k ℕ.+ i ∸ k)) ge)
         (trans (cong (bitAt m) (NP.m+n∸m≡n k i)) h))
