-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: Anamorph.C.PrintE is compiled by agda2hs.)
--
-- The bounds of exact results (plan 0.16, section 4, C6b): a sum of
-- numbers of a and b bits has one bit more than the wider, a product
-- their sum; signed numbers by the half range of k bits, -2^k to 2^k.
module Anamorph.C.PrintE.Sound.Arith where

open import Data.Bool.Base using (Bool; true; false; T; _∧_; if_then_else_)
open import Data.Unit.Base using (tt)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_; _∸_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂) renaming (_×_ to _⊗_)
import Data.Nat.Properties as ℕP
import Data.Nat.DivMod as ℕD
import Data.Integer.Properties as ℤP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂; subst; sym)

open import Anamorph.C.Syntax using (Ty)
open import Anamorph.C.Int using (fits)
open import Anamorph.C.IntLaws using (lt-T; le-T; ∧-l; ∧-r)
open import Anamorph.Prim using (maxI; minI)
open import Anamorph.Word using (clz; clzFrom; ctz; popcnt; shiftRℕ)
open import Anamorph.C.PrintE.Sound.Base using (T-true; up; fitsIn+; fitsIn-; nn-fits; fitsNeg)

-- The half range of k bits.
SB : ℕ → ℤ → Set
SB k z = (ℤ.- (+ (2 ^ k)) ℤ.≤ z) ⊗ (z ℤ.< + (2 ^ k))

-- (T-tests as equations)
Tb : ∀ b → T b → b ≡ true
Tb true _ = refl

bT : ∀ b → b ≡ true → T b
bT true _ = tt

-- A signed bound is the half range of a bit less; an unsigned one of as
-- many bits.
sgnSB : ∀ k z → fits (Ty true (+ k)) z ≡ true → SB (k ∸ 1) z
sgnSB k z h = ℤP.≤ᵇ⇒≤ (bT _ (∧-l h)) , ℤP.<ᵇ⇒< (bT _ (∧-r h))

SB-sgn : ∀ k z → SB (k ∸ 1) z → fits (Ty true (+ k)) z ≡ true
SB-sgn k z (l , u) = cong₂ _∧_ (Tb _ (ℤP.≤⇒≤ᵇ l)) (Tb _ (ℤP.<⇒<ᵇ u))

unsSB : ∀ k z → fits (Ty false (+ k)) z ≡ true → SB k z
unsSB k (+ n)    h = ℤP.neg-≤-pos , ℤP.<ᵇ⇒< (bT _ (∧-r h))
unsSB k -[1+ n ] ()

-- (the half range of an operand: by its bound, as the printer's swP less one)
opIx : Bool → ℕ → ℕ
opIx true  k = k ∸ 1
opIx false k = k

opSB : ∀ neg k z → fits (Ty neg (+ k)) z ≡ true → SB (opIx neg k) z
opSB true  k z h = sgnSB k z h
opSB false k z h = unsSB k z h

-- A wider half range.
SB-mono : ∀ {a b z} → a ℕ.≤ b → SB a z → SB b z
SB-mono {a} {b} le (l , u) =
  ℤP.≤-trans (ℤP.neg-mono-≤ (ℤ.+≤+ (ℕP.^-monoʳ-≤ 2 le))) l ,
  ℤP.<-≤-trans u (ℤ.+≤+ (ℕP.^-monoʳ-≤ 2 le))

-- (2^a + 2^b is at most 2^(c+1), c at least both)
pow2-sum : ∀ a b c → a ℕ.≤ c → b ℕ.≤ c → 2 ^ a ℕ.+ 2 ^ b ℕ.≤ 2 ^ suc c
pow2-sum a b c la lb =
  ℕP.≤-trans (ℕP.+-mono-≤ (ℕP.^-monoʳ-≤ 2 la) (ℕP.^-monoʳ-≤ 2 lb))
             (ℕP.≤-reflexive (cong (2 ^ c ℕ.+_) (sym (ℕP.+-identityʳ (2 ^ c)))))

-- (the negated sum)
negSum : ∀ a b → ℤ.- (+ a) ℤ.+ ℤ.- (+ b) ≡ ℤ.- (+ (a ℕ.+ b))
negSum a b = trans (sym (ℤP.neg-distrib-+ (+ a) (+ b))) (cong ℤ.-_ (sym (ℤP.pos-+ a b)))

-- A sum and a difference: one bit more than the wider.
add-SB : ∀ a b c → a ℕ.≤ c → b ℕ.≤ c → ∀ x y → SB a x → SB b y → SB (suc c) (x ℤ.+ y)
add-SB a b c la lb x y (lx , ux) (ly , uy) =
  ℤP.≤-trans (ℤP.neg-mono-≤ (ℤ.+≤+ (pow2-sum a b c la lb)))
    (subst (ℤ._≤ x ℤ.+ y) (negSum (2 ^ a) (2 ^ b)) (ℤP.+-mono-≤ lx ly)) ,
  ℤP.<-≤-trans (subst (x ℤ.+ y ℤ.<_) (sym (ℤP.pos-+ (2 ^ a) (2 ^ b))) (ℤP.+-mono-< ux uy))
    (ℤ.+≤+ (pow2-sum a b c la lb))

sub-SB : ∀ a b c → a ℕ.≤ c → b ℕ.≤ c → ∀ x y → SB a x → SB b y → SB (suc c) (x ℤ.- y)
sub-SB a b c la lb x y (lx , ux) (ly , uy) =
  ℤP.≤-trans (ℤP.neg-mono-≤ (ℤ.+≤+ (pow2-sum a b c la lb)))
    (ℤP.<⇒≤ (subst (ℤ._< x ℤ.- y) (negSum (2 ^ a) (2 ^ b)) (ℤP.+-mono-≤-< lx (ℤP.neg-mono-< uy)))) ,
  ℤP.<-≤-trans (subst (x ℤ.- y ℤ.<_) (sym (ℤP.pos-+ (2 ^ a) (2 ^ b)))
                  (ℤP.+-mono-<-≤ ux (subst (ℤ.- y ℤ.≤_) (ℤP.neg-involutive (+ (2 ^ b))) (ℤP.neg-mono-≤ ly))))
    (ℤ.+≤+ (pow2-sum a b c la lb))

-- (a half range by the absolute value)
SB-abs : ∀ k z → SB k z → ℤ.∣ z ∣ ℕ.≤ 2 ^ k
SB-abs k (+ n)    s = ℕP.<⇒≤ (fitsIn+ k n (SB-sgn (suc k) (+ n) s))
SB-abs k -[1+ n ] s = fitsIn- k n (SB-sgn (suc k) -[1+ n ] s)

abs-SB : ∀ k z → ℤ.∣ z ∣ ℕ.< 2 ^ k → SB k z
abs-SB k (+ n)    h = sgnSB (suc k) (+ n) (nn-fits true k n h)
abs-SB k -[1+ n ] h = sgnSB (suc k) -[1+ n ] (fitsNeg k n (ℕP.<⇒≤ h))

-- A product: the sum of the bits, and one for the sign.
mul-SB : ∀ a b x y → SB a x → SB b y → SB (suc (a ℕ.+ b)) (x ℤ.* y)
mul-SB a b x y sx sy =
  abs-SB (suc (a ℕ.+ b)) (x ℤ.* y)
    (ℕP.≤-<-trans (subst (ℕ._≤ 2 ^ (a ℕ.+ b)) (sym (ℤP.∣i*j∣≡∣i∣*∣j∣ x y))
                     (subst (ℤ.∣ x ∣ ℕ.* ℤ.∣ y ∣ ℕ.≤_) (sym (ℕP.^-distribˡ-+-* 2 a b))
                        (ℕP.*-mono-≤ (SB-abs a x sx) (SB-abs b y sy))))
                  (ℕP.^-monoʳ-< 2 (ℕ.s≤s (ℕ.s≤s ℕ.z≤n)) (ℕP.n<1+n (a ℕ.+ b))))

-- Not negative, below 2^a and 2^b: the sum below 2^(c+1), the product
-- below 2^(a+b).
add-nat : ∀ a b c → a ℕ.≤ c → b ℕ.≤ c → ∀ x y → x ℕ.< 2 ^ a → y ℕ.< 2 ^ b → x ℕ.+ y ℕ.< 2 ^ suc c
add-nat a b c la lb x y hx hy = ℕP.<-≤-trans (ℕP.+-mono-< hx hy) (pow2-sum a b c la lb)

mul-nat : ∀ a b x y → x ℕ.< 2 ^ a → y ℕ.< 2 ^ b → x ℕ.* y ℕ.< 2 ^ (a ℕ.+ b)
mul-nat a b x y hx hy = subst (x ℕ.* y ℕ.<_) (sym (ℕP.^-distribˡ-+-* 2 a b)) (ℕP.*-mono-< hx hy)

-- (a count over w bits is at most w: Word's clz, ctz, popcnt)
popcnt-≤ : ∀ w x → popcnt w x ℕ.≤ w
popcnt-≤ zero    x = ℕ.z≤n
popcnt-≤ (suc w) x = ℕP.+-mono-≤ (ℕP.≤-pred (ℕD.m%n<n x 2)) (popcnt-≤ w (x ℕ./ 2))

ctzS : ∀ b w x → (if b then 0 else suc (ctz w (x ℕ./ 2))) ℕ.≤ suc w
ctz-≤ : ∀ w x → ctz w x ℕ.≤ w
ctzS true  w x = ℕ.z≤n
ctzS false w x = ℕ.s≤s (ctz-≤ w (x ℕ./ 2))
ctz-≤ zero    x = ℕ.z≤n
ctz-≤ (suc w) x = ctzS (x ℕ.% 2 ℕ.≡ᵇ 1) w x

clzS : ∀ b x i → (if b then 0 else suc (clzFrom x i)) ℕ.≤ suc i
clzFrom-≤ : ∀ x i → clzFrom x i ℕ.≤ i
clzS true  x i = ℕ.z≤n
clzS false x i = ℕ.s≤s (clzFrom-≤ x i)
clzFrom-≤ x zero    = ℕ.z≤n
clzFrom-≤ x (suc i) = clzS (shiftRℕ x i ℕ.% 2 ℕ.≡ᵇ 1) x i

clz-≤ : ∀ w x → clz w x ℕ.≤ w
clz-≤ w x = clzFrom-≤ x w

-- (w below 2^w)
n<2^n : ∀ n → n ℕ.< 2 ^ n
n<2^n zero    = ℕ.s≤s ℕ.z≤n
n<2^n (suc n) = ℕP.<-≤-trans (ℕ.s≤s (n<2^n n)) (subst (suc (2 ^ n) ℕ.≤_) (cong (2 ^ n ℕ.+_) (sym (ℕP.+-identityʳ (2 ^ n))))
                  (subst (ℕ._≤ 2 ^ n ℕ.+ 2 ^ n) (ℕP.+-comm (2 ^ n) 1) (ℕP.+-monoʳ-≤ (2 ^ n) (ℕP.m^n>0 2 n))))
