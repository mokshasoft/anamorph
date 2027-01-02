-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# OPTIONS --safe #-}
--
-- Exact results in a wider word: a sum or a difference of two signed words,
-- with a carry or a borrow, taken two bits wider or more, is the exact one,
-- so that whether it fits, and its sign, can be read there.
module Anamorph.Isa.Op.Wide where

open import Data.Bool.Base using (Bool; true; false; T; if_then_else_; not; _∧_; _∨_)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ℤP
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _∸_; _^_; _<_; _≤_; _<ᵇ_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)

open import Anamorph.Isa.Op
open import Anamorph.Isa.Op.Sum
open import Anamorph.Word using (mod2; modulus; signed; bit; sext; zext)
open import Anamorph.Word.Laws using (mod2-id; mod2-signed; signed-small; signed-big; signed-neg; signed-sext)

-- An integer within signed v + 1 bits.
In± : ℕ → ℤ → Set
In± h z = (ℤ.- + h ℤ.≤ z) × (z ℤ.< + h)

-- | Such an integer, as a word, reads as itself.
signed-fit : ∀ v z → In± (2 ^ v) z → signed (suc v) (mod2 (suc v) z) ≡ z
signed-fit v (+ n) (_ , hi) =
  trans (cong (signed (suc v)) (mod2-id (suc v) (NP.<-≤-trans lt (subst (2 ^ v ≤_) (sym (dbl v)) (NP.m≤m+n (2 ^ v) (2 ^ v))))))
        (signed-small (suc v) n lt)
  where lt : n < 2 ^ v
        lt = ℤP.drop‿+<+ hi
signed-fit v -[1+ j ] (lo , _) = signed-neg v j (ℤP.drop‿+≤+ (subst₂ ℤ._≤_ refl (ℤP.neg-involutive (+ (2 ^ v))) (ℤP.neg-mono-≤ lo)))

-- | A word read as signed is within its width.
signed-in : ∀ v x → x < 2 ^ suc v → In± (2 ^ v) (signed (suc v) x)
signed-in v x lx = by (halvesOf h x (subst (x <_) (dbl v) lx))
  where
  h = 2 ^ v
  low : ∀ b t → t < h → In± h (+ t ℤ.- + top h b)
  low false t lt = subst (In± h) (pos-diff t) (ℤP.≤-trans (ℤP.neg-mono-≤ (ℤ.+≤+ z≤n)) (ℤ.+≤+ z≤n) , ℤ.+<+ lt)
  low true  t lt = subst (ℤ._≤ + t ℤ.- + h) (ℤP.+-identityˡ (ℤ.- + h)) (ℤP.+-monoˡ-≤ (ℤ.- + h) {+ 0} {+ t} (ℤ.+≤+ z≤n))
                 , ℤP.≤-<-trans (subst (+ t ℤ.- + h ℤ.≤_) (ℤP.+-identityʳ (+ t)) (ℤP.+-monoʳ-≤ (+ t) (ℤP.neg-mono-≤ (ℤ.+≤+ (z≤n {h}))))) (ℤ.+<+ lt)
  by : Halves h x → In± h (signed (suc v) x)
  by (halves b t lt e) = subst (In± h) (sym (trans (cong (signed (suc v)) e) (signed-top v b t lt))) (low b t lt)

private
  bit≤1 : ∀ c → bit c ≤ 1
  bit≤1 true  = s≤s z≤n
  bit≤1 false = z≤n

  negSum : ∀ m n → ℤ.- + m ℤ.+ ℤ.- + n ≡ ℤ.- + (m + n)
  negSum m n = sym (ℤP.neg-distrib-+ (+ m) (+ n))

-- | The exact sum: within two bits more.
addS-in : ∀ v V x y c → suc (suc v) ≤ V → x < 2 ^ suc v → y < 2 ^ suc v → In± (2 ^ V) (exactAddS (suc v) x y c)
addS-in v V x y c le lx ly = low , high
  where
  h = 2 ^ v
  H = 2 ^ V
  h≤ : (h + h) + h ≤ H
  h≤ = NP.≤-trans (NP.≤-trans (NP.+-monoʳ-≤ (h + h) (NP.m≤m+n h h)) (NP.≤-reflexive (sym (trans (dbl (suc v)) (cong₂ _+_ (dbl v) (dbl v)))))) (NP.^-monoʳ-≤ 2 le)
  sx = signed (suc v) x
  sy = signed (suc v) y
  ix = signed-in v x lx
  iy = signed-in v y ly
  low : ℤ.- + H ℤ.≤ sx ℤ.+ sy ℤ.+ + bit c
  low = ℤP.≤-trans (ℤP.neg-mono-≤ (ℤ.+≤+ (NP.≤-trans (NP.m≤m+n (h + h) h) h≤)))
          (ℤP.≤-trans (subst (ℤ._≤ sx ℤ.+ sy) (negSum h h) (ℤP.+-mono-≤ (proj₁ ix) (proj₁ iy)))
            (subst (ℤ._≤ sx ℤ.+ sy ℤ.+ + bit c) (ℤP.+-identityʳ (sx ℤ.+ sy)) (ℤP.+-monoʳ-≤ (sx ℤ.+ sy) (ℤ.+≤+ z≤n))))
  high : sx ℤ.+ sy ℤ.+ + bit c ℤ.< + H
  high = ℤP.<-≤-trans (ℤP.+-mono-<-≤ (ℤP.+-mono-< (proj₂ ix) (proj₂ iy)) (ℤ.+≤+ (NP.≤-trans (bit≤1 c) (NP.m^n>0 2 v)))) (ℤ.+≤+ h≤)

-- | The exact difference, the same.
subS-in : ∀ v V x y b → suc (suc v) ≤ V → x < 2 ^ suc v → y < 2 ^ suc v → In± (2 ^ V) (exactSubS (suc v) x y b)
subS-in v V x y b le lx ly = low , high
  where
  h = 2 ^ v
  H = 2 ^ V
  h≤ : (h + h) + h ≤ H
  h≤ = NP.≤-trans (NP.≤-trans (NP.+-monoʳ-≤ (h + h) (NP.m≤m+n h h)) (NP.≤-reflexive (sym (trans (dbl (suc v)) (cong₂ _+_ (dbl v) (dbl v)))))) (NP.^-monoʳ-≤ 2 le)
  sx = signed (suc v) x
  sy = signed (suc v) y
  ix = signed-in v x lx
  iy = signed-in v y ly
  -y≤ : ℤ.- sy ℤ.≤ + h
  -y≤ = subst (ℤ.- sy ℤ.≤_) (ℤP.neg-involutive (+ h)) (ℤP.neg-mono-≤ (proj₁ iy))
  low : ℤ.- + H ℤ.≤ sx ℤ.- sy ℤ.- + bit b
  low = ℤP.≤-trans (ℤP.neg-mono-≤ (ℤ.+≤+ h≤))
          (subst (ℤ._≤ sx ℤ.- sy ℤ.- + bit b) (trans (cong (ℤ._+ (ℤ.- + h)) (negSum h h)) (negSum (h + h) h))
            (ℤP.+-mono-≤ (ℤP.+-mono-≤ (proj₁ ix) (ℤP.neg-mono-≤ (ℤP.<⇒≤ (proj₂ iy)))) (ℤP.neg-mono-≤ (ℤ.+≤+ (NP.≤-trans (bit≤1 b) (NP.m^n>0 2 v))))))
  high : sx ℤ.- sy ℤ.- + bit b ℤ.< + H
  high = ℤP.<-≤-trans (ℤP.+-mono-<-≤ (ℤP.+-mono-<-≤ (proj₂ ix) -y≤) (ℤP.neg-mono-≤ (ℤ.+≤+ (z≤n {bit b}))))
           (ℤ.+≤+ (NP.≤-trans (NP.≤-reflexive (NP.+-identityʳ (h + h))) (NP.≤-trans (NP.m≤m+n (h + h) h) h≤)))
