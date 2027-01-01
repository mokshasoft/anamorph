{-# OPTIONS --safe #-}
-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- The residue of an integer (`_%ℕ_`, Haskell's `mod` by a positive number)
-- depends only on its class: adding a multiple of d does not change it.
-- The standard library has this for naturals only; the words need it for
-- negative integers too (a signed reading, a difference).
module Anamorph.Word.Residue where

open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; _⊖_; _%ℕ_)
open import Data.Integer.Properties as ℤP using (⊖-≥; ⊖-<)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; _%_; _<_; _≤_; s≤s; z≤n; NonZero)
open import Data.Nat.DivMod using ([m+n]%n≡m%n; m<n⇒m%n≡m; n%n≡0)
open import Data.Nat.Properties as ℕP
  using (<-cmp; ∸-suc; m∸n+n≡m; ≤-refl; n∸n≡0; ≤-pred)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

-- What `-[1+ n ] %ℕ d` computes, given the residue of suc n.
negRes : ℕ → ℕ → ℕ
negRes d zero        = 0
negRes d r@(suc _)   = d ∸ r

negRes-%ℕ : ∀ n d .⦃ _ : NonZero d ⦄ → -[1+ n ] %ℕ d ≡ negRes d (suc n % d)
negRes-%ℕ n d with suc n % d
... | zero  = refl
... | suc _ = refl

-- d - k is below d, for 0 < k.
∸-< : ∀ d k → 0 < k → k ≤ d → d ∸ k < d
∸-< (suc d) (suc k) _ _ = s≤s (ℕP.m∸n≤m d k)

-- Adding d.
%ℕ-+d : ∀ z d .⦃ _ : NonZero d ⦄ → (z ℤ.+ + d) %ℕ d ≡ z %ℕ d
%ℕ-+d (+ n) d = [m+n]%n≡m%n n d
%ℕ-+d -[1+ n ] d with <-cmp (suc n) d
... | tri< lt _ _ =
  -- d ⊖ suc n = d - (n+1), below d; suc n is its own residue.
  trans (cong (_%ℕ d) (⊖-≥ (ℕP.<⇒≤ lt)))
        (trans (m<n⇒m%n≡m (∸-< d (suc n) (s≤s z≤n) (ℕP.<⇒≤ lt)))
               (sym (trans (negRes-%ℕ n d) (cong (negRes d) (m<n⇒m%n≡m lt)))))
... | tri≈ _ refl _ =
  -- d ⊖ d = 0, and d's residue is 0.
  trans (cong (_%ℕ d) (⊖-≥ (≤-refl {suc n})))
        (trans (cong (_% d) (n∸n≡0 (suc n)))
               (sym (trans (negRes-%ℕ n d) (cong (negRes d) (n%n≡0 (suc n))))))
... | tri> _ _ gt =
  -- d ⊖ suc n = -[1+ (n ∸ d)], and suc n = suc (n ∸ d) + d.
  trans (cong (_%ℕ d) (trans (⊖-< gt) (cong (λ k → ℤ.- (+ k)) (∸-suc (≤-pred gt)))))
        (trans (negRes-%ℕ (n ∸ d) d)
               (sym (trans (negRes-%ℕ n d) (cong (negRes d) same))))
  where
  same : suc n % d ≡ suc (n ∸ d) % d
  same = trans (cong (λ k → suc k % d) (sym (m∸n+n≡m (≤-pred gt))))
               ([m+n]%n≡m%n (suc (n ∸ d)) d)

-- Adding k * d, for a natural k.
%ℕ-+kd : ∀ z k d .⦃ _ : NonZero d ⦄ → (z ℤ.+ + (k ℕ.* d)) %ℕ d ≡ z %ℕ d
%ℕ-+kd z zero    d = cong (_%ℕ d) (ℤP.+-identityʳ z)
%ℕ-+kd z (suc k) d =
  trans (cong (_%ℕ d) eq) (trans (%ℕ-+kd (z ℤ.+ + d) k d) (%ℕ-+d z d))
  where
  eq : z ℤ.+ + (d ℕ.+ k ℕ.* d) ≡ (z ℤ.+ + d) ℤ.+ + (k ℕ.* d)
  eq = trans (cong (λ t → z ℤ.+ t) (ℤP.pos-+ d (k ℕ.* d))) (sym (ℤP.+-assoc z (+ d) (+ (k ℕ.* d))))

-- Taking k * d away.
%ℕ--kd : ∀ z k d .⦃ _ : NonZero d ⦄ → (z ℤ.- + (k ℕ.* d)) %ℕ d ≡ z %ℕ d
%ℕ--kd z k d = trans (sym (%ℕ-+kd (z ℤ.- + (k ℕ.* d)) k d)) (cong (_%ℕ d) back)
  where
  n = + (k ℕ.* d)
  back : (z ℤ.- n) ℤ.+ n ≡ z
  back = trans (ℤP.+-assoc z (ℤ.- n) n)
               (trans (cong (λ t → z ℤ.+ t) (ℤP.+-inverseˡ n)) (ℤP.+-identityʳ z))

-- Adding k * d, for any integer k.
%ℕ-+ℤkd : ∀ z k d .⦃ _ : NonZero d ⦄ → (z ℤ.+ k ℤ.* + d) %ℕ d ≡ z %ℕ d
%ℕ-+ℤkd z (+ j)    d = trans (cong (λ t → (z ℤ.+ t) %ℕ d) (sym (ℤP.pos-* j d))) (%ℕ-+kd z j d)
%ℕ-+ℤkd z -[1+ j ] d =
  trans (cong (λ t → (z ℤ.+ t) %ℕ d) eq) (%ℕ--kd z (suc j) d)
  where
  eq : -[1+ j ] ℤ.* + d ≡ ℤ.- + (suc j ℕ.* d)
  eq = trans (sym (ℤP.neg-distribˡ-* (+ suc j) (+ d))) (cong ℤ.-_ (sym (ℤP.pos-* (suc j) d)))
