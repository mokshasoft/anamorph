-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The check's searches, as relations (plan 0.16, section 4, C4's proof):
-- what reachP finds is reached by the check's steps that read nothing
-- (Sil), and the Bool tests the check is made of, taken apart.
module Anamorph.C.Check.Reach where

open import Haskell.Prelude hiding (Eq)
open import Data.Product.Base using (Σ; proj₁; proj₂) renaming (_×_ to _⊗_; _,_ to _⸴_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

open import Anamorph.IR.Simplify using (Fuel; Done; More)
open import Anamorph.Prim.Names.Laws using (||-T)
open import Anamorph.C.Tree
open import Anamorph.C.Cont
open import Anamorph.C.Check using (reachP; nextC)

-- The check's steps that read nothing, from p to q.
data Sil (body : List CTree) : Pos → Pos → Set where
  sil0 : ∀ {p} → Sil body p p
  sil+ : ∀ {p p2 q} → nextC body p ≡ Just p2 → Sil body p2 q → Sil body p q

-- (a maybe that holds: its value, and that it holds of it)
maybe-T : ∀ {A : Set} (f : A → Bool) (m : Maybe A) → maybe False f m ≡ True → Σ A (λ x → m ≡ Just x ⊗ f x ≡ True)
maybe-T f (Just x) h = x ⸴ (refl ⸴ h)

-- What reachP finds.
Found : List CTree → (Pos → Bool) → Pos → Set
Found body ok p = Σ Pos (λ q → Sil body p q ⊗ ok q ≡ True)

found-step : ∀ body ok {p p2} → nextC body p ≡ Just p2 → Found body ok p2 → Found body ok p
found-step _ _ e (q ⸴ (s ⸴ h)) = q ⸴ (sil+ e s ⸴ h)

reachP-sound : ∀ n body ok p → reachP n body ok p ≡ True → Found body ok p

reach-next : ∀ n body ok p → Σ Pos (λ x → nextC body p ≡ Just x ⊗ reachP n body ok x ≡ True) → Found body ok p
reach-next n body ok p (x ⸴ (e ⸴ h)) = found-step body ok e (reachP-sound n body ok x h)

reach-more : ∀ n body ok p → ok p ≡ True ⊎ maybe False (reachP n body ok) (nextC body p) ≡ True → Found body ok p
reach-more _ _    _  p (inj₁ h) = p ⸴ (sil0 ⸴ h)
reach-more n body ok p (inj₂ h) = reach-next n body ok p (maybe-T (reachP n body ok) (nextC body p) h)

reachP-sound Done     _    _  _ ()
reachP-sound (More n) body ok p h = reach-more n body ok p (||-T h)
