-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Live, which agda2hs compiles.)
--
-- Two states that agree on what is live, and what
-- agreeing on the sets liveness makes gives: expandLive's halves give the
-- register they make; readsE gives an expression's value.
module Anamorph.Flow.Live.Agree where

open import Haskell.Prelude hiding (Eq; map; _>>=_; foldr; _++_)
open import Haskell.Prim using (magic)
open import Data.List.Base using (map; foldr) renaming (_++_ to _++ˡ_)
open import Data.List.Properties using (++-identityʳ)
open import Data.Maybe.Base using (_>>=_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (sym; cong; cong₂; trans; subst)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Live
open import Anamorph.Flow.Target
open import Anamorph.Fuel using (Done; Fuel; More)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Ends using (SameMem)
open import Anamorph.Flow.Sem.Eval
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws
open import Anamorph.Prim.Names.Member using (_∈N_)

module _ (cfg : LiveCfg) (RF : RegFile cfg) where
  open RegFile RF

  -- They agree on the registers of L, on memory, and each is a state the
  -- register file can be in.
  record Agree (L : NameSet) (σ₁ σ₂ : St) : Set where
    constructor agree
    field
      same : SameOn L σ₁ σ₂
      mem  : SameMem σ₁ σ₂
      ok₁  : Ok (regs σ₁)
      ok₂  : Ok (regs σ₂)
  open Agree public

  -- -------------------------------------------------------------------------
  -- The halves of a register give it

  module _ {σ₁ σ₂ : St} (o₁ : Ok (regs σ₁)) (o₂ : Ok (regs σ₂)) where

    wholeOf-T : ∀ (n : Fuel) (l : NameSet) (r h : String) (hs : List String) → memberN r l ≡ True
              → wholeOf cfg n l r (h ∷ hs) ≡ unionN (deleteN r l) (expandF cfg n (fromListN (h ∷ hs)))
    wholeOf-T n l r h hs e = if-T e

    wholeOf-F : ∀ (n : Fuel) (l : NameSet) (r h : String) (hs : List String) → memberN r l ≡ False → wholeOf cfg n l r (h ∷ hs) ≡ l
    wholeOf-F n l r h hs e = if-F e

    -- a name of l: r itself, from its halves, or another, as it was
    whole-name : ∀ (n : Fuel) (l : NameSet) (r h : String) (hs : List String) (x : String) → lcSplit cfg r ≡ h ∷ hs
               → SameOn (unionN (deleteN r l) (expandF cfg n (fromListN (h ∷ hs)))) σ₁ σ₂
               → SameOn (h ∷ hs) σ₁ σ₂
               → x ∈N l → (x == r) ≡ True ⊎ (x == r) ≡ False → regs σ₁ x ≡ regs σ₂ x
    whole-name n l r h hs x es ag agh t (inj₁ e) =
      subst (λ y → regs σ₁ y ≡ regs σ₂ y) (sym (eqS x r e)) (halves (regs σ₁) (regs σ₂) r h hs o₁ o₂ es agh)
    whole-name n l r h hs x es ag agh t (inj₂ e) =
      ag x (∈-unionˡ x (deleteN r l) _ (∈-delete-I x r l t (λ q → T≢F (subst (λ y → (x == y) ≡ True) q (eqS-refl x)) e)))

    whole-ag : ∀ (n : Fuel) (l : NameSet) (r h₀ : String) (hs : List String) → memberN r l ≡ True → SameOn (wholeOf cfg n l r (h₀ ∷ hs)) σ₁ σ₂
             → SameOn (unionN (deleteN r l) (expandF cfg n (fromListN (h₀ ∷ hs)))) σ₁ σ₂
    whole-ag n l r h₀ hs e h = subst (λ s → SameOn s σ₁ σ₂) (wholeOf-T n l r h₀ hs e) h

    mutual
      exp-same : ∀ (n : Fuel) (L : NameSet) → SameOn (expandF cfg n L) σ₁ σ₂ → SameOn L σ₁ σ₂
      exp-same Done     L h = h
      exp-same (More n) L h = fold-same n L (lcRows cfg) h

      fold-same : ∀ (n : Fuel) (l : NameSet) (rs : List String) → SameOn (foldl (wholeF cfg n) l rs) σ₁ σ₂ → SameOn l σ₁ σ₂
      fold-same n l []       h = h
      fold-same n l (r ∷ rs) h = whole-same n l r (lcSplit cfg r) refl (fold-same n (wholeF cfg n l r) rs h)

      whole-same : ∀ (n : Fuel) (l : NameSet) (r : String) (hs : List String) → lcSplit cfg r ≡ hs → SameOn (wholeOf cfg n l r hs) σ₁ σ₂ → SameOn l σ₁ σ₂
      whole-same n l r []       es h = h
      whole-same n l r (h₀ ∷ hs) es h = whole-by n l r h₀ hs es h (bool (memberN r l))

      whole-by : ∀ (n : Fuel) (l : NameSet) (r h₀ : String) (hs : List String) → lcSplit cfg r ≡ h₀ ∷ hs → SameOn (wholeOf cfg n l r (h₀ ∷ hs)) σ₁ σ₂
               → memberN r l ≡ True ⊎ memberN r l ≡ False → SameOn l σ₁ σ₂
      whole-by n l r h₀ hs es h (inj₂ e) = subst (λ s → SameOn s σ₁ σ₂) (wholeOf-F n l r h₀ hs e) h
      whole-by n l r h₀ hs es h (inj₁ e) x t =
        whole-name n l r h₀ hs x es (whole-ag n l r h₀ hs e h)
          (exp-same n (fromListN (h₀ ∷ hs)) (λ y u → whole-ag n l r h₀ hs e h y (∈-unionʳ y (deleteN r l) _ u)))
          t (bool (x == r))

    expand-same : ∀ (L : NameSet) → SameOn (expandLive cfg L) σ₁ σ₂ → SameOn L σ₁ σ₂
    expand-same L h = exp-same (depth cfg) L h

  -- Agreeing on more, they agree on less.
  agree-sub : ∀ {L L′ σ₁ σ₂} → (∀ n → n ∈N L → n ∈N L′) → Agree L′ σ₁ σ₂ → Agree L σ₁ σ₂
  agree-sub f (agree s m o₁ o₂) = agree (λ n t → s n (f n t)) m o₁ o₂
