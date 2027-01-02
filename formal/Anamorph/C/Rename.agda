{-# OPTIONS --safe #-}
-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- The names of the notes in place of the decompiler's: a renaming of one
-- text keeps its names apart, so each variable of the old text has its own
-- in the new, with the same value.
--
-- core/Disasm/Decompile/Rename.hs makes a renaming only of new names that
-- the text does not use (`Fresh`) and that are given to one thing
-- (`Single`). That C has no keyword, macro or function of the header by
-- that name is `validName`'s, and not said here.
module Anamorph.C.Rename where

open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_; _∉_)
open import Data.List.Relation.Unary.All using (All; []; _∷_; lookup)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String)
open import Data.String.Properties using (_≟_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_])
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

-- The old name and the new.
Renaming : Set
Renaming = List (String × String)

pick : ∀ {A B : Set} → Dec A → B → B → B
pick (yes _) x y = x
pick (no  _) x y = y

apply : Renaming → String → String
apply []            i = i
apply ((o , n) ∷ w) i = pick (i ≟ o) n (apply w i)

Fresh : List String → Renaming → Set
Fresh used = All (λ p → proj₂ p ∉ used)

Single : Renaming → Set
Single = AllPairs (λ p q → proj₂ p ≢ proj₂ q)

-- No two of these become one.
Apart : (String → String) → List String → Set
Apart f used = ∀ {i j} → i ∈ used → j ∈ used → f i ≡ f j → i ≡ j

-- ---------------------------------------------------------------------------
-- A name is kept, or renamed by a row

data Became (w : Renaming) (i : String) : Set where
  kept    : apply w i ≡ i → Became w i
  renamed : (i , apply w i) ∈ w → Became w i

became-at : ∀ o n w i (d : Dec (i ≡ o)) → Became w i → (pick d n (apply w i) ≡ i) ⊎ ((i , pick d n (apply w i)) ∈ ((o , n) ∷ w))
became-at o n w i (yes refl) _           = inj₂ (here refl)
became-at o n w i (no _)     (kept e)    = inj₁ e
became-at o n w i (no _)     (renamed m) = inj₂ (there m)

became : ∀ w i → Became w i
became []            i = kept refl
became ((o , n) ∷ w) i = [ kept , renamed ] (became-at o n w i (i ≟ o) (became w i))

-- ---------------------------------------------------------------------------
-- The renaming keeps names apart

one-row : ∀ {w p q} → Single w → p ∈ w → q ∈ w → proj₂ p ≡ proj₂ q → p ≡ q
one-row (_ ∷ _)  (here refl) (here refl) _ = refl
one-row (a ∷ _)  (here refl) (there q)   e = ⊥-elim (lookup a q e)
one-row (a ∷ _)  (there p)   (here refl) e = ⊥-elim (lookup a p (sym e))
one-row (_ ∷ as) (there p)   (there q)   e = one-row as p q e

apply-apart : ∀ used w → Fresh used w → Single w → Apart (apply w) used
apply-apart used w fresh single {i} {j} i∈ j∈ e = go (became w i) (became w j)
  where
    go : Became w i → Became w j → i ≡ j
    go (kept a)    (kept b)    = trans (sym a) (trans e b)
    go (kept a)    (renamed m) = ⊥-elim (lookup fresh m (subst (_∈ used) (trans (sym a) e) i∈))
    go (renamed m) (kept b)    = ⊥-elim (lookup fresh m (subst (_∈ used) (trans (sym b) (sym e)) j∈))
    go (renamed m) (renamed n) = cong proj₁ (one-row single m n e)

-- ---------------------------------------------------------------------------
-- So the variables' values can be carried over: what a name had, its new
-- name has.

carry : ∀ {V : Set} → (String → V) → (String → String) → List String → String → V
carry ρ f []       n = ρ n
carry ρ f (u ∷ us) n = pick (f u ≟ n) (ρ u) (carry ρ f us n)

carry-at : ∀ {V : Set} (ρ : String → V) f u us {i} (d : Dec (f u ≡ f i)) → Apart f (u ∷ us) → i ∈ (u ∷ us)
         → (i ∈ us → carry ρ f us (f i) ≡ ρ i)
         → pick d (ρ u) (carry ρ f us (f i)) ≡ ρ i
carry-at ρ f u us (yes e) ap i∈          ih = cong ρ (ap (here refl) i∈ e)
carry-at ρ f u us (no ne) ap (here refl) ih = ⊥-elim (ne refl)
carry-at ρ f u us (no ne) ap (there i∈)  ih = ih i∈

carry-same : ∀ {V : Set} (ρ : String → V) f us → Apart f us → ∀ {i} → i ∈ us → carry ρ f us (f i) ≡ ρ i
carry-same ρ f (u ∷ us) ap {i} i∈ =
  carry-at ρ f u us (f u ≟ f i) ap i∈ (carry-same ρ f us (λ a b → ap (there a) (there b)))

renamed-same : ∀ {V : Set} (ρ : String → V) used w → Fresh used w → Single w
             → ∀ {i} → i ∈ used → carry ρ (apply w) used (apply w i) ≡ ρ i
renamed-same ρ used w fresh single = carry-same ρ (apply w) used (apply-apart used w fresh single)
