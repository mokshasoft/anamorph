-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- What is in a set of names, a list, and a list by its keys: the words a
-- statement is said in (their facts: Names.Laws, Names.Maps).
module Anamorph.Prim.Names.Member where

open import Haskell.Prelude

open import Anamorph.Prim.Names

infix 4 _∈N_ _∉N_

_∈N_ : String → NameSet → Set
x ∈N s = memberN x s ≡ True

_∉N_ : String → NameSet → Set
x ∉N s = memberN x s ≡ False

-- A value of a list.
data In {A : Set} (x : A) : List A → Set where
  in-here  : ∀ {xs} → In x (x ∷ xs)
  in-there : ∀ {y xs} → In x xs → In x (y ∷ xs)

-- The map of a list, each value under its key.
keyed : {A B : Set} → (A → Integer) → (A → B) → List A → AddrMap B
keyed k f xs = fromListM (map (λ x → (k x , f x)) xs)
