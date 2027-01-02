-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads modules agda2hs compiles; formal/check.sh refuses
-- what --safe would.)
--
-- The rows of an instruction set's table (Anamorph.Isa.State): of no
-- configuration, and no world of calls.
module Anamorph.Isa.Place where

open import Data.List.Base using (List; _∷_)
open import Data.Nat.Base using (ℕ)

open import Anamorph.IR.Expr using (Reg)

-- | A register or flag of the machine: its IR register, and its value.
record Place (S : Set) : Set where
  constructor _reads_
  field
    place : Reg
    gets  : S → ℕ
open Place public

data In {A : Set} (x : A) : List A → Set where
  here  : ∀ {xs} → In x (x ∷ xs)
  there : ∀ {y xs} → In x xs → In x (y ∷ xs)
