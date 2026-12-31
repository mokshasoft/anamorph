-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The places of C (plan 0.16, section 4, C6c): the address and type of an
-- lvalue the expression printer prints (a load, an object by its name, what
-- a pointer variable points at, an element of an array or through a
-- pointer), as a load from it reads them (Anamorph.C.Int's eval of the
-- same expression). A store to the place writes there (Anamorph.C.Exec).
module Anamorph.C.Place where

open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base as ℤ using (+_)
open import Data.Product.Base using (_,_) renaming (_×_ to _⊗_)

open import Anamorph.Word using (mod2)
open import Anamorph.C.Syntax
open import Anamorph.C.Int using (CEnv; var; addr; num; module Sem)

placeIn : ℕ → CEnv → CE → Maybe (ℕ ⊗ CTy)
placeIn ib ρ (ELoad t a)            = Sem.eval ib ρ a >>= λ x → just (x , t)
placeIn ib ρ (EGlob v t)            = just (addr ρ v , t)
placeIn ib ρ (EPAt v aw o _ t)      = just (mod2 ℤ.∣ aw ∣ (+ var ρ v ℤ.+ o) , t)
placeIn ib ρ (EIx nm aw i sc o _ t) =
  Sem.eval ib ρ i >>= λ x → just (mod2 ℤ.∣ aw ∣ ((+ addr ρ nm ℤ.+ o) ℤ.+ sc ℤ.* num (Sem.tyOf ib ρ i) x) , t)
placeIn ib ρ (EPIx v aw i sc t)     =
  Sem.eval ib ρ i >>= λ x → just (mod2 ℤ.∣ aw ∣ (+ var ρ v ℤ.+ sc ℤ.* num (Sem.tyOf ib ρ i) x) , t)
placeIn ib ρ (ELit _ _)             = nothing
placeIn ib ρ (EVar _ _)             = nothing
placeIn ib ρ (EPVar _ _)            = nothing
placeIn ib ρ (EUnk _ _)             = nothing
placeIn ib ρ (ECast _ _)            = nothing
placeIn ib ρ (EBin _ _ _)           = nothing
placeIn ib ρ (EUn _ _)              = nothing
placeIn ib ρ (ESel _ _ _)           = nothing
