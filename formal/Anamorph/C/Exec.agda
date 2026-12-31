-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- What a printed C statement does (plan 0.16, section 4, C6c, step 2): a
-- statement of Anamorph.C.Stmt run in a C state, its expressions valued as
-- Anamorph.C.Int says. A state is each variable's pattern, of its declared
-- type, and the memory as Flow.Sem's (cells of cp + 1 bits): C's load is
-- the machine's, so PrintE's premise `mem` holds of it by its definition.
-- An assignment converts the value to the variable's type (C11 6.3.1.3; to
-- a signed type, the implementations' choice, modular: Anamorph.C.Int's
-- `cast`); a store, to the type of the place, which holds as many bits. A
-- control register set by its setter is the register's variable set so
-- (the setter's meaning, trusted: formal/TRUSTED.md). The statements whose
-- text is trusted (`SSetT`, `SStoreT`, `SText`) have no meaning here: a run
-- through one is no run of this relation.
module Anamorph.C.Exec where

open import Haskell.Prelude hiding (Eq; _>>=_; _,_; _×_; _,_,_)
import Haskell.Prelude as HP
open import Data.Maybe.Base using (just; _>>=_)
import Data.Maybe.Base as DM
open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.Product.Base using (_,_) renaming (_×_ to _⊗_)

open import Anamorph.Word using (mod2)
open import Anamorph.C.Syntax
open import Anamorph.C.Int using (CEnv; module Sem; cast; prom)
open import Anamorph.C.Stmt
open import Anamorph.IR.Eval using (module Meaning)
open import Anamorph.Flow.Sem using (Floats; St; st; mach; storeAt)

-- A C state: the variables' patterns and the memory's cells.
record CSt : Set where
  constructor cst
  field
    cvars  : String → ℕ
    cbytes : ℕ → ℤ
open CSt public

-- (a variable given a pattern)
setVar : String → ℕ → CSt → CSt
setVar v x σ = cst (λ n → if n HP.== v then x else cvars σ n) (cbytes σ)

-- (the memory stored to)
setBytes : (ℕ → ℤ) → CSt → CSt
setBytes μ σ = cst (cvars σ) μ

-- The C of a machine: int's bits, the memory's cell, its floats (for the
-- machine's load), each variable's declared type and each object's address.
module ExecC (ib : ℕ) {cp : ℕ} (F : Floats cp) (vty : String → CTy) (adr : String → ℕ) where

  -- C's load: the machine's, of these cells.
  loadC : (ℕ → ℤ) → ℕ → ℕ → ℕ
  loadC μ w x = mod2 w (Meaning.load (mach F (st (λ _ → + 0) μ)) w x)

  envOf : CSt → CEnv
  envOf σ = record { var = cvars σ ; load = loadC (cbytes σ) ; addr = adr }

  evalC : CSt → CE → DM.Maybe ℕ
  evalC σ e = Sem.eval ib (envOf σ) e

  tyC : CSt → CE → CTy
  tyC σ e = Sem.tyOf ib (envOf σ) e

  -- The address and type of a place (an lvalue PrintE prints), as a load
  -- from it reads them (Anamorph.C.Int's eval of the same expression).
  placeOf : CSt → CE → DM.Maybe (ℕ ⊗ CTy)
  placeOf σ (ELoad t a)          = evalC σ a >>= λ x → just (x , t)
  placeOf σ (EGlob v t)          = just (adr v , t)
  placeOf σ (EPAt v aw o _ t)    = just (mod2 ℤ.∣ aw ∣ (+ cvars σ v ℤ.+ o) , t)
  placeOf σ (EIx nm aw i sc o _ t) =
    evalC σ i >>= λ x → just (mod2 ℤ.∣ aw ∣ ((+ adr nm ℤ.+ o) ℤ.+ sc ℤ.* Anamorph.C.Int.num (tyC σ i) x) , t)
  placeOf σ (EPIx v aw i sc t)   =
    evalC σ i >>= λ x → just (mod2 ℤ.∣ aw ∣ (+ cvars σ v ℤ.+ sc ℤ.* Anamorph.C.Int.num (tyC σ i) x) , t)
  placeOf σ (ELit _ _)           = DM.nothing
  placeOf σ (EVar _ _)           = DM.nothing
  placeOf σ (EPVar _ _)          = DM.nothing
  placeOf σ (EUnk _ _)           = DM.nothing
  placeOf σ (ECast _ _)          = DM.nothing
  placeOf σ (EBin _ _ _)         = DM.nothing
  placeOf σ (EUn _ _)            = DM.nothing
  placeOf σ (ESel _ _ _)         = DM.nothing

  -- A statement run: the state after it.
  data ExecS : CSt → CS → CSt → Set where
    xSet    : ∀ {σ v e x} → evalC σ e ≡ just x
            → ExecS σ (SSet v e) (setVar v (cast (vty v) (tyC σ e) x) σ)
    xSetP   : ∀ {σ v p x} → Sem.evalP ib (envOf σ) p ≡ just x
            → ExecS σ (SSetP v p) (setVar v x σ)
    xStore  : ∀ {σ pl e a t x} → placeOf σ pl ≡ just (a , t) → evalC σ e ≡ just x
            → ExecS σ (SStore pl e) (setBytes (storeAt cp ℤ.∣ bits t ∣ a (cast t (tyC σ e) x) (cbytes σ)) σ)
    xSetter : ∀ {σ r f e x} → evalC σ e ≡ just x
            → ExecS σ (SSetter r f e) (setVar r (cast (vty r) (tyC σ e) x) σ)
