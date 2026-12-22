-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The meaning of statements and of a function, with calls as a relation
-- (plan 0.16, section 3, the whole program, item 1). In `Flow.Sem` a call
-- was any function of the state (`World`), and what a pass assumed of it a
-- premise. Here what a call may do is a parameter, `Callees`: the end
-- states and events it may give (`done`), and the events it may give
-- before a cut inside it (`cut`). The program's semantics
-- (`Flow.Sem.Prog`) gives it by running the callee; a pass's theorem says
-- what it needs of the input's and the output's callees as a relation
-- between them, which the linking theorem gives.
--
-- A call gives no event of its own: an internal call gives its callee's
-- events, an external one the event of the call. So a pass may change an
-- internal call's arguments and the program's trace is the same.
--
-- A run may be cut inside a call (`ExecCut`, `rStopIn`): a callee that
-- never returns is seen as far as it goes.
module Anamorph.Flow.Sem.Calls where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base
import Data.Integer.Base

open import Anamorph.IR.Expr
open import Anamorph.IR.Eval
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Live using (LiveCfg; byAddr)
open import Anamorph.Flow.Sem using (St; st; regs; bytes; Floats; mach; RegFile; Event; storeAt; module RegFile)
open import Anamorph.Flow.Sem.Graph using (Next; goTo; goRet; goEnd; Final; fRet; fEnd; fOut; fCut; nthT)
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Prim.Names using (lookupM)

import Haskell.Prim.Maybe as HM

-- What calls may do: of the target, the arguments (the `@sp` one says the
-- callee's depth) and their values, the convention and the state.
record Callees : Set₁ where
  field
    done : ℕ → List Arg → List ℕ → Conv → St → St → List Event → Set
    cut  : ℕ → List Arg → List ℕ → Conv → St → List Event → Set
open Callees public

module RunC (cfg : LiveCfg) (F : Floats) (RF : RegFile cfg) (Cs : Callees) where
  open RegFile RF

  evalS : St → Expr → Maybe ℕ
  evalS σ e = Meaning.eval (mach F σ) e

  evalAll : St → List Expr → Maybe (List ℕ)
  evalAll σ []       = just []
  evalAll σ (e ∷ es) = evalS σ e >>= λ v → evalAll σ es >>= λ vs → just (v ∷ vs)

  setReg : Reg → ℕ → St → St
  setReg r v σ = st (write r v (regs σ)) (bytes σ)

  data Exec1 : St → Stmt → St → List Event → Set where
    xAssign : ∀ {σ r e v} → evalS σ e ≡ just v → Exec1 σ (Assign r e) (setReg r v σ) []
    xStore  : ∀ {σ a e x v} → evalS σ a ≡ just x → evalS σ e ≡ just v
            → Exec1 σ (Store a e) (st (regs σ) (storeAt (bits (widthOf e)) x v (bytes σ))) []
    xCall   : ∀ {σ σ′ t c args rs tv avs ev} → evalS σ t ≡ just tv → evalAll σ (map argVal args) ≡ just avs
            → done Cs tv args avs c σ σ′ ev → Exec1 σ (Call t c args rs) σ′ ev
    xComment   : ∀ {σ x} → Exec1 σ (Comment x) σ []
    xIntrinsic : ∀ {σ x} → Exec1 σ (Intrinsic x) σ []

  data Exec : St → List Stmt → St → List Event → Set where
    xNil  : ∀ {σ} → Exec σ [] σ []
    xCons : ∀ {σ σ′ σ″ s ss e e′} → Exec1 σ s σ′ e → Exec σ′ ss σ″ e′ → Exec σ (s ∷ ss) σ″ (e ++ˡ e′)

  -- A statement cut inside: a call whose callee's run is cut.
  data Cut1 : St → Stmt → List Event → Set where
    xCallCut : ∀ {σ t c args rs tv avs ev} → evalS σ t ≡ just tv → evalAll σ (map argVal args) ≡ just avs
             → cut Cs tv args avs c σ ev → Cut1 σ (Call t c args rs) ev

  -- Statements run up to one that is cut.
  data ExecCut : St → List Stmt → List Event → Set where
    cHere  : ∀ {σ s ss e} → Cut1 σ s e → ExecCut σ (s ∷ ss) e
    cThere : ∀ {σ σ′ s ss e e′} → Exec1 σ s σ′ e → ExecCut σ′ ss e′ → ExecCut σ (s ∷ ss) (e ++ˡ e′)

  data Go (σ : St) : Term → Next → Set where
    gRet  : ∀ {xs} → Go σ (TRet xs) (goRet xs)
    gEnd  : Go σ TEnd goEnd
    gFall : ∀ {n} → Go σ (TFall n) (goTo n)
    gGoto : ∀ {g} → Go σ (TGoto g) (goTo g)
    gIfT  : ∀ {c g n v} → evalS σ c ≡ just (Data.Nat.Base.suc v) → Go σ (TIf c g n) (goTo g)
    gIfF  : ∀ {c g n} → evalS σ c ≡ just Data.Nat.Base.zero → Go σ (TIf c g n) (goTo n)
    gSw   : ∀ {e cs v a} → evalS σ e ≡ just v → caseFor cs (Data.Integer.Base.+_ v) ≡ HM.Just a → Go σ (TSwitch e cs) (goTo a)

  mutual
    data Runs (bs : List Block) : Integer → St → List Event → Final → Set where
      rCut   : ∀ {a σ} → Runs bs a σ [] fCut
      rStop  : ∀ {a b σ σ′ e} → lookupM a (byAddr bs) ≡ HM.Just b → Exec σ (bStmts b) σ′ e → Runs bs a σ e fCut
      rStopIn : ∀ {a b σ e} → lookupM a (byAddr bs) ≡ HM.Just b → ExecCut σ (bStmts b) e → Runs bs a σ e fCut
      rOut   : ∀ {a σ} → lookupM a (byAddr bs) ≡ HM.Nothing → Runs bs a σ [] (fOut a σ)
      rBlock : ∀ {a b σ σ′ e e′ nx fin} → lookupM a (byAddr bs) ≡ HM.Just b
             → Exec σ (bStmts b) σ′ e → Go σ′ (bTerm b) nx → Then bs nx σ′ e′ fin
             → Runs bs a σ (e ++ˡ e′) fin

    data Then (bs : List Block) : Next → St → List Event → Final → Set where
      tTo  : ∀ {a σ e fin} → Runs bs a σ e fin → Then bs (goTo a) σ e fin
      tRet : ∀ {xs σ} → Then bs (goRet xs) σ [] (fRet xs σ)
      tEnd : ∀ {σ} → Then bs goEnd σ [] (fEnd σ)
