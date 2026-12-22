-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- What a function means, with its calls' results (plan 0.16, section 3).
-- Flow.Sem's call is the callee: the world gives its end state. A call's
-- results (each the callee's register and the caller's variable it is
-- given to) are the caller's: after the callee returns, each variable is
-- set to its register's value, read at the register's width, as wide as
-- the variable. Flow.Sem leaves them out: before splitPointers each result
-- gives a register to itself but framePass's through a stack argument,
-- and where all do the two meanings agree (Flow.Sem.Bridge);
-- splitPointers gives a result a variable of its own.
module Anamorph.Flow.Sem.Res where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Word using (mod2)
open import Anamorph.Flow.Live using (LiveCfg; byAddr)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Graph using (Next; goTo; goRet; goEnd; Final; fRet; fEnd; fOut; fCut; module Graph)
open import Anamorph.Prim.Names using (lookupM)

import Haskell.Prim.Maybe as HM

module RunR (cfg : LiveCfg) (F : Floats) (RF : RegFile cfg) (Wd : World) where
  open Run cfg F RF Wd using (evalS; evalAll; setReg) public
  open Graph cfg F RF Wd using (Go; gRet; gEnd; gFall; gGoto; gIfT; gIfF; gSw) public

  -- A result's value: its register's, read at its width, as wide as the
  -- variable.
  resVal : St → Res → ℕ
  resVal σc r = mod2 (bits (regW (resVar r))) (+ mod2 (bits (regW (resReg r))) (regs σc (regName (resReg r))))

  -- The results, each read from what the callee left (σc), set in turn.
  putRes : St → List Res → St → St
  putRes σc []       σ = σ
  putRes σc (r ∷ rs) σ = putRes σc rs (setReg (resVar r) (resVal σc r) σ)

  -- After a call whose callee left σc.
  afterCall : List Res → St → St
  afterCall rs σc = putRes σc rs σc

  data Exec1 : St → Stmt → St → List Event → Set where
    xAssign : ∀ {σ r e v} → evalS σ e ≡ just v → Exec1 σ (Assign r e) (setReg r v σ) []
    xStore  : ∀ {σ a e x v} → evalS σ a ≡ just x → evalS σ e ≡ just v
            → Exec1 σ (Store a e) (st (regs σ) (storeAt (bits (widthOf e)) x v (bytes σ))) []
    xCall   : ∀ {σ σc t c args rs tv avs ev} → evalS σ t ≡ just tv → evalAll σ (map argVal args) ≡ just avs
            → done Wd tv (map argReg args) avs c σ σc ev → Exec1 σ (Call t c args rs) (afterCall rs σc) ev
    xComment   : ∀ {σ x} → Exec1 σ (Comment x) σ []
    xIntrinsic : ∀ {σ x} → Exec1 σ (Intrinsic x) σ []

  data Exec : St → List Stmt → St → List Event → Set where
    xNil  : ∀ {σ} → Exec σ [] σ []
    xCons : ∀ {σ σ′ σ″ s ss e e′} → Exec1 σ s σ′ e → Exec σ′ ss σ″ e′ → Exec σ (s ∷ ss) σ″ (e ++ˡ e′)

  data ExecCut : St → List Stmt → List Event → Set where
    cHere  : ∀ {σ s ss e} → Run.Cut1 cfg F RF Wd σ s e → ExecCut σ (s ∷ ss) e
    cThere : ∀ {σ σ′ s ss e e′} → Exec1 σ s σ′ e → ExecCut σ′ ss e′ → ExecCut σ (s ∷ ss) (e ++ˡ e′)

  -- As Flow.Sem.Graph's runs.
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
