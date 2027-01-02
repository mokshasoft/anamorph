-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- `Sim.runs-sim`: where the statements, the cuts and the values of C.Sem
-- are matched from related states, so is each run: the same events, and
-- an end of the same kind in related states. (C.Run.Sim says it of the
-- interpreters, which run what they can compute; this is of the relations,
-- so of calls too.)
module Anamorph.C.Steps.Sim where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _,_,_)
open import Data.Maybe.Base using (just)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; _,_; _×_)

open import Anamorph.C.Sem using (⟪_,_⟫; module CSemCore)
open import Anamorph.C.Steps
open import Anamorph.C.Tree
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Graph using (Final; fCut; fEnd; fOut; fRet)
open import Anamorph.Flow.Target using (LiveCfg)
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt

-- From C.Sem's runs to those over S, by a relation of their states.
module Sim (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd : World) (body : List CTree)
  {S : Set} (X : S → Stmt → S → List Event → Set) (K : S → Stmt → List Event → Set) (V : S → Expr → ℕ → Set)
  (R : St → S → Set)
  (xs : ∀ {σ τ s σ′ e} → R σ τ → RunCore.Exec1 cfg F RF Wd σ s σ′ e → Σ S (λ τ′ → X τ s τ′ e × R σ′ τ′))
  (ks : ∀ {σ τ s e} → R σ τ → RunCore.Cut1 cfg F RF Wd σ s e → K τ s e)
  (vs : ∀ {σ τ x v} → R σ τ → RunCore.evalS cfg F RF Wd σ x ≡ just v → V τ x v) where
  module C = CSemCore cfg F RF Wd body
  open Steps S X K V body

  -- The ends of two runs: of one kind, in related states.
  data FinR : Final → FinalS S → Set where
    nRet : ∀ {as σ τ} → R σ τ → FinR (fRet as σ) (sRet as τ)
    nEnd : ∀ {σ τ} → R σ τ → FinR (fEnd σ) (sEnd τ)
    nOut : ∀ {a σ τ} → R σ τ → FinR (fOut a σ) (sOut a τ)
    nCut : FinR fCut sCut

  step-sim : ∀ {p σ e p′ σ′ τ} → R σ τ → C.Step ⟪ p , σ ⟫ e ⟪ p′ , σ′ ⟫ → Σ S (λ τ′ → Step p τ e p′ τ′ × R σ′ τ′)
  step-sim r (CSemCore.sNext h)           = _ , tNext h , r
  step-sim r (CSemCore.sStmt x)           = let (τ′ , y , r′) = xs r x in τ′ , tStmt y , r′
  step-sim r (CSemCore.sAfter x)          = let (τ′ , y , r′) = xs r x in τ′ , tAfter y , r′
  step-sim r (CSemCore.sTestT ev)         = _ , tTestT (vs r ev) , r
  step-sim r (CSemCore.sTestF ev)         = _ , tTestF (vs r ev) , r
  step-sim r (CSemCore.sForE x)           = let (τ′ , y , r′) = xs r x in τ′ , tForE y , r′
  step-sim r (CSemCore.sForR x)           = let (τ′ , y , r′) = xs r x in τ′ , tForR y , r′
  step-sim r (CSemCore.sSwitch ev cf fl)  = _ , tSwitch (vs r ev) cf fl , r
  step-sim r (CSemCore.sSwitchS ev pk)    = _ , tSwitchS (vs r ev) pk , r
  step-sim r (CSemCore.sSwitchSN ev pk)   = _ , tSwitchSN (vs r ev) pk , r

  stop-sim : ∀ {p σ e fin τ} → R σ τ → C.Stop ⟪ p , σ ⟫ e fin → Σ (FinalS S) (λ fin′ → Stop p τ e fin′ × FinR fin fin′)
  stop-sim r CSemCore.eRet             = _ , uRet , nRet r
  stop-sim r (CSemCore.eRetCall x)     = let (τ′ , y , r′) = xs r x in _ , uRetCall y , nRet r′
  stop-sim r CSemCore.eEnd             = _ , uEnd , nEnd r
  stop-sim r (CSemCore.eOut h)         = _ , uOut h , nOut r
  stop-sim r (CSemCore.eOutSw ev cf h) = _ , uOutSw (vs r ev) cf h , nOut r
  stop-sim r (CSemCore.kStmt k)        = _ , uStmt (ks r k) , nCut
  stop-sim r (CSemCore.kRetCall k)     = _ , uRetCut (ks r k) , nCut
  stop-sim r (CSemCore.kRetDone x)     = let (τ′ , y , r′) = xs r x in _ , uRetDone y , nCut
  stop-sim r (CSemCore.kAfter k)       = _ , uAfter (ks r k) , nCut
  stop-sim r (CSemCore.kForE k)        = _ , uForE (ks r k) , nCut
  stop-sim r (CSemCore.kForR k)        = _ , uForR (ks r k) , nCut

  runs-sim : ∀ {p σ e fin τ} → R σ τ → C.Runs ⟪ p , σ ⟫ e fin → Σ (FinalS S) (λ fin′ → Runs p τ e fin′ × FinR fin fin′)
  runs-sim r CSemCore.rCut        = sCut , tCut , nCut
  runs-sim r (CSemCore.rStop x)   = let (fin′ , y , n) = stop-sim r x in fin′ , tStop y , n
  runs-sim r (CSemCore.rStep x q) =
    let (τ′ , y , r′) = step-sim r x
        (fin′ , q′ , n) = runs-sim r′ q
    in fin′ , tStep y q′ , n
