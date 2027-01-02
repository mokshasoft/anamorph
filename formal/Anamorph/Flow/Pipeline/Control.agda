-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The pipeline's steps on the control flow (constBranches, threadJumps,
-- foldConds), of the whole program: each
-- function's theorem (Control.Link) at the entry the pipeline is given,
-- its own.
module Anamorph.Flow.Pipeline.Control where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
import Haskell.Prim.Maybe as HM

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Control using (constBranches; threadJumps; foldConds)
open import Anamorph.Flow.Control.Link using (module ControlLink)
open import Anamorph.Flow.Control.Sim using (CondsT)
open import Anamorph.Flow.Target using (lcAll; LiveCfg)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Prop.Seeds using (NoDupK)
open import Anamorph.Flow.Sem using (Floats; RegFile)
open import Anamorph.Flow.Sem.Compose using (Pass)
open import Anamorph.Flow.Sem.Ends using (Back; Good)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.SameLink
open import Anamorph.Prim.Names.Member using (_∈N_)

module CtrlStage (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env cp) (FO : FloatsOK cfg F)
                 (progP progQ : List Func)
                 (spMach : regName (pSp P) ∈N lcAll cfg) (spNV : pVirtual P (regName (pSp P)) ≡ False) where
  open SameLink cfg F RFof P E progP progQ spMach spNV
  open ControlLink cfg F RFof P E FO progP progQ spMach spNV using (const-fun; thread-fun; fold-fun)

  ctrlH : (Integer → List Block → List Block) → (Func → Func) → (Func → Integer) → Func → Func
  ctrlH pass g entOf f = MkFunc (fEntry (g f)) (pass (entOf f) (fBlocks (g f))) (fRets (g f))

  -- a function's theorem at its own entry: at the entry it is given
  at-entry : ∀ (pass : Integer → List Block → List Block) tv f a → a ≡ fEntry f
           → FunSim tv f (MkFunc (fEntry f) (pass (fEntry f) (fBlocks f)) (fRets f)) → FunSim tv f (MkFunc (fEntry f) (pass a (fBlocks f)) (fRets f))
  at-entry pass tv f a refl s = s

  module CtrlPass (pass : Integer → List Block → List Block)
                  (base : List Func) (g : Func → Func) (g-entry : ∀ f → fEntry (g f) ≡ fEntry f) (entOf : Func → Integer)
                  (pe : progP ≡ map g base) (qe : progQ ≡ map (ctrlH pass g entOf) base) (ts : TailSub) where
    open ZippedWhole base g (ctrlH pass g entOf) g-entry g-entry (λ _ → refl) pe qe
      (λ {n} {tv} {f} {σ} {e} {a} {σ1} → ts {n} {tv} {f} {σ} {e} {a} {σ1}) using (BaseAt; module Whole)

    module _ (entAt : ∀ tv f → BaseAt (+ tv) ≡ HM.Just f → entOf f ≡ fEntry (g f))
             (Prem : Func → Set) (prem : ∀ tv f → BaseAt (+ tv) ≡ HM.Just f → Prem (g f))
             (thm : ∀ tv f → Prem f → FunSim tv f (MkFunc (fEntry f) (pass (fEntry f) (fBlocks f)) (fRets f))) where
      sim : ∀ tv f → BaseAt (+ tv) ≡ HM.Just f → FunSim tv (g f) (ctrlH pass g entOf f)
      sim tv f e = at-entry pass tv (g f) (entOf f) (entAt tv f e) (thm tv (g f) (prem tv f e))

      ctrlPass : ∀ (G : Good) (B : Back) → Pass G B PP.callsAt PQ.callsAt
      ctrlPass G B = Whole.asPass sim G B

  -- a pass's theorem, of any function equal to it
  thm-via : ∀ (pass pass′ : Integer → List Block → List Block) → pass ≡ pass′ → (Prem : Func → Set)
          → (∀ tv f → Prem f → FunSim tv f (MkFunc (fEntry f) (pass′ (fEntry f) (fBlocks f)) (fRets f)))
          → ∀ tv f → Prem f → FunSim tv f (MkFunc (fEntry f) (pass (fEntry f) (fBlocks f)) (fRets f))
  thm-via pass .pass refl Prem t = t

  -- the three, with their theorems' premises
  ConstPrem ThreadPrem FoldPrem : Func → Set
  ConstPrem _  = ⊤
  ThreadPrem f = CondsT (fBlocks f)
  FoldPrem f   = NoDupK bStart (fBlocks f) × CondsT (fBlocks f)

  const-thm : ∀ tv f → ConstPrem f → FunSim tv f (MkFunc (fEntry f) (constBranches (fEntry f) (fBlocks f)) (fRets f))
  const-thm tv f _ = const-fun tv f

  thread-thm : ∀ tv f → ThreadPrem f → FunSim tv f (MkFunc (fEntry f) (threadJumps (fEntry f) (fBlocks f)) (fRets f))
  thread-thm tv f c = thread-fun tv f c

  fold-thm : ∀ tv f → FoldPrem f → FunSim tv f (MkFunc (fEntry f) (foldConds (fEntry f) (fBlocks f)) (fRets f))
  fold-thm tv f p = fold-fun tv f (proj₁ p) (proj₂ p)
