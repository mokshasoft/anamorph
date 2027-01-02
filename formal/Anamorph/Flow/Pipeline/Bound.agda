-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The pipeline's step before dse, of one function and of the whole
-- program: the cases of a jump table no
-- path takes dropped (Bound.Sound), then the blocks no longer reached
-- (Control.Sim), by a configuration of the function's own (Sem.CfgTr), in
-- one world: what a run from the entry does, the output does, to the same
-- end (Pipeline.preWith).
module Anamorph.Flow.Pipeline.Bound where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans)
import Haskell.Prim.Maybe as HM

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Bound using (boundStep)
open import Anamorph.Flow.Bound.Sound using (module BoundSound)
open import Anamorph.Flow.Control using (pruneUnreachable)
open import Anamorph.Flow.Control.Sim using (module Sim)
open import Anamorph.Flow.Target using (lcAll; LiveCfg)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Live.Step using (module Steps)
open import Anamorph.Flow.Pipeline using (Passes; psBound; psPrune; preWith)
open import Anamorph.Flow.Sem using (Floats; RegFile; regs)
open import Anamorph.Flow.Sem.CallSpecs using (module CallSpecOf)
open import Anamorph.Flow.Sem.CfgTr using (Names; module CfgTr)
open import Anamorph.Flow.Sem.Compose using (Pass)
open import Anamorph.Flow.Sem.Ends using (Back; Good)
open import Anamorph.Flow.Sem.Graph using (module Graph)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.SameLink
open import Anamorph.Prim.Names using (AddrMap)
open import Anamorph.Prim.Names.Member using (_∈N_; In)

module BoundStage (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env cp) (FO : FloatsOK cfg F)
                  (progP progQ : List Func)
                  (spMach : regName (pSp P) ∈N lcAll cfg) (spNV : pVirtual P (regName (pSp P)) ≡ False)
                  (selfPart : SelfPart cfg) where
  open SameLink cfg F RFof P E progP progQ spMach spNV

  module Fn (tv : ℕ) (f : Func) (cfgA : LiveCfg) (N : Names cfg cfgA) where
    private
      rfA = CfgTr.rfA cfg cfgA F (RFof tv) (Names.ovA N) (Names.partsA N) (Names.splitA N) (Names.regAtA N) (Names.miA N)
    open CfgTr cfg cfgA F (RFof tv) (Names.ovA N) (Names.partsA N) (Names.splitA N) (Names.regAtA N) (Names.miA N) using (module T; foA)

    -- the facts liveness's premise of each call needs, of a statement
    Facts : ℕ → Stmt → Set
    Facts n s = CallSpecOf.CallFacts cfg F RFof P E progQ selfPart cfgA tv rfA (λ _ o → o) (λ _ o → o) (Names.clobA N) (Names.partsA N) n s

    calls-of : ∀ n → (∀ b → In b (fBlocks f) → ∀ s → In s (bStmts b) → Facts n s)
             → ∀ b → In b (fBlocks f) → Steps.AllCalls cfgA F rfA (PQ.callsAt n tv) (PQ.callsAt n tv) (bStmts b)
    calls-of n fs b i = CallSpecOf.all-calls cfg F RFof P E progQ selfPart cfgA tv rfA (λ _ o → o) (λ _ o → o) (Names.clobA N) (Names.partsA N)
                          n (bStmts b) (λ s j → fs b i s j)

    pre-fun : ∀ entry kept → entry ≡ fEntry f → (∀ n b → In b (fBlocks f) → ∀ s → In s (bStmts b) → Facts n s)
            → FunSim tv f (MkFunc (fEntry f) (pruneUnreachable entry (boundStep cfgA entry kept (fBlocks f))) (fRets f))
    pre-fun .(fEntry f) kept refl fs =
      one-world tv f (pruneUnreachable (fEntry f) (boundStep cfgA (fEntry f) kept (fBlocks f)))
        (λ n {σ} {e} {fin} o r →
          T.From.runs (PQ.callsAt n tv) (Names.sigsA N)
            (Sim.prune-sim cfgA F rfA (PQ.callsAt n tv) (foA FO)
              (BoundSound.bound-sound cfgA F rfA (PQ.callsAt n tv) (foA FO) (fBlocks f) (fEntry f) kept (calls-of n (fs n)) {σ} {e} {fin} o
                (T.To.runs (PQ.callsAt n tv) (Names.sigsA N) {fBlocks f} {fEntry f} {σ} {e} {fin} r))))

  sim-at : ∀ {tv f bs bs′} → bs ≡ bs′ → FunSim tv f (MkFunc (fEntry f) bs (fRets f)) → FunSim tv f (MkFunc (fEntry f) bs′ (fRets f))
  sim-at refl S = S

  -- through the passes' record: its steps the real ones
  pre-via : ∀ (ps : Passes) → psBound ps ≡ boundStep → psPrune ps ≡ pruneUnreachable
          → ∀ tv f cfgA (N : Names cfg cfgA) entry kept → entry ≡ fEntry f
          → (∀ n b → In b (fBlocks f) → ∀ s → In s (bStmts b) → Fn.Facts tv f cfgA N n s)
          → FunSim tv f (MkFunc (fEntry f) (preWith ps cfgA entry kept (fBlocks f)) (fRets f))
  pre-via ps eB eP tv f cfgA N entry kept ee fs =
    sim-at (trans (cong (λ Q → Q entry (boundStep cfgA entry kept (fBlocks f))) (sym eP))
                  (cong (λ B → psPrune ps entry (B cfgA entry kept (fBlocks f))) (sym eB)))
           (Fn.pre-fun tv f cfgA N entry kept ee fs)

  -- -------------------------------------------------------------------------
  -- The step, of the whole program: the input's function `g f`, the
  -- output's the step on it (Sem.Compose's Pass), each function with its
  -- own configuration and what its switches keep (the analysis's).
  preH : Passes → (Func → Func) → (Func → LiveCfg) → (Func → Integer) → (Func → AddrMap (List Integer)) → Func → Func
  preH ps g cfgOf entOf keptOf f = MkFunc (fEntry (g f)) (preWith ps (cfgOf f) (entOf f) (keptOf f) (fBlocks (g f))) (fRets (g f))

  module PrePass (ps : Passes) (eB : psBound ps ≡ boundStep) (eP : psPrune ps ≡ pruneUnreachable)
                 (base : List Func) (g : Func → Func) (g-entry : ∀ f → fEntry (g f) ≡ fEntry f)
                 (cfgOf : Func → LiveCfg) (entOf : Func → Integer) (keptOf : Func → AddrMap (List Integer))
                 (pe : progP ≡ map g base) (qe : progQ ≡ map (preH ps g cfgOf entOf keptOf) base) (ts : TailSub) where
    open ZippedWhole base g (preH ps g cfgOf entOf keptOf) g-entry g-entry (λ _ → refl) pe qe
      (λ {n} {tv} {f} {σ} {e} {a} {σ1} → ts {n} {tv} {f} {σ} {e} {a} {σ1}) using (BaseAt; module Whole)

    module _ (entAt : ∀ tv f → BaseAt (+ tv) ≡ HM.Just f → entOf f ≡ fEntry (g f))
             (names : ∀ tv f → BaseAt (+ tv) ≡ HM.Just f → Names cfg (cfgOf f))
             (facts : ∀ tv f (e : BaseAt (+ tv) ≡ HM.Just f) → ∀ n b → In b (fBlocks (g f)) → ∀ s → In s (bStmts b)
                    → Fn.Facts tv (g f) (cfgOf f) (names tv f e) n s) where
      sim : ∀ tv f → BaseAt (+ tv) ≡ HM.Just f → FunSim tv (g f) (preH ps g cfgOf entOf keptOf f)
      sim tv f e = pre-via ps eB eP tv (g f) (cfgOf f) (names tv f e) (entOf f) (keptOf f) (entAt tv f e) (facts tv f e)

      prePass : ∀ (G : Good) (B : Back) → Pass G B PP.callsAt PQ.callsAt
      prePass G B = Whole.asPass sim G B
