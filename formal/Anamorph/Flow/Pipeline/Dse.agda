-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The pipeline's dse steps, of one function:
-- dse by the function's own configuration, where the guard lets it
-- run (Pipeline.kept: the rows well formed and check (1)), else the
-- blocks as they are. The configuration names the registers as the
-- program's (Sem.CfgTr's Names); what is asked of it is asked only where
-- the guard holds.
module Anamorph.Flow.Pipeline.Dse where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ)
import Haskell.Prim.Maybe as HM
open import Relation.Binary.PropositionalEquality using (subst; sym)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Live using (dse)
open import Anamorph.Flow.Target using (lcAll; LiveCfg)
open import Anamorph.Flow.Live.Back using (ResRegsOf)
open import Anamorph.Flow.Live.Link using (module DseLink)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Pipeline using (choose; kept)
open import Anamorph.Flow.Rets using (retsKept)
open import Anamorph.Flow.Rets.Sound using (module RetsSound)
open import Anamorph.Flow.Sem using (Floats; RegFile; Name)
open import Anamorph.Flow.Sem.CallSpecs using (module CallSpecOf)
open import Anamorph.Flow.Sem.CfgTr using (Names; module CfgTr)
open import Anamorph.Flow.Sem.Compose using (Pass)
open import Anamorph.Flow.Sem.Ends using (Back; Good)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.SameLink
open import Anamorph.Prim.Names.Member using (_∈N_; In)

-- A pass, or the blocks as they are: of a function's theorem.
choose-sim : ∀ (Q : List Block → Set) b (pass : List Block → List Block) bs → (b ≡ True → Q (pass bs)) → Q bs → Q (choose b pass bs)
choose-sim Q True  pass bs t _ = t refl
choose-sim Q False pass bs _ e = e

and-r : ∀ a b → (a && b) ≡ True → b ≡ True
and-r True b h = h

module DseStage (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env cp) (FO : FloatsOK cfg F)
                (progP progQ : List Func)
                (spMach : regName (pSp P) ∈N lcAll cfg) (spNV : pVirtual P (regName (pSp P)) ≡ False)
                (ra : ResRegsOf cfg) (selfPart : SelfPart cfg) where
  open SameLink cfg F RFof P E progP progQ spMach spNV
  open DseLink cfg F RFof P E FO progP progQ spMach spNV ra using (module ByCfg)
  open RetsSound cfg F RFof P E progP progQ spMach spNV using (module ByParts)

  -- the function's file, as its configuration names it
  rfOf : ∀ (cfgA : LiveCfg) → Names cfg cfgA → ℕ → RegFile cfgA
  rfOf cfgA N tv = CfgTr.rfA cfg cfgA F (RFof tv) (Names.ovA N) (Names.partsA N) (Names.splitA N) (Names.regAtA N) (Names.miA N)

  -- What dse's theorem asks of the function's configuration, where it runs.
  record DsePrem (tv : ℕ) (f : Func) (cfgA : LiveCfg) : Set where
    field
      dp-names : Names cfg cfgA
      dp-ra    : ResRegsOf cfgA
      dp-RN    : RetNamesOf cfgA
      dp-facts : ∀ n b → In b (fBlocks f) → ∀ s → In s (bStmts b)
               → CallSpecOf.CallFacts cfg F RFof P E progQ selfPart cfgA tv (rfOf cfgA dp-names tv) (λ _ o → o) (λ _ o → o)
                   (Names.clobA dp-names) (Names.partsA dp-names) n s
  open DsePrem public

  dse-names : ∀ tv f cfgA → RetsKept f → (N : Names cfg cfgA) → (D : DsePrem tv f cfgA) → N ≡ dp-names D
            → FunSim tv f (MkFunc (fEntry f) (dse cfgA (fBlocks f)) (fRets f))
  dse-names tv f cfgA K N D refl =
    ByCfg.dseA-fun cfgA (Names.ovA N) (Names.partsA N) (Names.splitA N) (Names.regAtA N) (Names.miA N) (Names.clobA N) (Names.sigsA N) (Names.allA N) (dp-ra D)
      tv f K (dp-RN D)
      (λ n b i → CallSpecOf.all-calls cfg F RFof P E progQ selfPart cfgA tv (rfOf cfgA N tv) (λ _ o → o) (λ _ o → o) (Names.clobA N) (Names.partsA N)
                   n (bStmts b) (λ s j → dp-facts D n b i s j))

  dse-run : ∀ tv f cfgA → RetsKept f → DsePrem tv f cfgA → FunSim tv f (MkFunc (fEntry f) (dse cfgA (fBlocks f)) (fRets f))
  dse-run tv f cfgA K D = dse-names tv f cfgA K (dp-names D) D refl

  -- The step, of one function: by the guard, dse or the blocks as they are.
  dse-step : ∀ tv f (ok : Bool) (cfgA : LiveCfg) (rets : List Name) → rets ≡ fRets f
           → ((ok && retsKept cfgA rets (fBlocks f)) ≡ True → DsePrem tv f cfgA)
           → FunSim tv f (MkFunc (fEntry f) (kept ok cfgA rets (dse cfgA) (fBlocks f)) (fRets f))
  dse-step tv f ok cfgA rets refl D =
    choose-sim (λ bs′ → FunSim tv f (MkFunc (fEntry f) bs′ (fRets f))) (ok && retsKept cfgA rets (fBlocks f)) (dse cfgA) (fBlocks f)
      (λ g → dse-run tv f cfgA (ByParts.rets-keptA cfgA (Names.partsA (dp-names (D g))) f (and-r ok _ g)) (D g))
      (one-world tv f (fBlocks f) (λ n o r → r))

  -- -------------------------------------------------------------------------
  -- The step, of the whole program: a pipeline's versions, each a map of
  -- the first (`base`): the input's function `g f`, the output's dse of it
  -- by the guard, with f's configuration (Sem.Compose's Pass).
  -- (by any function equal to dse: the pipeline's, whose passes are any)
  dse-via : ∀ (dseP : LiveCfg → List Block → List Block) → dseP ≡ dse
          → ∀ tv f (ok : Bool) (cfgA : LiveCfg) (rets : List Name) → rets ≡ fRets f
          → ((ok && retsKept cfgA rets (fBlocks f)) ≡ True → DsePrem tv f cfgA)
          → FunSim tv f (MkFunc (fEntry f) (kept ok cfgA rets (dseP cfgA) (fBlocks f)) (fRets f))
  dse-via .dse refl = dse-step

  dseH : (LiveCfg → List Block → List Block) → (Func → Func) → (Func → Bool) → (Func → LiveCfg) → (Func → List Name) → Func → Func
  dseH dseP g okOf cfgOf retsOf f = MkFunc (fEntry (g f)) (kept (okOf f) (cfgOf f) (retsOf f) (dseP (cfgOf f)) (fBlocks (g f))) (fRets (g f))

  module DsePass (dseP : LiveCfg → List Block → List Block) (ed : dseP ≡ dse)
                 (base : List Func) (g : Func → Func) (g-entry : ∀ f → fEntry (g f) ≡ fEntry f)
                 (okOf : Func → Bool) (cfgOf : Func → LiveCfg) (retsOf : Func → List Name)
                 (pe : progP ≡ map g base) (qe : progQ ≡ map (dseH dseP g okOf cfgOf retsOf) base) (ts : TailSub) where
    open ZippedWhole base g (dseH dseP g okOf cfgOf retsOf) g-entry g-entry (λ _ → refl) pe qe
      (λ {n} {tv} {f} {σ} {e} {a} {σ1} → ts {n} {tv} {f} {σ} {e} {a} {σ1}) using (BaseAt; module Whole)

    module _ (retsAt : ∀ tv f → BaseAt (+ tv) ≡ HM.Just f → retsOf f ≡ fRets (g f))
             (prem : ∀ tv f → BaseAt (+ tv) ≡ HM.Just f → (okOf f && retsKept (cfgOf f) (retsOf f) (fBlocks (g f))) ≡ True → DsePrem tv (g f) (cfgOf f)) where
      sim : ∀ tv f → BaseAt (+ tv) ≡ HM.Just f → FunSim tv (g f) (dseH dseP g okOf cfgOf retsOf f)
      sim tv f e = dse-via dseP ed tv (g f) (okOf f) (cfgOf f) (retsOf f) (retsAt tv f e) (prem tv f e)

      dsePass : ∀ (G : Good) (B : Back) → Pass G B PP.callsAt PQ.callsAt
      dsePass G B = Whole.asPass sim G B
