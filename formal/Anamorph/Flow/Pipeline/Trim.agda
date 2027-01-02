-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The pipeline's step that takes out what is needed of no bit
-- (Flow.Bits.Live's trimBits), of one function and of the whole program:
-- as Pipeline.Dse has dse, where the guard lets it run, else the blocks as
-- they are. What it asks is what dse asks there, and a file where a name
-- overlaps itself alone (the variables': Flow.Bits.Flat).
module Anamorph.Flow.Pipeline.Trim where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; _,_; _×_)
import Haskell.Prim.Maybe as HM
open import Relation.Binary.PropositionalEquality using (subst; sym)

open import Anamorph.Flow.Bits.Live using (trimBits)
open import Anamorph.Flow.Bits.Run using (module BitRuns)
open import Anamorph.Flow.Bits.Step using (Flat)
open import Anamorph.Flow.Live.Back using (ResRegsOf)
open import Anamorph.Flow.Live.Dse using (module Dse; Match)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Pipeline using (kept)
open import Anamorph.Flow.Pipeline.Dse using (and-r; choose-sim; module DseStage)
open import Anamorph.Flow.Rets using (retsKept)
open import Anamorph.Flow.Rets.Sound using (module RetsSound)
open import Anamorph.Flow.Sem using (Floats; Name; RegFile)
open import Anamorph.Flow.Sem.CallSpecs using (module CallSpecOf)
open import Anamorph.Flow.Sem.CfgTr using (module CfgTr; Names)
open import Anamorph.Flow.Sem.Compose using (Pass)
open import Anamorph.Flow.Sem.Ends using (Back; Good)
open import Anamorph.Flow.Sem.Graph using (Final; module Graph)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.SameLink
open import Anamorph.Flow.Target using (lcAll; LiveCfg)
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names.Member using (_∈N_; _∉N_)

module TrimStage (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env cp) (FO : FloatsOK cfg F)
                 (progP progQ : List Func)
                 (spMach : regName (pSp P) ∈N lcAll cfg) (spNV : pVirtual P (regName (pSp P)) ≡ False)
                 (ra : ResRegsOf cfg) (selfPart : SelfPart cfg) (FL : ∀ tv → Flat cfg (RFof tv)) where
  open SameLink cfg F RFof P E progP progQ spMach spNV
  open RetsSound cfg F RFof P E progP progQ spMach spNV using (module ByParts)
  open DseStage cfg F RFof P E FO progP progQ spMach spNV ra selfPart using (dp-facts; dp-names; dp-RN; DsePrem; rfOf) public

  module _ (tv : ℕ) (f : Func) (cfgA : LiveCfg) (D : DsePrem tv f cfgA) where
    private
      N  = dp-names D
      bs = fBlocks f
    open CfgTr cfg cfgA F (RFof tv) (Names.ovA N) (Names.partsA N) (Names.splitA N) (Names.regAtA N) (Names.miA N) using (foA; module T)

    -- the function's file writes as the program's
    flatA : Flat cfgA (rfOf cfgA N tv)
    flatA = record
      { apart = λ r n h → subst (λ l → n ∉N l) (sym (Names.ovA N (regName r))) (Flat.apart (FL tv) r n h)
      ; own   = Flat.own (FL tv)
      ; bitsW = Flat.bitsW (FL tv) }

    back : ∀ n {bs′ a τ e fin} → Dse.Done cfgA F (rfOf cfgA N tv) (PQ.callsAt n tv) (PQ.callsAt n tv) (foA FO) bs′ a τ e fin
         → Σ Final (λ fin′ → Graph.Runs cfg F (RFof tv) (PQ.callsAt n tv) bs′ a τ e fin′ × Match cfgA fin fin′)
    back n (Dse.done fin′ r m) = fin′ , T.From.runs (PQ.callsAt n tv) (Names.sigsA N) r , m

    trim-run : RetsKept f → FunSim tv f (MkFunc (fEntry f) (trimBits cfgA bs) (fRets f))
    trim-run K =
      match-worldOf tv f (trimBits cfgA bs) cfgA K (dp-RN D) (Names.allA N)
        (λ n o r → back n (BitRuns.trimBits-ok cfgA F (rfOf cfgA N tv) (PQ.callsAt n tv) (PQ.callsAt n tv) flatA (foA FO) bs
          (λ b i → CallSpecOf.all-calls cfg F RFof P E progQ selfPart cfgA tv (rfOf cfgA N tv) (λ _ o → o) (λ _ o → o) (Names.clobA N) (Names.partsA N)
                     n (bStmts b) (λ s j → dp-facts D n b i s j))
          o (T.To.runs (PQ.callsAt n tv) (Names.sigsA N) r)))

  -- The step, of one function: by the guard (and by any function equal to
  -- trimBits: the pipeline's, whose passes are any).
  trim-via : ∀ (trimP : LiveCfg → List Block → List Block) → trimP ≡ trimBits
           → ∀ tv f (ok : Bool) (cfgA : LiveCfg) (rets : List Name) → rets ≡ fRets f
           → ((ok && retsKept cfgA rets (fBlocks f)) ≡ True → DsePrem tv f cfgA)
           → FunSim tv f (MkFunc (fEntry f) (kept ok cfgA rets (trimP cfgA) (fBlocks f)) (fRets f))
  trim-via .trimBits refl tv f ok cfgA rets refl D =
    choose-sim (λ bs′ → FunSim tv f (MkFunc (fEntry f) bs′ (fRets f))) (ok && retsKept cfgA rets (fBlocks f)) (trimBits cfgA) (fBlocks f)
      (λ g → trim-run tv f cfgA (D g) (ByParts.rets-keptA cfgA (Names.partsA (dp-names (D g))) f (and-r ok _ g)))
      (one-world tv f (fBlocks f) (λ n o r → r))

  trimH : (LiveCfg → List Block → List Block) → (Func → Func) → (Func → Bool) → (Func → LiveCfg) → (Func → List Name) → Func → Func
  trimH trimP g okOf cfgOf retsOf f = MkFunc (fEntry (g f)) (kept (okOf f) (cfgOf f) (retsOf f) (trimP (cfgOf f)) (fBlocks (g f))) (fRets (g f))

  -- Of the whole program (Sem.Compose's Pass).
  module TrimPass (trimP : LiveCfg → List Block → List Block) (et : trimP ≡ trimBits)
                  (base : List Func) (g : Func → Func) (g-entry : ∀ f → fEntry (g f) ≡ fEntry f)
                  (okOf : Func → Bool) (cfgOf : Func → LiveCfg) (retsOf : Func → List Name)
                  (pe : progP ≡ map g base) (qe : progQ ≡ map (trimH trimP g okOf cfgOf retsOf) base) (ts : TailSub) where
    open ZippedWhole base g (trimH trimP g okOf cfgOf retsOf) g-entry g-entry (λ _ → refl) pe qe
      (λ {n} {tv} {f} {σ} {e} {a} {σ1} → ts {n} {tv} {f} {σ} {e} {a} {σ1}) using (BaseAt; module Whole)

    module _ (retsAt : ∀ tv f → BaseAt (+ tv) ≡ HM.Just f → retsOf f ≡ fRets (g f))
             (prem : ∀ tv f → BaseAt (+ tv) ≡ HM.Just f → (okOf f && retsKept (cfgOf f) (retsOf f) (fBlocks (g f))) ≡ True → DsePrem tv (g f) (cfgOf f)) where
      sim : ∀ tv f → BaseAt (+ tv) ≡ HM.Just f → FunSim tv (g f) (trimH trimP g okOf cfgOf retsOf f)
      sim tv f e = trim-via trimP et tv (g f) (okOf f) (cfgOf f) (retsOf f) (retsAt tv f e) (prem tv f e)

      trimPass : ∀ (G : Good) (B : Back) → Pass G B PP.callsAt PQ.callsAt
      trimPass G B = Whole.asPass sim G B
