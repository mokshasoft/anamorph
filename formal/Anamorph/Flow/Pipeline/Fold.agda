-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The pipeline's foldTemps step, of one function:
-- foldTemps by the function's own configuration, where the
-- guard lets it run, else the blocks as they are. Its configuration names
-- the registers as the program's (Sem.CfgTr): a run of the program's is
-- one of it, the theorem is of that run (Fold.Graph's, of the world's
-- calls by Sem.Worlds), and its run is the program's.
module Anamorph.Flow.Pipeline.Fold where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ)
import Haskell.Prim.Maybe as HM
open import Relation.Binary.PropositionalEquality using (sym; trans)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Fold using (FoldCfg; fcLive; foldTemps)
open import Anamorph.Flow.Fold.Graph using (module FoldGraph)
open import Anamorph.Flow.Target using (lcAll; lcCallRd; LiveCfg)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Pipeline using (choose; kept)
open import Anamorph.Flow.Pipeline.Dse using (choose-sim; and-r)
open import Anamorph.Flow.Rets using (retsKept)
open import Anamorph.Flow.Rets.Sound using (module RetsSound)
open import Anamorph.Flow.Sem using (Floats; RegFile; Name; regs)
open import Anamorph.Flow.Sem.CfgTr using (Names; module CfgTr)
open import Anamorph.Flow.Sem.Compose using (Pass)
open import Anamorph.Flow.Sem.Ends using (Back; Good)
open import Anamorph.Flow.Sem.Graph using (Final; fRet; fEnd; fOut; fCut; module Graph)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.Ret using (eval-world)
open import Anamorph.Flow.Sem.Same using (module SameW)
open import Anamorph.Flow.Sem.SameLink
open import Anamorph.Flow.Sem.Worlds using (module ProgWorldsA)
open import Anamorph.Prim.Names.Member using (_∈N_)

module FoldStage (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env cp) (FO : FloatsOK cfg F)
                 (progP progQ : List Func)
                 (spMach : regName (pSp P) ∈N lcAll cfg) (spNV : pVirtual P (regName (pSp P)) ≡ False)
                 (selfPart : SelfPart cfg) where
  open SameLink cfg F RFof P E progP progQ spMach spNV
  open ProgEval cfg F using (evalR)
  open RetsSound cfg F RFof P E progP progQ spMach spNV using (module ByParts)

  -- the function's file, as its configuration names it
  rfOf : ∀ (fcA : FoldCfg) → Names cfg (fcLive fcA) → ℕ → RegFile (fcLive fcA)
  rfOf fcA N tv = CfgTr.rfA cfg (fcLive fcA) F (RFof tv) (Names.ovA N) (Names.partsA N) (Names.splitA N) (Names.regAtA N) (Names.miA N)

  foOf : ∀ (fcA : FoldCfg) → Names cfg (fcLive fcA) → FloatsOK (fcLive fcA) F
  foOf fcA N = CfgTr.foA cfg (fcLive fcA) F (RFof 0) (Names.ovA N) (Names.partsA N) (Names.splitA N) (Names.regAtA N) (Names.miA N) FO

  -- What foldTemps's theorem asks of the function's configuration, where it runs.
  record FoldPrem (tv : ℕ) (f : Func) (fcA : FoldCfg) : Set where
    field
      fp-names  : Names cfg (fcLive fcA)
      fp-spRd   : ∀ t → regName (pSp P) ∈N lcCallRd (fcLive fcA) t
      fp-sp0Rd  : ∀ t → sp0Name ∈N lcCallRd (fcLive fcA) t
      fp-spAll  : regName (pSp P) ∈N lcAll (fcLive fcA)
      fp-sp0All : sp0Name ∈N lcAll (fcLive fcA)
      fp-prog   : ∀ n → FoldGraph.ProgOK fcA F (rfOf fcA fp-names tv) (PQ.callsAt n tv) (foOf fcA fp-names) (fBlocks f)
      fp-res    : ∀ n → FoldGraph.ResCfg fcA F (rfOf fcA fp-names tv) (PQ.callsAt n tv) (foOf fcA fp-names)
      fp-ret    : ∀ n → FoldGraph.RetCfg fcA F (rfOf fcA fp-names tv) (PQ.callsAt n tv) (foOf fcA fp-names)
  open FoldPrem public

  module _ (tv : ℕ) (f : Func) (fcA : FoldCfg) (D : FoldPrem tv f fcA) (n : ℕ) (cs : CallsSim n tv) (cc : CallsCut n tv) where
    private
      N   = fp-names D
      cA  = fcLive fcA
      rfA = rfOf fcA N tv
      FOA = foOf fcA N
      Wd′ = PQ.callsAt n tv
    open SameW cfg F (RFof tv) (PP.callsAt n tv) Wd′ using (Sm; s-regs; s-mem; FinSm; fsRet; fsEnd; fsOut; fsCut; evs-same; same-ok; runs-world)
    open FoldGraph fcA F rfA Wd′ FOA using (FMatch; fmRet; fmEnd; fmOut; fmCut; FDone; fdone; module Theorem)
    open CfgTr.T cfg cA F (RFof tv) (Names.ovA N) (Names.partsA N) (Names.splitA N) (Names.regAtA N) (Names.miA N) Wd′ (Names.sigsA N) using (module To; module From)
    module WA = ProgWorldsA cfg F RFof P E progQ selfPart fcA N FOA (fp-spRd D) (fp-sp0Rd D) (fp-spAll D) (fp-sp0All D) n tv

    evR : ∀ {σ τ} → Sm σ τ → ∀ es → evalR σ es ≡ evalR τ es
    evR {σ} {τ} q es = trans (sym (eval-world cfg F (RFof tv) (PP.callsAt n tv) σ es)) (trans (evs-same q es) (eval-world cfg F (RFof tv) (PP.callsAt n tv) τ es))

    fin-f : ∀ {fin mid fin′} → FinCov (fRets f) fin → FinSm fin mid → FMatch mid fin′ → FinR tv (fRets f) fin fin′
    fin-f c (fsRet {xs} {σ} {τ} q) (fmRet {ys = ys} {τ = τ′} rr hl hm) =
      fr-ret (proj₁ rr
             , (λ vs h → trans (sym (eval-world cfg F (RFof tv) Wd′ τ′ (map argVal ys)))
                              (proj₂ rr vs (trans (eval-world cfg F (RFof tv) Wd′ τ (map argVal xs)) (trans (sym (evR q (map argVal xs))) h))))
             , (λ m h → inj₁ (c m h)) , (λ a → trans (s-mem q a) (hm a)))
    fin-f c (fsEnd q) (fmEnd hr hm) = fr-end
    fin-f c (fsOut q) (fmOut hr hm) = fr-out ((λ m h _ → trans (s-regs q m) (hr m (Names.allA N m h))) , (λ a → trans (s-mem q a) (hm a)))
    fin-f c fsCut     fmCut         = fr-cut

    fold-done : ∀ {τ e fin mid} → FinCov (fRets f) fin → FinSm fin mid → FDone (foldTemps fcA (fBlocks f)) (fEntry f) τ e mid
              → Σ Final (λ fin′ → Graph.Runs cfg F (RFof tv) Wd′ (foldTemps fcA (fBlocks f)) (fEntry f) τ e fin′ × FinR tv (fRets f) fin fin′)
    fold-done c w (fdone fin′ r′ m) = fin′ , From.runs r′ , fin-f c w m

    fold-mid : ∀ {τ e fin} → FinCov (fRets f) fin → RegFile.Ok (RFof tv) (regs τ)
             → Σ Final (λ mid → Graph.Runs cfg F (RFof tv) Wd′ (fBlocks f) (fEntry f) τ e mid × FinSm fin mid)
             → Σ Final (λ fin′ → Graph.Runs cfg F (RFof tv) Wd′ (foldTemps fcA (fBlocks f)) (fEntry f) τ e fin′ × FinR tv (fRets f) fin fin′)
    fold-mid c o (mid , r , w) =
      fold-done c w (Theorem.foldTemps-ok WA.foldWorld WA.ownWorld (fp-res D n) (fp-ret D n) (fBlocks f) (fp-prog D n) o (To.runs r))

  fold-run : ∀ tv f fcA → RetsKept f → FoldPrem tv f fcA → FunSim tv f (MkFunc (fEntry f) (foldTemps fcA (fBlocks f)) (fRets f))
  fold-run tv f fcA K D n cs cc ((hr , hm) , o₁ , o₂ , _) r =
    fold-mid tv f fcA D n cs cc (kept-fin n tv f K r) o₂
      (SameW.runs-world cfg F (RFof tv) (PP.callsAt n tv) (PQ.callsAt n tv) (Crossing.same-world n tv cs cc) (fBlocks f) (SameW.same-ok hr hm o₁ o₂) r)

  -- The step, of one function: by the guard, foldTemps or the blocks as they are.
  fold-step : ∀ tv f (ok : Bool) (cfgK : LiveCfg) (fcA : FoldCfg) (rets : List Name) → rets ≡ fRets f
            → ((ok && retsKept cfgK rets (fBlocks f)) ≡ True → FoldPrem tv f fcA × Names cfg cfgK)
            → FunSim tv f (MkFunc (fEntry f) (kept ok cfgK rets (foldTemps fcA) (fBlocks f)) (fRets f))
  fold-step tv f ok cfgK fcA rets refl D =
    choose-sim (λ bs′ → FunSim tv f (MkFunc (fEntry f) bs′ (fRets f))) (ok && retsKept cfgK rets (fBlocks f)) (foldTemps fcA) (fBlocks f)
      (λ g → fold-run tv f fcA (ByParts.rets-keptA cfgK (Names.partsA (proj₂ (D g))) f (and-r ok _ g)) (proj₁ (D g)))
      (one-world tv f (fBlocks f) (λ n o r → r))

  -- -------------------------------------------------------------------------
  -- The step, of the whole program: the input's function `g f`, the
  -- output's foldTemps of it by the guard (Sem.Compose's Pass).
  -- (by any function equal to foldTemps)
  fold-via : ∀ (foldP : FoldCfg → List Block → List Block) → foldP ≡ foldTemps
           → ∀ tv f (ok : Bool) (cfgK : LiveCfg) (fcA : FoldCfg) (rets : List Name) → rets ≡ fRets f
           → ((ok && retsKept cfgK rets (fBlocks f)) ≡ True → FoldPrem tv f fcA × Names cfg cfgK)
           → FunSim tv f (MkFunc (fEntry f) (kept ok cfgK rets (foldP fcA) (fBlocks f)) (fRets f))
  fold-via .foldTemps refl = fold-step

  foldH : (FoldCfg → List Block → List Block) → (Func → Func) → (Func → Bool) → (Func → LiveCfg) → (Func → FoldCfg) → (Func → List Name) → Func → Func
  foldH foldP g okOf cfgOf fcOf retsOf f = MkFunc (fEntry (g f)) (kept (okOf f) (cfgOf f) (retsOf f) (foldP (fcOf f)) (fBlocks (g f))) (fRets (g f))

  module FoldPass (foldP : FoldCfg → List Block → List Block) (ef : foldP ≡ foldTemps)
                  (base : List Func) (g : Func → Func) (g-entry : ∀ f → fEntry (g f) ≡ fEntry f)
                  (okOf : Func → Bool) (cfgOf : Func → LiveCfg) (fcOf : Func → FoldCfg) (retsOf : Func → List Name)
                  (pe : progP ≡ map g base) (qe : progQ ≡ map (foldH foldP g okOf cfgOf fcOf retsOf) base) (ts : TailSub) where
    open ZippedWhole base g (foldH foldP g okOf cfgOf fcOf retsOf) g-entry g-entry (λ _ → refl) pe qe
      (λ {n} {tv} {f} {σ} {e} {a} {σ1} → ts {n} {tv} {f} {σ} {e} {a} {σ1}) using (BaseAt; module Whole)

    module _ (retsAt : ∀ tv f → BaseAt (+ tv) ≡ HM.Just f → retsOf f ≡ fRets (g f))
             (prem : ∀ tv f → BaseAt (+ tv) ≡ HM.Just f → (okOf f && retsKept (cfgOf f) (retsOf f) (fBlocks (g f))) ≡ True
                   → FoldPrem tv (g f) (fcOf f) × Names cfg (cfgOf f)) where
      sim : ∀ tv f → BaseAt (+ tv) ≡ HM.Just f → FunSim tv (g f) (foldH foldP g okOf cfgOf fcOf retsOf f)
      sim tv f e = fold-via foldP ef tv (g f) (okOf f) (cfgOf f) (fcOf f) (retsOf f) (retsAt tv f e) (prem tv f e)

      foldPass : ∀ (G : Good) (B : Back) → Pass G B PP.callsAt PQ.callsAt
      foldPass G B = Whole.asPass sim G B
