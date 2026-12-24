-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The pipeline theorem, of its steps from dse in the machine's file to
-- foldConds (plan 0.16, section 3, item 4): of the code that runs
-- (Pipeline.midVersions, which Decompile.hs calls), each function with
-- the configurations of its entry. Each version is a program, each a map
-- of the first (`Versions`); each step keeps the meaning of the whole
-- program (its pass's theorem, of each function with its configuration,
-- where its guard lets it run); in sequence (Sem.Compose's Chain), from
-- the same caller the last version makes the same events as the first
-- and leaves the same memory (`mid-done`, `mid-cut`).
--
-- What is left are the premises: of the program's files and the
-- configurations (the model's laws), of each function where a guard lets
-- a pass run, and that the pipeline is given the function's own entry and
-- results.
module Anamorph.Flow.Pipeline.Sound where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Empty using (⊥)
open import Data.Product.Base using (Σ; _,_; _×_)
open import Data.Unit.Base using (tt)
open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (+_)
import Data.Bool.Base as DB
open import Relation.Binary.PropositionalEquality using (subst; sym; cong; cong₂)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Cases using (casesStep)
open import Anamorph.Flow.Control using (constBranches; threadJumps; foldConds; pruneUnreachable)
open import Anamorph.Flow.Control.Sim using (CondsT)
open import Anamorph.Flow.Fold using (FoldCfg; foldTemps)
open import Anamorph.Flow.Live using (LiveCfg; lcAll; lcClobbers; dse)
open import Anamorph.Flow.Live.Back using (ResRegsOf)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Pipeline
open import Anamorph.Flow.Pipeline.Dse using (module DseStage)
open import Anamorph.Flow.Pipeline.Fold using (module FoldStage)
open import Anamorph.Flow.Pipeline.Bound using (module BoundStage)
open import Anamorph.Flow.Pipeline.Cases using (module CasesStage)
open import Anamorph.Flow.Bound using (boundStep)
open import Anamorph.Prim.Names using (AddrMap)
open import Anamorph.Flow.Pipeline.Control using (module CtrlStage)
open import Anamorph.Flow.Pipeline.Webs using (module WebsStage)
open import Anamorph.Flow.Webs using (WebCfg; webs)
open import Anamorph.Flow.Prop.Seeds using (NoDupK)
open import Anamorph.Flow.Rets using (retsKept)
open import Anamorph.Flow.Sem using (St; done; cut; regs; Floats; RegFile; Name)
open import Anamorph.Flow.Sem.CfgTr using (Names)
open import Anamorph.Flow.Sem.Compose using (Good; Pass; Chain; only; _▸_; chain-done; chain-cut)
open import Anamorph.Flow.Sem.Eval using (SameMem)
open import Anamorph.Flow.Sem.Graph using (fOut; module Graph)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.SameLink
open import Anamorph.Flow.Sep using (SepCfg; separate)
open import Anamorph.Flow.Sep.Link using (module SepLink)
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Prim.Names.Laws using (_∈N_)
open import Anamorph.Prim.Names.Maps using (In; keyed)

map-fuse : ∀ {A B C : Set} (h : B → C) (g : A → B) (k : A → C) → (∀ x → h (g x) ≡ k x) → ∀ xs → map h (map g xs) ≡ map k xs
map-fuse h g k e []       = refl
map-fuse h g k e (x ∷ xs) = cong₂ _∷_ (e x) (map-fuse h g k e xs)

-- ---------------------------------------------------------------------------
-- The versions of a function, as midVersions makes them, by the
-- configurations of its entry.

module Versions (ps : Passes) (mcAt : Integer → MidCfg)
  -- casesFromTests's analysis, of each function: what it knows, what it picks
  (L : Integer → Set) (lookAt : ∀ e → List Block → L e) (pickAt : ∀ e → L e → Integer → HM.Maybe (Expr HT.× Cases))
  -- splitPointers's configuration, of each function's blocks
  (wcAt : Integer → List Block → WebCfg)
  -- bound's configuration and what each switch keeps, of each function's blocks
  (bcAt : Integer → List Block → LiveCfg) (kAt : Integer → List Block → AddrMap (List Integer)) where
  mOf : Func → MidCfg
  mOf f = mcAt (fEntry f)

  bcOf : Func → LiveCfg
  bcOf f = bcAt (fEntry f) (fBlocks f)

  kOf : Func → AddrMap (List Integer)
  kOf f = kAt (fEntry f) (fBlocks f)

  vB : Func → Func
  vB f = MkFunc (fEntry f) (preWith ps (bcOf f) (mcEntry (mOf f)) (kOf f) (fBlocks f)) (fRets f)

  vR : Func → Func
  vR f = MkFunc (fEntry f) (kept (mcRowsOkR (mOf f)) (mcLiveR (mOf f)) (mcRets (mOf f)) (psDse ps (mcLiveR (mOf f))) (fBlocks (vB f))) (fRets f)

  vC : Func → Func
  vC f = MkFunc (fEntry f) (psSep ps (mcSep (mOf f)) (fBlocks (vR f))) (fRets f)

  -- the variables' configuration and foldTemps's, of separation's blocks
  lfOf : Func → LiveCfg
  lfOf f = mcLiveF (mOf f) (fBlocks (vC f))

  fcOf : Func → FoldCfg
  fcOf f = mcFold (mOf f) (fBlocks (vC f))

  vD1 : Func → Func
  vD1 f = MkFunc (fEntry f) (kept (mcRowsOkF (mOf f)) (lfOf f) (mcRets (mOf f)) (psDse ps (lfOf f)) (fBlocks (vC f))) (fRets f)

  vD2 : Func → Func
  vD2 f = MkFunc (fEntry f) (kept (mcRowsOkF (mOf f)) (lfOf f) (mcRets (mOf f)) (psFold ps (fcOf f)) (fBlocks (vD1 f))) (fRets f)

  vD3 : Func → Func
  vD3 f = MkFunc (fEntry f) (psConst ps (mcEntry (mOf f)) (fBlocks (vD2 f))) (fRets f)

  vD4 : Func → Func
  vD4 f = MkFunc (fEntry f) (psThread ps (mcEntry (mOf f)) (fBlocks (vD3 f))) (fRets f)

  vD5 : Func → Func
  vD5 f = MkFunc (fEntry f) (psConds ps (mcEntry (mOf f)) (fBlocks (vD4 f))) (fRets f)

  vD6 : Func → Func
  vD6 f = MkFunc (fEntry f) (casesFrom ps (lookAt (fEntry f)) (pickAt (fEntry f)) (mcRowsOkF (mOf f)) (lfOf f) (mcRets (mOf f)) (mcEntry (mOf f))
                              (fBlocks (vD5 f))) (fRets f)

  vD7 : Func → Func
  vD7 f = MkFunc (fEntry f) (kept (mcRowsOkF (mOf f)) (lfOf f) (mcRets (mOf f)) (psDse ps (lfOf f)) (fBlocks (vD6 f))) (fRets f)

  wcOf : Func → WebCfg
  wcOf f = wcAt (fEntry f) (fBlocks (vD7 f))

  vD8 : Func → Func
  vD8 f = MkFunc (fEntry f) (orKeep (fBlocks (vD7 f)) (websTryWith ps (mcRowsOkF (mOf f)) (lfOf f) (mcRets (mOf f)) (wcOf f) (fBlocks (vD7 f)))) (fRets f)

  -- the code that runs: its versions these
  versions-eq : ∀ f → midVersionsWith ps (mOf f) (fBlocks (vB f))
              ≡ fBlocks (vR f) ∷ fBlocks (vC f) ∷ fBlocks (vD1 f) ∷ fBlocks (vD2 f) ∷ fBlocks (vD3 f) ∷ fBlocks (vD4 f) ∷ fBlocks (vD5 f) ∷ []
  versions-eq f = refl

  tail-eq : ∀ f → tailVersionsWith ps (lookAt (fEntry f)) (pickAt (fEntry f)) (mcRowsOkF (mOf f)) (lfOf f) (mcRets (mOf f)) (mcEntry (mOf f)) (fBlocks (vD5 f))
          ≡ fBlocks (vD6 f) ∷ fBlocks (vD7 f) ∷ []
  tail-eq f = refl

-- ---------------------------------------------------------------------------
-- The theorem.

map-id : ∀ (xs : List Func) → xs ≡ map (λ f → f) xs
map-id []       = refl
map-id (x ∷ xs) = cong (x ∷_) (map-id xs)

module MidSound (ps : Passes)
  (eDse : psDse ps ≡ dse) (eSep : psSep ps ≡ separate) (eFold : psFold ps ≡ foldTemps)
  (eConst : psConst ps ≡ constBranches) (eThread : psThread ps ≡ threadJumps) (eConds : psConds ps ≡ foldConds)
  (eCases : psCases ps ≡ casesStep) (ePrune : psPrune ps ≡ pruneUnreachable) (eWebs : psWebs ps ≡ webs) (eBound : psBound ps ≡ boundStep)
  (F : Floats) (P : Proto) (E : Env)
  (cfgO cfgF : LiveCfg) (RFo : ℕ → RegFile cfgO) (RFf : ℕ → RegFile cfgF)
  (FOo : FloatsOK cfgO F) (FOf : FloatsOK cfgF F)
  (mcAt : Integer → MidCfg) (L : Integer → Set) (lookAt : ∀ e → List Block → L e) (pickAt : ∀ e → L e → Integer → HM.Maybe (Expr HT.× Cases))
  (wcAt : Integer → List Block → WebCfg) (bcAt : Integer → List Block → LiveCfg) (kAt : Integer → List Block → AddrMap (List Integer))
  (prog0 : List Func)
  -- of the program's files: the stack pointer a machine register, not the
  -- core's own; a call's results registers of the file; names parts of
  -- themselves
  (spMachO : regName (pSp P) ∈N lcAll cfgO) (spMachF : regName (pSp P) ∈N lcAll cfgF)
  (spNV : pVirtual P (regName (pSp P)) ≡ False)
  (raO : ResRegsOf cfgO) (raF : ResRegsOf cfgF)
  (selfPartO : SelfPart cfgO) (selfPartF : SelfPart cfgF) where
  open Versions ps mcAt L lookAt pickAt wcAt bcAt kAt public

  progB progR progC progD1 progD2 progD3 progD4 progD5 progD6 progD7 progD8 : List Func
  progB  = map vB prog0
  progR  = map vR prog0
  progC  = map vC prog0
  progD1 = map vD1 prog0
  progD2 = map vD2 prog0
  progD3 = map vD3 prog0
  progD4 = map vD4 prog0
  progD5 = map vD5 prog0
  progD6 = map vD6 prog0
  progD7 = map vD7 prog0
  progD8 = map vD8 prog0

  -- (the first version's function at an entry)
  BaseAt : Integer → HM.Maybe Func
  BaseAt a = lookupM a (keyed fEntry (λ f → f) prog0)

  -- separation's configuration, by the entry
  scOf : Func → SepCfg
  scOf f = mcSep (mOf f)

  module _ (okOF : ∀ k ρ → RegFile.Ok (RFo k) ρ → RegFile.Ok (RFf k) ρ)
           (okMixF : ∀ k (S : Name → Bool) ρ₁ ρ₂ → RegFile.Ok (RFf k) ρ₁ → RegFile.Ok (RFf k) ρ₂ → RegFile.Ok (RFf k) (λ m → DB.if S m then ρ₁ m else ρ₂ m))
           (allSub : ∀ n → n ∈N lcAll cfgF → n ∈N lcAll cfgO)
           (clobOF : ∀ c → lcClobbers cfgO c ≡ lcClobbers cfgF c)
           (listedF : ∀ c n → Prog.clobB cfgF F RFf P E progC c n ≡ True → elem n (lcClobbers cfgF c) ≡ True)
           (touchF : ∀ c n → Prog.touchB cfgF F RFf P E progC c n ≡ True → elem n (lcClobbers cfgF c) ≡ True)
           (clobFitF : ∀ k c m → In m (lcClobbers cfgF c) → RegFile.Fits (RFf k) (Prog.clobReg cfgF F RFf P E progC m)) where
    sepF′ : (Func → SepCfg) → Func → Func
    sepF′ = SepLink.Linked.sepF F P E progR progC cfgO cfgF RFo RFf okOF okMixF allSub clobOF listedF touchF clobFitF selfPartF

    sep-eq : progC ≡ map (sepF′ scOf) progR
    sep-at : ∀ x → sepF′ scOf (vR x) ≡ vC x
    sep-at x = cong (λ S → MkFunc (fEntry (vR x)) (S (scOf (vR x)) (fBlocks (vR x))) (fRets (vR x))) (sym eSep)

    sep-eq = sym (map-fuse (sepF′ scOf) vR vC sep-at prog0)

    module _ (G : Good) (gOk : ∀ k σ (args : List Reg) (avs : List ℕ) → G k σ args avs → RegFile.Ok (RFf k) (regs σ))
             -- the pipeline is given the function's own results and entry
             (retsAt : ∀ tv f → BaseAt (+ tv) ≡ HM.Just f → mcRets (mOf f) ≡ fRets f)
             (entAt  : ∀ tv f → BaseAt (+ tv) ≡ HM.Just f → mcEntry (mOf f) ≡ fEntry f)
             -- a tail call returns at least what its caller returns, in each version
             (tsB  : SameLink.TailSub cfgO F RFo P E prog0 progB spMachO spNV)
             (tsR  : SameLink.TailSub cfgO F RFo P E progB progR spMachO spNV)
             (tsC  : ∀ {n tv f σ e a σ1} → lookupM (+ tv) (Prog.byEntry cfgO F RFo P E progR) ≡ HM.Just f
                   → Graph.Runs cfgO F (RFo tv) (Prog.callsAt cfgO F RFo P E progR n tv) (fBlocks f) (fEntry f) σ e (fOut (+ a) σ1)
                   → ∀ m → elem m (fRets f) ≡ True → elem m (Prog.bodyRets cfgO F RFo P E progR a) ≡ True)
             (tsD1 : SameLink.TailSub cfgF F RFf P E progC progD1 spMachF spNV)
             (tsD2 : SameLink.TailSub cfgF F RFf P E progD1 progD2 spMachF spNV)
             (tsD3 : SameLink.TailSub cfgF F RFf P E progD2 progD3 spMachF spNV)
             (tsD4 : SameLink.TailSub cfgF F RFf P E progD3 progD4 spMachF spNV)
             (tsD5 : SameLink.TailSub cfgF F RFf P E progD4 progD5 spMachF spNV)
             (tsD6 : SameLink.TailSub cfgF F RFf P E progD5 progD6 spMachF spNV)
             (tsD7 : SameLink.TailSub cfgF F RFf P E progD6 progD7 spMachF spNV)
             (tsD8 : SameLink.TailSub cfgF F RFf P E progD7 progD8 spMachF spNV)
             (wFrameF : ∀ k r v ρ n → (n ≡ regName r → ⊥) → RegFile.write (RFf k) r v ρ n ≡ ρ n)
             (listed8 : ∀ c n → Prog.touchB cfgF F RFf P E progD8 c n ≡ True → elem n (lcClobbers cfgF c) ≡ True)
             -- each pass's premises, of each function, where its guard lets it run
             (namesB : ∀ tv f → BaseAt (+ tv) ≡ HM.Just f → Names cfgO (bcOf f))
             (factsB : ∀ tv f (e : BaseAt (+ tv) ≡ HM.Just f) → ∀ n b → In b (fBlocks f) → ∀ s → In s (bStmts b)
                     → BoundStage.Fn.Facts cfgO F RFo P E FOo prog0 progB spMachO spNV selfPartO tv f (bcOf f) (namesB tv f e) n s)
             (premR : ∀ tv f → BaseAt (+ tv) ≡ HM.Just f → (mcRowsOkR (mOf f) && retsKept (mcLiveR (mOf f)) (mcRets (mOf f)) (fBlocks (vB f))) ≡ True
                    → DseStage.DsePrem cfgO F RFo P E FOo progB progR spMachO spNV raO selfPartO tv (vB f) (mcLiveR (mOf f)))
             (fnOK : ∀ tv f → lookupM (+ tv) (Prog.byEntry cfgO F RFo P E progR) ≡ HM.Just f
                   → SepLink.Linked.SepFn F P E progR progC cfgO cfgF RFo RFf okOF okMixF allSub clobOF listedF touchF clobFitF selfPartF tv (scOf f) f)
             (premD1 : ∀ tv f → BaseAt (+ tv) ≡ HM.Just f → (mcRowsOkF (mOf f) && retsKept (lfOf f) (mcRets (mOf f)) (fBlocks (vC f))) ≡ True
                     → DseStage.DsePrem cfgF F RFf P E FOf progC progD1 spMachF spNV raF selfPartF tv (vC f) (lfOf f))
             (premD2 : ∀ tv f → BaseAt (+ tv) ≡ HM.Just f → (mcRowsOkF (mOf f) && retsKept (lfOf f) (mcRets (mOf f)) (fBlocks (vD1 f))) ≡ True
                     → FoldStage.FoldPrem cfgF F RFf P E FOf progD1 progD2 spMachF spNV selfPartF tv (vD1 f) (fcOf f) × Names cfgF (lfOf f))
             (prem4 : ∀ tv f → BaseAt (+ tv) ≡ HM.Just f → CondsT (fBlocks (vD3 f)))
             (prem5 : ∀ tv f → BaseAt (+ tv) ≡ HM.Just f → NoDupK bStart (fBlocks (vD4 f)) × CondsT (fBlocks (vD4 f)))
             (prem6 : ∀ tv f → BaseAt (+ tv) ≡ HM.Just f → CasesStage.CasesPrem cfgF F RFf P E FOf progD5 progD6 spMachF spNV selfPartF tv (vD5 f) (lfOf f))
             (facts6 : ∀ tv f (e : BaseAt (+ tv) ≡ HM.Just f) → ∀ bs → CasesStage.Fn.Reach cfgF F RFf P E FOf progD5 progD6 spMachF spNV selfPartF tv (vD5 f) (lfOf f) (prem6 tv f e) bs
                     → ∀ n b → In b bs → ∀ s → In s (bStmts b) → CasesStage.Fn.Facts cfgF F RFf P E FOf progD5 progD6 spMachF spNV selfPartF tv (vD5 f) (lfOf f) (prem6 tv f e) n s)
             (premD7 : ∀ tv f → BaseAt (+ tv) ≡ HM.Just f → (mcRowsOkF (mOf f) && retsKept (lfOf f) (mcRets (mOf f)) (fBlocks (vD6 f))) ≡ True
                     → DseStage.DsePrem cfgF F RFf P E FOf progD6 progD7 spMachF spNV raF selfPartF tv (vD6 f) (lfOf f))
             (premD8 : ∀ tv f → BaseAt (+ tv) ≡ HM.Just f → (mcRowsOkF (mOf f) && retsKept (lfOf f) (mcRets (mOf f)) (fBlocks (vD7 f))) ≡ True
                     → WebsStage.WebPrem cfgF F RFf P E progD7 progD8 selfPartF wFrameF listed8 spMachF spNV tv (vD7 f) (lfOf f) (wcOf f)) where

      pB : Pass G _ _ _ _
      pB = BoundStage.PrePass.prePass cfgO F RFo P E FOo prog0 progB spMachO spNV selfPartO ps eBound ePrune
             prog0 (λ f → f) (λ _ → refl) bcOf (λ f → mcEntry (mOf f)) kOf (map-id prog0) refl
             (λ {n} {tv} {f} {σ} {e} {a} {σ1} → tsB {n} {tv} {f} {σ} {e} {a} {σ1}) entAt namesB factsB G

      pR : Pass G _ _ _ _
      pR = DseStage.DsePass.dsePass cfgO F RFo P E FOo progB progR spMachO spNV raO selfPartO (psDse ps) eDse
             prog0 vB (λ _ → refl) (λ f → mcRowsOkR (mOf f)) (λ f → mcLiveR (mOf f)) (λ f → mcRets (mOf f)) refl refl
             (λ {n} {tv} {f} {σ} {e} {a} {σ1} → tsR {n} {tv} {f} {σ} {e} {a} {σ1}) retsAt premR G

      pC : Pass G _ _ _ _
      pC = SepLink.Linked.Whole.asPass F P E progR progC cfgO cfgF RFo RFf okOF okMixF allSub clobOF listedF touchF clobFitF selfPartF
             scOf sep-eq fnOK (λ {n} {tv} {f} {σ} {e} {a} {σ1} → tsC {n} {tv} {f} {σ} {e} {a} {σ1}) G gOk

      pD1 : Pass G _ _ _ _
      pD1 = DseStage.DsePass.dsePass cfgF F RFf P E FOf progC progD1 spMachF spNV raF selfPartF (psDse ps) eDse
              prog0 vC (λ _ → refl) (λ f → mcRowsOkF (mOf f)) lfOf (λ f → mcRets (mOf f)) refl refl
              (λ {n} {tv} {f} {σ} {e} {a} {σ1} → tsD1 {n} {tv} {f} {σ} {e} {a} {σ1}) retsAt premD1 G

      pD2 : Pass G _ _ _ _
      pD2 = FoldStage.FoldPass.foldPass cfgF F RFf P E FOf progD1 progD2 spMachF spNV selfPartF (psFold ps) eFold
              prog0 vD1 (λ _ → refl) (λ f → mcRowsOkF (mOf f)) lfOf fcOf (λ f → mcRets (mOf f)) refl refl
              (λ {n} {tv} {f} {σ} {e} {a} {σ1} → tsD2 {n} {tv} {f} {σ} {e} {a} {σ1}) retsAt premD2 G

      pD3 : Pass G _ _ _ _
      pD3 = CtrlStage.CtrlPass.ctrlPass cfgF F RFf P E FOf progD2 progD3 spMachF spNV (psConst ps) prog0 vD2 (λ _ → refl) (λ f → mcEntry (mOf f)) refl refl
              (λ {n} {tv} {f} {σ} {e} {a} {σ1} → tsD3 {n} {tv} {f} {σ} {e} {a} {σ1}) entAt (CtrlStage.ConstPrem cfgF F RFf P E FOf progD2 progD3 spMachF spNV) (λ _ _ _ → tt)
              (CtrlStage.thm-via cfgF F RFf P E FOf progD2 progD3 spMachF spNV (psConst ps) constBranches eConst (CtrlStage.ConstPrem cfgF F RFf P E FOf progD2 progD3 spMachF spNV) (CtrlStage.const-thm cfgF F RFf P E FOf progD2 progD3 spMachF spNV)) G

      pD4 : Pass G _ _ _ _
      pD4 = CtrlStage.CtrlPass.ctrlPass cfgF F RFf P E FOf progD3 progD4 spMachF spNV (psThread ps) prog0 vD3 (λ _ → refl) (λ f → mcEntry (mOf f)) refl refl
              (λ {n} {tv} {f} {σ} {e} {a} {σ1} → tsD4 {n} {tv} {f} {σ} {e} {a} {σ1}) entAt (CtrlStage.ThreadPrem cfgF F RFf P E FOf progD3 progD4 spMachF spNV) prem4
              (CtrlStage.thm-via cfgF F RFf P E FOf progD3 progD4 spMachF spNV (psThread ps) threadJumps eThread (CtrlStage.ThreadPrem cfgF F RFf P E FOf progD3 progD4 spMachF spNV) (CtrlStage.thread-thm cfgF F RFf P E FOf progD3 progD4 spMachF spNV)) G

      pD5 : Pass G _ _ _ _
      pD5 = CtrlStage.CtrlPass.ctrlPass cfgF F RFf P E FOf progD4 progD5 spMachF spNV (psConds ps) prog0 vD4 (λ _ → refl) (λ f → mcEntry (mOf f)) refl refl
              (λ {n} {tv} {f} {σ} {e} {a} {σ1} → tsD5 {n} {tv} {f} {σ} {e} {a} {σ1}) entAt (CtrlStage.FoldPrem cfgF F RFf P E FOf progD4 progD5 spMachF spNV) prem5
              (CtrlStage.thm-via cfgF F RFf P E FOf progD4 progD5 spMachF spNV (psConds ps) foldConds eConds (CtrlStage.FoldPrem cfgF F RFf P E FOf progD4 progD5 spMachF spNV) (CtrlStage.fold-thm cfgF F RFf P E FOf progD4 progD5 spMachF spNV)) G

      pD6 : Pass G _ _ _ _
      pD6 = CasesStage.CasesPass.casesPass cfgF F RFf P E FOf progD5 progD6 spMachF spNV selfPartF ps eCases ePrune
              (λ f → L (fEntry f)) (λ f → lookAt (fEntry f)) (λ f → pickAt (fEntry f))
              prog0 vD5 (λ _ → refl) (λ f → mcRowsOkF (mOf f)) lfOf (λ f → mcRets (mOf f)) (λ f → mcEntry (mOf f)) refl refl
              (λ {n} {tv} {f} {σ} {e} {a} {σ1} → tsD6 {n} {tv} {f} {σ} {e} {a} {σ1}) retsAt entAt prem6 facts6 G

      pD7 : Pass G _ _ _ _
      pD7 = DseStage.DsePass.dsePass cfgF F RFf P E FOf progD6 progD7 spMachF spNV raF selfPartF (psDse ps) eDse
              prog0 vD6 (λ _ → refl) (λ f → mcRowsOkF (mOf f)) lfOf (λ f → mcRets (mOf f)) refl refl
              (λ {n} {tv} {f} {σ} {e} {a} {σ1} → tsD7 {n} {tv} {f} {σ} {e} {a} {σ1}) retsAt premD7 G

      pD8 : Pass G _ _ _ _
      pD8 = WebsStage.WebsPass.websPass cfgF F RFf P E progD7 progD8 selfPartF wFrameF listed8 spMachF spNV ps eWebs
              prog0 vD7 (λ _ → refl) (λ f → mcRowsOkF (mOf f)) lfOf (λ f → mcRets (mOf f)) wcOf refl refl
              (λ {n} {tv} {f} {σ} {e} {a} {σ1} → tsD8 {n} {tv} {f} {σ} {e} {a} {σ1}) retsAt premD8 G

      chain : Chain G _ _ _ _
      chain = pB ▸ (pR ▸ (pC ▸ (pD1 ▸ (pD2 ▸ (pD3 ▸ (pD4 ▸ (pD5 ▸ (pD6 ▸ (pD7 ▸ only pD8)))))))))

      -- From the same caller, the last version makes the same events as
      -- the first, and leaves the same memory; where the first's call is
      -- cut, so is the last's.
      mid-done : ∀ n k {tv args avs c σ σ′ ev} → G k σ args avs
               → done (Prog.callsAt cfgO F RFo P E prog0 n k) tv args avs c σ σ′ ev
               → Σ St (λ ρ′ → done (Prog.callsAt cfgF F RFf P E progD8 n k) tv args avs c σ ρ′ ev × SameMem σ′ ρ′)
      mid-done n k {tv} {args} {avs} {c} {σ} {σ′} {ev} g d = chain-done chain n k {tv} {args} {avs} {c} {σ} {σ′} {ev} g d

      mid-cut : ∀ n k {tv args avs c σ ev} → G k σ args avs
              → cut (Prog.callsAt cfgO F RFo P E prog0 n k) tv args avs c σ ev → cut (Prog.callsAt cfgF F RFf P E progD8 n k) tv args avs c σ ev
      mid-cut n k {tv} {args} {avs} {c} {σ} {ev} g x = chain-cut chain n k {tv} {args} {avs} {c} {σ} {ev} g x

-- ---------------------------------------------------------------------------
-- Of the code that runs: the real passes (Pipeline.realPasses), whose
-- versions are midVersions's.

module MidReal = MidSound realPasses refl refl refl refl refl refl refl refl refl refl

versions-real : ∀ (mcAt : Integer → MidCfg) (L : Integer → Set) (lookAt : ∀ e → List Block → L e) (pickAt : ∀ e → L e → Integer → HM.Maybe (Expr HT.× Cases)) (wcAt : Integer → List Block → WebCfg)
            (bcAt : Integer → List Block → LiveCfg) (kAt : Integer → List Block → AddrMap (List Integer)) f
              → midVersions (Versions.mOf realPasses mcAt L lookAt pickAt wcAt bcAt kAt f) (fBlocks (Versions.vB realPasses mcAt L lookAt pickAt wcAt bcAt kAt f))
              ≡ map fBlocks (Versions.vR realPasses mcAt L lookAt pickAt wcAt bcAt kAt f ∷ Versions.vC realPasses mcAt L lookAt pickAt wcAt bcAt kAt f
                             ∷ Versions.vD1 realPasses mcAt L lookAt pickAt wcAt bcAt kAt f ∷ Versions.vD2 realPasses mcAt L lookAt pickAt wcAt bcAt kAt f
                             ∷ Versions.vD3 realPasses mcAt L lookAt pickAt wcAt bcAt kAt f ∷ Versions.vD4 realPasses mcAt L lookAt pickAt wcAt bcAt kAt f
                             ∷ Versions.vD5 realPasses mcAt L lookAt pickAt wcAt bcAt kAt f ∷ [])
versions-real mcAt L lookAt pickAt wcAt bcAt kAt f = Versions.versions-eq realPasses mcAt L lookAt pickAt wcAt bcAt kAt f

tail-real : ∀ (mcAt : Integer → MidCfg) (L : Integer → Set) (lookAt : ∀ e → List Block → L e) (pickAt : ∀ e → L e → Integer → HM.Maybe (Expr HT.× Cases)) (wcAt : Integer → List Block → WebCfg)
            (bcAt : Integer → List Block → LiveCfg) (kAt : Integer → List Block → AddrMap (List Integer)) f
          → tailVersions (lookAt (fEntry f)) (pickAt (fEntry f)) (mcRowsOkF (mcAt (fEntry f))) (Versions.lfOf realPasses mcAt L lookAt pickAt wcAt bcAt kAt f)
                         (mcRets (mcAt (fEntry f))) (mcEntry (mcAt (fEntry f))) (fBlocks (Versions.vD5 realPasses mcAt L lookAt pickAt wcAt bcAt kAt f))
          ≡ map fBlocks (Versions.vD6 realPasses mcAt L lookAt pickAt wcAt bcAt kAt f ∷ Versions.vD7 realPasses mcAt L lookAt pickAt wcAt bcAt kAt f ∷ [])
tail-real mcAt L lookAt pickAt wcAt bcAt kAt f = Versions.tail-eq realPasses mcAt L lookAt pickAt wcAt bcAt kAt f

-- splitPointers's step, as the code that runs takes it (Webs.hs's
-- splitPointersB, websTry then orKeep)
webs-real : ∀ (mcAt : Integer → MidCfg) (L : Integer → Set) (lookAt : ∀ e → List Block → L e) (pickAt : ∀ e → L e → Integer → HM.Maybe (Expr HT.× Cases)) (wcAt : Integer → List Block → WebCfg)
            (bcAt : Integer → List Block → LiveCfg) (kAt : Integer → List Block → AddrMap (List Integer)) f
          → orKeep (fBlocks (Versions.vD7 realPasses mcAt L lookAt pickAt wcAt bcAt kAt f))
                   (websTry (mcRowsOkF (mcAt (fEntry f))) (Versions.lfOf realPasses mcAt L lookAt pickAt wcAt bcAt kAt f) (mcRets (mcAt (fEntry f)))
                            (wcAt (fEntry f) (fBlocks (Versions.vD7 realPasses mcAt L lookAt pickAt wcAt bcAt kAt f))) (fBlocks (Versions.vD7 realPasses mcAt L lookAt pickAt wcAt bcAt kAt f)))
          ≡ fBlocks (Versions.vD8 realPasses mcAt L lookAt pickAt wcAt bcAt kAt f)
webs-real mcAt L lookAt pickAt wcAt bcAt kAt f = refl

-- bound and prune, as the code that runs takes them (Decompile.hs's bs2)
pre-real : ∀ (mcAt : Integer → MidCfg) (L : Integer → Set) (lookAt : ∀ e → List Block → L e) (pickAt : ∀ e → L e → Integer → HM.Maybe (Expr HT.× Cases)) (wcAt : Integer → List Block → WebCfg)
            (bcAt : Integer → List Block → LiveCfg) (kAt : Integer → List Block → AddrMap (List Integer)) f
         → preVersion (bcAt (fEntry f) (fBlocks f)) (mcEntry (mcAt (fEntry f))) (kAt (fEntry f) (fBlocks f)) (fBlocks f)
         ≡ fBlocks (Versions.vB realPasses mcAt L lookAt pickAt wcAt bcAt kAt f)
pre-real mcAt L lookAt pickAt wcAt bcAt kAt f = refl
