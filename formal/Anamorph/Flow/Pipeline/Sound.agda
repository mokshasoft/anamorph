-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The pipeline theorem, of its steps from propagation to splitPointers:
-- of the code that runs
-- (Prop.propagateModes, Flow.FixCall's fixBlocks, Pipeline.preVersion, midVersions, tailVersions, websTry,
-- which Decompile.hs calls), each function with the configurations of its
-- entry. Each version is a program, each a map
-- of the first (`Versions`); each step keeps the meaning of the whole
-- program (its pass's theorem, of each function with its configuration,
-- where its guard lets it run); in sequence (Sem.Compose's Chain), from
-- the same caller the last version makes the same events as the first
-- and leaves the same memory (`mid-done`, `mid-cut`).
--
-- What is left are the premises: of the program's files and the
-- configurations (the model's laws), of each function where a guard lets
-- a pass run. Each step is given the function's own entry and results
-- (the versions are of the function, `fEntry`, `fRets`).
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
open import Anamorph.Flow.Bits.Live using (trimBits)
open import Anamorph.Flow.Bits.Step using (Flat)
open import Anamorph.Flow.Live using (dse)
open import Anamorph.Flow.Target using (lcAll; lcClobbers; lcSigs; LiveCfg; Sigs)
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
open import Anamorph.Flow.Pipeline.Trim using (module TrimStage)
open import Anamorph.Flow.Pipeline.Webs using (module WebsStage)
open import Anamorph.Flow.Webs using (WebCfg; webs)
open import Anamorph.Flow.Prop.Seeds using (NoDupK)
open import Anamorph.Flow.Rets using (retsKept)
open import Anamorph.Flow.Sem using (St; done; cut; regs; Floats; RegFile; Name)
open import Anamorph.Flow.Sem.CfgTr using (Names)
open import Anamorph.Flow.Sem.Compose using (Pass; Chain; back-clob; only; _▸_; chain-done; chain-cut)
open import Anamorph.Flow.Sem.Ends using (Back; backOf; Good; Program; SameEnd)
open import Anamorph.Flow.Sem.Graph using (fOut; module Graph)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.SameLink
open import Anamorph.Flow.Sep using (SepCfg; separate)
open import Anamorph.Flow.Sep.Link using (module SepLink)
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Prim.Names.Member using (_∈N_; In; keyed)
open import Anamorph.Flow.Pipeline.Versions using (module Versions) public
open import Anamorph.Flow.Pipeline.Tails using (module VersionsT; module TailsCfg)
open import Anamorph.Flow.Pipeline.Head using (propOf; prop-tgt; PropPrem; module PropStage)
open import Anamorph.Flow.Prop using (PropCfg) renaming (Env to PEnv)
open import Anamorph.Flow.Prop.Rel using (module Rels)
import Haskell.Prim as HPr
open import Anamorph.Flow.FixCall.Link using (fixF; fix-tgt; module FixLink)
open import Anamorph.Flow.Sem.Tails using (module TailsOf)

map-fuse : ∀ {A B C : Set} (h : B → C) (g : A → B) (k : A → C) → (∀ x → h (g x) ≡ k x) → ∀ xs → map h (map g xs) ≡ map k xs
map-fuse h g k e []       = refl
map-fuse h g k e (x ∷ xs) = cong₂ _∷_ (e x) (map-fuse h g k e xs)

-- ---------------------------------------------------------------------------
-- The theorem.

map-id : ∀ (xs : List Func) → xs ≡ map (λ f → f) xs
map-id []       = refl
map-id (x ∷ xs) = cong (x ∷_) (map-id xs)

-- The premises of MidSound's chain, as one value.
-- (The fields' types are parameters: Agda normalises a record's
-- fields, and these types unfold to whole programs.)
record RunPremR
  (T-gOk : Set)
  (T-tailsLift : Set)
  (T-pp : Set)
  (T-fnsP : T-pp → Set)
  (T-gP : Set)
  (T-sgO : Set)
  (T-namesB : Set)
  (T-factsB : T-namesB → Set)
  (T-premR : Set)
  (T-fnOK : Set₁)
  (T-premD1 : Set)
  (T-premD2 : Set)
  (T-prem4 : Set)
  (T-prem5 : Set)
  (T-prem6 : Set)
  (T-facts6 : T-prem6 → Set)
  (T-premT : Set)
  (T-premD7 : Set)
  (T-premD8 : Set) : Set₁ where
  field
    gOk : T-gOk
    tailsLift : T-tailsLift
    pp : T-pp
    fnsP : T-fnsP pp
    gP : T-gP
    sgO : T-sgO
    namesB : T-namesB
    factsB : T-factsB namesB
    premR : T-premR
    fnOK : T-fnOK
    premD1 : T-premD1
    premD2 : T-premD2
    prem4 : T-prem4
    prem5 : T-prem5
    prem6 : T-prem6
    facts6 : T-facts6 prem6
    premT : T-premT
    premD7 : T-premD7
    premD8 : T-premD8

module MidSound (ps : Passes)
  (eDse : psDse ps ≡ dse) (eSep : psSep ps ≡ separate) (eFold : psFold ps ≡ foldTemps)
  (eConst : psConst ps ≡ constBranches) (eThread : psThread ps ≡ threadJumps) (eConds : psConds ps ≡ foldConds)
  (eCases : psCases ps ≡ casesStep) (ePrune : psPrune ps ≡ pruneUnreachable) (eWebs : psWebs ps ≡ webs) (eBound : psBound ps ≡ boundStep) (eTrim : psTrim ps ≡ trimBits)
  {cp : ℕ} (F : Floats cp) (P : Proto) (E : Env cp)
  (cfgO cfgF : LiveCfg) (RFo : ℕ → RegFile cfgO) (RFf : ℕ → RegFile cfgF)
  (FOo : FloatsOK cfgO F) (FOf : FloatsOK cfgF F)
  (mcAt : Integer → MidCfg) (L : Integer → Set) (lookAt : ∀ e → List Block → L e) (pickAt : ∀ e → L e → Integer → HM.Maybe (Expr HT.× Cases))
  (wcAt : Integer → List Block → WebCfg) (bcAt : Integer → List Block → LiveCfg) (kAt : Integer → List Block → AddrMap (List Integer))
  -- the functions as framePass gives them (Decompile.hs's bs1),
  -- propagation's configuration and seeds (the analysis's), and each
  -- target's parameters (fixCall's)
  (progLift : List Func) (pc : PropCfg) (seedsOf : Func → AddrMap PEnv) (sigs : Sigs)
  -- of the program's files: the stack pointer a machine register, not the
  -- core's own; a call's results registers of the file; names parts of
  -- themselves
  (spMachO : regName (pSp P) ∈N lcAll cfgO) (spMachF : regName (pSp P) ∈N lcAll cfgF)
  (spNV : pVirtual P (regName (pSp P)) ≡ False)
  (raO : ResRegsOf cfgO) (raF : ResRegsOf cfgF)
  (selfPartO : SelfPart cfgO) (selfPartF : SelfPart cfgF) where
  open Versions ps mcAt L lookAt pickAt wcAt bcAt kAt public

  -- propagation's (Decompile.hs's bs2p), then fixCall's (bs2r): the first
  -- version
  progPre : List Func
  progPre = map (propOf pc seedsOf) progLift

  prog0 : List Func
  prog0 = map (fixF sigs) progPre

  progB progR progC progD1 progD2 progD3 progD4 progD5 progD6 progT progD7 progD8 : List Func
  progB  = map vB prog0
  progR  = map vR prog0
  progC  = map vC prog0
  progD1 = map vD1 prog0
  progD2 = map vD2 prog0
  progD3 = map vD3 prog0
  progD4 = map vD4 prog0
  progD5 = map vD5 prog0
  progD6 = map vD6 prog0
  progT  = map vT prog0
  progD7 = map vD7 prog0
  progD8 = map vD8 prog0

  -- (the first version's function at an entry)
  BaseAt : Integer → HM.Maybe Func
  BaseAt a = lookupM a (keyed fEntry (λ f → f) prog0)

  -- separation's configuration, by the entry
  scOf : Func → SepCfg
  scOf f = mcSep (mOf f)

  -- the files' laws (of the model: Pipeline.Model)
  module Files (okOF : ∀ k ρ → RegFile.Ok (RFo k) ρ → RegFile.Ok (RFf k) ρ)
           (okMixF : ∀ k (S : Name → Bool) ρ₁ ρ₂ → RegFile.Ok (RFf k) ρ₁ → RegFile.Ok (RFf k) ρ₂ → RegFile.Ok (RFf k) (λ m → DB.if S m then ρ₁ m else ρ₂ m))
           (allSub : ∀ n → n ∈N lcAll cfgF → n ∈N lcAll cfgO)
           (clobOF : ∀ c → lcClobbers cfgO c ≡ lcClobbers cfgF c)
           (listedF : ∀ c n → Prog.clobB cfgF F RFf P E progC c n ≡ True → elem n (lcClobbers cfgF c) ≡ True)
           (touchF : ∀ c n → Prog.touchB cfgF F RFf P E progC c n ≡ True → elem n (lcClobbers cfgF c) ≡ True)
           (clobFitF : ∀ k c m → In m (lcClobbers cfgF c) → RegFile.Fits (RFf k) (Prog.clobReg cfgF F RFf P E progC m))
           (wFrameF : ∀ k r v ρ n → (n ≡ regName r → ⊥) → RegFile.write (RFf k) r v ρ n ≡ ρ n)
           (listed8 : ∀ c n → Prog.touchB cfgF F RFf P E progD8 c n ≡ True → elem n (lcClobbers cfgF c) ≡ True)
           (flatF : ∀ k → Flat cfgF (RFf k)) where
    sepF′ : (Func → SepCfg) → Func → Func
    sepF′ = SepLink.Linked.sepF F P E progR progC cfgO cfgF RFo RFf okOF okMixF allSub clobOF listedF touchF clobFitF selfPartF

    sep-eq : progC ≡ map (sepF′ scOf) progR
    sep-at : ∀ x → sepF′ scOf (vR x) ≡ vC x
    sep-at x = cong (λ S → MkFunc (fEntry (vR x)) (S (scOf (vR x)) (fBlocks (vR x))) (fRets (vR x))) (sym eSep)

    sep-eq = sym (map-fuse (sepF′ scOf) vR vC sep-at prog0)

    -- What the chain asks: of the caller (G), the program, and each pass's premises.
    RunPrem : Good → Set₁
    RunPrem G = RunPremR
      (∀ k σ (args : List Reg) (avs : List ℕ) → G k σ args avs → RegFile.Ok (RFf k) (regs σ))
      -- the first version's tail calls return at least what their
      -- callers return (Sem.Tails): so every version's (Pipeline.Tails)
      (TailsOf.Of.TailsOK cfgO F RFo P E progLift)
      -- propagation's premises: of the configuration, of each
      -- function's code, and of its callers (machine registers)
      (PropPrem cfgO F RFo P E progLift progPre pc selfPartO spMachO spNV FOo)
      (λ pp → PropStage.FnsOK cfgO F RFo P E progLift progPre pc selfPartO spMachO spNV FOo pp)
      (∀ k σ (args : List Reg) (avs : List ℕ) → G k σ args avs
        → Prog.OkAt cfgO F RFo P E progLift k (regs σ) × (∀ r → In r args → Rels.Fresh cfgO pc F (RFo 0) (regName r) → HPr.⊥))
      -- the call rule's signatures, fixCall's
      (lcSigs cfgO ≡ sigs)
      -- each pass's premises, of each function, where its guard lets it run
      (∀ tv f → BaseAt (+ tv) ≡ HM.Just f → Names cfgO (bcOf f))
      (λ namesB → ∀ tv f (e : BaseAt (+ tv) ≡ HM.Just f) → ∀ n b → In b (fBlocks f) → ∀ s → In s (bStmts b)
                → BoundStage.Fn.Facts cfgO F RFo P E FOo prog0 progB spMachO spNV selfPartO tv f (bcOf f) (namesB tv f e) n s)
      (∀ tv f → BaseAt (+ tv) ≡ HM.Just f → (mcRowsOkR (mOf f) && retsKept (mcLiveR (mOf f)) (fRets f) (fBlocks (vB f))) ≡ True
        → DseStage.DsePrem cfgO F RFo P E FOo progB progR spMachO spNV raO selfPartO tv (vB f) (mcLiveR (mOf f)))
      (∀ tv f → lookupM (+ tv) (Prog.byEntry cfgO F RFo P E progR) ≡ HM.Just f
        → SepLink.Linked.SepFn F P E progR progC cfgO cfgF RFo RFf okOF okMixF allSub clobOF listedF touchF clobFitF selfPartF tv (scOf f) f)
      (∀ tv f → BaseAt (+ tv) ≡ HM.Just f → (mcRowsOkF (mOf f) && retsKept (lfOf f) (fRets f) (fBlocks (vC f))) ≡ True
        → DseStage.DsePrem cfgF F RFf P E FOf progC progD1 spMachF spNV raF selfPartF tv (vC f) (lfOf f))
      (∀ tv f → BaseAt (+ tv) ≡ HM.Just f → (mcRowsOkF (mOf f) && retsKept (lfOf f) (fRets f) (fBlocks (vD1 f))) ≡ True
        → FoldStage.FoldPrem cfgF F RFf P E FOf progD1 progD2 spMachF spNV selfPartF tv (vD1 f) (fcOf f) × Names cfgF (lfOf f))
      (∀ tv f → BaseAt (+ tv) ≡ HM.Just f → CondsT (fBlocks (vD3 f)))
      (∀ tv f → BaseAt (+ tv) ≡ HM.Just f → NoDupK bStart (fBlocks (vD4 f)) × CondsT (fBlocks (vD4 f)))
      (∀ tv f → BaseAt (+ tv) ≡ HM.Just f → CasesStage.CasesPrem cfgF F RFf P E FOf progD5 progD6 spMachF spNV selfPartF tv (vD5 f) (lfOf f))
      (λ prem6 → ∀ tv f (e : BaseAt (+ tv) ≡ HM.Just f) → ∀ bs → CasesStage.Fn.Reach cfgF F RFf P E FOf progD5 progD6 spMachF spNV selfPartF tv (vD5 f) (lfOf f) (prem6 tv f e) bs
               → ∀ n b → In b bs → ∀ s → In s (bStmts b) → CasesStage.Fn.Facts cfgF F RFf P E FOf progD5 progD6 spMachF spNV selfPartF tv (vD5 f) (lfOf f) (prem6 tv f e) n s)
      (∀ tv f → BaseAt (+ tv) ≡ HM.Just f → (mcRowsOkF (mOf f) && retsKept (lfOf f) (fRets f) (fBlocks (vD6 f))) ≡ True
        → DseStage.DsePrem cfgF F RFf P E FOf progD6 progT spMachF spNV raF selfPartF tv (vD6 f) (lfOf f))
      (∀ tv f → BaseAt (+ tv) ≡ HM.Just f → (mcRowsOkF (mOf f) && retsKept (lfOf f) (fRets f) (fBlocks (vT f))) ≡ True
        → DseStage.DsePrem cfgF F RFf P E FOf progT progD7 spMachF spNV raF selfPartF tv (vT f) (lfOf f))
      (∀ tv f → BaseAt (+ tv) ≡ HM.Just f → (mcRowsOkF (mOf f) && retsKept (lfOf f) (fRets f) (fBlocks (vD7 f))) ≡ True
        → WebsStage.WebPrem cfgF F RFf P E progD7 progD8 selfPartF wFrameF listed8 spMachF spNV tv (vD7 f) (lfOf f) (wcOf f))

    module Run (G : Good) (prem : RunPrem G) where
      open RunPremR prem

      -- the registers a call gives back: the convention's, which the two
      -- configurations clobber alike
      B : Back
      B = backOf cfgO

      -- a version of the program, over the machine's registers and, after
      -- separation, over its variables
      O N : List Func → Program
      O = Prog.callsAt cfgO F RFo P E
      N = Prog.callsAt cfgF F RFf P E

      open VersionsT ps eDse eSep eFold eConst eThread eConds eCases ePrune eWebs eBound eTrim mcAt L lookAt pickAt wcAt bcAt kAt
        using (aB; aR; aC; aD1; aD2; aD3; aD4; aD5; aD6; aT; aD7)

      tailsPre : TailsOf.Of.TailsOK cfgO F RFo P E progPre
      tailsPre = TailsOf.Mapped.tails-map cfgO F RFo P E progLift (propOf pc seedsOf) (λ _ → refl) (λ _ → refl) (prop-tgt pc seedsOf) tailsLift

      tsP : SameLink.TailSub cfgO F RFo P E progLift progPre spMachO spNV
      tsP {n} {tv} {f} {σ} {e} {a} {σ1} = TailsOf.Of.tail-sub cfgO F RFo P E progLift tailsLift {n} {tv} {f} {σ} {e} {a} {σ1}

      pP : Pass G B (O progLift) (O progPre)
      pP = PropStage.propPass cfgO F RFo P E progLift progPre pc selfPartO spMachO spNV FOo pp seedsOf refl fnsP
             (λ {n} {tv} {f} {σ} {e} {a} {σ1} → tsP {n} {tv} {f} {σ} {e} {a} {σ1}) G B (back-clob cfgO cfgO (λ _ → refl)) gP

      tails0 : TailsOf.Of.TailsOK cfgO F RFo P E prog0
      tails0 = TailsOf.Mapped.tails-map cfgO F RFo P E progPre (fixF sigs) (λ _ → refl) (λ _ → refl) (fix-tgt sigs) tailsPre

      tsX : SameLink.TailSub cfgO F RFo P E progPre prog0 spMachO spNV
      tsX {n} {tv} {f} {σ} {e} {a} {σ1} = TailsOf.Of.tail-sub cfgO F RFo P E progPre tailsPre {n} {tv} {f} {σ} {e} {a} {σ1}

      pX : Pass G B (O progPre) (O prog0)
      pX = FixLink.FixWhole.asPass cfgO F RFo P E progPre prog0 spMachO spNV sigs sgO refl (λ {n} {tv} {f} {σ} {e} {a} {σ1} → tsX {n} {tv} {f} {σ} {e} {a} {σ1}) G B

      tails0F : TailsOf.Of.TailsOK cfgF F RFf P E prog0
      tails0F = TailsCfg.tails-cfg cfgO cfgF F RFo RFf P E (clobOF (Std [])) prog0 tails0

      tsB : SameLink.TailSub cfgO F RFo P E prog0 progB spMachO spNV
      tsB {n} {tv} {f} {σ} {e} {a} {σ1} = TailsOf.Of.tail-sub cfgO F RFo P E prog0 tails0 {n} {tv} {f} {σ} {e} {a} {σ1}
      tsR : SameLink.TailSub cfgO F RFo P E progB progR spMachO spNV
      tsR {n} {tv} {f} {σ} {e} {a} {σ1} = TailsOf.Of.tail-sub cfgO F RFo P E progB (TailsOf.Mapped.tails-map cfgO F RFo P E prog0 vB (λ _ → refl) (λ _ → refl) aB tails0) {n} {tv} {f} {σ} {e} {a} {σ1}
      tsC : SameLink.TailSub cfgO F RFo P E progR progC spMachO spNV
      tsC {n} {tv} {f} {σ} {e} {a} {σ1} = TailsOf.Of.tail-sub cfgO F RFo P E progR (TailsOf.Mapped.tails-map cfgO F RFo P E prog0 vR (λ _ → refl) (λ _ → refl) aR tails0) {n} {tv} {f} {σ} {e} {a} {σ1}
      tsD1 : SameLink.TailSub cfgF F RFf P E progC progD1 spMachF spNV
      tsD1 {n} {tv} {f} {σ} {e} {a} {σ1} = TailsOf.Of.tail-sub cfgF F RFf P E progC (TailsOf.Mapped.tails-map cfgF F RFf P E prog0 vC (λ _ → refl) (λ _ → refl) aC tails0F) {n} {tv} {f} {σ} {e} {a} {σ1}
      tsD2 : SameLink.TailSub cfgF F RFf P E progD1 progD2 spMachF spNV
      tsD2 {n} {tv} {f} {σ} {e} {a} {σ1} = TailsOf.Of.tail-sub cfgF F RFf P E progD1 (TailsOf.Mapped.tails-map cfgF F RFf P E prog0 vD1 (λ _ → refl) (λ _ → refl) aD1 tails0F) {n} {tv} {f} {σ} {e} {a} {σ1}
      tsD3 : SameLink.TailSub cfgF F RFf P E progD2 progD3 spMachF spNV
      tsD3 {n} {tv} {f} {σ} {e} {a} {σ1} = TailsOf.Of.tail-sub cfgF F RFf P E progD2 (TailsOf.Mapped.tails-map cfgF F RFf P E prog0 vD2 (λ _ → refl) (λ _ → refl) aD2 tails0F) {n} {tv} {f} {σ} {e} {a} {σ1}
      tsD4 : SameLink.TailSub cfgF F RFf P E progD3 progD4 spMachF spNV
      tsD4 {n} {tv} {f} {σ} {e} {a} {σ1} = TailsOf.Of.tail-sub cfgF F RFf P E progD3 (TailsOf.Mapped.tails-map cfgF F RFf P E prog0 vD3 (λ _ → refl) (λ _ → refl) aD3 tails0F) {n} {tv} {f} {σ} {e} {a} {σ1}
      tsD5 : SameLink.TailSub cfgF F RFf P E progD4 progD5 spMachF spNV
      tsD5 {n} {tv} {f} {σ} {e} {a} {σ1} = TailsOf.Of.tail-sub cfgF F RFf P E progD4 (TailsOf.Mapped.tails-map cfgF F RFf P E prog0 vD4 (λ _ → refl) (λ _ → refl) aD4 tails0F) {n} {tv} {f} {σ} {e} {a} {σ1}
      tsD6 : SameLink.TailSub cfgF F RFf P E progD5 progD6 spMachF spNV
      tsD6 {n} {tv} {f} {σ} {e} {a} {σ1} = TailsOf.Of.tail-sub cfgF F RFf P E progD5 (TailsOf.Mapped.tails-map cfgF F RFf P E prog0 vD5 (λ _ → refl) (λ _ → refl) aD5 tails0F) {n} {tv} {f} {σ} {e} {a} {σ1}
      tsT : SameLink.TailSub cfgF F RFf P E progD6 progT spMachF spNV
      tsT {n} {tv} {f} {σ} {e} {a} {σ1} = TailsOf.Of.tail-sub cfgF F RFf P E progD6 (TailsOf.Mapped.tails-map cfgF F RFf P E prog0 vD6 (λ _ → refl) (λ _ → refl) aD6 tails0F) {n} {tv} {f} {σ} {e} {a} {σ1}
      tsD7 : SameLink.TailSub cfgF F RFf P E progT progD7 spMachF spNV
      tsD7 {n} {tv} {f} {σ} {e} {a} {σ1} = TailsOf.Of.tail-sub cfgF F RFf P E progT (TailsOf.Mapped.tails-map cfgF F RFf P E prog0 vT (λ _ → refl) (λ _ → refl) aT tails0F) {n} {tv} {f} {σ} {e} {a} {σ1}
      tsD8 : SameLink.TailSub cfgF F RFf P E progD7 progD8 spMachF spNV
      tsD8 {n} {tv} {f} {σ} {e} {a} {σ1} = TailsOf.Of.tail-sub cfgF F RFf P E progD7 (TailsOf.Mapped.tails-map cfgF F RFf P E prog0 vD7 (λ _ → refl) (λ _ → refl) aD7 tails0F) {n} {tv} {f} {σ} {e} {a} {σ1}

      pB : Pass G B (O prog0) (O progB)
      pB = BoundStage.PrePass.prePass cfgO F RFo P E FOo prog0 progB spMachO spNV selfPartO ps eBound ePrune
             prog0 (λ f → f) (λ _ → refl) bcOf fEntry kOf (map-id prog0) refl
             (λ {n} {tv} {f} {σ} {e} {a} {σ1} → tsB {n} {tv} {f} {σ} {e} {a} {σ1}) (λ _ _ _ → refl) namesB factsB G B

      pR : Pass G B (O progB) (O progR)
      pR = DseStage.DsePass.dsePass cfgO F RFo P E FOo progB progR spMachO spNV raO selfPartO (psDse ps) eDse
             prog0 vB (λ _ → refl) (λ f → mcRowsOkR (mOf f)) (λ f → mcLiveR (mOf f)) fRets refl refl
             (λ {n} {tv} {f} {σ} {e} {a} {σ1} → tsR {n} {tv} {f} {σ} {e} {a} {σ1}) (λ _ _ _ → refl) premR G B

      pC : Pass G B (O progR) (N progC)
      pC = SepLink.Linked.Whole.asPass F P E progR progC cfgO cfgF RFo RFf okOF okMixF allSub clobOF listedF touchF clobFitF selfPartF
             scOf sep-eq fnOK (λ {n} {tv} {f} {σ} {e} {a} {σ1} → tsC {n} {tv} {f} {σ} {e} {a} {σ1}) G B (back-clob cfgO cfgF clobOF) gOk

      pD1 : Pass G B (N progC) (N progD1)
      pD1 = DseStage.DsePass.dsePass cfgF F RFf P E FOf progC progD1 spMachF spNV raF selfPartF (psDse ps) eDse
              prog0 vC (λ _ → refl) (λ f → mcRowsOkF (mOf f)) lfOf fRets refl refl
              (λ {n} {tv} {f} {σ} {e} {a} {σ1} → tsD1 {n} {tv} {f} {σ} {e} {a} {σ1}) (λ _ _ _ → refl) premD1 G B

      pD2 : Pass G B (N progD1) (N progD2)
      pD2 = FoldStage.FoldPass.foldPass cfgF F RFf P E FOf progD1 progD2 spMachF spNV selfPartF (psFold ps) eFold
              prog0 vD1 (λ _ → refl) (λ f → mcRowsOkF (mOf f)) lfOf fcOf fRets refl refl
              (λ {n} {tv} {f} {σ} {e} {a} {σ1} → tsD2 {n} {tv} {f} {σ} {e} {a} {σ1}) (λ _ _ _ → refl) premD2 G B

      pD3 : Pass G B (N progD2) (N progD3)
      pD3 = CtrlStage.CtrlPass.ctrlPass cfgF F RFf P E FOf progD2 progD3 spMachF spNV (psConst ps) prog0 vD2 (λ _ → refl) fEntry refl refl
              (λ {n} {tv} {f} {σ} {e} {a} {σ1} → tsD3 {n} {tv} {f} {σ} {e} {a} {σ1}) (λ _ _ _ → refl) (CtrlStage.ConstPrem cfgF F RFf P E FOf progD2 progD3 spMachF spNV) (λ _ _ _ → tt)
              (CtrlStage.thm-via cfgF F RFf P E FOf progD2 progD3 spMachF spNV (psConst ps) constBranches eConst (CtrlStage.ConstPrem cfgF F RFf P E FOf progD2 progD3 spMachF spNV) (CtrlStage.const-thm cfgF F RFf P E FOf progD2 progD3 spMachF spNV)) G B

      pD4 : Pass G B (N progD3) (N progD4)
      pD4 = CtrlStage.CtrlPass.ctrlPass cfgF F RFf P E FOf progD3 progD4 spMachF spNV (psThread ps) prog0 vD3 (λ _ → refl) fEntry refl refl
              (λ {n} {tv} {f} {σ} {e} {a} {σ1} → tsD4 {n} {tv} {f} {σ} {e} {a} {σ1}) (λ _ _ _ → refl) (CtrlStage.ThreadPrem cfgF F RFf P E FOf progD3 progD4 spMachF spNV) prem4
              (CtrlStage.thm-via cfgF F RFf P E FOf progD3 progD4 spMachF spNV (psThread ps) threadJumps eThread (CtrlStage.ThreadPrem cfgF F RFf P E FOf progD3 progD4 spMachF spNV) (CtrlStage.thread-thm cfgF F RFf P E FOf progD3 progD4 spMachF spNV)) G B

      pD5 : Pass G B (N progD4) (N progD5)
      pD5 = CtrlStage.CtrlPass.ctrlPass cfgF F RFf P E FOf progD4 progD5 spMachF spNV (psConds ps) prog0 vD4 (λ _ → refl) fEntry refl refl
              (λ {n} {tv} {f} {σ} {e} {a} {σ1} → tsD5 {n} {tv} {f} {σ} {e} {a} {σ1}) (λ _ _ _ → refl) (CtrlStage.FoldPrem cfgF F RFf P E FOf progD4 progD5 spMachF spNV) prem5
              (CtrlStage.thm-via cfgF F RFf P E FOf progD4 progD5 spMachF spNV (psConds ps) foldConds eConds (CtrlStage.FoldPrem cfgF F RFf P E FOf progD4 progD5 spMachF spNV) (CtrlStage.fold-thm cfgF F RFf P E FOf progD4 progD5 spMachF spNV)) G B

      pD6 : Pass G B (N progD5) (N progD6)
      pD6 = CasesStage.CasesPass.casesPass cfgF F RFf P E FOf progD5 progD6 spMachF spNV selfPartF ps eCases ePrune
              (λ f → L (fEntry f)) (λ f → lookAt (fEntry f)) (λ f → pickAt (fEntry f))
              prog0 vD5 (λ _ → refl) (λ f → mcRowsOkF (mOf f)) lfOf fRets fEntry refl refl
              (λ {n} {tv} {f} {σ} {e} {a} {σ1} → tsD6 {n} {tv} {f} {σ} {e} {a} {σ1}) (λ _ _ _ → refl) (λ _ _ _ → refl) prem6 facts6 G B

      pT : Pass G B (N progD6) (N progT)
      pT = TrimStage.TrimPass.trimPass cfgF F RFf P E FOf progD6 progT spMachF spNV raF selfPartF flatF (psTrim ps) eTrim
              prog0 vD6 (λ _ → refl) (λ f → mcRowsOkF (mOf f)) lfOf fRets refl refl
              (λ {n} {tv} {f} {σ} {e} {a} {σ1} → tsT {n} {tv} {f} {σ} {e} {a} {σ1}) (λ _ _ _ → refl) premT G B

      pD7 : Pass G B (N progT) (N progD7)
      pD7 = DseStage.DsePass.dsePass cfgF F RFf P E FOf progT progD7 spMachF spNV raF selfPartF (psDse ps) eDse
              prog0 vT (λ _ → refl) (λ f → mcRowsOkF (mOf f)) lfOf fRets refl refl
              (λ {n} {tv} {f} {σ} {e} {a} {σ1} → tsD7 {n} {tv} {f} {σ} {e} {a} {σ1}) (λ _ _ _ → refl) premD7 G B

      pD8 : Pass G B (N progD7) (N progD8)
      pD8 = WebsStage.WebsPass.websPass cfgF F RFf P E progD7 progD8 selfPartF wFrameF listed8 spMachF spNV ps eWebs
              prog0 vD7 (λ _ → refl) (λ f → mcRowsOkF (mOf f)) lfOf fRets wcOf refl refl
              (λ {n} {tv} {f} {σ} {e} {a} {σ1} → tsD8 {n} {tv} {f} {σ} {e} {a} {σ1}) (λ _ _ _ → refl) premD8 G B

      chain : Chain G B (O progLift) (N progD8)
      chain = pP ▸ (pX ▸ (pB ▸ (pR ▸ (pC ▸ (pD1 ▸ (pD2 ▸ (pD3 ▸ (pD4 ▸ (pD5 ▸ (pD6 ▸ (pT ▸ (pD7 ▸ only pD8))))))))))))

      -- From the same caller, the last version makes the same events as
      -- the first, and ends the same (memory, and what the call gives
      -- back); where the first's call is
      -- cut, so is the last's.
      mid-done : ∀ n k {tv args avs c σ σ′ ev} → G k σ args avs
               → done (Prog.callsAt cfgO F RFo P E progLift n k) tv args avs c σ σ′ ev
               → Σ St (λ ρ′ → done (Prog.callsAt cfgF F RFf P E progD8 n k) tv args avs c σ ρ′ ev × SameEnd B c σ′ ρ′)
      mid-done n k {tv} {args} {avs} {c} {σ} {σ′} {ev} g d = chain-done chain n k {tv} {args} {avs} {c} {σ} {σ′} {ev} g d

      mid-cut : ∀ n k {tv args avs c σ ev} → G k σ args avs
              → cut (Prog.callsAt cfgO F RFo P E progLift n k) tv args avs c σ ev → cut (Prog.callsAt cfgF F RFf P E progD8 n k) tv args avs c σ ev
      mid-cut n k {tv} {args} {avs} {c} {σ} {ev} g x = chain-cut chain n k {tv} {args} {avs} {c} {σ} {ev} g x

-- ---------------------------------------------------------------------------
-- Of the code that runs: the real passes (Pipeline.realPasses), whose
-- versions are midVersions's.

module MidReal = MidSound realPasses refl refl refl refl refl refl refl refl refl refl refl

versions-real : ∀ (mcAt : Integer → MidCfg) (L : Integer → Set) (lookAt : ∀ e → List Block → L e) (pickAt : ∀ e → L e → Integer → HM.Maybe (Expr HT.× Cases)) (wcAt : Integer → List Block → WebCfg)
            (bcAt : Integer → List Block → LiveCfg) (kAt : Integer → List Block → AddrMap (List Integer)) f
              → midVersions (Versions.mOf realPasses mcAt L lookAt pickAt wcAt bcAt kAt f) (fRets f) (fEntry f) (fBlocks (Versions.vB realPasses mcAt L lookAt pickAt wcAt bcAt kAt f))
              ≡ map fBlocks (Versions.vR realPasses mcAt L lookAt pickAt wcAt bcAt kAt f ∷ Versions.vC realPasses mcAt L lookAt pickAt wcAt bcAt kAt f
                             ∷ Versions.vD1 realPasses mcAt L lookAt pickAt wcAt bcAt kAt f ∷ Versions.vD2 realPasses mcAt L lookAt pickAt wcAt bcAt kAt f
                             ∷ Versions.vD3 realPasses mcAt L lookAt pickAt wcAt bcAt kAt f ∷ Versions.vD4 realPasses mcAt L lookAt pickAt wcAt bcAt kAt f
                             ∷ Versions.vD5 realPasses mcAt L lookAt pickAt wcAt bcAt kAt f ∷ [])
versions-real mcAt L lookAt pickAt wcAt bcAt kAt f = Versions.versions-eq realPasses mcAt L lookAt pickAt wcAt bcAt kAt f

tail-real : ∀ (mcAt : Integer → MidCfg) (L : Integer → Set) (lookAt : ∀ e → List Block → L e) (pickAt : ∀ e → L e → Integer → HM.Maybe (Expr HT.× Cases)) (wcAt : Integer → List Block → WebCfg)
            (bcAt : Integer → List Block → LiveCfg) (kAt : Integer → List Block → AddrMap (List Integer)) f
          → tailVersions (lookAt (fEntry f)) (pickAt (fEntry f)) (mcRowsOkF (mcAt (fEntry f))) (Versions.lfOf realPasses mcAt L lookAt pickAt wcAt bcAt kAt f)
                         (fRets f) (fEntry f) (fBlocks (Versions.vD5 realPasses mcAt L lookAt pickAt wcAt bcAt kAt f))
          ≡ map fBlocks (Versions.vD6 realPasses mcAt L lookAt pickAt wcAt bcAt kAt f ∷ Versions.vT realPasses mcAt L lookAt pickAt wcAt bcAt kAt f
                         ∷ Versions.vD7 realPasses mcAt L lookAt pickAt wcAt bcAt kAt f ∷ [])
tail-real mcAt L lookAt pickAt wcAt bcAt kAt f = Versions.tail-eq realPasses mcAt L lookAt pickAt wcAt bcAt kAt f

-- splitPointers's step, as the code that runs takes it (Webs.hs's
-- splitPointersB, websTry then orKeep)
webs-real : ∀ (mcAt : Integer → MidCfg) (L : Integer → Set) (lookAt : ∀ e → List Block → L e) (pickAt : ∀ e → L e → Integer → HM.Maybe (Expr HT.× Cases)) (wcAt : Integer → List Block → WebCfg)
            (bcAt : Integer → List Block → LiveCfg) (kAt : Integer → List Block → AddrMap (List Integer)) f
          → orKeep (fBlocks (Versions.vD7 realPasses mcAt L lookAt pickAt wcAt bcAt kAt f))
                   (websTry (mcRowsOkF (mcAt (fEntry f))) (Versions.lfOf realPasses mcAt L lookAt pickAt wcAt bcAt kAt f) (fRets f)
                            (wcAt (fEntry f) (fBlocks (Versions.vD7 realPasses mcAt L lookAt pickAt wcAt bcAt kAt f))) (fBlocks (Versions.vD7 realPasses mcAt L lookAt pickAt wcAt bcAt kAt f)))
          ≡ fBlocks (Versions.vD8 realPasses mcAt L lookAt pickAt wcAt bcAt kAt f)
webs-real mcAt L lookAt pickAt wcAt bcAt kAt f = refl

-- bound and prune, as the code that runs takes them (Decompile.hs's bs2)
pre-real : ∀ (mcAt : Integer → MidCfg) (L : Integer → Set) (lookAt : ∀ e → List Block → L e) (pickAt : ∀ e → L e → Integer → HM.Maybe (Expr HT.× Cases)) (wcAt : Integer → List Block → WebCfg)
            (bcAt : Integer → List Block → LiveCfg) (kAt : Integer → List Block → AddrMap (List Integer)) f
         → preVersion (bcAt (fEntry f) (fBlocks f)) (fEntry f) (kAt (fEntry f) (fBlocks f)) (fBlocks f)
         ≡ fBlocks (Versions.vB realPasses mcAt L lookAt pickAt wcAt bcAt kAt f)
pre-real mcAt L lookAt pickAt wcAt bcAt kAt f = refl
