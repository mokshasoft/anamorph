-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The passes after framePass as one chain, of any program given them:
-- Pipeline/Sound.agda's MidSound, what it asks
-- bundled: the passes, their configuration and files (`MidIn`), and the
-- files' laws and the passes' premises of the program (`MidPrem`).
-- Pipeline/FrameWhole.agda appends it to framePass's (`whole-mid`).
-- (Bundled, as MidSound applied there copies its definitions with some
-- sixty arguments each. The records are generic in the types that name
-- the program: Agda normalises a record's fields, and those unfold to
-- whole programs.)
module Anamorph.Flow.Pipeline.FrameMid where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; proj₁; proj₂)
open import Data.Empty using (⊥)
import Data.Bool.Base as DB
open import Relation.Binary.PropositionalEquality using (_≡_)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names using (AddrMap)
open import Anamorph.Prim.Names.Member using (_∈N_; In)
open import Anamorph.Flow.Target using (lcAll; lcClobbers; LiveCfg; Sigs)
open import Anamorph.Flow.Live.Back using (ResRegsOf)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Sem using (Floats; RegFile; Name)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Pipeline.Sound using (module MidSound)
open import Anamorph.Flow.Cases using (casesStep)
open import Anamorph.Flow.Control using (constBranches; threadJumps; foldConds; pruneUnreachable)
open import Anamorph.Flow.Fold using (foldTemps)
open import Anamorph.Flow.Bits.Live using (trimBits)
open import Anamorph.Flow.Bits.Step using (Flat)
open import Anamorph.Flow.Live using (dse)
open import Anamorph.Flow.Pipeline
open import Anamorph.Flow.Bound using (boundStep)
open import Anamorph.Flow.Webs using (WebCfg; webs)
open import Anamorph.Flow.Sep using (separate)
open import Anamorph.Flow.Prop using (PropCfg) renaming (Env to PEnv)
open import Anamorph.Flow.Sem.Compose using (Chain)
open import Anamorph.Flow.Sem.Ends using (backOf; Good; Program)

-- Each pass the one that runs.
record RunsR
  (T-eDse : Set)
  (T-eSep : Set)
  (T-eFold : Set)
  (T-eConst : Set)
  (T-eThread : Set)
  (T-eConds : Set)
  (T-eCases : Set)
  (T-ePrune : Set)
  (T-eWebs : Set)
  (T-eBound : Set)
  (T-eTrim : Set) : Set where
  field
    eDse : T-eDse
    eSep : T-eSep
    eFold : T-eFold
    eConst : T-eConst
    eThread : T-eThread
    eConds : T-eConds
    eCases : T-eCases
    ePrune : T-ePrune
    eWebs : T-eWebs
    eBound : T-eBound
    eTrim : T-eTrim

Runs : Passes → Set
Runs ps = RunsR
  (psDse ps ≡ dse)
  (psSep ps ≡ separate)
  (psFold ps ≡ foldTemps)
  (psConst ps ≡ constBranches)
  (psThread ps ≡ threadJumps)
  (psConds ps ≡ foldConds)
  (psCases ps ≡ casesStep)
  (psPrune ps ≡ pruneUnreachable)
  (psWebs ps ≡ webs)
  (psBound ps ≡ boundStep)
  (psTrim ps ≡ trimBits)

-- The passes, the configuration and files of the register model after
-- separation, and what each pass is given.
record MidInR (T-runs : Passes → Set) {cp : ℕ} (F : Floats cp) (P : Proto) : Set₁ where
  field
    ps      : Passes
    runs    : T-runs ps
    cfgF    : LiveCfg
    RFf     : ℕ → RegFile cfgF
    FOf     : FloatsOK cfgF F
    mcAt    : Integer → MidCfg
    L       : Integer → Set
    lookAt  : ∀ e → List Block → L e
    pickAt  : ∀ e → L e → Integer → HM.Maybe (Expr HT.× Cases)
    wcAt    : Integer → List Block → WebCfg
    bcAt    : Integer → List Block → LiveCfg
    kAt     : Integer → List Block → AddrMap (List Integer)
    pc      : PropCfg
    seedsOf : Func → AddrMap PEnv
    sigs    : Sigs
    spMachF : regName (pSp P) ∈N lcAll cfgF
    raF     : ResRegsOf cfgF
    selfPartF : SelfPart cfgF

MidIn : {cp : ℕ} (F : Floats cp) (P : Proto) → Set₁
MidIn F P = MidInR Runs F P

-- The files' laws, as one value.
record FilesR
  (T-okOF : Set)
  (T-okMixF : Set)
  (T-allSub : Set)
  (T-clobOF : Set)
  (T-listedF : Set)
  (T-touchF : Set)
  (T-clobFitF : Set)
  (T-wFrameF : Set)
  (T-listed8 : Set)
  (T-flatF : Set) : Set where
  field
    okOF : T-okOF
    okMixF : T-okMixF
    allSub : T-allSub
    clobOF : T-clobOF
    listedF : T-listedF
    touchF : T-touchF
    clobFitF : T-clobFitF
    wFrameF : T-wFrameF
    listed8 : T-listed8
    flatF : T-flatF

module FrameMid {cp : ℕ} (F : Floats cp) (P : Proto) (E : Env cp) (cfgO : LiveCfg) (RFo : ℕ → RegFile cfgO) (FOo : FloatsOK cfgO F)
  (spMachO : regName (pSp P) ∈N lcAll cfgO) (spNV : pVirtual P (regName (pSp P)) ≡ False)
  (raO : ResRegsOf cfgO) (selfPartO : SelfPart cfgO)
  (mi : MidIn F P)
  -- the functions as framePass gives them
  (progLift : List Func) where
  open MidInR mi
  open RunsR runs

  module MS = MidSound ps eDse eSep eFold eConst eThread eConds eCases ePrune eWebs eBound eTrim F P E cfgO cfgF RFo RFf FOo FOf
                mcAt L lookAt pickAt wcAt bcAt kAt progLift pc seedsOf sigs spMachO spMachF spNV raO raF selfPartO selfPartF
                using (progC; progD8; module Files)

  -- the files' laws (of the model: Pipeline.Model)
  FilesPrem : Set
  FilesPrem = FilesR
    (∀ k ρ → RegFile.Ok (RFo k) ρ → RegFile.Ok (RFf k) ρ)
    (∀ k (S : Name → Bool) ρ₁ ρ₂ → RegFile.Ok (RFf k) ρ₁ → RegFile.Ok (RFf k) ρ₂ → RegFile.Ok (RFf k) (λ m → DB.if S m then ρ₁ m else ρ₂ m))
    (∀ n → n ∈N lcAll cfgF → n ∈N lcAll cfgO)
    (∀ c → lcClobbers cfgO c ≡ lcClobbers cfgF c)
    (∀ c n → Prog.clobB cfgF F RFf P E MS.progC c n ≡ True → elem n (lcClobbers cfgF c) ≡ True)
    (∀ c n → Prog.touchB cfgF F RFf P E MS.progC c n ≡ True → elem n (lcClobbers cfgF c) ≡ True)
    (∀ k c m → In m (lcClobbers cfgF c) → RegFile.Fits (RFf k) (Prog.clobReg cfgF F RFf P E MS.progC m))
    (∀ k r v ρ n → (n ≡ regName r → ⊥) → RegFile.write (RFf k) r v ρ n ≡ ρ n)
    (∀ c n → Prog.touchB cfgF F RFf P E MS.progD8 c n ≡ True → elem n (lcClobbers cfgF c) ≡ True)
    (∀ k → Flat cfgF (RFf k))

  module Laws (fp : FilesPrem) where
    open FilesR fp
    module MF = MS.Files okOF okMixF allSub clobOF listedF touchF clobFitF wFrameF listed8 flatF using (RunPrem; module Run)

  MidPrem : Good → Set₁
  MidPrem G = Σ FilesPrem (λ fp → Laws.MF.RunPrem fp G)

  -- the last version, and what its calls do
  progLast : List Func
  progLast = MS.progD8

  Mlast : Program
  Mlast = Prog.callsAt cfgF F RFf P E progLast

  mid-chain : ∀ G → MidPrem G → Chain G (backOf cfgO) (Prog.callsAt cfgO F RFo P E progLift) Mlast
  mid-chain G mp = Laws.MF.Run.chain (proj₁ mp) G (proj₂ mp)
