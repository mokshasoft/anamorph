-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- What a tail call returns, in every version of the pipeline:
-- each pass's link takes that a function's tail call
-- returns at least what the function returns (SameLink's TailSub), of the
-- pass's input. No step names a target its input did not
-- (Pipeline.Targets, Control.Targets), so every version's targets are the
-- first's or its entry, and that is one property of the first version's
-- targets (Sem.Tails's TailsOK), of which each version's TailSub follows.
module Anamorph.Flow.Pipeline.Tails where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (+_)
open import Relation.Binary.PropositionalEquality using (subst; sym; trans; cong)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Cases using (casesStep)
open import Anamorph.Flow.Control using (constBranches; threadJumps; foldConds; pruneUnreachable)
open import Anamorph.Flow.Control.Targets using (const-tgt; thread-tgt; conds-tgt)
open import Anamorph.Flow.Fold using (FoldCfg; foldTemps)
open import Anamorph.Flow.Bits.Live using (trimBits)
open import Anamorph.Flow.Live using (dse)
open import Anamorph.Flow.Target using (lcClobbers; LiveCfg)
open import Anamorph.Flow.Bound using (boundStep)
open import Anamorph.Flow.Sep using (SepCfg; separate)
open import Anamorph.Flow.Webs using (WebCfg; webs)
open import Anamorph.Flow.Rets using (retsKept)
open import Anamorph.Flow.Pipeline
open import Anamorph.Flow.Pipeline.Targets using (kept-tgt; dse-tgt; pre-tgt; sep-tgt; fold-tgt; webs-tgt; orKeep-tgt; trim-tgt; module CasesT)
open import Anamorph.Flow.Pipeline.Versions using (module Versions)
open import Anamorph.Flow.Sem using (Floats; RegFile; Name)
open import Anamorph.Flow.Sem.Graph using (fOut; module Graph)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.Tails using (TargetIn; TargetsIn; tgt-trans; module TailsOf)
open import Anamorph.Prim.Names using (AddrMap; lookupM)

-- ---------------------------------------------------------------------------
-- Each step, of the pass the configuration's equality says

pre-via : ∀ (Pr : Integer → List Block → List Block) (Bd : LiveCfg → Integer → AddrMap (List Integer) → List Block → List Block)
        → Pr ≡ pruneUnreachable → Bd ≡ boundStep → ∀ lf e k bs → TargetsIn e bs (Pr e (Bd lf e k bs))
pre-via .pruneUnreachable .boundStep refl refl lf e k bs = pre-tgt lf e k bs

dse-via : ∀ (D : LiveCfg → List Block → List Block) → D ≡ dse → ∀ e lf bs → TargetsIn e bs (D lf bs)
dse-via .dse refl e lf bs = dse-tgt e lf bs

trim-via : ∀ (T : LiveCfg → List Block → List Block) → T ≡ trimBits → ∀ e lf bs → TargetsIn e bs (T lf bs)
trim-via .trimBits refl e lf bs = trim-tgt e lf bs

sep-via : ∀ (S : SepCfg → List Block → List Block) → S ≡ separate → ∀ e sc bs → TargetsIn e bs (S sc bs)
sep-via .separate refl e sc bs = sep-tgt e sc bs

fold-via : ∀ (Fd : FoldCfg → List Block → List Block) → Fd ≡ foldTemps → ∀ e fc bs → TargetsIn e bs (Fd fc bs)
fold-via .foldTemps refl e fc bs = fold-tgt e fc bs

ctl-via : ∀ (C C′ : Integer → List Block → List Block) → C ≡ C′ → (∀ e bs → TargetsIn e bs (C′ e bs)) → ∀ e bs → TargetsIn e bs (C e bs)
ctl-via C .C refl T = T

webs-via : ∀ (W : WebCfg → List Block → HM.Maybe (List Block)) → W ≡ webs → ∀ e wc bs us → W wc bs ≡ HM.Just us → TargetsIn e bs us
webs-via .webs refl e wc bs us h = webs-tgt e wc bs us h

-- ---------------------------------------------------------------------------
-- Each version's targets: the first's, or the entry

module VersionsT (ps : Passes)
  (eDse : psDse ps ≡ dse) (eSep : psSep ps ≡ separate) (eFold : psFold ps ≡ foldTemps)
  (eConst : psConst ps ≡ constBranches) (eThread : psThread ps ≡ threadJumps) (eConds : psConds ps ≡ foldConds)
  (eCases : psCases ps ≡ casesStep) (ePrune : psPrune ps ≡ pruneUnreachable) (eWebs : psWebs ps ≡ webs) (eBound : psBound ps ≡ boundStep) (eTrim : psTrim ps ≡ trimBits)
  (mcAt : Integer → MidCfg) (L : Integer → Set) (lookAt : ∀ e → List Block → L e) (pickAt : ∀ e → L e → Integer → HM.Maybe (Expr HT.× Cases))
  (wcAt : Integer → List Block → WebCfg) (bcAt : Integer → List Block → LiveCfg) (kAt : Integer → List Block → AddrMap (List Integer)) where
  open Versions ps mcAt L lookAt pickAt wcAt bcAt kAt

  -- of the version before
  sB : ∀ f → TargetsIn (fEntry f) (fBlocks f) (fBlocks (vB f))
  sB f = pre-via (psPrune ps) (psBound ps) ePrune eBound (bcOf f) (fEntry f) (kOf f) (fBlocks f)

  sR : ∀ f → TargetsIn (fEntry f) (fBlocks (vB f)) (fBlocks (vR f))
  sR f = kept-tgt (fEntry f) (mcRowsOkR (mOf f)) (mcLiveR (mOf f)) (fRets f) (psDse ps (mcLiveR (mOf f))) (fBlocks (vB f))
           (dse-via (psDse ps) eDse (fEntry f) (mcLiveR (mOf f)) (fBlocks (vB f)))

  sC : ∀ f → TargetsIn (fEntry f) (fBlocks (vR f)) (fBlocks (vC f))
  sC f = sep-via (psSep ps) eSep (fEntry f) (mcSep (mOf f)) (fBlocks (vR f))

  sD1 : ∀ f → TargetsIn (fEntry f) (fBlocks (vC f)) (fBlocks (vD1 f))
  sD1 f = kept-tgt (fEntry f) (mcRowsOkF (mOf f)) (lfOf f) (fRets f) (psDse ps (lfOf f)) (fBlocks (vC f))
            (dse-via (psDse ps) eDse (fEntry f) (lfOf f) (fBlocks (vC f)))

  sD2 : ∀ f → TargetsIn (fEntry f) (fBlocks (vD1 f)) (fBlocks (vD2 f))
  sD2 f = kept-tgt (fEntry f) (mcRowsOkF (mOf f)) (lfOf f) (fRets f) (psFold ps (fcOf f)) (fBlocks (vD1 f))
            (fold-via (psFold ps) eFold (fEntry f) (fcOf f) (fBlocks (vD1 f)))

  sD3 : ∀ f → TargetsIn (fEntry f) (fBlocks (vD2 f)) (fBlocks (vD3 f))
  sD3 f = ctl-via (psConst ps) constBranches eConst const-tgt (fEntry f) (fBlocks (vD2 f))

  sD4 : ∀ f → TargetsIn (fEntry f) (fBlocks (vD3 f)) (fBlocks (vD4 f))
  sD4 f = ctl-via (psThread ps) threadJumps eThread thread-tgt (fEntry f) (fBlocks (vD3 f))

  sD5 : ∀ f → TargetsIn (fEntry f) (fBlocks (vD4 f)) (fBlocks (vD5 f))
  sD5 f = ctl-via (psConds ps) foldConds eConds conds-tgt (fEntry f) (fBlocks (vD4 f))

  sD6 : ∀ f → TargetsIn (fEntry f) (fBlocks (vD5 f)) (fBlocks (vD6 f))
  sD6 f = CasesT.driver-tgt ps eCases ePrune (mcRowsOkF (mOf f)) (lfOf f) (fRets f) (fEntry f) (fBlocks (vD5 f))
            (lookAt (fEntry f)) (pickAt (fEntry f))

  sT : ∀ f → TargetsIn (fEntry f) (fBlocks (vD6 f)) (fBlocks (vT f))
  sT f = kept-tgt (fEntry f) (mcRowsOkF (mOf f)) (lfOf f) (fRets f) (psTrim ps (lfOf f)) (fBlocks (vD6 f))
           (trim-via (psTrim ps) eTrim (fEntry f) (lfOf f) (fBlocks (vD6 f)))

  sD7 : ∀ f → TargetsIn (fEntry f) (fBlocks (vT f)) (fBlocks (vD7 f))
  sD7 f = kept-tgt (fEntry f) (mcRowsOkF (mOf f)) (lfOf f) (fRets f) (psDse ps (lfOf f)) (fBlocks (vT f))
            (dse-via (psDse ps) eDse (fEntry f) (lfOf f) (fBlocks (vT f)))

  sD8 : ∀ f → TargetsIn (fEntry f) (fBlocks (vD7 f)) (fBlocks (vD8 f))
  sD8 f = orKeep-tgt (fEntry f) (fBlocks (vD7 f)) (mcRowsOkF (mOf f) && retsKept (lfOf f) (fRets f) (fBlocks (vD7 f)))
            (psWebs ps (wcOf f) (fBlocks (vD7 f)))
            (webs-via (psWebs ps) eWebs (fEntry f) (wcOf f) (fBlocks (vD7 f)))

  -- of the first
  aB : ∀ f → TargetsIn (fEntry f) (fBlocks f) (fBlocks (vB f))
  aB = sB
  aR : ∀ f → TargetsIn (fEntry f) (fBlocks f) (fBlocks (vR f))
  aR f = tgt-trans (aB f) (sR f)
  aC : ∀ f → TargetsIn (fEntry f) (fBlocks f) (fBlocks (vC f))
  aC f = tgt-trans (aR f) (sC f)
  aD1 : ∀ f → TargetsIn (fEntry f) (fBlocks f) (fBlocks (vD1 f))
  aD1 f = tgt-trans (aC f) (sD1 f)
  aD2 : ∀ f → TargetsIn (fEntry f) (fBlocks f) (fBlocks (vD2 f))
  aD2 f = tgt-trans (aD1 f) (sD2 f)
  aD3 : ∀ f → TargetsIn (fEntry f) (fBlocks f) (fBlocks (vD3 f))
  aD3 f = tgt-trans (aD2 f) (sD3 f)
  aD4 : ∀ f → TargetsIn (fEntry f) (fBlocks f) (fBlocks (vD4 f))
  aD4 f = tgt-trans (aD3 f) (sD4 f)
  aD5 : ∀ f → TargetsIn (fEntry f) (fBlocks f) (fBlocks (vD5 f))
  aD5 f = tgt-trans (aD4 f) (sD5 f)
  aD6 : ∀ f → TargetsIn (fEntry f) (fBlocks f) (fBlocks (vD6 f))
  aD6 f = tgt-trans (aD5 f) (sD6 f)
  aT : ∀ f → TargetsIn (fEntry f) (fBlocks f) (fBlocks (vT f))
  aT f = tgt-trans (aD6 f) (sT f)
  aD7 : ∀ f → TargetsIn (fEntry f) (fBlocks f) (fBlocks (vD7 f))
  aD7 f = tgt-trans (aT f) (sD7 f)

-- ---------------------------------------------------------------------------
-- A program's TailsOK, of another file whose call clobbers the same

module TailsCfg (cfgO cfgF : LiveCfg) {cp : ℕ} (F : Floats cp) (RFo : ℕ → RegFile cfgO) (RFf : ℕ → RegFile cfgF) (P : Proto) (E : Env cp)
                (clob : lcClobbers cfgO (Std []) ≡ lcClobbers cfgF (Std [])) (prog : List Func) where
  module O = TailsOf.Of cfgO F RFo P E prog
  module Fl = TailsOf.Of cfgF F RFf P E prog

  elem-at : ∀ (m : Name) (xs ys : List Name) → xs ≡ ys → elem m xs ≡ True → elem m ys ≡ True
  elem-at m xs .xs refl h = h

  body-eq : ∀ a → O.bodyRets a ≡ Fl.bodyRets a
  body-eq a = cong (λ cs → HM.maybe cs fRets (lookupM (+ a) O.byEntry)) clob

  tails-cfg : O.TailsOK → Fl.TailsOK
  tails-cfg T tv f h a o m i = elem-at m (O.bodyRets a) (Fl.bodyRets a) (body-eq a) (T tv f h a o m i)
