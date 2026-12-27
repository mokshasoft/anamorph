-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- framePass's step 3b in the chain (plan 0.16, section 3, "framePass into
-- the chain"): after step 3 (the slots to variables, Slots/Link), dse
-- twice by its guard, where step 3 rewrote the function (the saves and the
-- dead writes of the regions' variables), each a pass of Sem.Compose over
-- step 3's output (`chain3b`). The version they give is the extracted
-- code's (Frame/Pass.agda's frameSlots, which framePassA runs after
-- framePre): `post-eq`.
-- (cp: the memory cell's bits less one; dn: the stack grows down)
open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (Bool)

module Anamorph.Flow.Pipeline.FrameSlots (cp : ℕ) (dn : Bool) where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Haskell.Data.Maybe using (isJust)
import Data.Nat.Base as ℕC
import Data.Integer.Base as ℤC
open import Data.Integer.Base using (+_)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym; trans; cong)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Prim.Names.Laws using (_∈N_)
open import Anamorph.Prim.Names.Maps using (keyed)
open import Anamorph.Flow.Live using (LiveCfg; lcAll; dse)
open import Anamorph.Flow.Live.Back using (ResRegsOf)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Rets using (retsKept)
open import Anamorph.Flow.Pipeline using (kept)
open import Anamorph.Flow.Pipeline.Dse using (module DseStage)
open import Anamorph.Flow.Frame.Sp using (SpCfg)
open import Anamorph.Flow.Frame.Slots (ℤC.+_ (ℕC.suc cp)) dn using (slotsRewrite; slotsOk; slotBlock; leafT; loads)
open import Anamorph.Flow.Frame.Slots.Types using (fiLeaves)
open import Anamorph.Flow.Prop using (mapTerm)
open import Anamorph.Flow.Control.Targets using (SubT)
open import Anamorph.Flow.Pipeline.Targets using (map-blk; kept-tgt; dse-tgt)
open import Anamorph.Flow.Sem.Tails using (TargetsIn; tgt-refl; tgt-trans; module TailsOf)
open import Anamorph.Flow.Frame.Slots.Types using (Region; FrameIO)
open import Anamorph.Flow.Frame.Slots.Link.Defs cp dn using (module SlotsDefs)
import Anamorph.Flow.Frame.Pass as FP
open import Anamorph.Flow.Sem using (Floats; RegFile; Name)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.Compose using (Good; Pass; Chain; only; _▸_)
open import Anamorph.Flow.Sem.SameLink using (module SameLink)

-- Step 3 makes no target.
slot-sub : ∀ sc gs so t → SubT t (mapTerm (loads sc gs) (leafT sc (fiLeaves so) t))
slot-sub sc gs so (TRet xs)      x ()
slot-sub sc gs so (TFall n)      x j = j
slot-sub sc gs so (TGoto g)      x j = j
slot-sub sc gs so (TIf c g n)    x j = j
slot-sub sc gs so (TSwitch e cs) x j = j
slot-sub sc gs so TEnd           x ()

sr-tgt : ∀ sc gs so entry bs us (c : Bool) → (if c then HM.Just (map (slotBlock sc gs so) bs) else HM.Nothing) ≡ HM.Just us → TargetsIn entry bs us
sr-tgt sc gs so entry bs .(map (slotBlock sc gs so) bs) True refl = map-blk entry bs (slotBlock sc gs so) (λ b → slot-sub sc gs so (bTerm b))
sr-tgt sc gs so entry bs us False ()

module FrameSlots (cfg : LiveCfg) (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (pd : pDown P ≡ dn) (E : Env cp)
  (FO : FloatsOK cfg F)
  (spMach : regName (pSp P) ∈N lcAll cfg) (spNV : pVirtual P (regName (pSp P)) ≡ False)
  (ra : ResRegsOf cfg) (selfPart : SelfPart cfg)
  -- step 3's input (the third version) and its configuration and choice
  -- (SlotsDefs's: the frames it takes, the check's lists)
  (prog3 : List Func) (sc : SpCfg) (frC : Func → HM.Maybe (List Region HT.× FrameIO))
  (closed : _) (push : Conv → Integer) (pointed : List Integer) (own : Integer → List (Integer HT.× W)) (isC2 : Integer → Bool)
  -- step 3b's configuration and the function's results, of each function
  -- (Frame.hs's cfgS and rets)
  (cfgSOf : Func → LiveCfg) (retsOf : Func → List Name) where

  module SD = SlotsDefs cfg F RFof P pd E prog3 sc frC closed push pointed own isC2
  open SD using (rwOf; rwOf-def; slotFun)

  prog4 : List Func
  prog4 = SD.progQ

  -- where step 3 rewrote the function
  ok3 : Func → Bool
  ok3 f = isJust (rwOf f)

  dse5F : Func → Func
  dse5F f = MkFunc (fEntry (slotFun f)) (kept (ok3 f) (cfgSOf f) (retsOf f) (dse (cfgSOf f)) (fBlocks (slotFun f))) (fRets (slotFun f))

  dse6F : Func → Func
  dse6F f = MkFunc (fEntry (dse5F f)) (kept (ok3 f) (cfgSOf f) (retsOf f) (dse (cfgSOf f)) (fBlocks (dse5F f))) (fRets (dse5F f))

  prog5 prog6 : List Func
  prog5 = map dse5F prog3
  prog6 = map dse6F prog3

  -- Each keeps the function's entry and results.
  slot-at : ∀ f (m : HM.Maybe SD.C1) → (fEntry (HM.maybe f (λ r → MkFunc (fEntry f) (HT.snd (HT.snd r)) (fRets f)) m) ≡ fEntry f)
                                     × (fRets (HM.maybe f (λ r → MkFunc (fEntry f) (HT.snd (HT.snd r)) (fRets f)) m) ≡ fRets f)
  slot-at f HM.Nothing  = refl , refl
  slot-at f (HM.Just r) = refl , refl

  slot-entry : ∀ f → fEntry (slotFun f) ≡ fEntry f
  slot-entry f = proj₁ (slot-at f (rwOf f))

  slot-rets : ∀ f → fRets (slotFun f) ≡ fRets f
  slot-rets f = proj₂ (slot-at f (rwOf f))

  slot-tgtM : ∀ f (m : HM.Maybe SD.C1) → rwOf f ≡ m → TargetsIn (fEntry f) (fBlocks f) (fBlocks (HM.maybe f (λ r → MkFunc (fEntry f) (HT.snd (HT.snd r)) (fRets f)) m))
  slot-tgtM f HM.Nothing  e = tgt-refl (fEntry f) (fBlocks f)
  slot-tgtM f (HM.Just r) e =
    sr-tgt sc (HT.fst r) (HT.fst (HT.snd r)) (fEntry f) (fBlocks f) (HT.snd (HT.snd r)) (slotsOk sc (HT.fst r) (HT.fst (HT.snd r)) (fBlocks f)) (SD.rw-just f r e)

  slot-tgt : ∀ f → TargetsIn (fEntry f) (fBlocks f) (fBlocks (slotFun f))
  slot-tgt f = slot-tgtM f (rwOf f) refl

  dse5-tgt : ∀ f → TargetsIn (fEntry f) (fBlocks f) (fBlocks (dse5F f))
  dse5-tgt f = tgt-trans (slot-tgt f) (kept-tgt (fEntry f) (ok3 f) (cfgSOf f) (retsOf f) (dse (cfgSOf f)) (fBlocks (slotFun f)) (dse-tgt (fEntry f) (cfgSOf f) (fBlocks (slotFun f))))

  -- The version is the code's (Frame/Pass.agda's frameSlots).
  post-sr : ∀ f (m : HM.Maybe SD.C1) gso (s : HM.Maybe (List Block)) → slotsRewrite sc (HT.fst gso) (HT.snd gso) (fBlocks f) ≡ s
          → m ≡ HM.maybe HM.Nothing (λ us → HM.Just (HT.fst gso HT., (HT.snd gso HT., us))) (slotsRewrite sc (HT.fst gso) (HT.snd gso) (fBlocks f))
          → kept (isJust m) (cfgSOf f) (retsOf f) (dse (cfgSOf f)) (kept (isJust m) (cfgSOf f) (retsOf f) (dse (cfgSOf f)) (fBlocks (HM.maybe f (λ r → MkFunc (fEntry f) (HT.snd (HT.snd r)) (fRets f)) m)))
            ≡ HM.maybe (fBlocks f) (λ b3 → kept True (cfgSOf f) (retsOf f) (dse (cfgSOf f)) (kept True (cfgSOf f) (retsOf f) (dse (cfgSOf f)) b3)) s
  post-sr f m gso HM.Nothing   es e = subst (λ z → kept (isJust z) (cfgSOf f) (retsOf f) (dse (cfgSOf f)) (kept (isJust z) (cfgSOf f) (retsOf f) (dse (cfgSOf f)) (fBlocks (HM.maybe f (λ r → MkFunc (fEntry f) (HT.snd (HT.snd r)) (fRets f)) z))) ≡ fBlocks f)
                                            (sym (trans e (cong (HM.maybe HM.Nothing (λ us → HM.Just (HT.fst gso HT., (HT.snd gso HT., us)))) es))) refl
  post-sr f m gso (HM.Just us) es e = subst (λ z → kept (isJust z) (cfgSOf f) (retsOf f) (dse (cfgSOf f)) (kept (isJust z) (cfgSOf f) (retsOf f) (dse (cfgSOf f)) (fBlocks (HM.maybe f (λ r → MkFunc (fEntry f) (HT.snd (HT.snd r)) (fRets f)) z))) ≡ kept True (cfgSOf f) (retsOf f) (dse (cfgSOf f)) (kept True (cfgSOf f) (retsOf f) (dse (cfgSOf f)) us))
                                            (sym (trans e (cong (HM.maybe HM.Nothing (λ us → HM.Just (HT.fst gso HT., (HT.snd gso HT., us)))) es))) refl

  post-fr : ∀ f (m : HM.Maybe SD.C1) (fr : HM.Maybe (List Region HT.× FrameIO)) → frC f ≡ fr
          → m ≡ HM.maybe HM.Nothing (λ gso → HM.maybe HM.Nothing (λ us → HM.Just (HT.fst gso HT., (HT.snd gso HT., us))) (slotsRewrite sc (HT.fst gso) (HT.snd gso) (fBlocks f))) fr
          → kept (isJust m) (cfgSOf f) (retsOf f) (dse (cfgSOf f)) (kept (isJust m) (cfgSOf f) (retsOf f) (dse (cfgSOf f)) (fBlocks (HM.maybe f (λ r → MkFunc (fEntry f) (HT.snd (HT.snd r)) (fRets f)) m)))
            ≡ FP.frameSlots (ℤC.+_ (ℕC.suc cp)) dn (cfgSOf f) sc (retsOf f) fr (fBlocks f)
  post-fr f .HM.Nothing HM.Nothing    _ refl = refl
  post-fr f m (HM.Just gso) _ e = post-sr f m gso (slotsRewrite sc (HT.fst gso) (HT.snd gso) (fBlocks f)) refl e

  post-at : ∀ f (m : HM.Maybe SD.C1) → m ≡ HM.maybe HM.Nothing (λ gso → HM.maybe HM.Nothing (λ us → HM.Just (HT.fst gso HT., (HT.snd gso HT., us))) (slotsRewrite sc (HT.fst gso) (HT.snd gso) (fBlocks f))) (frC f)
          → kept (isJust m) (cfgSOf f) (retsOf f) (dse (cfgSOf f)) (kept (isJust m) (cfgSOf f) (retsOf f) (dse (cfgSOf f)) (fBlocks (HM.maybe f (λ r → MkFunc (fEntry f) (HT.snd (HT.snd r)) (fRets f)) m)))
            ≡ FP.frameSlots (ℤC.+_ (ℕC.suc cp)) dn (cfgSOf f) sc (retsOf f) (frC f) (fBlocks f)
  post-at f m e = post-fr f m (frC f) refl e

  post-eq : ∀ f → fBlocks (dse6F f) ≡ FP.frameSlots (ℤC.+_ (ℕC.suc cp)) dn (cfgSOf f) sc (retsOf f) (frC f) (fBlocks f)
  post-eq f = post-at f (rwOf f) (rwOf-def f)

  -- ---------------------------------------------------------------------------
  -- The chain: dse twice after step 3.

  module Chain3b (G : Good)
    -- step 3's input's tail calls return what their callers return
    (tails3 : TailsOf.Of.TailsOK cfg F RFof P E prog3)
    (retsAt3 : ∀ tv f → lookupM (+ tv) (keyed fEntry (λ f → f) prog3) ≡ HM.Just f → retsOf f ≡ fRets f)
    -- dse's premises, where its guard lets it run
    (premD5 : ∀ tv f → lookupM (+ tv) (keyed fEntry (λ f → f) prog3) ≡ HM.Just f
            → (ok3 f && retsKept (cfgSOf f) (retsOf f) (fBlocks (slotFun f))) ≡ True
            → DseStage.DsePrem cfg F RFof P E FO prog4 prog5 spMach spNV ra selfPart tv (slotFun f) (cfgSOf f))
    (premD6 : ∀ tv f → lookupM (+ tv) (keyed fEntry (λ f → f) prog3) ≡ HM.Just f
            → (ok3 f && retsKept (cfgSOf f) (retsOf f) (fBlocks (dse5F f))) ≡ True
            → DseStage.DsePrem cfg F RFof P E FO prog5 prog6 spMach spNV ra selfPart tv (dse5F f) (cfgSOf f)) where

    tails4 : TailsOf.Of.TailsOK cfg F RFof P E prog4
    tails4 = TailsOf.Mapped.tails-map cfg F RFof P E prog3 slotFun slot-entry slot-rets slot-tgt tails3

    tails5 : TailsOf.Of.TailsOK cfg F RFof P E prog5
    tails5 = TailsOf.Mapped.tails-map cfg F RFof P E prog3 dse5F slot-entry slot-rets dse5-tgt tails3

    ts5 : SameLink.TailSub cfg F RFof P E prog4 prog5 spMach spNV
    ts5 {n} {tv} {f} {σ} {e} {a} {σ1} = TailsOf.Of.tail-sub cfg F RFof P E prog4 tails4 {n} {tv} {f} {σ} {e} {a} {σ1}

    ts6 : SameLink.TailSub cfg F RFof P E prog5 prog6 spMach spNV
    ts6 {n} {tv} {f} {σ} {e} {a} {σ1} = TailsOf.Of.tail-sub cfg F RFof P E prog5 tails5 {n} {tv} {f} {σ} {e} {a} {σ1}

    pD5 : Pass G _ _ _ _
    pD5 = DseStage.DsePass.dsePass cfg F RFof P E FO prog4 prog5 spMach spNV ra selfPart dse refl
            prog3 slotFun slot-entry ok3 cfgSOf retsOf refl refl
            (λ {n} {tv} {f} {σ} {e} {a} {σ1} → ts5 {n} {tv} {f} {σ} {e} {a} {σ1})
            (λ tv f e → trans (retsAt3 tv f e) (sym (slot-rets f))) premD5 G

    pD6 : Pass G _ _ _ _
    pD6 = DseStage.DsePass.dsePass cfg F RFof P E FO prog5 prog6 spMach spNV ra selfPart dse refl
            prog3 dse5F slot-entry ok3 cfgSOf retsOf refl refl
            (λ {n} {tv} {f} {σ} {e} {a} {σ1} → ts6 {n} {tv} {f} {σ} {e} {a} {σ1})
            (λ tv f e → trans (retsAt3 tv f e) (sym (slot-rets f))) premD6 G

    chain3b : Chain G _ _ _ _
    chain3b = pD5 ▸ only pD6
