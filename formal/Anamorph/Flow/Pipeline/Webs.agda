-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The pipeline's splitPointers step, of one function and of the whole
-- program: its webs, by the analysis's
-- configuration, where the guard lets it run and it finds them, else the
-- blocks as they are (Pipeline.websTry, orKeep). Its theorem is
-- Webs.Link's; the guard gives check (1).
module Anamorph.Flow.Pipeline.Webs where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Empty using (⊥)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; proj₁; proj₂)
import Haskell.Prim.Maybe as HM

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Target using (lcAll; lcClobbers; lcParts; LiveCfg)
open import Anamorph.Flow.Pipeline using (Passes; psWebs; guardM; websTryWith; orKeep)
open import Anamorph.Flow.Pipeline.Dse using (and-r)
open import Anamorph.Flow.Rets using (retsKept)
open import Anamorph.Flow.Rets.Sound using (module RetsSound)
open import Anamorph.Flow.Sem using (Floats; RegFile; module RegFile; Name)
open import Anamorph.Flow.Sem.Compose using (Pass)
open import Anamorph.Flow.Sem.Ends using (Back; Good)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.SameLink
open import Anamorph.Flow.Webs using (WebCfg; webs)
open import Anamorph.Flow.Webs.Link using (module WebsLink)
open import Anamorph.Prim.Names.Member using (_∈N_)

-- A step tried under a guard: its blocks where it gave them, else the blocks.
try-sim : ∀ (Q : List Block → Set) b (m : HM.Maybe (List Block)) bs → Q bs → (b ≡ True → ∀ us → m ≡ HM.Just us → Q us)
        → Q (orKeep bs (guardM b m))
try-sim Q True  (HM.Just us) bs q t = t refl us refl
try-sim Q True  HM.Nothing   bs q t = q
try-sim Q False m            bs q t = q

module WebsStage (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env cp) (progP progQ : List Func)
  (selfPart : SelfPart cfg)
  (wFrame : ∀ k r v ρ n → (n ≡ regName r → ⊥) → RegFile.write (RFof k) r v ρ n ≡ ρ n)
  (listed : ∀ c n → Prog.touchB cfg F RFof P E progQ c n ≡ True → elem n (lcClobbers cfg c) ≡ True)
  (spMach : regName (pSp P) ∈N lcAll cfg) (spNV : pVirtual P (regName (pSp P)) ≡ False) where
  open SameLink cfg F RFof P E progP progQ spMach spNV
  open WebsLink cfg F RFof P E progP progQ selfPart wFrame listed spMach spNV using (WebFn; web-m)
  open RetsSound cfg F RFof P E progP progQ spMach spNV using (module ByParts)

  -- What the step asks, where the guard lets it run: the guard's
  -- configuration names the parts as the program's; the model's premises
  -- of the webs' configuration, given check (1).
  WebPrem : ℕ → Func → LiveCfg → WebCfg → Set
  WebPrem tv f cfgK wc = (∀ x → lcParts cfgK x ≡ lcParts cfg x) × (RetsKept f → WebFn tv wc f)

  web-via : ∀ (websP : WebCfg → List Block → HM.Maybe (List Block)) → websP ≡ webs
          → ∀ tv f (ok : Bool) (cfgK : LiveCfg) (rets : List Name) (wc : WebCfg) → rets ≡ fRets f
          → ((ok && retsKept cfgK rets (fBlocks f)) ≡ True → WebPrem tv f cfgK wc)
          → FunSim tv f (MkFunc (fEntry f) (orKeep (fBlocks f) (guardM (ok && retsKept cfgK rets (fBlocks f)) (websP wc (fBlocks f)))) (fRets f))
  web-via .webs refl tv f ok cfgK .(fRets f) wc refl D =
    try-sim (λ bs′ → FunSim tv f (MkFunc (fEntry f) bs′ (fRets f))) (ok && retsKept cfgK (fRets f) (fBlocks f)) (webs wc (fBlocks f)) (fBlocks f)
      (one-world tv f (fBlocks f) (λ n o r → r))
      (λ g us h → web-m tv wc f (proj₂ (D g) (ByParts.rets-keptA cfgK (proj₁ (D g)) f (and-r ok _ g))) (HM.Just us) h)

  websH : Passes → (Func → Func) → (Func → Bool) → (Func → LiveCfg) → (Func → List Name) → (Func → WebCfg) → Func → Func
  websH ps g okOf cfgOf retsOf wcOf f =
    MkFunc (fEntry (g f)) (orKeep (fBlocks (g f)) (websTryWith ps (okOf f) (cfgOf f) (retsOf f) (wcOf f) (fBlocks (g f)))) (fRets (g f))

  module WebsPass (ps : Passes) (eW : psWebs ps ≡ webs)
                  (base : List Func) (g : Func → Func) (g-entry : ∀ f → fEntry (g f) ≡ fEntry f)
                  (okOf : Func → Bool) (cfgOf : Func → LiveCfg) (retsOf : Func → List Name) (wcOf : Func → WebCfg)
                  (pe : progP ≡ map g base) (qe : progQ ≡ map (websH ps g okOf cfgOf retsOf wcOf) base) (ts : TailSub) where
    open ZippedWhole base g (websH ps g okOf cfgOf retsOf wcOf) g-entry g-entry (λ _ → refl) pe qe
      (λ {n} {tv} {f} {σ} {e} {a} {σ1} → ts {n} {tv} {f} {σ} {e} {a} {σ1}) using (BaseAt; module Whole)

    module _ (retsAt : ∀ tv f → BaseAt (+ tv) ≡ HM.Just f → retsOf f ≡ fRets (g f))
             (prem : ∀ tv f → BaseAt (+ tv) ≡ HM.Just f → (okOf f && retsKept (cfgOf f) (retsOf f) (fBlocks (g f))) ≡ True
                   → WebPrem tv (g f) (cfgOf f) (wcOf f)) where
      sim : ∀ tv f → BaseAt (+ tv) ≡ HM.Just f → FunSim tv (g f) (websH ps g okOf cfgOf retsOf wcOf f)
      sim tv f e = web-via (psWebs ps) eW tv (g f) (okOf f) (cfgOf f) (retsOf f) (wcOf f) (retsAt tv f e) (prem tv f e)

      websPass : ∀ (G : Good) (B : Back) → Pass G B PP.callsAt PQ.callsAt
      websPass G B = Whole.asPass sim G B
