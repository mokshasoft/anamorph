-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- LinkP's premise of a run (BodyP), from another's: where each function's
-- run premise gives the other's, given that what it asks of each call's
-- result does (by the depth of the calls, then the body). The composition
-- of framePass's step 3 (plan 0.16 §3) states the run's premise left (the
-- stack discipline) and gets the link's from it and the program's check.
module Anamorph.Flow.Sem.LinkMono where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Integer.Base using (+_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Live using (LiveCfg)
open import Anamorph.Flow.Sem using (World; done; cut; St; Floats; RegFile; Name)
open import Anamorph.Flow.Sem.Graph using (module Graph)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.LinkP using (module LinkP)
open import Anamorph.Prim.Names using (lookupM)
import Haskell.Prim.Maybe as HM

module LinkMono (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RFof : ℕ → RegFile cfg) (cfgQ : LiveCfg) (RFQof : ℕ → RegFile cfgQ) (P : Proto) (E : Env cp)
  (progP progQ : List Func) (G : Set) (Site : Set)
  (CallR   : ℕ → G → Site → ℕ → Conv → St → List Reg → List ℕ → St → List Reg → List ℕ → Set)
  (EntryR  : ℕ → G → St → St → Set)
  (OutR    : ℕ → G → Integer → St → St → Set)
  (RetR    : ℕ → G → List Name → St → St → Set)
  (RetFR   : ℕ → G → List Name → List Arg → St → List Arg → St → Set)
  (AfterR  : ℕ → G → Site → Conv → St → St → St → St → Set)
  (enterG  : ℕ → G → Site → ℕ → St → List Reg → List ℕ → Conv → G)
  (tailG   : ℕ → G → St → G)
  (RunP₁ RunP₂ : ∀ n tv → G
               → (Site → ∀ {t args avs c σ σ′ ev} → done (Prog.callsAt cfg F RFof P E progP n tv) t args avs c σ σ′ ev → Set)
               → (Site → ∀ {t args avs c σ ev} → cut (Prog.callsAt cfg F RFof P E progP n tv) t args avs c σ ev → Set)
               → ∀ {bs a σ e fin} → Graph.Runs cfg F (RFof tv) (Prog.callsAt cfg F RFof P E progP n tv) bs a σ e fin → Set)
  (ExtP     : ℕ → G → Site → ℕ → List Reg → List ℕ → Conv → St → Set)
  (ExtTailP : ℕ → G → St → St → Set)
  -- a function's run premise gives the other's, where what each asks of
  -- a call's result does
  (conv : ∀ n tv g f → lookupM (+ tv) (Prog.byEntry cfg F RFof P E progP) ≡ HM.Just f
        → (DW₁ DW₂ : Site → ∀ {t args avs c σ σ′ ev} → done (Prog.callsAt cfg F RFof P E progP n tv) t args avs c σ σ′ ev → Set)
        → (DK₁ DK₂ : Site → ∀ {t args avs c σ ev} → cut (Prog.callsAt cfg F RFof P E progP n tv) t args avs c σ ev → Set)
        → (∀ x {t args avs c σ σ′ ev} (d : done (Prog.callsAt cfg F RFof P E progP n tv) t args avs c σ σ′ ev) → DW₁ x d → DW₂ x d)
        → (∀ x {t args avs c σ ev} (k : cut (Prog.callsAt cfg F RFof P E progP n tv) t args avs c σ ev) → DK₁ x k → DK₂ x k)
        → ∀ {a σ e fin} (r : Graph.Runs cfg F (RFof tv) (Prog.callsAt cfg F RFof P E progP n tv) (fBlocks f) a σ e fin)
        → RunP₁ n tv g DW₁ DK₁ r → RunP₂ n tv g DW₂ DK₂ r) where

  module PP = Prog cfg F RFof P E progP
  module L₁ = LinkP cfg F RFof cfgQ RFQof P E progP progQ G Site CallR EntryR OutR RetR RetFR AfterR enterG tailG RunP₁ ExtP ExtTailP
  module L₂ = LinkP cfg F RFof cfgQ RFQof P E progP progQ G Site CallR EntryR OutR RetR RetFR AfterR enterG tailG RunP₂ ExtP ExtTailP

  mutual
    doneM : ∀ n k g x {tv args avs c σ σ′ ev} (d : done (PP.callsAt n k) tv args avs c σ σ′ ev) → L₁.DoneP n k g x d → L₂.DoneP n k g x d
    doneM zero    k g x d        h = h
    doneM (suc n) k g x (inj₁ d) h = h
    doneM (suc n) k g x (inj₂ (f , hf , σi , Ei , σe , b , L)) h = bodyM n _ _ b h

    cutM : ∀ n k g x {tv args avs c σ ev} (d : cut (PP.callsAt n k) tv args avs c σ ev) → L₁.CutP n k g x d → L₂.CutP n k g x d
    cutM (suc n) k g x (σi , Ei , b) h = bodyM n _ _ b h

    bodyM : ∀ n tv g {σ e r} (b : PP.Body.Body (PP.callsAt n) tv σ e r) → L₁.BodyP n tv g b → L₂.BodyP n tv g b
    bodyM n tv g (PP.Body.bRet {f = f} hf r ev) h =
      conv n tv g f hf (L₁.DoneP n tv g) (L₂.DoneP n tv g) (L₁.CutP n tv g) (L₂.CutP n tv g) (doneM n tv g) (cutM n tv g) r h
    bodyM n tv g (PP.Body.bCut {f = f} hf r) h =
      conv n tv g f hf (L₁.DoneP n tv g) (L₂.DoneP n tv g) (L₁.CutP n tv g) (L₂.CutP n tv g) (doneM n tv g) (cutM n tv g) r h
    bodyM n tv g (PP.Body.bEnd {f = f} hf r) h =
      conv n tv g f hf (L₁.DoneP n tv g) (L₂.DoneP n tv g) (L₁.CutP n tv g) (L₂.CutP n tv g) (doneM n tv g) (cutM n tv g) r h
    bodyM n tv g (PP.Body.bTail {f = f} {a = a} {σ1 = σ1} hf r te b2) (h , h2) =
      conv n tv g f hf (L₁.DoneP n tv g) (L₂.DoneP n tv g) (L₁.CutP n tv g) (L₂.CutP n tv g) (doneM n tv g) (cutM n tv g) r h
      , bodyM n a (tailG tv g σ1) b2 h2
    bodyM n tv g (PP.Body.bExt hf X) h = h
