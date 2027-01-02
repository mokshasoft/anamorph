-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- framePass step 3, no frame taken (Program.hs, the program's check
-- failing): the output program is the input, the identity. (Apart from
-- Link/Defs.agda: what opens Defs stays as small as it was.)
-- (cp: the memory cell's bits less one, Flow.Sem's Floats' cellP)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕC
import Data.Integer.Base as ℤC
open import Data.Bool.Base using (Bool)

module Anamorph.Flow.Frame.Slots.Link.None (cp : ℕ) (dn : Bool) where

open import Haskell.Prelude using (Bool; True; False; List; []; _∷_; Integer)
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans)
import Data.Bool.Base as DB

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Flow.Target using (LiveCfg)
open import Anamorph.Flow.Sem using (Floats; RegFile)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Frame.Sp using (SpCfg)
open import Anamorph.Flow.Frame.Slots (ℤC.+_ (ℕC.suc cp)) dn
open import Anamorph.Flow.Frame.Slots.Link.Out cp dn using (rwFrOf; ClosedOut)
open import Anamorph.Flow.Frame.Slots.Link.Defs cp dn using (module SlotsDefs)

module SlotsNone (cfg : LiveCfg) (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (pd : pDown P ≡ dn) (E : Env cp) (progP : List Func) (sc : SpCfg)
  (frOf : Func → HM.Maybe (List Region HT.× FrameIO))
  (closed : ∀ tv f → lookupM (+ tv) (Prog.byEntry cfg F RFof P E progP) ≡ HM.Just f → ClosedOut (rwFrOf sc frOf fBlocks) (Prog.byEntry cfg F RFof P E progP) fEntry fBlocks f)
  (push : Conv → Integer) (pointed : List Integer) (own : Integer → List (Integer HT.× W)) (isC2 : Integer → Bool) where
  open SlotsDefs cfg F RFof P pd E progP sc frOf closed push pointed own isC2 using (slotFun; progQ; rwOf-def)

  rw-none2 : ∀ f → frOf f ≡ HM.Nothing
           → HM.maybe HM.Nothing (λ gso → HM.maybe HM.Nothing (λ us → HM.Just (HT.fst gso HT., (HT.snd gso HT., us))) (slotsRewrite sc (HT.fst gso) (HT.snd gso) (fBlocks f))) (frOf f) ≡ HM.Nothing
  rw-none2 f h = cong (HM.maybe HM.Nothing (λ gso → HM.maybe HM.Nothing (λ us → HM.Just (HT.fst gso HT., (HT.snd gso HT., us))) (slotsRewrite sc (HT.fst gso) (HT.snd gso) (fBlocks f)))) h

  fun-none : ∀ f → frOf f ≡ HM.Nothing → slotFun f ≡ f
  fun-none f h = cong (HM.maybe f (λ r → MkFunc (fEntry f) (HT.snd (HT.snd r)) (fRets f))) (trans (rwOf-def f) (rw-none2 f h))

  map-none : ∀ (fs : List Func) → (∀ f → frOf f ≡ HM.Nothing) → HP.map slotFun fs ≡ fs
  map-none []       h = refl
  map-none (f ∷ fs) h = cong₂ _∷_ (fun-none f (h f)) (map-none fs h)

  prog-none : (∀ f → frOf f ≡ HM.Nothing) → progQ ≡ progP
  prog-none h = map-none progP h
