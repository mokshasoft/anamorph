-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The example's register file, before and after separation the same one
-- (no register has parts): its laws (Pipeline.FrameMid's FilesPrem), of
-- any program.
module Anamorph.Example.Files where

open import Haskell.Prelude hiding (Maybe; Just; Nothing; _,_; _×_)
open import Data.Maybe.Base using (just)
open import Data.Nat.Base using (ℕ)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Anamorph.Example.Dse using (fits-ok; fitsB)
open import Anamorph.Example.Lifted
open import Anamorph.Example.Machine
open import Anamorph.Example.Mid
open import Anamorph.Flow.Target using (lcClobbers)
open import Anamorph.Flow.Model using (convKeeps; convOwn)
open import Anamorph.Flow.Model.Cfg using (mdKept)
open import Anamorph.Flow.Pipeline.FrameMid using (module FrameMid)
open import Anamorph.Flow.Pipeline.Model using (in-clob; module Files)
open import Anamorph.Flow.Sem using (RegFile)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names.Member using (In; in-here; in-there)

module Fl = Files cfg cfg [] (λ _ _ → just 32) refl (λ _ → refl) (λ _ → refl) (λ _ → refl) (λ _ → refl) (λ _ → refl) (λ _ → refl) (λ _ → refl)
  using (flatF; listedF; okMixF; touchF; wFrameF)

clob-fit : ∀ (k : ℕ) c m → In m (lcClobbers cfg c) → RegFile.Fits RF (Clob.clobReg cfg m)
clob-fit _ c m i = fits-ok (Clob.clobReg cfg m) (saved (in-clob [] (mdKept model) ("r0" ∷ "r1" ∷ []) ("r0" ∷ "r1" ∷ "sp" ∷ []) (convOwn c) (convKeeps c) m i))
  where
    saved : In m ("r0" ∷ "r1" ∷ []) ⊎ In m ("r0" ∷ "r1" ∷ "sp" ∷ []) → fitsB (Clob.clobReg cfg m) ≡ True
    saved (inj₁ in-here)                       = refl
    saved (inj₁ (in-there in-here))            = refl
    saved (inj₂ in-here)                       = refl
    saved (inj₂ (in-there in-here))            = refl
    saved (inj₂ (in-there (in-there in-here))) = refl

files : ∀ prog → FrameMid.FilesPrem F Pr E cfg RFof FO refl refl ra selfPart mid prog
files prog = record
  { okOF     = λ _ _ o → o
  ; okMixF   = Fl.okMixF
  ; allSub   = λ _ h → h
  ; clobOF   = λ _ → refl
  ; listedF  = Fl.listedF
  ; touchF   = Fl.touchF
  ; clobFitF = clob-fit
  ; wFrameF  = Fl.wFrameF
  ; listed8  = Fl.touchF
  ; flatF    = Fl.flatF }
