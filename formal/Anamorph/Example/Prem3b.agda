-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- What framePass asks after step 3 (Pipeline.FrameSlots's Prem3b: dse,
-- twice), of Anamorph.Example.Lifted's program: it holds.
module Anamorph.Example.Prem3b where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; _<=_; ⊥; ⊤; tt)
open import Haskell.Data.Maybe using (isJust)
open import Data.Integer.Base using (+_)
open import Relation.Binary.PropositionalEquality using (subst; sym)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

open import Anamorph.Example.Dse
open import Anamorph.Example.Lifted
open import Anamorph.Example.Machine
open import Anamorph.Flow.Frame.Slots.Link.Comp 7 True using (module SlotsComp)
open import Anamorph.Flow.Frame.Slots 8 True using (slotsRewrite)
open import Anamorph.Flow.Frame.Slots.Link.Defs 7 True using (module SlotsDefs)
open import Anamorph.Flow.Live using (lcOverlaps; dse)
open import Anamorph.Flow.Pipeline using (kept)
open import Anamorph.Flow.Pipeline.FrameSlots 7 True using (module FrameSlots; memWith)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there; lookup-in)

module S3 = SlotsComp cfg F RFof Pr refl E FS.prog3 sc frOf push names using (frC; pointedC; ownC; isC2C; module Ok)

module FSL = FrameSlots cfg F RFof Pr refl E FO refl refl ra selfPart FS.prog3 sc S3.frC (S3.Ok.closedC taken) push S3.pointedC S3.ownC S3.isC2C
  (λ _ → cfg) fRets
  using (Prem3b; memF; dse5F; dse6F; progM; prog5; prog6)

module SD = SlotsDefs cfg F RFof Pr refl E FS.prog3 sc S3.frC (S3.Ok.closedC taken) push S3.pointedC S3.ownC S3.isC2C using (C1; rwOf; rwOf-def)

-- What dse is given after step 3, of what step 3 makes of a function
-- (`rwOf`, abstract: its value by `rwOf-def`).
-- (opaque: read through `made-def` alone, else each comparison runs the
-- check again)
opaque
  made : Func → HM.Maybe SD.C1
  made f = HM.maybe HM.Nothing (λ gso → HM.maybe HM.Nothing (λ us → HM.Just (HT.fst gso HT., (HT.snd gso HT., us))) (slotsRewrite sc (HT.fst gso) (HT.snd gso) (fBlocks f))) (S3.frC f)

opaque
  unfolding made
  made-def : ∀ f → SD.rwOf f ≡ made f
  made-def f = SD.rwOf-def f

in5 in6 : Func → HM.Maybe SD.C1 → List Block
in5 f m = memWith (lcOverlaps cfg) (isJust m) (fBlocks (HM.maybe f (λ r → MkFunc (fEntry f) (HT.snd (HT.snd r)) (fRets f)) m))
in6 f m = kept (isJust m) cfg (fRets f) (dse cfg) (in5 f m)

opaque
  unfolding made
  passes5 : ∀ f → In f FS.prog3 → Ck.blocksB (in5 f (made f)) ≡ True
  passes5 ._ in-here            = refl
  passes5 ._ (in-there in-here) = refl
  passes5 f  (in-there (in-there ()))

  passes6 : ∀ f → In f FS.prog3 → Ck.blocksB (in6 f (made f)) ≡ True
  passes6 ._ in-here            = refl
  passes6 ._ (in-there in-here) = refl
  passes6 f  (in-there (in-there ()))

of5 : ∀ f → In f FS.prog3 → Ck.blocksB (fBlocks (FSL.memF f)) ≡ True
of5 f i = subst (λ m → Ck.blocksB (in5 f m) ≡ True) (sym (made-def f)) (passes5 f i)

of6 : ∀ f → In f FS.prog3 → Ck.blocksB (fBlocks (FSL.dse5F f)) ≡ True
of6 f i = subst (λ m → Ck.blocksB (in6 f m) ≡ True) (sym (made-def f)) (passes6 f i)

prem3b : FSL.Prem3b
prem3b = record
  { premD5 = λ tv f h _ → dsePrem FSL.progM FSL.prog5 tv (FSL.memF f) (of5 f (lookup-in fEntry (+ tv) FS.prog3 f h))
  ; premD6 = λ tv f h _ → dsePrem FSL.prog5 FSL.prog6 tv (FSL.dse5F f) (of6 f (lookup-in fEntry (+ tv) FS.prog3 f h)) }
