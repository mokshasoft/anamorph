-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The checks of the example's premises, run on every version of its
-- functions: each passes.
module Anamorph.Example.Checks where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥; ⊤; tt)
import Haskell.Prim.Maybe as HM
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Anamorph.Example.Machine
open import Anamorph.Example.Mid
open import Anamorph.Example.Programs
open import Anamorph.Example.Stages using (module CkA; module CkF)
open import Anamorph.Example.Stages2 using (module NV; retsB; typesB)
open import Anamorph.Example.Stages3 using (givesB)
open import Anamorph.Flow.Control.FnOk using (condsB; nodupB)
open import Anamorph.Flow.FixCall.Link using (fixF)
open import Anamorph.Flow.Pipeline.FrameMid using (module MidInR)
open import Anamorph.Flow.Pipeline.Head using (propOf)
open import Anamorph.Flow.Pipeline.Versions using (module Versions)
open import Anamorph.Flow.Prop using (modesReal)
open import Anamorph.Flow.Prop.FnB using (fnB; nfB)
open import Anamorph.Flow.Sem.FactsB using (all-in)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.TailsB using (tailsB)
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Prim.Names.Maps using (lookup-in)
open import Anamorph.Prim.Names.Member using (keyed)

-- (the passes and configurations read out of `mid`, as the theorem reads
-- them: the versions are then the same terms, compared without running)
open Versions (MidInR.ps mid) (MidInR.mcAt mid) (MidInR.L mid) (MidInR.lookAt mid) (MidInR.pickAt mid) (MidInR.wcAt mid) (MidInR.bcAt mid) (MidInR.kAt mid) public using (vB; vR; vC; vD1; vD2; vD3; vD4; vD5; vD6; vT; vD7; vD8)

prog0 : List Func
prog0 = map (fixF (MidInR.sigs mid)) (map (propOf (MidInR.pc mid) (MidInR.seedsOf mid)) framed)

progR : List Func
progR = map vR prog0

-- the function of a program at an entry, and a check all of them pass
At : List Func → Integer → Func → Set
At prog a f = lookupM a (keyed fEntry (λ f → f) prog) ≡ HM.Just f

at-fn : ∀ (prog : List Func) (p : Func → Bool) → all p prog ≡ True → ∀ a f → At prog a f → p f ≡ True
at-fn prog p h a f e = all-in p prog h (lookup-in fEntry a prog f e)

of-tails : tailsB cfg framed ≡ True
of-tails = refl

cProp : Func → Bool
cProp f = fnB pc (fBlocks f) && (fnB (modesReal pc) (fBlocks f) && all nfB (fRets f))

opaque
  unfolding passes
  ofProp : ∀ a f → At framed a f → cProp f ≡ True
  ofProp = at-fn framed cProp refl

cBound : Func → Bool
cBound f = CkA.blocksB (fBlocks f)

opaque
  unfolding passes
  ofBound : ∀ a f → At prog0 a f → cBound f ≡ True
  ofBound = at-fn prog0 cBound refl

cDseR : Func → Bool
cDseR f = CkA.blocksB (fBlocks (vB f))

opaque
  unfolding passes
  ofDseR : ∀ a f → At prog0 a f → cDseR f ≡ True
  ofDseR = at-fn prog0 cDseR refl

cSep : Func → Bool
cSep f = NV.sepB (fEntry f) (fBlocks f) && retsB f

opaque
  unfolding passes
  ofSep : ∀ a f → At progR a f → cSep f ≡ True
  ofSep = at-fn progR cSep refl

cDse1 : Func → Bool
cDse1 f = CkA.blocksB (fBlocks (vC f))

opaque
  unfolding passes
  ofDse1 : ∀ a f → At prog0 a f → cDse1 f ≡ True
  ofDse1 = at-fn prog0 cDse1 refl

cFold : Func → Bool
cFold f = CkF.foldB (fBlocks (vD1 f))

opaque
  unfolding passes
  ofFold : ∀ a f → At prog0 a f → cFold f ≡ True
  ofFold = at-fn prog0 cFold refl

cThread : Func → Bool
cThread f = condsB (fBlocks (vD3 f))

opaque
  unfolding passes
  ofThread : ∀ a f → At prog0 a f → cThread f ≡ True
  ofThread = at-fn prog0 cThread refl

cConds : Func → Bool
cConds f = condsB (fBlocks (vD4 f))

opaque
  unfolding passes
  ofConds : ∀ a f → At prog0 a f → cConds f ≡ True
  ofConds = at-fn prog0 cConds refl

cOnce : Func → Bool
cOnce f = nodupB (fBlocks (vD4 f))

opaque
  unfolding passes
  ofOnce : ∀ a f → At prog0 a f → cOnce f ≡ True
  ofOnce = at-fn prog0 cOnce refl

cCases : Func → Bool
cCases f = CkA.blocksB (fBlocks (vD5 f))

opaque
  unfolding passes
  ofCases : ∀ a f → At prog0 a f → cCases f ≡ True
  ofCases = at-fn prog0 cCases refl

cGives : Func → Bool
cGives f = givesB (fBlocks (vD5 f))

opaque
  unfolding passes
  ofGives : ∀ a f → At prog0 a f → cGives f ≡ True
  ofGives = at-fn prog0 cGives refl

cTrim : Func → Bool
cTrim f = CkA.blocksB (fBlocks (vD6 f))

opaque
  unfolding passes
  ofTrim : ∀ a f → At prog0 a f → cTrim f ≡ True
  ofTrim = at-fn prog0 cTrim refl

cDse7 : Func → Bool
cDse7 f = CkA.blocksB (fBlocks (vT f))

opaque
  unfolding passes
  ofDse7 : ∀ a f → At prog0 a f → cDse7 f ≡ True
  ofDse7 = at-fn prog0 cDse7 refl

cWebs : Func → Bool
cWebs f = typesB (fBlocks (vD7 f))

opaque
  unfolding passes
  ofWebs : ∀ a f → At prog0 a f → cWebs f ≡ True
  ofWebs = at-fn prog0 cWebs refl
