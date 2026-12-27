-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- framePass step 3 composed (plan 0.16 §3), of the program the extracted
-- check passes: Top.agda's hypotheses (each call statement's facts) from
-- Comp.agda's progSlotsOk, and Top's theorem applied to them (as a
-- function: Agda's cost of a module applied to derived terms).
-- (cp: the memory cell's bits less one, Flow.Sem's Floats' cellP)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕC
import Data.Integer.Base as ℤC
open import Data.Bool.Base using (Bool)

module Anamorph.Flow.Frame.Slots.Link.TopComp (cp : ℕ) (dn : Bool) where

open import Haskell.Prelude using (Bool; True; False; _&&_; _||_; not; all; elem; List; []; _∷_; _++_; Integer; String; Maybe; Just; Nothing; maybe; fst; snd; concatMap; map; iFoldableList; iEqList; iEqChar)
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Integer.Base as ℤ using (+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym; trans)
open import Data.Maybe.Base using (just)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Eval using (module Meaning)
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)
open import Anamorph.Prim.Names.Laws using (eqS-refl)
open import Anamorph.Flow.Live using (LiveCfg)
open import Anamorph.Flow.Sem using (Floats; RegFile; mach)
open import Anamorph.Flow.Sem.Prog hiding (depthOf)
open import Anamorph.Flow.Frame.Sp using (SpCfg)
open import Anamorph.Flow.Frame.Slots (ℤC.+_ (ℕC.suc cp)) dn
open import Anamorph.Flow.Frame.Slots.Ints cp dn using (all-in)
open import Anamorph.Flow.Prop.Seeds using (in-map′)
open import Anamorph.Flow.Frame.Slots.Link.Defs cp dn using (module SlotsDefs)
open import Anamorph.Flow.Frame.Slots.Link.Comp cp dn using (module SlotsComp; nt-F)
open import Anamorph.Flow.Frame.Slots.Link.Top cp dn using (module SlotsTop)

in-app-l : ∀ {A : Set} {y : A} (xs ys : List A) → In y xs → In y (xs ++ ys)
in-app-l (x ∷ xs) ys in-here      = in-here
in-app-l (x ∷ xs) ys (in-there i) = in-there (in-app-l xs ys i)

in-app-r : ∀ {A : Set} {y : A} (xs ys : List A) → In y ys → In y (xs ++ ys)
in-app-r []       ys i = i
in-app-r (x ∷ xs) ys i = in-there (in-app-r xs ys i)

in-concat : ∀ {A B : Set} (k : A → List B) (xs : List A) {p : A} {y : B} → In p xs → In y (k p) → In y (concatMap k xs)
in-concat k (x ∷ xs) in-here      j = in-app-l (k x) (concatMap k xs) j
in-concat k (x ∷ xs) (in-there i) j = in-app-r (k x) (concatMap k xs) (in-concat k xs i j)

or-r : ∀ (a : Bool) {b : Bool} → b ≡ True → (a || b) ≡ True
or-r True  h = refl
or-r False h = h

elem-in : ∀ (y : String) (ys : List String) → In y ys → elem y ys ≡ True
elem-in y (z ∷ ys) in-here      = subst (λ b → (b || elem y ys) ≡ True) (sym (eqS-refl y)) refl
elem-in y (z ∷ ys) (in-there i) = or-r (y HP.== z) (elem-in y ys i)

module SlotsTopComp (cfg : LiveCfg) (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (pd : pDown P ≡ dn) (E : Env cp) (progP : List Func) (sc : SpCfg)
  (frOf : Func → Maybe (List Region HT.× FrameIO)) (push : Conv → Integer) (ns : List String) where

  open SlotsComp cfg F RFof P pd E progP sc frOf push ns

  module OkF (ok : okP ≡ True) where
    open Ok ok
    open SlotsDefs cfg F RFof P pd E progP sc frC closedC push pointedC ownC isC2C using (C1; rwOf; case1; mb-just; ArgsFresh; TgtIn; module PP)

    -- a region's name of a function of (1): one of the program's
    nameIn2 : ∀ tv (r : C1) g → Σ Func (λ f → (lookupM (+ tv) PP.byEntry ≡ HM.Just f) × (rwOf f ≡ HM.Just r)) → In g (HT.fst r) → In (rgName g) (regionNames fsP)
    nameIn2 tv r g (f , hf , erw) gi =
      in-concat (λ (q : ProgFn) → maybe [] (λ (gso : List Region HT.× FrameIO) → map rgName (fst gso)) (snd (snd q))) fsP (in-map′ toFn f progP (inP tv f hf))
        (subst (λ (m : Maybe (List Region HT.× FrameIO)) → In (rgName g) (maybe [] (λ (gso : List Region HT.× FrameIO) → map rgName (fst gso)) m)) (sym (rwFrJ f r erw)) (in-map′ rgName g (HT.fst r) gi))

    -- ArgsFresh, from the check's stmtArgsFresh
    argsF : ∀ t c xs rs → stmtArgsFresh (regionNames fsP) (Call t c xs rs) ≡ True → ArgsFresh xs
    argsF t c xs rs h x i tv′ r′ e′ g gi q =
      nt-F _ (all-in _ xs h i)
        (subst (λ (z : String) → elem z (regionNames fsP) ≡ True) (sym q)
          (elem-in (rgName g) (regionNames fsP) (nameIn2 tv′ r′ g (mb-just (lookupM (+ tv′) PP.byEntry) r′ e′) gi)))

    hA : ∀ k f → lookupM (+ k) PP.byEntry ≡ HM.Just f → ∀ b → In b (fBlocks f) → ∀ t c xs rs → In (Call t c xs rs) (bStmts b) → ArgsFresh xs
    hA k f hf b bi t c xs rs si = argsF t c xs rs (statA k f hf b bi (Call t c xs rs) si)

    hT : ∀ k f → lookupM (+ k) PP.byEntry ≡ HM.Just f → ∀ b → In b (fBlocks f) → ∀ t c xs rs → In (Call t c xs rs) (bStmts b)
       → ∀ σ t′ → Meaning.eval (mach F σ) t ≡ just t′ → TgtIn t′ t
    hT k f hf b bi t c xs rs si σ t′ et r′ e′ =
      tgtC t t′ (proj₁ (mb-just (lookupM (+ t′) PP.byEntry) r′ e′)) σ et (statT k f hf b bi (Call t c xs rs) si) (proj₁ (proj₂ (mb-just (lookupM (+ t′) PP.byEntry) r′ e′)))

    -- Top's theorem, of this program: of the trusted premise (Top.RunC)
    -- and the configuration's (the link's premises but ownEq, closed and
    -- the call statements' facts, given here), a run of the input program
    -- is matched by one of the output.
    progSimOk : _
    progSimOk = λ ovR ovV fitsV sigNV sigNS pfresh spNS lkNS mdNS retNV selfPart slotNC clobNV scW pushP spW21 slotSelf roomS virtNS tails →
      SlotsTop.T.progSimC cfg F RFof P pd E progP sc frC closedC push pointedC ownC isC2C
        ovR ovV fitsV sigNV sigNS pfresh spNS lkNS mdNS retNV selfPart slotNC clobNV scW pushP spW21 ownEqC slotSelf roomS virtNS tails
        hA stat1 stat2 hT negCall

    -- and a call into the program from outside (a caller of (2))
    outsideOk : _
    outsideOk = λ ovR ovV fitsV sigNV sigNS pfresh spNS lkNS mdNS retNV selfPart slotNC clobNV scW pushP spW21 slotSelf roomS virtNS tails →
      SlotsTop.T.outsideC cfg F RFof P pd E progP sc frC closedC push pointedC ownC isC2C
        ovR ovV fitsV sigNV sigNS pfresh spNS lkNS mdNS retNV selfPart slotNC clobNV scW pushP spW21 ownEqC slotSelf roomS virtNS tails
        hA stat1 stat2 hT negCall

    outsideCutOk : _
    outsideCutOk = λ ovR ovV fitsV sigNV sigNS pfresh spNS lkNS mdNS retNV selfPart slotNC clobNV scW pushP spW21 slotSelf roomS virtNS tails →
      SlotsTop.T.outsideCutC cfg F RFof P pd E progP sc frC closedC push pointedC ownC isC2C
        ovR ovV fitsV sigNV sigNS pfresh spNS lkNS mdNS retNV selfPart slotNC clobNV scW pushP spW21 ownEqC slotSelf roomS virtNS tails
        hA stat1 stat2 hT negCall
    outsideAllOk : _
    outsideAllOk = λ ovR ovV fitsV sigNV sigNS pfresh spNS lkNS mdNS retNV selfPart slotNC clobNV scW pushP spW21 slotSelf roomS virtNS tails →
      SlotsTop.T.outsideAllC cfg F RFof P pd E progP sc frC closedC push pointedC ownC isC2C
        ovR ovV fitsV sigNV sigNS pfresh spNS lkNS mdNS retNV selfPart slotNC clobNV scW pushP spW21 ownEqC slotSelf roomS virtNS tails
        hA stat1 stat2 hT negCall
    outsideCutAllOk : _
    outsideCutAllOk = λ ovR ovV fitsV sigNV sigNS pfresh spNS lkNS mdNS retNV selfPart slotNC clobNV scW pushP spW21 slotSelf roomS virtNS tails →
      SlotsTop.T.outsideCutAllC cfg F RFof P pd E progP sc frC closedC push pointedC ownC isC2C
        ovR ovV fitsV sigNV sigNS pfresh spNS lkNS mdNS retNV selfPart slotNC clobNV scW pushP spW21 ownEqC slotSelf roomS virtNS tails
        hA stat1 stat2 hT negCall
