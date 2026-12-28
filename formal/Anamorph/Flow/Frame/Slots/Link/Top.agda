-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- framePass step 3 composed (plan 0.16 §3): the link (Whole.agda) of the
-- program the extracted check passes (Comp.agda: progSlotsOk, Program.hs's
-- final gate), its run premise only the trusted one. Of each function's
-- run: the stack discipline (Defs.Disc) and, of one of (1), the frame in
-- the address space (FrameFits, FrameDisc) and at each call the slots'
-- accesses and the discipline (SlotAcc, CallK, NoWrapS). What the link asks
-- besides (StatC, SlotsIn, TgtIn of (1); StatC, NegC of (2)) the check
-- gives of each call statement of the function's blocks (Lift.agda,
-- Clean.agda), and LinkMono carries it through the calls' bodies.
-- (cp: the memory cell's bits less one, Flow.Sem's Floats' cellP)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕC
import Data.Integer.Base as ℤC
open import Data.Bool.Base using (Bool)

module Anamorph.Flow.Frame.Slots.Link.Top (cp : ℕ) (dn : Bool) where

open import Haskell.Prelude using (Bool; True; False; _&&_; _||_; not; all; elem; List; []; _∷_; _++_; Integer; String; Maybe; Just; Nothing; maybe; fst; snd; concatMap; map; iFoldableList; iEqList; iEqChar)
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Integer.Base as ℤ using (+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym; trans; cong)
open import Data.Empty using (⊥)
open import Data.Unit.Base using (⊤; tt)
open import Data.Maybe.Base using (just)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Eval using (module Meaning)
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)
open import Anamorph.Prim.Names.Laws using (_∉N_; eqS-refl)
open import Anamorph.Flow.Live using (LiveCfg; lcOverlaps; lcSigs; lcClobbers)
open import Anamorph.Flow.Sem using (Floats; RegFile; sigAt; St; regs; done; cut; callGs; callGv; mach; module Run)
open import Anamorph.Flow.Sem.Graph using (module Graph)
open import Anamorph.Flow.Sem.Prog hiding (depthOf)
open import Anamorph.Flow.Frame.Sp using (SpCfg; scSp)
open import Anamorph.Flow.Frame.Slots (ℤC.+_ (ℕC.suc cp)) dn
open import Anamorph.Flow.Frame.Slots.Link.Out cp dn using (rwFrOf; ClosedOut)
open import Anamorph.Flow.FixCall using (params; isSlot)
open import Anamorph.Flow.Frame.Slots.Ints cp dn using (&&-l; &&-r; all-in)
open import Anamorph.Flow.Frame.Slots.Run cp dn using (module RunAcc)
open import Anamorph.Flow.Frame.Slots.Stale cp dn using (module StaleP)
open import Anamorph.Flow.Sem.LinkMono using (module LinkMono)
open import Anamorph.Flow.Frame.Slots.Link cp dn using (module SlotsLink)
open import Anamorph.Flow.Frame.Slots.Link.Whole cp dn using (module SlotsWhole)
open import Anamorph.Flow.Sem.Tails using (module TailsOf)
open import Anamorph.Prim.Names.Laws using (_∈N_)
open import Anamorph.Flow.Live using (lcAll)
open import Anamorph.Flow.Frame.Slots.Link.Lift cp dn using (module LiftA; module LiftP)
open import Anamorph.Flow.Frame.Slots.Link.Clean cp dn using (module SlotsClean)

module SlotsTop (cfg : LiveCfg) (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (pd : pDown P ≡ dn) (E : Env cp) (progP : List Func) (sc : SpCfg)
  (frOf : Func → HM.Maybe (List Region HT.× FrameIO))
  (closed : ∀ tv f → lookupM (+ tv) (Prog.byEntry cfg F RFof P E progP) ≡ HM.Just f → ClosedOut (rwFrOf sc frOf fBlocks) (Prog.byEntry cfg F RFof P E progP) fEntry fBlocks f)
  (push : Conv → Integer) (pointed : List Integer) (own : Integer → List (Integer HT.× W)) (isC2 : Integer → Bool) where

  open SlotsLink cfg F RFof P pd E progP sc frOf closed push pointed own isC2
    using (AfterR; Alike; ArgsFresh; C1; CallD; CallK; CallR; module Disc; EntryR; ExtP; FrameDisc; FrameFits; G; NegC; NoWrapS; RoomAt; module PP; module PQ; ProtoNm; RetFR; RetR; Site; SlotAcc; StatC; TgtIn; baseOf; case1; enterG; progQ; tailG; Dof; flo; s0g; module Premised)
  module SC = SlotsClean cfg F RFof P pd E progP sc frOf closed push pointed own isC2 using (module LiftD; slotsIn)

  module T
    (ovR   : ∀ tv r → case1 tv ≡ HM.Just r → ∀ g x → In g (HT.fst r) → (regName x ≡ rgName g → ⊥) → rgName g ∉N lcOverlaps cfg (regName x))
    (ovV   : ∀ tv r → case1 tv ≡ HM.Just r → ∀ g m → In g (HT.fst r) → (m ≡ rgName g → ⊥) → m ∉N lcOverlaps cfg (rgName g))
    (fitsV : ∀ tv r → case1 tv ≡ HM.Just r → ∀ g → In g (HT.fst r) → RegFile.Fits (RFof tv) (rgVar g))
    (sigNV : ∀ tv r → case1 tv ≡ HM.Just r → ∀ t ps p → sigAt (lcSigs cfg) t ≡ HM.Just ps → In p (params ps) → ∀ g → In g (HT.fst r) → (regName p ≡ rgName g → ⊥))
    (sigNS : ∀ t ps p → sigAt (lcSigs cfg) t ≡ HM.Just ps → In p (params ps) → isSlot (regName p) ≡ False)
    (pfresh : ∀ tv r → case1 tv ≡ HM.Just r → ∀ g → In g (HT.fst r) → ProtoNm (rgName g) → ⊥)
    (spNS : isSlot (regName (pSp P)) ≡ False)
    (lkNS : ∀ l → pLink P ≡ HM.Just l → isSlot (regName l) ≡ False)
    (mdNS : ∀ m v → In (m HT., v) (pModes P) → isSlot (regName m) ≡ False)
    (retNV : ∀ tv r → case1 tv ≡ HM.Just r → ∀ f → lookupM (+ tv) PP.byEntry ≡ HM.Just f
           → ∀ n → HP.elem n (fRets f) ≡ True → isSlot n ≡ False → ∀ gr → In gr (HT.fst r) → n ≡ rgName gr → ⊥)
    (selfPart : SelfPart cfg)
    (slotNC : ∀ c n → isSlot n ≡ True → PP.clobB c n ≡ False)
    (clobNV : ∀ tv r → case1 tv ≡ HM.Just r → ∀ g → In g (HT.fst r) → ∀ c m → In m (lcClobbers cfg c) → m ≡ rgName g → ⊥)
    (scW    : regW (scSp sc) ≡ regW (pSp P))
    (pushP  : ∀ c → push c ≡ + pPush P c)
    (spW21  : 21 ℕ.≤ PP.spW)
    (ownEq  : ∀ tv r → case1 tv ≡ HM.Just r → fiOwn (HT.fst (HT.snd r)) ≡ own (+ tv))
    (slotSelf : ∀ s n → isSlot s ≡ True → (n ≡ s → ⊥) → n ∉N lcOverlaps cfg s)
    -- each slot a call of (1) passes has room in its target's file, of
    -- each call statement of a function of (1) and each target it may have
    (roomS : ∀ k r f → case1 k ≡ HM.Just r → lookupM (+ k) PP.byEntry ≡ HM.Just f → ∀ b → In b (fBlocks f) → ∀ t c xs rs → In (Call t c xs rs) (bStmts b)
           → ∀ tv → TgtIn tv t → RoomAt r tv (t , c , xs))
    (virtNS : ∀ n → pVirtual P n ≡ False → isSlot n ≡ False)
    (tails : TailsOf.Of.TailsOK cfg F RFof P E progP)
    -- the check's facts of each call statement of a function's blocks
    (hA : ∀ k f → lookupM (+ k) PP.byEntry ≡ HM.Just f → ∀ b → In b (fBlocks f) → ∀ t c xs rs → In (Call t c xs rs) (bStmts b) → ArgsFresh xs)
    (h1 : ∀ k r f → case1 k ≡ HM.Just r → lookupM (+ k) PP.byEntry ≡ HM.Just f → ∀ b → In b (fBlocks f) → ∀ s → In s (bStmts b)
        → stmtSlotsOk push pointed own isC2 (HT.fst (HT.snd r)) s ≡ True)
    (h2 : ∀ k f → case1 k ≡ HM.Nothing → lookupM (+ k) PP.byEntry ≡ HM.Just f → ∀ b → In b (fBlocks f) → ∀ s → In s (bStmts b) → stmtNoOwn pointed own s ≡ True)
    (hT : ∀ k f → lookupM (+ k) PP.byEntry ≡ HM.Just f → ∀ b → In b (fBlocks f) → ∀ t c xs rs → In (Call t c xs rs) (bStmts b)
        → ∀ σ t′ → Meaning.eval (mach F σ) t ≡ just t′ → TgtIn t′ t)
    (hN : ∀ t t′ → noOwnCall pointed own t ≡ True → In (+ t′) (callTargets pointed t) → NegC t′) where

    -- a call statement of a block of a function of the program: what the
    -- check gives of it
    stat1′ : ∀ tv r f → case1 tv ≡ HM.Just r → lookupM (+ tv) PP.byEntry ≡ HM.Just f → ∀ b → In b (fBlocks f) → ∀ t c xs rs → In (Call t c xs rs) (bStmts b)
           → StatC tv (t , c , xs)
    stat1′ tv r f e hf b bi t c xs rs si =
      hA tv f hf b bi t c xs rs si ,
      subst (λ (m : HM.Maybe C1) → HM.maybe ⊤ (λ r′ → (noStkArgs xs ≡ True) × (HP.maybe (noOwnCall pointed own t) (callSlotsOk push pointed own isC2 (HT.fst (HT.snd r′)) t c) (depthOf xs) ≡ True)) m) (sym e)
        (&&-l (noStkArgs xs) _ (h1 tv r f e hf b bi (Call t c xs rs) si) , &&-r (noStkArgs xs) _ (h1 tv r f e hf b bi (Call t c xs rs) si))

    stat2′ : ∀ tv f → case1 tv ≡ HM.Nothing → lookupM (+ tv) PP.byEntry ≡ HM.Just f → ∀ b → In b (fBlocks f) → ∀ t c xs rs → In (Call t c xs rs) (bStmts b)
           → StatC tv (t , c , xs)
    stat2′ tv f e hf b bi t c xs rs si =
      hA tv f hf b bi t c xs rs si ,
      subst (λ (m : HM.Maybe C1) → HM.maybe ⊤ (λ r′ → (noStkArgs xs ≡ True) × (HP.maybe (noOwnCall pointed own t) (callSlotsOk push pointed own isC2 (HT.fst (HT.snd r′)) t c) (depthOf xs) ≡ True)) m) (sym e) tt

    tgtIn′ : ∀ tv f → lookupM (+ tv) PP.byEntry ≡ HM.Just f → ∀ b → In b (fBlocks f) → ∀ t c xs rs → In (Call t c xs rs) (bStmts b)
           → ∀ σ t′ → Meaning.eval (mach F σ) t ≡ just t′ → TgtIn t′ t
    tgtIn′ tv f hf b bi t c xs rs si σ t′ et = hT tv f hf b bi t c xs rs si σ t′ et

    neg′ : ∀ tv f → case1 tv ≡ HM.Nothing → lookupM (+ tv) PP.byEntry ≡ HM.Just f → ∀ b → In b (fBlocks f) → ∀ t c xs rs → In (Call t c xs rs) (bStmts b)
         → ∀ σ t′ → Meaning.eval (mach F σ) t ≡ just t′ → NegC t′
    neg′ tv f e hf b bi t c xs rs si σ t′ et r′ e′ =
      hN t t′ (h2 tv f e hf b bi (Call t c xs rs) si) (tgtIn′ tv f hf b bi t c xs rs si σ t′ et r′ e′) r′ e′

    open Premised ovR ovV fitsV sigNV sigNS pfresh spNS lkNS mdNS retNV virtNS tails
    module WH = SlotsWhole.Whole cfg F RFof P pd E progP sc frOf closed push pointed own isC2
                 ovR ovV fitsV sigNV sigNS pfresh spNS lkNS mdNS retNV selfPart slotNC clobNV scW pushP spW21 ownEq slotSelf virtNS tails
                 using (prog-sim; outside; outsideCut)

    -- The trusted premise of a function's run: the discipline, and of
    -- one of (1) the frame in the address space and each call's slots'
    -- accesses and discipline.
    CaseC : ∀ n tv → G
          → (Site → ∀ {t args avs c σ σ′ ev} → done (PP.callsAt n tv) t args avs c σ σ′ ev → Set)
          → (Site → ∀ {t args avs c σ ev} → cut (PP.callsAt n tv) t args avs c σ ev → Set)
          → (m : HM.Maybe C1) → case1 tv ≡ m
          → ∀ {bs a σ e fin} → Graph.Runs cfg F (RFof tv) (PP.callsAt n tv) bs a σ e fin → Set
    CaseC n tv g DW DK HM.Nothing  _ {bs} run =
      StaleP.BlocksP.AvR cfg F (RFof tv) (PP.callsAt n tv) (Dof g) (λ t c xs dn → DW (t , c , xs) dn) (λ t c xs k → DK (t , c , xs) k) bs run
    CaseC n tv g DW DK (HM.Just r) e {bs} run =
      FrameFits (s0g g) (HT.fst r) × FrameDisc (s0g g) (flo g) (HT.fst r)
      × RunAcc.BlocksA.AccR cfg F (RFof tv) (PP.callsAt n tv) sc (HT.fst r) (HT.fst (HT.snd r)) (s0g g) (baseOf (s0g g)) (Dof g)
          (λ t c xs {tv = t′} {gs′ = gs} {avs = vs} {σ = σ} dn → DW (t , c , xs) dn × (SlotAcc r (s0g g) (t , c , xs) σ × (CallK tv g (t , c , xs) t′ σ gs vs c × NoWrapS r (t , c , xs) σ gs vs c)))
          (λ t c xs {tv = t′} {gs′ = gs} {avs = vs} {σ = σ} k → DK (t , c , xs) k × (SlotAcc r (s0g g) (t , c , xs) σ × (CallK tv g (t , c , xs) t′ σ gs vs c × NoWrapS r (t , c , xs) σ gs vs c)))
          bs run

    RunC : ∀ n tv → G
         → (Site → ∀ {t args avs c σ σ′ ev} → done (PP.callsAt n tv) t args avs c σ σ′ ev → Set)
         → (Site → ∀ {t args avs c σ ev} → cut (PP.callsAt n tv) t args avs c σ ev → Set)
         → ∀ {bs a σ e fin} → Graph.Runs cfg F (RFof tv) (PP.callsAt n tv) bs a σ e fin → Set
    RunC n tv g DW DK {bs} run = Disc.DBlocks.DR n tv g DW bs run × CaseC n tv g DW DK (case1 tv) refl run

    convC : ∀ n tv g f → lookupM (+ tv) PP.byEntry ≡ HM.Just f
          → (DW₁ DW₂ : Site → ∀ {t args avs c σ σ′ ev} → done (PP.callsAt n tv) t args avs c σ σ′ ev → Set)
          → (DK₁ DK₂ : Site → ∀ {t args avs c σ ev} → cut (PP.callsAt n tv) t args avs c σ ev → Set)
          → (∀ x {t args avs c σ σ′ ev} (d : done (PP.callsAt n tv) t args avs c σ σ′ ev) → DW₁ x d → DW₂ x d)
          → (∀ x {t args avs c σ ev} (k : cut (PP.callsAt n tv) t args avs c σ ev) → DK₁ x k → DK₂ x k)
          → (m : HM.Maybe C1) → (e : case1 tv ≡ m)
          → ∀ {a σ ev fin} (run : Graph.Runs cfg F (RFof tv) (PP.callsAt n tv) (fBlocks f) a σ ev fin)
          → CaseC n tv g DW₁ DK₁ m e run → CaseP n tv g DW₂ DK₂ m e run
    convC n tv g f hf DW₁ DW₂ DK₁ DK₂ mw mk HM.Nothing e run h =
      LiftP.liftR cfg F (RFof tv) (PP.callsAt n tv) (Dof g) (fBlocks f)
        (λ t c xs dn → DW₁ (t , c , xs) dn) (λ t c xs {tv = t′} dn → DW₂ (t , c , xs) dn × (StatC tv (t , c , xs) × NegC t′))
        (λ t c xs k → DK₁ (t , c , xs) k) (λ t c xs {tv = t′} k → DK₂ (t , c , xs) k × (StatC tv (t , c , xs) × NegC t′))
        (λ b bi t c xs rs si {σ} {t′} et ea dn w → mw (t , c , xs) dn w , (stat2′ tv f e hf b bi t c xs rs si , neg′ tv f e hf b bi t c xs rs si σ t′ et))
        (λ b bi t c xs rs si {σ} {t′} et ea k w → mk (t , c , xs) k w , (stat2′ tv f e hf b bi t c xs rs si , neg′ tv f e hf b bi t c xs rs si σ t′ et))
        run h
    convC n tv g f hf DW₁ DW₂ DK₁ DK₂ mw mk (HM.Just r) e run (ff , fd , acc) =
      ff , fd ,
      LiftA.liftR cfg F (RFof tv) (PP.callsAt n tv) sc (HT.fst r) (HT.fst (HT.snd r)) (s0g g) (baseOf (s0g g)) (Dof g) (fBlocks f)
        (λ t c xs {tv = t′} {gs′ = gs} {avs = vs} {σ = σ} dn → DW₁ (t , c , xs) dn × (SlotAcc r (s0g g) (t , c , xs) σ × (CallK tv g (t , c , xs) t′ σ gs vs c × NoWrapS r (t , c , xs) σ gs vs c)))
        (λ t c xs {tv = t′} {gs′ = gs} {avs = vs} {σ = σ} dn → DW₂ (t , c , xs) dn × (StatC tv (t , c , xs) × (SlotAcc r (s0g g) (t , c , xs) σ × CallD r tv g (t , c , xs) t′ σ gs vs c)))
        (λ t c xs {tv = t′} {gs′ = gs} {avs = vs} {σ = σ} k → DK₁ (t , c , xs) k × (SlotAcc r (s0g g) (t , c , xs) σ × (CallK tv g (t , c , xs) t′ σ gs vs c × NoWrapS r (t , c , xs) σ gs vs c)))
        (λ t c xs {tv = t′} {gs′ = gs} {avs = vs} {σ = σ} k → DK₂ (t , c , xs) k × (StatC tv (t , c , xs) × (SlotAcc r (s0g g) (t , c , xs) σ × CallD r tv g (t , c , xs) t′ σ gs vs c)))
        (λ b bi t c xs rs si {σ} {t′} et ea dn (w , sa , ck , nw) →
           mw (t , c , xs) dn w , (stat1′ tv r f e hf b bi t c xs rs si , (sa , (ck , (SC.slotsIn tv r f e hf b bi t c xs rs si (h1 tv r f e hf b bi (Call t c xs rs) si) , (tgtIn′ tv f hf b bi t c xs rs si σ t′ et , (nw , roomS tv r f e hf b bi t c xs rs si t′ (tgtIn′ tv f hf b bi t c xs rs si σ t′ et))))))))
        (λ b bi t c xs rs si {σ} {t′} et ea k (w , sa , ck , nw) →
           mk (t , c , xs) k w , (stat1′ tv r f e hf b bi t c xs rs si , (sa , (ck , (SC.slotsIn tv r f e hf b bi t c xs rs si (h1 tv r f e hf b bi (Call t c xs rs) si) , (tgtIn′ tv f hf b bi t c xs rs si σ t′ et , (nw , roomS tv r f e hf b bi t c xs rs si t′ (tgtIn′ tv f hf b bi t c xs rs si σ t′ et))))))))
        run acc

    conv : ∀ n tv g f → lookupM (+ tv) PP.byEntry ≡ HM.Just f
         → (DW₁ DW₂ : Site → ∀ {t args avs c σ σ′ ev} → done (PP.callsAt n tv) t args avs c σ σ′ ev → Set)
         → (DK₁ DK₂ : Site → ∀ {t args avs c σ ev} → cut (PP.callsAt n tv) t args avs c σ ev → Set)
         → (∀ x {t args avs c σ σ′ ev} (d : done (PP.callsAt n tv) t args avs c σ σ′ ev) → DW₁ x d → DW₂ x d)
         → (∀ x {t args avs c σ ev} (k : cut (PP.callsAt n tv) t args avs c σ ev) → DK₁ x k → DK₂ x k)
         → ∀ {a σ ev fin} (run : Graph.Runs cfg F (RFof tv) (PP.callsAt n tv) (fBlocks f) a σ ev fin)
         → RunC n tv g DW₁ DK₁ run → RunP n tv g DW₂ DK₂ run
    conv n tv g f hf DW₁ DW₂ DK₁ DK₂ mw mk run (d , cc) =
      SC.LiftD.liftR n tv g (fBlocks f) DW₁ DW₂ (λ b bi t c xs rs si et ea dn w → mw (t , c , xs) dn w) run d ,
      convC n tv g f hf DW₁ DW₂ DK₁ DK₂ mw mk (case1 tv) refl run cc

    module LM = LinkMono cfg F RFof cfg RFof P E progP progQ G Site CallR EntryR OutR RetR RetFR AfterR enterG tailG RunC RunP ExtP ExtTailP conv
                 using (module L₁; bodyM; doneM; cutM)

    -- The theorem, of the trusted premise: a run of the input program
    -- from a function is matched by one of the output, the same events,
    -- ending related.
    progSimC : ∀ n {tv g σ τ e r} → EntryR tv g σ τ → (b : PP.RunsAt n tv σ e r) → LM.L₁.BodyP n tv g b
             → Σ (HM.Maybe St) (λ r′ → PQ.RunsAt n tv τ e r′ × LP.ResR tv g (PP.bodyRets tv) r r′)
    progSimC n {tv} {g} R b p = WH.prog-sim n R b (LM.bodyM n tv g b p)

    -- and from outside (a caller of (2), the system's call of an entry)
    outsideC : ∀ n k → case1 k ≡ HM.Nothing → ∀ {g tv args avs c σ σ′ ev t c′ xs}
             → PP.HoldsBytes σ → PP.OkAt k (regs σ) → ArgsFresh xs → NegC tv → Σ (List ℕ) (λ ve → args ≡ callGs cfg tv xs ve)
             → (d : done (PP.callsAt (suc n) k) tv args avs c σ σ′ ev) → LM.L₁.DoneP (suc n) k g (t , c′ , xs) d
             → Σ St (λ τ′ → done (PQ.callsAt (suc n) k) tv args avs c σ τ′ ev × Alike k (Dof g) σ′ τ′)
    outsideC n k e {g} {tv} {args} {avs} {c} {σ} {σ′} {ev} {t} {c′} {xs} hb okk af neg ga d p =
      WH.outside n k e {g} {tv} {args} {avs} {c} {σ} {σ′} {ev} {t} {c′} {xs} hb okk af neg ga d (LM.doneM (suc n) k g (t , c′ , xs) d p)

    outsideCutC : ∀ n k → case1 k ≡ HM.Nothing → ∀ {g tv args avs c σ ev t c′ xs}
                → PP.HoldsBytes σ → PP.OkAt k (regs σ) → ArgsFresh xs → NegC tv → Σ (List ℕ) (λ ve → args ≡ callGs cfg tv xs ve)
                → (d : cut (PP.callsAt (suc n) k) tv args avs c σ ev) → LM.L₁.CutP (suc n) k g (t , c′ , xs) {tv} {args} {avs} {c} {σ} {ev} d
                → cut (PQ.callsAt (suc n) k) tv args avs c σ ev
    outsideCutC n k e {g} {tv} {args} {avs} {c} {σ} {ev} {t} {c′} {xs} hb okk af neg ga d p =
      WH.outsideCut n k e {g} {tv} {args} {avs} {c} {σ} {ev} {t} {c′} {xs} hb okk af neg ga d (LM.cutM (suc n) k g (t , c′ , xs) {tv} {args} {avs} {c} {σ} {ev} d p)

    -- the same, of the trusted premise for every run of the call (a
    -- premise its users pass whole)
    outsideAllC : ∀ n k → case1 k ≡ HM.Nothing → ∀ {g tv args avs c σ t c′ xs}
                → PP.HoldsBytes σ → PP.OkAt k (regs σ) → ArgsFresh xs → NegC tv → Σ (List ℕ) (λ ve → args ≡ callGs cfg tv xs ve)
                → (∀ {σ′ ev} (d : done (PP.callsAt (suc n) k) tv args avs c σ σ′ ev) → LM.L₁.DoneP (suc n) k g (t , c′ , xs) d)
                → ∀ {σ′ ev} → done (PP.callsAt (suc n) k) tv args avs c σ σ′ ev
                → Σ St (λ τ′ → done (PQ.callsAt (suc n) k) tv args avs c σ τ′ ev × Alike k (Dof g) σ′ τ′)
    outsideAllC n k e {g} {tv} {args} {avs} {c} {σ} {t} {c′} {xs} hb okk af neg ga rp {σ′} {ev} d =
      outsideC n k e {g} {tv} {args} {avs} {c} {σ} {σ′} {ev} {t} {c′} {xs} hb okk af neg ga d (rp d)

    outsideCutAllC : ∀ n k → case1 k ≡ HM.Nothing → ∀ {g tv args avs c σ t c′ xs}
                   → PP.HoldsBytes σ → PP.OkAt k (regs σ) → ArgsFresh xs → NegC tv → Σ (List ℕ) (λ ve → args ≡ callGs cfg tv xs ve)
                   → (∀ {ev} (d : cut (PP.callsAt (suc n) k) tv args avs c σ ev) → LM.L₁.CutP (suc n) k g (t , c′ , xs) {tv} {args} {avs} {c} {σ} {ev} d)
                   → ∀ {ev} → cut (PP.callsAt (suc n) k) tv args avs c σ ev → cut (PQ.callsAt (suc n) k) tv args avs c σ ev
    outsideCutAllC n k e {g} {tv} {args} {avs} {c} {σ} {t} {c′} {xs} hb okk af neg ga rc {ev} d =
      outsideCutC n k e {g} {tv} {args} {avs} {c} {σ} {ev} {t} {c′} {xs} hb okk af neg ga d (rc d)
