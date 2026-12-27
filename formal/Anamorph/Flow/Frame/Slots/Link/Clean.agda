-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- framePass step 3's composition (plan 0.16 §3): the run's premise left
-- (the stack discipline and the frame in the address space), and the
-- link's (Link.agda's RunP) from it and the program's check
-- (Comp.agda). This file: the discipline (Defs.Disc) of a run with a
-- smaller predicate of each call's result, lifted as Lift.agda does
-- RunAcc's and Stale's.
-- (cp: the memory cell's bits less one, Flow.Sem's Floats' cellP)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕC
import Data.Integer.Base as ℤC
open import Data.Bool.Base using (Bool)

module Anamorph.Flow.Frame.Slots.Link.Clean (cp : ℕ) (dn : Bool) where

open import Haskell.Prelude using (Bool; True; False; List; []; _∷_; Integer)
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Integer.Base as ℤ using (+_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Maybe.Base using (just)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Eval using (module Meaning)
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there; lookup-in)
open import Anamorph.Flow.Live using (LiveCfg)
open import Anamorph.Flow.Sem using (St; regs; Floats; RegFile; World; module Run; module RunCore; callGs; callGv; mach; done; cut)
open import Anamorph.Flow.Sem.Graph using (module Graph)
open import Anamorph.Flow.Sem.Prog hiding (depthOf)
open import Anamorph.Flow.Frame.Sp using (SpCfg; slotOff)
open import Anamorph.Flow.Frame.Slots (ℤC.+_ (ℕC.suc cp)) dn
open import Anamorph.Flow.Frame.Slots.Link.Out cp dn using (rwFrOf; ClosedOut)
open import Anamorph.Flow.Frame.Slots.Link.Defs cp dn using (module SlotsDefs)
open import Anamorph.Flow.Frame.Slots.Link.Args cp using (noff-nsp)
open import Anamorph.Flow.Frame.Slots.Ints cp dn using (&&-l; &&-r; all-in)
open import Anamorph.Flow.Frame.Slots.Sound cp dn using (rw-b)
open import Anamorph.Flow.Prop.EqE using (eqI-ok′)
open import Anamorph.Flow.FixCall using (nameOff)
open import Anamorph.Prim using (eqI)
open import Anamorph.Flow.Cases using (typedE)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; subst)
open import Data.Product.Base using (proj₁; proj₂)

mbF : ∀ {A : Set} (m : HM.Maybe A) (f : A → Bool) → HP.maybe False f m ≡ True → Σ A (λ a → m ≡ HM.Just a)
mbF (HM.Just a) f h = a , refl

orF : ∀ (a b : Bool) → a ≡ False → (a HP.|| b) ≡ True → b ≡ True
orF False b e h = h

in-map : ∀ {A B : Set} (f : A → B) (x : A) (xs : List A) → In x xs → In (f x) (HP.map f xs)
in-map f x (y ∷ xs) in-here     = in-here
in-map f x (y ∷ xs) (in-there i) = in-there (in-map f x xs i)

andT : ∀ {a b : Bool} → a ≡ True → b ≡ True → (a HP.&& b) ≡ True
andT refl refl = refl

allL : ∀ {A : Set} (p : A → Bool) (xs ys : List A) → HP.all p (xs HP.++ ys) ≡ True → HP.all p xs ≡ True
allL p []       ys h = refl
allL p (x ∷ xs) ys h = andT (&&-l (p x) _ h) (allL p xs ys (&&-r (p x) _ h))

allR : ∀ {A : Set} (p : A → Bool) (xs ys : List A) → HP.all p (xs HP.++ ys) ≡ True → HP.all p ys ≡ True
allR p []       ys h = h
allR p (x ∷ xs) ys h = allR p xs ys (&&-r (p x) _ h)

module SlotsClean (cfg : LiveCfg) (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (pd : pDown P ≡ dn) (E : Env cp) (progP : List Func) (sc : SpCfg)
  (frOf : Func → HM.Maybe (List Region HT.× FrameIO))
  (closed : ∀ tv f → lookupM (+ tv) (Prog.byEntry cfg F RFof P E progP) ≡ HM.Just f → ClosedOut (rwFrOf sc frOf fBlocks) (Prog.byEntry cfg F RFof P E progP) fEntry fBlocks f)
  (push : Conv → Integer) (pointed : List Integer) (own : Integer → List (Integer HT.× W)) (isC2 : Integer → Bool) where

  open SlotsDefs cfg F RFof P pd E progP sc frOf closed push pointed own isC2

  module LiftD (n tv : ℕ) (g : G) (bs : List Block)
    (DW₁ DW₂ : Site → ∀ {t args avs c σ σ′ ev} → done (PP.callsAt n tv) t args avs c σ σ′ ev → Set)
    (cw : ∀ b → In b bs → ∀ t c xs rs → In (Call t c xs rs) (bStmts b) → ∀ {σ t′ avs σ′ ev}
        → Meaning.eval (mach F σ) t ≡ just t′ → Run.evalAll cfg F (RFof tv) (PP.callsAt n tv) σ (HP.map argVal xs) ≡ just avs
        → (dn : done (PP.callsAt n tv) t′ (callGs cfg t′ xs avs) (callGv cfg (regs σ) t′ xs avs) c σ σ′ ev) → DW₁ (t , c , xs) dn → DW₂ (t , c , xs) dn) where

    module D1 = Disc n tv g DW₁
    module D2 = Disc n tv g DW₂
    module IA = Run cfg F (RFof tv) (PP.callsAt n tv)
    open Graph cfg F (RFof tv) (PP.callsAt n tv)

    liftS : ∀ b → In b bs → ∀ {σ s σ′ ev} → In s (bStmts b) → (x : IA.Exec1 σ s σ′ ev) → D1.DS x → D2.DS x
    liftS b bi si (RunCore.xStore _ _)  h = h
    liftS b bi si (RunCore.xCall {t = t} {c = c} {args = xs} {rs = rs} et ea dn _) (k , w) = k , cw b bi t c xs rs si et ea dn w
    liftS b bi si (RunCore.xAssign _ _) h = tt
    liftS b bi si RunCore.xComment      h = tt
    liftS b bi si RunCore.xIntrinsic    h = tt

    liftX : ∀ b → In b bs → ∀ {σ ss σ″ e} → (∀ s → In s ss → In s (bStmts b)) → (x : IA.Exec σ ss σ″ e) → D1.DX x → D2.DX x
    liftX b bi sub RunCore.xNil h = tt
    liftX b bi sub (RunCore.xCons {s = s} x xs) (d , dx) = liftS b bi (sub s in-here) x d , liftX b bi (λ s′ i → sub s′ (in-there i)) xs dx

    liftC : ∀ b → In b bs → ∀ {σ ss e} → (∀ s → In s ss → In s (bStmts b)) → (x : IA.ExecCut σ ss e) → D1.DC x → D2.DC x
    liftC b bi sub (RunCore.cHere k)  h = tt
    liftC b bi sub (RunCore.cThere {s = s} x xs) (d , dc) = liftS b bi (sub s in-here) x d , liftC b bi (λ s′ i → sub s′ (in-there i)) xs dc

    mutual
      liftR : ∀ {a σ e fin} (r : Runs bs a σ e fin) → D1.DBlocks.DR bs r → D2.DBlocks.DR bs r
      liftR rCut h = tt
      liftR (rStop {a = a} {b = b} hb x) h = liftX b (lookup-in bStart a bs b hb) (λ s i → i) x h
      liftR (rStopIn {a = a} {b = b} hb k) h = liftC b (lookup-in bStart a bs b hb) (λ s i → i) k h
      liftR (rOut hb) h = tt
      liftR (rBlock {a = a} {b = b} hb x go th) (dx , dt) = liftX b (lookup-in bStart a bs b hb) (λ s i → i) x dx , liftTh th dt

      liftTh : ∀ {nx σ e fin} (th : Then bs nx σ e fin) → D1.DBlocks.DTh bs th → D2.DBlocks.DTh bs th
      liftTh (tTo r) h = liftR r h
      liftTh tRet    h = tt
      liftTh tEnd    h = tt

  -- ---------------------------------------------------------------------------
  -- A call's slots in the caller's regions (SlotsIn), from the check: each
  -- slot argument's argOkS (its access in a region) at the offset stkOk
  -- reads it at, the slot's name one of a slot (callSlotsOk's slotName1)

  acc2 : ∀ gs a w o (m2 : HM.Maybe Integer) (d : Bool) → HP.maybe False (λ c′ → eqI c′ o) m2 ≡ True
       → HP.maybe d (λ c′ → typedE a HP.&& accessOk gs c′ (bytesOf w)) m2 ≡ True → accessOk gs o (bytesOf w) ≡ True
  acc2 gs a w o (HM.Just c′) d h1 h2 = subst (λ z → accessOk gs z (bytesOf w) ≡ True) (eqI-ok′ c′ o h1) (&&-r (typedE a) _ h2)

  mkS : Integer HT.× Reg → Arg
  mkS cr = MkArg (HT.snd cr) (MemE (regW (HT.snd cr)) (spPlus sc (HT.fst cr)))

  sIn2 : ∀ gs so t c kd (m : HM.Maybe Integer) → m ≡ HM.Just kd
       → HP.all (argOkS sc gs) (HP.maybe [] (λ k → HP.map (λ cr → MkArg (HT.snd cr) (MemE (regW (HT.snd cr)) (spPlus sc (HT.fst cr)))) (fiStk so t c k)) m) ≡ True
       → HP.maybe True (λ k → HP.all (λ cr → stkAt sc (HT.fst cr)) (fiStk so t c k)) m ≡ True
       → HP.maybe (noOwnCall pointed own t) (callSlotsOk push pointed own isC2 so t c) m ≡ True
       → ∀ cr → In cr (fiStk so t c kd) → accessOk gs (HT.fst cr) (bytesOf (regW (HT.snd cr))) ≡ True
  sIn2 gs so t c kd .(HM.Just kd) refl hA hB hC cr i =
    acc2 gs (spPlus sc (HT.fst cr)) (regW (HT.snd cr)) (HT.fst cr) (slotOff sc (spPlus sc (HT.fst cr))) _
      (all-in (λ cr′ → stkAt sc (HT.fst cr′)) (fiStk so t c kd) hB i)
      (orF _ _
        (noff-nsp (regName (HT.snd cr))
          (proj₁ (mbF (nameOff (regName (HT.snd cr))) _
            (all-in (slotName1 push kd c) (fiStk so t c kd) (allL _ (fiStk so t c kd) _ (&&-l (HP.all (slotName1 push kd c) (fiStk so t c kd HP.++ fiGot so t c kd)) _ hC)) i)))
          (proj₂ (mbF (nameOff (regName (HT.snd cr))) _
            (all-in (slotName1 push kd c) (fiStk so t c kd) (allL _ (fiStk so t c kd) _ (&&-l (HP.all (slotName1 push kd c) (fiStk so t c kd HP.++ fiGot so t c kd)) _ hC)) i))))
        (&&-r (depthOk gs (mkS cr)) _ (all-in (argOkS sc gs) (HP.map mkS (fiStk so t c kd)) hA (in-map mkS cr (fiStk so t c kd) i))))

  -- each statement of a block of a function of (1): the check's
  okS2 : ∀ (r : C1) f b s → Σ Func (λ f′ → (HM.Just f ≡ HM.Just f′) × (rwOf f′ ≡ HM.Just r)) → In b (fBlocks f) → In s (bStmts b)
       → stmtOkS sc (HT.fst r) (HT.fst (HT.snd r)) s ≡ True
  okS2 r f b s (.f , refl , erw) bi si =
    all-in (stmtOkS sc (HT.fst r) (HT.fst (HT.snd r))) (bStmts b)
      (&&-l (HP.all (stmtOkS sc (HT.fst r) (HT.fst (HT.snd r))) (bStmts b)) _
        (all-in (blockOkS sc (HT.fst r) (HT.fst (HT.snd r))) (fBlocks f)
          (&&-l (HP.all (blockOkS sc (HT.fst r) (HT.fst (HT.snd r))) (fBlocks f)) _
            (&&-r (regionsOk (fBlocks f) (HT.fst r)) _ (proj₁ (rw-b (slotsOk sc (HT.fst r) (HT.fst (HT.snd r)) (fBlocks f)) (rw-just f r erw)))))
          bi))
      si

  okS : ∀ tv r f → case1 tv ≡ HM.Just r → lookupM (+ tv) PP.byEntry ≡ HM.Just f → ∀ b → In b (fBlocks f) → ∀ s → In s (bStmts b)
      → stmtOkS sc (HT.fst r) (HT.fst (HT.snd r)) s ≡ True
  okS tv r f e h b bi s si =
    okS2 r f b s (proj₁ (mb-just (lookupM (+ tv) PP.byEntry) r e) , trans (sym h) (proj₁ (proj₂ (mb-just (lookupM (+ tv) PP.byEntry) r e))) , proj₂ (proj₂ (mb-just (lookupM (+ tv) PP.byEntry) r e))) bi si

  slotsIn : ∀ tv r f → case1 tv ≡ HM.Just r → lookupM (+ tv) PP.byEntry ≡ HM.Just f → ∀ b → In b (fBlocks f) → ∀ t c xs rs → In (Call t c xs rs) (bStmts b)
          → stmtSlotsOk push pointed own isC2 (HT.fst (HT.snd r)) (Call t c xs rs) ≡ True
          → SlotsIn r (t , c , xs)
  slotsIn tv r f e h b bi t c xs rs si hs kd dk cr i =
    sIn2 (HT.fst r) (HT.fst (HT.snd r)) t c kd (depthOf xs) dk
      (allR (argOkS sc (HT.fst r)) xs (stkArgs sc (HT.fst (HT.snd r)) t c xs)
        (&&-l (HP.all (argOkS sc (HT.fst r)) (xs HP.++ stkArgs sc (HT.fst (HT.snd r)) t c xs)) _ (&&-r (exprOkS sc (HT.fst r) t) _ (okS tv r f e h b bi (Call t c xs rs) si))))
      (&&-l (stkOk sc (HT.fst (HT.snd r)) t c xs) _
        (&&-r (HP.all (resCode (HT.fst r)) rs) _
          (&&-r (HP.all (argOkS sc (HT.fst r)) (xs HP.++ stkArgs sc (HT.fst (HT.snd r)) t c xs)) _ (&&-r (exprOkS sc (HT.fst r) t) _ (okS tv r f e h b bi (Call t c xs rs) si)))))
      (&&-r (noStkArgs xs) _ hs) cr i
