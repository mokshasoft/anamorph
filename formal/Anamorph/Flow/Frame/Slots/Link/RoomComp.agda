-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- Room for each slot a call passes, in its target's file (plan 0.16, step
-- 3's link: Top.agda's roomS, of each call statement of a function of
-- (1)), of the program check's progRoomOk (Frame/Slots/Room.agda) and a
-- table's room in the files (Pipeline/FrameRoom.agda's room-tab, given
-- here as roomTab). A call's target the link may meet is a function of
-- (1) among the call's targets (TgtIn), or a function not of (1): either
-- way the table's entry of it, if any, has room for the slot.
-- (cp: the memory cell's bits less one, Flow.Sem's Floats' cellP)

open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕC
import Data.Integer.Base as ℤC
open import Data.Bool.Base using (Bool)

module Anamorph.Flow.Frame.Slots.Link.RoomComp (cp : ℕ) (dn : Bool) where

open import Haskell.Prelude using (Bool; True; False; _&&_; _||_; not; all; any; elem; List; []; _∷_; Integer; String; Maybe; Just; Nothing; maybe; if_then_else_; _==_; iEqInteger; fst; snd; _×_; _,_)
open import Haskell.Data.Maybe using (isJust)
import Haskell.Prelude as HP
import Haskell.Prim.Tuple as HT
open import Haskell.Law.Eq.Def using (equality)
import Haskell.Law.Eq.Def
open import Haskell.Law.Eq.Instances
open import Data.Product.Base using (Σ; proj₁; proj₂) renaming (_×_ to _⊗_; _,_ to _⸴_)
open import Data.Integer.Base as ℤ using (+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym; trans; cong)
open import Data.Empty using (⊥; ⊥-elim)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim using (leI)
open import Anamorph.IR.EvalI using (bitsI)
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there; keyed)
open import Anamorph.Flow.Live using (LiveCfg)
open import Anamorph.Flow.Sem using (Floats; RegFile)
open import Anamorph.Flow.Sem.Prog hiding (depthOf)
open import Anamorph.Flow.Frame.Sp using (SpCfg)
open import Anamorph.Flow.FixCall using (isSlot)
open import Anamorph.Flow.Frame.Slots (ℤC.+_ (ℕC.suc cp)) dn
import Anamorph.Flow.Frame.Slots.Room as SR
open import Anamorph.Flow.Frame.Slots.Ints cp dn using (&&-l; &&-r; all-in)
open import Anamorph.Flow.Prop.Seeds using (in-map′; in-map-inv′; NoDupK; nd-nil; nd-cons; UniqK; nodup-uniq; lookup-uniq)
open import Anamorph.Flow.Frame.Slots.Link.Defs cp dn using (module SlotsDefs)
open import Anamorph.Flow.Frame.Slots.Link.Comp cp dn using (module SlotsComp; nt-F; elem-key)

-- (Slots's memory cell, as Comp's)
uC : Integer
uC = ℤC.+_ (ℕC.suc cp)

-- (a Boolean's two values)
tf : ∀ {b : Bool} → b ≡ True → b ≡ False → ⊥
tf refl ()

-- what lookupFn finds: an entry of the list with that key
lf-mem-b : ∀ (a : Integer) (q : ProgFn) (fs : List ProgFn) (p : List Block × Maybe (List Region × FrameIO)) (b : Bool) → (fst q == a) ≡ b
         → (if b then Just (snd q) else lookupFn a fs) ≡ Just p
         → (lookupFn a fs ≡ Just p → Σ ProgFn (λ q′ → In q′ fs ⊗ ((fst q′ ≡ a) ⊗ (snd q′ ≡ p))))
         → Σ ProgFn (λ q′ → In q′ (q ∷ fs) ⊗ ((fst q′ ≡ a) ⊗ (snd q′ ≡ p)))
lf-mem-b a q fs p True  e refl k = q ⸴ in-here ⸴ equality (fst q) a e ⸴ refl
lf-mem-b a q fs p False e h    k = proj₁ (k h) ⸴ in-there (proj₁ (proj₂ (k h))) ⸴ proj₂ (proj₂ (k h))

lf-mem : ∀ (a : Integer) (fs : List ProgFn) p → lookupFn a fs ≡ Just p → Σ ProgFn (λ q → In q fs ⊗ ((fst q ≡ a) ⊗ (snd q ≡ p)))
lf-mem a []       p ()
lf-mem a (q ∷ fs) p h = lf-mem-b a q fs p (fst q == a) refl h (lf-mem a fs p)

-- (a Boolean's case)
just-of : ∀ (m : Maybe (List Region × FrameIO)) → isJust m ≡ True → Σ (List Region × FrameIO) (λ x → m ≡ Just x)
just-of (Just x) refl = x ⸴ refl

isC1-just : ∀ (m : Maybe (List Block × Maybe (List Region × FrameIO))) → maybe False (λ p → isJust (snd p)) m ≡ True
          → Σ (List Block × Maybe (List Region × FrameIO)) (λ p → (m ≡ Just p) ⊗ (isJust (snd p) ≡ True))
isC1-just (Just p) h = p ⸴ refl ⸴ h

-- (the semantics' table of what may be called)
lookupS-tab-b : ∀ (h g : Integer) (t : List (String × Integer)) (ts : List (Integer × List (String × Integer))) (n : String) (x : Integer) (b : Bool) → (h == g) ≡ b
              → SR.lookupS n (if b then t else SR.tabOf ts g) ≡ Just x
              → (SR.lookupS n (SR.tabOf ts g) ≡ Just x → Σ (List (String × Integer)) (λ t′ → In (g , t′) ts ⊗ (SR.lookupS n t′ ≡ Just x)))
              → Σ (List (String × Integer)) (λ t′ → In (g , t′) ((h , t) ∷ ts) ⊗ (SR.lookupS n t′ ≡ Just x))
lookupS-tab-b h g t ts n x True  e l k = t ⸴ subst (λ z → In (z , t) ((h , t) ∷ ts)) (equality h g e) in-here ⸴ l
lookupS-tab-b h g t ts n x False e l k = proj₁ (k l) ⸴ in-there (proj₁ (proj₂ (k l))) ⸴ proj₂ (proj₂ (k l))

-- a name the table of a function finds: in an entry of the function
lookupS-tab : ∀ (ts : List (Integer × List (String × Integer))) (g : Integer) (n : String) (x : Integer)
            → SR.lookupS n (SR.tabOf ts g) ≡ Just x → Σ (List (String × Integer)) (λ t′ → In (g , t′) ts ⊗ (SR.lookupS n t′ ≡ Just x))
lookupS-tab []             g n x ()
lookupS-tab ((h , t) ∷ ts) g n x l = lookupS-tab-b h g t ts n x (h == g) refl l (lookupS-tab ts g n x)

-- (room of a table that finds the name)
room-of : ∀ (t : List (String × Integer)) (r : Reg) (x : Integer) → SR.lookupS (regName r) t ≡ Just x → SR.roomIn t r ≡ True → leI (bitsI (regW r)) x ≡ True
room-of t r x e h = subst (λ m → maybe True (λ y → leI (bitsI (regW r)) y) m ≡ True) e h

-- (a disjunction whose left side is false)
or-F : ∀ {a b : Bool} → a ≡ False → (a || b) ≡ True → b ≡ True
or-F refl h = h

and-F : ∀ (a : Bool) {b : Bool} → b ≡ False → (a && b) ≡ False
and-F True  refl = refl
and-F False _    = refl

not-T : ∀ {b : Bool} → b ≡ True → not b ≡ False
not-T refl = refl

module SlotsRoomComp (cfg : LiveCfg) (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (pd : pDown P ≡ dn) (E : Env cp) (progP : List Func) (sc : SpCfg)
  (frOf : Func → Maybe (List Region HT.× FrameIO)) (push : Conv → Integer) (ns : List String) where

  open SlotsComp cfg F RFof P pd E progP sc frOf push ns

  -- the functions' entries distinct (the program check's)
  distinct-nd : ∀ (xs : List Func) → distinctI (progKeys (HP.map toFn xs)) ≡ True → NoDupK fEntry xs
  distinct-nd []       d = nd-nil
  distinct-nd (x ∷ xs) d =
    nd-cons (λ y i e → ⊥-elim (nt-F _ (&&-l _ _ d) (subst (λ z → elem z (progKeys (HP.map toFn xs)) ≡ True) e (elem-key (toFn y) (HP.map toFn xs) (in-map′ toFn y xs i)))))
            (distinct-nd xs (&&-r (not (elem (fEntry x) (progKeys (HP.map toFn xs)))) _ d))

  module OkR (ok : okP ≡ True)
    (tabs : List (Integer × List (String × Integer)))
    (rok : SR.progRoomOk uC dn tabs fsP ≡ True)
    (roomTab : ∀ tv cr → isSlot (regName cr) ≡ True
             → (∀ x → SR.lookupS (regName cr) (SR.tabOf tabs (+ tv)) ≡ Just x → leI (bitsI (regW cr)) x ≡ True)
             → RegFile.Room (RFof tv) cr) where
    open Ok ok
    open SlotsDefs cfg F RFof P pd E progP sc frC closedC push pointedC ownC isC2C using (C1; rwOf; case1; TgtIn; RoomAt)

    U : UniqK fEntry progP
    U = nodup-uniq fEntry progP (distinct-nd progP (&&-l _ _ ok))

    -- a function of the program the check takes as one of (1): one of
    -- the link's
    c1-m : ∀ tv (g : Func) → lookupM (+ tv) byE ≡ Just g → isJust (rwFr g) ≡ True → (m : Maybe C1) → rwOf g ≡ m → Σ C1 (λ r′ → case1 tv ≡ Just r′)
    c1-m tv g hg j Nothing   e = ⊥-elim (tf j (cong isJust (rwFrN g e)))
    c1-m tv g hg j (Just r′) e = r′ ⸴ trans (case1-of tv g hg) e

    c1-r : ∀ tv p (q : ProgFn) → isJust (snd p) ≡ True → fst q ≡ + tv → snd q ≡ p → Σ Func (λ g → In g progP ⊗ (q ≡ toFn g)) → Σ C1 (λ r′ → case1 tv ≡ Just r′)
    c1-r tv p q jp eq sq (g ⸴ ig ⸴ refl) =
      c1-m tv g (subst (λ a → lookupM a byE ≡ Just g) eq (lookup-uniq fEntry progP g U ig)) (subst (λ z → isJust (snd z) ≡ True) (sym sq) jp) (rwOf g) refl

    c1-q : ∀ tv p → isJust (snd p) ≡ True → Σ ProgFn (λ q → In q fsP ⊗ ((fst q ≡ + tv) ⊗ (snd q ≡ p))) → Σ C1 (λ r′ → case1 tv ≡ Just r′)
    c1-q tv p jp (q ⸴ iq ⸴ eq ⸴ sq) = c1-r tv p q jp eq sq (in-map-inv′ toFn q progP iq)

    c1Of : ∀ tv → SR.isC1Of uC dn fsP (+ tv) ≡ True → Σ C1 (λ r′ → case1 tv ≡ Just r′)
    c1Of tv h =
      c1-q tv (proj₁ (isC1-just (lookupFn (+ tv) fsP) h)) (proj₂ (proj₂ (isC1-just (lookupFn (+ tv) fsP) h)))
        (lf-mem (+ tv) fsP (proj₁ (isC1-just (lookupFn (+ tv) fsP) h)) (proj₁ (proj₂ (isC1-just (lookupFn (+ tv) fsP) h))))

    nj : ∀ {A : Set} {x : A} → Nothing ≡ Just x → ⊥
    nj ()

    nc-b : ∀ tv (b : Bool) → SR.isC1Of uC dn fsP (+ tv) ≡ b → case1 tv ≡ Nothing → b ≡ False
    nc-b tv False _ _ = refl
    nc-b tv True  e c = ⊥-elim (nj (trans (sym c) (proj₂ (c1Of tv e))))

    or-r : ∀ (a : Bool) {b : Bool} → b ≡ True → (a || b) ≡ True
    or-r True  h = refl
    or-r False h = h

    elem-inI : ∀ (y : Integer) (ys : List Integer) → In y ys → elem y ys ≡ True
    elem-inI y (z ∷ ys) in-here      = subst (λ b → (b || elem y ys) ≡ True) (sym (Haskell.Law.Eq.Def.eqReflexivity y)) refl
    elem-inI y (z ∷ ys) (in-there i) = or-r (y == z) (elem-inI y ys i)

    -- a target the link may meet: the program check's skip is not of it
    sk-m : ∀ tv t → TgtIn tv t → (m : Maybe C1) → case1 tv ≡ m → (SR.isC1Of uC dn fsP (+ tv) && not (elem (+ tv) (callTargets pointedC t))) ≡ False
    sk-m tv t ti Nothing   e = subst (λ b → (b && not (elem (+ tv) (callTargets pointedC t))) ≡ False) (sym (nc-b tv (SR.isC1Of uC dn fsP (+ tv)) refl e)) refl
    sk-m tv t ti (Just r′) e = and-F (SR.isC1Of uC dn fsP (+ tv)) (not-T (elem-inI (+ tv) (callTargets pointedC t) (ti r′ e)))

    -- room of a slot of the call, of the check's room in the table
    rsBig : ∀ so t c kd tv (cr : Integer × Reg) → TgtIn tv t → In cr (fiStk so t c kd) → all (SR.tabRoom uC dn fsP t (fiStk so t c kd)) tabs ≡ True
          → ∀ x → Σ (List (String × Integer)) (λ tt → In (+ tv , tt) tabs ⊗ (SR.lookupS (regName (snd cr)) tt ≡ Just x)) → leI (bitsI (regW (snd cr))) x ≡ True
    rsBig so t c kd tv cr ti i B x (tt ⸴ itt ⸴ lt) =
      room-of tt (snd cr) x lt
        (all-in (λ cr′ → SR.roomIn tt (snd cr′)) (fiStk so t c kd)
          (or-F (sk-m tv t ti (case1 tv) refl) (all-in (SR.tabRoom uC dn fsP t (fiStk so t c kd)) tabs B itt)) i)

    rsAB : ∀ so t c kd tv (cr : Integer × Reg) → TgtIn tv t → In cr (fiStk so t c kd)
         → (all (λ cr′ → isSlot (regName (snd cr′))) (fiStk so t c kd) && all (SR.tabRoom uC dn fsP t (fiStk so t c kd)) tabs) ≡ True
         → RegFile.Room (RFof tv) (snd cr)
    rsAB so t c kd tv cr ti i AB =
      roomTab tv (snd cr) (all-in (λ cr′ → isSlot (regName (snd cr′))) (fiStk so t c kd) (&&-l _ _ AB) i)
        (λ x hx → rsBig so t c kd tv cr ti i (&&-r (all (λ cr′ → isSlot (regName (snd cr′))) (fiStk so t c kd)) _ AB) x (lookupS-tab tabs (+ tv) (regName (snd cr)) x hx))

    -- a function of (1): the program check's room at each of its calls
    fnR : ∀ k r f → case1 k ≡ Just r → lookupM (+ k) byE ≡ Just f → all (λ b′ → all (SR.stmtRoom uC dn tabs fsP (fst (snd r))) (bStmts b′)) (fBlocks f) ≡ True
    fnR k r f e hf =
      subst (λ m → maybe True (λ (gso : List Region × FrameIO) → all (λ b′ → all (SR.stmtRoom uC dn tabs fsP (snd gso)) (bStmts b′)) (fBlocks f)) m ≡ True)
            (rwFrJ f r (trans (sym (case1-of k f hf)) e))
            (all-in (SR.fnRoom uC dn tabs fsP) fsP rok (in-map′ toFn f progP (inP k f hf)))

    -- Top.agda's roomS, of each call statement of a function of (1)
    roomSite : ∀ k r f → case1 k ≡ Just r → lookupM (+ k) byE ≡ Just f → ∀ b → In b (fBlocks f) → ∀ t c xs rs → In (Call t c xs rs) (bStmts b)
             → ∀ tv → TgtIn tv t → RoomAt r tv (t ⸴ c ⸴ xs)
    roomSite k r f e hf b bi t c xs rs si tv ti kd hk cr i =
      rsAB (fst (snd r)) t c kd tv cr ti i
        (subst (λ m → maybe True (λ kd′ → all (λ cr′ → isSlot (regName (snd cr′))) (fiStk (fst (snd r)) t c kd′) && all (SR.tabRoom uC dn fsP t (fiStk (fst (snd r)) t c kd′)) tabs) m ≡ True) hk
          (all-in (SR.stmtRoom uC dn tabs fsP (fst (snd r))) (bStmts b)
            (all-in (λ b′ → all (SR.stmtRoom uC dn tabs fsP (fst (snd r))) (bStmts b′)) (fBlocks f) (fnR k r f e hf) bi) si))
