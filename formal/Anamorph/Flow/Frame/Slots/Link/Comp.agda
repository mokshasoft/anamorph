-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- framePass step 3's composition (plan 0.16 §3): the program's choice of
-- the functions of (1), checked by the Agda (Slots.progSlotsOk). Program.hs
-- gives each function's frame (Frame.hs's, Nothing for those it puts on the
-- shared stack); the step takes a function into (1) where its frame passes
-- the function's check and the program passes progSlotsOk, else none. The
-- link's inputs are then defined, not given: a call through a pointer may
-- reach any function of the program (pointed: the entries), a function's
-- own slots are its frame's (own), the functions of (2) those left (isC2).
-- Proved here from the check: every function closed (the link's `closed`),
-- a function of (1)'s own slots its frame's (`ownEq`).
-- (cp: the memory cell's bits less one, Flow.Sem's Floats' cellP)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕC
import Data.Integer.Base as ℤC

module Anamorph.Flow.Frame.Slots.Link.Comp (cp : ℕ) where

open import Haskell.Prelude using (Bool; True; False; _&&_; _||_; not; all; any; elem; List; []; _∷_; Integer; String; Maybe; Just; Nothing; maybe; if_then_else_; _==_; iEqInteger; fst; snd; _×_; _,_)
open import Haskell.Data.Maybe using (isJust)
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Haskell.Law.Eq.Def using (equality; eqReflexivity)
open import Haskell.Law.Eq.Instances
open import Data.Product.Base using (Σ; proj₁; proj₂) renaming (_×_ to _⊗_; _,_ to _⸴_)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Integer.Base as ℤ using (+_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym; trans; cong)
open import Data.Empty using (⊥; ⊥-elim)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there; keyed)
open import Anamorph.Flow.Live using (LiveCfg)
open import Anamorph.Flow.Sem using (Floats; RegFile)
open import Anamorph.Flow.Sem.Prog hiding (depthOf)
open import Anamorph.Flow.Frame.Sp using (SpCfg)
open import Anamorph.Flow.Frame.Slots (ℤC.+_ (ℕC.suc cp))
open import Anamorph.Flow.Frame.Slots.Ints cp using (&&-l; &&-r; all-in)
open import Anamorph.Prim using (leI; eqI)
open import Anamorph.IR.Eval using (module Meaning)
open import Anamorph.IR.EvalI using (bitsI; mod2I)
open import Anamorph.IR.EvalI.Model using (mod2I-okW)
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Word using (mod2)
open import Anamorph.Flow.Sem using (St; mach)
open import Data.Maybe.Base using (just)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Anamorph.Flow.Prop.Splits using (null-nil)
open import Anamorph.Flow.Prop.Seeds using (in-map′; pair-inj; lookup-at; pairs-keyed; lookup-key)
open import Anamorph.Flow.Frame.Slots.Link.Defs cp using (module SlotsDefs)
open import Anamorph.Flow.Frame.Slots.Link.None cp using (module SlotsNone)
open import Anamorph.Flow.Frame.Slots.Link.Out cp using (rwFrOf; ClosedOut)
import Data.Bool.Base as DB

-- ---------------------------------------------------------------------------
-- Lists of functions by entry

if-T′ : ∀ {A : Set} (b : Bool) {x y : A} → b ≡ True → (if b then x else y) ≡ x
if-T′ True refl = refl

if-F′ : ∀ {A : Set} (b : Bool) {x y : A} → b ≡ False → (if b then x else y) ≡ y
if-F′ False refl = refl

or-T-r : ∀ (a b : Bool) → b ≡ True → (a || b) ≡ True
or-T-r True  b h = refl
or-T-r False b h = h

or-T-l : ∀ (a b : Bool) → a ≡ True → (a || b) ≡ True
or-T-l True b h = refl

or-F-r : ∀ (a b : Bool) → (a || b) ≡ True → b ≡ False → a ≡ True
or-F-r True  b h _ = refl
or-F-r False b h e = trans (sym e) h

nt-F : ∀ (a : Bool) → not a ≡ True → a ≡ True → ⊥
nt-F True () _

-- a member's entry among the entries
elem-key : ∀ (p : ProgFn) (fs : List ProgFn) → In p fs → elem (fst p) (progKeys fs) ≡ True
elem-key p (q ∷ fs) in-here      = or-T-l (fst q == fst q) _ (eqReflexivity (fst q))
elem-key p (q ∷ fs) (in-there i) = or-T-r (fst p == fst q) _ (elem-key p fs i)

lf-there : ∀ (p q : ProgFn) (fs : List ProgFn) → not (elem (fst q) (progKeys fs)) ≡ True → In p fs
         → lookupFn (fst p) fs ≡ Just (snd p) → (b : Bool) → (fst q == fst p) ≡ b
         → lookupFn (fst p) (q ∷ fs) ≡ Just (snd p)
lf-there p q fs nq i ih True  e = ⊥-elim (nt-F _ nq (subst (λ z → elem z (progKeys fs) ≡ True) (sym (equality (fst q) (fst p) e)) (elem-key p fs i)))
lf-there p q fs nq i ih False e = trans (if-F′ (fst q == fst p) e) ih

-- with no two at one entry, a member is what its entry finds
lookupFn-in : ∀ (fs : List ProgFn) (p : ProgFn) → distinctI (progKeys fs) ≡ True → In p fs → lookupFn (fst p) fs ≡ Just (snd p)
lookupFn-in (q ∷ fs) p d in-here      = if-T′ (fst q == fst q) (eqReflexivity (fst q))
lookupFn-in (q ∷ fs) p d (in-there i) =
  lf-there p q fs (&&-l _ _ d) i (lookupFn-in fs p (&&-r (not (elem (fst q) (progKeys fs))) _ d) i) (fst q == fst p) refl

-- a call's targets: of a constant, it; else those through a pointer
ctgV : ∀ (p : List Integer) (t : Expr) → Σ W (λ w → Σ Integer (λ v → t ≡ Const w v)) ⊎ (callTargets p t ≡ p)
ctgV p (Const w v)     = inj₁ (w ⸴ v ⸴ refl)
ctgV p (RegE _)        = inj₂ refl
ctgV p (MemE _ _)      = inj₂ refl
ctgV p (Bin _ _ _)     = inj₂ refl
ctgV p (Shift _ _ _)   = inj₂ refl
ctgV p (Rel _ _ _)     = inj₂ refl
ctgV p (Logic _ _ _)   = inj₂ refl
ctgV p (Not _)         = inj₂ refl
ctgV p (Un _ _)        = inj₂ refl
ctgV p (ZExt _ _)      = inj₂ refl
ctgV p (SExt _ _)      = inj₂ refl
ctgV p (Trunc _ _)     = inj₂ refl
ctgV p (Sel _ _ _)     = inj₂ refl
ctgV p (Unk _ _)       = inj₂ refl

-- a constant target, a number of its width: the callee
tgtConst : ∀ w v tv → just (mod2 (bits w) v) ≡ just tv → (mod2I (bitsI w) v == v) ≡ True → In (+ tv) (v ∷ [])
tgtConst w v .(mod2 (bits w) v) refl h =
  subst (λ z → In z (v ∷ [])) (sym (trans (sym (mod2I-okW w v)) (equality (mod2I (bitsI w) v) v h))) in-here

-- ---------------------------------------------------------------------------
-- The step's choice of a program

module SlotsComp (cfg : LiveCfg) (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env cp) (progP : List Func) (sc : SpCfg)
  -- Program.hs's frames (Frame.hs's; none where it puts the frame on the
  -- shared stack)
  (frOf : Func → Maybe (List Region × FrameIO))
  (push : Conv → Integer)
  -- the names no region of (1) has (Program.hs: the register model's and
  -- the convention's registers)
  (ns : List String) where

  byE : _
  byE = Prog.byEntry cfg F RFof P E progP

  -- a function's frame if step 3 takes it alone (the function's check)
  rwFr : Func → Maybe (List Region × FrameIO)
  rwFr f = if pDown P
           then maybe Nothing (λ (gso : List Region × FrameIO) → maybe Nothing (λ _ → Just gso) (slotsRewrite sc (fst gso) (snd gso) (fBlocks f))) (frOf f)
           else Nothing

  toFn : Func → ProgFn
  toFn f = fEntry f , (fBlocks f , rwFr f)

  fsP : List ProgFn
  fsP = HP.map toFn progP

  okP : Bool
  okP = progSlotsOk push ns fsP

  -- the frames step 3 takes: Program.hs's where the program passes
  frC : Func → Maybe (List Region × FrameIO)
  frC f = if okP then frOf f else Nothing

  pointedC : List Integer
  pointedC = progKeys fsP

  ownC : Integer → List (Integer × W)
  ownC = ownOf fsP

  isC2C : Integer → Bool
  isC2C = isC2Of fsP

  -- a function the program finds by its entry: one of it
  inP2 : ∀ tv f → Σ Func (λ y → In y progP ⊗ ((+ tv , f) ≡ (fEntry y , y))) → In f progP
  inP2 tv f (y ⸴ i ⸴ e) = subst (λ z → In z progP) (sym (proj₂ (pair-inj e))) i

  inP : ∀ tv f → lookupM (+ tv) byE ≡ Just f → In f progP
  inP tv f h = inP2 tv f (pairs-keyed fEntry progP (+ tv , f) (lookup-at (+ tv) byE f h))

  inPI2 : ∀ a f → Σ Func (λ y → In y progP ⊗ ((a , f) ≡ (fEntry y , y))) → In f progP
  inPI2 a f (y ⸴ i ⸴ e) = subst (λ z → In z progP) (sym (proj₂ (pair-inj e))) i

  inPI : ∀ a f → lookupM a byE ≡ Just f → In f progP
  inPI a f h = inPI2 a f (pairs-keyed fEntry progP (a , f) (lookup-at a byE f h))

  nJ : ∀ {A : Set} (m : Maybe A) → not (isJust m) ≡ True → m ≡ Nothing
  nJ Nothing  _ = refl
  nJ (Just _) ()

  -- step 3 of one function (Link.Defs's rwOf), taken: its frame's
  rwG3 : ∀ (r : List Region × (FrameIO × List Block)) gso (m′ : Maybe (List Block))
       → maybe Nothing (λ us → Just (fst gso , (snd gso , us))) m′ ≡ Just r → maybe Nothing (λ _ → Just gso) m′ ≡ Just (fst r , fst (snd r))
  rwG3 r gso (Just us) refl = refl

  rwG2 : ∀ (r : List Region × (FrameIO × List Block)) bs (m : Maybe (List Region × FrameIO))
       → maybe Nothing (λ (gso : List Region × FrameIO) → maybe Nothing (λ us → Just (fst gso , (snd gso , us))) (slotsRewrite sc (fst gso) (snd gso) bs)) m ≡ Just r
       → maybe Nothing (λ (gso : List Region × FrameIO) → maybe Nothing (λ _ → Just gso) (slotsRewrite sc (fst gso) (snd gso) bs)) m ≡ Just (fst r , fst (snd r))
  rwG2 r bs (Just gso) h = rwG3 r gso (slotsRewrite sc (fst gso) (snd gso) bs) h

  rwG : ∀ (r : List Region × (FrameIO × List Block)) bs (b : Bool) (m : Maybe (List Region × FrameIO))
      → (DB.if b then maybe Nothing (λ (gso : List Region × FrameIO) → maybe Nothing (λ us → Just (fst gso , (snd gso , us))) (slotsRewrite sc (fst gso) (snd gso) bs)) m else Nothing) ≡ Just r
      → (if b then maybe Nothing (λ (gso : List Region × FrameIO) → maybe Nothing (λ _ → Just gso) (slotsRewrite sc (fst gso) (snd gso) bs)) m else Nothing) ≡ Just (fst r , fst (snd r))
  rwG r bs True m h = rwG2 r bs m h

  -- not taken: no frame
  rwN3 : ∀ (gso : List Region × FrameIO) (m′ : Maybe (List Block)) → maybe Nothing (λ us → Just (fst gso , (snd gso , us))) m′ ≡ Nothing
       → maybe Nothing (λ _ → Just gso) m′ ≡ Nothing
  rwN3 gso Nothing refl = refl

  rwN2 : ∀ bs (m : Maybe (List Region × FrameIO))
       → maybe Nothing (λ (gso : List Region × FrameIO) → maybe Nothing (λ us → Just (fst gso , (snd gso , us))) (slotsRewrite sc (fst gso) (snd gso) bs)) m ≡ Nothing
       → maybe Nothing (λ (gso : List Region × FrameIO) → maybe Nothing (λ _ → Just gso) (slotsRewrite sc (fst gso) (snd gso) bs)) m ≡ Nothing
  rwN2 bs Nothing    h = refl
  rwN2 bs (Just gso) h = rwN3 gso (slotsRewrite sc (fst gso) (snd gso) bs) h

  rwN : ∀ bs (b : Bool) (m : Maybe (List Region × FrameIO))
      → (DB.if b then maybe Nothing (λ (gso : List Region × FrameIO) → maybe Nothing (λ us → Just (fst gso , (snd gso , us))) (slotsRewrite sc (fst gso) (snd gso) bs)) m else Nothing) ≡ Nothing
      → (if b then maybe Nothing (λ (gso : List Region × FrameIO) → maybe Nothing (λ _ → Just gso) (slotsRewrite sc (fst gso) (snd gso) bs)) m else Nothing) ≡ Nothing
  rwN bs True  m h = rwN2 bs m h
  rwN bs False m h = refl

  -- the program's check failing: no frame taken, the output the input
  frC-none : okP ≡ False → ∀ f → frC f ≡ Nothing
  frC-none e f = if-F′ okP e

  progId : okP ≡ False
         → (closed′ : ∀ tv f → lookupM (+ tv) byE ≡ Just f → ClosedOut (rwFrOf (pDown P) sc frC fBlocks) byE fEntry fBlocks f)
         → SlotsDefs.progQ cfg F RFof P E progP sc frC closed′ push pointedC ownC isC2C ≡ progP
  progId e cl = SlotsNone.prog-none cfg F RFof P E progP sc frC cl push pointedC ownC isC2C (frC-none e)

  module Ok (ok : okP ≡ True) where

    fnOk : ∀ f → In f progP → fnSlotsOk push fsP (toFn f) ≡ True
    fnOk f i = all-in (fnSlotsOk push fsP) fsP (&&-l (all (fnSlotsOk push fsP) fsP) _ (&&-r (distinctI (progKeys fsP)) _ ok)) (in-map′ toFn f progP i)

    frC-eq : ∀ f → frC f ≡ frOf f
    frC-eq f = if-T′ okP ok

    -- the frame step 3 takes, of frC: rwFr's
    rwCeq : ∀ f → rwFrOf (pDown P) sc frC fBlocks f ≡ rwFr f
    rwCeq f = cong (λ m → if pDown P then maybe Nothing (λ (gso : List Region × FrameIO) → maybe Nothing (λ _ → Just gso) (slotsRewrite sc (fst gso) (snd gso) (fBlocks f))) m else Nothing) (frC-eq f)

    -- the program's entry of a function: its own
    fnAt : ∀ a g → lookupM a byE ≡ Just g → lookupFn a fsP ≡ Just (fBlocks g , rwFr g)
    fnAt a g h = trans (cong (λ z → lookupFn z fsP) (sym (lookup-key fEntry progP a g h)))
                       (lookupFn-in fsP (toFn g) (&&-l _ _ ok) (in-map′ toFn g progP (inPI a g h)))

    c2At : ∀ a g → lookupM a byE ≡ Just g → isC2Of fsP a ≡ True → rwFr g ≡ Nothing
    c2At a g h c = nJ (rwFr g) (subst (λ m → maybe False (λ (p : List Block × Maybe (List Region × FrameIO)) → not (isJust (snd p))) m ≡ True) (fnAt a g h) c)

    -- every function keeps to outOk (D8): it jumps out only if of (2),
    -- only to the entry of one of (2)
    closedC : ∀ tv f → lookupM (+ tv) byE ≡ Just f → ClosedOut (rwFrOf (pDown P) sc frC fBlocks) byE fEntry fBlocks f
    closedC tv f h =
      outOk fsP (toFn f) ⸴
      (&&-l (closedTo (outOk fsP (toFn f)) (fEntry f) (fBlocks f)) _ (fnOk f (inP tv f h)) ⸴
       λ a oa → trans (rwCeq f) (nJ (rwFr f) (&&-l (not (isJust (rwFr f))) _ oa)) ⸴
                λ g hg → trans (rwCeq g) (c2At a g hg (&&-r (not (isJust (rwFr f))) _ oa)))

    open SlotsDefs cfg F RFof P E progP sc frC closedC push pointedC ownC isC2C using (C1; rwOf; case1; mb-just; or-own; NegC)

    rwFrJ : ∀ f r → rwOf f ≡ Just r → rwFr f ≡ Just (fst r , fst (snd r))
    rwFrJ f r e =
      subst (λ m → (if pDown P then maybe Nothing (λ (gso : List Region × FrameIO) → maybe Nothing (λ _ → Just gso) (slotsRewrite sc (fst gso) (snd gso) (fBlocks f))) m else Nothing) ≡ Just (fst r , fst (snd r)))
            (frC-eq f) (rwG r (fBlocks f) (pDown P) (frC f) e)

    ownEq2 : ∀ tv r → Σ Func (λ f → (lookupM (+ tv) byE ≡ Just f) ⊗ (rwOf f ≡ Just r)) → fiOwn (fst (snd r)) ≡ ownC (+ tv)
    ownEq2 tv r (f ⸴ h ⸴ e) =
      sym (trans (cong (maybe [] (λ p → maybe [] (λ (gso : List Region × FrameIO) → fiOwn (snd gso)) (snd p)))
                       (trans (cong (λ z → lookupFn z fsP) (sym (lookup-key fEntry progP (+ tv) f h)))
                              (lookupFn-in fsP (toFn f) (&&-l _ _ ok) (in-map′ toFn f progP (inP tv f h)))))
                 (cong (maybe [] (λ (gso : List Region × FrameIO) → fiOwn (snd gso))) (rwFrJ f r e)))

    -- a function of (1)'s own slots: its frame's
    ownEqC : ∀ tv r → case1 tv ≡ Just r → fiOwn (fst (snd r)) ≡ ownC (+ tv)
    ownEqC tv r e = ownEq2 tv r (mb-just (lookupM (+ tv) byE) r e)

    -- a function with no slots of its own: its regions below its sp0
    negOf : ∀ tv → ownC (+ tv) ≡ [] → NegC tv
    negOf tv h r′ e′ gr gi =
      or-F-r (leI (rgEnd gr) (+ 0)) _ (or-own tv r′ e′ gr gi)
        (subst (λ (l : List (Integer × W)) → any (λ (cw : Integer × W) → eqI (fst cw) (rgOff gr) && eqW (snd cw) (rgW gr)) l ≡ False) (sym (trans (ownEqC tv r′ e′) h)) refl)

    -- a call reaching no function with slots of its own (a call of a
    -- function of (2), the program's check): NegC of each target
    negCall : ∀ t tv → noOwnCall pointedC ownC t ≡ True → In (+ tv) (callTargets pointedC t) → NegC tv
    negCall t tv h i = negOf tv (null-nil {A = Integer × W} (ownC (+ tv)) (all-in (λ (e : Integer) → HP.null (ownC e)) (callTargets pointedC t) {+ tv} h i))

    -- a function of the program: among the targets through a pointer
    keyIn : ∀ tv f → lookupM (+ tv) byE ≡ Just f → In (+ tv) pointedC
    keyIn tv f h = subst (λ z → In z pointedC) (lookup-key fEntry progP (+ tv) f h) (in-map′ fst (toFn f) fsP (in-map′ toFn f progP (inP tv f h)))

    tgt2 : ∀ t tv f σ → Meaning.eval (mach F σ) t ≡ just tv → targetOk t ≡ True → lookupM (+ tv) byE ≡ Just f
         → Σ W (λ w → Σ Integer (λ v → t ≡ Const w v)) ⊎ (callTargets pointedC t ≡ pointedC) → In (+ tv) (callTargets pointedC t)
    tgt2 .(Const w v) tv f σ ev ok h (inj₁ (w ⸴ v ⸴ refl)) = tgtConst w v tv ev ok
    tgt2 t            tv f σ ev ok h (inj₂ e)              = subst (In (+ tv)) (sym e) (keyIn tv f h)

    -- a call's callee in the program: among its targets
    tgtC : ∀ t tv f σ → Meaning.eval (mach F σ) t ≡ just tv → targetOk t ≡ True → lookupM (+ tv) byE ≡ Just f → In (+ tv) (callTargets pointedC t)
    tgtC t tv f σ ev ok h = tgt2 t tv f σ ev ok h (ctgV pointedC t)

    rwFrN : ∀ f → rwOf f ≡ Nothing → rwFr f ≡ Nothing
    rwFrN f e =
      subst (λ m → (if pDown P then maybe Nothing (λ (gso : List Region × FrameIO) → maybe Nothing (λ _ → Just gso) (slotsRewrite sc (fst gso) (snd gso) (fBlocks f))) m else Nothing) ≡ Nothing)
            (frC-eq f) (rwN (fBlocks f) (pDown P) (frC f) e)

    fnArgs : ∀ f → In f progP → all (λ b → all (stmtArgsFresh (regionNames fsP)) (bStmts b)) (fBlocks f) ≡ True
    fnArgs f i = &&-l _ _ (&&-r (closedTo (outOk fsP (toFn f)) (fEntry f) (fBlocks f)) _ (fnOk f i))

    fnRest : ∀ f → In f progP
           → (all (λ b → all stmtTargetOk (bStmts b)) (fBlocks f)
              && maybe (all (λ b → all (stmtNoOwn pointedC ownC) (bStmts b)) (fBlocks f))
                       (λ (gso : List Region × FrameIO) → linkOk push True pointedC ownC isC2C (fst gso) (snd gso) (fBlocks f)) (rwFr f)) ≡ True
    fnRest f i = &&-r (all (λ b → all (stmtArgsFresh (regionNames fsP)) (bStmts b)) (fBlocks f)) _
                   (&&-r (closedTo (outOk fsP (toFn f)) (fEntry f) (fBlocks f)) _ (fnOk f i))

    -- no call's argument named as a region of (1)
    statA : ∀ k f → lookupM (+ k) byE ≡ Just f → ∀ b → In b (fBlocks f) → ∀ s → In s (bStmts b) → stmtArgsFresh (regionNames fsP) s ≡ True
    statA k f h b bi s si =
      all-in (stmtArgsFresh (regionNames fsP)) (bStmts b)
        (all-in (λ b′ → all (stmtArgsFresh (regionNames fsP)) (bStmts b′)) (fBlocks f) (fnArgs f (inP k f h)) bi) si

    case1-of : ∀ k f → lookupM (+ k) byE ≡ Just f → case1 k ≡ rwOf f
    case1-of k f h = cong (maybe Nothing rwOf) h

    -- each call's target by its address a number of its width
    statT : ∀ k f → lookupM (+ k) byE ≡ Just f → ∀ b → In b (fBlocks f) → ∀ s → In s (bStmts b) → stmtTargetOk s ≡ True
    statT k f h b bi s si =
      all-in stmtTargetOk (bStmts b) (all-in (λ b′ → all stmtTargetOk (bStmts b′)) (fBlocks f) (&&-l _ _ (fnRest f (inP k f h))) bi) si

    -- a function of (1): the program's check of each of its calls
    stat1 : ∀ k r f → case1 k ≡ Just r → lookupM (+ k) byE ≡ Just f → ∀ b → In b (fBlocks f) → ∀ s → In s (bStmts b)
          → stmtSlotsOk push True pointedC ownC isC2C (fst (snd r)) s ≡ True
    stat1 k r f e h b bi s si =
      all-in (stmtSlotsOk push True pointedC ownC isC2C (fst (snd r))) (bStmts b)
        (all-in (λ b′ → all (stmtSlotsOk push True pointedC ownC isC2C (fst (snd r))) (bStmts b′)) (fBlocks f)
          (&&-l (callerSlotsOk push True pointedC ownC isC2C (fst (snd r)) (fBlocks f)) _
            (subst (λ m → maybe (all (λ b′ → all (stmtNoOwn pointedC ownC) (bStmts b′)) (fBlocks f))
                                (λ (gso : List Region × FrameIO) → linkOk push True pointedC ownC isC2C (fst gso) (snd gso) (fBlocks f)) m ≡ True)
                   (rwFrJ f r (trans (sym (case1-of k f h)) e))
                   (&&-r (all (λ b′ → all stmtTargetOk (bStmts b′)) (fBlocks f)) _ (fnRest f (inP k f h)))))
          bi)
        si

    -- a function of (2) in the program: no call of it reaches a function
    -- with slots of its own
    stat2 : ∀ k f → case1 k ≡ Nothing → lookupM (+ k) byE ≡ Just f → ∀ b → In b (fBlocks f) → ∀ s → In s (bStmts b)
          → stmtNoOwn pointedC ownC s ≡ True
    stat2 k f e h b bi s si =
      all-in (stmtNoOwn pointedC ownC) (bStmts b)
        (all-in (λ b′ → all (stmtNoOwn pointedC ownC) (bStmts b′)) (fBlocks f)
          (subst (λ m → maybe (all (λ b′ → all (stmtNoOwn pointedC ownC) (bStmts b′)) (fBlocks f))
                              (λ (gso : List Region × FrameIO) → linkOk push True pointedC ownC isC2C (fst gso) (snd gso) (fBlocks f)) m ≡ True)
                 (rwFrN f (trans (sym (case1-of k f h)) e))
                 (&&-r (all (λ b′ → all stmtTargetOk (bStmts b′)) (fBlocks f)) _ (fnRest f (inP k f h))))
          bi)
        si


    -- the names: none of ns a slot's, and a function of (1)'s regions'
    -- none of ns
    nsClean : namesClean ns ≡ True
    nsClean = &&-l (namesClean ns) _ (&&-r (all (fnSlotsOk push fsP) fsP) _ (&&-r (distinctI (progKeys fsP)) _ ok))

    fresh1 : ∀ k r f → case1 k ≡ Just r → lookupM (+ k) byE ≡ Just f → regionsFresh ns (fst r) ≡ True
    fresh1 k r f e h =
      subst (λ m → maybe True (λ (gso : List Region × FrameIO) → regionsFresh ns (fst gso)) m ≡ True)
            (rwFrJ f r (trans (sym (case1-of k f h)) e))
            (all-in (fnNamesOk ns) fsP (&&-r (namesClean ns) _ (&&-r (all (fnSlotsOk push fsP) fsP) _ (&&-r (distinctI (progKeys fsP)) _ ok))) (in-map′ toFn f progP (inP k f h)))
