-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
--
-- (Not --safe: it reads Anamorph.Flow.Frame.Slots, which agda2hs compiles.)
--
-- framePass's step 3 linked (Link.agda): the entry from a caller of (1),
-- what Entry's Ent1 leaves to prove: the callee's entry stack pointer
-- (es1), its memory (em1), its registers (rg1, ai11).
-- (cp: the memory cell's bits less one, Flow.Sem's Floats' cellP)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕC
import Data.Integer.Base as ℤC
open import Data.Bool.Base using (Bool)

module Anamorph.Flow.Frame.Slots.Link.Ent1 (cp : ℕ) (dn : Bool) where

open import Haskell.Prelude using (Bool; True; False; _&&_; _||_; not; any; all; List; []; _∷_; _++_; Integer; String; iFoldableList; if_then_else_)
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Haskell.Data.Maybe using (isJust)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Data.Bool.Base as DB

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Word using (mod2)
open import Anamorph.Prim using (leI; ltI; addI)
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Flow.Live using (LiveCfg)
open import Anamorph.Flow.Sem using (St; regs; bytes; Floats; RegFile)
open import Anamorph.Flow.Sem.Prog hiding (depthOf)
open import Anamorph.Flow.Frame.Sp using (SpCfg)
open import Anamorph.Flow.Frame.Slots (ℤC.+_ (ℕC.suc cp)) dn
open import Anamorph.Flow.Frame.Slots.Link.Out cp dn using (rwFrOf; ClosedOut)
open import Anamorph.Flow.Frame.Slots.Expr cp dn using (module SRDef)
open import Anamorph.Flow.Frame.Slots.Stale cp dn using (module StaleE)
open import Anamorph.Flow.Sem.Prog using (realArgs; ext)
open import Anamorph.Flow.Sem using (callGs; callGv; module Results)
open import Anamorph.Prim.Names.Maps using (In; lookup-in)
open import Data.Maybe.Base using (just)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥)
open import Anamorph.Prim.Names.Laws using (_∉N_)
open import Anamorph.Flow.Live using (lcOverlaps; lcSigs; lcClobbers)
open import Anamorph.Flow.FixCall using (params; isSlot; nameOff)
open import Anamorph.Flow.Sem using (sigAt; done; cut; module Run; module RunCore; World)
open import Anamorph.Flow.Sem.Graph using (module Graph; Final; fOut; fRet; fEnd; fCut; goTo)
open import Anamorph.Flow.Frame.Slots.Ints cp dn using (nB; nB-pos; &&-l; &&-r; all-in; bits-nB)
open import Anamorph.Flow.Frame.Slots.Region cp using (regionV; regB<)
open import Anamorph.Flow.Frame.Slots.Bytes cp using (byteN; sumB-lt)
open import Haskell.Prim using (magic)
open import Anamorph.Prim.Names.Laws using (eqS; neqS)
open import Anamorph.IR.Typing using (bits)
open import Data.Sum.Base using (_⊎_)
open import Anamorph.Flow.Sem.Params using (ParamOf; callRegs-in)
open import Anamorph.Prim.Names.Maps using (in-here; in-there)
open import Anamorph.Flow.Frame.Slots.Check cp dn using (nsp-of; gpos-of; uniq-of; module At)
open import Anamorph.Flow.Frame.Slots.Expr cp dn using (accIdx)
open import Anamorph.Flow.Frame.Slots.Run cp dn using (module RunAcc)
open import Anamorph.Flow.Frame.Slots.Stale cp dn using (module StaleP; module Keep; module StaleS)
open import Data.Empty using (⊥-elim)
import Data.Nat.Properties as NP
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (subst; subst₂; sym; trans; cong; cong₂)
open import Anamorph.Flow.Sem.Prog using () renaming (depthOf to depthP)
open import Anamorph.Flow.Frame.Slots.Enter cp dn using (ps-pt; push-pt; ps-hb; push-hb)
open import Anamorph.Flow.Sem using (storeAt; st)
open import Anamorph.Flow.Frame.Slots.Sound cp dn using (rw-b; module SlotsSound)
open import Anamorph.IR.Eval using (module Meaning)
open import Anamorph.Flow.Sem using (mach; Event; Name)
open import Data.Maybe.Base using (_>>=_)
open import Anamorph.Flow.Frame.Slots.Expr cp dn using (module Syn)
open import Anamorph.Flow.Sem.LinkP using (module LinkP)

open import Anamorph.Flow.Frame.Slots.Link.Defs cp dn using (module SlotsDefs)
open import Agda.Builtin.String using (primStringToList)

open import Anamorph.Flow.Frame.Slots.Link.Args cp using (NoSpL; depth-call; noff-nsp; nslot-nsp)
open import Anamorph.Flow.Sem using (callRegs; callVals)
open import Anamorph.Flow.Sem.Ret using (SameLen; sl-nil; sl-cons)
open import Anamorph.Flow.Sem.Prog using (s64)
open import Data.Maybe.Base using (Maybe; nothing)
open import Haskell.Prim using (magic)
open import Anamorph.Flow.Frame.Sp using (constOf; scSp)
open import Anamorph.IR.EvalI using (bitsI; mod2I; signedI; signedOf)
open import Anamorph.IR.EvalI.Model using (mod2I-okW; signedI-okW)
open import Anamorph.Word.Arith using (mod2-mod2)
open import Anamorph.Word.Laws using (mod2-<)
open import Anamorph.Prim using (eqI; subI; pow2)
open import Anamorph.Flow.Sem using (paramVal)
open import Anamorph.Flow.Frame.Slots.Link.Args cp using (depth-skip; depth-slot; sl-map)
open import Data.Integer.Solver using (module +-*-Solver)
open import Anamorph.Word using (add)
open import Anamorph.Word.Arith using (mod2-+ˡ; mod2-+ʳ)
open import Anamorph.Flow.Frame.Slots.Link.Mem cp dn using (store-load)
open import Anamorph.Flow.Frame.Slots.Enter cp dn using (psm-miss)
open import Anamorph.Flow.Frame.Slots.Expr cp dn using (in-upTo; idx-nB)
open import Anamorph.Flow.Frame.Slots.Bytes cp using (ldF; low64)
open import Data.List.Base using (upTo)
open import Data.Maybe.Base using () renaming (maybe′ to maybeD)
import Data.Maybe.Base as DM
open import Relation.Nullary using (Dec; yes; no)
open import Anamorph.Flow.Frame.Slots.Link.Disj cp dn
  using (inS-bounds; inS-back; out-of; any-in; any-intro; le-T; lt-T; tf; null-nil; app-nil; and-T2; and-TT; isJ-F; ra-none
       ; d-of; d-pos; d-lim; od-eq; o-eq; eP-lim; disj; disjU; dU; dU-eq; dU-pos; dU-lim; bits≤64; nB≤64)
open import Anamorph.Flow.Frame.Slots.Ints cp dn using (le-ok; lt-ok; bytes-nat; sub-nat)
open import Anamorph.Flow.Frame.Slots.Enter cp dn using (push-miss)
open import Anamorph.Flow.Frame.Slots.Sound cp dn using (module SRDef)
open import Data.Nat.DivMod using (m*n/n≡m)
import Data.List.Properties as LProps
import Data.List.Base as L
open import Anamorph.Flow.Frame.Slots.Link.Args cp using (ra-app; ra-appL; ra-slot; ra-sr; map-pv;
  sr-all; sv-all; hl-app; slotRegs-app; slotVals-app; slot-len; noff-slot; nslot-noff; or-lF; or-rF)
open import Anamorph.Flow.Frame.Slots.Enter cp dn using (ps-app; ps-skip)
open import Anamorph.Flow.Sem using (slotRegs; slotVals)

module SlotsEnt1 (cfg : LiveCfg) (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (pd : pDown P ≡ dn) (E : Env cp) (progP : List Func) (sc : SpCfg)
  -- Frame.hs's choice: the regions and lists of each function it puts
  -- in case 1 (the program's checks passed: callerSlotsOk)
  (frOf : Func → HM.Maybe (List Region HT.× FrameIO))
  -- every function closed (Program.hs: step 3 only where closedOk passes
  -- for all of them)
  (closed : ∀ tv f → lookupM (+ tv) (Prog.byEntry cfg F RFof P E progP) ≡ HM.Just f → ClosedOut (rwFrOf sc frOf fBlocks) (Prog.byEntry cfg F RFof P E progP) fEntry fBlocks f)
  -- the program check's inputs (Program.hs: linkOk of each function of
  -- (1)): the convention's push, the functions a call through a pointer
  -- may reach, each one's own slots, and which are of (2)
  (push : Conv → Integer) (pointed : List Integer) (own : Integer → List (Integer HT.× W)) (isC2 : Integer → Bool) where

  open SlotsDefs cfg F RFof P pd E progP sc frOf closed push pointed own isC2

  -- ---------------------------------------------------------------------------
  -- Lists of arguments and their values, appended

  map-app : ∀ {A B : Set} (f : A → B) (xs ys : List A) → HP.map f (xs ++ ys) ≡ HP.map f xs ++ HP.map f ys
  map-app f []       ys = refl
  map-app f (x ∷ xs) ys = cong (f x ∷_) (map-app f xs ys)

  jinj : ∀ {a b : ℕ} → just a ≡ just b → a ≡ b
  jinj refl = refl

  ev-cons : ∀ (m : Maybe ℕ) (r : Maybe (List ℕ)) {w : List ℕ} → (m >>= λ v → r >>= λ vs → just (v ∷ vs)) ≡ just w
          → Σ ℕ (λ v → Σ (List ℕ) (λ vs → (m ≡ just v) × ((r ≡ just vs) × (w ≡ v ∷ vs))))
  ev-cons (just v) (just vs) refl = v , vs , refl , refl , refl

  ev-app4 : ∀ {A : Set} {e : A} {es : List A} {σ : St} {fs : List Expr} {v1 v2 : ℕ} {vs1 vs2 : List ℕ} → v1 ≡ v2
          → Σ (List ℕ) (λ vb → (vs1 ≡ vs2 ++ vb) × ((PP.evalR σ fs ≡ just vb) × SameLen es vs2))
          → Σ (List ℕ) (λ vb → ((v1 ∷ vs1) ≡ (v2 ∷ vs2) ++ vb) × ((PP.evalR σ fs ≡ just vb) × SameLen (e ∷ es) (v2 ∷ vs2)))
  ev-app4 refl (vb , q , h , sl) = vb , cong (_ ∷_) q , h , sl-cons sl

  mutual
    -- the values of appended lists: the first's, then the second's
    ev-app : ∀ σ (es fs : List Expr) {v′ v : List ℕ} → PP.evalR σ (es ++ fs) ≡ just v′ → PP.evalR σ es ≡ just v
           → Σ (List ℕ) (λ vb → (v′ ≡ v ++ vb) × ((PP.evalR σ fs ≡ just vb) × SameLen es v))
    ev-app σ []       fs h1 refl = _ , refl , h1 , sl-nil
    ev-app σ (e ∷ es) fs h1 h2 = ev-app2 σ e es fs (ev-cons _ _ h1) (ev-cons _ _ h2)

    ev-app2 : ∀ σ e (es fs : List Expr) {v′ v : List ℕ}
            → Σ ℕ (λ a → Σ (List ℕ) (λ as → (Meaning.eval (mach F σ) e ≡ just a) × ((PP.evalR σ (es ++ fs) ≡ just as) × (v′ ≡ a ∷ as))))
            → Σ ℕ (λ a → Σ (List ℕ) (λ as → (Meaning.eval (mach F σ) e ≡ just a) × ((PP.evalR σ es ≡ just as) × (v ≡ a ∷ as))))
            → Σ (List ℕ) (λ vb → (v′ ≡ v ++ vb) × ((PP.evalR σ fs ≡ just vb) × SameLen (e ∷ es) v))
    ev-app2 σ e es fs (v1 , vs1 , m1 , r1 , refl) (v2 , vs2 , m2 , r2 , refl) =
      ev-app4 {A = Expr} {e = e} {es = es} {σ = σ} {fs = fs} (jinj (trans (sym m1) m2)) (ev-app σ es fs r1 r2)

  sl-av : ∀ (xs : List Arg) {ve : List ℕ} → SameLen (HP.map argVal xs) ve → SameLen (HP.map argReg xs) ve
  sl-av []       sl-nil      = sl-nil
  sl-av (x ∷ xs) (sl-cons l) = sl-cons (sl-av xs l)

  -- ---------------------------------------------------------------------------
  -- The slot arguments: none the depth's

  -- a slot argument (stkArgs's)
  mkA : Integer HT.× Reg → Arg
  mkA cr = MkArg (HT.snd cr) (MemE (regW (HT.snd cr)) (spPlus sc (HT.fst cr)))

  in-stk-th : ∀ {h : Reg} {L : List (Integer HT.× Reg)} cr′ → Σ (Integer HT.× Reg) (λ cr → In cr L × (h ≡ HT.snd cr))
            → Σ (Integer HT.× Reg) (λ cr → In cr (cr′ ∷ L) × (h ≡ HT.snd cr))
  in-stk-th cr′ (cr , i , e) = cr , in-there i , e

  in-stk : ∀ (h : Reg) (L : List (Integer HT.× Reg)) (mk : Integer HT.× Reg → Arg) → (∀ cr → argReg (mk cr) ≡ HT.snd cr)
         → In h (HP.map argReg (HP.map mk L)) → Σ (Integer HT.× Reg) (λ cr → In cr L × (h ≡ HT.snd cr))
  in-stk h (cr ∷ L) mk e in-here      = cr , in-here , e cr
  in-stk h (cr ∷ L) mk e (in-there i) = in-stk-th cr (in-stk h L mk e i)

  in-app-l : ∀ {A : Set} {x : A} (xs ys : List A) → In x xs → In x (xs ++ ys)
  in-app-l (y ∷ xs) ys in-here      = in-here
  in-app-l (y ∷ xs) ys (in-there i) = in-there (in-app-l xs ys i)

  mb-justI : ∀ (m : HM.Maybe Integer) (f : Integer → Bool) → HM.maybe False f m ≡ True → Σ Integer (λ o → m ≡ HM.Just o)
  mb-justI (HM.Just o) f h = o , refl

  nk-of : ∀ so t c k → callSlotsOk push pointed own isC2 so t c k ≡ True → ∀ x
        → In x (HP.map argReg (HP.map mkA (fiStk so t c k)))
        → Σ Integer (λ o → nameOff (regName x) ≡ HM.Just o)
  nk-of so t c k h x i =
    subst (λ y → Σ Integer (λ o → nameOff (regName y) ≡ HM.Just o)) (sym (proj₂ (proj₂ (in-stk x (fiStk so t c k) mkA (λ cr → refl) i))))
          (mb-justI (nameOff (regName (HT.snd (proj₁ (in-stk x (fiStk so t c k) mkA (λ cr → refl) i))))) _
                   (all-in (slotName1 push k c) (fiStk so t c k ++ fiGot so t c k)
                           (&&-l (all (slotName1 push k c) (fiStk so t c k ++ fiGot so t c k)) _ h)
                           (in-app-l (fiStk so t c k) (fiGot so t c k) (proj₁ (proj₂ (in-stk x (fiStk so t c k) mkA (λ cr → refl) i))))))

  nosp-k : ∀ so t c k → callSlotsOk push pointed own isC2 so t c k ≡ True
         → NoSpL (HP.map argReg (HP.map mkA (fiStk so t c k)))
  nosp-k so t c k h x i =
    noff-nsp (regName x) (proj₁ (nk-of so t c k h x i)) (proj₂ (nk-of so t c k h x i))

  stkOf : FrameIO → Expr → Conv → HM.Maybe Integer → List Arg
  stkOf so t c m = HP.maybe [] (λ k → HP.map mkA (fiStk so t c k)) m

  nosp-m : ∀ so t c (m : HM.Maybe Integer) → HP.maybe (noOwnCall pointed own t) (callSlotsOk push pointed own isC2 so t c) m ≡ True
         → NoSpL (HP.map argReg (stkOf so t c m))
  nosp-m so t c HM.Nothing  h x ()
  nosp-m so t c (HM.Just k) h = nosp-k so t c k h

  nosp-stk : ∀ so t c xs → HP.maybe (noOwnCall pointed own t) (callSlotsOk push pointed own isC2 so t c) (depthOf xs) ≡ True
           → NoSpL (HP.map argReg (stkArgs sc so t c xs))
  nosp-stk so t c xs h = nosp-m so t c (depthOf xs) h

  -- ---------------------------------------------------------------------------
  -- The depth: the `@sp` argument's 64-bit constant, its value read signed

  s64-k : ∀ raw → s64 (mod2 64 raw) ≡ signedI (bitsI W64) raw
  s64-k raw =
    sym (trans (cong (signedOf (pow2 (bitsI W64))) (trans (mod2I-okW W64 raw) (sym (trans (mod2I-okW W64 (+ mod2 64 raw)) (cong +_ (mod2-mod2 64 raw))))))
               (signedI-okW W64 (mod2 64 raw) (mod2-< 64 raw)))

  cinv : ∀ e {w k} → constOf e ≡ HM.Just (w HT., k) → e ≡ Const w k
  cinv (Const w k) refl = refl

  dep-w : ∀ (w : W) raw k → depthW w raw ≡ HM.Just k → (w ≡ W64) × (k ≡ signedI (bitsI W64) raw)
  dep-w W64 raw k refl = refl , refl
  dep-w W1  raw k ()
  dep-w W8  raw k ()
  dep-w W16 raw k ()
  dep-w W32 raw k ()

  dep-m : ∀ e k (m : HM.Maybe (W HT.× Integer)) → constOf e ≡ m → HP.maybe HM.Nothing (λ wk → depthW (HT.fst wk) (HT.snd wk)) m ≡ HM.Just k
        → Σ Integer (λ raw → (e ≡ Const W64 raw) × (k ≡ signedI (bitsI W64) raw))
  dep-m e k (HM.Just (w HT., raw)) h1 h2 = raw , trans (cinv e h1) (cong (λ w′ → Const w′ raw) (proj₁ (dep-w w raw k h2))) , proj₂ (dep-w w raw k h2)

  dep-v : ∀ σ e v raw k → e ≡ Const W64 raw → k ≡ signedI (bitsI W64) raw → Meaning.eval (mach F σ) e ≡ just v → s64 v ≡ k
  dep-v σ _ v raw k refl refl hv = trans (cong s64 (sym (jinj hv))) (s64-k raw)

  dep-v2 : ∀ σ e v k → Σ Integer (λ raw → (e ≡ Const W64 raw) × (k ≡ signedI (bitsI W64) raw)) → Meaning.eval (mach F σ) e ≡ just v → s64 v ≡ k
  dep-v2 σ e v k (raw , p , q) hv = dep-v σ e v raw k p q hv

  dep-f : ∀ {x : Reg} {xs : List Reg} {v vs k} {b : Bool} → b ≡ False
        → Σ ℕ (λ dv → (depthP xs vs ≡ HM.Just dv) × (s64 dv ≡ k))
        → Σ ℕ (λ dv → ((if b then HM.Just v else depthP xs vs) ≡ HM.Just dv) × (s64 dv ≡ k))
  dep-f refl r = r

  mutual
    -- the depth the call reads: the static one, from its value
    dep-x : ∀ σ (xs : List Arg) ve k → depthOf xs ≡ HM.Just k → PP.evalR σ (HP.map argVal xs) ≡ just ve
          → Σ ℕ (λ dv → (depthP (HP.map argReg xs) ve ≡ HM.Just dv) × (s64 dv ≡ k))
    dep-x σ (x ∷ xs) ve k h1 h2 = dep-c σ x xs ve k (regName (argReg x) HP.== primStringToList "@sp") refl h1 (ev-cons _ _ h2)

    dep-c : ∀ σ x (xs : List Arg) ve k (b : Bool) → (regName (argReg x) HP.== primStringToList "@sp") ≡ b
          → (if b then HP.maybe HM.Nothing (λ wk → depthW (HT.fst wk) (HT.snd wk)) (constOf (argVal x)) else depthOf xs) ≡ HM.Just k
          → Σ ℕ (λ v → Σ (List ℕ) (λ vs → (Meaning.eval (mach F σ) (argVal x) ≡ just v) × ((PP.evalR σ (HP.map argVal xs) ≡ just vs) × (ve ≡ v ∷ vs))))
          → Σ ℕ (λ dv → (depthP (argReg x ∷ HP.map argReg xs) ve ≡ HM.Just dv) × (s64 dv ≡ k))
    dep-c σ x xs ve k True  e h (v , vs , hv , hvs , refl) =
      v , cong (λ c → if c then HM.Just v else depthP (HP.map argReg xs) vs) e , dep-v2 σ (argVal x) v k (dep-m (argVal x) k (constOf (argVal x)) refl h) hv
    dep-c σ x xs ve k False e h (v , vs , hv , hvs , refl) =
      subst (λ c → Σ ℕ (λ dv → ((if c then HM.Just v else depthP (HP.map argReg xs) vs) ≡ HM.Just dv) × (s64 dv ≡ k))) (sym e)
            (dep-f {argReg x} {HP.map argReg xs} {v} {vs} {k} {False} refl (dep-x σ xs vs k h hvs))

  -- ---------------------------------------------------------------------------
  -- A slot's address: from the callee's entry, as the input's load has it

  ring-a : ∀ R k P f → ((R ℤ.+ k) ℤ.- P) ℤ.+ (f ℤ.- (k ℤ.- P)) ≡ R ℤ.+ f
  ring-a = +-*-Solver.solve 4 (λ R k P f → ((R +-*-Solver.:+ k) +-*-Solver.:- P) +-*-Solver.:+ (f +-*-Solver.:- (k +-*-Solver.:- P)) +-*-Solver.:= R +-*-Solver.:+ f) refl

  lhs-a : ∀ w R k P f → mod2 w (+ mod2 w ((R ℤ.+ k) ℤ.- P) ℤ.+ (f ℤ.- (k ℤ.- P))) ≡ mod2 w (R ℤ.+ f)
  lhs-a w R k P f = trans (mod2-+ˡ w ((R ℤ.+ k) ℤ.- P) (f ℤ.- (k ℤ.- P))) (cong (mod2 w) (ring-a R k P f))

  rhs-a : ∀ W R f → add (bits W) (mod2 (bits W) R) (mod2 (bits W) (mod2I (bitsI W) f)) ≡ mod2 (bits W) (R ℤ.+ f)
  rhs-a W R f =
    trans (cong (λ z → mod2 (bits W) (+ mod2 (bits W) R ℤ.+ + z)) (trans (cong (mod2 (bits W)) (mod2I-okW W f)) (mod2-mod2 (bits W) f)))
          (trans (mod2-+ˡ (bits W) R (+ mod2 (bits W) f)) (mod2-+ʳ (bits W) R f))

  -- the load's address
  y-of : ∀ σ f y → Meaning.eval (mach F σ) (spPlus sc f) ≡ just y → y ≡ mod2 (bits (regW (scSp sc))) (regs σ sp0Name ℤ.+ f)
  y-of σ f y h = trans (sym (jinj h)) (rhs-a (regW (scSp sc)) (regs σ sp0Name) f)

  ring-b : ∀ R k P f → ((R ℤ.+ k) ℤ.+ P) ℤ.+ (f ℤ.- (k ℤ.+ P)) ≡ R ℤ.+ f
  ring-b = +-*-Solver.solve 4 (λ R k P f → ((R +-*-Solver.:+ k) +-*-Solver.:+ P) +-*-Solver.:+ (f +-*-Solver.:- (k +-*-Solver.:+ P)) +-*-Solver.:= R +-*-Solver.:+ f) refl

  -- the callee's base past the caller's at k, either way the stack grows
  lhs-g : ∀ (d : Bool) w R k P f → mod2 w (+ mod2 w (DB.if d then (R ℤ.+ k) ℤ.- P else (R ℤ.+ k) ℤ.+ P) ℤ.+ (f ℤ.- (DB.if d then k ℤ.- P else k ℤ.+ P))) ≡ mod2 w (R ℤ.+ f)
  lhs-g True  w R k P f = lhs-a w R k P f
  lhs-g False w R k P f = trans (mod2-+ˡ w ((R ℤ.+ k) ℤ.+ P) (f ℤ.- (k ℤ.+ P))) (cong (mod2 w) (ring-b R k P f))

  -- the check's Boolean of the direction, as the direction
  ifT : ∀ {d : Bool} (A B : Bool) → dn ≡ d → (if dn then A else B) ≡ True → (if d then A else B) ≡ True
  ifT A B e h = subst (λ b → (if b then A else B) ≡ True) e h

  -- the check's equality of offsets
  eqI-ok′ : ∀ a b → eqI a b ≡ True → a ≡ b
  eqI-ok′ (+ m)    (+ n)    p = cong +_ (NP.≡ᵇ⇒≡ m n (subst (λ z → DB.T z) (sym p) tt))
  eqI-ok′ ℤ.-[1+ m ] ℤ.-[1+ n ] p = cong ℤ.-[1+_] (NP.≡ᵇ⇒≡ m n (subst (λ z → DB.T z) (sym p) tt))
  eqI-ok′ (+ m)      ℤ.-[1+ n ] ()
  eqI-ok′ ℤ.-[1+ m ] (+ n)      ()

  module Prem
    (pfresh : ∀ tv r → case1 tv ≡ HM.Just r → ∀ g → In g (HT.fst r) → ProtoNm (rgName g) → ⊥)
    (spNS : isSlot (regName (pSp P)) ≡ False)
    (sigNS : ∀ t ps p → sigAt (lcSigs cfg) t ≡ HM.Just ps → In p (params ps) → isSlot (regName p) ≡ False)
    -- the frame's stack pointer is the machine's; the check's push its
    (scW : regW (scSp sc) ≡ regW (pSp P))
    (pushP : ∀ c → push c ≡ + pPush P c)
    -- the stack pointer's width: room for a slot's distance from the push
    (spW21 : 21 ℕ.≤ PP.spW) where

    -- ---------------------------------------------------------------------------
    -- The callee's entry stack pointer, from the static depth

    dc : ∀ tv (sig : HM.Maybe (List Reg)) → sigAt (lcSigs cfg) tv ≡ sig → ∀ gs ve ρ → depthP (callRegs sig gs ve) (callVals sig ρ gs ve) ≡ depthP gs ve
    dc tv HM.Nothing   e gs ve ρ = refl
    dc tv (HM.Just ps) e gs ve ρ =
      trans (depth-skip (params ps) (HP.map (paramVal ρ gs ve) (params ps)) _ _ (sl-map _ (params ps)) (λ p i → nslot-nsp (regName p) (sigNS tv ps p e i)))
            (depth-slot gs ve)

    dep-call : ∀ tv (xs : List Arg) ve ρ → depthP (callGs cfg tv xs ve) (callGv cfg ρ tv xs ve) ≡ depthP (HP.map argReg xs) ve
    dep-call tv xs ve ρ = dc tv (sigAt (lcSigs cfg) tv) refl (HP.map argReg xs) ve ρ

    cb-d : ∀ σ args avs k → Σ ℕ (λ dv → (depthP args avs ≡ HM.Just dv) × (s64 dv ≡ k)) → PP.callerBase σ args avs ≡ regs σ sp0Name ℤ.+ k
    cb-d σ args avs k (dv , hd , hs) = trans (cong (HM.maybe (PP.spOf σ) (λ d → regs σ sp0Name ℤ.+ s64 d)) hd) (cong (λ z → regs σ sp0Name ℤ.+ z) hs)

    cb-k : ∀ σ tv (xs : List Arg) ve k → depthOf xs ≡ HM.Just k → PP.evalR σ (HP.map argVal xs) ≡ just ve
         → PP.callerBase σ (callGs cfg tv xs ve) (callGv cfg (regs σ) tv xs ve) ≡ regs σ sp0Name ℤ.+ k
    cb-k σ tv xs ve k h1 h2 =
      cb-d σ (callGs cfg tv xs ve) (callGv cfg (regs σ) tv xs ve) k
        (proj₁ (dep-x σ xs ve k h1 h2) , trans (dep-call tv xs ve (regs σ)) (proj₁ (proj₂ (dep-x σ xs ve k h1 h2))) , proj₂ (proj₂ (dep-x σ xs ve k h1 h2)))

    -- the callee's base as the check has it, as the semantics has it
    cb-dir : ∀ (d : Bool) → dn ≡ d → ∀ k c → calleeBase push k c ≡ (DB.if d then k ℤ.- + pPush P c else k ℤ.+ + pPush P c)
    cb-dir True  e k c = trans (cong (λ b → if b then subI k (push c) else addI k (push c)) e) (cong (λ q → k ℤ.- q) (pushP c))
    cb-dir False e k c = trans (cong (λ b → if b then subI k (push c) else addI k (push c)) e) (cong (λ q → k ℤ.+ q) (pushP c))

    es-g : ∀ (d : Bool) → pDown P ≡ d → ∀ σ args avs c
         → PP.entrySp σ args avs c ≡ mod2 PP.spW (DB.if d then PP.callerBase σ args avs ℤ.- + pPush P c else PP.callerBase σ args avs ℤ.+ + pPush P c)
    es-g d e σ args avs c = cong (λ z → mod2 PP.spW (DB.if z then PP.callerBase σ args avs ℤ.- + pPush P c else PP.callerBase σ args avs ℤ.+ + pPush P c)) e

    -- the store's address of a slot argument is its load's
    f1g : ∀ (d : Bool) → dn ≡ d → pDown P ≡ d → ∀ σ tv (xs : List Arg) ve c k o f y → depthOf xs ≡ HM.Just k → PP.evalR σ (HP.map argVal xs) ≡ just ve
        → o ≡ f ℤ.- calleeBase push k c → Meaning.eval (mach F σ) (spPlus sc f) ≡ just y
        → mod2 PP.spW (+ PP.entrySp σ (callGs cfg tv xs ve) (callGv cfg (regs σ) tv xs ve) c ℤ.+ o) ≡ y
    f1g d e2 e1 σ tv xs ve c k o f y h1 h2 ho hy =
      trans (cong (λ z → mod2 PP.spW (+ z ℤ.+ o)) (trans (es-g d e1 σ (callGs cfg tv xs ve) (callGv cfg (regs σ) tv xs ve) c)
                                                          (cong (λ b → mod2 PP.spW (DB.if d then b ℤ.- + pPush P c else b ℤ.+ + pPush P c)) (cb-k σ tv xs ve k h1 h2))))
        (trans (cong (λ z → mod2 PP.spW (+ mod2 PP.spW (DB.if d then (regs σ sp0Name ℤ.+ k) ℤ.- + pPush P c else (regs σ sp0Name ℤ.+ k) ℤ.+ + pPush P c) ℤ.+ z))
                     (trans ho (cong (λ q → f ℤ.- q) (cb-dir d e2 k c))))
          (trans (lhs-g d PP.spW (regs σ sp0Name) k (+ pPush P c) f)
                 (sym (trans (y-of σ f y hy) (cong (λ w → mod2 (bits w) (regs σ sp0Name ℤ.+ f)) scW)))))

    f1 : ∀ σ tv (xs : List Arg) ve c k o f y → depthOf xs ≡ HM.Just k → PP.evalR σ (HP.map argVal xs) ≡ just ve
       → o ≡ f ℤ.- calleeBase push k c → Meaning.eval (mach F σ) (spPlus sc f) ≡ just y
       → mod2 PP.spW (+ PP.entrySp σ (callGs cfg tv xs ve) (callGv cfg (regs σ) tv xs ve) c ℤ.+ o) ≡ y
    f1 = f1g dn refl pd

    -- ---------------------------------------------------------------------------
    -- es1: the callee's entry stack pointer

    dep2 : ∀ tv (xs ys : List Arg) σ (ve ve′ : List ℕ) → NoSpL (HP.map argReg ys)
         → Σ (List ℕ) (λ vb → (ve′ ≡ ve ++ vb) × ((PP.evalR σ (HP.map argVal ys) ≡ just vb) × SameLen (HP.map argVal xs) ve))
         → depthP (callGs cfg tv (xs ++ ys) ve′) (callGv cfg (regs σ) tv (xs ++ ys) ve′) ≡ depthP (callGs cfg tv xs ve) (callGv cfg (regs σ) tv xs ve)
    dep2 tv xs ys σ ve ve′ ns (vb , q , _ , sl) =
      trans (cong₂ (λ G V → depthP (callRegs (sigAt (lcSigs cfg) tv) G V) (callVals (sigAt (lcSigs cfg) tv) (regs σ) G V)) (map-app argReg xs ys) q)
            (depth-call (sigAt (lcSigs cfg) tv) (regs σ) (HP.map argReg xs) ve (HP.map argReg ys) vb (sl-av xs sl) ns
                        (λ ps e′ p i → nslot-nsp (regName p) (sigNS tv ps p e′ i)))

    dep1 : ∀ tv (xs ys : List Arg) σ (ve ve′ : List ℕ) → PP.evalR σ (HP.map argVal xs) ≡ just ve → PP.evalR σ (HP.map argVal (xs ++ ys)) ≡ just ve′
         → NoSpL (HP.map argReg ys)
         → depthP (callGs cfg tv (xs ++ ys) ve′) (callGv cfg (regs σ) tv (xs ++ ys) ve′) ≡ depthP (callGs cfg tv xs ve) (callGv cfg (regs σ) tv xs ve)
    dep1 tv xs ys σ ve ve′ h1 h2 ns =
      dep2 tv xs ys σ ve ve′ ns (ev-app σ (HP.map argVal xs) (HP.map argVal ys) (subst (λ z → PP.evalR σ z ≡ just ve′) (map-app argVal xs ys) h2) h1)

    -- the caller's base, from registers alike at sp and sp0 and the same depth
    cb-gen : ∀ {σ τ} args avs args′ avs′ → regs τ (regName (pSp P)) ≡ regs σ (regName (pSp P)) → regs τ sp0Name ≡ regs σ sp0Name
           → depthP args′ avs′ ≡ depthP args avs → PQ.callerBase τ args′ avs′ ≡ PP.callerBase σ args avs
    cb-gen {σ} {τ} args avs args′ avs′ hs h0 hd =
      trans (cong (HM.maybe (PQ.spOf τ) (λ d → regs τ sp0Name ℤ.+ s64 d)) hd)
            (cong₂ (λ a b → HM.maybe a (λ d → b ℤ.+ s64 d) (depthP args avs)) hs h0)

    es-gen : ∀ {σ τ} args avs args′ avs′ c → regs τ (regName (pSp P)) ≡ regs σ (regName (pSp P)) → regs τ sp0Name ≡ regs σ sp0Name
           → depthP args′ avs′ ≡ depthP args avs → PQ.entrySp τ args′ avs′ c ≡ PP.entrySp σ args avs c
    es-gen {σ} {τ} args avs args′ avs′ c hs h0 hd =
      cong (λ b → mod2 PP.spW (DB.if pDown P then b ℤ.- + pPush P c else b ℤ.+ + pPush P c)) (cb-gen {σ} {τ} args avs args′ avs′ hs h0 hd)

    es1 : ∀ {k r g t c′ xs tv c σ args avs τ args′ avs′} → case1 k ≡ HM.Just r
        → CallAt (HM.Just r) k g (t , c′ , xs) tv c σ args avs τ args′ avs′
        → PQ.entrySp τ args′ avs′ c ≡ PP.entrySp σ args avs c
    es1 {k} {r} {g} {t} {c′} {xs} {tv} {c} {σ} {args} {avs} {τ} {args′} {avs′} e (stc , refl , _ , (ds , R) , ve , ve′ , h1 , h2 , ea , eav , ea′ , eav′) =
      es-gen {σ} {τ} args avs args′ avs′ c
        (SRDef.s-regs R (regName (pSp P)) (λ g gi q → pfresh k r e g gi (inj₁ (sym q))) spNS)
        (SRDef.s-regs R sp0Name (λ g gi q → nsp-of (fBlocks (proj₁ (c1-rok k r e))) (HT.fst r) g (proj₂ (proj₂ (c1-rok k r e))) gi (sym q)) refl)
        (trans (cong₂ depthP ea′ eav′)
               (trans (dep1 tv xs (stkArgs sc (HT.fst (HT.snd r)) t c xs) σ ve ve′ h1 h2
                            (nosp-stk (HT.fst (HT.snd r)) t c xs
                                      (proj₂ (subst (λ m → HM.maybe ⊤ (λ r′ → (noStkArgs xs ≡ True)
                                                        × (HP.maybe (noOwnCall pointed own t) (callSlotsOk push pointed own isC2 (HT.fst (HT.snd r′)) t c′) (depthOf xs) ≡ True)) m)
                                                    e (proj₂ stc)))))
                      (sym (cong₂ depthP ea eav))))

    -- the caller's base, the same
    cb1 : ∀ {k r g t c′ xs tv c σ args avs τ args′ avs′} → case1 k ≡ HM.Just r
        → CallAt (HM.Just r) k g (t , c′ , xs) tv c σ args avs τ args′ avs′
        → PQ.callerBase τ args′ avs′ ≡ PP.callerBase σ args avs
    cb1 {k} {r} {g} {t} {c′} {xs} {tv} {c} {σ} {args} {avs} {τ} {args′} {avs′} e (stc , refl , _ , (ds , R) , ve , ve′ , h1 , h2 , ea , eav , ea′ , eav′) =
      cb-gen {σ} {τ} args avs args′ avs′
        (SRDef.s-regs R (regName (pSp P)) (λ g gi q → pfresh k r e g gi (inj₁ (sym q))) spNS)
        (SRDef.s-regs R sp0Name (λ g gi q → nsp-of (fBlocks (proj₁ (c1-rok k r e))) (HT.fst r) g (proj₂ (proj₂ (c1-rok k r e))) gi (sym q)) refl)
        (trans (cong₂ depthP ea′ eav′)
               (trans (dep1 tv xs (stkArgs sc (HT.fst (HT.snd r)) t c xs) σ ve ve′ h1 h2
                            (nosp-stk (HT.fst (HT.snd r)) t c xs
                                      (proj₂ (subst (λ m → HM.maybe ⊤ (λ r′ → (noStkArgs xs ≡ True)
                                                        × (HP.maybe (noOwnCall pointed own t) (callSlotsOk push pointed own isC2 (HT.fst (HT.snd r′)) t c′) (depthOf xs) ≡ True)) m)
                                                    e (proj₂ stc)))))
                      (sym (cong₂ depthP ea eav))))

    -- ---------------------------------------------------------------------------
    -- em1: a call's slot arguments, each the input's bytes stored back

    cso-of : ∀ k r → case1 k ≡ HM.Just r → ∀ t c xs kd → depthOf xs ≡ HM.Just kd → StatC k (t , c , xs)
           → callSlotsOk push pointed own isC2 (HT.fst (HT.snd r)) t c kd ≡ True
    cso-of k r e t c xs kd hk stc =
      subst (λ d → HP.maybe (noOwnCall pointed own t) (callSlotsOk push pointed own isC2 (HT.fst (HT.snd r)) t c) d ≡ True) hk
        (proj₂ (subst (λ m → HM.maybe ⊤ (λ r′ → (noStkArgs xs ≡ True)
                         × (HP.maybe (noOwnCall pointed own t) (callSlotsOk push pointed own isC2 (HT.fst (HT.snd r′)) t c) (depthOf xs) ≡ True)) m)
                      e (proj₂ stc)))

    so-m : ∀ (m : HM.Maybe Integer) q → HP.maybe False (λ n → eqI n q) m ≡ True → Σ ℤ (λ o → (m ≡ HM.Just o) × (o ≡ q))
    so-m (HM.Just o) q h = o , refl , eqI-ok′ o q h

    so-just : ∀ (m : HM.Maybe ℤ) o o′ → m ≡ HM.Just o → HM.maybe nothing just m ≡ just o′ → o′ ≡ o
    so-just _ o o′ refl refl = refl

    -- in no slot and not stale for the callee: in no region of the caller
    outG : ∀ k r g x a → case1 k ≡ HM.Just r → FrameFits (s0g g) (HT.fst r) → callPartD k (s0g g) x a ≡ False
         → slotAt (HT.fst (HT.snd r)) x (+ a ℤ.- + s0g g) ≡ False
         → ∀ gr → In gr (HT.fst r) → (a ℕ.< baseOf (s0g g) gr) ⊎ (baseOf (s0g g) gr ℕ.+ nB (rgW gr) ℕ.≤ a)
    outG k r g x a e ff hp hs gr i =
      out-of (s0g g) (baseOf (s0g g) gr) a gr (proj₁ ff gr i)
        (ra-none (HT.fst r) (+ a ℤ.- + s0g g) (+ 1)
           (isJ-F (regionAt (HT.fst r) (+ a ℤ.- + s0g g) (+ 1))
              (and-T2 (isJust (regionAt (HT.fst r) (+ a ℤ.- + s0g g) (+ 1)))
                 (trans (cong (λ b → isJust (regionAt (HT.fst r) (+ a ℤ.- + s0g g) (+ 1)) && not b) (sym hs))
                        (trans (sym (cong (HM.maybe False (λ r′ → regPartD (HT.fst r′) (HT.fst (HT.snd r′)) (s0g g) x a)) e)) hp))))
           gr i)

    module Call (k : ℕ) (r : C1) (e : case1 k ≡ HM.Just r) (g : G) (t : Expr) (c : Conv) (xs : List Arg) (tv : ℕ) (σ : St)
                (kd : Integer) (hk : depthOf xs ≡ HM.Just kd) (ve : List ℕ) (h1 : PP.evalR σ (HP.map argVal xs) ≡ just ve)
                (stc : StatC k (t , c , xs)) (sa : SlotAcc r (s0g g) (t , c , xs) σ) where

      so : FrameIO
      so = HT.fst (HT.snd r)

      L : List (Integer HT.× Reg)
      L = fiStk so t c kd

      sE : ℕ
      sE = PP.entrySp σ (callGs cfg tv xs ve) (callGv cfg (regs σ) tv xs ve) c

      cso : callSlotsOk push pointed own isC2 so t c kd ≡ True
      cso = cso-of k r e t c xs kd hk stc

      record SlotF (cr : Integer HT.× Reg) : Set where
        field
          sf-o   : ℤ
          sf-y   : ℕ
          sf-no  : nameOff (regName (HT.snd cr)) ≡ HM.Just sf-o
          sf-ev  : Meaning.eval (mach F σ) (spPlus sc (HT.fst cr)) ≡ just sf-y
          sf-at  : mod2 PP.spW (+ sE ℤ.+ sf-o) ≡ sf-y
          sf-s0  : + s0g g ℤ.+ HT.fst cr ≡ + sf-y
          sf-lim : sf-y ℕ.+ nB (regW (HT.snd cr)) ℕ.≤ 2 ℕ.^ 64
          sf-pos : 0 ℕ.< nB (regW (HT.snd cr))
          sf-oeq : sf-o ≡ HT.fst cr ℤ.- calleeBase push kd c
          sf-le  : slotSide kd cr ≡ True
          sf-fit : slotFits push kd c cr ≡ True

      sn1 : ∀ cr → In cr L → slotName1 push kd c cr ≡ True
      sn1 cr i = all-in (slotName1 push kd c) (L ++ fiGot so t c kd) (&&-l (all (slotName1 push kd c) (L ++ fiGot so t c kd)) _ cso) (in-app-l L (fiGot so t c kd) i)

      R5 : Bool
      R5 = offsetsUniq L && ((HP.null L || ptrOk pointed isC2 t) && all (λ e′ → all (coversOwn (L ++ fiGot so t c kd)) (own e′)) (callTargets pointed t))

      fits : ∀ cr → In cr L → slotFits push kd c cr ≡ True
      c2 : (HP.null (fiGot so t c kd) && (all (slotSide kd) L && (all (slotFits push kd c) L && R5))) ≡ True
      c2 = &&-r (all (slotName1 push kd c) (L ++ fiGot so t c kd)) _ cso

      c3 : (all (slotSide kd) L && (all (slotFits push kd c) L && R5)) ≡ True
      c3 = &&-r (HP.null (fiGot so t c kd)) _ c2

      fits cr i = all-in (slotFits push kd c) L (&&-l (all (slotFits push kd c) L) _ (&&-r (all (slotSide kd) L) _ c3)) i

      les : ∀ cr → In cr L → slotSide kd cr ≡ True
      les cr i = all-in (slotSide kd) L (&&-l (all (slotSide kd) L) _ c3) i

      slotF2 : ∀ cr → In cr L → Σ ℤ (λ o → (nameOff (regName (HT.snd cr)) ≡ HM.Just o) × (o ≡ HT.fst cr ℤ.- calleeBase push kd c))
             → Σ ℕ (λ y → (Meaning.eval (mach F σ) (spPlus sc (HT.fst cr)) ≡ just y) × ((+ s0g g ℤ.+ HT.fst cr ≡ + y) × (y ℕ.+ nB (regW (HT.snd cr)) ℕ.≤ 2 ℕ.^ 64)))
             → SlotF cr
      slotF2 cr i (o , hno , oeq) (y , ev , s0e , lim) = record
        { sf-o = o ; sf-y = y ; sf-no = hno ; sf-ev = ev
        ; sf-at = f1 σ tv xs ve c kd o (HT.fst cr) y hk h1 oeq ev
        ; sf-s0 = s0e ; sf-lim = lim ; sf-pos = nB-pos (regW (HT.snd cr)) (&&-l (ltI (+ 0) (bytesOf (regW (HT.snd cr)))) _ (fits cr i))
        ; sf-oeq = oeq ; sf-le = les cr i ; sf-fit = fits cr i }

      slotF : ∀ cr → In cr L → SlotF cr
      slotF cr i = slotF2 cr i (so-m (nameOff (regName (HT.snd cr))) (HT.fst cr ℤ.- calleeBase push kd c) (sn1 cr i)) (sa kd hk cr i)

      -- the slot arguments of a part M of the call's slots
      hs : List (Integer HT.× Reg) → List Reg
      hs M = HP.map argReg (HP.map mkA M)

      SubL : List (Integer HT.× Reg) → Set
      SubL M = ∀ cr → In cr M → In cr L

      yOf : ∀ cr → In cr L → ℕ
      yOf cr i = SlotF.sf-y (slotF cr i)

      wOf : Integer HT.× Reg → W
      wOf cr = regW (HT.snd cr)

      -- one slot's store, at a byte it misses
      miss1 : ∀ cr (i : In cr L) v (ν : ℕ → ℤ) a → (∀ m → m ℕ.< nB (wOf cr) → a ≡ yOf cr i ℕ.+ m → ⊥)
            → maybeD (λ o → storeAt cp (bits (wOf cr)) (mod2 PP.spW (+ sE ℤ.+ o)) v ν) ν (slotOffOf (regName (HT.snd cr))) a ≡ ν a
      miss1 cr i v ν a h =
        psm-miss PP.spW sE (HT.snd cr) v (slotOffOf (regName (HT.snd cr))) ν a
          (λ o′ eo j jj ea →
             h j (subst (j ℕ.<_) (idx-nB (wOf cr) (SlotF.sf-pos (slotF cr i))) (in-upTo _ jj))
               (trans ea (trans (cong (λ o″ → mod2 64 (+ mod2 PP.spW (+ sE ℤ.+ o″) ℤ.+ + j)) (so-just (nameOff (regName (HT.snd cr))) (SlotF.sf-o (slotF cr i)) o′ (SlotF.sf-no (slotF cr i)) eo))
                          (trans (cong (λ x → mod2 64 (+ x ℤ.+ + j)) (SlotF.sf-at (slotF cr i)))
                                 (low64 (yOf cr i) j (NP.<-≤-trans (NP.+-monoʳ-< (yOf cr i) (subst (j ℕ.<_) (idx-nB (wOf cr) (SlotF.sf-pos (slotF cr i))) (in-upTo _ jj))) (SlotF.sf-lim (slotF cr i))))))))

      -- the value of a slot argument: the input's load at its address
      hv-of : ∀ cr (i : In cr L) v → Meaning.eval (mach F σ) (argVal (mkA cr)) ≡ just v
            → v ≡ mod2 (bits (wOf cr)) (ldF (bytes σ) (yOf cr i) (accIdx (wOf cr)))
      hv-of cr i v h = sym (jinj (trans (sym (cong (DM.map (λ x → mod2 (bits (wOf cr)) (Meaning.load (mach F σ) (bits (wOf cr)) x))) (SlotF.sf-ev (slotF cr i)))) h))

      -- one slot's store, at one of its bytes: the input's
      hit1 : ∀ cr (i : In cr L) v (ν : ℕ → ℤ) m → (∀ a → bytes σ a ≡ + byteN (bytes σ) a) → (∀ a′ → ν a′ ≡ + byteN ν a′)
           → v ≡ mod2 (bits (wOf cr)) (ldF (bytes σ) (yOf cr i) (accIdx (wOf cr))) → m ℕ.< nB (wOf cr)
           → maybeD (λ o → storeAt cp (bits (wOf cr)) (mod2 PP.spW (+ sE ℤ.+ o)) v ν) ν (slotOffOf (regName (HT.snd cr))) (yOf cr i ℕ.+ m) ≡ bytes σ (yOf cr i ℕ.+ m)
      hit1 cr i v ν m hbσ hν hv m< =
        trans (cong (λ q → maybeD (λ o → storeAt cp (bits (wOf cr)) (mod2 PP.spW (+ sE ℤ.+ o)) v ν) ν (HM.maybe nothing just q) (yOf cr i ℕ.+ m)) (SlotF.sf-no (slotF cr i)))
          (trans (cong (λ x → storeAt cp (bits (wOf cr)) x v ν (yOf cr i ℕ.+ m)) (SlotF.sf-at (slotF cr i)))
            (trans (cong (λ v′ → storeAt cp (bits (wOf cr)) (yOf cr i) v′ ν (yOf cr i ℕ.+ m)) hv)
              (store-load (wOf cr) (yOf cr i) (bytes σ) ν m (SlotF.sf-pos (slotF cr i)) (SlotF.sf-lim (slotF cr i)) hbσ hν m<)))

      EvM : List (Integer HT.× Reg) → List ℕ → Set
      EvM M vb = PP.evalR σ (HP.map argVal (HP.map mkA M)) ≡ just vb

      EvC : (Integer HT.× Reg) → List (Integer HT.× Reg) → List ℕ → Set
      EvC cr M vb = Σ ℕ (λ v → Σ (List ℕ) (λ vs → (Meaning.eval (mach F σ) (argVal (mkA cr)) ≡ just v) × ((EvM M vs) × (vb ≡ v ∷ vs))))

      Hit : (M : List (Integer HT.× Reg)) → SubL M → ℕ → Set
      Hit M sub a = Σ (Integer HT.× Reg) (λ cr → Σ (In cr M) (λ i → Σ ℕ (λ m → (m ℕ.< nB (wOf cr)) × (a ≡ yOf cr (sub cr i) ℕ.+ m))))

      ph-w : ∀ cr M a (sub : SubL (cr ∷ M)) → (∀ m → m ℕ.< nB (wOf cr) → a ≡ yOf cr (sub cr in-here) ℕ.+ m → ⊥)
           → Hit (cr ∷ M) sub a → Hit M (λ c′ i → sub c′ (in-there i)) a
      ph-w cr M a sub nm (_   , in-here    , m , m< , ea) = ⊥-elim (nm m m< ea)
      ph-w cr M a sub nm (cr′ , in-there i , m , m< , ea) = cr′ , i , m , m< , ea

      mutual
        -- no slot of M writes a: memory as it was
        ps-miss′ : ∀ M vb (ν : ℕ → ℤ) a (sub : SubL M) → EvM M vb
                 → (∀ cr (i : In cr M) m → m ℕ.< nB (wOf cr) → a ≡ yOf cr (sub cr i) ℕ.+ m → ⊥)
                 → PP.putSlots sE (hs M) vb ν a ≡ ν a
        ps-miss′ []       vb ν a sub hev hm = refl
        ps-miss′ (cr ∷ M) vb ν a sub hev hm = pm-s cr M vb ν a sub hm (ev-cons _ _ hev)

        pm-s : ∀ cr M vb (ν : ℕ → ℤ) a (sub : SubL (cr ∷ M))
             → (∀ cr′ (i : In cr′ (cr ∷ M)) m → m ℕ.< nB (wOf cr′) → a ≡ yOf cr′ (sub cr′ i) ℕ.+ m → ⊥)
             → EvC cr M vb → PP.putSlots sE (hs (cr ∷ M)) vb ν a ≡ ν a
        pm-s cr M vb ν a sub hm (v , vs , hv , hvs , refl) =
          trans (miss1 cr (sub cr in-here) v (putSlotsW cp PP.spW sE (hs M) vs ν) a (λ m m< ea → hm cr in-here m m< ea))
                (ps-miss′ M vs ν a (λ c′ i → sub c′ (in-there i)) hvs (λ c′ i → hm c′ (in-there i)))

      mutual
        -- a slot of M writes a: the input's byte
        ps-hit : ∀ M vb (ν : ℕ → ℤ) a (sub : SubL M) → EvM M vb → (∀ a′ → bytes σ a′ ≡ + byteN (bytes σ) a′) → (∀ a′ → ν a′ ≡ + byteN ν a′)
               → Hit M sub a → PP.putSlots sE (hs M) vb ν a ≡ bytes σ a
        ps-hit []       vb ν a sub hev hbσ hν (cr , () , _)
        ps-hit (cr ∷ M) vb ν a sub hev hbσ hν h = ph-s cr M vb ν a sub hbσ hν h (ev-cons _ _ hev)

        ph-s : ∀ cr M vb (ν : ℕ → ℤ) a (sub : SubL (cr ∷ M)) → (∀ a′ → bytes σ a′ ≡ + byteN (bytes σ) a′) → (∀ a′ → ν a′ ≡ + byteN ν a′)
             → Hit (cr ∷ M) sub a → EvC cr M vb → PP.putSlots sE (hs (cr ∷ M)) vb ν a ≡ bytes σ a
        ph-s cr M vb ν a sub hbσ hν h (v , vs , hv , hvs , refl) =
          ph-d cr M v vs ν a sub hbσ hν h hv hvs (yOf cr (sub cr in-here) NP.≤? a) (a NP.<? yOf cr (sub cr in-here) ℕ.+ nB (wOf cr))

        ph-d : ∀ cr M v vs (ν : ℕ → ℤ) a (sub : SubL (cr ∷ M)) → (∀ a′ → bytes σ a′ ≡ + byteN (bytes σ) a′) → (∀ a′ → ν a′ ≡ + byteN ν a′)
             → Hit (cr ∷ M) sub a → Meaning.eval (mach F σ) (argVal (mkA cr)) ≡ just v → EvM M vs
             → Dec (yOf cr (sub cr in-here) ℕ.≤ a) → Dec (a ℕ.< yOf cr (sub cr in-here) ℕ.+ nB (wOf cr))
             → PP.putSlots sE (hs (cr ∷ M)) (v ∷ vs) ν a ≡ bytes σ a
        ph-d cr M v vs ν a sub hbσ hν h hv hvs (yes p) (yes q) =
          subst (λ z → PP.putSlots sE (hs (cr ∷ M)) (v ∷ vs) ν z ≡ bytes σ z) (NP.m+[n∸m]≡n p)
            (hit1 cr (sub cr in-here) v (putSlotsW cp PP.spW sE (hs M) vs ν) (a ℕ.∸ yOf cr (sub cr in-here)) hbσ (ps-hb PP.spW sE (hs M) vs ν hν) (hv-of cr (sub cr in-here) v hv)
                  (NP.+-cancelˡ-< (yOf cr (sub cr in-here)) (a ℕ.∸ yOf cr (sub cr in-here)) (nB (wOf cr))
                                  (subst (ℕ._< yOf cr (sub cr in-here) ℕ.+ nB (wOf cr)) (sym (NP.m+[n∸m]≡n p)) q)))
        ph-d cr M v vs ν a sub hbσ hν h hv hvs (no ¬p) _ =
          trans (miss1 cr (sub cr in-here) v (putSlotsW cp PP.spW sE (hs M) vs ν) a (λ m m< ea → ¬p (subst (yOf cr (sub cr in-here) ℕ.≤_) (sym ea) (NP.m≤m+n _ m))))
                (ps-hit M vs ν a (λ c′ i → sub c′ (in-there i)) hvs hbσ hν
                        (ph-w cr M a sub (λ m m< ea → ¬p (subst (yOf cr (sub cr in-here) ℕ.≤_) (sym ea) (NP.m≤m+n _ m))) h))
        ph-d cr M v vs ν a sub hbσ hν h hv hvs (yes p) (no ¬q) =
          trans (miss1 cr (sub cr in-here) v (putSlotsW cp PP.spW sE (hs M) vs ν) a (λ m m< ea → ¬q (subst (ℕ._< yOf cr (sub cr in-here) ℕ.+ nB (wOf cr)) (sym ea) (NP.+-monoʳ-< _ m<))))
                (ps-hit M vs ν a (λ c′ i → sub c′ (in-there i)) hvs hbσ hν
                        (ph-w cr M a sub (λ m m< ea → ¬q (subst (ℕ._< yOf cr (sub cr in-here) ℕ.+ nB (wOf cr)) (sym ea) (NP.+-monoʳ-< _ m<))) h))

      -- ---------------------------------------------------------------------------
      -- A byte, by the caller's offset of it: in a slot of the call or not

      cv : ℕ → Integer
      cv a = + a ℤ.- + s0g g

      gotNil : fiGot so t c kd ≡ []
      gotNil = null-nil (fiGot so t c kd) (&&-l (HP.null (fiGot so t c kd)) _ c2)

      slotAtE : ∀ a → slotAt so (t , c , xs) (cv a) ≡ any (inSlot (cv a)) L
      slotAtE a = trans (cong (λ m → HM.maybe False (λ k′ → any (inSlot (cv a)) (fiStk so t c k′ ++ fiGot so t c k′)) m) hk)
                        (cong (λ (z : List (Integer HT.× Reg)) → any (inSlot (cv a)) z) (trans (cong (L ++_) gotNil) (app-nil L)))

      hit3 : ∀ a cr (i : In cr L) → (yOf cr i ℕ.≤ a) × (a ℕ.< yOf cr i ℕ.+ nB (wOf cr)) → Hit L (λ cr′ i′ → i′) a
      hit3 a cr i (lo , hi) =
        cr , i , a ℕ.∸ yOf cr i
        , NP.+-cancelˡ-< (yOf cr i) (a ℕ.∸ yOf cr i) (nB (wOf cr)) (subst (ℕ._< yOf cr i ℕ.+ nB (wOf cr)) (sym (NP.m+[n∸m]≡n lo)) hi)
        , sym (NP.m+[n∸m]≡n lo)

      hit2 : ∀ a → Σ (Integer HT.× Reg) (λ cr → In cr L × (inSlot (cv a) cr ≡ True)) → Hit L (λ cr i → i) a
      hit2 a (cr , i , h) =
        hit3 a cr i (inS-bounds (s0g g) (HT.fst cr) (yOf cr i) a (nB (wOf cr)) (SlotF.sf-s0 (slotF cr i))
                       (le-ok (&&-l (leI (HT.fst cr) (cv a)) _ h))
                       (subst (λ z → cv a ℤ.< HT.fst cr ℤ.+ z) (bytes-nat (wOf cr)) (lt-ok (&&-r (leI (HT.fst cr) (cv a)) _ h))))

      hitOf : ∀ a → slotAt so (t , c , xs) (cv a) ≡ True → Hit L (λ cr i → i) a
      hitOf a h = hit2 a (any-in (inSlot (cv a)) L (trans (sym (slotAtE a)) h))

      in-sl : ∀ a cr → (HT.fst cr ℤ.≤ cv a) × (cv a ℤ.< HT.fst cr ℤ.+ + nB (wOf cr)) → inSlot (cv a) cr ≡ True
      in-sl a cr (p , q) = and-TT (le-T p) (lt-T (subst (λ z → cv a ℤ.< HT.fst cr ℤ.+ z) (sym (bytes-nat (wOf cr))) q))

      missOf : ∀ a → slotAt so (t , c , xs) (cv a) ≡ False → ∀ cr (i : In cr L) m → m ℕ.< nB (wOf cr) → a ≡ yOf cr i ℕ.+ m → ⊥
      missOf a h cr i m m< ea =
        tf (trans (sym (any-intro (inSlot (cv a)) L cr i (in-sl a cr (inS-back (s0g g) (HT.fst cr) (yOf cr i) a m (nB (wOf cr)) (SlotF.sf-s0 (slotF cr i)) ea m<))))
                  (trans (sym (slotAtE a)) h))

      -- in no slot and not stale for the callee: in no region of the caller
      cpd : ∀ a → callPartD k (s0g g) (t , c , xs) a ≡ regPartD (HT.fst r) so (s0g g) (t , c , xs) a
      cpd a = cong (HM.maybe False (λ r′ → regPartD (HT.fst r′) (HT.fst (HT.snd r′)) (s0g g) (t , c , xs) a)) e

      outOf : FrameFits (s0g g) (HT.fst r) → ∀ a → callPartD k (s0g g) (t , c , xs) a ≡ False → slotAt so (t , c , xs) (cv a) ≡ False
            → ∀ gr → In gr (HT.fst r) → (a ℕ.< baseOf (s0g g) gr) ⊎ (baseOf (s0g g) gr ℕ.+ nB (rgW gr) ℕ.≤ a)
      outOf ff a hp hs gr i =
        out-of (s0g g) (baseOf (s0g g) gr) a gr (proj₁ ff gr i)
          (ra-none (HT.fst r) (cv a) (+ 1)
             (isJ-F (regionAt (HT.fst r) (cv a) (+ 1))
                (and-T2 (isJust (regionAt (HT.fst r) (cv a) (+ 1)))
                   (trans (cong (λ b → isJust (regionAt (HT.fst r) (cv a) (+ 1)) && not b) (sym hs)) (trans (sym (cpd a)) hp))))
             gr i)

      -- ---------------------------------------------------------------------------
      -- The push misses every slot byte

      pushB : DB.Bool
      pushB = 0 ℕ.<ᵇ pPush P c

      j<P : pushB ≡ DB.true → ∀ j → In j (upTo (ℕ._⊔_ 1 (ℕ.suc cp ℕ.* pPush P c ℕ./ ℕ.suc cp))) → j ℕ.< pPush P c
      j<P hb j jj =
        subst (j ℕ.<_) (trans (cong (ℕ._⊔_ 1) (trans (cong (ℕ._/ ℕ.suc cp) (NP.*-comm (ℕ.suc cp) (pPush P c))) (m*n/n≡m (pPush P c) (ℕ.suc cp))))
                              (NP.m≤n⇒m⊔n≡n (NP.<ᵇ⇒< 0 (pPush P c) (subst DB.T (sym hb) _))))
              (in-upTo _ jj)

      -- the stack growing down: the slot at or above the depth, the push
      -- below the call's base, at the callee's entry stack pointer
      pmD2 : ∀ a cr (i : In cr L) m → m ℕ.< nB (wOf cr) → a ≡ yOf cr i ℕ.+ m → ∀ j → j ℕ.< pPush P c → dn ≡ True → a ≡ mod2 64 (+ sE ℤ.+ + j)
          → Σ ℕ (λ e′ → HT.fst cr ≡ kd ℤ.+ + e′) → ⊥
      pmD2 a cr i m m< ea j jl e2 ej (e′ , hf) =
        disj PP.spW sE j (SlotF.sf-o (slotF cr i)) m a (d-of e′ (pPush P c) j m) (bits≤64 (regW (pSp P)))
          (trans ea (cong (ℕ._+ m) (sym (SlotF.sf-at (slotF cr i))))) ej
          (trans (cong (ℤ._+ + m) (o-eq kd (HT.fst cr) e′ (pPush P c) (SlotF.sf-o (slotF cr i)) hf
                                     (trans (SlotF.sf-oeq (slotF cr i)) (cong (λ q → HT.fst cr ℤ.- q) (cb-dir True e2 kd c)))))
                 (od-eq e′ (pPush P c) j m (NP.<⇒≤ jl)))
          (d-pos e′ (pPush P c) j m jl)
          (d-lim e′ (pPush P c) j m PP.spW
             (eP-lim kd (HT.fst cr) e′ (pPush P c) hf
                (subst (λ z → (HT.fst cr ℤ.- kd) ℤ.+ z ℤ.< + 1048576) (pushP c)
                   (lt-ok (ifT (ltI (addI (subI (HT.fst cr) kd) (push c)) (+ 1048576)) (leI (subI (addI kd (push c)) (HT.fst cr)) (+ 1048576)) e2
                            (&&-r (leI (+ 0) (push c)) _ (&&-r (ltI (+ 0) (bytesOf (wOf cr))) _ (SlotF.sf-fit (slotF cr i))))))))
             (NP.<-≤-trans m< (nB≤64 (wOf cr))) spW21)

      sideD : ∀ cr (i : In cr L) → dn ≡ True → leI kd (HT.fst cr) ≡ True
      sideD cr i e2 = ifT (leI kd (HT.fst cr)) (leI (addI (HT.fst cr) (bytesOf (wOf cr))) kd) e2 (SlotF.sf-le (slotF cr i))

      sideU : ∀ cr (i : In cr L) → dn ≡ False → leI (addI (HT.fst cr) (bytesOf (wOf cr))) kd ≡ True
      sideU cr i e2 = ifT (leI kd (HT.fst cr)) (leI (addI (HT.fst cr) (bytesOf (wOf cr))) kd) e2 (SlotF.sf-le (slotF cr i))

      -- the stack growing up: the slot wholly below the depth, the push
      -- above the call's base, below the callee's entry stack pointer
      kdU : ∀ cr → Σ ℕ (λ e′ → kd ≡ (HT.fst cr ℤ.+ bytesOf (wOf cr)) ℤ.+ + e′) → Σ ℕ (λ e′ → kd ≡ (HT.fst cr ℤ.+ + nB (wOf cr)) ℤ.+ + e′)
      kdU cr (e′ , hk) = e′ , trans hk (cong (λ z → (HT.fst cr ℤ.+ z) ℤ.+ + e′) (bytes-nat (wOf cr)))

      pmU2 : ∀ a cr (i : In cr L) m → m ℕ.< nB (wOf cr) → a ≡ yOf cr i ℕ.+ m → ∀ j → j ℕ.< pPush P c → dn ≡ False
           → a ≡ mod2 64 (+ mod2 PP.spW (+ sE ℤ.- + pPush P c) ℤ.+ + j) → Σ ℕ (λ e′ → kd ≡ (HT.fst cr ℤ.+ + nB (wOf cr)) ℤ.+ + e′) → ⊥
      pmU2 a cr i m m< ea j jl e2 ej (e′ , hk) =
        disjU PP.spW sE j (SlotF.sf-o (slotF cr i)) m a (dU (nB (wOf cr)) e′ m j) (pPush P c) (bits≤64 (regW (pSp P)))
          (trans ea (cong (ℕ._+ m) (sym (SlotF.sf-at (slotF cr i))))) ej
          (dU-eq (HT.fst cr) kd (nB (wOf cr)) e′ (pPush P c) m j (SlotF.sf-o (slotF cr i)) hk
                 (trans (SlotF.sf-oeq (slotF cr i)) (cong (λ q → HT.fst cr ℤ.- q) (cb-dir False e2 kd c)))
                 (NP.<⇒≤ m<))
          (dU-pos (nB (wOf cr)) e′ m j m<)
          (dU-lim (HT.fst cr) kd (nB (wOf cr)) e′ (pPush P c) m j PP.spW hk
                 (subst (λ z → (kd ℤ.+ z) ℤ.- HT.fst cr ℤ.≤ + 1048576) (pushP c)
                    (le-ok (ifT (ltI (addI (subI (HT.fst cr) kd) (push c)) (+ 1048576)) (leI (subI (addI kd (push c)) (HT.fst cr)) (+ 1048576)) e2
                              (&&-r (leI (+ 0) (push c)) _ (&&-r (ltI (+ 0) (bytesOf (wOf cr))) _ (SlotF.sf-fit (slotF cr i)))))))
                 jl spW21)

      ra-d : pDown P ≡ True → PP.raAt c sE ≡ sE
      ra-d e1 = cong (λ b → DB.if b then sE else mod2 PP.spW (+ sE ℤ.- + pPush P c)) e1

      ra-u : pDown P ≡ False → PP.raAt c sE ≡ mod2 PP.spW (+ sE ℤ.- + pPush P c)
      ra-u e1 = cong (λ b → DB.if b then sE else mod2 PP.spW (+ sE ℤ.- + pPush P c)) e1

      pm3g : ∀ (d : Bool) → dn ≡ d → pDown P ≡ d → ∀ a cr (i : In cr L) m → m ℕ.< nB (wOf cr) → a ≡ yOf cr i ℕ.+ m → ∀ j → j ℕ.< pPush P c
           → a ≡ mod2 64 (+ PP.raAt c sE ℤ.+ + j) → ⊥
      pm3g True  e2 e1 a cr i m m< ea j jl ej =
        pmD2 a cr i m m< ea j jl e2 (trans ej (cong (λ z → mod2 64 (+ z ℤ.+ + j)) (ra-d e1))) (sub-nat kd (HT.fst cr) (le-ok (sideD cr i e2)))
      pm3g False e2 e1 a cr i m m< ea j jl ej =
        pmU2 a cr i m m< ea j jl e2 (trans ej (cong (λ z → mod2 64 (+ z ℤ.+ + j)) (ra-u e1)))
             (kdU cr (sub-nat (HT.fst cr ℤ.+ bytesOf (wOf cr)) kd (le-ok (sideU cr i e2))))

      pm3 : ∀ a cr (i : In cr L) m → m ℕ.< nB (wOf cr) → a ≡ yOf cr i ℕ.+ m → ∀ j → j ℕ.< pPush P c → a ≡ mod2 64 (+ PP.raAt c sE ℤ.+ + j) → ⊥
      pm3 = pm3g dn refl pd

      pushMiss : ∀ a → Hit L (λ cr i → i) a
               → (DB.if pushB then storeAt cp (ℕ.suc cp ℕ.* pPush P c) (PP.raAt c sE) (raOf E tv) (bytes σ) else bytes σ) a ≡ bytes σ a
      pushMiss a (cr , i , m , m< , ea) =
        push-miss pushB (ℕ.suc cp ℕ.* pPush P c) (PP.raAt c sE) (raOf E tv) (bytes σ) a
          (λ hb j jj ej → pm3 a cr i m m< ea j (j<P hb j jj) ej)

      -- ---------------------------------------------------------------------------
      -- The key: the slot arguments over the output's push read as the input's push

      pushM : St → ℕ → ℤ
      pushM ν = DB.if pushB then storeAt cp (ℕ.suc cp ℕ.* pPush P c) (PP.raAt c sE) (raOf E tv) (bytes ν) else bytes ν

      keyB : ∀ (τ : St) ds → SRk k (HT.fst r) (s0g g) (Dof g) ds σ τ → FrameFits (s0g g) (HT.fst r) → ∀ vb → EvM L vb
           → ∀ a → Dof g a ≡ False → callPartD k (s0g g) (t , c , xs) a ≡ False
           → (b : Bool) → slotAt so (t , c , xs) (cv a) ≡ b
           → PP.putSlots sE (hs L) vb (pushM τ) a ≡ pushM σ a
      keyB τ ds R ff vb hev a d hp True h =
        trans (ps-hit L vb (pushM τ) a (λ cr i → i) hev (SRDef.s-hbσ R) (push-hb pushB (ℕ.suc cp ℕ.* pPush P c) (PP.raAt c sE) (raOf E tv) (bytes τ) (SRDef.s-hbτ R)) (hitOf a h))
              (sym (pushMiss a (hitOf a h)))
      keyB τ ds R ff vb hev a d hp False h =
        trans (ps-miss′ L vb (pushM τ) a (λ cr i → i) hev (missOf a h))
              (push-pt pushB (ℕ.suc cp ℕ.* pPush P c) (PP.raAt c sE) (raOf E tv) (bytes τ) (bytes σ) a (SRDef.s-mem R a (outOf ff a hp h , d)))

      keyM : ∀ (τ : St) ds → SRk k (HT.fst r) (s0g g) (Dof g) ds σ τ → FrameFits (s0g g) (HT.fst r) → ∀ vb → EvM L vb
           → ∀ a → Dof g a ≡ False → callPartD k (s0g g) (t , c , xs) a ≡ False
           → PP.putSlots sE (hs L) vb (pushM τ) a ≡ pushM σ a
      keyM τ ds R ff vb hev a d hp = keyB τ ds R ff vb hev a d hp (slotAt so (t , c , xs) (cv a)) refl

    -- ---------------------------------------------------------------------------
    -- em1: the callee's entry memory

    pushG : ℕ → Conv → ℕ → St → ℕ → ℤ
    pushG tv c s ν = DB.if 0 ℕ.<ᵇ pPush P c then storeAt cp (ℕ.suc cp ℕ.* pPush P c) (PP.raAt c s) (raOf E tv) (bytes ν) else bytes ν

    ev-sl : ∀ σ (es : List Expr) {vs : List ℕ} → PP.evalR σ es ≡ just vs → SameLen es vs
    ev-sl2 : ∀ σ e (es : List Expr) {w : List ℕ}
           → Σ ℕ (λ v → Σ (List ℕ) (λ vs → (Meaning.eval (mach F σ) e ≡ just v) × ((PP.evalR σ es ≡ just vs) × (w ≡ v ∷ vs))))
           → SameLen (e ∷ es) w
    ev-sl2 σ e es (v , vs , _ , h , refl) = sl-cons (ev-sl σ es h)
    ev-sl σ []       refl = sl-nil
    ev-sl σ (e ∷ es) h    = ev-sl2 σ e es (ev-cons _ _ h)

    stkE : ∀ so t c xs (m : HM.Maybe Integer) → depthOf xs ≡ m → stkArgs sc so t c xs ≡ stkOf so t c m
    stkE so t c xs m hk = cong (HP.maybe [] (λ k′ → HP.map mkA (fiStk so t c k′))) hk

    -- the output's arguments: the input's, then slot arguments (of slot names)
    em-sig : ∀ s tv (sig : HM.Maybe (List Reg)) → sigAt (lcSigs cfg) tv ≡ sig → ∀ (ρ : Name → ℤ) (A B : List Reg) (V X : List ℕ) (μ ν : ℕ → ℤ) a
           → SameLen A V → SameLen B X → (∀ h → In h B → isSlot (regName h) ≡ True)
           → PP.putSlots s B X μ a ≡ ν a
           → PP.putSlots s (callRegs sig (A ++ B) (V ++ X)) (callVals sig ρ (A ++ B) (V ++ X)) μ a ≡ PP.putSlots s (callRegs sig A V) (callVals sig ρ A V) ν a
    em-sig s tv HM.Nothing es ρ A B V X μ ν a sa sb hsl h =
      trans (cong₂ (λ R W → PP.putSlots s R W μ a) (hl-app A B) (hl-app V X))
            (trans (ps-app PP.spW s A B V X μ a sa) (ps-pt PP.spW s A V _ ν a h))
    em-sig s tv (HM.Just ps) es ρ A B V X μ ν a sa sb hsl h =
      trans (ps-skip PP.spW s (params ps) (slotRegs (A ++ B) (V ++ X)) (HP.map (paramVal ρ (A ++ B) (V ++ X)) (params ps)) (slotVals (A ++ B) (V ++ X)) μ a
                     (λ p i → nslot-noff (regName p) (sigNS tv ps p es i)) (sl-map _ (params ps)))
        (trans (cong₂ (λ R W → PP.putSlots s R W μ a) (slotRegs-app A V B X sa) (slotVals-app A V B X sa))
          (trans (cong₂ (λ R W → PP.putSlots s (slotRegs A V ++ R) (slotVals A V ++ W) μ a) (sr-all B X sb hsl) (sv-all B X sb hsl))
            (trans (cong₂ (λ R W → PP.putSlots s R W μ a) (hl-app (slotRegs A V) B) (hl-app (slotVals A V) X))
              (trans (ps-app PP.spW s (slotRegs A V) B (slotVals A V) X μ a (slot-len A V sa))
                (trans (ps-pt PP.spW s (slotRegs A V) (slotVals A V) _ ν a h)
                  (sym (ps-skip PP.spW s (params ps) (slotRegs A V) (HP.map (paramVal ρ A V) (params ps)) (slotVals A V) ν a
                                (λ p i → nslot-noff (regName p) (sigNS tv ps p es i)) (sl-map _ (params ps)))))))))

    module Em (k : ℕ) (r : C1) (e : case1 k ≡ HM.Just r) (g : G) (t : Expr) (c : Conv) (xs : List Arg) (tv : ℕ) (σ τ : St) (ve ve′ : List ℕ)
              (stc : StatC k (t , c , xs)) (ff : FrameFits (s0g g) (HT.fst r)) (sa : SlotAcc r (s0g g) (t , c , xs) σ)
              (ds : List String) (R : SRk k (HT.fst r) (s0g g) (Dof g) ds σ τ)
              (h1 : PP.evalR σ (HP.map argVal xs) ≡ just ve)
              (h2 : PP.evalR σ (HP.map argVal (xs ++ stkArgs sc (HT.fst (HT.snd r)) t c xs)) ≡ just ve′) where

      so : FrameIO
      so = HT.fst (HT.snd r)

      sE : ℕ
      sE = PP.entrySp σ (callGs cfg tv xs ve) (callGv cfg (regs σ) tv xs ve) c

      LHS : List Arg → List ℕ → ℕ → ℤ
      LHS S v′ a = PP.putSlots sE (callGs cfg tv (xs ++ S) v′) (callGv cfg (regs σ) tv (xs ++ S) v′) (pushG tv c sE τ) a

      RHS : ℕ → ℤ
      RHS a = PP.putSlots sE (callGs cfg tv xs ve) (callGv cfg (regs σ) tv xs ve) (pushG tv c sE σ) a

      emS : ∀ (S : List Arg) vb a → stkArgs sc so t c xs ≡ S → ve′ ≡ ve ++ vb → SameLen (HP.map argVal xs) ve
          → SameLen (HP.map argReg S) vb → (∀ h → In h (HP.map argReg S) → isSlot (regName h) ≡ True)
          → PP.putSlots sE (HP.map argReg S) vb (pushG tv c sE τ) a ≡ pushG tv c sE σ a
          → LHS (stkArgs sc so t c xs) ve′ a ≡ RHS a
      emS S vb a hS hv slx sls hsl hk =
        subst₂ (λ S′ v′ → LHS S′ v′ a ≡ RHS a) (sym hS) (sym hv)
          (subst (λ G′ → PP.putSlots sE (callRegs (sigAt (lcSigs cfg) tv) G′ (ve ++ vb)) (callVals (sigAt (lcSigs cfg) tv) (regs σ) G′ (ve ++ vb)) (pushG tv c sE τ) a ≡ RHS a)
                 (sym (map-app argReg xs S))
                 (em-sig sE tv (sigAt (lcSigs cfg) tv) refl (regs σ) (HP.map argReg xs) (HP.map argReg S) ve vb (pushG tv c sE τ) (pushG tv c sE σ) a
                         (sl-av xs slx) sls hsl hk))

      h2S : ∀ S → stkArgs sc so t c xs ≡ S → PP.evalR σ (HP.map argVal xs ++ HP.map argVal S) ≡ just ve′
      h2S S hS = subst (λ z → PP.evalR σ z ≡ just ve′) (trans (cong (λ S′ → HP.map argVal (xs ++ S′)) hS) (map-app argVal xs S)) h2

      emJ2 : ∀ kd (hk : depthOf xs ≡ HM.Just kd) a → Dof g a ≡ False → callPartD k (s0g g) (t , c , xs) a ≡ False
           → Σ (List ℕ) (λ vb → (ve′ ≡ ve ++ vb) × ((PP.evalR σ (HP.map argVal (HP.map mkA (fiStk so t c kd))) ≡ just vb) × SameLen (HP.map argVal xs) ve))
           → LHS (stkArgs sc so t c xs) ve′ a ≡ RHS a
      emJ2 kd hk a d hp (vb , q , hev , slx) =
        emS (HP.map mkA (fiStk so t c kd)) vb a (stkE so t c xs (HM.Just kd) hk) q slx
            (sl-av (HP.map mkA (fiStk so t c kd)) (ev-sl σ _ hev))
            (λ h i → noff-slot (regName h) _ (proj₂ (nk-of so t c kd (cso-of k r e t c xs kd hk stc) h i)))
            (Call.keyM k r e g t c xs tv σ kd hk ve h1 stc sa τ ds R ff vb hev a d hp)

      emN2 : depthOf xs ≡ HM.Nothing → ∀ a → Dof g a ≡ False → callPartD k (s0g g) (t , c , xs) a ≡ False
           → Σ (List ℕ) (λ vb → (ve′ ≡ ve ++ vb) × ((PP.evalR σ [] ≡ just vb) × SameLen (HP.map argVal xs) ve))
           → LHS (stkArgs sc so t c xs) ve′ a ≡ RHS a
      emN2 hk a d hp (vb , q , refl , slx) =
        emS [] [] a (stkE so t c xs HM.Nothing hk) q slx sl-nil (λ h ())
            (push-pt (0 ℕ.<ᵇ pPush P c) (ℕ.suc cp ℕ.* pPush P c) (PP.raAt c sE) (raOf E tv) (bytes τ) (bytes σ) a
                     (SRDef.s-mem R a (outG k r g (t , c , xs) a e ff hp (cong (HM.maybe False (λ k′ → any (inSlot (+ a ℤ.- + s0g g)) (fiStk so t c k′ ++ fiGot so t c k′))) hk) , d)))

      emM : ∀ (m : HM.Maybe Integer) → depthOf xs ≡ m → ∀ a → Dof g a ≡ False → callPartD k (s0g g) (t , c , xs) a ≡ False
          → LHS (stkArgs sc so t c xs) ve′ a ≡ RHS a
      emM (HM.Just kd) hk a d hp =
        emJ2 kd hk a d hp (ev-app σ (HP.map argVal xs) (HP.map argVal (HP.map mkA (fiStk so t c kd))) (h2S _ (stkE so t c xs (HM.Just kd) hk)) h1)
      emM HM.Nothing hk a d hp =
        emN2 hk a d hp (ev-app σ (HP.map argVal xs) [] (h2S [] (stkE so t c xs HM.Nothing hk)) h1)

    em2 : ∀ {k r g t c′ xs tv c σ args avs τ args′ avs′} → case1 k ≡ HM.Just r
        → CallAt (HM.Just r) k g (t , c′ , xs) tv c σ args avs τ args′ avs′
        → ∀ a → Dof g a ≡ False → callPartD k (s0g g) (t , c′ , xs) a ≡ False
        → PP.putSlots (PP.entrySp σ args avs c) args′ avs′ (pushG tv c (PP.entrySp σ args avs c) τ) a ≡ PP.enterMem tv σ args avs c a
    em2 {k} {r} {g} {t} {c′} {xs} {tv} {c} {σ} {args} {avs} {τ} {args′} {avs′} e (stc , refl , (ff , sa , _) , (ds , R) , ve , ve′ , h1 , h2 , refl , refl , refl , refl) a d hp =
      Em.emM k r e g t c xs tv σ τ ve ve′ stc ff sa ds R h1 h2 (depthOf xs) refl a d hp

    em1 : ∀ {k r g t c′ xs tv c σ args avs τ args′ avs′} → case1 k ≡ HM.Just r
        → CallAt (HM.Just r) k g (t , c′ , xs) tv c σ args avs τ args′ avs′
        → ∀ a → Dof (enterG k g (t , c′ , xs) tv σ args avs c) a ≡ False → PQ.enterMem tv τ args′ avs′ c a ≡ PP.enterMem tv σ args avs c a
    em1 {k} {r} {g} {t} {c′} {xs} {tv} {c} {σ} {args} {avs} {τ} {args′} {avs′} e C a d =
      trans (cong (λ s → PP.putSlots s args′ avs′ (pushG tv c s τ) a) (es1 {k} {r} {g} {t} {c′} {xs} {tv} {c} {σ} {args} {avs} {τ} {args′} {avs′} e C))
            (em2 {k} {r} {g} {t} {c′} {xs} {tv} {c} {σ} {args} {avs} {τ} {args′} {avs′} e C a (or-lF (Dof g a) _ d) (or-rF (Dof g a) _ d))

    -- ---------------------------------------------------------------------------
    -- What an external callee is given: the same

    ra-sig : ∀ tv (sig : HM.Maybe (List Reg)) → sigAt (lcSigs cfg) tv ≡ sig → ∀ (ρ : Name → ℤ) (A B : List Reg) (V X : List ℕ)
           → SameLen A V → SameLen B X → (∀ h → In h B → isSlot (regName h) ≡ True)
           → realArgs (callRegs sig (A ++ B) (V ++ X)) (callVals sig ρ (A ++ B) (V ++ X)) ≡ realArgs (callRegs sig A V) (callVals sig ρ A V)
    ra-sig tv HM.Nothing es ρ A B V X sa sb hsl =
      trans (ra-app A V B X sa) (trans (cong (realArgs A V L.++_) (ra-slot B X hsl)) (LProps.++-identityʳ (realArgs A V)))
    ra-sig tv (HM.Just ps) es ρ A B V X sa sb hsl =
      trans (ra-appL (params ps) (HP.map (paramVal ρ (A ++ B) (V ++ X)) (params ps)) (slotRegs (A ++ B) (V ++ X)) (slotVals (A ++ B) (V ++ X)) (sl-map _ (params ps)))
        (trans (cong₂ (λ M Z → realArgs (params ps) M L.++ Z) (map-pv ρ A V B X sa hsl (params ps) (λ p i → sigNS tv ps p es i)) (ra-sr (A ++ B) (V ++ X)))
          (sym (trans (ra-appL (params ps) (HP.map (paramVal ρ A V) (params ps)) (slotRegs A V) (slotVals A V) (sl-map _ (params ps)))
                      (cong (λ Z → realArgs (params ps) (HP.map (paramVal ρ A V) (params ps)) L.++ Z) (ra-sr A V)))))

    module Ra (k : ℕ) (r : C1) (e : case1 k ≡ HM.Just r) (t : Expr) (c : Conv) (xs : List Arg) (tv : ℕ) (σ : St) (ve ve′ : List ℕ)
              (stc : StatC k (t , c , xs))
              (h1 : PP.evalR σ (HP.map argVal xs) ≡ just ve)
              (h2 : PP.evalR σ (HP.map argVal (xs ++ stkArgs sc (HT.fst (HT.snd r)) t c xs)) ≡ just ve′) where

      so : FrameIO
      so = HT.fst (HT.snd r)

      LHS : List Arg → List ℕ → List ℕ
      LHS S v′ = realArgs (callGs cfg tv (xs ++ S) v′) (callGv cfg (regs σ) tv (xs ++ S) v′)

      RHS : List ℕ
      RHS = realArgs (callGs cfg tv xs ve) (callGv cfg (regs σ) tv xs ve)

      raS : ∀ (S : List Arg) vb → stkArgs sc so t c xs ≡ S → ve′ ≡ ve ++ vb → SameLen (HP.map argVal xs) ve
          → SameLen (HP.map argReg S) vb → (∀ h → In h (HP.map argReg S) → isSlot (regName h) ≡ True)
          → LHS (stkArgs sc so t c xs) ve′ ≡ RHS
      raS S vb hS hv slx sls hsl =
        subst₂ (λ S′ v′ → LHS S′ v′ ≡ RHS) (sym hS) (sym hv)
          (subst (λ G′ → realArgs (callRegs (sigAt (lcSigs cfg) tv) G′ (ve ++ vb)) (callVals (sigAt (lcSigs cfg) tv) (regs σ) G′ (ve ++ vb)) ≡ RHS)
                 (sym (map-app argReg xs S))
                 (ra-sig tv (sigAt (lcSigs cfg) tv) refl (regs σ) (HP.map argReg xs) (HP.map argReg S) ve vb (sl-av xs slx) sls hsl))

      h2S : ∀ S → stkArgs sc so t c xs ≡ S → PP.evalR σ (HP.map argVal xs ++ HP.map argVal S) ≡ just ve′
      h2S S hS = subst (λ z → PP.evalR σ z ≡ just ve′) (trans (cong (λ S′ → HP.map argVal (xs ++ S′)) hS) (map-app argVal xs S)) h2

      raJ : ∀ kd (hk : depthOf xs ≡ HM.Just kd)
          → Σ (List ℕ) (λ vb → (ve′ ≡ ve ++ vb) × ((PP.evalR σ (HP.map argVal (HP.map mkA (fiStk so t c kd))) ≡ just vb) × SameLen (HP.map argVal xs) ve))
          → LHS (stkArgs sc so t c xs) ve′ ≡ RHS
      raJ kd hk (vb , q , hev , slx) =
        raS (HP.map mkA (fiStk so t c kd)) vb (stkE so t c xs (HM.Just kd) hk) q slx
            (sl-av (HP.map mkA (fiStk so t c kd)) (ev-sl σ _ hev))
            (λ h i → noff-slot (regName h) _ (proj₂ (nk-of so t c kd (cso-of k r e t c xs kd hk stc) h i)))

      raN : depthOf xs ≡ HM.Nothing
          → Σ (List ℕ) (λ vb → (ve′ ≡ ve ++ vb) × ((PP.evalR σ [] ≡ just vb) × SameLen (HP.map argVal xs) ve))
          → LHS (stkArgs sc so t c xs) ve′ ≡ RHS
      raN hk (vb , q , refl , slx) = raS [] [] (stkE so t c xs HM.Nothing hk) q slx sl-nil (λ h ())

      raM : ∀ (m : HM.Maybe Integer) → depthOf xs ≡ m → LHS (stkArgs sc so t c xs) ve′ ≡ RHS
      raM (HM.Just kd) hk = raJ kd hk (ev-app σ (HP.map argVal xs) (HP.map argVal (HP.map mkA (fiStk so t c kd))) (h2S _ (stkE so t c xs (HM.Just kd) hk)) h1)
      raM HM.Nothing   hk = raN hk (ev-app σ (HP.map argVal xs) [] (h2S [] (stkE so t c xs HM.Nothing hk)) h1)

    ra1 : ∀ {k r g t c′ xs tv c σ args avs τ args′ avs′} → case1 k ≡ HM.Just r
        → CallAt (HM.Just r) k g (t , c′ , xs) tv c σ args avs τ args′ avs′
        → realArgs args′ avs′ ≡ realArgs args avs
    ra1 {k} {r} {g} {t} {c′} {xs} {tv} {c} {σ} e (stc , refl , _ , _ , ve , ve′ , h1 , h2 , refl , refl , refl , refl) =
      Ra.raM k r e t c xs tv σ ve ve′ stc h1 h2 (depthOf xs) refl

