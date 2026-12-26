-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
--
-- (Not --safe: it reads Anamorph.Flow.Frame.Slots, which agda2hs compiles.)
--
-- framePass's step 3 linked (Link.agda): the entry from a caller of (1),
-- what Entry's Ent1 leaves to prove: the callee's entry stack pointer
-- (es1), its memory (em1), its registers (rg1, ai11).
module Anamorph.Flow.Frame.Slots.Link.Ent1 where

open import Haskell.Prelude using (Bool; True; False; _&&_; _||_; not; any; all; List; []; _∷_; _++_; Integer; String; iFoldableList)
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
open import Anamorph.Flow.Frame.Slots
open import Anamorph.Flow.Frame.Slots.Expr using (module SRDef)
open import Anamorph.Flow.Frame.Slots.Stale using (module StaleE)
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
open import Anamorph.Flow.Frame.Slots.Ints using (nB; &&-l; &&-r; all-in; bits-nB)
open import Anamorph.Flow.Frame.Slots.Region using (regionV; regB<)
open import Anamorph.Flow.Frame.Slots.Bytes using (byteN; sumB-lt)
open import Haskell.Prim using (magic)
open import Anamorph.Prim.Names.Laws using (eqS; neqS)
open import Anamorph.IR.Typing using (bits)
open import Data.Sum.Base using (_⊎_)
open import Anamorph.Flow.Sem.Params using (ParamOf; callRegs-in)
open import Anamorph.Prim.Names.Maps using (in-here; in-there)
open import Anamorph.Flow.Frame.Slots.Check using (nsp-of; gpos-of; uniq-of; module At)
open import Anamorph.Flow.Frame.Slots.Expr using (accIdx)
open import Anamorph.Flow.Frame.Slots.Run using (module RunAcc)
open import Anamorph.Flow.Frame.Slots.Stale using (module StaleP; module Keep; module StaleS)
open import Data.Empty using (⊥-elim)
import Data.Nat.Properties as NP
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (subst; sym; trans; cong; cong₂)
open import Anamorph.Flow.Sem.Prog using () renaming (depthOf to depthP)
open import Anamorph.Flow.Frame.Slots.Enter using (ps-pt; push-pt; ps-hb; push-hb)
open import Anamorph.Flow.Sem using (storeAt; st)
open import Anamorph.Flow.Frame.Slots.Sound using (rw-b; module SlotsSound)
open import Anamorph.IR.Eval using (module Meaning)
open import Anamorph.Flow.Sem using (mach; Event; Name)
open import Data.Maybe.Base using (_>>=_)
open import Anamorph.Flow.Frame.Slots.Expr using (module Syn)
open import Anamorph.Flow.Sem.LinkP using (module LinkP)

open import Anamorph.Flow.Frame.Slots.Link.Defs using (module SlotsDefs)
open import Agda.Builtin.String using (primStringToList)

open import Anamorph.Flow.Frame.Slots.Link.Args using (NoSpL; depth-call; noff-nsp; nslot-nsp)
open import Anamorph.Flow.Sem using (callRegs; callVals)
open import Anamorph.Flow.Sem.Ret using (SameLen; sl-nil; sl-cons)
open import Anamorph.Flow.Sem.Prog using (s64)
open import Data.Maybe.Base using (Maybe; nothing)
open import Haskell.Prim using (magic)

module SlotsEnt1 (cfg : LiveCfg) (F : Floats) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env) (progP : List Func) (sc : SpCfg)
  -- Frame.hs's choice: the regions and lists of each function it puts
  -- in case 1 (the program's checks passed: callerSlotsOk)
  (frOf : Func → HM.Maybe (List Region HT.× FrameIO))
  -- every function closed (Program.hs: step 3 only where closedOk passes
  -- for all of them)
  (closed : ∀ tv f → lookupM (+ tv) (Prog.byEntry cfg F RFof P E progP) ≡ HM.Just f → closedOk (fEntry f) (fBlocks f) ≡ True)
  -- the program check's inputs (Program.hs: linkOk of each function of
  -- (1)): the convention's push, the functions a call through a pointer
  -- may reach, each one's own slots, and which are of (2)
  (push : Conv → Integer) (pointed : List Integer) (own : Integer → List (Integer HT.× W)) (isC2 : Integer → Bool) where

  open SlotsDefs cfg F RFof P E progP sc frOf closed push pointed own isC2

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

  nk-of : ∀ so t c k → callSlotsOk push True pointed own isC2 so t c k ≡ True → ∀ x
        → In x (HP.map argReg (HP.map mkA (fiStk so t c k)))
        → Σ Integer (λ o → nameOff (regName x) ≡ HM.Just o)
  nk-of so t c k h x i =
    subst (λ y → Σ Integer (λ o → nameOff (regName y) ≡ HM.Just o)) (sym (proj₂ (proj₂ (in-stk x (fiStk so t c k) mkA (λ cr → refl) i))))
          (mb-justI (nameOff (regName (HT.snd (proj₁ (in-stk x (fiStk so t c k) mkA (λ cr → refl) i))))) _
                   (all-in (slotName1 push True k c) (fiStk so t c k ++ fiGot so t c k)
                           (&&-l (all (slotName1 push True k c) (fiStk so t c k ++ fiGot so t c k)) _ h)
                           (in-app-l (fiStk so t c k) (fiGot so t c k) (proj₁ (proj₂ (in-stk x (fiStk so t c k) mkA (λ cr → refl) i))))))

  nosp-k : ∀ so t c k → callSlotsOk push True pointed own isC2 so t c k ≡ True
         → NoSpL (HP.map argReg (HP.map mkA (fiStk so t c k)))
  nosp-k so t c k h x i =
    noff-nsp (regName x) (proj₁ (nk-of so t c k h x i)) (proj₂ (nk-of so t c k h x i))

  stkOf : FrameIO → Expr → Conv → HM.Maybe Integer → List Arg
  stkOf so t c m = HP.maybe [] (λ k → HP.map mkA (fiStk so t c k)) m

  nosp-m : ∀ so t c (m : HM.Maybe Integer) → HP.maybe True (callSlotsOk push True pointed own isC2 so t c) m ≡ True
         → NoSpL (HP.map argReg (stkOf so t c m))
  nosp-m so t c HM.Nothing  h x ()
  nosp-m so t c (HM.Just k) h = nosp-k so t c k h

  nosp-stk : ∀ so t c xs → HP.maybe True (callSlotsOk push True pointed own isC2 so t c) (depthOf xs) ≡ True
           → NoSpL (HP.map argReg (stkArgs sc so t c xs))
  nosp-stk so t c xs h = nosp-m so t c (depthOf xs) h

  module Prem
    (pfresh : ∀ tv r → case1 tv ≡ HM.Just r → ∀ g → In g (HT.fst r) → ProtoNm (rgName g) → ⊥)
    (spNS : isSlot (regName (pSp P)) ≡ False)
    (sigNS : ∀ t ps p → sigAt (lcSigs cfg) t ≡ HM.Just ps → In p (params ps) → isSlot (regName p) ≡ False) where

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
    es1 {k} {r} {g} {t} {c′} {xs} {tv} {c} {σ} {args} {avs} {τ} {args′} {avs′} e (stc , refl , (ds , R) , ve , ve′ , h1 , h2 , ea , eav , ea′ , eav′) =
      es-gen {σ} {τ} args avs args′ avs′ c
        (SRDef.s-regs R (regName (pSp P)) (λ g gi q → pfresh k r e g gi (inj₁ (sym q))) spNS)
        (SRDef.s-regs R sp0Name (λ g gi q → nsp-of (fBlocks (proj₁ (c1-rok k r e))) (HT.fst r) g (proj₂ (proj₂ (c1-rok k r e))) gi (sym q)) refl)
        (trans (cong₂ depthP ea′ eav′)
               (trans (dep1 tv xs (stkArgs sc (HT.fst (HT.snd r)) t c xs) σ ve ve′ h1 h2
                            (nosp-stk (HT.fst (HT.snd r)) t c xs
                                      (proj₂ (subst (λ m → HM.maybe ⊤ (λ r′ → (noStkArgs xs ≡ True)
                                                        × (HP.maybe True (callSlotsOk push True pointed own isC2 (HT.fst (HT.snd r′)) t c′) (depthOf xs) ≡ True)) m)
                                                    e (proj₂ stc)))))
                      (sym (cong₂ depthP ea eav))))
