-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
--
-- (Not --safe: it reads Anamorph.Flow.Frame.Slots, which agda2hs compiles.)
--
-- framePass's step 3 linked (Link.agda): a call outside the program
-- (extR). The output's state after it: the call's clobbered registers
-- written over the output caller's, and memory the callee's above the
-- call's base (its memory of bytes: Env's ext-bytes), the input's below.
-- (cp: the memory cell's bits less one, Flow.Sem's Floats' cellP)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕC
import Data.Integer.Base as ℤC
open import Data.Bool.Base using (Bool)

module Anamorph.Flow.Frame.Slots.Link.Ext (cp : ℕ) (dn : Bool) where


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
open import Anamorph.Flow.Frame.Slots.Ints cp dn using (nB; &&-l; &&-r; all-in; bits-nB)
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
open import Anamorph.Flow.Sem using (mach; Event; ECall; Name)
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
open import Anamorph.Flow.Frame.Slots.Link.Disj cp dn using (inS-bounds; inS-back; out-of; any-in; any-intro; le-T; lt-T; tf; null-nil; app-nil; and-T2; and-TT; isJ-F; ra-none; d-of; d-pos; d-lim; od-eq; o-eq; eP-lim; disj; bits≤64; nB≤64)
open import Anamorph.Flow.Frame.Slots.Ints cp dn using (le-ok; lt-ok; bytes-nat; sub-nat)
open import Anamorph.Flow.Frame.Slots.Enter cp dn using (push-miss)
open import Anamorph.Flow.Frame.Slots.Sound cp dn using (module SRDef)
open import Data.Nat.DivMod using (m*n/n≡m)
open import Anamorph.Flow.Frame.Slots.Link.Args cp using (sr-all; sv-all; hl-app; slotRegs-app; slotVals-app; slot-len; noff-slot; nslot-noff; or-lF; or-rF)
open import Anamorph.Flow.Frame.Slots.Enter cp dn using (ps-app; ps-skip)
open import Anamorph.Flow.Sem using (slotRegs; slotVals)

open import Anamorph.Flow.Sem using (st)
-- (dup import of Anamorph.Flow.Frame.Slots.Enter removed)
open import Anamorph.Flow.Frame.Slots.Link.Disj cp dn using (T→≡; out-in-F; ra-nothing; in-in-T; ra-just; any-none; any-F-all; not-F; inSlot-F; off-j; and-Fl)
open import Anamorph.Flow.Frame.Slots.Link.Ent1 cp dn using (module SlotsEnt1)
open import Anamorph.Flow.Frame.Slots.Link.Args cp using (or-T)
-- (dup import of Anamorph.Flow.Frame.Slots.Enter removed)
open import Anamorph.Flow.Frame.Slots.Ints cp dn using (apart-ok)
open import Anamorph.Flow.Frame.Slots.Region cp using (sumB-cong)
open import Anamorph.Prim.Names.Laws using (eqS-refl)
open import Data.Sum.Base using (inj₁; inj₂)
import Data.Integer.Properties as ℤP
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using (subst; sym; trans; cong; cong₂)

module SlotsExt (cfg : LiveCfg) (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (pd : pDown P ≡ dn) (E : Env cp) (progP : List Func) (sc : SpCfg)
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

  module QW = ProgWrites cfg F RFof P E progQ

  -- ---------------------------------------------------------------------------
  -- At or above the call's base, as a Boolean

  ab-d : ∀ (d : Bool) fl a → (DB.if d then fl ℕ.≤ a else a ℕ.< fl) → (DB.if d then fl ℕ.≤ᵇ a else a ℕ.<ᵇ fl) ≡ True
  ab-d True  fl a h = T→≡ _ (NP.≤⇒≤ᵇ h)
  ab-d False fl a h = T→≡ _ (NP.<⇒<ᵇ h)

  ab-T : ∀ b a → PP.Above b a → aboveB b a ≡ True
  ab-T b a h = ab-d (pDown P) (mod2 PP.spW b) a h

  ab-b : ∀ (d : Bool) fl a → (DB.if d then fl ℕ.≤ᵇ a else a ℕ.<ᵇ fl) ≡ True → (DB.if d then fl ℕ.≤ a else a ℕ.< fl)
  ab-b True  fl a h = NP.≤ᵇ⇒≤ fl a (subst DB.T (sym h) tt)
  ab-b False fl a h = NP.<ᵇ⇒< a fl (subst DB.T (sym h) tt)

  ab-back : ∀ b a → aboveB b a ≡ True → PP.Above b a
  ab-back b a h = ab-b (pDown P) (mod2 PP.spW b) a h

  if-hb : ∀ (b : Bool) (x y : ℤ) → x ≡ + mod2 (ℕ.suc cp) x → y ≡ + mod2 (ℕ.suc cp) y → (DB.if b then x else y) ≡ + mod2 (ℕ.suc cp) (DB.if b then x else y)
  if-hb True  x y hx hy = hx
  if-hb False x y hx hy = hy

  -- ---------------------------------------------------------------------------
  -- The output's state after an external call, from memories alike off D′

  module ExtD (selfPart : SelfPart cfg) (k : ℕ) (c : Conv) (tv : ℕ) (args : List Reg) (avs : List ℕ) (args′ : List Reg) (avs′ : List ℕ)
              (σ τ σ′ : St) (D′ : ℕ → Bool)
              (hr : realArgs args′ avs′ ≡ realArgs args avs)
              (hs : PQ.entrySp τ args′ avs′ c ≡ PP.entrySp σ args avs c)
              (hb : mod2 PP.spW (PQ.callerBase τ args′ avs′) ≡ mod2 PP.spW (PP.callerBase σ args avs))
              (hm : ∀ a → D′ a ≡ False → PQ.enterMem tv τ args′ avs′ c a ≡ PP.enterMem tv σ args avs c a)
              (ep3 : ∀ μ → (∀ y → D′ y ≡ False → μ y ≡ PP.enterMem tv σ args avs c y)
                     → (HT.fst (ext E tv (realArgs args avs) (PP.entrySp σ args avs c) μ) ≡ HT.fst (ext E tv (realArgs args avs) (PP.entrySp σ args avs c) (PP.enterMem tv σ args avs c)))
                     × (∀ y → D′ y ≡ False → HT.snd (ext E tv (realArgs args avs) (PP.entrySp σ args avs c) μ) y ≡ HT.snd (ext E tv (realArgs args avs) (PP.entrySp σ args avs c) (PP.enterMem tv σ args avs c)) y))
              (okτ : PP.OkAt k (regs τ)) (hbτ : PP.HoldsBytes τ)
              (XL : PP.ExtLeave k c (ext E tv (realArgs args avs) (PP.entrySp σ args avs c) (PP.enterMem tv σ args avs c)) (PP.callerBase σ args avs) σ σ′) where

    eP eQ : List (Reg HT.× ℕ) HT.× (ℕ → ℤ)
    eP = ext E tv (realArgs args avs) (PP.entrySp σ args avs c) (PP.enterMem tv σ args avs c)
    eQ = ext E tv (realArgs args′ avs′) (PQ.entrySp τ args′ avs′ c) (PQ.enterMem tv τ args′ avs′ c)

    eQ′ : eQ ≡ ext E tv (realArgs args avs) (PP.entrySp σ args avs c) (PQ.enterMem tv τ args′ avs′ c)
    eQ′ = cong₂ (λ xs s → ext E tv xs s (PQ.enterMem tv τ args′ avs′ c)) hr hs

    fstQ : HT.fst eQ ≡ HT.fst eP
    fstQ = trans (cong HT.fst eQ′) (proj₁ (ep3 (PQ.enterMem tv τ args′ avs′ c) hm))

    sndQ : ∀ y → D′ y ≡ False → HT.snd eQ y ≡ HT.snd eP y
    sndQ y d = trans (cong (λ e′ → HT.snd e′ y) eQ′) (proj₂ (ep3 (PQ.enterMem tv τ args′ avs′ c) hm) y d)

    R : PP.CallRegs k c σ σ′
    R = proj₁ (proj₂ (proj₂ (proj₂ XL)))

    bQ : ℤ
    bQ = PQ.callerBase τ args′ avs′

    μ′ : ℕ → ℤ
    μ′ a = DB.if aboveB bQ a then HT.snd eQ a else bytes σ′ a

    τ′ : St
    τ′ = st (PQ.clobWrites k c (proj₁ R) (regs τ)) μ′

    module SM = QW.Same selfPart {k} {c} {σ} {σ′} R τ

    sets-b : ∀ r v (b : Bool) → PP.clobB c (regName r) ≡ b → (DB.if b then PP.ReadsAs r v σ′ else ⊤) → (DB.if b then PQ.ReadsAs r v τ′ else ⊤)
    sets-b r v True  e q = trans (cong (mod2 (bits (regW r))) (sym (SM.same-clob (regName r) e))) q
    sets-b r v False e q = tt

    sets : ∀ xs → PP.SetsIn c xs σ′ → PQ.SetsIn c xs τ′
    sets []                  h       = tt
    sets ((r HT., v) ∷ rest) (h , t) = sets-b r v (PP.clobB c (regName r)) refl h , sets rest t

    emQ-hb : ∀ a → PQ.enterMem tv τ args′ avs′ c a ≡ + mod2 (ℕ.suc cp) (PQ.enterMem tv τ args′ avs′ c a)
    emQ-hb = ps-hb PP.spW (PQ.entrySp τ args′ avs′ c) args′ avs′ _
               (push-hb (0 ℕ.<ᵇ pPush P c) (ℕ.suc cp ℕ.* pPush P c) (PQ.raAt c (PQ.entrySp τ args′ avs′ c)) (raOf E tv) (bytes τ) hbτ)

    leaveQ : PQ.ExtLeave k c eQ bQ τ τ′
    leaveQ =
      (λ a h → cong (λ b → DB.if b then HT.snd eQ a else bytes σ′ a) (ab-T bQ a h)) ,
      QW.after-ok k c (proj₁ R) τ σ′ okτ ,
      subst (λ xs → PQ.SetsIn c xs τ′) (sym fstQ) (sets (HT.fst eP) (proj₁ (proj₂ (proj₂ XL)))) ,
      (proj₁ R , λ n → refl) ,
      SM.same-modes (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ XL))))) ,
      (λ a → if-hb (aboveB bQ a) (HT.snd eQ a) (bytes σ′ a) (ext-bytes E tv (realArgs args′ avs′) (PQ.entrySp τ args′ avs′ c) _ emQ-hb a)
                   (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ XL)))) a))

    -- memory alike off D′
    memB : ∀ a → D′ a ≡ False → (b : Bool) → aboveB bQ a ≡ b → (DB.if b then HT.snd eQ a else bytes σ′ a) ≡ bytes σ′ a
    memB a d True  q = trans (sndQ a d) (sym (proj₁ XL a (ab-back (PP.callerBase σ args avs) a (trans (cong (λ z → aboveN z a) (sym hb)) q))))
    memB a d False q = refl

    memD : ∀ a → D′ a ≡ False → bytes τ′ a ≡ bytes σ′ a
    memD a d = memB a d (aboveB bQ a) refl

    regsD : ∀ n → PP.clobB c n ≡ True ⊎ regs σ n ≡ regs τ n → regs σ′ n ≡ regs τ′ n
    regsD = SM.same-or

    keepQ : ∀ n → PP.touchB c n ≡ False → regs τ′ n ≡ regs τ n
    keepQ n h = QW.after-keep k c (proj₁ R) τ σ′ n h

    out : Σ St (λ τ″ → PQ.ExtLeave k c eQ bQ τ τ″ × ((∀ a → D′ a ≡ False → bytes τ″ a ≡ bytes σ′ a)
                     × ((∀ n → PP.clobB c n ≡ True ⊎ regs σ n ≡ regs τ n → regs σ′ n ≡ regs τ″ n) × (∀ n → PP.touchB c n ≡ False → regs τ″ n ≡ regs τ n))))
    out = τ′ , leaveQ , memD , regsD , keepQ

  -- ---------------------------------------------------------------------------
  -- Lists: elem over an append, of a filter

  or-assoc : ∀ (a b c : Bool) → (a || (b || c)) ≡ ((a || b) || c)
  or-assoc True  b c = refl
  or-assoc False b c = refl

  elem-app : ∀ (n : String) (xs ys : List String) → HP.elem n (xs ++ ys) ≡ (HP.elem n xs || HP.elem n ys)
  elem-app n []       ys = refl
  elem-app n (x ∷ xs) ys = trans (cong ((n HP.== x) ||_) (elem-app n xs ys)) (or-assoc (n HP.== x) (HP.elem n xs) (HP.elem n ys))

  or-Fl : ∀ (a b : Bool) → (a || b) ≡ False → a ≡ False
  or-Fl False b _ = refl

  ef-b : ∀ (p : Region → Bool) gr h hs (b : Bool) → p h ≡ b → In gr (h ∷ hs) → p gr ≡ True
       → (In gr hs → HP.elem (rgName gr) (HP.map rgName (HP.filter p hs)) ≡ True)
       → HP.elem (rgName gr) (HP.map rgName (if b then h ∷ HP.filter p hs else HP.filter p hs)) ≡ True
  ef-b p gr h hs True  e in-here      t ih = cong (_|| HP.elem (rgName gr) (HP.map rgName (HP.filter p hs))) (eqS-refl (rgName gr))
  ef-b p gr h hs True  e (in-there i) t ih = trans (cong ((rgName gr HP.== rgName h) ||_) (ih i)) (or-T (rgName gr HP.== rgName h))
  ef-b p gr h hs False e in-here      t ih = ⊥-elim (tf (trans (sym t) e))
  ef-b p gr h hs False e (in-there i) t ih = ih i

  elem-filter : ∀ (p : Region → Bool) gr (gs : List Region) → In gr gs → p gr ≡ True → HP.elem (rgName gr) (HP.map rgName (HP.filter p gs)) ≡ True
  elem-filter p gr (h ∷ hs) i t = ef-b p gr h hs (p h) refl i t (λ i′ → elem-filter p gr hs i′ t)

  elem-filter-F : ∀ (p : Region → Bool) gr (gs : List Region) → In gr gs → HP.elem (rgName gr) (HP.map rgName (HP.filter p gs)) ≡ False
                → (b : Bool) → p gr ≡ b → p gr ≡ False
  elem-filter-F p gr gs i h True  e = ⊥-elim (tf (trans (sym (elem-filter p gr gs i e)) h))
  elem-filter-F p gr gs i h False e = e

  -- ---------------------------------------------------------------------------
  -- extR

  module ExtR (selfPart : SelfPart cfg)
    (ovR    : ∀ tv r → case1 tv ≡ HM.Just r → ∀ g x → In g (HT.fst r) → (regName x ≡ rgName g → ⊥) → rgName g ∉N lcOverlaps cfg (regName x))
    -- (the regions' names none of a call's clobbered registers)
    (clobNV : ∀ tv r → case1 tv ≡ HM.Just r → ∀ g → In g (HT.fst r) → ∀ c m → In m (lcClobbers cfg c) → m ≡ rgName g → ⊥)
    (pfresh : ∀ tv r → case1 tv ≡ HM.Just r → ∀ g → In g (HT.fst r) → ProtoNm (rgName g) → ⊥)
    (spNS   : isSlot (regName (pSp P)) ≡ False)
    (sigNS  : ∀ t ps p → sigAt (lcSigs cfg) t ≡ HM.Just ps → In p (params ps) → isSlot (regName p) ≡ False)
    (scW    : regW (scSp sc) ≡ regW (pSp P))
    (pushP  : ∀ c → push c ≡ + pPush P c)
    (spW21  : 21 ℕ.≤ PP.spW) where

    module E1 = SlotsEnt1 cfg F RFof P pd E progP sc frOf closed push pointed own isC2
    open E1.Prem pfresh spNS sigNS scW pushP spW21 using (es1; cb1; em1; ra1; es-gen; cb-gen; pushG; module Call)

    ao-F : ∀ n (ms : List Name) → (∀ m → In m ms → n ∉N lcOverlaps cfg m) → PP.anyOv n ms ≡ False
    ao-F n []       h = refl
    ao-F n (m ∷ ms) h = trans (cong (_|| PP.anyOv n ms) (h m in-here)) (ao-F n ms (λ q i → h q (in-there i)))

    tch-F : ∀ k r → case1 k ≡ HM.Just r → ∀ g → In g (HT.fst r) → ∀ c → PP.touchB c (rgName g) ≡ False
    tch-F k r e g i c = ao-F (rgName g) (lcClobbers cfg c) (λ m mi → ovR k r e g (MkReg m W64) i (λ q → clobNV k r e g i c m mi q))

    em-pt′ : ∀ tv args avs c σ τ a → PQ.entrySp τ args avs c ≡ PP.entrySp σ args avs c → bytes τ a ≡ bytes σ a
           → PQ.enterMem tv τ args avs c a ≡ PP.enterMem tv σ args avs c a
    em-pt′ tv args avs c σ τ a e h =
      trans (cong (λ s′ → PP.putSlots s′ args avs (pushG tv c s′ τ) a) e)
            (ps-pt PP.spW (PP.entrySp σ args avs c) args avs _ _ a (push-pt (0 ℕ.<ᵇ pPush P c) (ℕ.suc cp ℕ.* pPush P c) (PP.raAt c (PP.entrySp σ args avs c)) (raOf E tv) (bytes τ) (bytes σ) a h))

    -- a caller of (2)
    module EN (k : ℕ) (e0 : case1 k ≡ HM.Nothing) (g : G) (x : Site) (tv : ℕ) (args : List Reg) (avs : List ℕ) (c : Conv) (σ τ σ′ : St) (ev : List Event)
              (A : Alike k (Dof g) σ τ)
              (XL : PP.ExtLeave k c (ext E tv (realArgs args avs) (PP.entrySp σ args avs c) (PP.enterMem tv σ args avs c)) (PP.callerBase σ args avs) σ σ′)
              (EP : ExtP k g x tv args avs c σ) where

      hs : PQ.entrySp τ args avs c ≡ PP.entrySp σ args avs c
      hs = es-gen {σ} {τ} args avs args avs c (StaleE.a-regs A (regName (pSp P)) spNS) (StaleE.a-regs A sp0Name refl) refl

      cb : PQ.callerBase τ args avs ≡ PP.callerBase σ args avs
      cb = cb-gen {σ} {τ} args avs args avs (StaleE.a-regs A (regName (pSp P)) spNS) (StaleE.a-regs A sp0Name refl) refl

      D′F : ∀ a → Dof g a ≡ False → Dof (enterG k g x tv σ args avs c) a ≡ False
      D′F a d = cong₂ _||_ d (cong (HM.maybe False (λ r → regPartD (HT.fst r) (HT.fst (HT.snd r)) (s0g g) x a)) e0)

      O = ExtD.out selfPart k c tv args avs args avs σ τ σ′ (Dof (enterG k g x tv σ args avs c)) refl hs (cong (mod2 PP.spW) cb)
            (λ a d → em-pt′ tv args avs c σ τ a hs (StaleE.a-mem A a (or-lF (Dof g a) _ d)))
            (proj₂ (proj₂ EP)) (StaleE.a-okτ A) (StaleE.a-hbτ A) XL

      after : Alike k (Dof g) σ′ (proj₁ O)
      after = StaleE.alike (λ n ns → sym (proj₁ (proj₂ (proj₂ (proj₂ O))) n (inj₂ (sym (StaleE.a-regs A n ns)))))
                           (λ a d → proj₁ (proj₂ (proj₂ O)) a (D′F a d))
                           (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ XL)))))
                           (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₁ (proj₂ O)))))))
                           (proj₁ (proj₂ XL)) (proj₁ (proj₂ (proj₁ (proj₂ O))))

    -- a caller of (1)
    -- a caller of (1): what its call gives (of the call only)
    module EJC (k : ℕ) (r : C1) (e : case1 k ≡ HM.Just r) (g : G) (t : Expr) (c′ : Conv) (xs : List Arg) (tv : ℕ) (c : Conv) (σ : St)
               (args : List Reg) (avs : List ℕ) (τ : St) (args′ : List Reg) (avs′ : List ℕ)
               (C : CallAt (HM.Just r) k g (t , c′ , xs) tv c σ args avs τ args′ avs′) where

      gs : List Region
      gs = HT.fst r

      so : FrameIO
      so = HT.fst (HT.snd r)

      s0 : ℕ
      s0 = s0g g

      x : Site
      x = t , c′ , xs

      ff : FrameFits s0 gs
      ff = proj₁ (proj₁ (proj₂ (proj₂ C)))

      R0 : SRk k gs s0 (Dof g) (proj₁ (proj₁ (proj₂ (proj₂ (proj₂ C))))) σ τ
      R0 = proj₂ (proj₁ (proj₂ (proj₂ (proj₂ C))))

      cpE : ∀ y → callPartD k s0 x y ≡ regPartD gs so s0 x y
      cpE y = cong (HM.maybe False (λ r′ → regPartD (HT.fst r′) (HT.fst (HT.snd r′)) s0 x y)) e

      -- in no region: no part of the callee's stale set
      out-cp : ∀ y → (∀ gr → In gr gs → (y ℕ.< baseOf s0 gr) ⊎ (baseOf s0 gr ℕ.+ nB (rgW gr) ℕ.≤ y)) → callPartD k s0 x y ≡ False
      out-cp y o = trans (cpE y) (and-Fl _ (cong isJust (ra-nothing gs (+ y ℤ.- + s0) (+ 1) (λ gr i → out-in-F s0 (baseOf s0 gr) y gr (proj₁ ff gr i) (o gr i)))))

      -- a live region's byte: in none of the call's slots
      cvj : Region → ℕ → Integer
      cvj gr j = + (baseOf s0 gr ℕ.+ j) ℤ.- + s0

      lo-j : ∀ gr → In gr gs → ∀ j → rgOff gr ℤ.≤ cvj gr j
      lo-j gr i j = subst (rgOff gr ℤ.≤_) (sym (off-j s0 gr (baseOf s0 gr) j (proj₁ ff gr i)))
                          (subst (ℤ._≤ rgOff gr ℤ.+ + j) (ℤP.+-identityʳ (rgOff gr)) (ℤP.+-monoʳ-≤ (rgOff gr) (ℤ.+≤+ ℕ.z≤n)))

      hi-j : ∀ gr → In gr gs → ∀ j → j ℕ.< nB (rgW gr) → cvj gr j ℤ.< rgOff gr ℤ.+ + nB (rgW gr)
      hi-j gr i j lt = subst (ℤ._< rgOff gr ℤ.+ + nB (rgW gr)) (sym (off-j s0 gr (baseOf s0 gr) j (proj₁ ff gr i))) (ℤP.+-monoʳ-< (rgOff gr) (ℤ.+<+ lt))

      Pd : Integer → Region → Bool
      Pd k′ g′ = any (λ cr′ → not (apart (HT.fst cr′) (bytesOf (regW (HT.snd cr′))) g′)) (fiStk so t c′ k′) || calleeSide k′ g′

      srE : ∀ kd → depthOf xs ≡ HM.Just kd → slotRegions gs so t c′ xs ≡ HP.map rgName (HP.filter (Pd kd) gs)
      srE kd hk = cong (HP.maybe [] (λ k′ → HP.map rgName (HP.filter (Pd k′) gs))) hk

      anyF : ∀ gr → In gr gs → ∀ kd → depthOf xs ≡ HM.Just kd → HP.elem (rgName gr) (slotRegions gs so t c′ xs) ≡ False
           → any (λ cr′ → not (apart (HT.fst cr′) (bytesOf (regW (HT.snd cr′))) gr)) (fiStk so t c′ kd) ≡ False
      anyF gr i kd hk nd =
        or-Fl _ _ (elem-filter-F (Pd kd) gr gs i (subst (λ (m : List String) → HP.elem (rgName gr) m ≡ False) (srE kd hk) nd) (Pd kd gr) refl)

      apT : ∀ gr → In gr gs → ∀ kd → depthOf xs ≡ HM.Just kd → HP.elem (rgName gr) (slotRegions gs so t c′ xs) ≡ False
          → ∀ cr → In cr (fiStk so t c′ kd) → apart (HT.fst cr) (+ nB (regW (HT.snd cr))) gr ≡ True
      apT gr i kd hk nd cr ci =
        subst (λ z → apart (HT.fst cr) z gr ≡ True) (bytes-nat (regW (HT.snd cr)))
          (not-F _ (any-F-all (λ cr′ → not (apart (HT.fst cr′) (bytesOf (regW (HT.snd cr′))) gr)) (fiStk so t c′ kd) (anyF gr i kd hk nd) cr ci))

      inSF : ∀ gr → In gr gs → ∀ kd → depthOf xs ≡ HM.Just kd → HP.elem (rgName gr) (slotRegions gs so t c′ xs) ≡ False
           → ∀ j → j ℕ.< nB (rgW gr) → ∀ cr → In cr (fiStk so t c′ kd) → inSlot (cvj gr j) cr ≡ False
      inSF gr i kd hk nd j lt cr ci =
        subst (λ z → (leI (HT.fst cr) (cvj gr j) && ltI (cvj gr j) (HT.fst cr ℤ.+ z)) ≡ False) (sym (bytes-nat (regW (HT.snd cr))))
          (inSlot-F (cvj gr j) (HT.fst cr) (nB (regW (HT.snd cr))) gr (lo-j gr i j) (hi-j gr i j lt)
                    (apart-ok (HT.fst cr) (nB (regW (HT.snd cr))) gr (apT gr i kd hk nd cr ci)))

      slJ : ∀ gr → In gr gs → ∀ kd (hk : depthOf xs ≡ HM.Just kd)
          → HP.elem (rgName gr) (slotRegions gs so t c′ xs) ≡ False → ∀ j → j ℕ.< nB (rgW gr)
          → slotAt so x (cvj gr j) ≡ False
      slJ gr i kd hk nd j lt =
        trans (Call.slotAtE k r e g t c′ xs tv σ kd hk (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ C))))) (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ C)))))))
                            (proj₁ C) (proj₁ (proj₂ (proj₁ (proj₂ (proj₂ C))))) (baseOf s0 gr ℕ.+ j))
              (any-none (inSlot (cvj gr j)) (fiStk so t c′ kd) (inSF gr i kd hk nd j lt))

      slM : ∀ gr → In gr gs → (m : HM.Maybe Integer) → depthOf xs ≡ m
          → HP.elem (rgName gr) (slotRegions gs so t c′ xs) ≡ False → ∀ j → j ℕ.< nB (rgW gr)
          → slotAt so x (+ (baseOf s0 gr ℕ.+ j) ℤ.- + s0) ≡ False
      slM gr i (HM.Just kd) hk nd j lt = slJ gr i kd hk nd j lt
      slM gr i HM.Nothing   hk nd j lt = cong (HP.maybe False (λ k′ → any (inSlot (+ (baseOf s0 gr ℕ.+ j) ℤ.- + s0)) (fiStk so t c′ k′ ++ fiGot so t c′ k′))) hk

      -- so kept by the callee: its bytes as they were
      keptK : ∀ gr → In gr gs → HP.elem (rgName gr) (slotRegions gs so t c′ xs) ≡ False → ∀ j → j ℕ.< nB (rgW gr)
            → Kof (enterG k g x tv σ args avs c) (baseOf s0 gr ℕ.+ j) ≡ True
      keptK gr i nd j lt =
        trans (cong (Kof g (baseOf s0 gr ℕ.+ j) ||_)
                (trans (cpE (baseOf s0 gr ℕ.+ j))
                  (cong₂ _&&_ (ra-just gs _ (+ 1) gr i (in-in-T s0 gr (baseOf s0 gr) j (proj₁ ff gr i) lt))
                              (cong not (slM gr i (depthOf xs) refl nd j lt)))))
              (or-T (Kof g (baseOf s0 gr ℕ.+ j)))

      gotE : (m : HM.Maybe Integer) → depthOf xs ≡ m → gotRes gs so t c′ xs ≡ []
      gotE HM.Nothing   hk = cong (HP.maybe [] (λ k′ → gotAll gs (fiGot so t c′ k′))) hk
      gotE (HM.Just kd) hk =
        trans (cong (HP.maybe [] (λ k′ → gotAll gs (fiGot so t c′ k′))) hk)
              (cong (gotAll gs) (Call.gotNil k r e g t c′ xs tv σ kd hk (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ C))))) (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ C)))))))
                                             (proj₁ C) (proj₁ (proj₂ (proj₁ (proj₂ (proj₂ C)))))))

      nil-no : ∀ {y : Res} → In y [] → ⊥
      nil-no ()

      got0 : ∀ y → In y (gotRes gs so t c′ xs) → ⊥
      got0 y i = nil-no (subst (In y) (gotE (depthOf xs) refl) i)

      gotVg : ∀ σ′ τ′ → GotVk k gs so s0 x σ′ τ′
      gotVg σ′ τ′ y i = ⊥-elim (got0 y i)

    module EJ (k : ℕ) (r : C1) (e : case1 k ≡ HM.Just r) (g : G) (t : Expr) (c′ : Conv) (xs : List Arg) (tv : ℕ) (c : Conv) (σ : St)
              (args : List Reg) (avs : List ℕ) (τ : St) (args′ : List Reg) (avs′ : List ℕ) (σ′ : St)
              (C : CallAt (HM.Just r) k g (t , c′ , xs) tv c σ args avs τ args′ avs′)
              (XL : PP.ExtLeave k c (ext E tv (realArgs args avs) (PP.entrySp σ args avs c) (PP.enterMem tv σ args avs c)) (PP.callerBase σ args avs) σ σ′)
              (EP : ExtP k g (t , c′ , xs) tv args avs c σ) where

      open EJC k r e g t c′ xs tv c σ args avs τ args′ avs′ C public

      D′ : ℕ → Bool
      D′ = Dof (enterG k g x tv σ args avs c)

      O = ExtD.out selfPart k c tv args avs args′ avs′ σ τ σ′ D′
            (ra1 {k} {r} {g} {t} {c′} {xs} {tv} {c} {σ} {args} {avs} {τ} {args′} {avs′} e C)
            (es1 {k} {r} {g} {t} {c′} {xs} {tv} {c} {σ} {args} {avs} {τ} {args′} {avs′} e C)
            (cong (mod2 PP.spW) (cb1 {k} {r} {g} {t} {c′} {xs} {tv} {c} {σ} {args} {avs} {τ} {args′} {avs′} e C))
            (em1 {k} {r} {g} {t} {c′} {xs} {tv} {c} {σ} {args} {avs} {τ} {args′} {avs′} e C)
            (proj₂ (proj₂ EP)) (SRDef.s-okτ R0) (SRDef.s-hbτ R0) XL

      τ′ : St
      τ′ = proj₁ O

      hbσ′ : PP.HoldsBytes σ′
      hbσ′ = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ XL))))

      keptB : ∀ gr → In gr gs → HP.elem (rgName gr) (slotRegions gs so t c′ xs) ≡ False → ∀ j → j ℕ.< nB (rgW gr)
            → bytes σ′ (baseOf s0 gr ℕ.+ j) ≡ bytes σ (baseOf s0 gr ℕ.+ j)
      keptB gr i nd j lt =
        trans (proj₁ XL (baseOf s0 gr ℕ.+ j) (ab-back (PP.callerBase σ args avs) (baseOf s0 gr ℕ.+ j) (proj₁ EP (baseOf s0 gr ℕ.+ j) (keptK gr i nd j lt))))
              (proj₁ (proj₂ EP) (baseOf s0 gr ℕ.+ j) (keptK gr i nd j lt))

      or-Fr : ∀ (a b : Bool) → (a || b) ≡ False → b ≡ False
      or-Fr False b h = h

      vEq : ∀ gr → In gr gs → HP.elem (rgName gr) (slotRegions gs so t c′ xs) ≡ False
          → SRDef.valR cfg F (RFof k) gs (baseOf s0) (Dof g) σ′ gr ≡ SRDef.valR cfg F (RFof k) gs (baseOf s0) (Dof g) σ gr
      vEq gr i nd = sumB-cong (λ j → mod2 (ℕ.suc cp) (bytes σ′ (baseOf s0 gr ℕ.+ j))) (λ j → mod2 (ℕ.suc cp) (bytes σ (baseOf s0 gr ℕ.+ j))) (nB (rgW gr))
                              (λ j lt → cong (mod2 (ℕ.suc cp)) (keptB gr i nd j lt))

      SRa : ∀ ds → SRk k gs s0 (Dof g) ds σ τ → SRk k gs s0 (Dof g) (ds ++ slotRegions gs so t c′ xs) σ′ τ′
      SRa ds R1 = SRDef.sr
        (λ n nv ns → sym (proj₁ (proj₂ (proj₂ (proj₂ O))) n (inj₂ (sym (SRDef.s-regs R1 n nv ns)))))
        (λ y od → proj₁ (proj₂ (proj₂ O)) y (cong₂ _||_ (proj₂ od) (out-cp y (proj₁ od))))
        (λ gr i nd → trans (cong (mod2 (bits (rgW gr))) (proj₂ (proj₂ (proj₂ (proj₂ O))) (rgName gr) (tch-F k r e gr i c)))
                           (trans (SRDef.s-var R1 gr i (or-Fl _ _ (trans (sym (elem-app (rgName gr) ds (slotRegions gs so t c′ xs))) nd)))
                                  (sym (vEq gr i (or-Fr _ _ (trans (sym (elem-app (rgName gr) ds (slotRegions gs so t c′ xs))) nd))))))
        (λ gr i j lt → hbσ′ (baseOf s0 gr ℕ.+ j))
        (proj₁ (proj₂ XL)) (proj₁ (proj₂ (proj₁ (proj₂ O))))
        hbσ′ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₁ (proj₂ O)))))))

      gotV : GotVk k gs so s0 x σ′ τ′
      gotV = gotVg σ′ τ′

    -- the obligation
    extAt : ∀ (m : HM.Maybe C1) k → case1 k ≡ m → ∀ g x tv args avs args′ avs′ c σ τ σ′ ev
          → CallAt m k g x tv c σ args avs τ args′ avs′ → PP.ExtDone k tv args avs c σ σ′ ev → ExtP k g x tv args avs c σ
          → lookupM (+ tv) PQ.byEntry ≡ HM.Nothing → Σ St (λ τ′ → PQ.ExtDone k tv args′ avs′ c τ τ′ ev × AfterAt m k g x c σ τ σ′ τ′)
    extAt HM.Nothing k e0 g x tv args avs .args .avs c σ τ σ′ ev (A , (refl , refl) , _) (_ , XL , evq) EP q =
      proj₁ (EN.O k e0 g x tv args avs c σ τ σ′ ev A XL EP) , (q , proj₁ (proj₂ (EN.O k e0 g x tv args avs c σ τ σ′ ev A XL EP)) , evq) , EN.after k e0 g x tv args avs c σ τ σ′ ev A XL EP
    extAt (HM.Just r) k e g (t , c′ , xs) tv args avs args′ avs′ c σ τ σ′ ev C (_ , XL , evq) EP q =
      EJ.τ′ k r e g t c′ xs tv c σ args avs τ args′ avs′ σ′ C XL EP ,
      (q , proj₁ (proj₂ (EJ.O k r e g t c′ xs tv c σ args avs τ args′ avs′ σ′ C XL EP))
         , trans evq (cong (λ z → ECall tv z ∷ []) (sym (ra1 {k} {r} {g} {t} {c′} {xs} {tv} {c} {σ} {args} {avs} {τ} {args′} {avs′} e C)))) ,
      EJ.SRa k r e g t c′ xs tv c σ args avs τ args′ avs′ σ′ C XL EP , EJ.gotV k r e g t c′ xs tv c σ args avs τ args′ avs′ σ′ C XL EP

    extR : ∀ {k g tv args avs args′ avs′ c σ τ σ′ ev x} → CallR k g x tv c σ args avs τ args′ avs′ → PP.ExtDone k tv args avs c σ σ′ ev
         → ExtP k g x tv args avs c σ → lookupM (+ tv) PQ.byEntry ≡ HM.Nothing → Σ St (λ τ′ → PQ.ExtDone k tv args′ avs′ c τ τ′ ev × AfterR k g x c σ τ σ′ τ′)
    extR {k} {g} {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} {σ′} {ev} {x} = extAt (case1 k) k refl g x tv args avs args′ avs′ c σ τ σ′ ev

