-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
--
-- (Not --safe: it reads Anamorph.Flow.Frame.Slots, which agda2hs compiles.)
--
-- framePass's step 3 linked (Link.agda): a return to the caller
-- (leaveR). The output's state after it: the call's clobbered registers
-- written over the output caller's as over the input's (their values the
-- input's), memory the callee's at and above the call's base, the input's
-- below.
module Anamorph.Flow.Frame.Slots.Link.Leave where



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
open import Relation.Binary.PropositionalEquality using (subst; subst₂; sym; trans; cong; cong₂)
open import Anamorph.Flow.Sem.Prog using () renaming (depthOf to depthP)
open import Anamorph.Flow.Frame.Slots.Enter using (ps-pt; push-pt; ps-hb; push-hb)
open import Anamorph.Flow.Sem using (storeAt; st)
open import Anamorph.Flow.Frame.Slots.Sound using (rw-b; module SlotsSound)
open import Anamorph.IR.Eval using (module Meaning)
open import Anamorph.Flow.Sem using (mach; Event; ECall; Name)
open import Data.Maybe.Base using (_>>=_)
open import Anamorph.Flow.Frame.Slots.Expr using (module Syn)
open import Anamorph.Flow.Sem.LinkP using (module LinkP)

open import Anamorph.Flow.Frame.Slots.Link.Defs using (module SlotsDefs)
open import Anamorph.Flow.Frame.Slots.Link.Ext using (module SlotsExt)
open import Agda.Builtin.String using (primStringToList)

open import Anamorph.Flow.Frame.Slots.Link.Args using (NoSpL; depth-call; noff-nsp; nslot-nsp)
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
open import Anamorph.Flow.Frame.Slots.Link.Args using (depth-skip; depth-slot; sl-map)
open import Data.Integer.Solver using (module +-*-Solver)
open import Anamorph.Word using (add)
open import Anamorph.Word.Arith using (mod2-+ˡ; mod2-+ʳ)
open import Anamorph.Flow.Frame.Slots.Link.Mem using (store-load)
open import Anamorph.Flow.Frame.Slots.Enter using (psm-miss)
open import Anamorph.Flow.Frame.Slots.Expr using (in-upTo; idx-nB)
open import Anamorph.Flow.Frame.Slots.Bytes using (ldF; low64)
open import Data.List.Base using (upTo)
open import Data.Maybe.Base using () renaming (maybe′ to maybeD)
import Data.Maybe.Base as DM
open import Relation.Nullary using (Dec; yes; no)
open import Anamorph.Flow.Frame.Slots.Link.Disj
  using (inS-bounds; inS-back; out-of; any-in; any-intro; le-T; lt-T; tf; null-nil; app-nil; and-T2; and-TT; isJ-F; ra-none
       ; d-of; d-pos; d-lim; od-eq; o-eq; eP-lim; disj; bits≤64; nB≤8)
open import Anamorph.Flow.Frame.Slots.Ints using (le-ok; lt-ok; bytes-nat; sub-nat)
open import Anamorph.Flow.Frame.Slots.Enter using (push-miss)
open import Anamorph.Flow.Frame.Slots.Sound using (module SRDef)
open import Data.Nat.DivMod using (m*n/n≡m)
open import Anamorph.Flow.Frame.Slots.Link.Args using (sr-all; sv-all; hl-app; slotRegs-app; slotVals-app; slot-len; noff-slot; nslot-noff; or-lF; or-rF)
open import Anamorph.Flow.Frame.Slots.Enter using (ps-app; ps-skip)
open import Anamorph.Flow.Sem using (slotRegs; slotVals)

open import Anamorph.Flow.Sem using (st)
open import Anamorph.Flow.Frame.Slots.Enter using (ps-hb; push-hb)
open import Anamorph.Flow.Frame.Slots.Link.Disj using (T→≡; out-in-F; ra-nothing; in-in-T; ra-just; any-none; any-F-all; not-F; inSlot-F; off-j; and-Fl; tf)
open import Anamorph.Flow.Frame.Slots.Link.Ent1 using (module SlotsEnt1)
open import Anamorph.Flow.Frame.Slots.Link.Args using (or-lF; or-rF; or-T)
open import Anamorph.Flow.Frame.Slots.Enter using (ps-pt; push-pt)
open import Anamorph.Flow.Frame.Slots.Ints using (apart-ok; bytes-nat)
open import Anamorph.Flow.Frame.Slots.Region using (sumB-cong)
open import Anamorph.Prim.Names.Laws using (eqS-refl)
open import Data.Sum.Base using (inj₁; inj₂)
import Data.Integer.Properties as ℤP
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using (subst; sym; trans; cong; cong₂)


module SlotsLeave (cfg : LiveCfg) (F : Floats) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env) (progP : List Func) (sc : SpCfg)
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
  open SlotsExt cfg F RFof P E progP sc frOf closed push pointed own isC2 using (ab-T; ab-back; if-hb)

  module QW = ProgWrites cfg F RFof P E progQ

  -- ---------------------------------------------------------------------------
  -- The output's state after a return, from the input's

  module LeaveD (selfPart : SelfPart cfg) (k : ℕ) (c : Conv) (rs : List Name) (bP bQ : ℤ) (σ τ σe τe σ′ : St) (D′ : ℕ → Bool)
                (hb : mod2 PP.spW bQ ≡ mod2 PP.spW bP)
                (L : PP.Leave k c rs bP σ σe σ′)
                (rr : ∀ n → HP.elem n rs ≡ True → isSlot n ≡ False → regs τe n ≡ regs σe n)
                (slotNC : ∀ n → isSlot n ≡ True → PP.clobB c n ≡ False)
                (memE : ∀ a → D′ a ≡ False → aboveB bP a ≡ True → bytes τe a ≡ bytes σe a)
                (okτ : PP.OkAt k (regs τ)) (hbτe : PP.HoldsBytes τe) where

    R : PP.CallRegs k c σ σ′
    R = proj₁ (proj₁ (proj₂ (proj₂ L)))

    μ′ : ℕ → ℤ
    μ′ a = DB.if aboveB bQ a then bytes τe a else bytes σ′ a

    τ′ : St
    τ′ = st (PQ.clobWrites k c (proj₁ R) (regs τ)) μ′

    module SM = QW.Same selfPart {k} {c} {σ} {σ′} R τ

    nsl : ∀ n → PP.clobB c n ≡ True → (b : Bool) → isSlot n ≡ b → isSlot n ≡ False
    nsl n cl True  e = ⊥-elim (tf (trans (sym cl) (slotNC n e)))
    nsl n cl False e = e

    retQ : ∀ n → HP.elem n rs ≡ True → PP.clobB c n ≡ True → regs τ′ n ≡ regs τe n
    retQ n en cl = trans (sym (SM.same-clob n cl)) (trans (proj₂ (proj₁ (proj₂ (proj₂ L))) n en cl) (sym (rr n en (nsl n cl (isSlot n) refl))))

    leaveQ : PQ.Leave k c rs bQ τ τe τ′
    leaveQ =
      (λ a h → cong (λ b → DB.if b then bytes τe a else bytes σ′ a) (ab-T bQ a h)) ,
      QW.after-ok k c (proj₁ R) τ σ′ okτ ,
      ((proj₁ R , λ n → refl) , retQ) ,
      SM.same-modes (proj₁ (proj₂ (proj₂ (proj₂ L)))) ,
      (λ a → if-hb (aboveB bQ a) (bytes τe a) (bytes σ′ a) (hbτe a) (proj₂ (proj₂ (proj₂ (proj₂ L))) a))

    -- memory alike off D′
    memB : ∀ a → D′ a ≡ False → (b : Bool) → aboveB bQ a ≡ b → (DB.if b then bytes τe a else bytes σ′ a) ≡ bytes σ′ a
    memB a d True  q = trans (memE a d (trans (cong (λ z → aboveN z a) (sym hb)) q))
                             (sym (proj₁ L a (ab-back bP a (trans (cong (λ z → aboveN z a) (sym hb)) q))))
    memB a d False q = refl

    memD : ∀ a → D′ a ≡ False → bytes τ′ a ≡ bytes σ′ a
    memD a d = memB a d (aboveB bQ a) refl

    out : Σ St (λ τ″ → PQ.Leave k c rs bQ τ τe τ″ × ((∀ a → D′ a ≡ False → bytes τ″ a ≡ bytes σ′ a)
                     × ((∀ n → PP.clobB c n ≡ True ⊎ regs σ n ≡ regs τ n → regs σ′ n ≡ regs τ″ n)
                     × (∀ n → PP.touchB c n ≡ False → regs τ″ n ≡ regs τ n))))
    out = τ′ , leaveQ , memD , SM.same-or , (λ n h → QW.after-keep k c (proj₁ R) τ σ′ n h)

  -- ---------------------------------------------------------------------------
  -- A callee of (1) whose regions are all below its sp0 (D10): none at
  -- or above its caller's base (the stack not wrapping: LocalsBelow)

  ifd : ∀ (b : Bool) {x : HM.Maybe C1} {r} → (DB.if b then x else HM.Nothing) ≡ HM.Just r → b ≡ True
  ifd True e = refl

  mbd : ∀ (m : HM.Maybe Func) r → HM.maybe HM.Nothing rwOf m ≡ HM.Just r → pDown P ≡ True
  mbd (HM.Just f) r e = ifd (pDown P) e

  c1-down : ∀ tv r → case1 tv ≡ HM.Just r → pDown P ≡ True
  c1-down tv r e = mbd (lookupM (+ tv) PP.byEntry) r e

  ab-dn : ∀ fl a → pDown P ≡ True → aboveN fl a ≡ True → fl ℕ.≤ a
  ab-dn fl a pd h = NP.≤ᵇ⇒≤ fl a (subst DB.T (sym (trans (cong (λ d → DB.if d then fl ℕ.≤ᵇ a else a ℕ.<ᵇ fl) (sym pd)) h)) tt)

  ownF-of : ∀ tv r → case1 tv ≡ HM.Just r → ∀ s0′ fl → FrameFits s0′ (HT.fst r) → LocalsBelow s0′ fl (HT.fst r)
          → (∀ gr → In gr (HT.fst r) → leI (rgEnd gr) (+ 0) ≡ True)
          → ∀ a → aboveN fl a ≡ True → ownRegion tv s0′ a ≡ False
  ownF-of tv r e s0′ fl ff lb neg a ab =
    trans (cong (HM.maybe False (λ r′ → isJust (regionAt (HT.fst r′) (+ a ℤ.- + s0′) (+ 1)))) e)
          (cong isJust (ra-nothing (HT.fst r) (+ a ℤ.- + s0′) (+ 1)
             (λ gr i → out-in-F s0′ (baseOf s0′ gr) a gr (proj₁ ff gr i)
                         (inj₂ (NP.≤-trans (lb gr i (neg gr i)) (ab-dn fl a (c1-down tv r e) ab))))))

  -- ---------------------------------------------------------------------------
  -- leaveR, a caller of (2)

  module LeaveR (selfPart : SelfPart cfg)
    (slotNC : ∀ c n → isSlot n ≡ True → PP.clobB c n ≡ False)
    (pfresh : ∀ tv r → case1 tv ≡ HM.Just r → ∀ g → In g (HT.fst r) → ProtoNm (rgName g) → ⊥)
    (spNS   : isSlot (regName (pSp P)) ≡ False)
    (sigNS  : ∀ t ps p → sigAt (lcSigs cfg) t ≡ HM.Just ps → In p (params ps) → isSlot (regName p) ≡ False)
    (scW    : regW (scSp sc) ≡ regW (pSp P))
    (pushP  : ∀ c → push c ≡ + pPush P c)
    (spW21  : 21 ℕ.≤ PP.spW) where

    module E1 = SlotsEnt1 cfg F RFof P E progP sc frOf closed push pointed own isC2
    open E1.Prem pfresh spNS sigNS scW pushP spW21 using (cb-gen)

    module LN (k : ℕ) (e0 : case1 k ≡ HM.Nothing) (g : G) (x : Site) (tv : ℕ) (rs : List Name) (args : List Reg) (avs : List ℕ) (c : Conv)
              (σ τ σe τe σ′ : St)
              (A : Alike k (Dof g) σ τ)
              (RR : RetR tv (enterG k g x tv σ args avs c) rs σe τe)
              (L : PP.Leave k c rs (PP.callerBase σ args avs) σ σe σ′)
              (ownF : ∀ a → aboveB (PP.callerBase σ args avs) a ≡ True → ownRegion tv (PP.entrySp σ args avs c) a ≡ False) where

      cb : PQ.callerBase τ args avs ≡ PP.callerBase σ args avs
      cb = cb-gen {σ} {τ} args avs args avs (StaleE.a-regs A (regName (pSp P)) spNS) (StaleE.a-regs A sp0Name refl) refl

      D′F : ∀ a → Dof g a ≡ False → Dof (enterG k g x tv σ args avs c) a ≡ False
      D′F a d = cong₂ _||_ d (cong (HM.maybe False (λ r → regPartD (HT.fst r) (HT.fst (HT.snd r)) (s0g g) x a)) e0)

      O = LeaveD.out selfPart k c rs (PP.callerBase σ args avs) (PQ.callerBase τ args avs) σ τ σe τe σ′ (Dof g)
            (cong (mod2 PP.spW) cb) L (proj₁ (proj₂ RR)) (slotNC c)
            (λ a d ab → proj₁ RR a (D′F a d) ab (ownF a ab))
            (StaleE.a-okτ A) (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ RR)))))

      after : Alike k (Dof g) σ′ (proj₁ O)
      after = StaleE.alike (λ n ns → sym (proj₁ (proj₂ (proj₂ (proj₂ O))) n (inj₂ (sym (StaleE.a-regs A n ns)))))
                           (λ a d → proj₁ (proj₂ (proj₂ O)) a d)
                           (proj₂ (proj₂ (proj₂ (proj₂ L))))
                           (proj₂ (proj₂ (proj₂ (proj₂ (proj₁ (proj₂ O))))))
                           (proj₁ (proj₂ L)) (proj₁ (proj₂ (proj₁ (proj₂ O))))

