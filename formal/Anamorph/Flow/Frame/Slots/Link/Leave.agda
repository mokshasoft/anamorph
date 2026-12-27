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
-- (cp: the memory cell's bits less one, Flow.Sem's Floats' cellP)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕC
import Data.Integer.Base as ℤC
open import Data.Bool.Base using (Bool)

module Anamorph.Flow.Frame.Slots.Link.Leave (cp : ℕ) (dn : Bool) where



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
open import Anamorph.Flow.Frame.Slots.Link.Ext cp dn using (module SlotsExt)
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
open import Anamorph.Flow.Frame.Slots.Ints cp dn using (apart-ok; inside-ok; regionAt-ok; zback; Inside; in-d; in-at; in-le)
open import Anamorph.IR.Simplify.Typing using (eqW-sound)
open import Anamorph.Word.Laws using (mod2-id)
open import Anamorph.Flow.Prop.EqE using (eqI-ok′)
open import Anamorph.Flow.Frame.Slots.Region cp using (sumB-cong)
open import Anamorph.Prim.Names.Laws using (eqS-refl)
open import Data.Sum.Base using (inj₁; inj₂)
import Data.Integer.Properties as ℤP
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using (subst; sym; trans; cong; cong₂)


module SlotsLeave (cfg : LiveCfg) (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (pd : pDown P ≡ dn) (E : Env cp) (progP : List Func) (sc : SpCfg)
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
  open SlotsExt cfg F RFof P pd E progP sc frOf closed push pointed own isC2 using (ab-T; ab-back; if-hb; elem-app; or-Fl)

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
  -- or above its caller's base (the stack not wrapping: LocalsOwn)

  -- a byte in the caller's part (aboveN fl) and a callee's own region
  -- (LocalsOwn: on the callee's side of fl): apart, either way the stack
  -- grows
  apG : ∀ (d : Bool) → dn ≡ d → pDown P ≡ d → ∀ B n fl a → (DB.if dn then B ℕ.+ n ℕ.≤ fl else fl ℕ.≤ B) → aboveN fl a ≡ True
      → (a ℕ.< B) ⊎ (B ℕ.+ n ℕ.≤ a)
  apG True  e e1 B n fl a h ab =
    inj₂ (NP.≤-trans (subst (λ b → DB.if b then B ℕ.+ n ℕ.≤ fl else fl ℕ.≤ B) e h)
                     (NP.≤ᵇ⇒≤ fl a (subst DB.T (sym (trans (cong (λ d → DB.if d then fl ℕ.≤ᵇ a else a ℕ.<ᵇ fl) (sym e1)) ab)) tt)))
  apG False e e1 B n fl a h ab =
    inj₁ (NP.<-≤-trans (NP.<ᵇ⇒< a fl (subst DB.T (sym (trans (cong (λ d → DB.if d then fl ℕ.≤ᵇ a else a ℕ.<ᵇ fl) (sym e1)) ab)) tt))
                       (subst (λ b → DB.if b then B ℕ.+ n ℕ.≤ fl else fl ℕ.≤ B) e h))

  apartOwn : ∀ B n fl a → (DB.if dn then B ℕ.+ n ℕ.≤ fl else fl ℕ.≤ B) → aboveN fl a ≡ True → (a ℕ.< B) ⊎ (B ℕ.+ n ℕ.≤ a)
  apartOwn = apG dn refl pd

  ownF-of : ∀ tv r → case1 tv ≡ HM.Just r → ∀ s0′ fl → FrameFits s0′ (HT.fst r) → LocalsOwn s0′ fl (HT.fst r)
          → (∀ gr → In gr (HT.fst r) → localAt (rgOff gr) (bytesOf (rgW gr)) ≡ True)
          → ∀ a → aboveN fl a ≡ True → ownRegion tv s0′ a ≡ False
  ownF-of tv r e s0′ fl ff lb neg a ab =
    trans (cong (HM.maybe False (λ r′ → isJust (regionAt (HT.fst r′) (+ a ℤ.- + s0′) (+ 1)))) e)
          (cong isJust (ra-nothing (HT.fst r) (+ a ℤ.- + s0′) (+ 1)
             (λ gr i → out-in-F s0′ (baseOf s0′ gr) a gr (proj₁ ff gr i)
                         (apartOwn (baseOf s0′ gr) (nB (rgW gr)) fl a (lb gr i (neg gr i)) ab))))

  -- ---------------------------------------------------------------------------
  -- leaveR, a caller of (2)

  module LeaveR (selfPart : SelfPart cfg)
    (slotNC : ∀ c n → isSlot n ≡ True → PP.clobB c n ≡ False)
    (ovR    : ∀ tv r → case1 tv ≡ HM.Just r → ∀ g x → In g (HT.fst r) → (regName x ≡ rgName g → ⊥) → rgName g ∉N lcOverlaps cfg (regName x))
    (clobNV : ∀ tv r → case1 tv ≡ HM.Just r → ∀ g → In g (HT.fst r) → ∀ c m → In m (lcClobbers cfg c) → m ≡ rgName g → ⊥)
    (pfresh : ∀ tv r → case1 tv ≡ HM.Just r → ∀ g → In g (HT.fst r) → ProtoNm (rgName g) → ⊥)
    (spNS   : isSlot (regName (pSp P)) ≡ False)
    (sigNS  : ∀ t ps p → sigAt (lcSigs cfg) t ≡ HM.Just ps → In p (params ps) → isSlot (regName p) ≡ False)
    (scW    : regW (scSp sc) ≡ regW (pSp P))
    (pushP  : ∀ c → push c ≡ + pPush P c)
    (spW21  : 21 ℕ.≤ PP.spW)
    -- (the program's lists of each function's own slots: Frame.hs's own)
    (ownEq  : ∀ tv r → case1 tv ≡ HM.Just r → fiOwn (HT.fst (HT.snd r)) ≡ own (+ tv)) where

    module E1 = SlotsEnt1 cfg F RFof P pd E progP sc frOf closed push pointed own isC2
    open E1.Prem pfresh spNS sigNS scW pushP spW21 using (cb-gen; cb1; module Call)
    module XR = SlotsExt.ExtR cfg F RFof P pd E progP sc frOf closed push pointed own isC2 selfPart ovR clobNV pfresh spNS sigNS scW pushP spW21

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
            (StaleE.a-okτ A) (proj₂ (proj₂ (proj₂ RR)))

      after : Alike k (Dof g) σ′ (proj₁ O)
      after = StaleE.alike (λ n ns → sym (proj₁ (proj₂ (proj₂ (proj₂ O))) n (inj₂ (sym (StaleE.a-regs A n ns)))))
                           (λ a d → proj₁ (proj₂ (proj₂ O)) a d)
                           (proj₂ (proj₂ (proj₂ (proj₂ L))))
                           (proj₂ (proj₂ (proj₂ (proj₂ (proj₁ (proj₂ O))))))
                           (proj₁ (proj₂ L)) (proj₁ (proj₂ (proj₁ (proj₂ O))))

    -- leaveR, a caller of (1)
    or-r : ∀ (a b : Bool) → (a || b) ≡ False → b ≡ False
    or-r False b h = h

    and-r : ∀ (a b : Bool) → a ≡ True → (a && b) ≡ False → b ≡ False
    and-r True b _ h = h

    module LJ (k : ℕ) (r : C1) (e : case1 k ≡ HM.Just r) (g : G) (t : Expr) (c′ : Conv) (xs : List Arg) (tv : ℕ) (c : Conv) (σ : St)
              (args : List Reg) (avs : List ℕ) (τ : St) (args′ : List Reg) (avs′ : List ℕ) (rs : List Name) (σe τe σ′ : St)
              (C : CallAt (HM.Just r) k g (t , c′ , xs) tv c σ args avs τ args′ avs′)
              (RR : RetR tv (enterG k g (t , c′ , xs) tv σ args avs c) rs σe τe)
              (L : PP.Leave k c rs (PP.callerBase σ args avs) σ σe σ′)
              -- (the input's: the callee keeps K, Link's keepD)
              (kept : ∀ y → Kof (enterG k g (t , c′ , xs) tv σ args avs c) y ≡ True → bytes σ′ y ≡ bytes σ y)
              -- (the callee's regions at or above the base: the caller's)
              (ownO : ∀ y → aboveB (PP.callerBase σ args avs) y ≡ True
                      → (∀ gr → In gr (HT.fst r) → (y ℕ.< baseOf (s0g g) gr) ⊎ (baseOf (s0g g) gr ℕ.+ nB (rgW gr) ℕ.≤ y))
                      → ownRegion tv (PP.entrySp σ args avs c) y ≡ False) where

      open XR.EJC k r e g t c′ xs tv c σ args avs τ args′ avs′ C

      cbP : ℤ
      cbP = PP.callerBase σ args avs

      sE : ℕ
      sE = PP.entrySp σ args avs c

      D″ : ℕ → Bool
      D″ y = Dof (enterG k g x tv σ args avs c) y || (aboveB cbP y && ownRegion tv sE y)

      O = LeaveD.out selfPart k c rs cbP (PQ.callerBase τ args′ avs′) σ τ σe τe σ′ D″
            (cong (mod2 PP.spW) (cb1 {k} {r} {g} {t} {c′} {xs} {tv} {c} {σ} {args} {avs} {τ} {args′} {avs′} e C)) L (proj₁ (proj₂ RR)) (slotNC c)
            (λ a d ab → proj₁ RR a (or-Fl _ _ d) ab (and-r (aboveB cbP a) (ownRegion tv sE a) ab (or-r _ _ d)))
            (SRDef.s-okτ R0) (proj₂ (proj₂ (proj₂ RR)))

      τ′ : St
      τ′ = proj₁ O

      hbσ′ : PP.HoldsBytes σ′
      hbσ′ = proj₂ (proj₂ (proj₂ (proj₂ L)))

      aF : ∀ y → (∀ gr → In gr gs → (y ℕ.< baseOf s0 gr) ⊎ (baseOf s0 gr ℕ.+ nB (rgW gr) ℕ.≤ y)) → (b : Bool) → aboveB cbP y ≡ b
         → (aboveB cbP y && ownRegion tv sE y) ≡ False
      aF y o True  q = trans (cong (_&& ownRegion tv sE y) q) (ownO y q o)
      aF y o False q = cong (_&& ownRegion tv sE y) q

      D″F : ∀ y → (∀ gr → In gr gs → (y ℕ.< baseOf s0 gr) ⊎ (baseOf s0 gr ℕ.+ nB (rgW gr) ℕ.≤ y)) → Dof g y ≡ False → D″ y ≡ False
      D″F y o d = cong₂ _||_ (cong₂ _||_ d (out-cp y o)) (aF y o (aboveB cbP y) refl)

      vEq : ∀ gr → In gr gs → HP.elem (rgName gr) (slotRegions gs so t c′ xs) ≡ False
          → SRDef.valR cfg F (RFof k) gs (baseOf s0) (Dof g) σ′ gr ≡ SRDef.valR cfg F (RFof k) gs (baseOf s0) (Dof g) σ gr
      vEq gr i nd = sumB-cong (λ j → mod2 (ℕ.suc cp) (bytes σ′ (baseOf s0 gr ℕ.+ j))) (λ j → mod2 (ℕ.suc cp) (bytes σ (baseOf s0 gr ℕ.+ j))) (nB (rgW gr))
                              (λ j lt → cong (mod2 (ℕ.suc cp)) (kept (baseOf s0 gr ℕ.+ j) (keptK gr i nd j lt)))

      SRa : ∀ ds → SRk k gs s0 (Dof g) ds σ τ → SRk k gs s0 (Dof g) (ds ++ slotRegions gs so t c′ xs) σ′ τ′
      SRa ds R1 = SRDef.sr
        (λ n nv ns → sym (proj₁ (proj₂ (proj₂ (proj₂ O))) n (inj₂ (sym (SRDef.s-regs R1 n nv ns)))))
        (λ y od → proj₁ (proj₂ (proj₂ O)) y (D″F y (proj₁ od) (proj₂ od)))
        (λ gr i nd → trans (cong (mod2 (bits (rgW gr))) (proj₂ (proj₂ (proj₂ (proj₂ O))) (rgName gr) (XR.tch-F k r e gr i c)))
                           (trans (SRDef.s-var R1 gr i (or-Fl _ _ (trans (sym (elem-app (rgName gr) ds (slotRegions gs so t c′ xs))) nd)))
                                  (sym (vEq gr i (or-r _ _ (trans (sym (elem-app (rgName gr) ds (slotRegions gs so t c′ xs))) nd))))))
        (λ gr i j lt → hbσ′ (baseOf s0 gr ℕ.+ j))
        (proj₁ (proj₂ L)) (proj₁ (proj₂ (proj₁ (proj₂ O))))
        hbσ′ (proj₂ (proj₂ (proj₂ (proj₂ (proj₁ (proj₂ O))))))

      after : AfterAt (HM.Just r) k g x c σ τ σ′ τ′
      after = SRa , gotVg σ′ τ′

    -- ---------------------------------------------------------------------------
    -- A callee's region at or above the caller's base: one of the caller's
    -- slots, in one of the caller's regions (ownO of LJ)

    isJ-T : ∀ {A : Set} (m : HM.Maybe A) → isJust m ≡ True → Σ A (λ a → m ≡ HM.Just a)
    isJ-T (HM.Just a) _ = a , refl

    mJ : ∀ (m : HM.Maybe Integer) o → (m HP.== HM.Just o) ≡ True → m ≡ HM.Just o
    mJ (HM.Just (+ a))      (+ b)      h = cong HM.Just (eqI-ok′ (+ a) (+ b) h)
    mJ (HM.Just ℤ.-[1+ a ]) ℤ.-[1+ b ] h = cong HM.Just (eqI-ok′ ℤ.-[1+ a ] ℤ.-[1+ b ] h)
    mJ (HM.Just (+ a))      ℤ.-[1+ b ] ()
    mJ (HM.Just ℤ.-[1+ a ]) (+ b)      ()
    mJ HM.Nothing           o          ()

    or-F-l : ∀ (a b : Bool) → a ≡ False → (a || b) ≡ True → b ≡ True
    or-F-l False b _ h = h

    nil-in : ∀ {A : Set} {x : A} → In x [] → ⊥
    nil-in ()

    -- an address in a region, from the region's base
    at-base : ∀ s0 base (gr : Region) (c : ℤ) d y → + s0 ℤ.+ rgOff gr ≡ + base → c ≡ rgOff gr ℤ.+ + d → + s0 ℤ.+ c ≡ + y → y ≡ base ℕ.+ d
    at-base s0 base gr c d y hb hc hy =
      ℤP.+-injective (trans (sym hy) (trans (cong (λ z → + s0 ℤ.+ z) hc) (trans (sym (ℤP.+-assoc (+ s0) (rgOff gr) (+ d)))
                     (trans (cong (ℤ._+ + d) hb) (sym (ℤP.pos-+ base d))))))

    -- inside [base, base + n) and outside it: none
    in-out : ∀ base n d y → d ℕ.< n → y ≡ base ℕ.+ d → (y ℕ.< base) ⊎ (base ℕ.+ n ℕ.≤ y) → ⊥
    in-out base n d y lt refl (inj₁ h) = NP.<-irrefl refl (NP.≤-<-trans (NP.m≤m+n base d) h)
    in-out base n d y lt refl (inj₂ h) = NP.<-irrefl refl (NP.<-≤-trans (NP.+-monoʳ-< base lt) h)

    module OW (k : ℕ) (r : C1) (e : case1 k ≡ HM.Just r) (g : G) (t : Expr) (c : Conv) (xs : List Arg) (tv : ℕ) (σ : St) (ve : List ℕ)
              (h1 : PP.evalR σ (HP.map argVal xs) ≡ just ve) (stc : StatC k (t , c , xs)) (sa : SlotAcc r (s0g g) (t , c , xs) σ)
              (ff : FrameFits (s0g g) (HT.fst r)) (slin : SlotsIn r (t , c , xs)) (tin : TgtIn tv t)
              (y : ℕ)
              (o : ∀ gr → In gr (HT.fst r) → (y ℕ.< baseOf (s0g g) gr) ⊎ (baseOf (s0g g) gr ℕ.+ nB (rgW gr) ℕ.≤ y)) where

      gs : List Region
      gs = HT.fst r

      so : FrameIO
      so = HT.fst (HT.snd r)

      s0 : ℕ
      s0 = s0g g

      args : List Reg
      args = callGs cfg tv xs ve

      avs : List ℕ
      avs = callGv cfg (regs σ) tv xs ve

      sE : ℕ
      sE = PP.entrySp σ args avs c

      cbP : ℤ
      cbP = PP.callerBase σ args avs

      -- y at a passed slot's byte: in the caller's region, not Out
      yOf : ∀ kd (hk : depthOf xs ≡ HM.Just kd) oc → In oc (fiStk so t c kd) → ℕ
      yOf kd hk oc i = Call.yOf k r e g t c xs tv σ kd hk ve h1 stc sa oc i

      slotIn3 : ∀ kd (hk : depthOf xs ≡ HM.Just kd) oc (i : In oc (fiStk so t c kd)) m → m ℕ.< nB (regW (HT.snd oc))
              → y ≡ yOf kd hk oc i ℕ.+ m → ∀ gr → In gr gs → Inside (HT.fst oc) (nB (regW (HT.snd oc))) gr → ⊥
      slotIn3 kd hk oc i m lt ey gr gi iv =
        in-out (baseOf s0 gr) (nB (rgW gr)) (in-d iv ℕ.+ m) y
          (NP.<-≤-trans (NP.+-monoʳ-< (in-d iv) lt) (in-le iv))
          (trans ey (trans (cong (ℕ._+ m) (at-base s0 (baseOf s0 gr) gr (HT.fst oc) (in-d iv) (yOf kd hk oc i) (proj₁ ff gr gi) (in-at iv)
                                                 (Call.SlotF.sf-s0 (Call.slotF k r e g t c xs tv σ kd hk ve h1 stc sa oc i))))
                           (NP.+-assoc (baseOf s0 gr) (in-d iv) m)))
          (o gr gi)

      slotIn2 : ∀ kd (hk : depthOf xs ≡ HM.Just kd) oc (i : In oc (fiStk so t c kd)) m → m ℕ.< nB (regW (HT.snd oc))
              → y ≡ yOf kd hk oc i ℕ.+ m → Σ Region (λ gr → regionAt gs (HT.fst oc) (bytesOf (regW (HT.snd oc))) ≡ HM.Just gr) → ⊥
      slotIn2 kd hk oc i m lt ey (gr , q) =
        slotIn3 kd hk oc i m lt ey gr (proj₁ (regionAt-ok gs (HT.fst oc) (bytesOf (regW (HT.snd oc))) q))
          (inside-ok (HT.fst oc) (nB (regW (HT.snd oc))) gr
             (subst (λ z → inside (HT.fst oc) z gr ≡ True) (bytes-nat (regW (HT.snd oc))) (proj₂ (regionAt-ok gs (HT.fst oc) (bytesOf (regW (HT.snd oc))) q))))

      slotIn : ∀ kd (hk : depthOf xs ≡ HM.Just kd) oc (i : In oc (fiStk so t c kd)) m → m ℕ.< nB (regW (HT.snd oc))
             → y ≡ yOf kd hk oc i ℕ.+ m → ⊥
      slotIn kd hk oc i m lt ey =
        slotIn2 kd hk oc i m lt ey (isJ-T (regionAt gs (HT.fst oc) (bytesOf (regW (HT.snd oc))))
                                          (&&-r (ltI (+ 0) (bytesOf (regW (HT.snd oc)))) _ (slin kd hk oc i)))

      -- the call's checks: the targets' own slots among those passed (a
      -- call of a depth), none (of none)
      covers : ∀ kd (hk : depthOf xs ≡ HM.Just kd) → all (λ e′ → all (coversOwn (fiStk so t c kd ++ fiGot so t c kd)) (own e′)) (callTargets pointed t) ≡ True
      covers kd hk =
        &&-r (HP.null (fiStk so t c kd) || ptrOk pointed isC2 t) _
          (&&-r (offsetsUniq (fiStk so t c kd)) _
            (&&-r (all (slotFits push kd c) (fiStk so t c kd)) _
              (&&-r (all (slotSide kd) (fiStk so t c kd)) _ (Call.c3 k r e g t c xs tv σ kd hk ve h1 stc sa))))

      noOwnE : ∀ (r′ : C1) → case1 tv ≡ HM.Just r′ → depthOf xs ≡ HM.Nothing → own (+ tv) ≡ []
      noOwnE r′ em hk =
        null-nil (own (+ tv))
          (all-in (λ e′ → HP.null (own e′)) (callTargets pointed t)
             (subst (λ d → HP.maybe (noOwnCall pointed own t) (callSlotsOk push pointed own isC2 so t c) d ≡ True) hk
                (proj₂ (subst (λ m → HM.maybe ⊤ (λ r′ → (noStkArgs xs ≡ True)
                                  × (HP.maybe (noOwnCall pointed own t) (callSlotsOk push pointed own isC2 (HT.fst (HT.snd r′)) t c) (depthOf xs) ≡ True)) m)
                              e (proj₂ stc))))
             (tin r′ em))

      jinj : ∀ {a b : Integer} → HM.Just a ≡ HM.Just b → a ≡ b
      jinj refl = refl

      -- a callee region's byte at y: at a passed slot's byte
      pOC : (Integer HT.× W) → (Integer HT.× Reg) → Bool
      pOC cw oc = (nameOff (regName (HT.snd oc)) HP.== HM.Just (HT.fst cw)) && eqW (regW (HT.snd oc)) (HT.snd cw)

      inL : ∀ kd (hk : depthOf xs ≡ HM.Just kd) oc → In oc (fiStk so t c kd ++ fiGot so t c kd) → In oc (fiStk so t c kd)
      inL kd hk oc oi = subst (In oc) (trans (cong (fiStk so t c kd ++_) (Call.gotNil k r e g t c xs tv σ kd hk ve h1 stc sa)) (app-nil (fiStk so t c kd))) oi

      bySlot2 : ∀ (r′ : C1) → FrameFits sE (HT.fst r′) → FrameSp sE (HT.fst r′) → ∀ gr′ → In gr′ (HT.fst r′) → ∀ d → d ℕ.< nB (rgW gr′)
              → y ≡ baseOf sE gr′ ℕ.+ d → ∀ cw → eqI (HT.fst cw) (rgOff gr′) ≡ True → eqW (HT.snd cw) (rgW gr′) ≡ True
              → ∀ kd (hk : depthOf xs ≡ HM.Just kd)
              → Σ (Integer HT.× Reg) (λ oc → In oc (fiStk so t c kd ++ fiGot so t c kd) × (pOC cw oc ≡ True)) → ⊥
      bySlot2 r′ ffc fsp gr′ gi d lt yd cw pa pw kd hk (oc , oi , pq) =
        slotIn kd hk oc (inL kd hk oc oi) d
          (subst (λ w → d ℕ.< nB w) (sym (trans (eqW-sound (regW (HT.snd oc)) (HT.snd cw) (&&-r _ _ pq)) (eqW-sound (HT.snd cw) (rgW gr′) pw))) lt)
          (trans yd (cong (ℕ._+ d) (sym
             (trans (sym (Call.SlotF.sf-at (Call.slotF k r e g t c xs tv σ kd hk ve h1 stc sa oc (inL kd hk oc oi))))
                    (trans (cong (λ q → mod2 PP.spW (+ sE ℤ.+ q))
                                 (trans (jinj (trans (sym (Call.SlotF.sf-no (Call.slotF k r e g t c xs tv σ kd hk ve h1 stc sa oc (inL kd hk oc oi))))
                                                     (mJ _ _ (&&-l _ _ pq))))
                                        (eqI-ok′ _ _ pa)))
                           (trans (cong (mod2 PP.spW) (proj₁ ffc gr′ gi))
                                  (mod2-id PP.spW (NP.<-≤-trans (NP.≤-<-trans (NP.m≤m+n (baseOf sE gr′) d) (NP.+-monoʳ-< (baseOf sE gr′) lt)) (fsp gr′ gi)))))))))

      bySlot : ∀ (r′ : C1) → case1 tv ≡ HM.Just r′ → FrameFits sE (HT.fst r′) → FrameSp sE (HT.fst r′) → ∀ gr′ → In gr′ (HT.fst r′) → ∀ d → d ℕ.< nB (rgW gr′)
             → y ≡ baseOf sE gr′ ℕ.+ d → ∀ cw → In cw (own (+ tv))
             → eqI (HT.fst cw) (rgOff gr′) ≡ True → eqW (HT.snd cw) (rgW gr′) ≡ True → (m : HM.Maybe Integer) → depthOf xs ≡ m → ⊥
      bySlot r′ em ffc fsp gr′ gi d lt yd cw ci pa pw HM.Nothing hk = nil-in (subst (In cw) (noOwnE r′ em hk) ci)
      bySlot r′ em ffc fsp gr′ gi d lt yd cw ci pa pw (HM.Just kd) hk =
        bySlot2 r′ ffc fsp gr′ gi d lt yd cw pa pw kd hk
          (any-in (pOC cw) (fiStk so t c kd ++ fiGot so t c kd)
             (all-in (coversOwn (fiStk so t c kd ++ fiGot so t c kd)) (own (+ tv))
                (all-in (λ e′ → all (coversOwn (fiStk so t c kd ++ fiGot so t c kd)) (own e′)) (callTargets pointed t) (covers kd hk) (tin r′ em)) ci))

      -- no callee region holds y (above the base, in no caller region)
      noIn3 : ∀ (r′ : C1) (em′ : case1 tv ≡ HM.Just r′) → FrameFits sE (HT.fst r′) → FrameSp sE (HT.fst r′)
            → ∀ gr′ → In gr′ (HT.fst r′) → ∀ d → d ℕ.< nB (rgW gr′) → y ≡ baseOf sE gr′ ℕ.+ d
            → Σ (Integer HT.× W) (λ cw → In cw (fiOwn (HT.fst (HT.snd r′))) × ((eqI (HT.fst cw) (rgOff gr′) && eqW (HT.snd cw) (rgW gr′)) ≡ True)) → ⊥
      noIn3 r′ em′ ffc fsp gr′ gi d lt yd (cw , ci , pm) =
        bySlot r′ em′ ffc fsp gr′ gi d lt yd cw (subst (In cw) (ownEq tv r′ em′) ci) (&&-l _ _ pm) (&&-r (eqI (HT.fst cw) (rgOff gr′)) _ pm) (depthOf xs) refl

      noIn2 : ∀ (r′ : C1) (em′ : case1 tv ≡ HM.Just r′) → FrameFits sE (HT.fst r′) → FrameDisc sE (mod2 PP.spW cbP) (HT.fst r′)
            → aboveB cbP y ≡ True → ∀ gr′ → In gr′ (HT.fst r′) → ∀ d → d ℕ.< nB (rgW gr′) → y ≡ baseOf sE gr′ ℕ.+ d
            → (b : Bool) → localAt (rgOff gr′) (bytesOf (rgW gr′)) ≡ b → ⊥
      noIn2 r′ em′ ffc (lb , fsp) ab gr′ gi d lt yd True eb =
        in-out (baseOf sE gr′) (nB (rgW gr′)) d y lt yd (apartOwn (baseOf sE gr′) (nB (rgW gr′)) (mod2 PP.spW cbP) y (lb gr′ gi eb) ab)
      noIn2 r′ em′ ffc (lb , fsp) ab gr′ gi d lt yd False eb =
        noIn3 r′ em′ ffc fsp gr′ gi d lt yd
          (any-in (λ cw → eqI (HT.fst cw) (rgOff gr′) && eqW (HT.snd cw) (rgW gr′)) (fiOwn (HT.fst (HT.snd r′)))
                  (or-F-l _ _ eb (or-own tv r′ em′ gr′ gi)))

      noIn : ∀ (r′ : C1) (em′ : case1 tv ≡ HM.Just r′) → FrameFits sE (HT.fst r′) → FrameDisc sE (mod2 PP.spW cbP) (HT.fst r′)
           → aboveB cbP y ≡ True → ∀ gr′ → In gr′ (HT.fst r′) → Inside (+ y ℤ.- + sE) 1 gr′ → ⊥
      noIn r′ em′ ffc fd ab gr′ gi iv =
        noIn2 r′ em′ ffc fd ab gr′ gi (in-d iv) (subst (ℕ._≤ nB (rgW gr′)) (NP.+-comm (in-d iv) 1) (in-le iv))
              (at-base sE (baseOf sE gr′) gr′ (+ y ℤ.- + sE) (in-d iv) y (proj₁ ffc gr′ gi) (in-at iv) (zback (+ sE) (+ y)))
              (localAt (rgOff gr′) (bytesOf (rgW gr′))) refl

      inF : ∀ (r′ : C1) (em′ : case1 tv ≡ HM.Just r′) → FrameFits sE (HT.fst r′) → FrameDisc sE (mod2 PP.spW cbP) (HT.fst r′)
          → aboveB cbP y ≡ True → ∀ gr′ → In gr′ (HT.fst r′) → (b : Bool) → inside (+ y ℤ.- + sE) (+ 1) gr′ ≡ b → inside (+ y ℤ.- + sE) (+ 1) gr′ ≡ False
      inF r′ em′ ffc fd ab gr′ gi True  h = ⊥-elim (noIn r′ em′ ffc fd ab gr′ gi (inside-ok (+ y ℤ.- + sE) 1 gr′ h))
      inF r′ em′ ffc fd ab gr′ gi False h = h

      ownM : (m : HM.Maybe C1) → case1 tv ≡ m
           → (∀ r′ → case1 tv ≡ HM.Just r′ → FrameFits sE (HT.fst r′) × FrameDisc sE (mod2 PP.spW cbP) (HT.fst r′))
           → aboveB cbP y ≡ True → HM.maybe False (λ r′ → isJust (regionAt (HT.fst r′) (+ y ℤ.- + sE) (+ 1))) m ≡ False
      ownM HM.Nothing    em FC ab = refl
      ownM (HM.Just r′) em FC ab =
        cong isJust (ra-nothing (HT.fst r′) (+ y ℤ.- + sE) (+ 1)
          (λ gr′ gi → inF r′ em (proj₁ (FC r′ em)) (proj₂ (FC r′ em)) ab gr′ gi (inside (+ y ℤ.- + sE) (+ 1) gr′) refl))

    -- the lemma, of a call's CallAt
    ownO-at : ∀ {k r g t c′ xs tv c σ args avs τ args′ avs′} → case1 k ≡ HM.Just r
            → CallAt (HM.Just r) k g (t , c′ , xs) tv c σ args avs τ args′ avs′
            → (∀ r′ → case1 tv ≡ HM.Just r′ → FrameFits (PP.entrySp σ args avs c) (HT.fst r′)
                                             × FrameDisc (PP.entrySp σ args avs c) (mod2 PP.spW (PP.callerBase σ args avs)) (HT.fst r′))
            → ∀ y → aboveB (PP.callerBase σ args avs) y ≡ True
            → (∀ gr → In gr (HT.fst r) → (y ℕ.< baseOf (s0g g) gr) ⊎ (baseOf (s0g g) gr ℕ.+ nB (rgW gr) ℕ.≤ y))
            → ownRegion tv (PP.entrySp σ args avs c) y ≡ False
    ownO-at {k} {r} {g} {t} {c′} {xs} {tv} {c} {σ} e (stc , refl , (ff , sa , ck , slin , tin , _) , (ds , R) , ve , ve′ , h1 , h2 , refl , refl , refl , refl) FC y ab o =
      OW.ownM k r e g t c xs tv σ ve h1 stc sa ff slin tin y o (case1 tv) refl FC ab

