-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
--
-- (Not --safe: it reads Anamorph.Flow.Frame.Slots, which agda2hs compiles.)
--
-- framePass's step 3 linked (Link.agda): a callee's entry, the state the
-- output's callee starts from and its relation to the input's.
-- (cp: the memory cell's bits less one, Flow.Sem's Floats' cellP)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕC
import Data.Integer.Base as ℤC
open import Data.Bool.Base using (Bool)

module Anamorph.Flow.Frame.Slots.Link.Entry (cp : ℕ) (dn : Bool) where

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
open import Anamorph.Flow.Target using (isSlot; lcClobbers; lcOverlaps; lcSigs; LiveCfg; params)
open import Anamorph.Flow.Sem using (St; regs; bytes; Floats; RegFile)
open import Anamorph.Flow.Sem.Prog hiding (depthOf)
open import Anamorph.Flow.Frame.Sp using (SpCfg)
open import Anamorph.Flow.Frame.Slots (ℤC.+_ (ℕC.suc cp)) dn
open import Anamorph.Flow.Frame.Slots.Link.Out cp dn using (rwFrOf; ClosedOut)
open import Anamorph.Flow.Frame.Slots.Expr cp dn using (module SRDef)
open import Anamorph.Flow.Frame.Slots.Stale cp dn using (module StaleE)
open import Anamorph.Flow.Sem.Prog using (realArgs; ext)
open import Anamorph.Flow.Sem using (callGs; callGv; module Results)
open import Anamorph.Prim.Names.Maps using (lookup-in)
open import Anamorph.Prim.Names.Member using (_∉N_; In; in-here; in-there)
open import Data.Maybe.Base using (just)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥)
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
open import Anamorph.Flow.Frame.Slots.Check cp dn using (nsp-of; gpos-of; uniq-of; module At)
open import Anamorph.Flow.Frame.Slots.Expr cp dn using (accIdx)
open import Anamorph.Flow.Frame.Slots.Run cp dn using (module RunAcc)
open import Anamorph.Flow.Frame.Slots.Stale cp dn using (module StaleP; module Keep; module StaleS)
open import Data.Empty using (⊥-elim)
import Data.Nat.Properties as NP
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (subst; sym; trans; cong; cong₂)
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

module SlotsEntry (cfg : LiveCfg) (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (pd : pDown P ≡ dn) (E : Env cp) (progP : List Func) (sc : SpCfg)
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

  -- the register file's and the convention's, of the regions' names (Link's
  -- Premised)
  module Prem
    (ovV   : ∀ tv r → case1 tv ≡ HM.Just r → ∀ g m → In g (HT.fst r) → (m ≡ rgName g → ⊥) → m ∉N lcOverlaps cfg (rgName g))
    (fitsV : ∀ tv r → case1 tv ≡ HM.Just r → ∀ g → In g (HT.fst r) → RegFile.Fits (RFof tv) (rgVar g))
    (sigNV : ∀ tv r → case1 tv ≡ HM.Just r → ∀ t ps p → sigAt (lcSigs cfg) t ≡ HM.Just ps → In p (params ps) → ∀ g → In g (HT.fst r) → (regName p ≡ rgName g → ⊥))
    (pfresh : ∀ tv r → case1 tv ≡ HM.Just r → ∀ g → In g (HT.fst r) → ProtoNm (rgName g) → ⊥)
    (spNS : isSlot (regName (pSp P)) ≡ False)
    (lkNS : ∀ l → pLink P ≡ HM.Just l → isSlot (regName l) ≡ False)
    (mdNS : ∀ m v → In (m HT., v) (pModes P) → isSlot (regName m) ≡ False) where

    -- ---------------------------------------------------------------------------
    -- A callee's entry

    or-l : ∀ (a b : Bool) → (a || b) ≡ False → a ≡ False
    or-l False b _ = refl

    -- the call's base and entry stack pointer, from registers alike at sp
    -- and sp0
    cb-eq : ∀ {σ τ} args avs → regs τ (regName (pSp P)) ≡ regs σ (regName (pSp P)) → regs τ sp0Name ≡ regs σ sp0Name
          → PQ.callerBase τ args avs ≡ PP.callerBase σ args avs
    cb-eq {σ} {τ} args avs hs h0 = cong₂ (λ a b → HM.maybe a (λ d → b ℤ.+ s64 d) (depthP args avs)) hs h0

    es-eq : ∀ {σ τ} args avs c → regs τ (regName (pSp P)) ≡ regs σ (regName (pSp P)) → regs τ sp0Name ≡ regs σ sp0Name
          → PQ.entrySp τ args avs c ≡ PP.entrySp σ args avs c
    es-eq {σ} {τ} args avs c hs h0 =
      cong (λ b → mod2 PP.spW (DB.if pDown P then b ℤ.- + pPush P c else b ℤ.+ + pPush P c)) (cb-eq {σ} {τ} args avs hs h0)

    -- the entry memory, pointwise in the caller's
    em-at : ∀ tv args avs c s (μ μ′ : ℕ → ℤ) a → μ a ≡ μ′ a
          → PP.putSlots s args avs (DB.if 0 ℕ.<ᵇ pPush P c then storeAt cp (ℕ.suc cp ℕ.* pPush P c) (PP.raAt c s) (raOf E tv) μ else μ) a
          ≡ PP.putSlots s args avs (DB.if 0 ℕ.<ᵇ pPush P c then storeAt cp (ℕ.suc cp ℕ.* pPush P c) (PP.raAt c s) (raOf E tv) μ′ else μ′) a
    em-at tv args avs c s μ μ′ a h = ps-pt PP.spW s args avs _ _ a (push-pt (0 ℕ.<ᵇ pPush P c) (ℕ.suc cp ℕ.* pPush P c) (PP.raAt c s) (raOf E tv) μ μ′ a h)

    em-pt : ∀ tv args avs c σ τ a → PQ.entrySp τ args avs c ≡ PP.entrySp σ args avs c → bytes τ a ≡ bytes σ a
          → PQ.enterMem tv τ args avs c a ≡ PP.enterMem tv σ args avs c a
    em-pt tv args avs c σ τ a e h =
      subst (λ s → PP.putSlots s args avs (DB.if 0 ℕ.<ᵇ pPush P c then storeAt cp (ℕ.suc cp ℕ.* pPush P c) (PP.raAt c s) (raOf E tv) (bytes τ) else bytes τ) a ≡ PP.enterMem tv σ args avs c a)
            (sym e) (em-at tv args avs c (PP.entrySp σ args avs c) (bytes τ) (bytes σ) a h)

    em-hb : ∀ tv args avs c σ → PP.HoldsBytes σ → ∀ a → PP.enterMem tv σ args avs c a ≡ + mod2 (ℕ.suc cp) (PP.enterMem tv σ args avs c a)
    em-hb tv args avs c σ hb =
      ps-hb PP.spW (PP.entrySp σ args avs c) args avs _ (push-hb (0 ℕ.<ᵇ pPush P c) (ℕ.suc cp ℕ.* pPush P c) (PP.raAt c (PP.entrySp σ args avs c)) (raOf E tv) (bytes σ) hb)

    hb-at : ∀ (σi : St) (μ : ℕ → ℤ) → (∀ a → bytes σi a ≡ μ a) → (∀ a → μ a ≡ + mod2 (ℕ.suc cp) (μ a)) → PP.HoldsBytes σi
    hb-at σi μ eb h a = trans (eb a) (trans (h a) (cong (λ z → + mod2 (ℕ.suc cp) z) (sym (eb a))))

    -- the arguments read alike from the same registers, whatever memory
    args-st : ∀ gs vs (σ : St) (μ : ℕ → ℤ) → PP.ArgsIn gs vs σ → PQ.ArgsIn gs vs (st (regs σ) μ)
    args-st (g ∷ gs) (v ∷ vs) σ μ (h , r) = h , args-st gs vs σ μ r
    args-st (g ∷ gs) []       σ μ h       = tt
    args-st []       _        σ μ h       = tt

    -- from one of (2) to one of (2): the same registers, the output's memory
    ent22 : ∀ {k g x tv args avs c σ τ σi} → Alike k (Dof g) σ τ → PP.Enter tv σ args avs c σi
          → Σ St (λ τi → PQ.Enter tv τ args avs c τi × EntryAt HM.Nothing tv (enterG k g x tv σ args avs c) σi τi)
    ent22 {k} {g} {x} {tv} {args} {avs} {c} {σ} {τ} {σi} A (eb , ok , ai , rs , r0 , li , mi , ps) =
      st (regs σi) (PQ.enterMem tv τ args avs c) ,
      ((λ _ → refl) , ok , args-st args avs σi (PQ.enterMem tv τ args avs c) ai ,
       subst (λ z → PQ.ReadsAs (pSp P) z σi) (sym (es-eq {σ} {τ} args avs c (StaleE.a-regs A _ spNS) (StaleE.a-regs A _ refl))) rs ,
       subst (λ z → PQ.ReadsAs PQ.sp0R z σi) (sym (es-eq {σ} {τ} args avs c (StaleE.a-regs A _ spNS) (StaleE.a-regs A _ refl))) r0 , li , mi ,
       subst (λ z → pStack P z ≡ True) (sym (es-eq {σ} {τ} args avs c (StaleE.a-regs A _ spNS) (StaleE.a-regs A _ refl))) ps) ,
      (StaleE.alike (λ _ _ → refl)
         (λ a d → trans (em-pt tv args avs c σ τ a (es-eq {σ} {τ} args avs c (StaleE.a-regs A _ spNS) (StaleE.a-regs A _ refl)) (StaleE.a-mem A a (or-l (Dof g a) _ d))) (sym (eb a)))
         (hb-at σi (PP.enterMem tv σ args avs c) eb (em-hb tv args avs c σ (StaleE.a-hbσ A)))
         (em-hb tv args avs c τ (StaleE.a-hbτ A)) ok ok , r0)

    -- ---------------------------------------------------------------------------
    -- A callee of (1)'s entry: its regions' variables hold their bytes

    putVars : ℕ → List Region → (Region → ℕ) → St → (Name → ℤ) → (Name → ℤ)
    putVars tv []       bs σ ρ = ρ
    putVars tv (g ∷ gs) bs σ ρ = RegFile.write (RFof tv) (rgVar g) (regionV (bytes σ) (bs g) (nB (rgW g))) (putVars tv gs bs σ ρ)

    pv-ok : ∀ tv gs bs σ ρ → PP.OkAt tv ρ → PP.OkAt tv (putVars tv gs bs σ ρ)
    pv-ok tv []       bs σ ρ o = o
    pv-ok tv (g ∷ gs) bs σ ρ o = RegFile.write-ok (RFof tv) (rgVar g) _ (putVars tv gs bs σ ρ) (pv-ok tv gs bs σ ρ o)

    -- a name no variable's: as it was
    pv-frame : ∀ tv r → case1 tv ≡ HM.Just r → ∀ gs → (∀ g → In g gs → In g (HT.fst r)) → ∀ bs σ ρ n
             → (∀ g → In g gs → n ≡ rgName g → ⊥) → putVars tv gs bs σ ρ n ≡ ρ n
    pv-frame tv r e []       sub bs σ ρ n ne = refl
    pv-frame tv r e (g ∷ gs) sub bs σ ρ n ne =
      trans (RegFile.frame (RFof tv) (rgVar g) _ (putVars tv gs bs σ ρ) n (ovV tv r e g n (sub g in-here) (ne g in-here)))
            (pv-frame tv r e gs (λ h i → sub h (in-there i)) bs σ ρ n (λ h i → ne h (in-there i)))

    rv< : ∀ μ A w → 0 ℕ.< nB w → regionV μ A (nB w) ℕ.< 2 ℕ.^ bits w
    rv< μ A w pos = subst (λ z → regionV μ A (nB w) ℕ.< 2 ℕ.^ z) (sym (bits-nB w pos)) (sumB-lt (λ i → byteN μ (A ℕ.+ i)) (nB w) (λ i → regB< μ A i))

    mutual
      -- each variable: its region's bytes
      pv-read : ∀ tv r → case1 tv ≡ HM.Just r → (∀ g → In g (HT.fst r) → 0 ℕ.< nB (rgW g))
              → (∀ g h → In g (HT.fst r) → In h (HT.fst r) → rgName g ≡ rgName h → g ≡ h)
              → ∀ gs → (∀ g → In g gs → In g (HT.fst r)) → ∀ bs σ ρ → PP.OkAt tv ρ → ∀ g → In g gs
              → mod2 (bits (rgW g)) (putVars tv gs bs σ ρ (rgName g)) ≡ regionV (bytes σ) (bs g) (nB (rgW g))
      pv-read tv r e pos uq (h ∷ gs) sub bs σ ρ o g in-here =
        RegFile.write-read (RFof tv) (rgVar h) _ (putVars tv gs bs σ ρ) (pv-ok tv gs bs σ ρ o) (fitsV tv r e h (sub h in-here)) (rv< (bytes σ) (bs h) (rgW h) (pos h (sub h in-here)))
      pv-read tv r e pos uq (h ∷ gs) sub bs σ ρ o g (in-there i) = pv-there tv r e pos uq h gs sub bs σ ρ o g i (rgName g HP.== rgName h) refl

      pv-there : ∀ tv r → case1 tv ≡ HM.Just r → (∀ g → In g (HT.fst r) → 0 ℕ.< nB (rgW g))
               → (∀ g h → In g (HT.fst r) → In h (HT.fst r) → rgName g ≡ rgName h → g ≡ h)
               → ∀ h gs → (∀ g → In g (h ∷ gs) → In g (HT.fst r)) → ∀ bs σ ρ → PP.OkAt tv ρ → ∀ g → In g gs → (b : Bool) → (rgName g HP.== rgName h) ≡ b
               → mod2 (bits (rgW g)) (putVars tv (h ∷ gs) bs σ ρ (rgName g)) ≡ regionV (bytes σ) (bs g) (nB (rgW g))
      pv-there tv r e pos uq h gs sub bs σ ρ o g i True q =
        subst (λ k → mod2 (bits (rgW k)) (putVars tv (h ∷ gs) bs σ ρ (rgName k)) ≡ regionV (bytes σ) (bs k) (nB (rgW k)))
              (sym (uq g h (sub g (in-there i)) (sub h in-here) (eqS (rgName g) (rgName h) q)))
              (pv-read tv r e pos uq (h ∷ gs) sub bs σ ρ o h in-here)
      pv-there tv r e pos uq h gs sub bs σ ρ o g i False q =
        trans (cong (mod2 (bits (rgW g))) (RegFile.frame (RFof tv) (rgVar h) _ (putVars tv gs bs σ ρ) (rgName g)
                                             (ovV tv r e h (rgName g) (sub h in-here) (λ x → magic (neqS (rgName g) (rgName h) (cong not q) (sym x))))))
              (pv-read tv r e pos uq gs (λ k j → sub k (in-there j)) bs σ ρ o g i)

    -- ---------------------------------------------------------------------------
    -- From one of (2) to one of (1)

    -- a register reads alike where the registers agree at its name
    ra-tr : ∀ r v (σ τ : St) → regs τ (regName r) ≡ regs σ (regName r) → PP.ReadsAs r v σ → PQ.ReadsAs r v τ
    ra-tr r v σ τ e h = trans (cong (mod2 (bits (regW r))) e) h

    if-tr : ∀ (b : Bool) {X Y : Set} → (X → Y) → DB.if b then ⊤ else X → DB.if b then ⊤ else Y
    if-tr True  f h = tt
    if-tr False f h = f h

    args-tr : ∀ gs vs (σ τ : St) → (∀ g → In g gs → regs τ (regName g) ≡ regs σ (regName g)) → PP.ArgsIn gs vs σ → PQ.ArgsIn gs vs τ
    args-tr (g ∷ gs) (v ∷ vs) σ τ e (h , r) =
      if-tr (regName g HP.== primStringToList "@sp") (ra-tr g v σ τ (e g in-here)) h , args-tr gs vs σ τ (λ g′ i → e g′ (in-there i)) r
    args-tr (g ∷ gs) []       σ τ e h = tt
    args-tr []       _        σ τ e h = tt

    li-tr : ∀ (m : HM.Maybe Reg) v (σ τ : St) → (∀ l → m ≡ HM.Just l → regs τ (regName l) ≡ regs σ (regName l))
          → HM.maybe ⊤ (λ l → PP.ReadsAs l v σ) m → HM.maybe ⊤ (λ l → PQ.ReadsAs l v τ) m
    li-tr HM.Nothing  v σ τ e h = tt
    li-tr (HM.Just l) v σ τ e h = ra-tr l v σ τ (e l refl) h

    -- a name none of a function's regions'
    FreshV : C1 → String → Set
    FreshV r n = ∀ g → In g (HT.fst r) → n ≡ rgName g → ⊥

    inm-th : ∀ (a : Reg) x xs → Σ Arg (λ y → In y xs × (a ≡ argReg y)) → Σ Arg (λ y → In y (x ∷ xs) × (a ≡ argReg y))
    inm-th a x xs (y , i , e) = y , in-there i , e

    inm : ∀ (a : Reg) xs → In a (HP.map argReg xs) → Σ Arg (λ y → In y xs × (a ≡ argReg y))
    inm _ (x ∷ xs) in-here      = x , in-here , refl
    inm a (x ∷ xs) (in-there i) = inm-th a x xs (inm a xs i)

    af-or : ∀ tv r → case1 tv ≡ HM.Just r → ∀ xs → ArgsFresh xs → ∀ a
          → In a (HP.map argReg xs) ⊎ ParamOf (sigAt (lcSigs cfg) tv) a → FreshV r (regName a)
    af-or tv r e xs af a (inj₁ i) g gi q =
      af (proj₁ (inm a xs i)) (proj₁ (proj₂ (inm a xs i))) tv r e g gi (trans (cong regName (sym (proj₂ (proj₂ (inm a xs i))))) q)
    af-or tv r e xs af a (inj₂ (ps , (es , i))) g gi q = sigNV tv r e tv ps a es i g gi q

    -- the callee's state: the caller's input registers at entry, its
    -- region variables written with their bytes; the output's memory
    τ21 : ℕ → C1 → St → St → List Reg → List ℕ → Conv → St → St
    τ21 tv r σ τ args avs c σi =
      st (putVars tv (HT.fst r) (baseOf (PP.entrySp σ args avs c)) σi (regs σi)) (PQ.enterMem tv τ args avs c)

    fv21 : ∀ tv r → case1 tv ≡ HM.Just r → ∀ σ τ args avs c σi n → FreshV r n → regs (τ21 tv r σ τ args avs c σi) n ≡ regs σi n
    fv21 tv r e σ τ args avs c σi n f =
      pv-frame tv r e (HT.fst r) (λ h i → i) (baseOf (PP.entrySp σ args avs c)) σi (regs σi) n f

    ent21 : ∀ {k g x tv args avs c σ τ σi} r → (e : case1 tv ≡ HM.Just r) → ∀ xs ve → ArgsFresh xs → args ≡ callGs cfg tv xs ve
          → Alike k (Dof g) σ τ → PP.Enter tv σ args avs c σi
          → Σ St (λ τi → PQ.Enter tv τ args avs c τi × EntryAt (HM.Just r) tv (enterG k g x tv σ args avs c) σi τi)
    ent21 {k} {g} {x} {tv} {args} {avs} {c} {σ} {τ} {σi} r e xs ve af ea A (eb , ok , ai , rs , r0 , li , mi , ps) =
      τ21 tv r σ τ args avs c σi ,
      ((λ _ → refl) , pv-ok tv (HT.fst r) _ σi (regs σi) ok ,
       args-tr args avs σi (τ21 tv r σ τ args avs c σi)
               (λ a i → fv21 tv r e σ τ args avs c σi (regName a)
                          (af-or tv r e xs af a (callRegs-in (sigAt (lcSigs cfg) tv) (HP.map argReg xs) ve a (subst (In a) ea i)))) ai ,
       subst (λ z → PQ.ReadsAs (pSp P) z (τ21 tv r σ τ args avs c σi)) (sym (es-eq {σ} {τ} args avs c (StaleE.a-regs A _ spNS) (StaleE.a-regs A _ refl)))
             (ra-tr (pSp P) _ σi (τ21 tv r σ τ args avs c σi) (fv21 tv r e σ τ args avs c σi _ (λ h hi q → pfresh tv r e h hi (inj₁ (sym q)))) rs) ,
       subst (λ z → PQ.ReadsAs PQ.sp0R z (τ21 tv r σ τ args avs c σi)) (sym (es-eq {σ} {τ} args avs c (StaleE.a-regs A _ spNS) (StaleE.a-regs A _ refl)))
             (ra-tr PQ.sp0R _ σi (τ21 tv r σ τ args avs c σi)
                    (fv21 tv r e σ τ args avs c σi _ (λ h hi q → nsp-of (fBlocks (proj₁ (c1-rok tv r e))) (HT.fst r) h (proj₂ (proj₂ (c1-rok tv r e))) hi (sym q))) r0) ,
       li-tr (pLink P) (raOf E tv) σi (τ21 tv r σ τ args avs c σi)
             (λ l el → fv21 tv r e σ τ args avs c σi _
                         (λ h hi q → pfresh tv r e h hi (inj₂ (inj₁ (subst (λ m → HM.maybe ⊥ (λ l′ → rgName h ≡ regName l′) m) (sym el) (sym q)))))) li ,
       (λ r′ v i → ra-tr r′ v σi (τ21 tv r σ τ args avs c σi)
                     (fv21 tv r e σ τ args avs c σi _ (λ h hi q → pfresh tv r e h hi (inj₂ (inj₂ (r′ , v , i , sym q))))) (mi r′ v i)) ,
       subst (λ z → pStack P z ≡ True) (sym (es-eq {σ} {τ} args avs c (StaleE.a-regs A _ spNS) (StaleE.a-regs A _ refl))) ps) ,
      (SRDef.sr
         (λ n nv ns → fv21 tv r e σ τ args avs c σi n nv)
         (λ y d → trans (em-pt tv args avs c σ τ y (es-eq {σ} {τ} args avs c (StaleE.a-regs A _ spNS) (StaleE.a-regs A _ refl)) (StaleE.a-mem A y (or-l (Dof g y) _ (proj₂ d)))) (sym (eb y)))
         (λ h hi _ → pv-read tv r e (λ h′ i′ → gpos-of (fBlocks (proj₁ (c1-rok tv r e))) (HT.fst r) h′ (proj₂ (proj₂ (c1-rok tv r e))) i′)
                              (uniq-of (HT.fst r) (&&-l (regionsApart (HT.fst r)) _ (proj₂ (proj₂ (c1-rok tv r e)))))
                              (HT.fst r) (λ h′ i′ → i′) (baseOf (PP.entrySp σ args avs c)) σi (regs σi) ok h hi)
         (λ h hi j lt → hb-at σi (PP.enterMem tv σ args avs c) eb (em-hb tv args avs c σ (StaleE.a-hbσ A)) _)
         ok (pv-ok tv (HT.fst r) _ σi (regs σi) ok)
         (hb-at σi (PP.enterMem tv σ args avs c) eb (em-hb tv args avs c σ (StaleE.a-hbσ A)))
         (em-hb tv args avs c τ (StaleE.a-hbτ A)) , r0)

    -- ---------------------------------------------------------------------------
    -- From one of (1): what is left to prove (the parameters), and from it
    -- the entry, of every case

    -- (a record: its indices found again from a value's type)
    record Call1 (k : ℕ) (r : C1) (g : G) (t : Expr) (c′ : Conv) (xs : List Arg) (tv : ℕ) (c : Conv)
                 (σ : St) (args : List Reg) (avs : List ℕ) (τ : St) (args′ : List Reg) (avs′ : List ℕ) : Set where
      constructor call1
      field un1 : CallAt (HM.Just r) k g (t , c′ , xs) tv c σ args avs τ args′ avs′

    module FramedCaller
      -- the callee's entry stack pointer, the same
      (entry-sp : ∀ {k r g t c′ xs tv c σ args avs τ args′ avs′} → case1 k ≡ HM.Just r → Call1 k r g t c′ xs tv c σ args avs τ args′ avs′
           → PQ.entrySp τ args′ avs′ c ≡ PP.entrySp σ args avs c)
      -- the callee's entry memory, alike but on the callee's stale set
      (entry-mem : ∀ {k r g t c′ xs tv c σ args avs τ args′ avs′} → case1 k ≡ HM.Just r → Call1 k r g t c′ xs tv c σ args avs τ args′ avs′
           → ∀ a → Dof (enterG k g (t , c′ , xs) tv σ args avs c) a ≡ False → PQ.enterMem tv τ args′ avs′ c a ≡ PP.enterMem tv σ args avs c a)
      -- the callee's registers: the input's callee's but on slot names,
      -- each slot argument read as passed
      (entry-regs : ∀ {k r g t c′ xs tv c σ args avs τ args′ avs′} → case1 k ≡ HM.Just r → Call1 k r g t c′ xs tv c σ args avs τ args′ avs′
           → (σi : St) → PP.OkAt tv (regs σi) → PP.ArgsIn args avs σi
           → Σ (Name → ℤ) (λ ρ → PP.OkAt tv ρ × ((∀ n → isSlot n ≡ False → ρ n ≡ regs σi n) × (∀ μ → PQ.ArgsIn args′ avs′ (st ρ μ)))))
      -- a callee of (1): its arguments read as passed once its regions'
      -- variables are written (a slot argument of a region's name is that
      -- region's bytes)
      (entry-args : ∀ {k r r′ g t c′ xs tv c σ args avs τ args′ avs′ σi} → case1 k ≡ HM.Just r → case1 tv ≡ HM.Just r′
            → Call1 k r g t c′ xs tv c σ args avs τ args′ avs′ → PP.Enter tv σ args avs c σi
            → ∀ (ρ : Name → ℤ) → PP.OkAt tv ρ → (∀ μ → PQ.ArgsIn args′ avs′ (st ρ μ))
            → PQ.ArgsIn args′ avs′ (st (putVars tv (HT.fst r′) (baseOf (PP.entrySp σ args avs c)) σi ρ) (PQ.enterMem tv τ args′ avs′ c))) where

      sr-of : ∀ {k r g t c′ xs tv c σ args avs τ args′ avs′} → Call1 k r g t c′ xs tv c σ args avs τ args′ avs′
            → Σ (List String) (λ ds → SRk k (HT.fst r) (s0g g) (Dof g) ds σ τ)
      sr-of C = proj₁ (proj₂ (proj₂ (proj₂ (Call1.un1 C))))

      ρ1 : ∀ {k r g t c′ xs tv c σ args avs τ args′ avs′} → case1 k ≡ HM.Just r → Call1 k r g t c′ xs tv c σ args avs τ args′ avs′
         → (σi : St) → PP.OkAt tv (regs σi) → PP.ArgsIn args avs σi → Name → ℤ
      ρ1 e C σi ok ai = proj₁ (entry-regs e C σi ok ai)

      eq1 : ∀ {k r g t c′ xs tv c σ args avs τ args′ avs′} → (e : case1 k ≡ HM.Just r) → (C : Call1 k r g t c′ xs tv c σ args avs τ args′ avs′)
          → (σi : St) → (ok : PP.OkAt tv (regs σi)) → (ai : PP.ArgsIn args avs σi) → ∀ n → isSlot n ≡ False → ρ1 e C σi ok ai n ≡ regs σi n
      eq1 e C σi ok ai = proj₁ (proj₂ (proj₂ (entry-regs e C σi ok ai)))

      -- to one of (2): the input's callee's registers but on slot names
      ent12 : ∀ {k g t c′ xs tv args avs args′ avs′ c σ τ σi} r → (e : case1 k ≡ HM.Just r)
            → (C : Call1 k r g t c′ xs tv c σ args avs τ args′ avs′) → PP.Enter tv σ args avs c σi
            → Σ St (λ τi → PQ.Enter tv τ args′ avs′ c τi × EntryAt HM.Nothing tv (enterG k g (t , c′ , xs) tv σ args avs c) σi τi)
      ent12 {k} {g} {t} {c′} {xs} {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} {σi} r e C (eb , ok , ai , rs , r0 , li , mi , ps) =
        st (ρ1 e C σi ok ai) (PQ.enterMem tv τ args′ avs′ c) ,
        ((λ _ → refl) , proj₁ (proj₂ (entry-regs e C σi ok ai)) , proj₂ (proj₂ (proj₂ (entry-regs e C σi ok ai))) (PQ.enterMem tv τ args′ avs′ c) ,
         subst (λ z → PQ.ReadsAs (pSp P) z (st (ρ1 e C σi ok ai) (PQ.enterMem tv τ args′ avs′ c))) (sym (entry-sp e C))
               (ra-tr (pSp P) _ σi (st (ρ1 e C σi ok ai) (PQ.enterMem tv τ args′ avs′ c)) (eq1 e C σi ok ai _ spNS) rs) ,
         subst (λ z → PQ.ReadsAs PQ.sp0R z (st (ρ1 e C σi ok ai) (PQ.enterMem tv τ args′ avs′ c))) (sym (entry-sp e C))
               (ra-tr PQ.sp0R _ σi (st (ρ1 e C σi ok ai) (PQ.enterMem tv τ args′ avs′ c)) (eq1 e C σi ok ai _ refl) r0) ,
         li-tr (pLink P) (raOf E tv) σi (st (ρ1 e C σi ok ai) (PQ.enterMem tv τ args′ avs′ c)) (λ l el → eq1 e C σi ok ai _ (lkNS l el)) li ,
         (λ m v i → ra-tr m v σi (st (ρ1 e C σi ok ai) (PQ.enterMem tv τ args′ avs′ c)) (eq1 e C σi ok ai _ (mdNS m v i)) (mi m v i)) ,
         subst (λ z → pStack P z ≡ True) (sym (entry-sp e C)) ps) ,
        (StaleE.alike (λ n nn → eq1 e C σi ok ai n nn)
           (λ a d → trans (entry-mem e C a d) (sym (eb a)))
           (hb-at σi (PP.enterMem tv σ args avs c) eb (em-hb tv args avs c σ (SRDef.s-hbσ (proj₂ (sr-of C)))))
           (em-hb tv args′ avs′ c τ (SRDef.s-hbτ (proj₂ (sr-of C))))
           ok (proj₁ (proj₂ (entry-regs e C σi ok ai))) , r0)

      -- to one of (1): its regions' variables written over those
      τ11 : ∀ {k r g t c′ xs tv c σ args avs τ args′ avs′} → case1 k ≡ HM.Just r → (r′ : C1) → Call1 k r g t c′ xs tv c σ args avs τ args′ avs′
          → (σi : St) → PP.OkAt tv (regs σi) → PP.ArgsIn args avs σi → St
      τ11 {tv = tv} {c} {σ} {args} {avs} {τ} {args′} {avs′} e r′ C σi ok ai =
        st (putVars tv (HT.fst r′) (baseOf (PP.entrySp σ args avs c)) σi (ρ1 e C σi ok ai)) (PQ.enterMem tv τ args′ avs′ c)

      fv11 : ∀ {k r g t c′ xs tv c σ args avs τ args′ avs′} → (e : case1 k ≡ HM.Just r) → (r′ : C1) → case1 tv ≡ HM.Just r′
           → (C : Call1 k r g t c′ xs tv c σ args avs τ args′ avs′) → (σi : St) → (ok : PP.OkAt tv (regs σi)) → (ai : PP.ArgsIn args avs σi)
           → ∀ n → FreshV r′ n → isSlot n ≡ False → regs (τ11 e r′ C σi ok ai) n ≡ regs σi n
      fv11 {tv = tv} {c} {σ} {args} {avs} e r′ e′ C σi ok ai n f ns =
        trans (pv-frame tv r′ e′ (HT.fst r′) (λ h i → i) (baseOf (PP.entrySp σ args avs c)) σi (ρ1 e C σi ok ai) n f) (eq1 e C σi ok ai n ns)

      ent11 : ∀ {k g t c′ xs tv args avs args′ avs′ c σ τ σi} r r′ → (e : case1 k ≡ HM.Just r) → (e′ : case1 tv ≡ HM.Just r′)
            → (C : Call1 k r g t c′ xs tv c σ args avs τ args′ avs′) → PP.Enter tv σ args avs c σi
            → Σ St (λ τi → PQ.Enter tv τ args′ avs′ c τi × EntryAt (HM.Just r′) tv (enterG k g (t , c′ , xs) tv σ args avs c) σi τi)
      ent11 {k} {g} {t} {c′} {xs} {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} {σi} r r′ e e′ C (eb , ok , ai , rs , r0 , li , mi , ps) =
        τ11 e r′ C σi ok ai ,
        ((λ _ → refl) , pv-ok tv (HT.fst r′) _ σi (ρ1 e C σi ok ai) (proj₁ (proj₂ (entry-regs e C σi ok ai))) ,
         entry-args e e′ C (eb , ok , ai , rs , r0 , li , mi , ps) (ρ1 e C σi ok ai) (proj₁ (proj₂ (entry-regs e C σi ok ai))) (proj₂ (proj₂ (proj₂ (entry-regs e C σi ok ai)))) ,
         subst (λ z → PQ.ReadsAs (pSp P) z (τ11 e r′ C σi ok ai)) (sym (entry-sp e C))
               (ra-tr (pSp P) _ σi (τ11 e r′ C σi ok ai) (fv11 e r′ e′ C σi ok ai _ (λ h hi q → pfresh tv r′ e′ h hi (inj₁ (sym q))) spNS) rs) ,
         subst (λ z → PQ.ReadsAs PQ.sp0R z (τ11 e r′ C σi ok ai)) (sym (entry-sp e C))
               (ra-tr PQ.sp0R _ σi (τ11 e r′ C σi ok ai)
                      (fv11 e r′ e′ C σi ok ai _ (λ h hi q → nsp-of (fBlocks (proj₁ (c1-rok tv r′ e′))) (HT.fst r′) h (proj₂ (proj₂ (c1-rok tv r′ e′))) hi (sym q)) refl) r0) ,
         li-tr (pLink P) (raOf E tv) σi (τ11 e r′ C σi ok ai)
               (λ l el → fv11 e r′ e′ C σi ok ai _
                           (λ h hi q → pfresh tv r′ e′ h hi (inj₂ (inj₁ (subst (λ m → HM.maybe ⊥ (λ l′ → rgName h ≡ regName l′) m) (sym el) (sym q)))))
                           (lkNS l el)) li ,
         (λ m v i → ra-tr m v σi (τ11 e r′ C σi ok ai)
                      (fv11 e r′ e′ C σi ok ai _ (λ h hi q → pfresh tv r′ e′ h hi (inj₂ (inj₂ (m , v , i , sym q)))) (mdNS m v i)) (mi m v i)) ,
         subst (λ z → pStack P z ≡ True) (sym (entry-sp e C)) ps) ,
        (SRDef.sr
           (λ n nv ns → trans (pv-frame tv r′ e′ (HT.fst r′) (λ h i → i) (baseOf (PP.entrySp σ args avs c)) σi (ρ1 e C σi ok ai) n nv) (eq1 e C σi ok ai n ns))
           (λ y d → trans (entry-mem e C y (proj₂ d)) (sym (eb y)))
           (λ h hi _ → pv-read tv r′ e′ (λ h′ i′ → gpos-of (fBlocks (proj₁ (c1-rok tv r′ e′))) (HT.fst r′) h′ (proj₂ (proj₂ (c1-rok tv r′ e′))) i′)
                                (uniq-of (HT.fst r′) (&&-l (regionsApart (HT.fst r′)) _ (proj₂ (proj₂ (c1-rok tv r′ e′)))))
                                (HT.fst r′) (λ h′ i′ → i′) (baseOf (PP.entrySp σ args avs c)) σi (ρ1 e C σi ok ai) (proj₁ (proj₂ (entry-regs e C σi ok ai))) h hi)
           (λ h hi j lt → hb-at σi (PP.enterMem tv σ args avs c) eb (em-hb tv args avs c σ (SRDef.s-hbσ (proj₂ (sr-of C)))) _)
           ok (pv-ok tv (HT.fst r′) _ σi (ρ1 e C σi ok ai) (proj₁ (proj₂ (entry-regs e C σi ok ai))))
           (hb-at σi (PP.enterMem tv σ args avs c) eb (em-hb tv args avs c σ (SRDef.s-hbσ (proj₂ (sr-of C)))))
           (em-hb tv args′ avs′ c τ (SRDef.s-hbτ (proj₂ (sr-of C)))) , r0)

      -- the entry, by the caller's case and the callee's
      enterAt : ∀ {k g t c′ xs tv args avs args′ avs′ c σ τ σi} (m1 m2 : HM.Maybe C1) → case1 k ≡ m1 → case1 tv ≡ m2
              → CallAt m1 k g (t , c′ , xs) tv c σ args avs τ args′ avs′ → PP.Enter tv σ args avs c σi
              → Σ St (λ τi → PQ.Enter tv τ args′ avs′ c τi × EntryAt m2 tv (enterG k g (t , c′ , xs) tv σ args avs c) σi τi)
      enterAt {k} {g} {t} {c′} {xs} HM.Nothing HM.Nothing e1 e2 (A , (refl , refl) , sc , ve , ea) en =
        ent22 {k} {g} {t , c′ , xs} A en
      enterAt {k} {g} {t} {c′} {xs} HM.Nothing (HM.Just r′) e1 e2 (A , (refl , refl) , sc , ve , ea) en =
        ent21 {k} {g} {t , c′ , xs} r′ e2 xs ve (proj₁ (proj₁ sc)) ea A en
      enterAt {k} {g} {t} {c′} {xs} {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} (HM.Just r) HM.Nothing e1 e2 C en =
        ent12 r e1 (call1 {k} {r} {g} {t} {c′} {xs} {tv} {c} {σ} {args} {avs} {τ} {args′} {avs′} C) en
      enterAt {k} {g} {t} {c′} {xs} {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} (HM.Just r) (HM.Just r′) e1 e2 C en =
        ent11 r r′ e1 e2 (call1 {k} {r} {g} {t} {c′} {xs} {tv} {c} {σ} {args} {avs} {τ} {args′} {avs′} C) en

      enterR : ∀ {k g tv args avs args′ avs′ c σ τ σi x} → CallR k g x tv c σ args avs τ args′ avs′ → PP.Enter tv σ args avs c σi
             → Σ St (λ τi → PQ.Enter tv τ args′ avs′ c τi × EntryR tv (enterG k g x tv σ args avs c) σi τi)
      enterR {k} {g} {tv} {x = (t , c′ , xs)} C en = enterAt (case1 k) (case1 tv) refl refl C en
