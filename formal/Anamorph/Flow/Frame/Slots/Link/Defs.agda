-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
--
-- (Not --safe: it reads Anamorph.Flow.Frame.Slots, which agda2hs compiles.)
--
-- framePass's step 3 linked (Link.agda): the definitions, of the program
-- and of each relation at the calls.
-- (cp: the memory cell's bits less one, Flow.Sem's Floats' cellP)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕC
import Data.Integer.Base as ℤC
open import Data.Bool.Base using (Bool)

module Anamorph.Flow.Frame.Slots.Link.Defs (cp : ℕ) (dn : Bool) where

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
open import Anamorph.Prim using (leI; ltI; addI; eqI)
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


module SlotsDefs (cfg : LiveCfg) (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (pd : pDown P ≡ dn) (E : Env cp) (progP : List Func) (sc : SpCfg)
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

  -- a function of (1): its regions, lists and output blocks
  C1 : Set
  C1 = List Region HT.× (FrameIO HT.× List Block)

  -- step 3 of one function: checked and rewritten (opaque: the check is
  -- the extracted code, which the proofs read only through rwOf-def,
  -- never by evaluating it)
  opaque
    rwOf : Func → HM.Maybe (C1)
    rwOf f = HM.maybe HM.Nothing (λ gso → HM.maybe HM.Nothing (λ us → HM.Just (HT.fst gso HT., (HT.snd gso HT., us))) (slotsRewrite sc (HT.fst gso) (HT.snd gso) (fBlocks f))) (frOf f)

  opaque
    unfolding rwOf
    rwOf-def : ∀ f → rwOf f ≡ HM.maybe HM.Nothing (λ gso → HM.maybe HM.Nothing (λ us → HM.Just (HT.fst gso HT., (HT.snd gso HT., us))) (slotsRewrite sc (HT.fst gso) (HT.snd gso) (fBlocks f))) (frOf f)
    rwOf-def f = refl

  slotFun : Func → Func
  slotFun f = HM.maybe f (λ r → MkFunc (fEntry f) (HT.snd (HT.snd r)) (fRets f)) (rwOf f)

  progQ : List Func
  progQ = HP.map slotFun progP

  module PP = Prog cfg F RFof P E progP
  module PQ = Prog cfg F RFof P E progQ

  -- the function at tv, if it is of (1): its regions, lists, output blocks
  case1 : ℕ → HM.Maybe (C1)
  case1 tv = HM.maybe HM.Nothing rwOf (lookupM (+ tv) PP.byEntry)

  -- A call site: the statement's target, convention and arguments.
  Site : Set
  Site = Expr × (Conv × List Arg)

  -- What the program's checks say of a call site of the function at k (the
  -- run's premise carries it, of each call it makes): no argument is named
  -- as a region of a function of (1); from one of (1), no argument has a
  -- slot's name and the call's slots pass the check.
  ArgsFresh : List Arg → Set
  ArgsFresh xs = ∀ x → In x xs → ∀ tv r → case1 tv ≡ HM.Just r → ∀ g → In g (HT.fst r) → (regName (argReg x) ≡ rgName g → ⊥)

  -- a name of the convention's registers
  ProtoNm : String → Set
  ProtoNm n = (n ≡ regName (pSp P)) ⊎ ((HM.maybe ⊥ (λ l → n ≡ regName l) (pLink P)) ⊎ Σ Reg (λ m → Σ ℕ (λ v → In (m HT., v) (pModes P) × (n ≡ regName m))))

  StatC : ℕ → Site → Set
  StatC k (t , c , xs) =
    ArgsFresh xs × HM.maybe ⊤ (λ r → (noStkArgs xs ≡ True) × (HP.maybe (noOwnCall pointed own t) (callSlotsOk push pointed own isC2 (HT.fst (HT.snd r)) t c) (depthOf xs) ≡ True)) (case1 k)

  -- ---------------------------------------------------------------------------
  -- The stale set of a callee

  -- the entry stack pointer of the function a state is in (Enter sets sp0)
  s0Of : St → ℕ
  s0Of σ = mod2 PP.spW (regs σ sp0Name)

  -- at or above a floor (below, on a stack growing up)
  aboveN : ℕ → ℕ → Bool
  aboveN fl y = DB.if pDown P then fl ℕ.≤ᵇ y else y ℕ.<ᵇ fl

  -- at or above the call's base
  aboveB : ℤ → ℕ → Bool
  aboveB b y = aboveN (mod2 PP.spW b) y

  -- the offset c (from the caller's sp0) in a slot
  inSlot : Integer → Integer HT.× Reg → Bool
  inSlot c cr = leI (HT.fst cr) c && ltI c (addI (HT.fst cr) (bytesOf (regW (HT.snd cr))))

  -- the slots a call passes and takes back, at offset c
  slotAt : FrameIO → Site → Integer → Bool
  slotAt so (t , c′ , xs) c = HM.maybe False (λ k → any (inSlot c) (fiStk so t c′ k ++ fiGot so t c′ k)) (depthOf xs)

  -- The index: the kept set K (what every input callee leaves as it is),
  -- the stale set D (where the output's memory may differ), the floor
  -- (the call's base: below it the caller takes its own memory back) and
  -- the function's entry stack pointer.
  G : Set
  G = (ℕ → Bool) × ((ℕ → Bool) × (ℕ × ℕ))

  Kof Dof : G → ℕ → Bool
  Kof g = proj₁ g
  Dof g = proj₁ (proj₂ g)

  flo s0g : G → ℕ
  flo g = proj₁ (proj₂ (proj₂ g))
  s0g g = proj₂ (proj₂ (proj₂ g))

  -- a byte of the caller's regions in none of its slots for the call
  -- (stale for the callee wherever it is: the output's memory there
  -- need not hold it)
  regPartD : List Region → FrameIO → ℕ → Site → ℕ → Bool
  regPartD gs so s0 x y = isJust (regionAt gs (+ y ℤ.- + s0) (+ 1)) && not (slotAt so x (+ y ℤ.- + s0))

  callPartD : ℕ → ℕ → Site → ℕ → Bool
  callPartD k s0 x y = HM.maybe False (λ r → regPartD (HT.fst r) (HT.fst (HT.snd r)) s0 x y) (case1 k)

  enterG : ℕ → G → Site → ℕ → St → List Reg → List ℕ → Conv → G
  enterG k g x tv σ args avs c =
    (λ y → Kof g y || callPartD k (s0g g) x y) , ((λ y → Dof g y || callPartD k (s0g g) x y)
    , (mod2 PP.spW (PP.callerBase σ args avs) , PP.entrySp σ args avs c))

  -- a jump out: the frame left is stale too
  framePart : ℕ → St → ℕ → Bool
  framePart tv σ y = HM.maybe False (λ r → isJust (regionAt (HT.fst r) (+ y ℤ.- + s0Of σ) (+ 1))) (case1 tv)

  tailG : ℕ → G → St → G
  tailG tv g σ = Kof g , ((λ y → Dof g y || framePart tv σ y) , (flo g , mod2 PP.spW (PP.spOf σ)))

  -- ---------------------------------------------------------------------------
  -- The relations

  -- a region's address from the function's entry stack pointer
  baseOf : ℕ → Region → ℕ
  baseOf s0 g = ℤ.∣ + s0 ℤ.+ rgOff g ∣

  -- a function of (1), its regions gs from s0, stale D, dead ds (SlotsSound's)
  SRk : ℕ → List Region → ℕ → (ℕ → Bool) → List String → St → St → Set
  SRk tv gs s0 D ds σ τ = SRDef.SR cfg F (RFof tv) gs (baseOf s0) D ds σ τ

  -- of one of (2): alike but on D
  Alike : ℕ → (ℕ → Bool) → St → St → Set
  Alike k D σ τ = StaleE.Alike F (PP.OkAt k) D σ τ

  -- what every state of the function at tv has, in both runs: memory
  -- holds bytes (not its register file's laws: a tail call's callee
  -- returns with its own, D8)
  Both : ℕ → St → St → Set
  Both tv σ τ = PP.HoldsBytes σ × PP.HoldsBytes τ

  EntryAt : HM.Maybe (C1) → ℕ → G → St → St → Set
  EntryAt HM.Nothing  tv g σ τ = Alike tv (Dof g) σ τ × (s0Of σ ≡ s0g g)
  EntryAt (HM.Just r) tv g σ τ = SRk tv (HT.fst r) (s0g g) (Dof g) [] σ τ × (s0Of σ ≡ s0g g)

  EntryR : ℕ → G → St → St → Set
  EntryR tv g σ τ = EntryAt (case1 tv) tv g σ τ

  -- a function of (1)'s frame in the address space, from s0
  FrameFits : ℕ → List Region → Set
  FrameFits s0 gs = (∀ g → In g gs → + s0 ℤ.+ rgOff g ≡ + baseOf s0 g) × (∀ g → In g gs → baseOf s0 g ℕ.+ nB (rgW g) ℕ.≤ 2 ℕ.^ 64)

  -- (the discipline: the stack not wrapping) a function of (1)'s own
  -- regions (localAt: below its sp0 on a stack growing down, at or above
  -- it else) on the callee's side of its caller's base fl too
  LocalsOwn : ℕ → ℕ → List Region → Set
  LocalsOwn s0 fl gs = ∀ gr → In gr gs → localAt (rgOff gr) (bytesOf (rgW gr)) ≡ True
                       → DB.if dn then baseOf s0 gr ℕ.+ nB (rgW gr) ℕ.≤ fl else fl ℕ.≤ baseOf s0 gr

  -- (the stack not wrapping) its regions in the stack pointer's address
  -- space
  FrameSp : ℕ → List Region → Set
  FrameSp s0 gs = ∀ gr → In gr gs → baseOf s0 gr ℕ.+ nB (rgW gr) ℕ.≤ 2 ℕ.^ PP.spW

  FrameDisc : ℕ → ℕ → List Region → Set
  FrameDisc s0 fl gs = LocalsOwn s0 fl gs × FrameSp s0 gs

  -- what the run gives of a call's slot arguments in a function of (1)
  -- (the bytes its callee reads, RunAcc's AccAt of each load): each at its
  -- address s0 + c, not past 2^64
  SlotAcc : C1 → ℕ → Site → St → Set
  SlotAcc r s0 (t , c , xs) σ = ∀ k → depthOf xs ≡ HM.Just k → ∀ cr → In cr (fiStk (HT.fst (HT.snd r)) t c k)
    → Σ ℕ (λ y → (Meaning.eval (mach F σ) (spPlus sc (HT.fst cr)) ≡ just y) × ((+ s0 ℤ.+ HT.fst cr ≡ + y) × (y ℕ.+ nB (regW (HT.snd cr)) ℕ.≤ 2 ℕ.^ 64)))

  -- a call: from one of (1), its SR (some dead set) and the call's
  -- (the discipline at a call: K at or above its base, its entry's
  -- writes missing K)
  CallK : ℕ → G → Site → ℕ → St → List Reg → List ℕ → Conv → Set
  CallK k g x t σ args avs c =
    (∀ y → Kof (enterG k g x t σ args avs c) y ≡ True → aboveB (PP.callerBase σ args avs) y ≡ True)
    × (∀ y → Kof (enterG k g x t σ args avs c) y ≡ True → PP.enterMem t σ args avs c y ≡ bytes σ y)

  -- what a call of a function of (1) gives besides: the discipline at it,
  -- each slot it passes in one of its regions (the check's argOkS), and
  -- the callee among the call's targets
  SlotsIn : C1 → Site → Set
  SlotsIn r (t , c , xs) = ∀ kd → depthOf xs ≡ HM.Just kd → ∀ cr → In cr (fiStk (HT.fst (HT.snd r)) t c kd)
                         → accessOk (HT.fst r) (HT.fst cr) (bytesOf (regW (HT.snd cr))) ≡ True

  -- (the stack not wrapping) each passed slot, from the callee's entry
  -- stack pointer, in the stack pointer's address space
  NoWrapS : C1 → Site → St → List Reg → List ℕ → Conv → Set
  NoWrapS r (t , c′ , xs) σ args avs c =
    ∀ kd → depthOf xs ≡ HM.Just kd → ∀ cr → In cr (fiStk (HT.fst (HT.snd r)) t c′ kd) → ∀ o → nameOff (regName (HT.snd cr)) ≡ HM.Just o
    → Σ ℕ (λ n → (+ PP.entrySp σ args avs c ℤ.+ o ≡ + n) × (n ℕ.+ nB (regW (HT.snd cr)) ℕ.≤ 2 ℕ.^ PP.spW))

  -- a callee of (1) among the call's targets (a call by address: its
  -- address; through a pointer: Program.hs's pointed, every function of
  -- the program); of any other callee nothing is asked
  TgtIn : ℕ → Expr → Set
  TgtIn tv t = ∀ r′ → case1 tv ≡ HM.Just r′ → In (+ tv) (callTargets pointed t)

  -- each slot a call passes has room in its target's file (the
  -- program's check, of the call's targets: roomS of the site)
  RoomAt : C1 → ℕ → Site → Set
  RoomAt r tv (t , c′ , xs) = ∀ kd → depthOf xs ≡ HM.Just kd → ∀ cr → In cr (fiStk (HT.fst (HT.snd r)) t c′ kd) → RegFile.Room (RFof tv) (HT.snd cr)

  CallD : C1 → ℕ → G → Site → ℕ → St → List Reg → List ℕ → Conv → Set
  CallD r k g x tv σ args avs c = CallK k g x tv σ args avs c × (SlotsIn r x × (TgtIn tv (proj₁ x) × (NoWrapS r x σ args avs c × RoomAt r tv x)))

  -- arguments and slot arguments evaluated; from one of (2), alike and the
  -- same arguments
  -- a callee of (1) from code of (2) (D10, Program.hs: ownCalled2): all
  -- its regions its own (localAt), none its callers'
  NegC : ℕ → Set
  NegC tv = ∀ r′ → case1 tv ≡ HM.Just r′ → ∀ gr → In gr (HT.fst r′) → localAt (rgOff gr) (bytesOf (rgW gr)) ≡ True

  CallAt : HM.Maybe (C1) → ℕ → G → Site → ℕ → Conv
         → St → List Reg → List ℕ → St → List Reg → List ℕ → Set
  CallAt HM.Nothing  k g (t , c′ , xs) tv c σ args avs τ args′ avs′ =
    Alike k (Dof g) σ τ × ((args′ ≡ args) × (avs′ ≡ avs)) × (StatC k (t , c′ , xs) × NegC tv) × Σ (List ℕ) (λ ve → args ≡ callGs cfg tv xs ve)
  CallAt (HM.Just r) k g (t , c′ , xs) tv c σ args avs τ args′ avs′ =
    StatC k (t , c′ , xs) × (c′ ≡ c) × (FrameFits (s0g g) (HT.fst r) × (SlotAcc r (s0g g) (t , c′ , xs) σ × CallD r k g (t , c′ , xs) tv σ args avs c)) × Σ (List String) (λ ds → SRk k (HT.fst r) (s0g g) (Dof g) ds σ τ)
    × Σ (List ℕ) (λ ve → Σ (List ℕ) (λ ve′ →
        (PP.evalR σ (HP.map argVal xs) ≡ just ve)
        × (PP.evalR σ (HP.map argVal (xs ++ stkArgs sc (HT.fst (HT.snd r)) t c xs)) ≡ just ve′)
        × (args ≡ callGs cfg tv xs ve) × (avs ≡ callGv cfg (regs σ) tv xs ve)
        × (args′ ≡ callGs cfg tv (xs ++ stkArgs sc (HT.fst (HT.snd r)) t c xs) ve′)
        × (avs′ ≡ callGv cfg (regs σ) tv (xs ++ stkArgs sc (HT.fst (HT.snd r)) t c xs) ve′)))

  CallR : ℕ → G → Site → ℕ → Conv → St → List Reg → List ℕ → St → List Reg → List ℕ → Set
  CallR k g x tv c σ args avs τ args′ avs′ = CallAt (case1 k) k g x tv c σ args avs τ args′ avs′

  -- the results a callee leaves in the caller's slots: in their variables
  GotVk : ℕ → List Region → FrameIO → ℕ → Site → St → St → Set
  GotVk k gs so s0 (t , c , xs) σ′ τ′ =
    ∀ x → In x (gotRes gs so t c xs) → ∀ g → In g gs → resVar x ≡ rgVar g
        → Results.resVal cfg (RFof k) τ′ x ≡ SRDef.valR cfg F (RFof k) gs (baseOf s0) (λ _ → False) σ′ g

  -- after a call: from one of (1), every dead set the caller had grows by
  -- the call's slots; from one of (2), alike
  AfterAt : HM.Maybe (C1) → ℕ → G → Site → Conv → St → St → St → St → Set
  AfterAt HM.Nothing  k g x c σ τ σ′ τ′ = Alike k (Dof g) σ′ τ′
  AfterAt (HM.Just r) k g (t , c′ , xs) c σ τ σ′ τ′ =
    (∀ ds → SRk k (HT.fst r) (s0g g) (Dof g) ds σ τ
          → SRk k (HT.fst r) (s0g g) (Dof g) (ds ++ slotRegions (HT.fst r) (HT.fst (HT.snd r)) t c′ xs) σ′ τ′)
    × GotVk k (HT.fst r) (HT.fst (HT.snd r)) (s0g g) (t , c′ , xs) σ′ τ′

  AfterR : ℕ → G → Site → Conv → St → St → St → St → Set
  AfterR k g x c σ τ σ′ τ′ = AfterAt (case1 k) k g x c σ τ σ′ τ′

  -- the function at tv's regions, from s0
  ownRegion : ℕ → ℕ → ℕ → Bool
  ownRegion tv s0 y = HM.maybe False (λ r → isJust (regionAt (HT.fst r) (+ y ℤ.- + s0) (+ 1))) (case1 tv)

  -- a function's end: alike at or above the floor, outside D and its own
  -- regions; the registers it returns the same (but slot names: no
  -- machine register, and no caller reads one after a call: Alike, SR)
  RetR : ℕ → G → List Name → St → St → Set
  RetR tv g rs σe τe =
    (∀ y → Dof g y ≡ False → aboveN (flo g) y ≡ True → ownRegion tv (s0g g) y ≡ False → bytes τe y ≡ bytes σe y)
    × (∀ n → HP.elem n rs ≡ True → isSlot n ≡ False → regs τe n ≡ regs σe n) × Both tv σe τe

  -- a return: from one of (1), SR and the values it returns (its leaf
  -- slots' too) read alike; from one of (2), alike and the values
  -- read in no stale byte
  RetFAt : HM.Maybe C1 → ℕ → G → List Name → List Arg → St → List Arg → St → Set
  RetFAt HM.Nothing  tv g rs xs σ xs′ τ =
    Alike tv (Dof g) σ τ × ((xs′ ≡ xs) × StaleE.AvL F (PP.OkAt tv) (Dof g) σ (HP.map argVal xs))
  RetFAt (HM.Just r) tv g rs xs σ xs′ τ =
    FrameFits (s0g g) (HT.fst r) × Σ (List String) (λ ds → SRk tv (HT.fst r) (s0g g) (Dof g) ds σ τ)
    × (∀ n → HP.elem n rs ≡ True → isSlot n ≡ False → ∀ gr → In gr (HT.fst r) → n ≡ rgName gr → ⊥)
    × ((xs′ ≡ HP.map (λ a → MkArg (argReg a) (Syn.L sc (HT.fst r) (argVal a))) (xs ++ leafArgs sc (fiLeaves (HT.fst (HT.snd r)))))
    × (∀ a → In a (xs ++ leafArgs sc (fiLeaves (HT.fst (HT.snd r))))
           → StaleE.ev F (PP.OkAt tv) (Dof g) τ (Syn.L sc (HT.fst r) (argVal a)) ≡ StaleE.ev F (PP.OkAt tv) (Dof g) σ (argVal a)))

  RetFR : ℕ → G → List Name → List Arg → St → List Arg → St → Set
  RetFR tv g rs xs σ xs′ τ = RetFAt (case1 tv) tv g rs xs σ xs′ τ

  -- an external call (plan 0.16, decision A): K at or above its base, kept
  -- by it; and what it gives, the same from memories alike but on its
  -- callee's stale set (the caller's frame, in variables in the output)
  extOf : ℕ → St → List Reg → List ℕ → Conv → (ℕ → ℤ) → List (Reg HT.× ℕ) HT.× (ℕ → ℤ)
  extOf tv σ args avs c μ = ext E tv (realArgs args avs) (PP.entrySp σ args avs c) μ

  ExtP : ℕ → G → Site → ℕ → List Reg → List ℕ → Conv → St → Set
  ExtP k g x tv args avs c σ =
    (∀ y → Kof (enterG k g x tv σ args avs c) y ≡ True → aboveB (PP.callerBase σ args avs) y ≡ True)
    × (∀ y → Kof (enterG k g x tv σ args avs c) y ≡ True → HT.snd (extOf tv σ args avs c (PP.enterMem tv σ args avs c)) y ≡ bytes σ y)
    × (∀ μ → (∀ y → Dof (enterG k g x tv σ args avs c) y ≡ False → μ y ≡ PP.enterMem tv σ args avs c y)
           → (HT.fst (extOf tv σ args avs c μ) ≡ HT.fst (extOf tv σ args avs c (PP.enterMem tv σ args avs c)))
           × (∀ y → Dof (enterG k g x tv σ args avs c) y ≡ False
                  → HT.snd (extOf tv σ args avs c μ) y ≡ HT.snd (extOf tv σ args avs c (PP.enterMem tv σ args avs c)) y))

  -- ---------------------------------------------------------------------------
  -- What a function of (1) is, from case1

  mb-just : ∀ (m : HM.Maybe Func) r → HM.maybe HM.Nothing rwOf m ≡ HM.Just r → Σ Func (λ f → (m ≡ HM.Just f) × (rwOf f ≡ HM.Just r))
  mb-just (HM.Just f) r e = f , refl , e

  gso-just : ∀ (m : HM.Maybe (List Region HT.× FrameIO)) (k : List Region HT.× FrameIO → HM.Maybe C1) r
           → HM.maybe HM.Nothing k m ≡ HM.Just r → Σ (List Region HT.× FrameIO) (λ gso → (m ≡ HM.Just gso) × (k gso ≡ HM.Just r))
  gso-just (HM.Just gso) k r e = gso , refl , e

  us-just : ∀ (m : HM.Maybe (List Block)) (gso : List Region HT.× FrameIO) (r : C1)
          → HM.maybe HM.Nothing (λ us → HM.Just (HT.fst gso HT., (HT.snd gso HT., us))) m ≡ HM.Just r
          → m ≡ HM.Just (HT.snd (HT.snd r)) × ((HT.fst r ≡ HT.fst gso) × (HT.fst (HT.snd r) ≡ HT.snd gso))
  us-just (HM.Just us) gso .(HT.fst gso HT., (HT.snd gso HT., us)) refl = refl , refl , refl

  rw-just3 : ∀ f (r : C1) (gso : List Region HT.× FrameIO) → slotsRewrite sc (HT.fst gso) (HT.snd gso) (fBlocks f) ≡ HM.Just (HT.snd (HT.snd r)) × ((HT.fst r ≡ HT.fst gso) × (HT.fst (HT.snd r) ≡ HT.snd gso))
           → slotsRewrite sc (HT.fst r) (HT.fst (HT.snd r)) (fBlocks f) ≡ HM.Just (HT.snd (HT.snd r))
  rw-just3 f r gso (e , refl , refl) = e

  rw-just2 : ∀ f (r : C1) → Σ (List Region HT.× FrameIO) (λ gso → (frOf f ≡ HM.Just gso)
             × (HM.maybe HM.Nothing (λ us → HM.Just (HT.fst gso HT., (HT.snd gso HT., us))) (slotsRewrite sc (HT.fst gso) (HT.snd gso) (fBlocks f)) ≡ HM.Just r))
           → slotsRewrite sc (HT.fst r) (HT.fst (HT.snd r)) (fBlocks f) ≡ HM.Just (HT.snd (HT.snd r))
  rw-just2 f r (gso , _ , e) = rw-just3 f r gso (us-just (slotsRewrite sc (HT.fst gso) (HT.snd gso) (fBlocks f)) gso r e)

  rw-just : ∀ f r → rwOf f ≡ HM.Just r → slotsRewrite sc (HT.fst r) (HT.fst (HT.snd r)) (fBlocks f) ≡ HM.Just (HT.snd (HT.snd r))
  rw-just f r e = rw-just2 f r (gso-just (frOf f) _ r (trans (sym (rwOf-def f)) e))

  -- the regions' checks, of a function of (1)
  c1-rok2 : ∀ {m} r → Σ Func (λ f → (m ≡ HM.Just f) × (rwOf f ≡ HM.Just r)) → Σ Func (λ f → (m ≡ HM.Just f) × (regionsOk (fBlocks f) (HT.fst r) ≡ True))
  c1-rok2 r (f , h , e) = f , h , &&-l (regionsOk (fBlocks f) (HT.fst r)) _ (proj₁ (rw-b (slotsOk sc (HT.fst r) (HT.fst (HT.snd r)) (fBlocks f)) (rw-just f r e)))

  -- the slots it leaves results in, of a function of (1): slot names
  c1-lo2 : ∀ {m} r → Σ Func (λ f → (m ≡ HM.Just f) × (rwOf f ≡ HM.Just r)) → (leavesOk (HT.fst (HT.snd r)) && (ownRegs (HT.fst (HT.snd r)) (HT.fst r) && regionsLinked (HT.fst (HT.snd r)) (HT.fst r))) ≡ True
  c1-lo2 r (f , h , e) =
    &&-r (all (blockOwn sc (HT.fst r) (HT.fst (HT.snd r))) (fBlocks f)) _
      (&&-r (all (blockLive sc (HT.fst r) (HT.fst (HT.snd r))) (fBlocks f)) _
        (&&-r (all (blockOkS sc (HT.fst r) (HT.fst (HT.snd r))) (fBlocks f)) _
          (&&-r (regionsOk (fBlocks f) (HT.fst r)) _ (proj₁ (rw-b (slotsOk sc (HT.fst r) (HT.fst (HT.snd r)) (fBlocks f)) (rw-just f r e))))))

  c1-lv2 : ∀ {m} r → Σ Func (λ f → (m ≡ HM.Just f) × (rwOf f ≡ HM.Just r)) → leavesOk (HT.fst (HT.snd r)) ≡ True
  c1-lv2 r p = &&-l (leavesOk (HT.fst (HT.snd r))) _ (c1-lo2 r p)

  c1-or2 : ∀ {m} r → Σ Func (λ f → (m ≡ HM.Just f) × (rwOf f ≡ HM.Just r)) → ownRegs (HT.fst (HT.snd r)) (HT.fst r) ≡ True
  c1-or2 r p = &&-l (ownRegs (HT.fst (HT.snd r)) (HT.fst r)) _ (&&-r (leavesOk (HT.fst (HT.snd r))) _ (c1-lo2 r p))

  c1-lk2 : ∀ {m} r → Σ Func (λ f → (m ≡ HM.Just f) × (rwOf f ≡ HM.Just r)) → regionsLinked (HT.fst (HT.snd r)) (HT.fst r) ≡ True
  c1-lk2 r p = &&-r (ownRegs (HT.fst (HT.snd r)) (HT.fst r)) _ (&&-r (leavesOk (HT.fst (HT.snd r))) _ (c1-lo2 r p))

  -- a region of a function of (1) at or above its sp0: an own slot
  or-own : ∀ tv r → case1 tv ≡ HM.Just r → ∀ gr → In gr (HT.fst r)
         → (localAt (rgOff gr) (bytesOf (rgW gr)) || any (λ cw → eqI (HT.fst cw) (rgOff gr) && eqW (HT.snd cw) (rgW gr)) (fiOwn (HT.fst (HT.snd r)))) ≡ True
  or-own tv r e gr i = all-in _ (HT.fst r) (c1-or2 r (mb-just (lookupM (+ tv) PP.byEntry) r e)) i

  -- a region of a function of (1) named as a slot: at that offset
  nm-off : ∀ tv r → case1 tv ≡ HM.Just r → ∀ gr → In gr (HT.fst r)
         → HP.maybe True (λ o → eqI o (rgOff gr)) (nameOff (rgName gr)) ≡ True
  nm-off tv r e gr i =
    &&-l (HP.maybe True (λ o → eqI o (rgOff gr)) (nameOff (rgName gr))) _
         (all-in (λ g → HP.maybe True (λ o → eqI o (rgOff g)) (nameOff (rgName g)) && ownAt (HT.fst (HT.snd r)) (HT.fst r) (rgOff g) (bytesOf (rgW g)))
                 (HT.fst r) (c1-lk2 r (mb-just (lookupM (+ tv) PP.byEntry) r e)) i)

  lv-slot : ∀ tv r → case1 tv ≡ HM.Just r → ∀ l → In l (fiLeaves (HT.fst (HT.snd r))) → isSlot (regName (HT.snd l)) ≡ True
  lv-slot tv r e l i = all-in (λ l′ → isSlot (regName (HT.snd l′))) (fiLeaves (HT.fst (HT.snd r))) (c1-lv2 r (mb-just (lookupM (+ tv) PP.byEntry) r e)) i

  c1-rok : ∀ tv r → case1 tv ≡ HM.Just r → Σ Func (λ f → (lookupM (+ tv) PP.byEntry ≡ HM.Just f) × (regionsOk (fBlocks f) (HT.fst r) ≡ True))
  c1-rok tv r e = c1-rok2 r (mb-just (lookupM (+ tv) PP.byEntry) r e)


  -- ---------------------------------------------------------------------------
  -- The run's premise

  -- a call's: its callee's K (the caller's, and the caller's own regions
  -- but the call's slots) at or above its base, its entry's writes not in it

  -- The discipline: no store reaches K; at each call K is at or above its
  -- base and its entry's writes miss K. (What each call's result must
  -- give, DW, is asked too: the keep lemma reads it.)
  module Disc (n tv : ℕ) (g : G)
              (DW : Site → ∀ {t args avs c σ σ′ ev} → done (PP.callsAt n tv) t args avs c σ σ′ ev → Set) where
    module DI = Run cfg F (RFof tv) (PP.callsAt n tv)
    open Graph cfg F (RFof tv) (PP.callsAt n tv)

    DS : ∀ {σ s σ′ ev} → DI.Exec1 σ s σ′ ev → Set
    DS (RunCore.xStore {e = e} {x = x} ha he) = ∀ i → In i (accIdx (widthOf e)) → Kof g (mod2 64 (+ x ℤ.+ + i)) ≡ False
    DS (RunCore.xCall {σ = σ} {t = t} {c = c} {args = xs} {tv = t′} {avs = avs} _ _ dn _) =
      CallK tv g (t , c , xs) t′ σ (callGs cfg t′ xs avs) (callGv cfg (regs σ) t′ xs avs) c × DW (t , c , xs) dn
    DS (RunCore.xAssign _ _) = ⊤
    DS RunCore.xComment      = ⊤
    DS RunCore.xIntrinsic    = ⊤

    DX : ∀ {σ ss σ″ e} → DI.Exec σ ss σ″ e → Set
    DX RunCore.xNil         = ⊤
    DX (RunCore.xCons x xs) = DS x × DX xs

    DC : ∀ {σ ss e} → DI.ExecCut σ ss e → Set
    DC (RunCore.cHere c)      = ⊤
    DC (RunCore.cThere x xs) = DS x × DC xs

    module DBlocks (bs : List Block) where
      mutual
        DR : ∀ {a σ e fin} → Runs bs a σ e fin → Set
        DR rCut          = ⊤
        DR (rStop h x)   = DX x
        DR (rStopIn h c) = DC c
        DR (rOut h)      = ⊤
        DR (rBlock h x go th) = DX x × DTh th

        DTh : ∀ {nx σ e fin} → Then bs nx σ e fin → Set
        DTh (tTo r) = DR r
        DTh tRet    = ⊤
        DTh tEnd    = ⊤
