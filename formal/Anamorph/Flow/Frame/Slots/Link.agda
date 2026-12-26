-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Frame.Slots, which agda2hs compiles.)
--
-- framePass's step 3, for the whole program (plan 0.16, "The instance"):
-- each function whose check passes has its frame's regions in variables
-- (case 1), every other is left as it is (case 2). Linked on Sem.LinkP,
-- its index the stale set: the bytes of the callers' frames, up the call
-- stack, that the output's memory no longer holds (their regions are
-- variables there). A function of (1) runs as SlotsSound says, its stale
-- set its Dd; one of (2) as Stale says. A callee's stale set: its
-- caller's, and the caller's regions above the call's base but the slots
-- the call passes and takes back (`enterG`); what the input's callee
-- keeps of it, the keep lemma.
module Anamorph.Flow.Frame.Slots.Link where

open import Haskell.Prelude using (Bool; True; False; _&&_; _||_; not; any; List; []; _∷_; _++_; Integer; String; iFoldableList)
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Haskell.Data.Maybe using (isJust)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Nat.Base as ℕ using (ℕ)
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
open import Anamorph.Flow.Sem using (callGs; callGv; module Results)
open import Anamorph.Prim.Names.Maps using (In)
open import Data.Maybe.Base using (just)

module SlotsLink (cfg : LiveCfg) (F : Floats) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env) (progP : List Func) (sc : SpCfg)
  -- Frame.hs's choice: the regions and lists of each function it puts
  -- in case 1 (the program's checks passed: callerSlotsOk)
  (frOf : Func → HM.Maybe (List Region HT.× FrameIO)) where

  -- a function of (1): its regions, lists and output blocks
  C1 : Set
  C1 = List Region HT.× (FrameIO HT.× List Block)

  -- step 3 of one function: on a stack growing down, checked and
  -- rewritten; else as it was
  rwOf : Func → HM.Maybe (C1)
  rwOf f = DB.if pDown P
           then HM.maybe HM.Nothing (λ gso → HM.maybe HM.Nothing (λ us → HM.Just (HT.fst gso HT., (HT.snd gso HT., us))) (slotsRewrite sc (HT.fst gso) (HT.snd gso) (fBlocks f))) (frOf f)
           else HM.Nothing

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

  -- ---------------------------------------------------------------------------
  -- The stale set of a callee

  -- the entry stack pointer of the function a state is in (Enter sets sp0)
  s0Of : St → ℕ
  s0Of σ = mod2 PP.spW (regs σ sp0Name)

  -- at or above the call's base (below, on a stack growing up)
  aboveB : ℤ → ℕ → Bool
  aboveB b y = DB.if pDown P then mod2 PP.spW b ℕ.≤ᵇ y else y ℕ.<ᵇ mod2 PP.spW b

  -- the offset c (from the caller's sp0) in a slot
  inSlot : Integer → Integer HT.× Reg → Bool
  inSlot c cr = leI (HT.fst cr) c && ltI c (addI (HT.fst cr) (bytesOf (regW (HT.snd cr))))

  -- the slots a call passes and takes back, at offset c
  slotAt : FrameIO → Site → Integer → Bool
  slotAt so (t , c′ , xs) c = HM.maybe False (λ k → any (inSlot c) (fiStk so t c′ k ++ fiGot so t c′ k)) (depthOf xs)

  -- a byte of the caller's regions above the call's base, in none of its
  -- slots for the call
  regPart : List Region → FrameIO → Site → St → List Reg → List ℕ → ℕ → Bool
  regPart gs so x σ args avs y =
    isJust (regionAt gs (+ y ℤ.- + s0Of σ) (+ 1)) && (aboveB (PP.callerBase σ args avs) y && not (slotAt so x (+ y ℤ.- + s0Of σ)))

  -- The index: the kept set K (what every input callee leaves as it is)
  -- and the stale set D (where the output's memory may differ).
  G : Set
  G = (ℕ → Bool) × (ℕ → Bool)

  Kof Dof : G → ℕ → Bool
  Kof = proj₁
  Dof = proj₂

  -- the caller k's regions above the call's base, not passed
  callPart : ℕ → Site → St → List Reg → List ℕ → ℕ → Bool
  callPart k x σ args avs y = HM.maybe False (λ r → regPart (HT.fst r) (HT.fst (HT.snd r)) x σ args avs y) (case1 k)

  enterG : ℕ → G → Site → ℕ → St → List Reg → List ℕ → Conv → G
  enterG k g x tv σ args avs c = (λ y → Kof g y || callPart k x σ args avs y) , (λ y → Dof g y || callPart k x σ args avs y)

  -- a jump out: the frame left is stale too
  framePart : ℕ → St → ℕ → Bool
  framePart tv σ y = HM.maybe False (λ r → isJust (regionAt (HT.fst r) (+ y ℤ.- + s0Of σ) (+ 1))) (case1 tv)

  tailG : ℕ → G → St → G
  tailG tv g σ = Kof g , (λ y → Dof g y || framePart tv σ y)

  -- ---------------------------------------------------------------------------
  -- The relations

  -- a region's address from the function's entry stack pointer
  baseOf : ℕ → Region → ℕ
  baseOf s0 g = ℤ.∣ + s0 ℤ.+ rgOff g ∣

  -- a function of (1), its regions gs from s0, stale D, dead ds (SlotsSound's)
  SRk : ℕ → List Region → ℕ → (ℕ → Bool) → List String → St → St → Set
  SRk tv gs s0 D ds σ τ = SRDef.SR cfg F (RFof tv) gs (baseOf s0) D ds σ τ

  -- of one of (2): alike but on D
  Alike : (ℕ → Bool) → St → St → Set
  Alike D σ τ = StaleE.Alike F D σ τ

  -- what every state of the function at tv has, in both runs
  Both : ℕ → St → St → Set
  Both tv σ τ = PP.OkAt tv (regs σ) × (PP.OkAt tv (regs τ) × (PP.HoldsBytes σ × PP.HoldsBytes τ))

  EntryAt : HM.Maybe (C1) → ℕ → G → St → St → Set
  EntryAt HM.Nothing  tv g σ τ = Alike (Dof g) σ τ × Both tv σ τ
  EntryAt (HM.Just r) tv g σ τ = SRk tv (HT.fst r) (s0Of σ) (Dof g) [] σ τ × Both tv σ τ

  EntryR : ℕ → G → St → St → Set
  EntryR tv g σ τ = EntryAt (case1 tv) tv g σ τ

  -- a call: from one of (1), its SR (some dead set) and the call's
  -- arguments and slot arguments evaluated; from one of (2), alike and the
  -- same arguments
  CallAt : HM.Maybe (C1) → ℕ → G → Site → ℕ → Conv
         → St → List Reg → List ℕ → St → List Reg → List ℕ → Set
  CallAt HM.Nothing  k g x tv c σ args avs τ args′ avs′ = Alike (Dof g) σ τ × ((args′ ≡ args) × (avs′ ≡ avs)) × Both k σ τ
  CallAt (HM.Just r) k g (t , c′ , xs) tv c σ args avs τ args′ avs′ =
    (c′ ≡ c) × Σ (List String) (λ ds → SRk k (HT.fst r) (s0Of σ) (Dof g) ds σ τ)
    × Σ (List ℕ) (λ ve → Σ (List ℕ) (λ ve′ →
        (PP.evalR σ (HP.map argVal xs) ≡ just ve)
        × (PP.evalR σ (HP.map argVal (xs ++ stkArgs sc (HT.fst (HT.snd r)) t c xs)) ≡ just ve′)
        × (args ≡ callGs cfg tv xs ve) × (avs ≡ callGv cfg (regs σ) tv xs ve)
        × (args′ ≡ callGs cfg tv (xs ++ stkArgs sc (HT.fst (HT.snd r)) t c xs) ve′)
        × (avs′ ≡ callGv cfg (regs σ) tv (xs ++ stkArgs sc (HT.fst (HT.snd r)) t c xs) ve′)))
    × Both k σ τ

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
  AfterAt HM.Nothing  k g x c σ τ σ′ τ′ = Alike (Dof g) σ′ τ′ × Both k σ′ τ′
  AfterAt (HM.Just r) k g (t , c′ , xs) c σ τ σ′ τ′ =
    (∀ ds → SRk k (HT.fst r) (s0Of σ) (Dof g) ds σ τ
          → SRk k (HT.fst r) (s0Of σ) (Dof g) (ds ++ slotRegions (HT.fst r) (HT.fst (HT.snd r)) t c′ xs) σ′ τ′)
    × GotVk k (HT.fst r) (HT.fst (HT.snd r)) (s0Of σ) (t , c′ , xs) σ′ τ′ × Both k σ′ τ′

  AfterR : ℕ → G → Site → Conv → St → St → St → St → Set
  AfterR k g x c σ τ σ′ τ′ = AfterAt (case1 k) k g x c σ τ σ′ τ′
