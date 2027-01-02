-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- framePass's step 3 at a call from outside the program,
-- of any program that passes step 3's check: `Step3At`, what
-- it gives the chains (Pipeline/FrameWhole.agda), and `step3At`, that it
-- holds of Final's premises (Slots/Link/Final.agda), whose types are
-- inferred from where they are used.
-- (cp: the memory cell's bits less one; dn: the stack grows down)
open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (Bool)

module Anamorph.Flow.Pipeline.FrameStep3 (cp : ℕ) (dn : Bool) where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Nat.Base using (suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Target using (LiveCfg)
open import Anamorph.Flow.Frame.Sp using (SpCfg)
open import Anamorph.Flow.Frame.Slots.Types using (Region; FrameIO)
open import Anamorph.Flow.Model.Cfg using (ModelCfg; FnCfg; liveCfgOf; modelNames)
open import Anamorph.Flow.Sem using (Floats; RegFile; St; Event; done; cut)
open import Anamorph.Flow.Sem.Compose using (back-slot)
open import Anamorph.Flow.Sem.Ends using (backOf; same-end; SameEnd)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Frame.Slots.Stale cp dn using (module StaleE)
open import Anamorph.Flow.Frame.Slots.Link.Defs cp dn using (module SlotsDefs)
open import Anamorph.Flow.Frame.Slots.Link.Comp cp dn using (module SlotsComp)
open import Anamorph.Flow.Frame.Slots.Link.Final cp dn using (module SlotsFinal)

-- A type in Set (pins a binder's sort where the rest is inferred).
OfSet : Set → Set
OfSet A = A

-- Alike but on no address: the same memory, and what the call gives back
-- (no slot's variable is among it).
alike-end : ∀ {F Ok cfg c σ τ} → StaleE.Alike F Ok (λ _ → False) σ τ → SameEnd (backOf cfg) c σ τ
alike-end {cfg = cfg} {c} A = same-end (λ a → sym (StaleE.a-mem A a refl)) (λ n h → sym (StaleE.a-regs A n (back-slot cfg c n h)))

module FrameStep3 (cfg : LiveCfg) (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (pd : pDown P ≡ dn) (E : Env cp)
  -- step 3's input, its configuration and choice, and the names no region
  -- has (Slots/Link/Final.agda's)
  (prog3 : List Func) (sc : SpCfg)
  (frOf : Func → HM.Maybe (List Region HT.× FrameIO)) (push : Conv → Integer) (ns : List String)
  (md : ModelCfg) (p : FnCfg) (e : cfg ≡ liveCfgOf md p) (extra : List String) (ens : ns ≡ modelNames md ++ extra)
  (ok : SlotsComp.okP cfg F RFof P pd E prog3 sc frOf push ns ≡ True) where

  module SC = SlotsComp cfg F RFof P pd E prog3 sc frOf push ns using (frC; pointedC; ownC; isC2C; module Ok)
  module FN = SlotsFinal cfg F RFof P pd E prog3 sc frOf push ns md p e extra ens ok using (outsideAllFinal; outsideCutAllFinal)

  -- step 3's output
  prog4 : List Func
  prog4 = SlotsDefs.progQ cfg F RFof P pd E prog3 sc SC.frC (SC.Ok.closedC ok) push SC.pointedC SC.ownC SC.isC2C

  -- Step 3 at a call: each run of the call in the third version is one
  -- of the fourth's, the same events and the same end, and a run cut inside the
  -- call is one of the fourth's.
  Step3At : ℕ → ℕ → ℕ → List Reg → List ℕ → Conv → St → Set
  Step3At n k tv args avs c σ =
    (∀ {σ′ ev} → done (Prog.callsAt cfg F RFof P E prog3 n k) tv args avs c σ σ′ ev
               → Σ St (λ τ′ → done (Prog.callsAt cfg F RFof P E prog4 n k) tv args avs c σ τ′ ev × SameEnd (backOf cfg) c σ′ τ′))
    × (∀ {ev} → cut (Prog.callsAt cfg F RFof P E prog3 n k) tv args avs c σ ev → cut (Prog.callsAt cfg F RFof P E prog4 n k) tv args avs c σ ev)

  -- Step3At from a theorem whose runs end related by A, a relation
  -- that gives the same end.
  asStep3 : ∀ {n k tv args avs c σ} (A : St → St → Set) → (∀ {σ′ τ′} → A σ′ τ′ → SameEnd (backOf cfg) c σ′ τ′)
          → (∀ {σ′ ev} → done (Prog.callsAt cfg F RFof P E prog3 n k) tv args avs c σ σ′ ev
                       → Σ St (λ τ′ → done (Prog.callsAt cfg F RFof P E prog4 n k) tv args avs c σ τ′ ev × A σ′ τ′))
          → (∀ {ev} → cut (Prog.callsAt cfg F RFof P E prog3 n k) tv args avs c σ ev → cut (Prog.callsAt cfg F RFof P E prog4 n k) tv args avs c σ ev)
          → Step3At n k tv args avs c σ
  asStep3 A am sd sc′ = (λ d → proj₁ (sd d) , proj₁ (proj₂ (sd d)) , am (proj₂ (proj₂ (sd d)))) , sc′

  -- Step 3 holds at a call from outside, of Final's premises: theirs
  -- (the register file's widths and room, the convention's, the names'),
  -- then the call's (depth and site, step 3's case, the index's kept set,
  -- floor and entry stack pointer, the call's data, the state's bytes
  -- and laws, fresh arguments, a call of the program, the call's
  -- registers) and the trusted run premise, for every run done or cut.
  step3At : _
  step3At = λ fitsV scW pushP spW21 roomS sigIn protoIn retIn virtNS tails n k e1 (K : ℕ → Bool) (fl s0 : ℕ)
              tv args avs c σ t c′ xs hb okk af neg ga
              (rp : ∀ {σ′ : St} {ev : List Event} → OfSet _) (rc : ∀ {ev : List Event} → OfSet _) →
    asStep3 {suc n} {k} {tv} {args} {avs} {c} {σ} _ (λ al → alike-end {cfg = cfg} al)
      (λ {σ′} {ev} d → FN.outsideAllFinal fitsV scW pushP spW21 roomS sigIn protoIn retIn virtNS tails n k e1
              {K , ((λ _ → False) , (fl , s0))} {tv} {args} {avs} {c} {σ} {t} {c′} {xs} hb okk af neg ga (λ {σ″} {ev″} → rp {σ″} {ev″}) {σ′} {ev} d)
      (λ {ev} x → FN.outsideCutAllFinal fitsV scW pushP spW21 roomS sigIn protoIn retIn virtNS tails n k e1
              {K , ((λ _ → False) , (fl , s0))} {tv} {args} {avs} {c} {σ} {t} {c′} {xs} hb okk af neg ga (λ {ev″} → rc {ev″}) {ev} x)
