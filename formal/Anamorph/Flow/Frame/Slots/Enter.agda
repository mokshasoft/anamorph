-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Frame.Slots, which agda2hs compiles.)
--
-- A callee's entry memory (Sem.Prog's putSlotsW over the pushed return
-- address), pointwise: the facts step 3's link reads at a call (plan 0.16,
-- framePass step 3, enterR).
-- (cp: the memory cell's bits less one, Flow.Sem's Floats' cellP)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕC
import Data.Integer.Base as ℤC
open import Data.Bool.Base using (Bool)

module Anamorph.Flow.Frame.Slots.Enter (cp : ℕ) (dn : Bool) where

open import Haskell.Prelude using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Maybe.Base using () renaming (maybe′ to maybeD)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.List.Base using (upTo)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Data.Bool.Base as DB

open import Anamorph.IR.Expr
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Word using (mod2)
open import Anamorph.Flow.Sem using (storeAt)
open import Anamorph.Flow.Sem.Prog using (putSlotsW; slotOffOf)
open import Anamorph.Flow.Frame.Slots.Bytes cp using (byteN)
open import Anamorph.Flow.Frame.Slots.Store cp dn using (puts-at; puts-miss; store-hb)
open import Anamorph.Flow.FixCall using (nameOff)
open import Anamorph.Flow.Sem.Ret using (SameLen; sl-nil; sl-cons)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)
import Haskell.Prim.Maybe as HM
import Data.List.Base as L
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (trans)

-- ---------------------------------------------------------------------------
-- Pointwise: two memories the same at a, the same at a after it

psm-pt : ∀ w s (g : Reg) v (m : Maybe ℤ) (ν ν′ : ℕ → ℤ) a → ν a ≡ ν′ a
       → maybeD (λ o → storeAt cp (bits (regW g)) (mod2 w (+ s ℤ.+ o)) v ν) ν m a
       ≡ maybeD (λ o → storeAt cp (bits (regW g)) (mod2 w (+ s ℤ.+ o)) v ν′) ν′ m a
psm-pt w s g v nothing  ν ν′ a h = h
psm-pt w s g v (just o) ν ν′ a h = puts-at (mod2 w (+ s ℤ.+ o)) v ν ν′ (upTo (ℕ._⊔_ 1 (bits (regW g) ℕ./ ℕ.suc cp))) a h

ps-pt : ∀ w s (gs : List Reg) (vs : List ℕ) (μ μ′ : ℕ → ℤ) a → μ a ≡ μ′ a → putSlotsW cp w s gs vs μ a ≡ putSlotsW cp w s gs vs μ′ a
ps-pt w s (g ∷ gs) (v ∷ vs) μ μ′ a h =
  psm-pt w s g v (slotOffOf (regName g)) (putSlotsW cp w s gs vs μ) (putSlotsW cp w s gs vs μ′) a (ps-pt w s gs vs μ μ′ a h)
ps-pt w s (g ∷ gs) []       μ μ′ a h = h
ps-pt w s []       _        μ μ′ a h = h

-- the return address pushed (or not)
push-pt : ∀ (b : DB.Bool) w x v (μ μ′ : ℕ → ℤ) a → μ a ≡ μ′ a → (DB.if b then storeAt cp w x v μ else μ) a ≡ (DB.if b then storeAt cp w x v μ′ else μ′) a
push-pt DB.true  w x v μ μ′ a h = puts-at x v μ μ′ (upTo (ℕ._⊔_ 1 (w ℕ./ ℕ.suc cp))) a h
push-pt DB.false w x v μ μ′ a h = h

-- ---------------------------------------------------------------------------
-- Memory holding bytes, after it

psm-hb : ∀ w s (g : Reg) v (m : Maybe ℤ) (ν : ℕ → ℤ) → (∀ a → ν a ≡ + byteN ν a)
       → ∀ a → maybeD (λ o → storeAt cp (bits (regW g)) (mod2 w (+ s ℤ.+ o)) v ν) ν m a
             ≡ + byteN (maybeD (λ o → storeAt cp (bits (regW g)) (mod2 w (+ s ℤ.+ o)) v ν) ν m) a
psm-hb w s g v nothing  ν h = h
psm-hb w s g v (just o) ν h = store-hb (bits (regW g)) (mod2 w (+ s ℤ.+ o)) v ν h

ps-hb : ∀ w s (gs : List Reg) (vs : List ℕ) (μ : ℕ → ℤ) → (∀ a → μ a ≡ + byteN μ a) → ∀ a → putSlotsW cp w s gs vs μ a ≡ + byteN (putSlotsW cp w s gs vs μ) a
ps-hb w s (g ∷ gs) (v ∷ vs) μ h = psm-hb w s g v (slotOffOf (regName g)) (putSlotsW cp w s gs vs μ) (ps-hb w s gs vs μ h)
ps-hb w s (g ∷ gs) []       μ h = h
ps-hb w s []       _        μ h = h

push-hb : ∀ (b : DB.Bool) w x v (μ : ℕ → ℤ) → (∀ a → μ a ≡ + byteN μ a) → ∀ a → (DB.if b then storeAt cp w x v μ else μ) a ≡ + byteN (DB.if b then storeAt cp w x v μ else μ) a
push-hb DB.true  w x v μ h = store-hb w x v μ h
push-hb DB.false w x v μ h = h

-- ---------------------------------------------------------------------------
-- Lists of slots, appended; registers of no offset skipped; stores missing

ps-app : ∀ w s (A B : List Reg) (V X : List ℕ) (μ : ℕ → ℤ) a → SameLen A V
       → putSlotsW cp w s (A L.++ B) (V L.++ X) μ a ≡ putSlotsW cp w s A V (putSlotsW cp w s B X μ) a
ps-app w s []      B []      X μ a sl-nil      = refl
ps-app w s (g ∷ A) B (v ∷ V) X μ a (sl-cons l) =
  psm-pt w s g v (slotOffOf (regName g)) (putSlotsW cp w s (A L.++ B) (V L.++ X) μ) (putSlotsW cp w s A V (putSlotsW cp w s B X μ)) a (ps-app w s A B V X μ a l)

psm-none : ∀ w s (g : Reg) v (m : HM.Maybe ℤ) (ν : ℕ → ℤ) a → m ≡ HM.Nothing
         → maybeD (λ o → storeAt cp (bits (regW g)) (mod2 w (+ s ℤ.+ o)) v ν) ν (HM.maybe nothing just m) a ≡ ν a
psm-none w s g v HM.Nothing ν a refl = refl

ps-skip : ∀ w s (ps R : List Reg) (V X : List ℕ) (μ : ℕ → ℤ) a → (∀ p → In p ps → nameOff (regName p) ≡ HM.Nothing) → SameLen ps V
        → putSlotsW cp w s (ps L.++ R) (V L.++ X) μ a ≡ putSlotsW cp w s R X μ a
ps-skip w s []       R []      X μ a h sl-nil      = refl
ps-skip w s (p ∷ ps) R (v ∷ V) X μ a h (sl-cons l) =
  trans (psm-none w s p v (nameOff (regName p)) (putSlotsW cp w s (ps L.++ R) (V L.++ X) μ) a (h p in-here)) (ps-skip w s ps R V X μ a (λ q i → h q (in-there i)) l)

psm-miss : ∀ w s (g : Reg) v (m : Maybe ℤ) (ν : ℕ → ℤ) a
         → (∀ o → m ≡ just o → ∀ i → In i (upTo (ℕ._⊔_ 1 (bits (regW g) ℕ./ ℕ.suc cp))) → a ≡ mod2 64 (+ mod2 w (+ s ℤ.+ o) ℤ.+ + i) → ⊥)
         → maybeD (λ o → storeAt cp (bits (regW g)) (mod2 w (+ s ℤ.+ o)) v ν) ν m a ≡ ν a
psm-miss w s g v nothing  ν a h = refl
psm-miss w s g v (just o) ν a h = puts-miss (mod2 w (+ s ℤ.+ o)) v ν (upTo (ℕ._⊔_ 1 (bits (regW g) ℕ./ ℕ.suc cp))) a (h o refl)

push-miss : ∀ (b : DB.Bool) w x v (μ : ℕ → ℤ) a → (b ≡ DB.true → ∀ i → In i (upTo (ℕ._⊔_ 1 (w ℕ./ ℕ.suc cp))) → a ≡ mod2 64 (+ x ℤ.+ + i) → ⊥)
          → (DB.if b then storeAt cp w x v μ else μ) a ≡ μ a
push-miss DB.true  w x v μ a h = puts-miss x v μ (upTo (ℕ._⊔_ 1 (w ℕ./ ℕ.suc cp))) a (h refl)
push-miss DB.false w x v μ a h = refl
