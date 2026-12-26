-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Frame.Slots, which agda2hs compiles.)
--
-- A callee's entry memory (Sem.Prog's putSlotsW over the pushed return
-- address), pointwise: the facts step 3's link reads at a call (plan 0.16,
-- framePass step 3, enterR).
module Anamorph.Flow.Frame.Slots.Enter where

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
open import Anamorph.Flow.Frame.Slots.Bytes using (byteN)
open import Anamorph.Flow.Frame.Slots.Store using (puts-at; store-hb)

-- ---------------------------------------------------------------------------
-- Pointwise: two memories the same at a, the same at a after it

psm-pt : ∀ w s (g : Reg) v (m : Maybe ℤ) (ν ν′ : ℕ → ℤ) a → ν a ≡ ν′ a
       → maybeD (λ o → storeAt (bits (regW g)) (mod2 w (+ s ℤ.+ o)) v ν) ν m a
       ≡ maybeD (λ o → storeAt (bits (regW g)) (mod2 w (+ s ℤ.+ o)) v ν′) ν′ m a
psm-pt w s g v nothing  ν ν′ a h = h
psm-pt w s g v (just o) ν ν′ a h = puts-at (mod2 w (+ s ℤ.+ o)) v ν ν′ (upTo (ℕ._⊔_ 1 (bits (regW g) ℕ./ 8))) a h

ps-pt : ∀ w s (gs : List Reg) (vs : List ℕ) (μ μ′ : ℕ → ℤ) a → μ a ≡ μ′ a → putSlotsW w s gs vs μ a ≡ putSlotsW w s gs vs μ′ a
ps-pt w s (g ∷ gs) (v ∷ vs) μ μ′ a h =
  psm-pt w s g v (slotOffOf (regName g)) (putSlotsW w s gs vs μ) (putSlotsW w s gs vs μ′) a (ps-pt w s gs vs μ μ′ a h)
ps-pt w s (g ∷ gs) []       μ μ′ a h = h
ps-pt w s []       _        μ μ′ a h = h

-- the return address pushed (or not)
push-pt : ∀ (b : DB.Bool) w x v (μ μ′ : ℕ → ℤ) a → μ a ≡ μ′ a → (DB.if b then storeAt w x v μ else μ) a ≡ (DB.if b then storeAt w x v μ′ else μ′) a
push-pt DB.true  w x v μ μ′ a h = puts-at x v μ μ′ (upTo (ℕ._⊔_ 1 (w ℕ./ 8))) a h
push-pt DB.false w x v μ μ′ a h = h

-- ---------------------------------------------------------------------------
-- Memory holding bytes, after it

psm-hb : ∀ w s (g : Reg) v (m : Maybe ℤ) (ν : ℕ → ℤ) → (∀ a → ν a ≡ + byteN ν a)
       → ∀ a → maybeD (λ o → storeAt (bits (regW g)) (mod2 w (+ s ℤ.+ o)) v ν) ν m a
             ≡ + byteN (maybeD (λ o → storeAt (bits (regW g)) (mod2 w (+ s ℤ.+ o)) v ν) ν m) a
psm-hb w s g v nothing  ν h = h
psm-hb w s g v (just o) ν h = store-hb (bits (regW g)) (mod2 w (+ s ℤ.+ o)) v ν h

ps-hb : ∀ w s (gs : List Reg) (vs : List ℕ) (μ : ℕ → ℤ) → (∀ a → μ a ≡ + byteN μ a) → ∀ a → putSlotsW w s gs vs μ a ≡ + byteN (putSlotsW w s gs vs μ) a
ps-hb w s (g ∷ gs) (v ∷ vs) μ h = psm-hb w s g v (slotOffOf (regName g)) (putSlotsW w s gs vs μ) (ps-hb w s gs vs μ h)
ps-hb w s (g ∷ gs) []       μ h = h
ps-hb w s []       _        μ h = h

push-hb : ∀ (b : DB.Bool) w x v (μ : ℕ → ℤ) → (∀ a → μ a ≡ + byteN μ a) → ∀ a → (DB.if b then storeAt w x v μ else μ) a ≡ + byteN (DB.if b then storeAt w x v μ else μ) a
push-hb DB.true  w x v μ h = store-hb w x v μ h
push-hb DB.false w x v μ h = h
