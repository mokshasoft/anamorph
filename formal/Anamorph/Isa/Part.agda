-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads modules agda2hs compiles; formal/check.sh refuses
-- what --safe would.)
--
-- A write of part of a register, as the whole reads after: its bits at the
-- part's offset are the new ones, the others are kept (x86's AL and AH in
-- AX, the C28x's AL and AH in ACC). The semantics' register file says it of
-- no register in general (`PartWrite`); the register model's is shown to
-- have it. (A 32-bit write on x86-64, which clears the upper half, is a
-- write of the whole in the lifter, not one of a part.)
module Anamorph.Isa.Part where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base using (ℤ; +_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; _+_; _^_; _<_; _≤_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Haskell.Prelude using (True; String)
import Haskell.Prim.Tuple as HT

open import Anamorph.Flow.Live using (LiveCfg; lcOverlaps; lcParts; lcSplit; lcRegAt; partsAt)
open import Anamorph.Flow.Model using (Rows; overlapsOf; partsOf; splitOf; rowsOk)
open import Anamorph.Flow.Model.RegFile using (module ModelRF; mod2-small)
open import Anamorph.Flow.Sem using (RegFile)
open import Anamorph.IR.Expr
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Prim.Names.Maps using (In)
open import Anamorph.Word using (mod2)
open import Anamorph.Word.Insert using (insert; ins-<)
open import Anamorph.Word.Laws using (mod2-<)

-- | The whole, after one of its parts is written.
PartWrite : (cfg : LiveCfg) → RegFile cfg → Set
PartWrite cfg RF = ∀ r o p v ρ → RegFile.Ok RF ρ → In (+ o HT., p) (partsAt cfg r) → RegFile.Fits RF r
  → mod2 (bits (regW r)) (RegFile.write RF p v ρ (regName r)) ≡ insert o (bits (regW p)) v (mod2 (bits (regW r)) (ρ (regName r)))

module _ (cfg : LiveCfg) (rows : Rows) (W : String → Maybe ℕ)
  (rok       : rowsOk (lcRegAt cfg) rows ≡ True)
  (cfg-split : ∀ n → lcSplit cfg n ≡ splitOf rows (lcRegAt cfg) n)
  (cfg-parts : ∀ n → lcParts cfg n ≡ partsOf rows n)
  (cfg-ov    : ∀ n → lcOverlaps cfg n ≡ overlapsOf rows n) where

  open ModelRF cfg rows W
  open Proved rok cfg-split cfg-parts

  part-write-whole : PartWrite cfg (regFile cfg-ov)
  part-write-whole r o p v ρ ok i f = by (at p v ρ (regName r))
    where
    k = bits (regW r)
    n = bits (regW p)
    pa = pa-at r o p i
    whole : role (regName r) ≡ rWhole (proj₁ pa)
    whole = proj₁ (proj₂ pa)
    part : role (regName p) ≡ rPart (regName r) o
    part = wf-wp (regName r) (proj₁ pa) (regName p) o whole (proj₁ (proj₂ (proj₂ pa)))
    wide : mw (regName r) ≡ k
    wide = just-inj (trans (sym (wf-mach (regName r) (λ e → w≢p (trans (sym whole) e)))) f)
      where w≢p : ∀ {ps} → rWhole ps ≡ rPlain → ⊥
            w≢p ()
    x = mod2 k (ρ (regName r))
    by : At p v ρ (regName r) → mod2 k (write p v ρ (regName r)) ≡ insert o n v x
    by (at-self e _)           = ⊥-elim (rw-rp (trans (sym whole) (trans (cong role e) part)))
    by (at-part _ _ e _ _ _)   = ⊥-elim (rw-rp (trans (sym e) part))
    by (at-same _ _ no _)      = ⊥-elim (no o part)
    by (at-whole o′ e _ eq)    =
      trans (cong (mod2 k) (trans eq (cong +_ same)))
        (mod2-small k (insert o n v x) (ins-< o n k v x (mod2-< k (ρ (regName r))) (part-fit r o p i f)))
      where
      same : insert o′ (wd p) v (mod2 (mw (regName r)) (ρ (regName r))) ≡ insert o n v x
      same = trans (cong₂ (λ a b → insert a b v (mod2 (mw (regName r)) (ρ (regName r)))) (rp-inj₂ (trans (sym e) part)) (wd-fits p (ra-fits p (proj₂ (proj₂ (proj₂ pa))))))
               (cong (λ b → insert o n v (mod2 b (ρ (regName r)))) wide)
