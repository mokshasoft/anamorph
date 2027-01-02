-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The variables' file (a model's with no rows: Model.Cfg's flatOf) is one
-- where a name overlaps itself alone, as Flow.Bits.Step asks (Flat).
module Anamorph.Flow.Bits.Flat where

open import Haskell.Prelude using (_==_; _||_; Bool; False; Integer; List; String; True; []; _∷_)
import Haskell.Prim.Maybe as HM
open import Data.Integer.Base using (+_)
open import Data.Maybe.Base using (Maybe)
open import Data.Nat.Base using (ℕ; _<_; _^_)
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)

open import Anamorph.Flow.Bits.Sound using (≤64)
open import Anamorph.Flow.Bits.Step using (Flat)
open import Anamorph.Flow.Model using (overlapsOf; partsOf; rowsOk; splitOf)
open import Anamorph.Flow.Model.RegFile using (module ModelRF)
open import Anamorph.Flow.Target using (lcOverlaps; lcParts; lcRegAt; lcSplit; LiveCfg)
open import Anamorph.IR.Expr using (Reg; regName; regW)
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Prim.Names using (memberN)
open import Anamorph.Word using (mod2)
open import Anamorph.Word.Laws using (mod2-id)
open import Anamorph.Word.Mask using (On)

module FlatFile (cfg : LiveCfg) (W : String → Maybe ℕ)
  (rok       : rowsOk (lcRegAt cfg) [] ≡ True)
  (cfg-split : ∀ n → lcSplit cfg n ≡ splitOf [] (lcRegAt cfg) n)
  (cfg-parts : ∀ n → lcParts cfg n ≡ partsOf [] n)
  (cfg-ov    : ∀ n → lcOverlaps cfg n ≡ overlapsOf [] n) where
  open ModelRF cfg [] W using (Fits; self-by; role; wd; write; wPl; module Proved)

  reads : ∀ r v ρ → write r v ρ (regName r) ≡ + mod2 (wd r) (+ v)
  reads r v ρ = self-by (role (regName r)) r v ρ

  -- (a number of the register's width, written and read as 64 bits)
  back : ∀ r v ρ → Fits r → v < 2 ^ bits (regW r) → mod2 64 (write r v ρ (regName r)) ≡ v
  back r v ρ f lt =
    trans (cong (mod2 64) (trans (reads r v ρ) (cong +_ (trans (cong (λ w → mod2 w (+ v)) (cong (λ m → wPl m (bits (regW r))) f))
                                                              (mod2-id (bits (regW r)) lt)))))
          (mod2-id 64 (NP.<-≤-trans lt (NP.^-monoʳ-≤ 2 (≤64 (regW r)))))

  flat : Flat cfg (Proved.regFile rok cfg-split cfg-parts cfg-ov)
  flat = record
    { apart = λ r n h → subst (λ l → memberN n l ≡ False) (sym (cfg-ov (regName r))) (cong (_|| False) h)
    ; own   = λ r v ρ ρ′ → trans (reads r v ρ) (sym (reads r v ρ′))
    ; bitsW = λ r v v′ ρ ρ′ m f lt lt′ p → subst₂ (On m) (sym (back r v ρ f lt)) (sym (back r v′ ρ′ f lt′)) p }
