-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads modules agda2hs compiles; formal/check.sh refuses
-- what --safe would.)
--
-- ARM's configuration: the register model with the registers and flags of
-- its table (Anamorph.Isa.Arm.Table) and no views, as the passes'
-- configurations are made (Anamorph.Flow.Model.Cfg), and a function's
-- register file (`File`): of any widths for the names that are no
-- registers, each temporary's its own. Of no world of calls.
open import Anamorph.Flow.Model using (Rows)
open import Anamorph.Flow.Model.Cfg using (FnCfg)
open import Anamorph.IR.EvalI using (MachineI)
open import Anamorph.IR.Expr
open import Data.List.Base using (List)
open import Haskell.Prelude using (String; Bool)

module Anamorph.Isa.Arm.Regs (mach : Rows) (io : String → Bool) (ioRead : Expr → Bool) (kept save regs : List String)
  (mi : MachineI) (fn : FnCfg) where

import Data.Bool.Base as DB
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base using (ℤ; +_)
open import Data.List.Base using ([])
import Data.Maybe.Base as M
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (∃; _×_; _,_)
open import Haskell.Prelude using (Maybe; Just; Nothing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

open import Anamorph.Flow.Live using (LiveCfg; lcRegAt)
open import Anamorph.Flow.Model.Cfg using (ModelCfg; MkModelCfg; liveCfgOf)
open import Anamorph.Flow.Model.RegFile using (module ModelRF; mod2-small)
open import Anamorph.Flow.Sem using (RegFile; module RegFile)
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Isa.Arm.Names public
open import Anamorph.Isa.Part using (PartWrite; part-write-whole)
open import Anamorph.Word using (mod2)
open import Data.Nat.Properties using (m^n>0)

model : ModelCfg
model = MkModelCfg [] mach (regIn armRegs) io ioRead kept save regs mi

cfg : LiveCfg
cfg = liveCfgOf model fn

-- | A function's file, by the widths of its names.
module File (Wd : String → M.Maybe ℕ) (own : Own Wd) where

  RF : RegFile cfg
  RF = ModelRF.Proved.regFile cfg [] Wd refl (λ n → refl) (λ n → refl) (λ n → refl)

  PW : PartWrite cfg RF
  PW = part-write-whole cfg [] Wd refl (λ n → refl) (λ n → refl) (λ n → refl)

  fits-tmp : ∀ k w → RegFile.Fits RF (tmp k w)
  fits-tmp k w = own k w

-- | A state of one function's file, as one of another's: its registers, and
-- nothing of its other names.
module _ (W₁ W₂ : String → M.Maybe ℕ) where
  private
    module F₁ = ModelRF cfg [] W₁
    module F₂ = ModelRF cfg [] W₂

    only : Maybe Reg → ℤ → ℤ
    only (Just _) x = x
    only Nothing  x = + 0

    held : ∀ m x y w w′ → (∀ v → F₁.wOf m x ≡ M.just v → y ≡ + mod2 v y) → F₂.wOf m w ≡ M.just w′ → only m y ≡ + mod2 w′ (only m y)
    held (Just r) x y w w′ h e = h w′ e
    held Nothing  x y w w′ h e = cong +_ (sym (mod2-small w′ 0 (m^n>0 2 w′)))

  carry : ∀ ρ → F₁.Ok ρ → ∃ λ ρ′ → F₂.Ok ρ′ × (∀ r → lcRegAt cfg (regName r) ≡ Just r → ρ′ (regName r) ≡ ρ (regName r))
  carry ρ ok = (λ n → only (lcRegAt cfg n) (ρ n))
    , record { ok-range = λ n w e → held (lcRegAt cfg n) (W₁ n) (ρ n) (W₂ n) w (F₁.ok-range ok n) e ; ok-part = λ n w o () }
    , λ r e → cong (λ m → only m (ρ (regName r))) e
