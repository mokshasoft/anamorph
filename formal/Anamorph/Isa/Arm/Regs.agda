-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads modules agda2hs compiles; formal/check.sh refuses
-- what --safe would.)
--
-- ARM's configuration: the register model with the registers and flags of
-- its table (Anamorph.Isa.Arm.Table) and no views, as the passes'
-- configurations are made (Anamorph.Flow.Model.Cfg), its register file, and
-- temporaries with names of their own. Of no world of calls.
open import Anamorph.Flow.Model using (Rows)
open import Anamorph.Flow.Model.Cfg using (FnCfg)
open import Anamorph.IR.EvalI using (MachineI)
open import Anamorph.IR.Expr
open import Data.List.Base using (List)
open import Haskell.Prelude using (String; Bool)

module Anamorph.Isa.Arm.Regs (mach : Rows) (io : String → Bool) (ioRead : Expr → Bool) (kept save regs : List String)
  (mi : MachineI) (fn : FnCfg) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using ([]; _∷_; map; _++_)
import Data.Maybe.Base as M
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Haskell.Prelude using (Maybe; Just; Nothing; if_then_else_; _==_; Char)
import Haskell.Prelude as HP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)

open import Anamorph.Flow.Live using (LiveCfg)
open import Anamorph.Flow.Model.Cfg using (ModelCfg; MkModelCfg; liveCfgOf)
open import Anamorph.Flow.Model.RegFile using (module ModelRF)
open import Anamorph.Flow.Sem using (RegFile; module RegFile)
open import Anamorph.Isa.Arm.Insn
open import Anamorph.Isa.Arm.Lift
open import Anamorph.Isa.Part using (PartWrite; part-write-whole)
open import Anamorph.Prim.Names.Laws using (_∉N_; _∈N_; ∈-∷; ¬∈→∉)

-- ---------------------------------------------------------------------------
-- The registers, and the temporaries

armRegs : List Reg
armRegs = map core (R0 ∷ R1 ∷ R2 ∷ R3 ∷ R4 ∷ R5 ∷ R6 ∷ R7 ∷ R8 ∷ R9 ∷ R10 ∷ R11 ∷ R12 ∷ SP ∷ LR ∷ [])
  ++ (ccEQ ∷ ccCS ∷ ccMI ∷ ccVS ∷ ccHI ∷ ccLT ∷ ccLE ∷ [])

regIn : List Reg → String → Maybe Reg
regIn []       n = Nothing
regIn (r ∷ rs) n = if n == regName r then Just r else regIn rs n

letter : W → Char
letter W1  = 'b'
letter W8  = 'c'
letter W16 = 'h'
letter W32 = 'w'
letter W64 = 'd'

marks : ℕ → String
marks zero    = []
marks (suc k) = '\'' ∷ marks k

-- | tmpw, tmpw', tmpw'', ...
tmp : ℕ → W → Reg
tmp k w = MkReg ('t' ∷ 'm' ∷ 'p' ∷ letter w ∷ marks k) w

-- | A name's width, for those that are no machine registers: the
-- temporaries, and the stack pointer a function is entered with.
widths : String → M.Maybe ℕ
widths ('t' ∷ 'm' ∷ 'p' ∷ 'b' ∷ _) = M.just 1
widths ('t' ∷ 'm' ∷ 'p' ∷ 'c' ∷ _) = M.just 8
widths ('t' ∷ 'm' ∷ 'p' ∷ 'h' ∷ _) = M.just 16
widths ('t' ∷ 'm' ∷ 'p' ∷ 'w' ∷ _) = M.just 32
widths ('t' ∷ 'm' ∷ 'p' ∷ 'd' ∷ _) = M.just 64
widths ('s' ∷ 'p' ∷ '0' ∷ [])      = M.just 32
widths _                           = M.nothing

model : ModelCfg
model = MkModelCfg [] mach (regIn armRegs) io ioRead kept save regs mi

cfg : LiveCfg
cfg = liveCfgOf model fn

RF : RegFile cfg
RF = ModelRF.Proved.regFile cfg [] widths refl (λ n → refl) (λ n → refl) (λ n → refl)

PW : PartWrite cfg RF
PW = part-write-whole cfg [] widths refl (λ n → refl) (λ n → refl) (λ n → refl)

private
  marks-inj : ∀ j k → marks j ≡ marks k → j ≡ k
  marks-inj zero    zero    e = refl
  marks-inj (suc j) (suc k) e = cong suc (marks-inj j k (cong tail e))
    where tail : String → String
          tail []       = []
          tail (_ ∷ cs) = cs

  after4 : String → String
  after4 (_ ∷ _ ∷ _ ∷ _ ∷ cs) = cs
  after4 cs                   = cs

-- | No temporary's name is another's, and each fits.
apart-tmp : ∀ j u k w → (j ≡ k → ⊥) → regName (tmp j u) ∉N (regName (tmp k w) ∷ [])
apart-tmp j u k w ne = ¬∈→∉ (regName (tmp j u)) (regName (tmp k w) ∷ []) (λ i → by (∈-∷ (regName (tmp j u)) (regName (tmp k w)) [] i))
  where by : regName (tmp j u) ≡ regName (tmp k w) ⊎ regName (tmp j u) ∈N [] → HP.⊥
        by (inj₁ e) = ⊥-elim (ne (marks-inj j k (cong after4 e)))
        by (inj₂ ())

fits-tmp : ∀ k w → RegFile.Fits RF (tmp k w)
fits-tmp k W1  = refl
fits-tmp k W8  = refl
fits-tmp k W16 = refl
fits-tmp k W32 = refl
fits-tmp k W64 = refl
