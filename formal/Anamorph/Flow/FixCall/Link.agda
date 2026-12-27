-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- fixCall of the whole program (plan 0.16, section 3, item 4): each
-- function's runs are the fixed blocks' runs in the same world
-- (FixCall.Sound's `runs-fix`), so every function keeps its meaning and,
-- by Sem.SameLink, the program does.
module Anamorph.Flow.FixCall.Link where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Live using (LiveCfg; lcAll; lcSigs)
open import Anamorph.Prim.Names.Laws using (_∈N_)
open import Anamorph.Flow.Sem using (Floats; RegFile)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.SameLink
open import Data.Nat.Base using (ℕ)
open import Anamorph.Flow.FixCall using (Sigs; fixBlocks)
open import Anamorph.Flow.FixCall.Sound using (module FixGraph; fixB)
open import Anamorph.Flow.Sem.Tails using (TargetsIn)
open import Anamorph.Flow.Pipeline.Targets using (map-blk)

-- fixCall of a function.
fixF : Sigs → Func → Func
fixF sigs f = MkFunc (fEntry f) (fixBlocks sigs (fBlocks f)) (fRets f)

-- Its blocks' ends are the same: no new target.
fix-tgt : ∀ sigs f → TargetsIn (fEntry f) (fBlocks f) (fBlocks (fixF sigs f))
fix-tgt sigs f = map-blk (fEntry f) (fBlocks f) (fixB sigs) (λ b x j → j)

module FixLink (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env cp)
               (progP progQ : List Func)
               (spMach : regName (pSp P) ∈N lcAll cfg)
               (spNV : pVirtual P (regName (pSp P)) ≡ False)
               (sigs : Sigs) (sg : lcSigs cfg ≡ sigs) where
  open SameLink cfg F RFof P E progP progQ spMach spNV

  fix-fun : ∀ tv f → FunSim tv f (fixF sigs f)
  fix-fun tv f = one-world tv f _ (λ n o r → FixGraph.runs-fix cfg F (RFof tv) (PQ.callsAt n tv) sigs sg r)

  module FixWhole (pe : progQ ≡ map (fixF sigs) progP) (ts : TailSub) where
    open MappedWhole (fixF sigs) (λ _ → refl) (λ _ → refl) pe (λ {n} {tv} {f} {σ} {e} {a} {σ1} → ts {n} {tv} {f} {σ} {e} {a} {σ1}) public
    open Whole (λ tv f e → fix-fun tv f) public
