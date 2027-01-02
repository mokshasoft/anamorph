-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- Check (1) proved: where `retsKept` says so, every return of the
-- function writes each of its results (`SameLink.RetsKept`, the premise
-- of dse, foldTemps, casesFromTests and splitPointers).
module Anamorph.Flow.Rets.Sound where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Relation.Binary.PropositionalEquality using (sym; trans; cong; cong₂)
open import Data.Unit.Base using (tt)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Target using (lcAll; lcParts; LiveCfg)
open import Anamorph.Flow.Sem using (Floats; RegFile; Name)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.SameLink
open import Data.Nat.Base using (ℕ)
open import Anamorph.Flow.Rets
open import Anamorph.Flow.Live.Parts using (all-In)
open import Anamorph.Flow.Webs.Graph using (all-elem)
open import Anamorph.Prim.Names.Member using (_∈N_)

module RetsSound (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env cp) (progP progQ : List Func)
                 (spMach : regName (pSp P) ∈N lcAll cfg) (spNV : pVirtual P (regName (pSp P)) ≡ False) where
  open SameLink cfg F RFof P E progP progQ spMach spNV using (RetCov; RetsKept)
  open ProgEval cfg F using (coveredB)

  covers-eq : ∀ (gs : List Reg) n → coversRet cfg gs n ≡ coveredB gs n
  covers-eq []       n = refl
  covers-eq (r ∷ gs) n = cong (λ b → elem n (lcParts cfg (regName r)) || b) (covers-eq gs n)

  term-ok : ∀ f t → termRets cfg (fRets f) t ≡ True → RetCov f t
  term-ok f (TRet xs)     h = λ n e → trans (sym (covers-eq (map argReg xs) n)) (all-elem (coversRet cfg (map argReg xs)) n (fRets f) h e)
  term-ok f (TFall _)     h = tt
  term-ok f (TGoto _)     h = tt
  term-ok f (TIf _ _ _)   h = tt
  term-ok f (TSwitch _ _) h = tt
  term-ok f TEnd          h = tt

  -- the check, of a function: its theorem's premise
  rets-kept : ∀ f → retsKept cfg (fRets f) (fBlocks f) ≡ True → RetsKept f
  rets-kept f h b i = term-ok f (bTerm b) (all-In (λ (b′ : Block) → termRets cfg (fRets f) (bTerm b′)) (fBlocks f) b h i)

  -- The check by an analysis's own configuration, naming the parts as the
  -- program's (Sem.CfgTr): the premise too.
  module ByParts (cfgA : LiveCfg) (partsA : ∀ x → lcParts cfgA x ≡ lcParts cfg x) where
    covers-A : ∀ (gs : List Reg) n → coversRet cfgA gs n ≡ coveredB gs n
    covers-A []       n = refl
    covers-A (r ∷ gs) n = cong₂ (λ a b → a || b) (cong (elem n) (partsA (regName r))) (covers-A gs n)

    term-okA : ∀ f t → termRets cfgA (fRets f) t ≡ True → RetCov f t
    term-okA f (TRet xs)     h = λ n e → trans (sym (covers-A (map argReg xs) n)) (all-elem (coversRet cfgA (map argReg xs)) n (fRets f) h e)
    term-okA f (TFall _)     h = tt
    term-okA f (TGoto _)     h = tt
    term-okA f (TIf _ _ _)   h = tt
    term-okA f (TSwitch _ _) h = tt
    term-okA f TEnd          h = tt

    rets-keptA : ∀ f → retsKept cfgA (fRets f) (fBlocks f) ≡ True → RetsKept f
    rets-keptA f h b i = term-okA f (bTerm b) (all-In (λ (b′ : Block) → termRets cfgA (fRets f) (bTerm b′)) (fBlocks f) b h i)
