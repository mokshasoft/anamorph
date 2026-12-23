-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The passes on the control flow, for one function of the program (plan
-- 0.16, section 3, the whole program, item 3): their theorems as linking
-- asks them (`FunSim`, Sem.SameLink's relations), each from its theorem in
-- one world (Control.Sim) by `one-world`.
module Anamorph.Flow.Control.Link where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Live using (LiveCfg; lcAll)
open import Anamorph.Prim.Names.Laws using (_∈N_)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Sem using (Floats; RegFile)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.SameLink
open import Anamorph.Flow.Control using (pruneUnreachable; constBranches; threadJumps; foldConds)
open import Anamorph.Flow.Control.Sim using (module Sim; CondsT)
open import Anamorph.Flow.Prop.Seeds using (NoDupK)

module ControlLink (cfg : LiveCfg) (F : Floats) (RF : RegFile cfg) (P : Proto) (E : Env) (FO : FloatsOK cfg F)
                   (progP progQ : List Func)
                 (spMach : regName (pSp P) ∈N lcAll cfg)
                 (spNV : pVirtual P (regName (pSp P)) ≡ False) where
  open SameLink cfg F RF P E progP progQ spMach spNV

  prune-fun : ∀ f → FunSim f (MkFunc (fEntry f) (pruneUnreachable (fEntry f) (fBlocks f)) (fRets f))
  prune-fun f = one-world f _ (λ n o r → Sim.prune-sim cfg F RF (PQ.callsAt n) FO r)

  const-fun : ∀ f → FunSim f (MkFunc (fEntry f) (constBranches (fEntry f) (fBlocks f)) (fRets f))
  const-fun f = one-world f _ (λ n o r → Sim.const-sim cfg F RF (PQ.callsAt n) FO r)

  thread-fun : ∀ f → CondsT (fBlocks f) → FunSim f (MkFunc (fEntry f) (threadJumps (fEntry f) (fBlocks f)) (fRets f))
  thread-fun f T = one-world f _ (λ n o r → Sim.thread-sim cfg F RF (PQ.callsAt n) FO T r)

  fold-fun : ∀ f → NoDupK bStart (fBlocks f) → CondsT (fBlocks f) → FunSim f (MkFunc (fEntry f) (foldConds (fEntry f) (fBlocks f)) (fRets f))
  fold-fun f ND T = one-world f _ (λ n o r → Sim.fold-sim cfg F RF (PQ.callsAt n) FO ND T r)
