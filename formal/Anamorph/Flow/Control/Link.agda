-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The passes on the control flow, for one function of the program:
-- their theorems as linking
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
open import Data.Nat.Base using (ℕ)
open import Anamorph.Flow.Control using (pruneUnreachable; constBranches; threadJumps; foldConds)
open import Anamorph.Flow.Control.Value using (module Values)
open import Anamorph.Flow.Control.Sim using (module Sim; CondsT)
open import Anamorph.Flow.Prop.Seeds using (NoDupK)
open import Anamorph.Prim.Names using (lookupM)
open import Data.Integer.Base using (+_)
import Haskell.Prim.Maybe as HM

module ControlLink (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env cp) (FO : FloatsOK cfg F)
                   (progP progQ : List Func)
                 (spMach : regName (pSp P) ∈N lcAll cfg)
                 (spNV : pVirtual P (regName (pSp P)) ≡ False) where
  open SameLink cfg F RFof P E progP progQ spMach spNV

  prune-fun : ∀ tv f → FunSim tv f (MkFunc (fEntry f) (pruneUnreachable (fEntry f) (fBlocks f)) (fRets f))
  prune-fun tv f = one-world tv f _ (λ n o r → Sim.prune-sim cfg F (RFof tv) (PQ.callsAt n tv) FO r)

  const-fun : ∀ tv f → FunSim tv f (MkFunc (fEntry f) (constBranches (fEntry f) (fBlocks f)) (fRets f))
  const-fun tv f = one-world tv f _ (λ n o r → Sim.const-sim cfg F (RFof tv) (PQ.callsAt n tv) FO r)

  thread-fun : ∀ tv f → CondsT (fBlocks f) → FunSim tv f (MkFunc (fEntry f) (threadJumps (fEntry f) (fBlocks f)) (fRets f))
  thread-fun tv f T = one-world tv f _ (λ n o r → Sim.thread-sim cfg F (RFof tv) (PQ.callsAt n tv) FO T r)

  fold-fun : ∀ tv f → NoDupK bStart (fBlocks f) → CondsT (fBlocks f) → FunSim tv f (MkFunc (fEntry f) (foldConds (fEntry f) (fBlocks f)) (fRets f))
  fold-fun tv f ND T = one-world tv f _ (λ n o r → Values.fold-sim cfg F (RFof tv) (PQ.callsAt n tv) FO ND T r)

  -- Each, of every function: the whole program.
  pruneF constF threadF foldF : Func → Func
  pruneF f  = MkFunc (fEntry f) (pruneUnreachable (fEntry f) (fBlocks f)) (fRets f)
  constF f  = MkFunc (fEntry f) (constBranches (fEntry f) (fBlocks f)) (fRets f)
  threadF f = MkFunc (fEntry f) (threadJumps (fEntry f) (fBlocks f)) (fRets f)
  foldF f   = MkFunc (fEntry f) (foldConds (fEntry f) (fBlocks f)) (fRets f)

  module PruneWhole (pe : progQ ≡ map pruneF progP) (ts : TailSub) where
    open MappedWhole pruneF (λ _ → refl) (λ _ → refl) pe (λ {n} {tv} {f} {σ} {e} {a} {σ1} → ts {n} {tv} {f} {σ} {e} {a} {σ1}) public
    open Whole (λ tv f e → prune-fun tv f) public

  module ConstWhole (pe : progQ ≡ map constF progP) (ts : TailSub) where
    open MappedWhole constF (λ _ → refl) (λ _ → refl) pe (λ {n} {tv} {f} {σ} {e} {a} {σ1} → ts {n} {tv} {f} {σ} {e} {a} {σ1}) public
    open Whole (λ tv f e → const-fun tv f) public

  module ThreadWhole (pe : progQ ≡ map threadF progP) (ts : TailSub)
                     (conds : ∀ tv f → lookupM (+ tv) PP.byEntry ≡ HM.Just f → CondsT (fBlocks f)) where
    open MappedWhole threadF (λ _ → refl) (λ _ → refl) pe (λ {n} {tv} {f} {σ} {e} {a} {σ1} → ts {n} {tv} {f} {σ} {e} {a} {σ1}) public
    open Whole (λ tv f e → thread-fun tv f (conds tv f e)) public

  module FoldWhole (pe : progQ ≡ map foldF progP) (ts : TailSub)
                   (nodup : ∀ tv f → lookupM (+ tv) PP.byEntry ≡ HM.Just f → NoDupK bStart (fBlocks f))
                   (conds : ∀ tv f → lookupM (+ tv) PP.byEntry ≡ HM.Just f → CondsT (fBlocks f)) where
    open MappedWhole foldF (λ _ → refl) (λ _ → refl) pe (λ {n} {tv} {f} {σ} {e} {a} {σ1} → ts {n} {tv} {f} {σ} {e} {a} {σ1}) public
    open Whole (λ tv f e → fold-fun tv f (nodup tv f e) (conds tv f e)) public
