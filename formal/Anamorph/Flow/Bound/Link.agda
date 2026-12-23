-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- boundSwitches's step, for one function of the program (plan 0.16,
-- section 3, the whole program, item 3): its theorem as linking asks it
-- (`FunSim`, Sem.SameLink's relations). A run of the function in the
-- input program, its calls those of the input, crosses to the output's
-- calls (Sem.Same, from calls that keep the relations), where the step's
-- theorem (Bound.Sound) takes it to a run of the blocks with the keys
-- dropped.
module Anamorph.Flow.Bound.Link where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Nat.Base using (ℕ)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Live using (LiveCfg; lcAll)
open import Anamorph.Prim.Names.Laws using (_∈N_)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Live.Step using (module Steps)
open import Anamorph.Flow.Sem using (St; regs; Floats; RegFile; module RegFile)
open import Anamorph.Flow.Sem.Graph using (Final; fRet; fEnd; fOut; fCut; module Graph)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.Same using (module SameW)
open import Anamorph.Flow.Sem.SameLink
open import Anamorph.Flow.Bound using (boundStep)
open import Anamorph.Flow.Bound.Sound using (module BoundSound)
open import Anamorph.Prim.Names using (AddrMap)
open import Anamorph.Prim.Names.Maps using (In)

module BoundLink (cfg : LiveCfg) (F : Floats) (RF : RegFile cfg) (P : Proto) (E : Env) (FO : FloatsOK cfg F)
                 (progP progQ : List Func)
                 (spMach : regName (pSp P) ∈N lcAll cfg)
                 (spNV : pVirtual P (regName (pSp P)) ≡ False) where
  open RegFile RF
  open SameLink cfg F RF P E progP progQ spMach spNV

  -- The step, of a function: the same entry and returns.
  boundF : AddrMap (List Integer) → Func → Func
  boundF kept f = MkFunc (fEntry f) (boundStep cfg (fEntry f) kept (fBlocks f)) (fRets f)

  -- The step's theorem, of one function: given that its calls meet
  -- liveness's premise in the output program (Sem.CallSpecs proves it of
  -- each call from the configuration's facts).
  bound-fun : ∀ kept f → (∀ n b → In b (fBlocks f) → Steps.AllCalls cfg F RF (PQ.callsAt n) (PQ.callsAt n) (bStmts b))
            → FunSim f (boundF kept f)
  bound-fun kept f calls =
    one-world f (boundStep cfg (fEntry f) kept (fBlocks f))
      (λ n o r → BoundSound.bound-sound cfg F RF (PQ.callsAt n) FO (fBlocks f) (fEntry f) kept (calls n) o r)
