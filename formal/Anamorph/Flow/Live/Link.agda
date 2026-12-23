-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- dse, for one function of the program (plan 0.16, section 3, the whole
-- program, item 3): its theorem as linking asks it (`FunSim`), from
-- Live.Dse's, which holds up to what is live (`match-world`); given check
-- (1), what a return's values read kept, and that the function's calls
-- meet liveness's premise in the output program (Sem.CallSpecs).
module Anamorph.Flow.Live.Link where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Product.Base using (Σ; _,_; _×_)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Live using (LiveCfg; lcAll; dse)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Live.Step using (module Steps)
open import Anamorph.Flow.Live.Dse using (module Dse; Match)
open import Anamorph.Flow.Sem using (Floats; RegFile)
open import Anamorph.Flow.Sem.Graph using (Final; module Graph)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.SameLink
open import Anamorph.Prim.Names.Laws using (_∈N_)
open import Anamorph.Prim.Names.Maps using (In)

module DseLink (cfg : LiveCfg) (F : Floats) (RF : RegFile cfg) (P : Proto) (E : Env) (FO : FloatsOK cfg F)
               (progP progQ : List Func)
               (spMach : regName (pSp P) ∈N lcAll cfg)
                 (spNV : pVirtual P (regName (pSp P)) ≡ False) where
  open SameLink cfg F RF P E progP progQ spMach spNV

  done-sim : ∀ n {bs′ a τ e fin} → Dse.Done cfg F RF (PQ.callsAt n) (PQ.callsAt n) FO bs′ a τ e fin
           → Σ Final (λ fin′ → Graph.Runs cfg F RF (PQ.callsAt n) bs′ a τ e fin′ × Match cfg fin fin′)
  done-sim n (Dse.done fin′ r m) = fin′ , r , m

  dse-fun : ∀ f → RetsKept f → RetNames
          → (∀ n b → In b (fBlocks f) → Steps.AllCalls cfg F RF (PQ.callsAt n) (PQ.callsAt n) (bStmts b))
          → FunSim f (MkFunc (fEntry f) (dse cfg (fBlocks f)) (fRets f))
  dse-fun f K RN calls =
    match-world f (dse cfg (fBlocks f)) K RN
      (λ n o r → done-sim n (Dse.dse-ok cfg F RF (PQ.callsAt n) (PQ.callsAt n) FO (fBlocks f) (calls n) o r))
