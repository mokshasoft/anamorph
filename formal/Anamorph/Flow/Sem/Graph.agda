-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- What a function means (plan 0.16, section 3): from a block, its
-- statements run and its end picks where to go on; a run ends at a return,
-- at an end, in a jump out of the function, or (cut) at the start of any
-- block or after its statements, so a run that does not end is seen by
-- each of its beginnings, and so are the calls before an end that cannot
-- be taken.
-- What is seen of a run: its calls, in order, and how it ends.
module Anamorph.Flow.Sem.Graph where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import Data.Nat.Base using (ℕ) renaming (zero to z; suc to 1+)
open import Data.Integer.Base using (+_)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Live using (LiveCfg; byAddr)
open import Anamorph.Flow.Sem
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Prim.Names.Maps using (In)

import Haskell.Prim.Maybe as HM

-- The target of a jump table, by the value.
nthT : ℕ → List Integer → Maybe Integer
nthT _     []       = nothing
nthT z     (t ∷ _)  = just t
nthT (1+ i) (_ ∷ ts) = nthT i ts

-- Where a block's end goes.
data Next : Set where
  goTo  : Integer → Next
  goRet : List Arg → Next
  goEnd : Next

-- How a run ends.
data Final : Set where
  fRet : List Arg → St → Final
  fEnd : St → Final
  fOut : Integer → St → Final
  fCut : Final

module GraphCore (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd : World) where
  open Run cfg F RF Wd

  data Go (σ : St) : Term → Next → Set where
    gRet  : ∀ {xs} → Go σ (TRet xs) (goRet xs)
    gEnd  : Go σ TEnd goEnd
    gFall : ∀ {n} → Go σ (TFall n) (goTo n)
    gGoto : ∀ {g} → Go σ (TGoto g) (goTo g)
    gIfT  : ∀ {c g n v} → evalS σ c ≡ just (1+ v) → Go σ (TIf c g n) (goTo g)
    gIfF  : ∀ {c g n} → evalS σ c ≡ just z → Go σ (TIf c g n) (goTo n)
    -- A switch goes where its cases send the value (CFG.hs's caseFor); a
    -- value they do not have goes nowhere: what happens is not known, and
    -- the run is cut before the end.
    gSw   : ∀ {e cs v a} → evalS σ e ≡ just v → caseFor cs (+ v) ≡ HM.Just a → Go σ (TSwitch e cs) (goTo a)

  mutual
    -- A run of the blocks bs from the address a.
    data Runs (bs : List Block) : Integer → St → List Event → Final → Set where
      rCut   : ∀ {a σ} → Runs bs a σ [] fCut
      -- cut after a block's statements, before its end: the calls of a
      -- block whose end cannot be taken are seen too
      rStop  : ∀ {a b σ σ′ e} → lookupM a (byAddr bs) ≡ HM.Just b → Exec σ (bStmts b) σ′ e → Runs bs a σ e fCut
      rStopIn : ∀ {a b σ e} → lookupM a (byAddr bs) ≡ HM.Just b → ExecCut σ (bStmts b) e → Runs bs a σ e fCut
      rOut   : ∀ {a σ} → lookupM a (byAddr bs) ≡ HM.Nothing → Runs bs a σ [] (fOut a σ)
      rBlock : ∀ {a b σ σ′ e e′ nx fin} → lookupM a (byAddr bs) ≡ HM.Just b
             → Exec σ (bStmts b) σ′ e → Go σ′ (bTerm b) nx → Then bs nx σ′ e′ fin
             → Runs bs a σ (e ++ˡ e′) fin

    -- What follows a block's end.
    data Then (bs : List Block) : Next → St → List Event → Final → Set where
      tTo  : ∀ {a σ e fin} → Runs bs a σ e fin → Then bs (goTo a) σ e fin
      tRet : ∀ {xs σ} → Then bs (goRet xs) σ [] (fRet xs σ)
      tEnd : ∀ {σ} → Then bs goEnd σ [] (fEnd σ)

-- As Flow.Sem's Run: the constructors those of every world.
module Graph (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd : World) where
  open GraphCore cfg F RF Wd public hiding (gRet; gEnd; gFall; gGoto; gIfT; gIfF; gSw; rCut; rStop; rStopIn; rOut; rBlock; tTo; tRet; tEnd)
  open GraphCore cfg F RF public using (gRet; gEnd; gFall; gGoto; gIfT; gIfF; gSw; rCut; rStop; rStopIn; rOut; rBlock; tTo; tRet; tEnd)
