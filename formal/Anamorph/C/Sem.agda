-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- What the structured C of a function means (plan 0.16, section 4, C2),
-- CompCert's Clight's way: a state is a position (Anamorph.C.Cont's Pos:
-- the statements left and a continuation, what follows them: the rest of
-- a list, a loop to go round again, a switch to leave; or a condition
-- being decided, part by part) and the machine's state. A statement of the IR runs as
-- Flow.Sem's; a goto finds its label in the function's body, with the
-- continuation there (Clight's find_label), so a jump into or out of a
-- nested statement needs no case of its own. What is seen is Graph.agda's:
-- the calls in order and how the run ends (a return, an end, a jump out
-- of the function, or cut anywhere).
module Anamorph.C.Sem where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing)
import Haskell.Prelude as HP
open import Data.Maybe.Base using (just)
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import Data.Nat.Base using (ℕ) renaming (zero to z; suc to 1+)
open import Data.Integer.Base using (+_)

import Haskell.Prim.Maybe as HM

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.C.Tree
open import Anamorph.C.Cont
open import Anamorph.Flow.Live using (LiveCfg)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Graph using (Final; fRet; fEnd; fOut; fCut)

-- A state: a position and the machine's state.
record CState : Set where
  constructor ⟪_,_⟫
  field
    csPos : Pos
    csSt  : St

module CSemCore (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd : World)
  -- the function's body (where a goto finds its label)
  (body : List CTree) where
  open Run cfg F RF Wd

  -- (a for's test, after its first statement or its update)
  forTest : Stmt → Cond → Stmt → List CTree → Cont → Pos
  forTest i c u b k = Cnd c (At b (Kloop (For i c u) b k)) (At [] k)

  -- One step: what it makes seen, the state after.
  data Step : CState → List Event → CState → Set where
    -- what reads nothing of the state (Cont's next)
    sNext    : ∀ {p p′ σ} → next body p ≡ HP.Just p′ → Step ⟪ p , σ ⟫ [] ⟪ p′ , σ ⟫
    sStmt    : ∀ {s ss k σ σ′ e} → Exec1 σ s σ′ e → Step ⟪ At (CStmt s ∷ ss) k , σ ⟫ e ⟪ At ss k , σ′ ⟫
    -- a condition's statement, then the rest of it
    sAfter   : ∀ {s d t f σ σ′ e} → Exec1 σ s σ′ e → Step ⟪ Cnd (After s d) t f , σ ⟫ e ⟪ Cnd d t f , σ′ ⟫
    sTestT   : ∀ {x t f σ v} → evalS σ x ≡ just (1+ v) → Step ⟪ Cnd (Test x) t f , σ ⟫ [] ⟪ t , σ ⟫
    sTestF   : ∀ {x t f σ} → evalS σ x ≡ just z → Step ⟪ Cnd (Test x) t f , σ ⟫ [] ⟪ f , σ ⟫
    -- a for: its first statement then its test; at each round's end its
    -- update then its test
    sForE    : ∀ {i c u b ss k σ σ′ e} → Exec1 σ i σ′ e
             → Step ⟪ At (CLoop (For i c u) b ∷ ss) k , σ ⟫ e ⟪ forTest i c u b (Kseq ss k) , σ′ ⟫
    sForR    : ∀ {i c u b k σ σ′ e} → Exec1 σ u σ′ e
             → Step ⟪ At [] (Kloop (For i c u) b k) , σ ⟫ e ⟪ forTest i c u b k , σ′ ⟫
    -- a switch to labels: the case's target, as a goto
    sSwitch  : ∀ {x cs ss k σ v a ss′ k′} → evalS σ x ≡ just v → caseFor cs (+ v) ≡ HP.Just a → findLabel a body Kstop ≡ HP.Just (ss′ , k′)
             → Step ⟪ At (CSwitch x cs ∷ ss) k , σ ⟫ [] ⟪ At ss′ k′ , σ ⟫
    -- a structured switch: the arm picked and those after it, then out;
    -- no arm picked, out
    sSwitchS : ∀ {x arms ss k σ v b later} → evalS σ x ≡ just v → pickArm (+ v) arms ≡ HP.Just (b , later)
             → Step ⟪ At (CSwitchS x arms ∷ ss) k , σ ⟫ [] ⟪ At b (armsK later (Kswitch (Kseq ss k))) , σ ⟫
    sSwitchSN : ∀ {x arms ss k σ v} → evalS σ x ≡ just v → pickArm (+ v) arms ≡ HP.Nothing
             → Step ⟪ At (CSwitchS x arms ∷ ss) k , σ ⟫ [] ⟪ At ss k , σ ⟫

  -- How a state ends the run in one step: what it makes seen.
  data Stop : CState → List Event → Final → Set where
    eRet     : ∀ {xs ss k σ} → Stop ⟪ At (CRet xs ∷ ss) k , σ ⟫ [] (fRet xs σ)
    eRetCall : ∀ {t c args rs ss k σ σ′ e} → Exec1 σ (Call t c args rs) σ′ e
             → Stop ⟪ At (CRetCall (Call t c args rs) ∷ ss) k , σ ⟫ e (fRet (retArgs rs) σ′)
    -- falling off the end of the body
    eEnd     : ∀ {σ} → Stop ⟪ At [] Kstop , σ ⟫ [] (fEnd σ)
    -- a goto to no label of the body: out of the function
    eOut     : ∀ {l ss k σ} → findLabel l body Kstop ≡ HP.Nothing → Stop ⟪ At (CGoto l ∷ ss) k , σ ⟫ [] (fOut l σ)
    eOutSw   : ∀ {x cs ss k σ v a} → evalS σ x ≡ just v → caseFor cs (+ v) ≡ HP.Just a → findLabel a body Kstop ≡ HP.Nothing
             → Stop ⟪ At (CSwitch x cs ∷ ss) k , σ ⟫ [] (fOut a σ)
    -- cut inside a statement: the calls before the cut seen
    kStmt    : ∀ {s ss k σ e} → Cut1 σ s e → Stop ⟪ At (CStmt s ∷ ss) k , σ ⟫ e fCut
    kRetCall : ∀ {s ss k σ e} → Cut1 σ s e → Stop ⟪ At (CRetCall s ∷ ss) k , σ ⟫ e fCut
    -- cut after the call of `return f(…)`, before it returns (as a run
    -- of the blocks may be cut after a block's statements)
    kRetDone : ∀ {s ss k σ σ′ e} → Exec1 σ s σ′ e → Stop ⟪ At (CRetCall s ∷ ss) k , σ ⟫ e fCut
    kAfter   : ∀ {s d t f σ e} → Cut1 σ s e → Stop ⟪ Cnd (After s d) t f , σ ⟫ e fCut
    kForE    : ∀ {i c u b ss k σ e} → Cut1 σ i e → Stop ⟪ At (CLoop (For i c u) b ∷ ss) k , σ ⟫ e fCut
    kForR    : ∀ {i c u b k σ e} → Cut1 σ u e → Stop ⟪ At [] (Kloop (For i c u) b k) , σ ⟫ e fCut

  -- A run from a state: cut anywhere, or steps then an end.
  data Runs : CState → List Event → Final → Set where
    rCut  : ∀ {s} → Runs s [] fCut
    rStop : ∀ {s e fin} → Stop s e fin → Runs s e fin
    rStep : ∀ {s s′ e e′ fin} → Step s e s′ → Runs s′ e′ fin → Runs s (e ++ˡ e′) fin

  -- A run of the function: from its body's start.
  RunsF : St → List Event → Final → Set
  RunsF σ e fin = Runs ⟪ At body Kstop , σ ⟫ e fin
