-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The structured C's steps over any state: C.Sem's, with what a statement
-- does (`X`), how it is cut (`K`) and what an expression's value is (`V`)
-- given. The printed C walks the same tree as the structured C, over its
-- own variables and memory, so it differs in these three alone.
module Anamorph.C.Steps where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _,_,_)
import Haskell.Prelude as HP
open import Data.Integer.Base using (+_)
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import Data.Nat.Base using (ℕ) renaming (zero to z; suc to 1+)

open import Anamorph.C.Cont
open import Anamorph.C.Tree
open import Anamorph.Flow.Sem using (Event)
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt

-- How a run ends, in a state of S.
data FinalS (S : Set) : Set where
  sRet : List Arg → S → FinalS S
  sEnd : S → FinalS S
  sOut : Integer → S → FinalS S
  sCut : FinalS S

module Steps (S : Set)
  (X : S → Stmt → S → List Event → Set) (K : S → Stmt → List Event → Set) (V : S → Expr → ℕ → Set)
  -- the function's body (where a goto finds its label)
  (body : List CTree) where

  forTest : Stmt → Cond → Stmt → List CTree → Cont → Pos
  forTest i c u b k = Cnd c (At b (Kloop (For i c u) b k)) (At [] k)

  -- (C.Sem's Step, its constructors' names with a t)
  data Step : Pos → S → List Event → Pos → S → Set where
    tNext     : ∀ {p p′ σ} → next body p ≡ HP.Just p′ → Step p σ [] p′ σ
    tStmt     : ∀ {s ss k σ σ′ e} → X σ s σ′ e → Step (At (CStmt s ∷ ss) k) σ e (At ss k) σ′
    tAfter    : ∀ {s d t f σ σ′ e} → X σ s σ′ e → Step (Cnd (After s d) t f) σ e (Cnd d t f) σ′
    tTestT    : ∀ {x t f σ v} → V σ x (1+ v) → Step (Cnd (Test x) t f) σ [] t σ
    tTestF    : ∀ {x t f σ} → V σ x z → Step (Cnd (Test x) t f) σ [] f σ
    tForE     : ∀ {i c u b ss k σ σ′ e} → X σ i σ′ e → Step (At (CLoop (For i c u) b ∷ ss) k) σ e (forTest i c u b (Kseq ss k)) σ′
    tForR     : ∀ {i c u b k σ σ′ e} → X σ u σ′ e → Step (At [] (Kloop (For i c u) b k)) σ e (forTest i c u b k) σ′
    tSwitch   : ∀ {x cs ss k σ v a ss′ k′} → V σ x v → caseFor cs (+ v) ≡ HP.Just a → findLabel a body Kstop ≡ HP.Just (ss′ HP., k′)
              → Step (At (CSwitch x cs ∷ ss) k) σ [] (At ss′ k′) σ
    tSwitchS  : ∀ {x arms ss k σ v b later} → V σ x v → pickArm (+ v) arms ≡ HP.Just (b HP., later)
              → Step (At (CSwitchS x arms ∷ ss) k) σ [] (At b (armsK later (Kswitch (Kseq ss k)))) σ
    tSwitchSN : ∀ {x arms ss k σ v} → V σ x v → pickArm (+ v) arms ≡ HP.Nothing → Step (At (CSwitchS x arms ∷ ss) k) σ [] (At ss k) σ

  data Stop : Pos → S → List Event → FinalS S → Set where
    uRet     : ∀ {xs ss k σ} → Stop (At (CRet xs ∷ ss) k) σ [] (sRet xs σ)
    uRetCall : ∀ {t c args rs ss k σ σ′ e} → X σ (Call t c args rs) σ′ e → Stop (At (CRetCall (Call t c args rs) ∷ ss) k) σ e (sRet (retArgs rs) σ′)
    uEnd     : ∀ {σ} → Stop (At [] Kstop) σ [] (sEnd σ)
    uOut     : ∀ {l ss k σ} → findLabel l body Kstop ≡ HP.Nothing → Stop (At (CGoto l ∷ ss) k) σ [] (sOut l σ)
    uOutSw   : ∀ {x cs ss k σ v a} → V σ x v → caseFor cs (+ v) ≡ HP.Just a → findLabel a body Kstop ≡ HP.Nothing
             → Stop (At (CSwitch x cs ∷ ss) k) σ [] (sOut a σ)
    uStmt    : ∀ {s ss k σ e} → K σ s e → Stop (At (CStmt s ∷ ss) k) σ e sCut
    uRetCut  : ∀ {s ss k σ e} → K σ s e → Stop (At (CRetCall s ∷ ss) k) σ e sCut
    uRetDone : ∀ {s ss k σ σ′ e} → X σ s σ′ e → Stop (At (CRetCall s ∷ ss) k) σ e sCut
    uAfter   : ∀ {s d t f σ e} → K σ s e → Stop (Cnd (After s d) t f) σ e sCut
    uForE    : ∀ {i c u b ss k σ e} → K σ i e → Stop (At (CLoop (For i c u) b ∷ ss) k) σ e sCut
    uForR    : ∀ {i c u b k σ e} → K σ u e → Stop (At [] (Kloop (For i c u) b k)) σ e sCut

  data Runs : Pos → S → List Event → FinalS S → Set where
    tCut  : ∀ {p σ} → Runs p σ [] sCut
    tStop : ∀ {p σ e fin} → Stop p σ e fin → Runs p σ e fin
    tStep : ∀ {p σ p′ σ′ e e′ fin} → Step p σ e p′ σ′ → Runs p′ σ′ e′ fin → Runs p σ (e ++ˡ e′) fin
