-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: COMPILE pragmas; formal/check.sh refuses what --safe would.)
--
-- The structured C of a function: Structure.hs's
-- C, over the statements and expressions of the Agda IR (Anamorph.IR.Stmt,
-- Anamorph.IR.Expr). Bridge.hs converts the typed tree to it. A label is a
-- block's address (Structure.hs's relabel gives them back); a condition is
-- Cond.hs's (a test, statements run before one, `&&`, `||`).
module Anamorph.C.Tree where

open import Haskell.Prelude hiding (Eq)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt

-- A condition: a test of a one-bit expression, a statement run before
-- one, both (`&&`, the second only if the first holds), one of them
-- (`||`, the second only if the first does not).
data Cond : Set where
  Test  : Expr → Cond
  After : Stmt → Cond → Cond
  Both  : Cond → Cond → Cond
  OneOf : Cond → Cond → Cond
{-# COMPILE AGDA2HS Cond #-}

-- A loop: `do … while (c)`, `for (;;)`, `while (c)`, `for (i; c; u)`.
data LoopKind : Set where
  DoWhile : Cond → LoopKind
  Forever : LoopKind
  While   : Cond → LoopKind
  For     : Stmt → Cond → Stmt → LoopKind
{-# COMPILE AGDA2HS LoopKind #-}

-- A switch's label: a value, or `default`.
data Label : Set where
  Is      : Integer → Label
  Default : Label
{-# COMPILE AGDA2HS Label #-}

-- A statement of the structured C.
data CTree : Set where
  CStmt    : Stmt → CTree
  CIf      : Cond → List CTree → List CTree → CTree
  CLoop    : LoopKind → List CTree → CTree
  CGoto    : Integer → CTree
  CIfGoto  : Cond → Integer → CTree
  CBreak   : CTree
  CIfBreak : Cond → CTree
  CContinue : CTree
  CLabel   : Integer → CTree
  CRet     : List Arg → CTree
  -- a switch that jumps to labels (the cases' targets)
  CSwitch  : Expr → Cases → CTree
  -- `return f(…);`, `return e;`: a statement (a call, or an assignment of e
  -- to the variable returned), then the return of these
  CRetOf   : Stmt → List Arg → CTree
  -- a structured switch: each arm's labels and body (a body of a break
  -- for the cases that go straight to the join)
  CSwitchS : Expr → List (List Label × List CTree) → CTree
{-# COMPILE AGDA2HS CTree #-}
