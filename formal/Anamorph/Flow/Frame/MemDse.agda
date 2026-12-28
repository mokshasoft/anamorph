-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- framePass's step 3c (plan 0.16, G3): a store to memory that a later
-- store of the same bytes overwrites (the same address, read from no
-- memory, the same width), with nothing between that reads memory, calls,
-- runs an intrinsic, or writes a register the address reads, is dropped. A frame whose address escapes keeps its objects in memory
-- after step 3, and the entry's `push {r3, lr}` that only makes room
-- stores r3 there before the code's own store: kept, it reads a register
-- with no C value (a parameter then). Proved in MemDse/Sound.agda: from states the same, the
-- output's run ends in a state the same as the input's.
module Anamorph.Flow.Frame.MemDse where

{-# FOREIGN AGDA2HS
{-# OPTIONS_GHC -Wno-unused-matches #-}
#-}

open import Haskell.Prelude

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Equal using (eqE)
open import Anamorph.Flow.Prop using (hasMem)
open import Anamorph.Flow.Frame.Sp using (sp0Name)

-- One of the names in the list.
hitsAny : List String → List String → Bool
hitsAny ov []       = False
hitsAny ov (n ∷ ns) = elem n ov || hitsAny ov ns
{-# COMPILE AGDA2HS hitsAny #-}

-- A statement after the store to drop: Just True the store that
-- overwrites it, Just False one that may come between, Nothing one that
-- may not (`ns`: the names the address reads; `ov`: the names a register's
-- write may change, rmOverlaps; `ss`: the statements after it). A store
-- between may write any bytes, but is kept itself (both runs write them).
mutual
  stepOver : (String → List String) → List String → Expr → W → Stmt → List Stmt → Maybe Bool
  stepOver ov ns a w (Assign r e)    ss = if not (hasMem e) && not (hitsAny (ov (regName r)) ns) then Just False else Nothing
  stepOver ov ns a w (Store a2 e2)   ss =
    if not (hasMem a2) && not (hasMem e2)
    then (if eqE a2 a && eqW (widthOf e2) w then Just True else (if deadStore ov a2 e2 ss then Nothing else Just False))
    else Nothing
  stepOver ov ns a w Ret             ss = Nothing
  stepOver ov ns a w (Call _ _ _ _)  ss = Nothing
  stepOver ov ns a w (Goto _)        ss = Nothing
  stepOver ov ns a w (IfGoto _ _)    ss = Nothing
  stepOver ov ns a w (Switch _ _)    ss = Nothing
  stepOver ov ns a w (Intrinsic _)   ss = Nothing
  stepOver ov ns a w (Comment _)     ss = Just False
  stepOver ov ns a w (Todo _ _)      ss = Nothing

  overwritten : (String → List String) → List String → Expr → W → List Stmt → Bool
  overwritten ov ns a w []       = False
  overwritten ov ns a w (s ∷ ss) = maybe False (λ b → b || overwritten ov ns a w ss) (stepOver ov ns a w s ss)

  -- A store to the stack (its address reads sp0: no device register)
  -- whose bytes the statements after it overwrite first.
  deadStore : (String → List String) → Expr → Expr → List Stmt → Bool
  deadStore ov a e ss = elem sp0Name (namesE a) && not (hasMem a) && overwritten ov (namesE a) a (widthOf e) ss
{-# COMPILE AGDA2HS stepOver #-}
{-# COMPILE AGDA2HS overwritten #-}
{-# COMPILE AGDA2HS deadStore #-}

dropOr : (String → List String) → Stmt → List Stmt → List Stmt → List Stmt
dropOr ov (Store a e)       ss rest = if deadStore ov a e ss then rest else Store a e ∷ rest
dropOr ov (Assign r e)      ss rest = Assign r e ∷ rest
dropOr ov Ret               ss rest = Ret ∷ rest
dropOr ov (Call t c xs rs)  ss rest = Call t c xs rs ∷ rest
dropOr ov (Goto g)          ss rest = Goto g ∷ rest
dropOr ov (IfGoto c g)      ss rest = IfGoto c g ∷ rest
dropOr ov (Switch e gs)     ss rest = Switch e gs ∷ rest
dropOr ov (Intrinsic t)     ss rest = Intrinsic t ∷ rest
dropOr ov (Comment t)       ss rest = Comment t ∷ rest
dropOr ov (Todo t r)        ss rest = Todo t r ∷ rest
{-# COMPILE AGDA2HS dropOr #-}

memDse : (String → List String) → List Stmt → List Stmt
memDse ov []       = []
memDse ov (s ∷ ss) = dropOr ov s ss (memDse ov ss)
{-# COMPILE AGDA2HS memDse #-}

memBlock : (String → List String) → Block → Block
memBlock ov b = MkBlock (bStart b) (memDse ov (bStmts b)) (bTerm b)
{-# COMPILE AGDA2HS memBlock #-}

memDseB : (String → List String) → List Block → List Block
memDseB ov bs = map (memBlock ov) bs
{-# COMPILE AGDA2HS memDseB #-}
