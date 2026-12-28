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
--
-- `memDse` is the definition the proof is of; what is compiled is
-- `memFast`, the same (Sound.agda's mem-eq) but in time quadratic in a
-- block's length: `memDse` asks again of each store between whether it is
-- dropped itself, which is exponential in a run of stores (an array's
-- initialisation); `memFast` gives each statement its answer once, from
-- the end (`flagsOf`).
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

memDse : (String → List String) → List Stmt → List Stmt
memDse ov []       = []
memDse ov (s ∷ ss) = dropOr ov s ss (memDse ov ss)

-- `stepOver` with whether a store between is dropped given (`f`).
stepF : (String → List String) → List String → Expr → W → Stmt → Bool → Maybe Bool
stepF ov ns a w (Assign r e)    f = if not (hasMem e) && not (hitsAny (ov (regName r)) ns) then Just False else Nothing
stepF ov ns a w (Store a2 e2)   f =
  if not (hasMem a2) && not (hasMem e2)
  then (if eqE a2 a && eqW (widthOf e2) w then Just True else (if f then Nothing else Just False))
  else Nothing
stepF ov ns a w Ret             f = Nothing
stepF ov ns a w (Call _ _ _ _)  f = Nothing
stepF ov ns a w (Goto _)        f = Nothing
stepF ov ns a w (IfGoto _ _)    f = Nothing
stepF ov ns a w (Switch _ _)    f = Nothing
stepF ov ns a w (Intrinsic _)   f = Nothing
stepF ov ns a w (Comment _)     f = Just False
stepF ov ns a w (Todo _ _)      f = Nothing
{-# COMPILE AGDA2HS stepF #-}

-- `overwritten`, each statement's answer given (`fs`, as `flagsOf`'s).
overF : (String → List String) → List String → Expr → W → List Stmt → List Bool → Bool
overF ov ns a w []       fs       = False
overF ov ns a w (s ∷ ss) []       = False
overF ov ns a w (s ∷ ss) (f ∷ fs) = maybe False (λ b → b || overF ov ns a w ss fs) (stepF ov ns a w s f)
{-# COMPILE AGDA2HS overF #-}

-- `deadStore` of a statement (False of all but a store), the answers of
-- those after it given.
deadF : (String → List String) → Stmt → List Stmt → List Bool → Bool
deadF ov (Store a e)       ss fs = elem sp0Name (namesE a) && not (hasMem a) && overF ov (namesE a) a (widthOf e) ss fs
deadF ov (Assign r e)      ss fs = False
deadF ov Ret               ss fs = False
deadF ov (Call t c xs rs)  ss fs = False
deadF ov (Goto g)          ss fs = False
deadF ov (IfGoto c g)      ss fs = False
deadF ov (Switch e gs)     ss fs = False
deadF ov (Intrinsic t)     ss fs = False
deadF ov (Comment t)       ss fs = False
deadF ov (Todo t r)        ss fs = False
{-# COMPILE AGDA2HS deadF #-}

consF : (String → List String) → Stmt → List Stmt → List Bool → List Bool
consF ov s ss fs = deadF ov s ss fs ∷ fs
{-# COMPILE AGDA2HS consF #-}

-- Whether each statement is dropped, from the end: each answer once.
flagsOf : (String → List String) → List Stmt → List Bool
flagsOf ov []       = []
flagsOf ov (s ∷ ss) = consF ov s ss (flagsOf ov ss)
{-# COMPILE AGDA2HS flagsOf #-}

keepF : List Stmt → List Bool → List Stmt
keepF []       fs       = []
keepF (s ∷ ss) []       = s ∷ ss
keepF (s ∷ ss) (f ∷ fs) = if f then keepF ss fs else s ∷ keepF ss fs
{-# COMPILE AGDA2HS keepF #-}

memFast : (String → List String) → List Stmt → List Stmt
memFast ov ss = keepF ss (flagsOf ov ss)
{-# COMPILE AGDA2HS memFast #-}

memBlock : (String → List String) → Block → Block
memBlock ov b = MkBlock (bStart b) (memFast ov (bStmts b)) (bTerm b)
{-# COMPILE AGDA2HS memBlock #-}

memDseB : (String → List String) → List Block → List Block
memDseB ov bs = map (memBlock ov) bs
{-# COMPILE AGDA2HS memDseB #-}
