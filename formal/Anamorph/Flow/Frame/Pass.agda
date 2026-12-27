-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- framePass as one function (plan 0.16, section 3, "framePass into the
-- chain"), of the steps proved each: every return given the function's
-- results (`retsAnn`, the semantics reads a return's arguments), the
-- stack pointer's rewrite (step 1, Sp), dse (step 2) by the guard the
-- pipeline's dse has (`kept`: every return gives the results, so dse's
-- theorem holds without a premise of them), the slots to variables
-- (step 3, Slots, where Frame.hs gives the frame's regions and the
-- program's check takes the function), and dse twice (step 3b: the saves
-- and the dead writes of the regions' variables). Frame.hs calls it; the
-- analyses (the offsets, the regions, the configurations) are its inputs.
-- (u: the memory cell's bits; dn: the stack grows down)
open import Haskell.Prelude hiding (Eq)

module Anamorph.Flow.Frame.Pass (u : Integer) (dn : Bool) where

-- (agda2hs gives every function the module's parameters; a clause that
-- does not read them is no mistake of the code)
{-# FOREIGN AGDA2HS
{-# OPTIONS_GHC -Wno-unused-matches #-}
#-}

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names using (AddrMap)
open import Anamorph.Flow.Live using (LiveCfg; dse)
open import Anamorph.Flow.Pipeline using (kept)
open import Anamorph.Flow.Frame.Sp using (SpCfg; SpAt; spRewrite)
open import Anamorph.Flow.Frame.Slots.Types using (Region; FrameIO)
open import Anamorph.Flow.Frame.Slots u dn using (slotsRewrite)

-- A return given the results, each its own register, before what it
-- gives already (the results left in stack slots).
retTerm : List Reg → Term → Term
retTerm rs (TRet xs) = TRet (map (λ r → MkArg r (RegE r)) rs ++ xs)
retTerm _  t         = t
{-# COMPILE AGDA2HS retTerm #-}

retsAnn : List Reg → List Block → List Block
retsAnn rs bs = map (λ b → MkBlock (bStart b) (bStmts b) (retTerm rs (bTerm b))) bs
{-# COMPILE AGDA2HS retsAnn #-}

-- Steps 1 and 2 (what Frame.hs's analysis of the slots reads), or nothing
-- where the stack pointer's offsets fail their check.
framePre : LiveCfg → LiveCfg → SpCfg → Integer → AddrMap SpAt → List Reg → List Block → Maybe (List Block)
framePre cfgA cfgD sc entry offs rs bs =
  fmap (kept True cfgD (map regName rs) (dse cfgD)) (spRewrite cfgA sc entry offs (retsAnn rs bs))
{-# COMPILE AGDA2HS framePre #-}

-- Step 3 with its dse, where the function has a frame of its own (case
-- 1: the program's check takes it) and its slots pass the check.
frameSlots : LiveCfg → SpCfg → List String → Maybe (List Region × FrameIO) → List Block → List Block
frameSlots cfgS sc rets fr b2 =
  maybe b2 (λ gso → maybe b2 (λ b3 → kept True cfgS rets (dse cfgS) (kept True cfgS rets (dse cfgS) b3))
                                (slotsRewrite sc (fst gso) (snd gso) b2)) fr
{-# COMPILE AGDA2HS frameSlots #-}

-- The whole pass. Where the offsets fail their check, only the returns'
-- results are given.
framePassA : LiveCfg → LiveCfg → LiveCfg → SpCfg → Integer → AddrMap SpAt → List Reg
           → Maybe (List Region × FrameIO) → List Block → List Block
framePassA cfgA cfgD cfgS sc entry offs rs fr bs =
  maybe (retsAnn rs bs) (frameSlots cfgS sc (map regName rs) fr) (framePre cfgA cfgD sc entry offs rs bs)
{-# COMPILE AGDA2HS framePassA #-}
