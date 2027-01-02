-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- Check (1), the calling convention's, of each function (formal/README.md):
-- every return of a function writes each of its results. The passes that
-- read a return through what is live (dse, foldTemps, casesFromTests,
-- splitPointers) take it (`SameLink.RetsKept`); anamorph runs this check
-- where they do, and a function that fails is not given them.
-- Proved in Rets/Sound.agda.
module Anamorph.Flow.Rets where

open import Haskell.Prelude hiding (Eq)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Target using (lcParts; LiveCfg)

-- A name some register of a return wholly covers (a register is among
-- its parts).
coversRet : LiveCfg → List Reg → String → Bool
coversRet _   []       _ = False
coversRet cfg (r ∷ rs) n = elem n (lcParts cfg (regName r)) || coversRet cfg rs n
{-# COMPILE AGDA2HS coversRet #-}

-- A block's end gives the results, if it is a return.
termRets : LiveCfg → List String → Term → Bool
termRets cfg rs (TRet xs)      = all (coversRet cfg (map argReg xs)) rs
termRets _   _  (TFall _)      = True
termRets _   _  (TGoto _)      = True
termRets _   _  (TIf _ _ _)    = True
termRets _   _  (TSwitch _ _)  = True
termRets _   _  TEnd           = True
{-# COMPILE AGDA2HS termRets #-}

retsKept : LiveCfg → List String → List Block → Bool
retsKept cfg rs bs = all (λ b → termRets cfg rs (bTerm b)) bs
{-# COMPILE AGDA2HS retsKept #-}
