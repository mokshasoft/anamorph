-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- Step 3's regions in the function's file (plan 0.16, section 3): the
-- file's widths are the table of the function's versions (Model/Widths:
-- CodeFits), so each region's variable, used or not, is given one by a
-- version of its own that names it (`regionsVersion`, among the versions
-- Decompile.hs checks): step 3's link's fitsV (Pipeline/FrameModel.agda).
module Anamorph.Flow.Frame.Slots.Widths where

open import Haskell.Prelude
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Frame.Slots.Types using (Region; rgVar)
open import Anamorph.Flow.FixCall using (Sigs; isSlot)
open import Anamorph.Flow.Frame.Sp using (sp0Name)

-- each region's variable, written with itself
regionsVersion : List Region → List Block
regionsVersion gs = MkBlock 0 (map (λ g → Assign (rgVar g) (RegE (rgVar g))) gs) TEnd ∷ []
{-# COMPILE AGDA2HS regionsVersion #-}

-- The names a region may not have (the program's check, step 3's link:
-- Link/Names.agda's sigIn and retIn): each signature's parameters and
-- each function's results, but slots, among them.
nameIn : List String → String → Bool
nameIn ns n = isSlot n || elem n ns
{-# COMPILE AGDA2HS nameIn #-}

namesIn : List String → List String → Bool
namesIn ns xs = all (nameIn ns) xs
{-# COMPILE AGDA2HS namesIn #-}

sigsIn : List String → Sigs → Bool
sigsIn ns sigs = all (λ tp → namesIn ns (map regName (snd tp))) sigs
{-# COMPILE AGDA2HS sigsIn #-}

retsIn : List String → List (List String) → Bool
retsIn ns rss = all (namesIn ns) rss
{-# COMPILE AGDA2HS retsIn #-}

-- No function's result the stack pointer's, nor sp0 (Frame/Sp/Link.agda's
-- retsPlain; over: the names that overlap the stack pointer).
plainIn : List String → String → Bool
plainIn over n = not (elem n over || n == sp0Name)
{-# COMPILE AGDA2HS plainIn #-}

retsPlainIn : List String → List (List String) → Bool
retsPlainIn over rss = all (all (plainIn over)) rss
{-# COMPILE AGDA2HS retsPlainIn #-}
