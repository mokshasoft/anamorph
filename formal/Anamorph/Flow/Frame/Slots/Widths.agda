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

-- each region's variable, written with itself
regionsVersion : List Region → List Block
regionsVersion gs = MkBlock 0 (map (λ g → Assign (rgVar g) (RegE (rgVar g))) gs) TEnd ∷ []
{-# COMPILE AGDA2HS regionsVersion #-}
