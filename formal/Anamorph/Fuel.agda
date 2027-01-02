-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: COMPILE pragmas; formal/check.sh refuses what --safe would.)
--
-- A count of steps that may still be taken, for what has no measure that
-- Agda sees: the passes' searches, and how long a run of the printed C is.
module Anamorph.Fuel where

data Fuel : Set where
  Done : Fuel
  More : Fuel → Fuel
{-# COMPILE AGDA2HS Fuel #-}

dbl : Fuel → Fuel
dbl Done     = Done
dbl (More f) = More (More (dbl f))
{-# COMPILE AGDA2HS dbl #-}
