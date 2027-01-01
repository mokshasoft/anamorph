-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- A function of names with its values at some names kept: here the function
-- itself. In the Haskell (formal/agda2hs.yaml) the values are in a
-- Data.Map, made once for each function given (Anamorph.Prim.Containers):
-- the register model's tables are asked at every register a pass meets, and
-- searched as lists they were most of the decompiler's time on Hexagon,
-- which has the most rows. Trusted: the GHC function gives f n for every n,
-- whatever the names.
module Anamorph.Prim.Table where

open import Haskell.Prelude

tabulate : {A : Set} → List String → (String → A) → String → A
tabulate _ f = f
