-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- A register model's views (plan 0.16, item 6): its registers with named
-- parts, each row a whole and its parts from the low bits up. What
-- overlaps what, what a write wholly overwrites and what parts exactly
-- make a register up are computed from the rows here, extracted, so
-- that the configuration the passes run with is the one the register
-- file of Model/RegFile.agda is built from (IR.hs's views, rmOverlaps,
-- rmParts, rmSplit).
module Anamorph.Flow.Model where

open import Haskell.Prelude hiding (Eq)

open import Anamorph.IR.Expr
open import Anamorph.IR.EvalI using (bitsI)
open import Anamorph.Prim using (addI; eqI; leI)
open import Haskell.Data.Maybe using (isJust)

Rows : Set
Rows = List (String × List String)
{-# COMPILE AGDA2HS Rows #-}

-- What overlaps a name, and its parts, by the row it is in.
viewOf : Rows → String → Maybe (List String × List String)
viewOf []              _ = Nothing
viewOf ((w , ps) ∷ rs) r =
  if r == w then Just (w ∷ ps , ps) else (if elem r ps then Just (r ∷ w ∷ [] , []) else viewOf rs r)
{-# COMPILE AGDA2HS viewOf #-}

-- The names sharing any bits with r (r included).
overlapsOf : Rows → String → List String
overlapsOf rs n = maybe (n ∷ []) fst (viewOf rs n)
{-# COMPILE AGDA2HS overlapsOf #-}

viewParts : Rows → String → List String
viewParts rs n = maybe [] snd (viewOf rs n)
{-# COMPILE AGDA2HS viewParts #-}

-- The names wholly overwritten by writing r (r included).
partsOf : Rows → String → List String
partsOf rs r = r ∷ viewParts rs r
{-# COMPILE AGDA2HS partsOf #-}

-- A register's width, by the machine's registers.
widthAt : (String → Maybe Reg) → String → Integer
widthAt regAt n = maybe 0 (λ q → bitsI (regW q)) (regAt n)
{-# COMPILE AGDA2HS widthAt #-}

sumWidths : (String → Maybe Reg) → List String → Integer
sumWidths _     []       = 0
sumWidths regAt (p ∷ ps) = addI (widthAt regAt p) (sumWidths regAt ps)
{-# COMPILE AGDA2HS sumWidths #-}

splitBy : (String → Maybe Reg) → String → List String → List String
splitBy _     _ []         = []
splitBy regAt r (p ∷ ps) = if eqI (sumWidths regAt (p ∷ ps)) (widthAt regAt r) then p ∷ ps else []
{-# COMPILE AGDA2HS splitBy #-}

-- The parts that exactly make up r, from the low bits up; none when r has
-- none, or has bits no part names.
splitOf : Rows → (String → Maybe Reg) → String → List String
splitOf rs regAt r = splitBy regAt r (viewParts rs r)
{-# COMPILE AGDA2HS splitOf #-}

-- ---------------------------------------------------------------------------
-- The rows well formed (Model/RegFile.agda's laws hold of a model whose
-- rows pass): no name twice in all the rows, each whole and each part a
-- machine register (each part named as itself), a row's parts no wider
-- together than its whole, and a whole no parts exactly make up with
-- just the one part (its low bits).

namesOf : Rows → List String
namesOf []              = []
namesOf ((w , ps) ∷ rs) = w ∷ (ps ++ namesOf rs)
{-# COMPILE AGDA2HS namesOf #-}

distinct : List String → Bool
distinct []       = True
distinct (x ∷ xs) = not (elem x xs) && distinct xs
{-# COMPILE AGDA2HS distinct #-}

namedAt : (String → Maybe Reg) → String → Bool
namedAt regAt q = maybe False (λ r → regName r == q) (regAt q)
{-# COMPILE AGDA2HS namedAt #-}

single : List String → Bool
single []           = False
single (_ ∷ [])     = True
single (_ ∷ _ ∷ _)  = False
{-# COMPILE AGDA2HS single #-}

rowOk : (String → Maybe Reg) → String × List String → Bool
rowOk regAt (w , ps) =
  isJust (regAt w) && (all (namedAt regAt) ps && (leI (sumWidths regAt ps) (widthAt regAt w)
                                                 && (not (null (splitBy regAt w ps)) || single ps)))
{-# COMPILE AGDA2HS rowOk #-}

rowsOk : (String → Maybe Reg) → Rows → Bool
rowsOk regAt rs = distinct (namesOf rs) && all (rowOk regAt) rs
{-# COMPILE AGDA2HS rowsOk #-}
