-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: COMPILE pragmas; formal/check.sh refuses what --safe would.)
--
-- Instruction sets as tables: a pattern is the fields of an instruction
-- word from its lowest bit up, each a number that is fixed or one that is
-- free, as a manual draws an encoding (the other way round). From the one
-- pattern come both the decoder (`match`: the free fields' values) and the
-- encoder (`fill`), which Anamorph.Isa.Table.Sound proves inverse, for
-- every pattern.
--
-- A table's rows are tried in order, each with a condition on its fields
-- (what a manual writes as SEE, or excludes by prose); `clash` finds the
-- two fixed bits that keep two patterns apart.
module Anamorph.Isa.Table where

open import Haskell.Prelude

open import Anamorph.Prim

-- | So many bits: this number, or any.
data Field : Set where
  Fix : Integer → Integer → Field
  Free : Integer → Field
{-# COMPILE AGDA2HS Field #-}

Pattern : Set
Pattern = List Field
{-# COMPILE AGDA2HS Pattern #-}

consM : Integer → Maybe (List Integer) → Maybe (List Integer)
consM _ Nothing   = Nothing
consM v (Just vs) = Just (v ∷ vs)
{-# COMPILE AGDA2HS consM #-}

-- | The free fields' values, lowest first, of a word that has the fixed
-- ones (and nothing above the pattern).
match : Pattern → Integer → Maybe (List Integer)
match []             x = if eqI x 0 then Just [] else Nothing
match (Fix n v ∷ ps) x = if eqI (modI x (pow2 n)) v then match ps (divI x (pow2 n)) else Nothing
match (Free n ∷ ps)   x = consM (modI x (pow2 n)) (match ps (divI x (pow2 n)))
{-# COMPILE AGDA2HS match #-}

-- | The word with these values in the free fields.
fill : Pattern → List Integer → Integer
fill []             _        = 0
fill (Fix n v ∷ ps) vs       = addI v (mulI (pow2 n) (fill ps vs))
fill (Free n ∷ ps)   []       = mulI (pow2 n) (fill ps [])
fill (Free n ∷ ps)   (v ∷ vs) = addI v (mulI (pow2 n) (fill ps vs))
{-# COMPILE AGDA2HS fill #-}

-- | The fixed bits: where they are, and what they are.
maskOf : Pattern → Integer
maskOf []             = 0
maskOf (Fix n _ ∷ ps) = addI (subI (pow2 n) 1) (mulI (pow2 n) (maskOf ps))
maskOf (Free n ∷ ps)   = mulI (pow2 n) (maskOf ps)
{-# COMPILE AGDA2HS maskOf #-}

bitsOfP : Pattern → Integer
bitsOfP []             = 0
bitsOfP (Fix n v ∷ ps) = addI v (mulI (pow2 n) (bitsOfP ps))
bitsOfP (Free n ∷ ps)   = mulI (pow2 n) (bitsOfP ps)
{-# COMPILE AGDA2HS bitsOfP #-}

-- | Two patterns no word has both of: a bit fixed in both, and not alike.
clash : Pattern → Pattern → Bool
clash p q = not (eqI (andI (maskOf p) (bitsOfP q)) (andI (maskOf q) (bitsOfP p)))
{-# COMPILE AGDA2HS clash #-}

-- ---------------------------------------------------------------------------
-- A table

-- | A row: the pattern, the condition on the free fields, and what the
-- instruction is called (the instruction set's own type).
data Row (a : Set) : Set where
  MkRow : Pattern → (List Integer → Bool) → a → Row a
{-# COMPILE AGDA2HS Row #-}

-- | The row's values for a word, if it is the row's.
named : {a : Set} → (List Integer → Bool) → a → Maybe (List Integer) → Maybe (a × List Integer)
named _  _ Nothing   = Nothing
named ok o (Just vs) = if ok vs then Just (o , vs) else Nothing
{-# COMPILE AGDA2HS named #-}

rowFor : {a : Set} → Row a → Integer → Maybe (a × List Integer)
rowFor (MkRow p ok o) x = named ok o (match p x)
{-# COMPILE AGDA2HS rowFor #-}

orRow : {b : Set} → Maybe b → Maybe b → Maybe b
orRow (Just y) _ = Just y
orRow Nothing  m = m
{-# COMPILE AGDA2HS orRow #-}

-- | The first row that has the word.
decodeBy : {a : Set} → List (Row a) → Integer → Maybe (a × List Integer)
decodeBy []       _ = Nothing
decodeBy (r ∷ rs) x = orRow (rowFor r x) (decodeBy rs x)
{-# COMPILE AGDA2HS decodeBy #-}
