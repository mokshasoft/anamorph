-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | The primitives of formal/Anamorph/Prim.agda that GHC's own functions
-- are not total for: each gives what the Agda definition gives, also where
-- GHC's would fail. Part of the trusted list (formal/agda2hs.yaml).
module Anamorph.Prim.GHC
  ( pow2
  , divI
  , modI
  , quotI
  , remI
  , popcntI
  , ctzI
  , clzI
  , bitLenI
  ) where

import           Data.Bits ((.&.), popCount, testBit)

-- | 2^k; 0 for a negative k.
pow2 :: Integer -> Integer
pow2 k = if k < 0 then 0 else 2 ^ k

-- | div and mod; by 0, 0 and x.
divI, modI :: Integer -> Integer -> Integer
divI x d = if d == 0 then 0 else div x d
modI x d = if d == 0 then x else mod x d

-- | quot and rem; by 0, 0 and x.
quotI, remI :: Integer -> Integer -> Integer
quotI x d = if d == 0 then 0 else quot x d
remI x d = if d == 0 then x else rem x d

-- | Set bits of a w-bit word, and its zero bits from the bottom or the top
-- (w for 0); 0 for a negative width or value.
popcntI, ctzI, clzI :: Integer -> Integer -> Integer
popcntI w x = if w < 0 || x < 0 then 0 else toInteger (popCount (x .&. (2 ^ w - 1)))
ctzI w x = if w < 0 || x < 0 then 0 else toInteger (length (takeWhile (not . testBit x . fromInteger) [0 .. w - 1]))
clzI w x = if w < 0 || x < 0 then 0 else toInteger (length (takeWhile (not . testBit x . fromInteger) [w - 1, w - 2 .. 0]))

-- | How many bits k needs: 0 for 0 and for a negative k.
bitLenI :: Integer -> Integer
bitLenI k = toInteger (length (takeWhile (> 0) (iterate (`div` 2) k)))
