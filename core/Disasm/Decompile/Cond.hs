-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Conditions of the structured code. An expression has no effects, and
-- the passes rely on that; but C can call a function between two tests,
-- @f() == 1 && g() == 0@. So a condition is a tree of its own, whose parts
-- are evaluated from left to right, as C's are.
module Disasm.Decompile.Cond
  ( Cond(..)
  , both
  , oneOf
  , condParts
  , mapCond
  ) where

-- | Over statements @s@ and tests @e@.
data Cond s e
  = Test !e
  | After !s !(Cond s e)             -- ^ do this, then test
  | Both !(Cond s e) !(Cond s e)     -- ^ @&&@
  | OneOf !(Cond s e) !(Cond s e)    -- ^ @||@
  deriving (Show)

-- | Two conditions joined; two plain tests stay one test, joined as given.
both, oneOf :: (e -> e -> e) -> Cond s e -> Cond s e -> Cond s e
both = joinWith Both
oneOf = joinWith OneOf

joinWith :: (Cond s e -> Cond s e -> Cond s e) -> (e -> e -> e) -> Cond s e -> Cond s e -> Cond s e
joinWith _ f (Test a) (Test b) = Test (f a b)
joinWith k _ a b = k a b

-- | The statements and the tests, in order.
condParts :: Cond s e -> [Either s e]
condParts c = case c of
  Test e    -> [Right e]
  After s d -> Left s : condParts d
  Both a b  -> condParts a ++ condParts b
  OneOf a b -> condParts a ++ condParts b

mapCond :: (s -> s') -> (e -> e') -> Cond s e -> Cond s' e'
mapCond f g c = case c of
  Test e    -> Test (g e)
  After s d -> After (f s) (mapCond f g d)
  Both a b  -> Both (mapCond f g a) (mapCond f g b)
  OneOf a b -> OneOf (mapCond f g a) (mapCond f g b)
