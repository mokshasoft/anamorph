-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | What becomes of each unit of an image that is built again from its C.
--
-- The functions' new code is somewhere else. Everything else stays where it
-- is, bit for bit: data, code that is kept, and what nobody knows. Where a
-- function started there is a jump to its new code, so each address of a
-- function that the program has as a value (in a table, in a constant of the
-- code, made by arithmetic) is right as it is, known to be one or not. The
-- rest of the old code is traps: what would still run there stops.
--
-- This module decides that ('settled', 'partsOf') and holds the image that
-- the tools made against it ('wrong'). It knows no CPU and no tool.
module Disasm.Rebuild
  ( Code
  , Part(..)
  , Use(..)
  , Span
  , settled
  , partsOf
  , covers
  , without
  , wrong
  ) where

import qualified Data.Map.Strict as M
import qualified Data.Set as S
import           Data.Word (Word16, Word64)
import           Numeric (showHex)

-- | Functions, by their entry: the units of their instructions.
type Code = M.Map Word64 (S.Set Word64)

-- | From an address on, so many units.
type Span = (Word64, Word64)

data Part = Part { ptAt :: !Word64, ptSize :: !Word64, ptUse :: !Use }
  deriving (Eq, Show)

data Use
  = Stays      -- ^ as it is in the image
  | Jump       -- ^ a function's entry: a jump to its new code
  | Trap       -- ^ old code that nothing leads to
  deriving (Eq, Show)

-- | The functions with room for a jump of so many units at their entry, and
-- those without, whose code has to stay too. Given the units that stay in
-- any case. (The code of one that stays may take the room of another that
-- shares it, so again until nothing changes.)
settled :: Word64 -> S.Set Word64 -> Code -> (Code, Code)
settled size stays code
  | M.null small = (code, M.empty)
  | otherwise    = M.union small <$> settled size (S.unions (stays : M.elems small)) big
  where
    (big, small) = M.partitionWithKey room code
    -- (all of it the function's own, and no other starts in it)
    room e own = and [ a `S.member` own && a `S.notMember` stays && (a == e || a `M.notMember` code) | a <- units (e, size) ]

-- | The parts of these spans, in order: given the jump's size, the units
-- that stay in any case, and the functions that get a jump ('settled').
partsOf :: Word64 -> S.Set Word64 -> Code -> [Span] -> [Part]
partsOf size stays code spans = concat [ from s (s + n) | (s, n) <- spans ]
  where
    old = S.unions (M.elems code) `S.difference` stays
    use a = if a `S.member` old then Trap else Stays
    from a end
      | a >= end = []
      | a `M.member` code = Part a size Jump : from (a + size) end
      | otherwise =
          let n = 1 + fromIntegral (length (takeWhile (\b -> b < end && b `M.notMember` code && use b == use a) [a + 1 ..]))
          in Part a n (use a) : from (a + n) end

-- | Whether the parts are the spans, each unit once: 'partsOf' has to, and
-- this is asked before anything is written.
covers :: [Span] -> [Part] -> Bool
covers spans parts = case (spans, parts) of
  ([], []) -> True
  ((_, 0) : more, _) -> covers more parts
  ((s, n) : more, p : ps) -> ptAt p == s && ptSize p > 0 && ptSize p <= n && covers ((s + ptSize p, n - ptSize p) : more) ps
  _ -> False

-- | The spans, but for what is in this one.
without :: Span -> [Span] -> [Span]
without (at, size) spans = [ p | (s, n) <- spans, p@(_, k) <- [cut s (min (s + n) at), cut (max s (at + size)) (s + n)], k > 0 ]
  where cut a b = (a, if b > a then b - a else 0)

-- | Where an image is not as the parts say, and how: given what the original
-- has at an address, what the new one has, the units of each entry's jump,
-- and the trap's.
wrong :: (Word64 -> Maybe Word16) -> (Word64 -> Maybe Word16) -> (Word64 -> Maybe [Word16]) -> (Word64 -> Word16) -> [Part] -> [String]
wrong old new jump trap parts =
  [ "at 0x" ++ showHex a "" ++ ": " ++ said (new a) ++ ", and " ++ what (ptUse p) ++ " is " ++ said w
  | p <- parts, (a, w) : _ <- [ [ (a, w) | (a, w) <- zip (units (ptAt p, ptSize p)) (wanted p), new a /= w || w == Nothing ] ] ]
  where
    wanted p = case ptUse p of
      Stays -> map old (units (ptAt p, ptSize p))
      Trap  -> map (Just . trap) (units (ptAt p, ptSize p))
      Jump  -> maybe [] (map Just) (jump (ptAt p)) ++ repeat Nothing
    what u = case u of { Stays -> "what stays there"; Trap -> "the trap"; Jump -> "the jump" }
    said = maybe "nothing" (\u -> "0x" ++ showHex u "")

units :: Span -> [Word64]
units (a, n) = [ a + k | k <- takeWhile (< n) [0 ..] ]
