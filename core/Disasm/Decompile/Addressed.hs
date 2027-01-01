-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Which functions may be called through a pointer: those whose address the
-- image has as a value, in its data or made by its code.
module Disasm.Decompile.Addressed
  ( addressed
  ) where

import           Data.Bits ((.&.), shiftR)
import           Data.List (isPrefixOf, tails)
import qualified Data.Set as S
import           Data.Word (Word16, Word64)
import           Disasm.Core
  ( AddressUnit(ByteAddressed, WordAddressed)
  , Image(imgRead, imgSpans)
  , Isa(isaUnit)
  , Semantics(semLift)
  )
import           Disasm.Decompile.Access (universeE)
import           Disasm.Decompile.CFG (liftInsns)
import           Disasm.IR (Expr(Const))
import qualified Disasm.IR.Lower as Lo
import qualified Disasm.IR.Typed as T

-- | Of these functions, those whose address is somewhere a value (given all
-- the image's functions). It may say so of one whose address is a number
-- only by chance. Where code makes an address in two halves, both of them in
-- one function count.
addressed :: Isa -> Semantics -> S.Set Word64 -> Image -> S.Set Word64 -> S.Set Word64
addressed isa sem funcs img these
  | S.null these = S.empty
  | otherwise    = S.filter (\f -> inData f || any (made f) constants) these
  where
    -- (bit 0 of a Thumb function's address says Thumb)
    forms f = case isaUnit isa of { ByteAddressed -> [f, f + 1]; WordAddressed _ -> [f] }
    inData f = or [ any (w `isPrefixOf`) spans | w <- map written (forms f) ]
    spans = concat [ tails [ u | Just u <- map (imgRead img) [s .. s + n - 1] ] | (s, n) <- imgSpans img ]
    -- 32 bits of it, the low unit first (where a pointer has 64, the others
    -- are 0)
    written :: Word64 -> [Word16]
    written a = case isaUnit isa of
      ByteAddressed   -> [ fromIntegral (a `shiftR` k .&. 0xFF) | k <- [0, 8, 16, 24] ]
      WordAddressed _ -> [ fromIntegral (a .&. 0xFFFF), fromIntegral (a `shiftR` 16 .&. 0xFFFF) ]
    constants = [ S.fromList (concatMap (concatMap values) [ ss | (_, _, ss) <- liftInsns isa (semLift sem) funcs img f ]) | f <- S.toList funcs ]
    values s = [ fromInteger k | T.SomeExpr e <- read' s, Const k <- universeE (Lo.exact e), k >= 0 ]
    -- (not what it calls)
    read' s = case s of { T.Call (T.Const _) _ as _ -> [ T.SomeExpr e | T.Arg _ e <- as ]; _ -> T.stmtExprs s }
    made f ks = any (`S.member` ks) (forms f)
                || (f > 0xFFFF && any ((`S.member` ks) . (.&. 0xFFFF)) (forms f) && any (`S.member` ks) [f .&. 0xFFFF0000, f `shiftR` 16])
