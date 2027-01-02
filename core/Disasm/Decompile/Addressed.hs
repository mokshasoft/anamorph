-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Which functions may be called through a pointer: those whose address the
-- image has as a value, in its data or made by its code.
module Disasm.Decompile.Addressed
  ( addressed
  , constantsIn
  ) where

import           Data.Bits ((.&.), complement, shiftR)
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
import           Disasm.IR (BinOp(Add, Sub), Expr(Bin, Const))
import qualified Disasm.IR.Lower as Lo
import qualified Disasm.IR.Typed as T

-- | Of these functions, those whose address is somewhere a value (given all
-- the image's functions). It may say so of one whose address is a number
-- only by chance. Where code makes an address in two parts (its halves, the
-- distance to it and the program counter, or a page of 4096 bytes and the
-- place in it, which can count down from the next page), both of them in one
-- function count.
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
    -- of each function: its constants, and the program counter where it is
    -- added to something (as an instruction there reads it: a little ahead)
    constants = [ (S.fromList (concatMap (concatMap (map fromInteger . constantsIn)) [ ss | (_, _, ss) <- code ])
                  , S.fromList [ p | (a, _, ss) <- code, s <- ss, p <- addends s, p >= a, p < a + 16 ])
                | f <- S.toList funcs, let code = liftInsns isa (semLift sem) funcs img f ]
    addends s = concat [ case x of { Bin Add a b -> [ fromInteger k | Const k <- [a, b] ]
                                   ; Bin Sub a b -> [ fromInteger k | Const k <- [a] ] ++ [ fromInteger (2 ^ (32 :: Int) - k) | Const k <- [b] ]
                                   ; _ -> [] } | x <- valuesIn s ]
    made f (ks, pcs) = any (`S.member` ks) (forms f)
                || or [ ((g - p) .&. 0xFFFFFFFF) `S.member` S.map (.&. 0xFFFFFFFF) ks | p <- S.toList pcs, g <- forms f ]
                || or [ hi `S.member` ks && ((g - hi) .&. 0xFFFFFFFF) `S.member` ks | g <- forms f, hi <- [g .&. complement 0xFFF, (g + 0x800) .&. complement 0xFFF], hi /= g ]
                || (f > 0xFFFF && any ((`S.member` ks) . (.&. 0xFFFF)) (forms f) && any (`S.member` ks) [f .&. 0xFFFF0000, f `shiftR` 16])

-- | The constants in a statement that are values there: set, stored, passed,
-- or a part of an expression, but not what a call calls by name.
constantsIn :: T.Stmt -> [Integer]
constantsIn s = concat [ case x of { Const k -> [k]
                                   -- (x + k is written x - (2^32 - k) where k is large)
                                   ; Bin Sub _ (Const k) -> [2 ^ (32 :: Int) - k]
                                   ; _ -> [] } | x <- valuesIn s ]

-- | The expressions in a statement, each part of them too, but not the
-- function a call names.
valuesIn :: T.Stmt -> [Expr]
valuesIn s = concat [ universeE (Lo.exact e) | T.SomeExpr e <- es ]
  where es = case s of { T.Call (T.Const _) _ as _ -> [ T.SomeExpr e | T.Arg _ e <- as ]; _ -> T.stmtExprs s }
