-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Floating point in the IR: operators on bit patterns, so a register or a
-- word of memory holds a float as it holds anything else. This is what they
-- mean: IEEE 754 single (32) and double (64), rounding to nearest. Which bits
-- a NaN has that an operation makes is not said: it has no value here.
module Disasm.IR.Float
  ( FpOp(..)
  , FpRel(..)
  , FpFun(..)
  , fpArith
  , fpRel
  , fpFun
  , fpLiteral
  ) where

import           Data.Int (Int64)
import           GHC.Float
  ( castDoubleToWord64
  , castFloatToWord32
  , castWord32ToFloat
  , castWord64ToDouble
  , double2Float
  , float2Double
  )

data FpOp = FAdd | FSub | FMul | FDiv
  deriving (Eq, Show, Enum, Bounded)

-- | Comparisons; false if one is a NaN.
data FpRel = FEq | FLt | FLe
  deriving (Eq, Show, Enum, Bounded)

-- | Of 64-bit patterns; a single is in the low 32 bits, the others are 0.
data FpFun
  = F32ToF64 | F64ToF32
  | S64ToF32 | S64ToF64         -- ^ from a signed integer
  | F64ToS64 | F64ToS32         -- ^ toward zero; the smallest integer if it does not fit
  | F64SatS16 | F64SatU16 | F64SatS32 | F64SatU32
                                -- ^ toward zero; the nearest there is if it does not fit
  | F32Sqrt | F64Sqrt
  deriving (Eq, Show, Enum, Bounded)

-- | Nothing for a NaN, and for widths that no float has.
fpArith :: FpOp -> Int -> Integer -> Integer -> Maybe Integer
fpArith op n x y = case n of
  32 -> single (of' (f32 x) (f32 y))
  64 -> double (of' (f64 x) (f64 y))
  _  -> Nothing
  where
    of' :: Fractional a => a -> a -> a
    of' = case op of { FAdd -> (+); FSub -> (-); FMul -> (*); FDiv -> (/) }

fpRel :: FpRel -> Int -> Integer -> Integer -> Maybe Bool
fpRel op n x y = case n of
  32 -> Just (of' (f32 x) (f32 y))
  64 -> Just (of' (f64 x) (f64 y))
  _  -> Nothing
  where
    of' :: Ord a => a -> a -> Bool
    of' = case op of { FEq -> (==); FLt -> (<); FLe -> (<=) }

fpFun :: FpFun -> Integer -> Maybe Integer
fpFun op x = case op of
  F32ToF64 -> double (float2Double (f32 x))
  F64ToF32 -> single (double2Float (f64 x))
  S64ToF32 -> single (fromIntegral signed)
  S64ToF64 -> double (fromIntegral signed)
  F64ToS64 | d >= -9223372036854775808, d < 9223372036854775808 -> Just (truncate d `mod` 2 ^ (64 :: Int))
           | otherwise -> Just (2 ^ (63 :: Int))
  F64ToS32 | d > -2147483649, d < 2147483648 -> Just (truncate d `mod` 2 ^ (64 :: Int))
           | otherwise -> Just (2 ^ (64 :: Int) - 2 ^ (31 :: Int))
  F64SatS16 -> saturated (-0x8000) 0x7FFF
  F64SatU16 -> saturated 0 0xFFFF
  F64SatS32 -> saturated (-0x80000000) 0x7FFFFFFF
  F64SatU32 -> saturated 0 0xFFFFFFFF
  F32Sqrt -> single (sqrt (f32 x))
  F64Sqrt -> double (sqrt d)
  where
    d = f64 x
    saturated lo hi
      | isNaN d = Nothing
      | otherwise = Just (truncate (max (fromInteger lo) (min (fromInteger hi) d)) `mod` 2 ^ (64 :: Int))
    signed = fromInteger x :: Int64

-- | A number as C writes it, so that it reads back as the same bits.
-- Nothing for infinities and NaNs.
fpLiteral :: Int -> Integer -> Maybe String
fpLiteral n x = case n of
  32 | let v = f32 x, ordinary v -> Just (show v ++ "f")
  64 | let v = f64 x, ordinary v -> Just (show v)
  _ -> Nothing
  where
    ordinary :: RealFloat a => a -> Bool
    ordinary v = not (isNaN v || isInfinite v)

f32 :: Integer -> Float
f32 = castWord32ToFloat . fromInteger

f64 :: Integer -> Double
f64 = castWord64ToDouble . fromInteger

single :: Float -> Maybe Integer
single v = if isNaN v then Nothing else Just (toInteger (castFloatToWord32 v))

double :: Double -> Maybe Integer
double v = if isNaN v then Nothing else Just (toInteger (castDoubleToWord64 v))
