-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds, GADTs #-}
-- | Reference semantics of the typed IR's expressions: the value of an
-- @Expr w@ is an integer in [0, 2^w).
--
--  * Add, Sub, Mul, Neg, Inv wrap modulo 2^w.
--  * Shl and Shr by a count of w or more give 0; Sar gives the sign in
--    every bit.
--  * Lt, Gt, Le, Ge read both operands as signed w-bit values; the
--    unsigned comparisons as they are. Relations, LAnd, LOr, Not give 0/1.
--  * UDiv, UMod: by zero, no value. SDiv, SMod read the operands as
--    signed w-bit values and truncate toward zero (C); by zero, or the most
--    negative value by -1, no value.
--  * UMulHi, SMulHi: the high w bits of the 2w-bit product.
--  * Popcnt counts set bits; Ctz, Clz count zero bits from the bottom or
--    the top, and give w for 0.
--  * ZExt keeps the value; SExt reads it as signed; Trunc keeps the low bits.
--  * A load of w bits reads w/8 bytes little-endian (a 1-bit load reads one
--    byte's low bit).
--  * Fp, FpIs, FpTo: "Disasm.IR.Float".
--  * 'Unk' has no value.
--
-- The machine state is the one of "Disasm.IR.Eval", so the typed and the
-- legacy IR can be run on the same state and compared.
module Disasm.IR.Typed.Eval
  ( evalT
  , mod2
  , signed
  ) where

import           Data.Bits ((.&.), (.|.), complement, popCount, shiftL, shiftR, testBit, xor)
import qualified Data.Map.Strict as M
import           Disasm.IR.Eval (St(stMem, stMemInit, stRegInit, stRegs))
import           Disasm.IR.Float (fpArith, fpFun, fpRel)
import           Disasm.IR.Typed
  ( BinOp(Add, And, Fp, Mul, Or, SDiv, SMod, SMulHi, Sub, UDiv, UMod, UMulHi, Xor)
  , Expr(Bin, Const, Logic, MemE, Not, RegE, Rel, Sel, SExt, Shift, Trunc, Un, Unk, ZExt)
  , LogOp(LAnd, LOr)
  , Reg(regName)
  , RelOp(Eq, FpIs, Ge, Gt, Le, Lt, Ne, UGe, UGt, ULe, ULt)
  , ShOp(Sar, Shl, Shr)
  , UnOp(Clz, Ctz, FpTo, Inv, Neg, Popcnt, Sat32)
  , bitsW
  , widthOf
  )

mod2 :: Int -> Integer -> Integer
mod2 n x = x `mod` (2 ^ n)

-- | The n-bit value x read as signed.
signed :: Int -> Integer -> Integer
signed n x = let m = 2 ^ n; v = x `mod` m in if v >= m `div` 2 then v - m else v

evalT :: St -> Expr w -> Maybe Integer
evalT st ex = case ex of
  Const k -> Just (mod2 w k)
  RegE r -> Just (mod2 w (M.findWithDefault (stRegInit st (regName r)) (regName r) (stRegs st)))
  MemE a -> (\x -> mod2 w (load x)) <$> evalT st a
  Unk _ -> Nothing
  Sel c a b -> do v <- evalT st c; if v /= 0 then evalT st a else evalT st b
  Not a -> bool . (== 0) <$> evalT st a
  Logic LAnd a b -> do x <- evalT st a
                       if x == 0 then Just 0 else bool . (/= 0) <$> evalT st b
  Logic LOr a b -> do x <- evalT st a
                      if x /= 0 then Just 1 else bool . (/= 0) <$> evalT st b
  ZExt a -> evalT st a
  SExt a -> mod2 w . signed (bitsW (widthOf a)) <$> evalT st a
  Trunc a -> mod2 w <$> evalT st a
  Un op a -> do
    x <- evalT st a
    case op of
     FpTo o -> if w == 64 then fpFun o x else Nothing
     _ -> pure $ case op of
      Neg -> mod2 w (negate x)
      Inv -> mod2 w (complement x)
      Popcnt -> toInteger (popCount x)
      Sat32 -> mod2 w (max (negate 0x80000000) (min 0x7FFFFFFF (signed w x)))
      Ctz -> toInteger (length (takeWhile (not . testBit x) [0 .. w - 1]))
      Clz -> toInteger (length (takeWhile (not . testBit x) [w - 1, w - 2 .. 0]))
  Shift op a c -> do
    x <- evalT st a
    k <- evalT st c
    pure $ case op of
      Shl -> if k >= toInteger w then 0 else mod2 w (x `shiftL` fromInteger k)
      Shr -> if k >= toInteger w then 0 else x `shiftR` fromInteger k
      Sar -> mod2 w (signed w x `shiftR` fromInteger (min k (toInteger w)))
  Rel op a b -> do
    x <- evalT st a
    y <- evalT st b
    let n = bitsW (widthOf a)
        s = signed n
    case op of
     FpIs o -> bool <$> fpRel o n x y
     _ -> pure $ bool $ case op of
      Eq -> x == y
      Ne -> x /= y
      Lt -> s x < s y
      Gt -> s x > s y
      Le -> s x <= s y
      Ge -> s x >= s y
      ULt -> x < y
      UGt -> x > y
      ULe -> x <= y
      UGe -> x >= y
  Bin op a b -> do
    x <- evalT st a
    y <- evalT st b
    let s = signed w
        sdiv f = let p = s x; q = s y
                 in if q == 0 || (q == -1 && p == negate (2 ^ (w - 1))) then Nothing
                    else Just (mod2 w (p `f` q))
    case op of
      Add -> ok (x + y)
      Sub -> ok (x - y)
      Mul -> ok (x * y)
      And -> ok (x .&. y)
      Or -> ok (x .|. y)
      Xor -> ok (x `xor` y)
      UDiv -> if y == 0 then Nothing else ok (x `quot` y)
      UMod -> if y == 0 then Nothing else ok (x `rem` y)
      SDiv -> sdiv quot
      SMod -> sdiv rem
      UMulHi -> ok ((x * y) `shiftR` w)
      SMulHi -> ok ((s x * s y) `shiftR` w)
      Fp o -> fpArith o w x y
  where
    w = bitsW (widthOf ex)
    ok = Just . mod2 w
    bool b = if b then 1 else 0
    load x = sum [ byte (mod2 64 (x + i)) * 2 ^ (8 * i) | i <- [0 .. toInteger (max 1 (w `div` 8)) - 1] ]
    byte x = M.findWithDefault (stMemInit st x) x (stMem st)
