-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds, GADTs, RankNTypes, ScopedTypeVariables, BangPatterns #-}
-- | Plan 0.16, section 0: the time of the extracted, value-width Expr
-- beside today's GADT. The same random trees in both shapes, the same
-- bottom-up walk applying the rule "zero-extending twice is once"
-- (extracted: Spike.Expr.zextTwice; GADT: Gadt.zextTwice), then a sum over
-- every node so that nothing is left unevaluated.
module Main (main) where

import           Control.Exception (evaluate)
import           Data.Bits (shiftR, xor)
import           Data.Word (Word64)
import           Gadt
  ( BinOp(..)
  , Expr(..)
  , KnownW
  , Lt
  , Reg(..)
  , SW(..)
  , mapExpr
  , weigh
  , widthOf
  , withKnown
  , zextTwice
  )
import qualified Spike.Expr as V
import           System.CPUTime (getCPUTime)
import           System.Environment (getArgs)
import           Text.Printf (printf)

-- A small deterministic generator (splitmix64's mix).
next :: Word64 -> (Word64, Word64)
next s = let s' = s + 0x9e3779b97f4a7c15
             z1 = (s' `xor` (s' `shiftR` 30)) * 0xbf58476d1ce4e5b9
             z2 = (z1 `xor` (z1 `shiftR` 27)) * 0x94d049bb133111eb
         in (z2 `xor` (z2 `shiftR` 31), s')

pick :: Int -> Word64 -> (Int, Word64)
pick n s = let (x, s') = next s in (fromIntegral (x `mod` fromIntegral n), s')

-- | A random well-typed tree of the given width and depth. Zero-extensions
-- of zero-extensions are common, so the rule fires.
gen :: forall w. SW w -> Int -> Word64 -> (Expr w, Word64)
gen w d s0
  | d <= 0 = leaf
  | otherwise = case pick 8 s0 of
      (0, s) -> two (Bin Add) s
      (1, s) -> two (Bin Xor) s
      (2, s) -> widen ZExt s
      (3, s) -> widen ZExt s
      (4, s) -> widen SExt s
      (5, s) -> narrowFrom s
      (6, s) -> let (c, s1) = gen SW1 (d - 1) s
                    (a, s2) = gen w (d - 1) s1
                    (b, s3) = gen w (d - 1) s2
                in (Sel c a b, s3)
      (_, s) -> let (a, s1) = gen SW32 (d - 1) s in (withKnown w (MemE a), s1)
  where
    leaf = case pick 3 s0 of
      (0, s) -> let (k, s') = next s in (withKnown w (Const (toInteger (k `mod` 256))), s')
      (1, s) -> (RegE (Reg "r1" w), s)
      (_, s) -> (withKnown w (Unk "u"), s)
    two f s = let (a, s1) = gen w (d - 1) s
                  (b, s2) = gen w (d - 1) s1
              in (f a b, s2)
    -- From a narrower width, if there is one.
    widen :: (forall v. (KnownW w, Lt v w ~ 'True) => Expr v -> Expr w) -> Word64 -> (Expr w, Word64)
    widen f s = withKnown w $ case w of
      SW1 -> two (Bin Add) s
      SW8 -> let (a, s1) = gen SW1 (d - 1) s in (f a, s1)
      SW16 -> let (a, s1) = gen SW8 (d - 1) s in (f a, s1)
      SW32 -> let (a, s1) = gen SW16 (d - 1) s in (f a, s1)
      SW64 -> let (a, s1) = gen SW32 (d - 1) s in (f a, s1)
    narrowFrom s = withKnown w $ case w of
      SW64 -> two (Bin Add) s
      SW32 -> let (a, s1) = gen SW64 (d - 1) s in (Trunc a, s1)
      SW16 -> let (a, s1) = gen SW32 (d - 1) s in (Trunc a, s1)
      SW8 -> let (a, s1) = gen SW16 (d - 1) s in (Trunc a, s1)
      SW1 -> let (a, s1) = gen SW8 (d - 1) s in (Trunc a, s1)

-- | The same tree in the extracted shape.
toV :: Expr w -> V.Expr
toV e = case e of
  Const k -> V.Const (vw (widthOf e)) k
  RegE r -> V.RegE (V.MkReg (regName r) (vw (regW r)))
  MemE a -> V.MemE (vw (widthOf e)) (toV a)
  Bin o a b -> V.Bin (vo o) (toV a) (toV b)
  ZExt a -> V.ZExt (vw (widthOf e)) (toV a)
  SExt a -> V.SExt (vw (widthOf e)) (toV a)
  Trunc a -> V.Trunc (vw (widthOf e)) (toV a)
  Sel c a b -> V.Sel (toV c) (toV a) (toV b)
  Unk s -> V.Unk (vw (widthOf e)) s
  where
    vo o = case o of { Add -> V.Add; Sub -> V.Sub; Mul -> V.Mul; And -> V.And; Or -> V.Or; Xor -> V.Xor }

vw :: SW w -> V.W
vw w = case w of { SW1 -> V.W1; SW8 -> V.W8; SW16 -> V.W16; SW32 -> V.W32; SW64 -> V.W64 }

mapV :: (V.Expr -> V.Expr) -> V.Expr -> V.Expr
mapV f = go
  where
    go e = f $ case e of
      V.MemE w a -> V.MemE w (go a)
      V.Bin o a b -> V.Bin o (go a) (go b)
      V.ZExt w a -> V.ZExt w (go a)
      V.SExt w a -> V.SExt w (go a)
      V.Trunc w a -> V.Trunc w (go a)
      V.Sel c a b -> V.Sel (go c) (go a) (go b)
      _ -> e

weighV :: V.Expr -> Int
weighV e = V.bitsW (V.widthOf e) + case e of
  V.Const _ k -> fromInteger k
  V.RegE r -> length (V.regName r)
  V.MemE _ a -> weighV a
  V.Bin _ a b -> weighV a + weighV b
  V.ZExt _ a -> weighV a
  V.SExt _ a -> weighV a
  V.Trunc _ a -> weighV a
  V.Sel c a b -> weighV c + weighV a + weighV b
  V.Unk _ s -> length s

timed :: String -> IO Int -> IO ()
timed name act = do
  t0 <- getCPUTime
  !r <- act
  t1 <- getCPUTime
  printf "%-8s %8.0f ms  (check %d)\n" name (fromIntegral (t1 - t0) / 1e9 :: Double) r

main :: IO ()
main = do
  args <- getArgs
  let (n, d, rounds) = case map read args of
        [a, b, c] -> (a, b, c)
        _ -> (2000, 14, 5) :: (Int, Int, Int)
      trees = take n (go 42)
        where go s = let (t, s') = gen SW64 d s in t : go s'
  gs <- evaluate (sum (map weigh trees) `seq` trees)
  vs <- evaluate (let v = map toV gs in sum (map weighV v) `seq` v)
  printf "%d trees of depth %d, %d rounds\n" n d rounds
  -- Each round walks every tree afresh; the GADT and the value shape take
  -- turns so that neither gets the warmer heap.
  let roundG k = sum [ weigh (mapExpr zextTwice t) + k | t <- gs ]
      roundV k = sum [ weighV (mapV V.zextTwice t) + k | t <- vs ]
  timed "gadt" (evaluate (sum [ roundG k | k <- [1 .. rounds] ]))
  timed "value" (evaluate (sum [ roundV k | k <- [1 .. rounds] ]))
  timed "gadt" (evaluate (sum [ roundG k | k <- [1 .. rounds] ]))
  timed "value" (evaluate (sum [ roundV k | k <- [1 .. rounds] ]))
