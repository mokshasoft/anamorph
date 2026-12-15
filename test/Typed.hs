-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds, GADTs, RankNTypes #-}
-- | Properties of the width-typed IR (plan 0.2, S1).
--
--  * lowering: for random well-typed expressions, the legacy interpreter on
--    the lowered expression agrees with the typed interpreter: exactly for
--    'exact', in the low n bits for 'low' n. Where the typed IR has no value
--    (x / 0, MIN / -1, Unk) the lowering may give anything.
--
-- The generator can only build well-typed expressions: an ill-typed one
-- does not compile.
module Typed (typedTests, genT, regsW) where

import           Test.Tasty
import           Test.Tasty.QuickCheck

import qualified Disasm.IR.Eval as L
import           Disasm.IR.Lower
import           Disasm.IR.Typed
import           Disasm.IR.Typed.Eval

typedTests :: TestTree
typedTests = testGroup "typed IR"
  [ adjustOption (max (QuickCheckTests 20000)) (testProperty "lowering keeps the value" propLower) ]

allW :: [SomeW]
allW = [SomeW SW1, SomeW SW8, SomeW SW16, SomeW SW32, SomeW SW64]

-- | Registers of each width (the name says the width, so a state can hold
-- each at its own width, as the legacy IR's register writes keep it).
regsW :: SW w -> [Reg w]
regsW w = [ Reg ("x" ++ show (bitsW w) ++ "_" ++ show i) w | i <- [0 .. 2 :: Int] ]

widthOfName :: String -> Int
widthOfName n = read (takeWhile (/= '_') (drop 1 n))

genVal :: Int -> Gen Integer
genVal n = (`mod` (2 ^ n)) <$> frequency
  [ (3, elements [0, 1, 2, 0x7F, 0x80, 0xFF, 0x7FFF, 0x8000, 0xFFFF, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 2 ^ (63 :: Int)])
  , (2, (\k -> 2 ^ n - k) <$> choose (1, 3))
  , (3, choose (0, 40))
  , (2, choose (0, 2 ^ (64 :: Int) - 1)) ]

genT :: SW w -> Int -> Gen (Expr w)
genT w d
  | d <= 0 = leaf
  | otherwise = withKnown w $ frequency $
      [ (2, leaf)
      , (4, Bin <$> elements [Add, Sub, Mul, And, Or, Xor] <*> sub <*> sub)
      , (2, Bin <$> elements [UDiv, UMod, SDiv, SMod, UMulHi, SMulHi] <*> sub <*> sub)
        -- constants at the signed edge, where a lowering may rewrite + as -
      , (1, Bin <$> elements [Add, Sub] <*> sub
                <*> (cnst <$> elements [2 ^ (bitsW w - 1), 2 ^ (bitsW w - 1) + 1, 2 ^ (bitsW w - 1) - 1, 2 ^ bitsW w - 1]))
      , (3, do SomeW c <- elements allW
               Shift <$> elements [Shl, Shr, Sar] <*> sub <*> count c)
      , (2, Un <$> elements [Neg, Inv, Popcnt, Ctz, Clz] <*> sub)
      , (2, Sel <$> genT SW1 (d - 1) <*> sub <*> sub)
      , (1, (\e -> MemE e) <$> genT SW64 (d - 1))
      ]
      ++ [ (2, ext) | not (null narrowerWs) ]
      ++ [ (2, tr) | not (null widerWs) ]
      ++ case w of
           SW1 -> [ (4, do SomeW v <- elements allW
                           Rel <$> elements [Eq, Ne, Lt, Gt, Le, Ge, ULt, UGt, ULe, UGe] <*> genT v (d - 1) <*> genT v (d - 1))
                  , (2, Logic <$> elements [LAnd, LOr] <*> sub <*> sub)
                  , (1, Not <$> sub) ]
           _ -> []
  where
    sub = genT w (d - 1)
    leaf = withKnown w $ frequency
      [ (3, Const <$> genVal (bitsW w))
      , (4, RegE <$> elements (regsW w))
      , (1, pure (Unk "u")) ]
    -- shift counts: mostly in range, sometimes at or past the width
    count :: SW c -> Gen (Expr c)
    count c = withKnown c $ frequency
      [ (4, cnst <$> choose (0, toInteger (bitsW w) + 2))
      , (1, genT c (d - 1)) ]
    narrowerWs = [ SomeW v | SomeW v <- allW, Just _ <- [narrower v w] ]
    widerWs = [ SomeW v | SomeW v <- allW, Just _ <- [narrower w v] ]
    ext = do
      SomeW v <- elements narrowerWs
      x <- genT v (d - 1)
      zx <- arbitrary :: Gen Bool
      pure $ case narrower v w of
        Just Narrower -> withKnown w (if zx then ZExt x else SExt x)
        Nothing -> error "narrower"
    tr = do
      SomeW v <- elements widerWs
      x <- genT v (d - 1)
      pure $ case narrower w v of
        Just Narrower -> withKnown w (Trunc x)
        Nothing -> error "wider"

data AnyE = forall w. AnyE (Expr w)
instance Show AnyE where show (AnyE e) = show e

data TState = TState [(String, Integer)] Integer
instance Show TState where
  show (TState rs seed) = "regs " ++ show rs ++ ", memory seed " ++ show seed

genState :: Gen TState
genState = do
  rs <- sequence [ (,) (regName r) <$> genVal (bitsW w) | SomeW w <- allW, r <- regsW w ]
  TState rs <$> choose (0, 1000000)

toSt :: TState -> L.St
toSt (TState rs seed) = L.initSt regOf memOf
  where regOf r = maybe 0 (`mod` (2 ^ widthOfName r)) (lookup r rs)
        memOf a = (a * 2654435761 + seed) `div` 7

propLower :: Property
propLower = forAll gen $ \(AnyE e, n, ts) -> within 2000000 $
  let st = toSt ts
      w = bitsW (widthOf e)
      n' = max 1 (min w n)
  in case evalT st e of
       Nothing -> property True
       Just v -> counterexample ("exact: " ++ show (L.evalE st (exact e)) ++ " /= " ++ show v)
                   (L.evalE st (exact e) == Just v)
                 .&&. counterexample ("low " ++ show n' ++ ": " ++ show (L.evalE st (low n' e)))
                   (fmap (`mod` (2 ^ n')) (L.evalE st (low n' e)) == Just (v `mod` (2 ^ n')))
  where
    gen = do
      SomeW w <- elements allW
      d <- choose (1, 4)
      e <- genT w d
      n <- choose (1, 64)
      st <- genState
      pure (AnyE e, n, st)
