-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds, GADTs, RankNTypes #-}
-- | Properties of the width-typed IR.
--
--  * lowering: for random well-typed expressions, the legacy interpreter on
--    the lowered expression agrees with the typed interpreter: exactly for
--    'exact', in the low n bits for 'low' n. Where the typed IR has no value
--    (x / 0, MIN / -1, Unk) the lowering may give anything.
--  * the printer's simplifier ('LI.simplifyE') on lowered expressions, its
--    real input, keeps the typed value.
--
-- The generator can only build well-typed expressions: an ill-typed one
-- does not compile.
module Typed (typedTests, genT, genTWith, regsW) where

import qualified Data.Map.Strict as M
import qualified Disasm.IR as LI
import qualified Disasm.IR.Eval as L
import           Disasm.IR.Lower (exact, low, lowerStmt)
import           Disasm.IR.Typed
  ( BinOp(Add, And, Fp, Mul, Or, SDiv, SMod, SMulHi, Sub, UDiv, UMod, UMulHi, Xor)
  , Expr(Bin, Const, Logic, MemE, Not, RegE, Rel, Sel, SExt, Shift, Trunc, Un, Unk, ZExt)
  , LogOp(LAnd, LOr)
  , Narrower(Narrower)
  , Reg(Reg, regName)
  , RelOp(Eq, FpIs, Ge, Gt, Le, Lt, Ne, UGe, UGt, ULe, ULt)
  , ShOp(Sar, Shl, Shr)
  , SomeW(SomeW)
  , Stmt(Set, Store)
  , SW(SW1, SW16, SW32, SW64, SW8)
  , UnOp(Clz, Ctz, FpTo, Inv, Neg, Popcnt, Sat32)
  , W(W64, W8)
  , bitsW
  , cnst
  , narrower
  , resize
  , someBits
  , someName
  , sresize
  , stmtRegs
  , widen64
  , widthOf
  , withKnown
  )
import           Disasm.IR.Typed.Access (extraLoads, isAccessReg, oneAccess)
import           Disasm.IR.Typed.Eval (evalT)
import           Disasm.IR.Typed.Simplify (simplifyT)
import           Test.Tasty (TestTree, adjustOption, testGroup)
import           Test.Tasty.QuickCheck
  ( Arbitrary(arbitrary)
  , Gen
  , Property
  , QuickCheckTests(QuickCheckTests)
  , Testable(property)
  , (.&&.)
  , choose
  , classify
  , counterexample
  , elements
  , forAll
  , frequency
  , oneof
  , testProperty
  , vectorOf
  , within
  )

typedTests :: TestTree
typedTests = testGroup "typed IR"
  [ adjustOption (max (QuickCheckTests 20000)) (testProperty "lowering keeps the value" propLower)
  , adjustOption (max (QuickCheckTests 20000)) (testProperty "a lowered register write keeps the value" propLowerSet)
  , adjustOption (max (QuickCheckTests 20000)) (testProperty "simplifyT keeps the value" propSimplify)
  , adjustOption (max (QuickCheckTests 20000)) (testProperty "simplifyE keeps the value of lowered expressions" propSimplifyL)
  , adjustOption (max (QuickCheckTests 20000)) (testProperty "oneAccess: one read per load, the same meaning" propOneAccess) ]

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
genT = genTWith regsW True

-- | Random expressions over the given registers; loads and unknown values
-- only when @full@.
genTWith :: (forall v. SW v -> [Reg v]) -> Bool -> SW w -> Int -> Gen (Expr w)
genTWith regs full w d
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
      , (2, Un <$> elements [Neg, Inv, Popcnt, Ctz, Clz, Sat32] <*> sub)
      , (2, Sel <$> genTWith regs full SW1 (d - 1) <*> sub <*> sub)
      , (if bitsW w `elem` [32, 64] then 2 else 0, Bin . Fp <$> elements [minBound ..] <*> sub <*> sub)
      , (if bitsW w == 64 then 2 else 0, Un . FpTo <$> elements [minBound ..] <*> sub)
      ]
      ++ [ (1, (\e -> MemE e) <$> genTWith regs full SW64 (d - 1)) | full ]
      ++ [ (1, (\e -> MemE e) <$> genTWith regs full SW32 (d - 1)) | full ]
      ++ [ (1, (\e -> MemE e) <$> genTWith regs full SW16 (d - 1)) | full ]
      ++ [ (2, ext) | not (null narrowerWs) ]
      ++ [ (2, tr) | not (null widerWs) ]
      ++ case w of
           SW1 -> [ (4, do SomeW v <- elements allW
                           Rel <$> elements [Eq, Ne, Lt, Gt, Le, Ge, ULt, UGt, ULe, UGe] <*> genTWith regs full v (d - 1) <*> genTWith regs full v (d - 1))
                  , (2, oneof [ Rel . FpIs <$> elements [minBound ..] <*> genTWith regs full SW32 (d - 1) <*> genTWith regs full SW32 (d - 1)
                              , Rel . FpIs <$> elements [minBound ..] <*> genTWith regs full SW64 (d - 1) <*> genTWith regs full SW64 (d - 1) ])
                  , (2, Logic <$> elements [LAnd, LOr] <*> sub <*> sub)
                  , (1, Not <$> sub) ]
           _ -> []
  where
    sub = genTWith regs full w (d - 1)
    leaf = withKnown w $ frequency $
      [ (3, Const <$> genVal (bitsW w)) ]
      ++ [ (4, RegE <$> elements (regs w)) | not (null (regs w)) ]
      ++ [ (1, pure (Unk "u")) | full ]
    -- shift counts: mostly in range, sometimes at or past the width
    count :: SW c -> Gen (Expr c)
    count c = withKnown c $ frequency
      [ (4, cnst <$> choose (0, toInteger (bitsW w) + 2))
      , (1, genTWith regs full c (d - 1)) ]
    narrowerWs = [ SomeW v | SomeW v <- allW, Just _ <- [narrower v w] ]
    widerWs = [ SomeW v | SomeW v <- allW, Just _ <- [narrower w v] ]
    ext = do
      SomeW v <- elements narrowerWs
      x <- genTWith regs full v (d - 1)
      zx <- arbitrary :: Gen Bool
      pure $ case narrower v w of
        Just Narrower -> withKnown w (if zx then ZExt x else SExt x)
        Nothing -> error "narrower"
    tr = do
      SomeW v <- elements widerWs
      x <- genTWith regs full v (d - 1)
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
        memOf a = ((a `mod` 65536) * 2654435761 + seed) `div` 7   -- see Lower.addrL

-- | Simplification keeps the value (a value the original has; where the
-- original has none, by zero or unknown, the simplified one may).
propSimplify :: Property
propSimplify = forAll gen $ \(AnyE e, ts) -> within 2000000 $
  let st = toSt ts in case evalT st e of
    Nothing -> property True
    Just v -> let e' = simplifyT e in
      classify (show e' /= show e) "changed" $
      counterexample ("simplified: " ++ show e' ++ " = " ++ show (evalT st e') ++ " /= " ++ show v)
        (evalT st e' == Just v)
  where
    gen = do
      SomeW w <- elements allW
      d <- choose (1, 5)
      e <- frequency [(3, genT w d), (2, genIdiom w d)]
      st <- genState
      pure (AnyE e, st)

-- | The shapes the simplifier's idiom and chain rules match.
genIdiom :: SW w -> Int -> Gen (Expr w)
genIdiom w d = withKnown w $ do
  x <- genT w (max 1 (d - 2))
  k <- cnst <$> genVal (bitsW w)
  n <- choose (0, 17)
  oneof
    [ pure (Bin Sub x (Bin Mul k (Bin UDiv x k)))
    , pure (Bin Sub x (Bin Mul (Bin SDiv x k) k))
    , pure (Bin Add x (Shift Shl x (cnst n :: Expr 'W8)))
    , pure (Bin Sub (Shift Shl x (cnst n :: Expr 'W8)) x)
    , pure (Shift Shl (Bin Mul x k) (cnst n :: Expr 'W8))
    , pure (Bin Add (Bin Sub x k) k)
    , pure (Bin And (Bin And x k) (cnst (2 ^ n - 1)))
    , pure (resize w (widen64 x))                 -- Trunc (ZExt x)
    , pure (sresize w (sresize SW64 x))           -- Trunc (SExt x)
    , pure (resize w (sresize SW64 (resize SW8 x)))
    , (\y -> resize w (Logic LOr (Rel ULt x y) (Rel Eq x y))) <$> genT w 1
    , (\y -> resize w (Logic LAnd (Rel UGe x y) (Rel Ne x y))) <$> genT w 1
    , pure (resize w (Not (Rel Lt x k)))
    ]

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

-- | A register write, lowered: the value it leaves, read at the width
-- storage keeps (a C variable: 8, 16, 32 or 64 bits; a 1-bit flag is a
-- byte), is the typed value.
propLowerSet :: Property
propLowerSet = forAll gen $ \(AnyE e, ts) -> within 2000000 $
  let st = toSt ts
      w = bitsW (widthOf e)
      c = head ([ k | k <- [8, 16, 32], w <= k ] ++ [64])
  in case (evalT st e, lowerStmt (Set (Reg "x" (widthOf e)) e)) of
       (Nothing, _) -> property True
       (Just v, LI.Set _ x) -> counterexample ("lowered: " ++ show x ++ " = " ++ show (L.evalE st x))
                                (fmap (`mod` (2 ^ c)) (L.evalE st x) == Just v)
       (_, s') -> counterexample ("not a register write: " ++ show s') False
  where
    gen = do
      SomeW w <- elements allW
      d <- choose (1, 4)
      e <- genT w d
      st <- genState
      pure (AnyE e, st)

-- | The printer simplifies every lowered expression with 'LI.simplifyE'.
propSimplifyL :: Property
propSimplifyL = forAll gen $ \(AnyE e, ts) -> within 2000000 $
  let st = toSt ts in case evalT st e of
    Nothing -> property True
    Just v -> let e' = LI.simplifyE (exact e) in
      classify (show e' /= show (exact e)) "changed" $
      counterexample ("lowered and simplified: " ++ show e' ++ " = " ++ show (L.evalE st e') ++ " /= " ++ show v)
        (L.evalE st e' == Just v)
  where
    gen = do
      SomeW w <- elements allW
      d <- choose (1, 5)
      e <- frequency [(3, genT w d), (2, genIdiom w d)]
      st <- genState
      pure (AnyE e, st)

-- ---------------------------------------------------------------------------
-- The core's memory-access rule ("Disasm.IR.Typed.Access"), for any ISA:
-- random instruction-like statements over a few addresses (so loads and
-- stores repeat, and a register of an address may change between them).

propOneAccess :: Property
propOneAccess = forAll ((,) <$> genAccessStmts <*> genState) $ \(ss, ts) ->
  let ss' = oneAccess ss
      widths = M.fromList [ (someName x, someBits x) | st <- ss', x <- stmtRegs st ]
      bits r = M.findWithDefault (widthOfName r) r widths
      cfg = L.Cfg { L.cfgBits = bits, L.cfgResults = [], L.cfgClobber = const [] }
      run = foldl (\acc st -> acc >>= \s0 -> fst <$> L.execStmt cfg s0 (lowerStmt st)) (Right (toSt ts))
      visible st = (M.filterWithKey (\k _ -> not (isAccessReg k)) (L.stRegs st), L.stMem st)
  in classify (length (show ss') /= length (show ss)) "rewritten" $
     counterexample ("after: " ++ show ss' ++ "\nextra loads: " ++ show (extraLoads ss')) (null (extraLoads ss'))
     .&&. case run ss of
       Left _ -> property True
       Right s1 -> counterexample "meaning changed" (fmap visible (run ss') == Right (visible s1))

genAccessStmts :: Gen [Stmt]
genAccessStmts = do
  n <- choose (1, 6)
  vectorOf n stmt
  where
    pool :: [Expr 'W64]
    pool = [RegE a0, Bin Add (RegE a0) (cnst 8), RegE (Reg "x64_1" SW64)]
    a0 = Reg "x64_0" SW64
    stmt = do
      SomeW w <- elements [SomeW SW8, SomeW SW16, SomeW SW32, SomeW SW64]
      frequency
        [ (4, Store <$> elements pool <*> val w)
        , (5, Set <$> elements (regsW w) <*> val w)
        , (1, Set a0 <$> val SW64) ]
    val :: SW w -> Gen (Expr w)
    val w = withKnown w $ frequency
      [ (3, MemE <$> elements pool)
      , (3, Bin Add <$> (MemE <$> elements pool) <*> genTWith regsW False w 1)
      , (2, (\a b -> Bin Xor (MemE a) (MemE b)) <$> elements pool <*> elements pool)
      , (2, genTWith regsW False w 2) ]
