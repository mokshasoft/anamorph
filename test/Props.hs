-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Property tests: every transformation must keep the meaning that
-- Disasm.IR.Eval gives the IR.
--
--  * simplify: 'simplifyE' on random expressions.
--  * passes:   each Flow pass and the structurer on random control-flow
--              graphs, checked one stage at a time so a failure names the
--              pass that broke the program.
module Main (main) where

import           Data.Bits (shiftL)
import           Data.List (intercalate)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import           Data.Word (Word64)
import           Test.Tasty
import           Test.Tasty.QuickCheck

import Disasm.Decompile.CFG
import Disasm.Decompile.Expr (exprSize, regsOf, stmtReads)
import Disasm.Decompile.Flow
import Disasm.Decompile.Structure
import Disasm.IR
import Disasm.IR.Eval

import Cpu (cpuTests)
import PrintC (printTests)
import Typed (typedTests)

main :: IO ()
main = defaultMain $ testGroup "properties"
  [ adjustOption (max (QuickCheckTests 20000)) (testProperty "simplifyE keeps the value" propSimplify)
  , adjustOption (max (QuickCheckTests 3000))  (testProperty "passes keep the meaning" propPasses)
  , adjustOption (max (QuickCheckTests 3000))  (testProperty "propagation stays small" propSize)
  , testProperty "propagation stays small (doubling chain)" propChain
  , cpuTests
  , printTests
  , typedTests
  ]

-- ---------------------------------------------------------------------------
-- Random values and states
-- ---------------------------------------------------------------------------

regNames :: [String]
regNames = ["r0", "r1", "r2", "r3"]

-- | 64-bit values, biased towards the edges where widths matter.
genVal :: Gen Integer
genVal = frequency
  [ (3, elements edges)
  , (2, (`mod` 2 ^ (64 :: Int)) . negate <$> elements edges)
  , (3, choose (0, 300))
  , (2, choose (0, 2 ^ (64 :: Int) - 1))
  , (1, (\e d -> wrap (e + d)) <$> elements edges <*> choose (-3, 3))
  ]
  where edges = [0, 1, 2, 0x7F, 0x80, 0xFF, 0x7FFF, 0x8000, 0xFFFF, 0x7FFFFFFF, 0x80000000
                , 0xFFFFFFFF, 0x100000000, 2 ^ (63 :: Int), 2 ^ (64 :: Int) - 1]

-- | A random machine state, shown as the values it was built from.
data RState = RState [Integer] Integer
instance Show RState where
  show (RState rs seed) = "regs " ++ show (zip regNames rs) ++ ", memory seed " ++ show seed
instance Arbitrary RState where
  arbitrary = RState <$> vectorOf (length regNames) genVal <*> choose (0, 1000000)

toSt :: RState -> St
toSt (RState rs seed) = initSt regOf memOf
  where -- a flag read before any write has the value its copy variable
        -- (cc.b -> cc_b) has, as on entry to a block the copy stands for it
        regOf r = maybe (flagInit (map (\c -> if c == '.' then '_' else c) r)) id (lookup r (zip regNames rs))
        flagInit r = fromIntegral (sum (map fromEnum r)) * 0x9E3779B97F4A7C15 + seed
        memOf a = (a * 2654435761 + seed) `div` 7

-- ---------------------------------------------------------------------------
-- P1: the simplifier
-- ---------------------------------------------------------------------------

-- | Expressions built from a small pool of operands, so that the repeated
-- subterms the rewrite rules look for (x - (x / k) * k, ...) occur often.
genExpr :: Int -> Gen Expr
genExpr d = do
  pool <- vectorOf 3 (leaf 1)
  sized' pool d
  where
    leaf :: Int -> Gen Expr
    leaf _ = frequency
      [ (4, RegE <$> elements regNames)
      , (3, Const <$> genConst)
      , (1, MemE <$> (Const <$> choose (0, 64)) <*> elements [8, 16, 32, 64]) ]
    sized' pool 0 = oneof [elements pool, leaf 0]
    sized' pool n = frequency
      [ (2, elements pool)
      , (1, leaf 0)
      , (6, Bin <$> elements allBin <*> sub <*> sub)
      , (3, Un <$> elements allUn <*> sub)
      , (1, Sel <$> sub <*> sub <*> sub)
      , (2, shaped pool (n - 1)) ]
      where sub = sized' pool (n - 1)

-- | The shapes of the longer rewrite rules, with random operands.
shaped :: [Expr] -> Int -> Gen Expr
shaped pool n = do
  x <- oneof [elements pool, genExpr' n]
  y <- oneof [elements pool, genExpr' n]
  k <- Const <$> genConst
  elements
    [ Bin Sub x (Bin Mul k (Bin SDiv x k))
    , Bin And (Bin Sub x (Bin Mul (Bin SDiv x k) k)) (Const 0xFFFFFFFF)
    , Bin Sub x (Bin Mul k (Bin UDiv x k))
    , Bin And (Bin Sub x (Bin Shl (Bin Sar32 (Bin Add x (Bin Shr x (Const 31))) (Const 1)) (Const 1))) (Const 0xFFFFFFFF)
    , Un SExt64 (Bin Or (Bin Shl (Bin And (Bin Sar32 x (Const 31)) (Const 0xFFFFFFFF)) (Const 32)) (Bin And x (Const 0xFFFFFFFF)))
    , Un SExt64 (Bin Or (Bin Shl (Bin Sar32 x (Const 31)) (Const 32)) (Bin And x (Const 0xFFFFFFFF)))
    , Bin SDiv64 (Un SExt32 x) (Un SExt32 y)
    , Bin SMod64 (Un SExt32 x) (Un SExt32 y)
    , Bin LOr (Bin ULt x y) (Bin Eq x y)
    , Bin LAnd (Bin UGe x y) (Bin Ne x y)
    , Bin And (MemE (Const 8) 16) k
    , Bin And (Bin Shr (MemE (Const 8) 32) (Const 16)) k
    , Bin LAnd x y, Bin LOr x y, Bin LAnd k y, Bin LOr k y
    , Bin Add x (Bin Shl x k), Bin Sub (Bin Shl x k) x
    , Un Not (Bin Lt x y), Un Not (Bin LAnd (Bin Lt x y) (Bin Eq y k))
    , Bin Sar16 x (Const 0), Bin Sar32 x (Const 0)
    , Un SExt16 (Un SExt8 x), Un SExt32 (Bin And x (Const 0xFFFFFFFF)) ]
  where genExpr' m = genExpr (min 2 m)

genConst :: Gen Integer
genConst = frequency
  [ (3, elements [0, 1, 2, 3, 7, 8, 10, 16, 31, 32, 63, 64, 100, 0xFF, 0xFFFF, 0xFFFFFFFF, 0xFF000000])
  , (1, negate <$> choose (1, 9))
  , (1, genVal) ]

allBin :: [BinOp]
allBin = [ Add, Sub, And, Or, Xor, Shl, Shr, Mul, Sar16, Sar32, SDiv, UDiv, Sar64, SDiv64, SMod64
         , UMulHi64, SMulHi64, UMod, SMod, LAnd, LOr, Eq, Ne, Lt, Gt, Le, Ge, ULt, UGt, ULe, UGe ]

allUn :: [UnOp]
allUn = [Neg, Not, Inv, SExt8, SExt16, SExt32, SExt64, Popcnt, Ctz64, Clz64]

newtype AnExpr = AnExpr Expr
instance Show AnExpr where show (AnExpr e) = show e
instance Arbitrary AnExpr where
  arbitrary = AnExpr <$> sized (\s -> genExpr (min 4 (1 + s `div` 20)))
  shrink (AnExpr e) = map AnExpr (shrinkExpr e)

shrinkExpr :: Expr -> [Expr]
shrinkExpr e = case e of
  Bin op a b -> [a, b] ++ [ Bin op a' b | a' <- shrinkExpr a ] ++ [ Bin op a b' | b' <- shrinkExpr b ]
  Un op a    -> [a] ++ [ Un op a' | a' <- shrinkExpr a ]
  Sel c a b  -> [a, b, c] ++ [ Sel c' a b | c' <- shrinkExpr c ] ++ [ Sel c a' b | a' <- shrinkExpr a ]
                ++ [ Sel c a b' | b' <- shrinkExpr b ]
  Const k | k /= 0 -> [Const 0] ++ [ Const 1 | k /= 1 ] ++ [ Const (k `div` 2) | abs k > 2 ]
  _ -> []

propSimplify :: AnExpr -> RState -> Property
propSimplify (AnExpr e) rs =
  let st = toSt rs
      e' = simplifyE e
  in case evalE st e of
       Nothing -> property Discard
       Just v  -> counterexample ("simplified: " ++ show e' ++ "\nvalue " ++ show v ++ " became " ++ show (evalE st e'))
                    (evalE st e' == Just v)

-- ---------------------------------------------------------------------------
-- P2: the dataflow passes and the structurer
-- ---------------------------------------------------------------------------

testRm :: RegModel
testRm = RegModel
  { rmOverlaps = \r -> [r], rmParts = \r -> [r], rmSplit = const []
  , rmVirtual = elem '.', rmModes = [], rmArgRegs = regNames, rmCallerSave = regNames
  , rmRetRegs = ["r0"], rmArgsPositional = True, rmRegBits = const 64
  , rmSP = Nothing, rmStackDown = True, rmLinkReg = Nothing, rmIO = const False
  , rmCodePtr = const Nothing, rmCallPush = 0, rmMemSym = \_ _ -> Nothing, rmPtrSym = const Nothing
  , rmAddrBits = 64, rmClobbersOf = clobbersOf }

-- | Calls to 0x940 change only r0 (the result) and r1, as a lifted
-- function's summary says; any other call changes every register.
clobbersOf :: Expr -> Maybe [String]
clobbersOf (Const 0x940) = Just ["r0", "r1"]
clobbersOf _             = Nothing

testCfg :: Cfg
testCfg = Cfg { cfgBits = const 64, cfgResults = ["r0"]
              , cfgClobber = \t -> if t == 0x940 then ["r1"] else drop 1 regNames }

liveCfg :: [Block] -> LiveCfg
liveCfg bs = LiveCfg
  { lcRm = testRm
  , lcAll = S.fromList (regNames ++ concat [ concatMap stmtReads (bStmts b) | b <- bs ])
  , lcAtRet = \rs -> S.fromList (concatMap (regsOf . snd) rs)
  , lcCallRd = const S.empty
  , lcResults = \_ live -> [ r | r <- ["r0"], r `S.member` live ]
  , lcKeep = const False }

-- | A random function: a few blocks of register and memory statements,
-- ending in returns, jumps, two-way branches and the odd jump table.
newtype Prog = Prog [Block]
instance Show Prog where
  show (Prog bs) = intercalate "\n" (map show bs)
instance Arbitrary Prog where
  arbitrary = do
    n <- choose (1, 7)
    Prog <$> mapM (genBlock n) [0 .. n - 1]
  shrink (Prog bs) =
    [ Prog [ if bStart b == bStart x then x { bStmts = ss } else b | b <- bs ]
    | x <- bs, ss <- shrinkList (const []) (bStmts x) ]
    ++ [ Prog [ if bStart b == bStart x then x { bTerm = TRet [("r0", RegE "r0")] } else b | b <- bs ]
       | x <- bs, bTerm x /= TRet [("r0", RegE "r0")] ]

addr :: Int -> Word64
addr i = fromIntegral i `shiftL` 4

genBlock :: Int -> Int -> Gen Block
genBlock n i = do
  ss <- choose (0, 4) >>= \k -> vectorOf k genStmt
  t <- frequency $
    [ (2, pure (TRet [("r0", RegE "r0")]))
    , (3, TGoto . addr <$> choose (0, n - 1))
    , (1, TIf <$> genCond <*> (addr <$> choose (0, n - 1)) <*> (addr <$> choose (0, n - 1))) ]
    -- as in lifted code: a branch falls through to the next block
    ++ [ (6, TIf <$> genCond <*> (addr <$> choose (0, n - 1)) <*> pure (addr (i + 1))) | i + 1 < n ]
    ++ [ (3, pure (TFall (addr (i + 1)))) | i + 1 < n ]
    ++ [ (1, genSwitch) ]
  pure (Block (addr i) ss t)
  where
    -- a jump table has exactly mask + 1 entries
    genSwitch = do
      r <- elements regNames
      k <- elements [2, 4]
      ts <- vectorOf k (addr <$> choose (0, n - 1))
      pure (TSwitch (Bin And (RegE r) (Const (fromIntegral k - 1))) ts)

flagNames :: [String]
flagNames = ["cc.e", "cc.b"]

genStmt :: Gen Stmt
genStmt = frequency
  [ (6, Set <$> elements regNames <*> genSmall)
    -- flags: set from a comparison, read later by branches and selects
  , (3, Set <$> elements flagNames <*> genRel)
    -- x86-style writes: a 32-bit result zero-extends, an 8-bit one merges
  , (2, (\r e -> Set r (Bin And e (Const 0xFFFFFFFF))) <$> elements regNames <*> genSmall)
  , (2, (\r e -> Set r (Bin Or (Bin And (RegE r) (Const 0xFFFFFFFFFFFFFF00)) (Bin And e (Const 0xFF))))
          <$> elements regNames <*> oneof [genSmall, RegE <$> elements flagNames])
  , (2, (\r f a -> Set r (Sel (RegE f) a (RegE r))) <$> elements regNames <*> elements flagNames <*> genSmall)
  , (2, Store <$> (Const <$> choose (0, 16)) <*> elements [8, 32, 64] <*> genSmall)
  , (1, (\t a -> Call (Const t) [] [("r0", RegE a)] []) <$> elements [0x900, 0x940] <*> elements regNames) ]

genSmall :: Gen Expr
genSmall = frequency
  [ (3, RegE <$> elements regNames)
  , (2, Const <$> genConst)
  , (4, Bin <$> elements [Add, Sub, And, Or, Xor, Mul, Shr] <*> atom <*> atom)
  , (1, MemE <$> (Const <$> choose (0, 16)) <*> elements [8, 32]) ]
  where atom = oneof [RegE <$> elements regNames, Const <$> choose (0, 40)]

genRel :: Gen Expr
genRel = Bin <$> elements [Eq, Ne, Lt, Ge, ULt, UGe, Gt, Le, UGt, ULe] <*> genSmall <*> genSmall

genCond :: Gen Expr
genCond = frequency
  [ (5, genRel)
  , (4, RegE <$> elements flagNames)
  , (2, Un Not . RegE <$> elements flagNames)
  , (1, (\r -> Bin And (RegE r) (Const 1)) <$> elements regNames) ]

-- | The pipeline of Disasm.Decompile for one function, without the frame
-- pass and call-argument annotation (those need a stack pointer and a
-- whole program).
stages :: [Block] -> ([(String, [Block])], [(String, [C])])
stages bs1 =
  let entry  = 0
      seeds  = modeDataflow testRm entry bs1
      prop   = propagateAll testRm entry seeds bs1
      bound  = pruneUnreachable entry (boundSwitches prop)
      cfg    = liveCfg bound
      dead   = dse cfg bound
      folded = foldTemps cfg dead
      conds  = foldConds entry folded
      retBs  = M.fromList [ (bStart b, rs) | b <- conds, null (bStmts b), TRet rs <- [bTerm b], bStart b /= entry ]
      cs     = structure retBs Nothing conds
  in ( [ ("propagateAll", prop), ("boundSwitches+prune", bound), ("dse", dead)
       , ("foldTemps", folded), ("foldConds", conds) ]
     , [ ("structure", cs), ("sugar", sugar cs) ] )

-- ---------------------------------------------------------------------------
-- P6: propagation does not blow up
-- ---------------------------------------------------------------------------

-- | Substituting values into later statements must not grow expressions
-- without bound: every output expression is at most the largest input
-- one with each register replaced by a bounded value (flags, which are
-- always substituted, may contain such registers: hence the square).
sizeBound :: [Block] -> [Block] -> Property
sizeBound bs out =
  let big = 10 ^ (7 :: Int)
      sizes b = map (exprSize big) (blockExprs b)
      mx xs = maximum (1 : concatMap sizes xs)
      bound = (mx bs * 61) ^ (2 :: Int)
  in counterexample ("largest input " ++ show (mx bs) ++ ", output " ++ show (mx out) ++ ", bound " ++ show bound)
       (mx out <= bound)

blockExprs :: Block -> [Expr]
blockExprs b = concatMap stmtEs (bStmts b) ++ termEs (bTerm b)
  where
    stmtEs s = case s of
      Set _ e         -> [e]
      Store a _ e     -> [a, e]
      Call t _ args _ -> t : map snd args
      _               -> []
    termEs t = case t of
      TIf c _ _    -> [c]
      TSwitch e _  -> [e]
      TRet rs      -> map snd rs
      _            -> []

propSize :: Prog -> Property
propSize (Prog bs) = sizeBound bs (propagateAll testRm 0 (modeDataflow testRm 0 bs) bs)

-- | An unrolled CRC: each step reads the previous value twice, so
-- substituting every step into the next doubles the expression.
propChain :: Property
propChain = forAll (choose (1, 40)) $ \n ->
  -- (through fresh registers: a value mentioning its own register is
  -- never substituted, so r0 = f(r0) alone would not grow)
  let regs = cycle ["r1", "r2", "r3"]
      step src dst = Set dst (Bin Xor (Bin Shl (RegE src) (Const 1)) (Bin And (RegE src) (Const 0x80)))
      chain = take n (zipWith step ("r0" : regs) regs)
      final = regs !! (n - 1)
      bs = [Block 0 chain (TRet [("r0", RegE final)])]
  in sizeBound bs (propagateAll testRm 0 (modeDataflow testRm 0 bs) bs)

-- | What a run shows the outside: return values, calls, final memory.
data Obs = Obs [Integer] [Event] [(Integer, Integer)] | Undef String | Fuel
  deriving (Eq, Show)

observe :: Outcome -> Obs
observe o = case o of
  Done st evs vs -> Obs vs evs (M.toList (stMem st))
  Undefined why  -> Undef why
  OutOfFuel      -> Fuel

propPasses :: Prog -> RState -> Property
propPasses (Prog bs) rs =
  let st = toSt rs
      ref = observe (runBlocks testCfg 200 0 bs st)
      (blockStages, cStages) = stages bs
      check name got = counterexample (name ++ " changed the result:\n  before: " ++ show ref ++ "\n  after:  " ++ show got
                                       ++ "\n" ++ dump name) (got == ref)
      prev name = last (bs : [ b | ((_, b), (n', _)) <- zip blockStages (drop 1 blockStages), n' == name ])
      dump name = case lookup name blockStages of
        Just b  -> "input:\n" ++ intercalate "\n" (map show (prev name))
                   ++ "\noutput:\n" ++ intercalate "\n" (map show b)
        Nothing -> "input:\n" ++ intercalate "\n" (map show (snd (last blockStages)))
                   ++ "\noutput:\n" ++ maybe "" (intercalate "\n" . map show) (lookup name cStages)
  in case ref of
       Obs{} -> conjoin ( [ check n (observe (runBlocks testCfg 4000 0 b st)) | (n, b) <- blockStages ]
                       ++ [ check n (observe (runC testCfg 40000 c st)) | (n, c) <- cStages ] )
       _ -> property Discard
