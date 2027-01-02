-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Property tests: every transformation must keep the meaning that
-- Disasm.IR.Eval gives the IR.
--
--  * simplify: 'simplifyE' on random expressions.
--  * passes:   each Flow pass and the structurer on random control-flow
--              graphs, checked one stage at a time so a failure names the
--              pass that broke the program.
{-# LANGUAGE DataKinds, GADTs #-}
module Main (main) where

import qualified Anamorph.IR.Expr as AE
import qualified Anamorph.IR.Stmt as AS
import qualified Anamorph.Isa.Cut as AC
import           CasesT (casesTests)
import           ChecksumT (checksumTests)
import           Chips (chipTests)
import           Control.Monad (foldM)
import           Cpu (cpuTests)
import           CpuA32 (cpuA32Tests)
import           CpuArm (cpuArmTests)
import           CpuHexagon (cpuHexagonTests)
import           Data.Bits (shiftL)
import           Data.List (intercalate, isInfixOf, sort)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import           Data.Word (Word64)
import           Disasm.Decompile (callReadsOf, websCallRd)
import           Disasm.Decompile.Bridge (regU)
import           Disasm.Decompile.CFG
  ( Block
  , BlockOf(Block, bStart, bStmts, bTerm)
  , TBlock
  , Term(TIf, TRet, TSwitch)
  , TTerm(TTFall, TTGoto, TTIf, TTRet, TTSwitch)
  , checkFunction
  , linkReturns
  , lowerBlock
  , mapTTerm
  , succsOf
  , tableCases
  , toBlocks
  )
import           Disasm.Decompile.Cases (casesFromTests)
import           Disasm.Decompile.Checked (checked, plainC)
import           Disasm.Decompile.Expr (exprSize)
import           Disasm.Decompile.Flow
  ( LiveCfg(LiveCfg, lcAll, lcAtRet, lcCallRd, lcResults, lcRm, lcSigs, lcUnit)
  , constBranches
  , dse
  , foldConds
  , foldTemps
  , liveIns
  , lowerSimplified
  , pruneUnreachable
  , stmtNames
  , threadJumps
  )
import           Disasm.Decompile.Frame
  ( Frame(frBlocks, frIncoming, frLocals, frNote, frSaved, frSlots)
  , OnStack(OnStack)
  , framePass
  , slotName
  , stackArg
  )
import           Disasm.Decompile.Propagate (modeDataflow, propagateAll)
import           Disasm.Decompile.RunC (runC)
import           Disasm.Decompile.Storage (separate, separateSigs)
import           Disasm.Decompile.Structure (C(CIf, CLoop, CStmt, CSwitchS), structured, sugar)
import           Disasm.Decompile.Tables (boundSwitches)
import           Disasm.Decompile.Webs (splitPointers)
import           Disasm.IR
  ( BinOp
        ( Add, And, Eq, Fp, FpIs, Ge, Gt, LAnd, Le, LOr, Lt, Mul, Ne, Or, Sar16, Sar32, Sar64,
          SDiv, SDiv64, Shl, Shr, SMod, SMod64, SMulHi64, Sub, UDiv, UGe, UGt, ULe, ULt, UMod,
          UMulHi64, Xor )
  , Expr(Bin, Const, MemE, RegE, Sel, Un)
  , RegModel
        ( RegModel, rmAddrBits, rmArgOrder, rmArgRegs, rmCallerSave, rmCallPush, rmCodeBits,
          rmCodePtr, rmControl, rmDeclares, rmDevice, rmFloatReg, rmHandler, rmIntBits, rmLinkReg,
          rmMemSym, rmModes, rmModesAtCalls, rmPair, rmPointerArgs, rmPtrSym, rmRareArgs,
          rmRareRets, rmRegs, rmRetRegs, rmSP, rmStackDown, rmViews, rmVirtual )
  , Stmt(Call, Goto, IfGoto, Ret, Set, Store, Switch, Todo)
  , UnOp(Clz64, Ctz64, FpTo, Inv, Neg, Not, Popcnt, Sat32, SExt16, SExt32, SExt64, SExt8)
  , flatModel
  , rmOverlaps
  , simplifyE
  , views
  )
import           Disasm.IR.Eval
  ( Cfg(Cfg, cfgBits, cfgClobber, cfgResults)
  , Event
  , Outcome(Done, OutOfFuel, Undefined)
  , St(stMem, stMemInit, stRegInit)
  , evalE
  , execStmt
  , initSt
  , initStCell
  , runBlocks
  , wrap
  )
import qualified Disasm.IR.Typed as T
import           Functions (functionTests)
import           FunctionsC28x (c28xFunctionTests)
import           FunctionsX86 (x86FunctionTests)
import           HexagonT (hexagonTests)
import           ImageT (imageTests)
import           JumpTable (jumpTableTests)
import           NotesT (notesTests)
import           Passing (passingTests)
import           PrintC (printTests)
import           ProvedA32 (provedA32Tests)
import           Regs (regTests)
import           Signatures (signatureTests)
import           Test.Tasty (adjustOption, defaultMain, testGroup)
import           Test.Tasty.QuickCheck
  ( Arbitrary(arbitrary, shrink)
  , Discard(Discard)
  , Gen
  , Property
  , QuickCheckTests(QuickCheckTests)
  , Testable(property)
  , (.&&.)
  , (===)
  , choose
  , conjoin
  , counterexample
  , elements
  , forAll
  , frequency
  , label
  , listOf1
  , once
  , oneof
  , shrinkList
  , sized
  , testProperty
  , vectorOf
  )
import           Trees (treeTests)
import           Typed (typedTests)

main :: IO ()
main = cpuArmTests >>= \armTests -> cpuA32Tests >>= \a32Tests -> cpuHexagonTests >>= \hexagonCpu -> defaultMain $ testGroup "properties"
  [ adjustOption (max (QuickCheckTests 20000)) (testProperty "simplifyE keeps the value" propSimplify)
  , testProperty "memory of 16-bit cells: a word's store is one cell" propCells
  , adjustOption (max (QuickCheckTests 3000))  (testProperty "passes keep the meaning" propPasses)
  , adjustOption (max (QuickCheckTests 3000))  (testProperty "the structured tree is checked to be the blocks' code" propChecked)
  , adjustOption (max (QuickCheckTests 3000))  (testProperty "propagation stays small" propSize)
  , adjustOption (max (QuickCheckTests 3000))  (testProperty "framePass keeps the meaning of a frame that never escapes" propFrame)
  , testProperty "framePass: a callee's stack argument is the caller's slot variable" (once propFrameStkArg)
  , testProperty "framePass: results on the stack are the slots' variables" (once propFrameGot)
  , testProperty "framePass: a slot a call passes is not read from its variable after the call" (once propFrameDeadSlot)
  , testProperty "propagation stays small (doubling chain)" propChain
  , adjustOption (max (QuickCheckTests 3000))  (testProperty "function graphs are closed" propClosed)
  , adjustOption (max (QuickCheckTests 3000))  (testProperty "functions are cut as the proved cut" propCutProved)
  , testProperty "function graphs are closed: link register returns" propLinkReturn
  , testProperty "propagation: modes the calling convention fixes" propModes
  , testProperty "propagation: flags that read each other" (propPasses flagSwap)
  , testProperty "propagation: a mode set before an instruction not lifted" propModeTodo
  , testProperty "propagation: a flag a call changes is not read from before it" propCallFlag
  , testProperty "propagation: a flag a call changes is not read stale in a later block" propCallFlagLater
  , testProperty "foldTemps: a frame slot an indirect call may read keeps its write" propFoldSlot
  , testProperty "dse: a write of the stack pointer a call reads is kept" propDseSpCall
  , testProperty "dse: a live result given to another register is kept" propDseOwnResult
  , testProperty "splitPointers: a write of the stack pointer a call reads is not renamed" propWebsSpCall
  , testProperty "constBranches: a constant condition by its value, not its literal" propConstLiteral
  , testProperty "separate: a whole read after a call that clobbers its part alone" propSepClobberPart
  , testProperty "separate: views synced before a helper with its own convention" propSepOwnCall
  , testProperty "separate: a parameter the call does not annotate read as the machine has it" propSepMissingParam
  , adjustOption (max (QuickCheckTests 5000)) (testProperty "propagation: flags copied and saved" (forAll genFlagProg propPasses))
  , cpuTests
  , armTests
  , a32Tests
  , provedA32Tests
  , hexagonCpu
  , printTests
  , typedTests
  , regTests
  , signatureTests
  , jumpTableTests
  , functionTests
  , chipTests
  , c28xFunctionTests
  , passingTests
  , x86FunctionTests
  , notesTests
  , checksumTests
  , imageTests
  , casesTests
  , treeTests
  , hexagonTests
  ]

-- | Memory of 16-bit cells (the word-addressed C28x): a 16-bit store at a
-- is read back whole at a, and leaves the cell at a + 1 (the
-- semantics read a w-bit access as w/8 bytes at a, a + 1, ..., so the
-- store's high byte showed at a + 1).
propCells :: Property
propCells = forAll (choose (0, 2 ^ (32 :: Int))) $ \a -> forAll genVal $ \v -> forAll (choose (0, 2 ^ (16 :: Int) - 1)) $ \m1 ->
  let st0 = initStCell 16 (const 0) (\x -> if x == a + 1 then m1 else 0)
  in case execStmt testCfg st0 (Store (Const a) 16 (Const v)) of
       Left why -> counterexample why False
       Right (st1, _) ->
         evalE st1 (MemE (Const a) 16) === Just (v `mod` 2 ^ (16 :: Int))
         .&&. evalE st1 (MemE (Const (a + 1)) 16) === Just m1
         .&&. evalE st1 (MemE (Const a) 32) === Just (v `mod` 2 ^ (16 :: Int) + m1 * 2 ^ (16 :: Int))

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
        -- (cc.b -> cc_b_, tf -> tf_) has, as on entry to a block the copy stands for it;
        -- a flag is one bit
        regOf r = maybe (flagInit (filter (`notElem` "._") r)) id (lookup r named)
        -- a part's variable starts with the bits its whole has
        named = zip regNames rs ++ [ (T.regName p, v `div` 2 ^ sh `mod` 2 ^ (32 :: Int))
                                   | p <- tParts, Just (w, sh) <- [partAt (T.regName p)]
                                   , Just v <- [lookup (T.regName w) (zip regNames rs)] ]
        flagInit r = (fromIntegral (sum (map fromEnum r)) * 0x9E3779B97F4A7C15 + seed) `div` 7 `mod` 2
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
         , UMulHi64, SMulHi64, UMod, SMod, LAnd, LOr, Eq, Ne, Lt, Gt, Le, Ge, ULt, UGt, ULe, UGe ] ++ [ Fp n o | n <- [32, 64], o <- [minBound ..] ] ++ [ FpIs n o | n <- [32, 64], o <- [minBound ..] ]

allUn :: [UnOp]
allUn = [Neg, Not, Inv, SExt8, SExt16, SExt32, SExt64, Popcnt, Ctz64, Clz64, Sat32] ++ map FpTo [minBound ..]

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

-- | Registers with named parts, in both shapes: r0 is exactly two halves
-- (C28x ACC = AH:AL), r1 has a named low part and upper bits without a
-- name (C28x XAR4 and AR4).
tViews :: [(String, [T.SomeReg])]
tViews = [ ("r0", [T.SomeReg r0l, T.SomeReg r0h]), ("r1", [T.SomeReg r1l]) ]

r0l, r0h, r1l :: T.Reg 'T.W32
r0l = T.Reg "r0l" T.SW32
r0h = T.Reg "r0h" T.SW32
r1l = T.Reg "r1l" T.SW32

tParts :: [T.Reg 'T.W32]
tParts = [r0l, r0h, r1l]

withParts :: String -> [String]
withParts r = r : maybe [] (map T.someName) (lookup r tViews)

-- | Each part: its register and its lowest bit.
partAt :: String -> Maybe (T.Reg 'T.W64, Int)
partAt p = lookup p [ ("r0l", (T.Reg "r0" T.SW64, 0)), ("r0h", (T.Reg "r0" T.SW64, 32)), ("r1l", (T.Reg "r1" T.SW64, 0)) ]

-- | What a program with overlapping registers means, spelled out: the
-- wholes are the storage, reading a part narrows its whole and writing one
-- changes those bits of it.
onWholes :: TBlock -> TBlock
onWholes (Block a ss t) = Block a (map onS ss) (mapTTerm rd t)
  where
    onS s = case T.mapStmtExprs rd s of
      T.Set r e | Just (w, sh) <- partAt (T.regName r) ->
        T.Set w (T.Bin T.Or (T.Bin T.And (T.RegE w) (T.cnst (2 ^ (64 :: Int) - 1 - 0xFFFFFFFF * 2 ^ sh)))
                            (T.Shift T.Shl (T.resize T.SW64 e) (bitNo sh)))
      s' -> s'
    rd :: T.Expr w -> T.Expr w
    rd = T.substWith $ \r -> case partAt (T.regName r) of
      Just (w, sh) -> Just (T.resize (T.regW r) (T.Shift T.Shr (T.RegE w) (bitNo sh)))
      Nothing      -> Nothing
    bitNo :: Int -> T.Expr 'T.W8
    bitNo = T.cnst . toInteger

-- | The program's parameters: a whole and a part, so that the variables
-- overlapping them ('apartSt') hold nothing of use at entry.
paramNames :: [String]
paramNames = ["r0", "r1l"]

-- | The state a program whose names are variables starts in: the
-- parameters have their values, and the bits of them that other variables
-- name are wrong there.
apartSt :: St -> St
apartSt st = st { stRegInit = \r -> case r of
    "r0l" -> junk (stRegInit st r)
    "r0h" -> junk (stRegInit st r)
    "r1"  -> junk (stRegInit st r)
    _     -> stRegInit st r }
  where junk v = v - v `mod` 2 ^ (32 :: Int) + (v + 0x1234567) `mod` 2 ^ (32 :: Int)

testRm :: RegModel
testRm = RegModel
  { rmViews = views [ (w, map T.someName ps) | (w, ps) <- tViews ]
  , rmVirtual = \r -> '.' `elem` r || r == "tf", rmModes = [], rmModesAtCalls = [], rmRareArgs = [], rmRareRets = [], rmPair = Nothing, rmFloatReg = const False, rmArgRegs = regNames, rmCallerSave = concatMap withParts regNames
  , rmRetRegs = ["r0"], rmArgOrder = [map (: []) regNames]
  , rmRegs = T.regFile ([ T.SomeReg (T.Reg n T.SW64) | n <- regNames ] ++ concatMap snd tViews)
  , rmSP = Nothing, rmStackDown = True, rmLinkReg = Nothing, rmControl = const Nothing, rmDeclares = const [], rmDevice = const Nothing, rmHandler = Nothing
  , rmCodeBits = 0, rmCodePtr = const Nothing, rmCallPush = 0, rmMemSym = \_ _ -> Nothing, rmPtrSym = const Nothing
  , rmAddrBits = 64, rmIntBits = 32, rmPointerArgs = [] }


testCfg :: Cfg
testCfg = Cfg { cfgBits = \r -> maybe 64 T.someBits (lookup r [ (T.someName p, p) | p <- concatMap snd tViews ]), cfgResults = [("r0", "r0")]
              , cfgClobber = \t -> case t of
                  0x940 -> withParts "r1"
                  0x980 -> concatMap withParts [ r | r <- drop 1 regNames, r /= "r2" ]
                  _     -> concatMap withParts (drop 1 regNames) }

-- | What a call destroys holds junk after it. The reference run stops at a
-- read of it; here the read happens (a write to a part merges into the
-- destroyed whole, 'separate' copies a destroyed part where paths meet),
-- and the value must not matter.
junkAfterCalls :: Block -> Block
junkAfterCalls b = b { bStmts = concatMap after (bStmts b) }
  where
    after s@(Call (Const t) _ _ _) =
      s : [ Set r (Const (0x5A5A5A5A5A5A5A5A + toInteger (length r) * t)) | r <- cfgClobber testCfg t ]
    after s = [s]

liveCfg :: RegModel -> [TBlock] -> LiveCfg
liveCfg rm bs = LiveCfg
  { lcRm = rm
  , lcSigs = []
  , lcAll = S.fromList (concatMap withParts regNames ++ concat [ concatMap stmtNames (bStmts b) | b <- bs ])
  , lcAtRet = \rs -> S.fromList [ T.someName x | T.Arg _ e <- rs, x <- T.regsOf e ]
  , lcCallRd = const S.empty
  , lcResults = \_ live -> [ T.SomeReg r | r <- take 1 tRegs, any (`S.member` live) (rmOverlaps rm (T.regName r)) ]
  , lcUnit = 8 }

addr :: Int -> Word64
addr i = fromIntegral i `shiftL` 4

flagNames :: [String]
flagNames = ["cc.e", "cc.b", "tf"]

-- | Typed propagation.
propagateT :: [TBlock] -> [TBlock]
propagateT bs = propagateAll testRm 0 (modeDataflow testRm 0 bs) bs

-- | ... and the lowered IR it becomes (for the interpreter).
propagate :: [TBlock] -> [Block]
propagate = map lowered . propagateT

lowered :: TBlock -> Block
lowered = lowerSimplified

-- | The stages whose registers still overlap.
overlapping :: [String]
overlapping = ["propagateAll", "boundSwitches+prune", "dse, overlapping"]

-- | A function's results: what its first return gives.
retsOf :: [TBlock] -> [String]
retsOf bs = concat (take 1 [ [ T.regName r | T.Arg r _ <- xs ] | Block _ _ (TTRet xs) <- bs ])

-- | The pipeline of Disasm.Decompile for one function, without the frame
-- pass and call-argument annotation (those need a stack pointer and a
-- whole program). Each typed stage is checked in its lowered form: up to
-- 'separate' a part and its whole are the same storage ('onWholes' says
-- what that means), after it every name is a variable of its own.
stages :: [TBlock] -> ([(String, [Block])], [(String, [C])], [TBlock])
stages bs1 =
  let entry  = 0
      prop   = propagateT bs1
      bound  = pruneUnreachable entry (boundSwitches testRm entry prop)
      cfgR   = liveCfg testRm bound
      deadR  = dse cfgR bound
      apart  = separate testRm paramNames (liveIns cfgR deadR) entry deadR
      cfg    = liveCfg (flatModel testRm) apart
      dead   = dse cfg apart
      folded = foldTemps cfg dead
      consts = constBranches entry folded
      hops   = threadJumps entry consts
      conds  = foldConds entry hops
      cases  = dse cfg (casesFromTests True cfg (retsOf conds) entry conds)
      split  = fst (splitPointers testRm 8 (`elem` regNames) (\_ _ -> True) (const []) entry True cases)
      cs     = structured split
      over   = map (lowered . onWholes)
  in ( [ (n, over b) | (n, b) <- zip overlapping [prop, bound, deadR] ]
       ++ [ ("separate", map lowered apart), ("dse", map lowered dead)
       , ("foldTemps", map lowered folded), ("constBranches", map lowered consts), ("threadJumps", map lowered hops)
       , ("foldConds", map lowered conds)
       , ("casesFromTests", map lowered cases), ("splitPointers", map lowered split) ]
     , [ ("structure", cs), ("sugar", sugar cs) ]
     , split )

-- | The CFG builder's graphs are closed (every successor is a block) on
-- any lifted code.
propClosed :: Property
propClosed = forAll genLifted $ \insns ->
  let bs = toBlocks 0 insns
  in counterexample (unlines (map show bs)) (checkFunction bs === Right ())

-- | The CFG builder cuts as the proved one does (Anamorph.Isa.Cut, of which
-- formal/ proves that the blocks run as the instructions do): the same
-- blocks, of the same instructions, going to the same addresses, and a hole
-- at the same addresses, so none where there is code. (Of one instruction at
-- least: no code is no function here, and a hole there.) Each instruction
-- writes its own number, to be told by.
propCutProved :: Property
propCutProved = forAll genLifted $ \insns ->
  let marked = [ (a, n, Set "r0" (Const i) : filter isTerm ss) | (i, (a, n, ss)) <- zip [0 ..] insns ]
      ours   = [ (toInteger (bStart b), [ i | Set _ (Const i) <- bStmts b ], map toInteger (succsOf (bTerm b))) | b <- toBlocks 0 marked ]
      proved = [ (AS.bStart b, [ i | AS.Assign _ (AE.Const _ i) <- AS.bStmts b ], AS.succsOf (AS.bTerm b))
               | b <- AC.cut (const []) 0 (map piece marked) ]
  in sort ours === sort proved
  where
    isTerm s = case s of { Set _ _ -> False; _ -> True }
    w64 = AE.W64
    piece (a, n, ss) = AC.MkPiece (toInteger a) (toInteger n)
      [ AS.Assign (AE.MkReg "r0" w64) (AE.Const w64 i) | Set _ (Const i) <- ss ]
      (case filter isTerm ss of
         Goto t : _     -> Just (AS.TGoto (toInteger t))
         IfGoto _ t : _ -> Just (AS.TIf (AE.Const AE.W1 1) (toInteger t) (toInteger n))
         Switch _ ts : _ -> Just (AS.TSwitch (AE.Const w64 0) (AS.MkCases [ ([toInteger k], toInteger t) | (k, t) <- zip [0 :: Int ..] ts ] Nothing))
         Ret : _        -> Just (AS.TRet [])
         _              -> Nothing)

-- | Lifted code as it comes: gaps that did not decode, branches into the
-- middle of an instruction, instructions that overlap, targets outside what
-- was lifted.
genLifted :: Gen [(Word64, Word64, [Stmt])]
genLifted = do
  n <- choose (1, 30 :: Int)
  let step (a, acc) _ = do
        len <- choose (1, 4)
        ss <- genStmts
        skip <- frequency [(6, pure 0), (1, choose (1, 3)), (1, pure (negate (len - 1)))]
        let next = a + len
        pure (max (a + 1) (next + skip), (a, next, ss) : acc)
  (_, rev) <- foldM step (0 :: Word64, []) [1 .. n]
  pure (reverse rev)
  where
    tgt = choose (0, 130)
    genStmts = frequency
      [ (5, pure [Set "r0" (Const 1)])
      , (2, (\t -> [Goto t]) <$> tgt)
      , (2, (\t -> [Set "r0" (Const 1), IfGoto (RegE "r0") t]) <$> tgt)
      , (1, pure [Ret])
      , (1, (\ts -> [Switch (RegE "r0") ts]) <$> listOf1 tgt) ]

-- | A jump through the link register is a return exactly when nothing else
-- in the function may change that register. The jump is lifted as a call,
-- and r1 is caller-save, so the jump itself must not count as a change.
-- A call through it and then a return, two instructions, stay.
propLinkReturn :: Property
propLinkReturn = conjoin
  [ counterexample name (map (\(_, _, ss) -> length ss) (linkReturns rm insns) === want)
  | (name, insns, want) <-
      [ ("unchanged", [one other, jump r1], [1, 1])
      , ("written", [one (T.Set r1 (T.cnst 5)), jump r1], [1, 2])
      , ("changed by a call", [one (T.Call (T.cnst 9 :: T.Expr 'T.W64) T.std [] []), jump r1], [1, 2])
      , ("another register", [one other, jump r2], [1, 2])
      , ("a call and then a return", [one other, one (T.Call (T.RegE r1) T.std [] []), one T.Ret], [1, 1, 1]) ] ]
  where
    rm = testRm { rmLinkReg = Just "r1" }
    (r0, r1, r2) = case tRegs of { a : b : c : _ -> (a, b, c); _ -> error "tRegs" }
    other = T.Set r0 (T.cnst 1)
    one s = (0, 1, [s])
    jump r = (1, 2, [T.Call (T.RegE r) T.std [] [], T.Ret])

-- | A mode register has its conventional value at entry and after a call,
-- whatever the function set it to.
-- | Two flags that change places (through a third), read in the next block:
-- each one's value is in the variable the other is about to be copied to.
flagSwap :: TProg
flagSwap = TProg
  [ Block (addr 0) [T.Set tf (T.RegE e), T.Set e (T.Not (T.RegE b)), T.Set b (T.RegE tf)] (TTGoto (addr 1))
  , Block (addr 1) [ T.Set r (T.Bin T.Add (T.ZExt (T.RegE e)) (T.Shift T.Shl (T.ZExt (T.RegE b)) (T.cnst 1 :: T.Expr 'T.W8)))
                   | r <- take 1 tRegs ] (TTRet [ T.Arg r (T.RegE r) | r <- take 1 tRegs ]) ]
  where (e, b, tf) = case tFlags of { [x, y, z] -> (x, y, z); _ -> error "tFlags" }

-- | A mode set before an instruction not lifted, read after it (a C28x
-- library function, LPADDR): the instruction forgets every binding, so the
-- set must stay where the read sees it. Propagation once dropped it and the
-- read saw the mode the function was entered with.
propModeTodo :: Property
propModeTodo = counterexample (intercalate "\n" (map show out)) (not (any readsMode after) || any setsMode out)
  where
    rm = testRm { rmModes = ["tf"], rmModesAtCalls = [("tf", 0)]
                , rmRegs = T.regFile (T.SomeReg mode : [ T.SomeReg (T.Reg n T.SW64) | n <- regNames ] ++ concatMap snd tViews) }
    (r0, mode) = case (tRegs, tFlags) of { (a : _, [_, _, c]) -> (a, c); _ -> error "tRegs" }
    bs = [Block 0 [T.Set mode (T.cnst 1), T.Todo "LPADDR" T.ReadsAny, T.Set r0 (T.ZExt (T.RegE mode))] (TTRet [])]
    out = concatMap (bStmts . lowerBlock) (propagateAll rm 0 (modeDataflow rm 0 bs) bs)
    after = drop 1 (dropWhile (not . isTodo) out)
    isTodo s = case s of { Todo _ _ -> True; _ -> False }
    readsMode s = case s of { Set "r0" e -> "tf" `isInfixOf` show e; _ -> False }
    setsMode s = case s of { Set "tf" _ -> True; _ -> False }

-- | A branch on a constant goes where the constant's value says: a literal
-- not cut to the condition's one bit (2, -2) is false, as the evaluator
-- has it (found proving constBranches, formal/Anamorph/Flow/Control).
propConstLiteral :: Property
propConstLiteral = conjoin
  [ counterexample (show k) (map bStart (constBranches 0 (bs k)) === want)
  | (k, want) <- [(2, [0, 0x10]), (-2, [0, 0x10]), (0, [0, 0x10]), (1, [0, 0x20]), (3, [0, 0x20])] ]
  where
    bs :: Integer -> [TBlock]
    bs k = [Block 0 [] (TTIf (T.Const k) 0x20 0x10), Block 0x10 [] (TTRet []), Block 0x20 [] (TTRet [])]

-- | A flag the call may change (flags are caller-save on every target):
-- read after the call, it is what the callee left (ARM's __aeabi_cdcmple
-- returns in the flags), copied right after the call, not a copy of the
-- value before.
propCallFlag :: Property
propCallFlag = counterexample (intercalate "\n" (map show out)) (any readsRet after && not (any readsCopy after))
  where
    rm = testRm { rmCallerSave = concatMap withParts regNames ++ ["cc.e"]
                , rmRegs = T.regFile (T.SomeReg e : [ T.SomeReg (T.Reg n T.SW64) | n <- regNames ] ++ concatMap snd tViews) }
    (r0, r1, r2, e) = case (tRegs, tFlags) of { (a : b : c : _, f : _) -> (a, b, c, f); _ -> error "tRegs" }
    bs = [Block 0 [ T.Set e (T.Rel T.ULt (T.RegE r0) (T.RegE r1))
                  , T.Call (T.cnst 0x900 :: T.Expr 'T.W64) T.std [] []
                  , T.Set r2 (T.ZExt (T.RegE e)) ] (TTRet [])]
    out = concatMap (bStmts . lowerBlock) (propagateAll rm 0 (modeDataflow rm 0 bs) bs)
    after = drop 1 (dropWhile (not . isCall) out)
    isCall s = case s of { Call {} -> True; _ -> False }
    readsCopy s = case s of { Set "r2" x -> "cc_e_" `isInfixOf` show x && not ("cc_e__ret" `isInfixOf` show x); _ -> False }
    readsRet s = case s of { Set "r2" x -> "cc_e__ret" `isInfixOf` show x; _ -> False }

-- | A frame slot written before an indirect call, which may read any slot
-- of the frame (Decompile.hs's lcCallRd), and passed to it: the write is
-- not folded into the argument. foldTemps did fold it, though dse kept the
-- write for that call (found by its proof).
propFoldSlot :: Property
propFoldSlot = counterexample (intercalate "\n" (map show out)) (any writesSlot out)
  where
    slot = T.Reg "slot0" T.SW64
    rm = testRm { rmRegs = T.regFile (T.SomeReg slot : [ T.SomeReg (T.Reg n T.SW64) | n <- regNames ] ++ concatMap snd tViews) }
    (r0, r1, r2) = case tRegs of { (a : b : c : _) -> (a, b, c); _ -> error "tRegs" }
    bs = [Block 0 [ T.Set slot (T.RegE r1)
                  , T.Call (T.RegE r2) T.std [T.Arg r0 (T.RegE slot)] [] ] (TTRet [])]
    cfg = (liveCfg rm bs) { lcCallRd = \(T.SomeExpr t) -> case t of { T.Const _ -> S.empty; _ -> S.fromList ["slot0"] } }
    out = concatMap (bStmts . lowerBlock) (foldTemps cfg bs)
    writesSlot s' = case s' of { Set "slot0" _ -> True; _ -> False }

-- | A call reads the stack pointer: the callee's frame starts there (the
-- call rule, Flow.Sem.Prog). A write of it before a call that no statement
-- after reads (the stack pointer set again from another register, as x86's
-- `leave` does) is not dead. dse took it as dead, the configuration's call
-- reads (Decompile.hs's callReadsOf) not naming the stack pointer; found
-- proving the call premises from the program's semantics.
-- The stack pointer is a register of the address's width, which Decompile
-- lets splitPointers split; a call by the convention reads it (where its
-- callee's frame starts) though it is not among the call's arguments.
propWebsSpCall :: Property
propWebsSpCall = counterexample (intercalate "\n" (map show out)) (lastSp (takeWhile (not . isCall) out) == Just "r3")
  where
    rm = testRm { rmSP = Just "r3", rmCallerSave = concatMap withParts ["r0", "r1", "r2"] }
    (r1, r2, r3) = case tRegs of { (_ : b : c : d : _) -> (b, c, d); _ -> error "tRegs" }
    at r k = T.Bin T.Add (T.RegE r) (T.cnst k) :: T.Expr 'T.W64
    -- the stack pointer, moved and then set from another register (an
    -- epilogue's sp = fp), memory accessed at both
    bs = [Block 0 [ T.Set r3 (T.Bin T.Sub (T.RegE r3) (T.cnst 16))
                  , T.Store (at r3 8) (T.RegE r1)
                  , T.Set r3 (T.RegE r2)
                  , T.Store (at r3 0) (T.RegE r1)
                  , T.Call (T.cnst 0x940 :: T.Expr 'T.W64) T.std [] [] ] (TTRet [])]
    out = concatMap (bStmts . lowerBlock) (fst (splitPointers rm 8 (== "r3") (\_ _ -> True) (websCallRd rm []) 0 True bs))
    -- the register the stack pointer's last value (r2's) is in
    lastSp ss = case [ d | Set d (RegE "r2") <- ss ] of { [] -> Nothing; ds -> Just (last ds) }
    isCall s' = case s' of { Call {} -> True; _ -> False }

propDseSpCall :: Property
propDseSpCall = counterexample (intercalate "\n" (map show out)) (any setsSp (takeWhile (not . isCall) out))
  where
    rm = testRm { rmSP = Just "r3", rmCallerSave = concatMap withParts ["r0", "r1", "r2"] }
    (r1, r3) = case tRegs of { (_ : b : _ : d : _) -> (b, d); _ -> error "tRegs" }
    bs = [Block 0 [ T.Set r3 (T.Bin T.Sub (T.RegE r3) (T.cnst 16))
                  , T.Call (T.cnst 0x940 :: T.Expr 'T.W64) T.std [] []
                  , T.Set r3 (T.RegE r1) ] (TTRet [])]
    cfg = (liveCfg rm bs) { lcCallRd = callReadsOf rm [] }
    out = concatMap (bStmts . lowerBlock) (dse cfg bs)
    setsSp s' = case s' of { Set "r3" _ -> True; _ -> False }
    isCall s' = case s' of { Call {} -> True; _ -> False }

-- | A call's result gives a callee's register to a variable of the
-- caller (the variable set from the register after the call). dse kept a
-- result only where its register is not the machine's (framePass's results
-- on the stack), taking every other for one that gives a register to
-- itself, made again from what is live: a result of a machine register to
-- another variable, live after the call, was dropped, and the variable read
-- as it was before the call. No call dse sees in Decompile has one (they
-- come with splitPointers, after the last dse); found when the proofs'
-- semantics was made to set a call's results.
propDseOwnResult :: Property
propDseOwnResult = counterexample (intercalate "\n" (map show out)) (any givesR1 out)
  where
    rm = testRm { rmCallerSave = concatMap withParts ["r0", "r1", "r2"] }
    (r0, r1) = case tRegs of { (a : b : _) -> (a, b); _ -> error "tRegs" }
    bs = [Block 0 [ T.Call (T.cnst 0x940 :: T.Expr 'T.W64) T.std [] [T.Res r0 r1] ] (TTRet [T.Arg r1 (T.RegE r1)])]
    cfg = liveCfg rm bs
    out = concatMap (bStmts . lowerBlock) (dse cfg bs)
    givesR1 s' = case s' of { Call _ _ _ res -> any (\(g, v) -> (g, v) == ("r0", "r1") || (v, g) == ("r0", "r1")) res; _ -> False }

-- | A call that clobbers a part but not its whole leaves the whole's
-- other bits as they were: a read of the whole after it merges the part's
-- new bits in. 'separate' held such a part as both variables' (the rule for
-- a part clobbered with its whole), so the whole's variable was read, its
-- low bits from before the call. Found proving 'separate'.
propSepClobberPart :: Property
propSepClobberPart = counterexample (intercalate "\n" (map show out)) (any setsR0 (dropWhile (not . isCall) out))
  where
    rm = testRm { rmCallerSave = ["r0l"] }
    r0 = head tRegs
    bs = [Block 0 [ T.Set r0 (T.cnst 5), T.Call (T.cnst 0x940 :: T.Expr 'T.W64) T.std [] [] ] (TTRet [T.Arg r0 (T.RegE r0)])]
    out = concatMap (bStmts . lowerBlock) (separate rm paramNames M.empty 0 bs)

-- | A helper with its own convention may read any register: before the
-- call, each whole holds its parts' newest bits and each part its own.
-- 'separate' merged only what the call's target and arguments read, so the
-- helper saw r0 without the r0l written just before. Found proving
-- 'separate'.
propSepOwnCall :: Property
propSepOwnCall = counterexample (intercalate "\n" (map show out)) (any setsR0 (takeWhile (not . isCall) out))
  where
    bs = [Block 0 [ T.Set r0l (T.cnst 7), T.Call (T.cnst 0x900 :: T.Expr 'T.W64) (T.Own []) [] [] ] (TTRet [])]
    out = concatMap (bStmts . lowerBlock) (separate testRm paramNames M.empty 0 bs)

-- | A call to a function with a signature gives it each parameter, the
-- annotated argument's value or, where the annotation lacks one, the
-- register's at the call (what the machine passes): a parameter that is a
-- part read so (the callee's r0l, the annotation giving none) holds its
-- whole's newest bits. 'separate' synced only what the annotation read, so
-- the callee was given r0l as it was before r0 was written (C28x, a call
-- through a table annotated XAR4 to a function taking AR4). Found by the
-- counterexample tests of the call semantics with a pointer to a function.
propSepMissingParam :: Property
propSepMissingParam = counterexample (intercalate "\n" (map show out)) (any setsR0l (takeWhile (not . isCall) out))
  where
    r0 = head tRegs
    bs = [Block 0 [ T.Set r0 (T.cnst 5), T.Call (T.cnst 0x940 :: T.Expr 'T.W64) T.std [] [] ] (TTRet [])]
    out = concatMap (bStmts . lowerBlock) (separateSigs testRm [(0x940, [regU r0l])] paramNames 0 bs)
    setsR0l s' = case s' of { Set "r0l" _ -> True; _ -> False }

setsR0 :: Stmt -> Bool
setsR0 s = case s of { Set "r0" _ -> True; _ -> False }

isCall :: Stmt -> Bool
isCall s = case s of { Call {} -> True; _ -> False }

-- | A flag set in one block, changed by a call in the next, which does not
-- otherwise look at it (a loop head: it starts from no bindings), read in
-- the third: the third must not read the copy made at the end of the first.
propCallFlagLater :: Property
propCallFlagLater = counterexample (intercalate "\n" (map show out)) (not (any readsOld third))
  where
    rm = testRm { rmCallerSave = concatMap withParts regNames ++ ["cc.e"]
                , rmRegs = T.regFile (T.SomeReg e : [ T.SomeReg (T.Reg n T.SW64) | n <- regNames ] ++ concatMap snd tViews) }
    (r0, r1, r2, e) = case (tRegs, tFlags) of { (a : b : c : _, f : _) -> (a, b, c, f); _ -> error "tRegs" }
    bs = [ Block 0 [T.Set e (T.Rel T.ULt (T.RegE r0) (T.RegE r1))] (TTFall 0x10)
         , Block 0x10 [T.Call (T.cnst 0x900 :: T.Expr 'T.W64) T.std [] []] (TTFall 0x20)
         , Block 0x20 [T.Set r2 (T.ZExt (T.RegE e))] (TTIf (T.Rel T.Eq (T.RegE r0) (T.RegE r1)) 0x10 0x30)
         , Block 0x30 [] (TTRet []) ]
    outBs = map lowerBlock (propagateAll rm 0 (modeDataflow rm 0 bs) bs)
    out = concatMap bStmts outBs
    third = concatMap bStmts (filter ((== 0x20) . bStart) outBs)
    -- the variable the first block's copy is in, unless written after the call
    written = [ () | b <- outBs, bStart b == 0x10, Set "cc_e_" _ <- bStmts b ]
    readsOld s = null written && case s of { Set "r2" x -> "cc_e_" `isInfixOf` show x && not ("cc_e__ret" `isInfixOf` show x); _ -> False }

-- | Programs of flags that read each other while what they read changes:
-- copies in a circle, values saved, and saved again (where a flag copied
-- or saved can be left reading a variable written after).
genFlagProg :: Gen TProg
genFlagProg = do
  n <- choose (1, 3)
  TProg <$> mapM (\i -> if i + 1 < n then blk i else lastBlk i) [0 .. n - 1]
  where
    blk i = do
      ss <- choose (2, 10) >>= \k -> vectorOf k stmt
      Block (addr i) ss <$> term i
    lastBlk i = do
      ss <- choose (2, 10) >>= \k -> vectorOf k stmt
      pure (Block (addr i) ss tRet)
    term i = frequency [ (1, pure tRet), (2, pure (TTFall (addr (i + 1)))), (2, TTIf <$> (T.RegE <$> elements tFlags) <*> pure (addr (i + 1)) <*> pure (addr (i + 1))) ]
    stmt = frequency
      [ (3, T.Set <$> elements tFlags <*> genTRel)
      , (4, T.Set <$> elements tFlags <*> (T.RegE <$> elements tFlags))
      , (3, T.Set <$> elements tFlags <*> (T.Not . T.RegE <$> elements tFlags))
      , (2, (\f c t e -> T.Set f (T.Sel (T.RegE c) (T.RegE t) (T.RegE e)))
              <$> elements tFlags <*> elements tFlags <*> elements tFlags <*> elements tFlags)
      , (2, (\f o a b -> T.Set f (T.Logic o (T.RegE a) (T.RegE b))) <$> elements tFlags <*> elements [T.LAnd, T.LOr] <*> elements tFlags <*> elements tFlags)
      , (3, T.Set <$> elements tRegs <*> genTSmall T.SW64)
      , (1, (\r f -> T.Set r (T.ZExt (T.RegE f))) <$> elements tRegs <*> elements tFlags) ]

propModes :: Property
propModes = conjoin
  [ counterexample name (values ss === want)
  | (name, ss, want) <-
      [ ("entry", [use], [Const 5])
      , ("after a call", [T.Set mode (T.cnst 7), use, T.Call (T.cnst 0x900 :: T.Expr 'T.W64) T.std [] [], use], [Const 7, Const 5])
      , ("after a helper with its own convention", [T.Set mode (T.cnst 7), T.Call (T.cnst 0x900 :: T.Expr 'T.W64) (T.Own []) [] [], use], [Const 5])
        -- a call that keeps the mode (the C28x's TRAP: the handler returns
        -- with the caller's modes) leaves it as the caller set it
      , ("after a call that keeps it", [T.Set mode (T.cnst 7), T.Call (T.cnst 0x900 :: T.Expr 'T.W64) (T.Own [T.SomeReg mode]) [] [], use], [Const 7]) ] ]
  where
    rm = testRm { rmModes = ["r2"], rmModesAtCalls = [("r2", 5)] }
    (r0, mode) = case tRegs of { a : _ : c : _ -> (a, c); _ -> error "tRegs" }
    use = T.Set r0 (T.RegE mode)
    values ss = let bs = [Block 0 ss (TTRet [])]
                in [ e | b <- propagateAll rm 0 (modeDataflow rm 0 bs) bs, Set "r0" e <- bStmts (lowerBlock b) ]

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

propSize :: TProg -> Property
propSize (TProg bs) = sizeBound (map lowerBlock bs) (propagate bs)

-- | An unrolled CRC: each step reads the previous value twice, so
-- substituting every step into the next doubles the expression.
propChain :: Property
propChain = forAll (choose (1, 40)) $ \n ->
  -- (through fresh registers: a value mentioning its own register is
  -- never substituted, so r0 = f(r0) alone would not grow)
  let regs = cycle (drop 1 tRegs)
      step src dst = T.Set dst (T.Bin T.Xor (T.Shift T.Shl (T.RegE src) (T.cnst 1 :: T.Expr 'T.W8))
                                            (T.Bin T.And (T.RegE src) (T.cnst 0x80)))
      chain = take n (zipWith step (head tRegs : regs) regs)
      final = regs !! (n - 1)
      bs = [Block 0 chain (TTRet [T.Arg (head tRegs) (T.RegE final)])]
  in sizeBound (map lowerBlock bs) (propagate bs)

-- | What a run shows the outside: return values, calls, final memory.
data Obs = Obs [Integer] [Event] [(Integer, Integer)] | Undef String | Fuel
  deriving (Eq, Show)

observe :: Outcome -> Obs
observe o = case o of
  Done st evs vs -> Obs vs evs (M.toList (stMem st))
  Undefined why  -> Undef why
  OutOfFuel      -> Fuel

-- | A typed program, and its lowered form as the reference.
propPasses :: TProg -> RState -> Property
propPasses (TProg tbs) rs =
  let bs = map (lowerBlock . onWholes) tbs
      st = toSt rs
      ref = observe (runBlocks testCfg 200 0 bs st)
      (blockStages, cStages, _) = stages tbs
      check name got = counterexample (name ++ " changed the result:\n  before: " ++ show ref ++ "\n  after:  " ++ show got
                                       ++ "\n" ++ dump name) (got == ref)
      prev name = last (bs : [ b | ((_, b), (n', _)) <- zip blockStages (drop 1 blockStages), n' == name ])
      dump name = case lookup name blockStages of
        Just b  -> "input:\n" ++ intercalate "\n" (map show (prev name))
                   ++ "\noutput:\n" ++ intercalate "\n" (map show b)
        Nothing -> "input:\n" ++ intercalate "\n" (map show (snd (last blockStages)))
                   ++ "\noutput:\n" ++ maybe "" (intercalate "\n" . map show) (lookup name cStages)
      closedG name b = counterexample (name ++ ": " ++ either id (const "") (checkFunction b)) (checkFunction b == Right ())
  in case ref of
       Obs{} -> conjoin ( [ closedG n b | (n, b) <- ("input", bs) : blockStages ]
                       ++ [ check n (observe (runBlocks testCfg { cfgClobber = const [] } 4000 0 (map junkAfterCalls b)
                                                    (if n `elem` overlapping then st else apartSt st))) | (n, b) <- blockStages ]
                       ++ [ check n (observe (runC testCfg 40000 c (apartSt st))) | (n, c) <- cStages ] )
       _ -> property Discard

-- | The structurer's tree, after the readability rewrites, is checked to
-- be the blocks' code (Checked.hs, formal/Anamorph/C/Check.agda), as is
-- the plain form printed where it is not, and a tree with a statement
-- changed is not.
propChecked :: TProg -> Property
propChecked (TProg tbs) =
  let (_, cStages, split) = stages tbs
      tree = maybe [] id (lookup "sugar" cStages)
      shown = intercalate "\n" (map show split) ++ "\n" ++ intercalate "\n" (map show tree)
  in counterexample shown (checked 0 split tree)
     .&&. counterexample ("the plain form:\n" ++ intercalate "\n" (map show (plainC split))) (checked 0 split (plainC split))
     .&&. maybe (property True) (\t -> counterexample ("changed:\n" ++ intercalate "\n" (map show t)) (not (checked 0 split t))) (changeOne tree)

-- | The first assignment of the tree (in order), its value changed.
changeOne :: [C] -> Maybe [C]
changeOne [] = Nothing
changeOne (c : cs) = maybe ((c :) <$> changeOne cs) (\c' -> Just (c' : cs)) (inC c)
  where
    inC x = case x of
      CStmt (T.Set r e) -> Just (CStmt (T.Set r (T.Bin T.Xor e (T.RegE r))))
      CIf e a b         -> maybe ((\b' -> CIf e a b') <$> changeOne b) (\a' -> Just (CIf e a' b)) (changeOne a)
      CLoop k b         -> CLoop k <$> changeOne b
      CSwitchS e arms   -> CSwitchS e <$> inArms arms
      _                 -> Nothing
    inArms [] = Nothing
    inArms ((ls, b) : arms) = maybe (((ls, b) :) <$> inArms arms) (\b' -> Just ((ls, b') : arms)) (changeOne b)

-- ---------------------------------------------------------------------------
-- framePass (before its step 3 is proved): random code
-- with a frame whose address never escapes, its slots read and written at
-- widths that overlap, run before and after; the frame's memory is not
-- seen (the slots become variables), all else is
-- ---------------------------------------------------------------------------

newtype FProg = FProg [TBlock]
instance Show FProg where
  show (FProg bs) = intercalate "\n" (map show bs)
instance Arbitrary FProg where
  arbitrary = do
    n <- choose (1, 6)
    body <- mapM (genFBlock n) [0 .. n - 1]
    -- the frame filled first, so no slot is read before it is written
    fill <- vectorOf 4 (elements tRegs)
    saving <- choose (False, True)
    -- and r3, which calls keep, saved past it and put back at each return
    let pro = Block fEntry ([T.Set fSp (T.Bin T.Sub (T.RegE fSp) (T.cnst (fSize + 8)))]
                            ++ [ T.Store (fSlot (8 * k)) (T.RegE r) | (k, r) <- zip [0 ..] fill ]
                            ++ [ T.Store (fSlot fSize) (T.RegE (tRegs !! 3)) | saving ]) (TTFall (addr 0))
        epi b = case bTerm b of
          TTRet _ -> b { bStmts = bStmts b ++ [ T.Set (tRegs !! 3) (T.MemE (fSlot fSize)) | saving ]
                                           ++ [ T.Set fSp (T.Bin T.Add (T.RegE fSp) (T.cnst (fSize + 8))) ] }
          _ -> b
    pure (FProg (pro : map epi body))
  shrink (FProg bs) =
    [ FProg [ if bStart b == bStart x then x { bStmts = ss } else b | b <- bs ]
    | x <- drop 1 bs, ss <- shrinkList (const []) (bStmts x) ]

fSp :: T.Reg 'T.W64
fSp = T.Reg "sp" T.SW64

fEntry :: Word64
fEntry = 0xF000

fSize :: Integer
fSize = 32

fSlot :: Integer -> T.Expr 'T.W64
fSlot c = T.Bin T.Add (T.RegE fSp) (T.cnst c)

genFBlock :: Int -> Int -> Gen TBlock
genFBlock n i = do
  Block a ss t <- genTBlock n i
  extra <- choose (1, 4) >>= \k -> vectorOf k genFStmt
  mixed <- shuffleIn ss extra
  -- sometimes a push and a pop around it all (the frame's other slots
  -- then 16 further from the stack pointer)
  pushed <- frequency [(3, pure Nothing), (1, Just <$> ((,) <$> elements tRegs <*> elements tRegs))]
  pure $ case pushed of
    Nothing -> Block a mixed t
    Just (r, r') ->
      Block a ([T.Set fSp (T.Bin T.Sub (T.RegE fSp) (T.cnst 16)), T.Store (fSlot 0) (T.RegE r)]
               ++ map (T.mapStmtExprs deeper) mixed
               ++ [T.Set r' (T.MemE (fSlot 0)), T.Set fSp (T.Bin T.Add (T.RegE fSp) (T.cnst 16))]) t
  where
    shuffleIn xs [] = pure xs
    shuffleIn [] ys = pure ys
    shuffleIn (x : xs) (y : ys) = do
      b <- choose (False, True)
      if b then (x :) <$> shuffleIn xs (y : ys) else (y :) <$> shuffleIn (x : xs) ys

-- | A slot's address with the stack pointer 16 lower.
deeper :: T.Expr w -> T.Expr w
deeper = T.mapExpr (\e -> case e of
  T.Bin T.Add (T.RegE r) (T.Const c) | T.regName r == "sp" -> T.Bin T.Add (T.RegE r) (T.Const (c + 16))
  _ -> e)

-- | A slot written or read, at a width and an offset that fits the frame
-- (aligned or not; now and then in the save's slot).
genFStmt :: Gen T.Stmt
genFStmt = do
  w <- elements [1, 2, 4, 8 :: Integer]
  -- (now and then above sp0, in the caller's stack arguments: step 3c)
  c <- frequency [(6, (* w) <$> choose (0, fSize `div` w - 1)), (2, choose (0, fSize - w)), (1, choose (0, fSize + 8 - w))
                 , (1, (\k -> fSize + 8 + w * k) <$> choose (0, 16 `div` w - 1))]
  r <- elements tRegs
  let at = fSlot c
  elements $ case w of
    1 -> [T.Store at (T.resize T.SW8 (T.RegE r)), T.Set r (T.ZExt (T.MemE at :: T.Expr 'T.W8))]
    2 -> [T.Store at (T.resize T.SW16 (T.RegE r)), T.Set r (T.ZExt (T.MemE at :: T.Expr 'T.W16))]
    4 -> [T.Store at (T.resize T.SW32 (T.RegE r)), T.Set r (T.ZExt (T.MemE at :: T.Expr 'T.W32))]
    -- (and a store through a pointer the slot holds: its address read
    -- from the slot, which after framePass is the slot's variable)
    _ -> [T.Store at (T.RegE r), T.Set r (T.MemE at), T.Store (T.MemE at :: T.Expr 'T.W64) (T.RegE r)]

fRm :: RegModel
fRm = testRm { rmSP = Just "sp", rmCallerSave = concatMap withParts (take 3 regNames), rmViews = views ([ (w, map T.someName ps) | (w, ps) <- tViews ] ++ [("sp", [])])
             , rmRegs = T.regFile ([ T.SomeReg (T.Reg n T.SW64) | n <- "sp" : regNames ] ++ concatMap snd tViews) }

-- | Step 3c: a call whose callee reads a slot is given it, by the Agda's
-- rewrite (the frame never escapes), as the variable the slot is now.
propFrameStkArg :: Property
propFrameStkArg =
  let r n = T.Reg n T.SW64
      b0 = Block fEntry [ T.Set fSp (T.Bin T.Sub (T.RegE fSp) (T.cnst 0x20)), T.Store (fSlot 0) (T.RegE (r "r3"))
                        , T.Call (T.cnst 0x5000 :: T.Expr 'T.W64) T.std [] []
                        , T.Set fSp (T.Bin T.Add (T.RegE fSp) (T.cnst 0x20)) ] (TTRet [])
      onStk t = case t of { T.SomeExpr (T.Const _) -> OnStack [(0, 64)] []; _ -> OnStack [] [] }
      fr = framePass fRm 8 onStk [] fEntry [b0]
      -- (and its depth, `@sp`, step 1's: the semantics reads it)
      calls = [ args | b <- frBlocks fr, T.Call _ _ args _ <- bStmts b ]
      want = [[ T.Arg (T.Reg "@sp" T.SW64) (T.cnst (2 ^ (64 :: Int) - 0x20)), T.Arg (r "stk.0") (T.RegE (r "local_20")) ]]
  in counterexample (show (frNote fr) ++ "\n" ++ intercalate "\n" (map show (frBlocks fr)))
       (frNote fr == Nothing && map (map show) calls == map (map show) want
        && M.lookup "local_20" (frLocals fr) == Just 64)

-- | Step 3's link, 3: a callee may write the slot it is given (a stack
-- parameter assigned to), so after the call the caller's variable for that
-- slot is stale: a read of the slot then is not of the variable (the
-- function's frame is kept as memory). A store of the whole slot before
-- the read makes the variable right again.
propFrameDeadSlot :: Property
propFrameDeadSlot =
  let r n = T.Reg n T.SW64
      mk after = [ Block fEntry ([ T.Set fSp (T.Bin T.Sub (T.RegE fSp) (T.cnst 0x20)), T.Store (fSlot 0) (T.RegE (r "r3"))
                                 , T.Call (T.cnst 0x5000 :: T.Expr 'T.W64) T.std [] [] ]
                                 ++ after ++ [ T.Set fSp (T.Bin T.Add (T.RegE fSp) (T.cnst 0x20)) ]) (TTRet [T.Arg (r "r0") (T.RegE (r "r0"))]) ]
      onStk t = case t of { T.SomeExpr (T.Const _) -> OnStack [(0, 64)] []; _ -> OnStack [] [] }
      frame after = framePass fRm 8 onStk [] fEntry (mk after)
      afterCall fr = concat [ dropWhile (not . isCall) (bStmts b) | b <- frBlocks fr ]
      isCall st = case st of { T.Call{} -> True; _ -> False }
      readsVar fr = any (\st -> case st of { T.Set _ e -> "local_20" `isInfixOf` show e; _ -> False }) (afterCall fr)
      stale = frame [ T.Set (r "r0") (T.MemE (fSlot 0)) ]
      fresh = frame [ T.Store (fSlot 0) (T.RegE (r "r5")), T.Set (r "r0") (T.MemE (fSlot 0)) ]
  in counterexample (intercalate "\n" (map show (frBlocks stale)) ++ "\n--\n" ++ intercalate "\n" (map show (frBlocks fresh)))
       (not (readsVar stale) && readsVar fresh)

-- | Step 3c: a result a callee leaves in its caller's slot is the call's
-- result, set to the slot's variable; one this function leaves is a
-- return's value, the slot's variable (an incoming slot's named as a call names it).
propFrameGot :: Property
propFrameGot =
  let r n = T.Reg n T.SW64
      b0 = Block fEntry [ T.Set fSp (T.Bin T.Sub (T.RegE fSp) (T.cnst 0x20))
                        , T.Call (T.cnst 0x5000 :: T.Expr 'T.W64) T.std [] []
                        , T.Set (r "r3") (T.MemE (fSlot 0)), T.Store (fSlot 0x28) (T.RegE (r "r3"))
                        , T.Set fSp (T.Bin T.Add (T.RegE fSp) (T.cnst 0x20)) ] (TTRet [])
      onStk t = case t of { T.SomeExpr (T.Const _) -> OnStack [] [(0, 64)]; _ -> OnStack [] [] }
      fr = framePass fRm 8 onStk [(8, 64)] fEntry [b0]
      shown = map show (frBlocks fr)
  in counterexample (show (frNote fr) ++ "\n" ++ intercalate "\n" shown)
       (frNote fr == Nothing && M.member "local_20" (frLocals fr)
        && any (\b -> [ map show res | T.Call _ _ _ res <- bStmts b ] == [[show (T.Res (r "stk.0") (r "local_20"))]]) (frBlocks fr)
        && any (\b -> case bTerm b of { TTRet as -> map show as == [show (T.Arg (r "stk.8") (T.RegE (r "stk.8")))]; _ -> False }) (frBlocks fr))

propFrame :: FProg -> RState -> Property
propFrame (FProg tbs) rs =
  let fr  = framePass fRm 8 (const (OnStack [] [])) [] fEntry tbs
      out = frBlocks fr
      st0 = toSt rs
      spV = 0x100000
      -- (a slot's variable starts as the bytes there, as the slot did, read
      -- before written or not; a stack argument read is a parameter after,
      -- the bytes the caller left there)
      bytesAt c n = sum [ stMemInit st0 (spV + c + i) `mod` 256 * 256 ^ i | i <- [0 .. toInteger n `div` 8 - 1] ]
      initial = M.fromList ([ (nm, bytesAt c n) | (nm, c) <- M.toList (frSlots fr), Just n <- [M.lookup nm (frLocals fr)] ]
                            ++ [ (stackArg (slotName fRm c), bytesAt c n) | (c, n) <- frIncoming fr ])
      st  = st0 { stRegInit = \r -> if r == "sp" || r == "sp0" then spV else M.findWithDefault (stRegInit st0 r) r initial }
      -- (the lowered IR wraps a value at its register's width: a slot's
      -- variable has its own)
      widths = M.fromList [ (T.regName r, T.bitsW (T.regW r)) | b <- out, T.Set r _ <- bStmts b ]
      cfg = testCfg { cfgBits = \r -> M.findWithDefault (cfgBits testCfg r) r widths }
      -- (after it, what a call destroys holds junk, read or not, as in
      -- 'propPasses': a part's write merges into its destroyed whole)
      run c bs = case runBlocks c 400 fEntry bs st of
        Done st' evs vs -> Obs vs evs [ m | m@(a, _) <- M.toList (stMem st'), a < spV - fSize - 128 || a >= spV + 64 ]
        o -> observe o
      ref = run cfg (map (lowered . onWholes) tbs)
      after = run cfg { cfgClobber = const [] } (map (junkAfterCalls . lowered . onWholes) out)
  in case ref of
       Obs{} -> label (maybe (if not (null (frSaved fr)) then "slots variables, a save hidden"
                              else if all (\b -> null [ () | T.Set r (T.Bin T.Or _ _) <- bStmts b, take 6 (T.regName r) == "local_" ]) out
                                   then "slots variables, no merge" else "slots variables, merged (the Agda's)") (const "frame left as memory") (frNote fr))
              $ counterexample (maybe "" ("frame: " ++) (frNote fr) ++ "\noutput:\n" ++ intercalate "\n" (map show out)
                                ++ "\nbefore: " ++ show ref ++ "\nafter:  " ++ show after) (after == ref)
       _ -> property Discard

-- ---------------------------------------------------------------------------
-- Typed programs: the shapes of 'Prog', built in the typed IR (so a value
-- has its width, and narrow writes are zero-extensions and merges)
-- ---------------------------------------------------------------------------

newtype TProg = TProg [TBlock]
instance Show TProg where
  show (TProg bs) = intercalate "\n" (map show bs)
instance Arbitrary TProg where
  arbitrary = do
    n <- choose (1, 7)
    TProg <$> mapM (genTBlock n) [0 .. n - 1]
  shrink (TProg bs) =
    [ TProg [ if bStart b == bStart x then x { bStmts = ss } else b | b <- bs ]
    | x <- bs, ss <- shrinkList (const []) (bStmts x) ]

tRegs :: [T.Reg 'T.W64]
tRegs = map (\n -> T.Reg n T.SW64) regNames

tFlags :: [T.Reg 'T.W1]
tFlags = map (\n -> T.Reg n T.SW1) flagNames

tRet :: TTerm
tRet = TTRet [T.Arg r0 (T.RegE r0)] where r0 = head tRegs

genTBlock :: Int -> Int -> Gen TBlock
genTBlock n i = do
  ss <- choose (0, 4) >>= \k -> vectorOf k genTStmt
  t <- frequency $
    [ (2, pure tRet)
    , (3, TTGoto . addr <$> choose (0, n - 1))
    , (1, TTIf <$> genTCond <*> (addr <$> choose (0, n - 1)) <*> (addr <$> choose (0, n - 1))) ]
    ++ [ (6, TTIf <$> genTCond <*> (addr <$> choose (0, n - 1)) <*> pure (addr (i + 1))) | i + 1 < n ]
    ++ [ (3, pure (TTFall (addr (i + 1)))) | i + 1 < n ]
    ++ [ (1, genSwitch) ]
  pure (Block (addr i) ss t)
  where
    genSwitch = do
      r <- elements tRegs
      k <- elements [2, 4]
      ts <- vectorOf k (addr <$> choose (0, n - 1))
      pure (TTSwitch (T.Bin T.And (T.RegE r) (T.cnst (toInteger (k - 1 :: Int)))) (tableCases ts))

genTStmt :: Gen T.Stmt
genTStmt = frequency
  [ (6, T.Set <$> elements tRegs <*> genTSmall T.SW64)
  , (3, T.Set <$> elements tFlags <*> genTRel)
    -- flags from flags, as under an IT condition
  , (2, T.Set <$> elements tFlags <*> oneof
          [ T.RegE <$> elements tFlags, T.Not . T.RegE <$> elements tFlags
          , (\c t e -> T.Sel (T.RegE c) t (T.RegE e)) <$> elements tFlags <*> genTRel <*> elements tFlags ])
  , (6, T.Set <$> elements tParts <*> genTSmall T.SW32)
    -- x86-style writes: a 32-bit result zero-extends, an 8-bit one merges
  , (2, (\r e -> T.Set r (T.ZExt e)) <$> elements tRegs <*> genTSmall T.SW32)
  , (2, (\r e -> T.Set r (T.Bin T.Or (T.Bin T.And (T.RegE r) (T.cnst 0xFFFFFFFFFFFFFF00)) (T.ZExt e)))
          <$> elements tRegs <*> oneof [genTSmall T.SW8, T.ZExt . T.RegE <$> elements tFlags])
  , (2, (\r f a -> T.Set r (T.Sel (T.RegE f) a (T.RegE r))) <$> elements tRegs <*> elements tFlags <*> genTSmall T.SW64)
  , (1, (\a e -> T.Store (T.cnst a :: T.Expr 'T.W64) e) <$> choose (0, 16) <*> genTSmall T.SW8)
  , (1, (\a e -> T.Store (T.cnst a :: T.Expr 'T.W64) e) <$> choose (0, 16) <*> genTSmall T.SW32)
  , (1, (\a e -> T.Store (T.cnst a :: T.Expr 'T.W64) e) <$> choose (0, 16) <*> genTSmall T.SW64)
    -- 0x940 changes only r0 (the result) and r1, as a lifted function's
    -- summary says (the call keeps r2 and r3, as 'annotateCalls' writes)
  , (1, (\t a -> T.Call (T.cnst t :: T.Expr 'T.W64) (keeps t) [T.Arg (head tRegs) (T.RegE a)] [])
          <$> elements [0x900, 0x940] <*> elements tRegs)
    -- a helper with its own convention (C28x FFC): it keeps r2 and may
    -- change any other register
  , (1, pure (T.Call (T.cnst 0x980 :: T.Expr 'T.W64) (T.Own [T.SomeReg (tRegs !! 2)]) [] [])) ]
  where
    keeps t = if t == (0x940 :: Integer) then T.Std (map T.SomeReg (drop 2 tRegs)) else T.std

-- | A small value at a width: a register (narrowed), a constant, a load,
-- or one operation on two of the first two.
genTSmall :: T.SW w -> Gen (T.Expr w)
genTSmall w = T.withKnown w $ frequency
  [ (3, T.resize w . T.RegE <$> elements tRegs)
  , (3, T.resize w . T.RegE <$> elements tParts)
  , (2, T.cnst <$> genConst)
  , (4, T.Bin <$> elements [T.Add, T.Sub, T.And, T.Or, T.Xor, T.Mul] <*> atom <*> atom)
  , (1, (\a k -> T.Shift T.Shr a (T.cnst k :: T.Expr 'T.W8)) <$> atom <*> choose (0, 40))
  , (1, (\a -> T.MemE (T.cnst a :: T.Expr 'T.W64)) <$> choose (0, 16)) ]
  where atom = T.withKnown w $ oneof [T.resize w . T.RegE <$> elements tRegs, T.resize w . T.RegE <$> elements tParts, T.cnst <$> choose (0, 40)]

genTRel :: Gen (T.Expr 'T.W1)
genTRel = oneof
  [ T.Rel <$> elements rels <*> genTSmall T.SW64 <*> genTSmall T.SW64
  , T.Rel <$> elements rels <*> genTSmall T.SW32 <*> genTSmall T.SW32
  , T.Rel <$> elements rels <*> genTSmall T.SW8 <*> genTSmall T.SW8 ]
  where rels = [T.Eq, T.Ne, T.Lt, T.Ge, T.ULt, T.UGe, T.Gt, T.Le, T.UGt, T.ULe]

genTCond :: Gen (T.Expr 'T.W1)
genTCond = frequency
  [ (5, genTRel)
  , (4, T.RegE <$> elements tFlags)
  , (2, T.Not . T.RegE <$> elements tFlags)
  , (1, T.bit0 . T.RegE <$> elements tRegs) ]
