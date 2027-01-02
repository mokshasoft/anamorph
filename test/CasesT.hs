-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds #-}
-- | Switches from comparisons ("Disasm.Decompile.Cases"): random binary
-- searches over random cases, as compilers write them (signed or unsigned,
-- through flags, copies and offsets, with jump tables in them). Every
-- value leaves where it did, and what is left is one switch.
module CasesT
  ( casesTests
  ) where

import           Control.Monad.State.Strict (State, get, put, runState)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import           Data.Word (Word64)
import           Disasm.Decompile.CFG
  ( BlockOf(Block, bTerm)
  , TBlock
  , TTerm(TTFall, TTGoto, TTIf, TTRet, TTSwitch)
  , lowerBlock
  , tableCases
  )
import           Disasm.Decompile.Cases (casesFromTests)
import           Disasm.Decompile.Flow
  ( LiveCfg(LiveCfg, lcAll, lcAtRet, lcCallRd, lcResults, lcRm, lcSigs, lcUnit)
  )
import           Disasm.IR
  ( RegModel
        ( RegModel, rmAddrBits, rmArgOrder, rmArgRegs, rmCallerSave, rmCallPush, rmCodeBits,
          rmCodePtr, rmControl, rmDeclares, rmDevice, rmFloatReg, rmHandler, rmIntBits, rmLinkReg,
          rmMemSym, rmModes, rmModesAtCalls, rmPair, rmPointerArgs, rmPtrSym, rmRareArgs,
          rmRareRets, rmRegs, rmRetRegs, rmSP, rmStackDown, rmUnlifted, rmViews, rmVirtual )
  , views
  )
import           Disasm.IR.Eval
  ( Cfg(Cfg, cfgBits, cfgClobber, cfgResults)
  , Outcome(Done, OutOfFuel, Undefined)
  , initSt
  , runBlocks
  )
import           Disasm.IR.Typed
  ( Arg(Arg)
  , BinOp(Add, And, Xor)
  , Expr(Bin, RegE, Rel, Shift, ZExt)
  , Reg(regName)
  , RelOp(Eq, Le, UGe, UGt, ULe)
  , ShOp(Shl)
  , SomeReg(SomeReg)
  , Stmt(Set)
  , W(W1, W32, W64, W8)
  , cnst
  , reg
  , regFile
  , regsOf
  , someName
  )
import           Test.Tasty (TestTree, testGroup)
import           Test.Tasty.QuickCheck
  ( Gen
  , Property
  , (===)
  , chooseInt
  , chooseInteger
  , conjoin
  , counterexample
  , elements
  , forAllShow
  , frequency
  , listOf
  , once
  , testProperty
  , vectorOf
  , within
  )

casesTests :: TestTree
casesTests = testGroup "switches from comparisons"
  [ testProperty "every value leaves where it did, from one switch" propCases
  , testProperty "a value that reads the one before twice stays small" propDoubling
  , testProperty "where check (1) fails, no step is taken" propUnchecked ]

-- | A root whose last value reads the one before it twice, forty times
-- over, tested against a constant: what each value is, in the root's
-- terms, is no search's x, and is not built (2^40 nodes).
propDoubling :: Property
propDoubling = once $ within 20000000 $
  let rs = [ reg ("v" ++ show i) :: Reg 'W32 | i <- [0 .. 40 :: Int] ]
      chain = [ Set b (Bin Xor (Shift Shl (RegE a) (cnst 1 :: Expr 'W8)) (Bin And (RegE a) (cnst 0x80))) | (a, b) <- zip rs (drop 1 rs) ]
      bs = [ Block 0 chain (TTIf (Rel Eq (RegE (last rs)) (cnst 0)) 16 32)
           , Block 16 [] (TTRet []), Block 32 [] (TTRet []) ]
  in length (casesFromTests True lcfg (retsOf bs) 0 bs) === 3

-- | A function's results: what its first return gives.
retsOf :: [TBlock] -> [String]
retsOf bs = concat (take 1 [ [ regName r | Arg r _ <- xs ] | Block _ _ (TTRet xs) <- bs ])

-- | How one step of the search is written: the kind, and an offset.
type Style = (Int, Integer)

-- | A search: its blocks, the values worth trying, and how many exits its
-- cases have (0: the values between them have several too, and one returns
-- what a test has set; it may not be worth a switch).
data Search = Search ![TBlock] ![Integer] !Int

x, y, out :: Reg 'W32
x = reg "x"
y = reg "y"
out = reg "out"

same, below :: Reg 'W1
same = reg "same"
below = reg "below"

-- | Case values with few exits among them; a dense run goes to a table.
search :: Gen Search
search = do
  signed <- elements [False, True]
  scattered <- listOf (frequency [(4, chooseInteger (0, 60)), (2, elements [0x7FFFFFFE .. 0x80000001]), (1, chooseInteger (0xFFFFFFF0, 0xFFFFFFFF))])
  dense <- (\a n -> [a .. a + n]) <$> chooseInteger (100, 120) <*> chooseInteger (3, 9)
  withDense <- elements [False, True]
  few <- vectorOf 4 (chooseInteger (200, 4000))
  let order v = if signed && v >= 0x80000000 then v - 0x100000000 else v
      keys = M.elems (M.fromList [ (order v, v) | v <- scattered ++ few ])
      nExits = 5
  exits <- M.fromList <$> mapM (\v -> (,) v <$> chooseInt (1, nExits)) (keys ++ dense)
  -- mostly one default; or values between the cases leave elsewhere
  plain <- frequency [(2, pure True), (1, pure False)]
  gaps <- if plain then pure [0] else vectorOf 7 (chooseInt (0, nExits))
  styles <- vectorOf (length keys + 1) ((,) <$> chooseInt (0, if plain then 4 else 5) <*> chooseInteger (0, 0xFFFFFFFF))
  let exitAt e = 0x1000 + 0x10 * fromIntegral (e :: Int)
      to v = exitAt (exits M.! v)
      table = if withDense then Just (dense, map to dense) else Nothing
      (start, (_, blocks)) = runState (build signed table (cycle (map exitAt gaps)) to keys styles) (0x10, [])
      leave = [ Block (exitAt e) [Set out (cnst (toInteger e))] (TTRet [Arg out (RegE (if not plain && e == 3 then y else out))]) | e <- [0 .. nExits] ]
  pure (Search (Block 0 [Set out (cnst 0)] (TTGoto start) : blocks ++ leave)
          (S.toList (S.fromList ([ (v + d) `mod` 0x100000000 | v <- keys ++ dense ++ [ u - c | (_, c) <- styles, u <- 0 : keys ], d <- [-1, 0, 1] ] ++ [0, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF])))
          (if not plain then 0 else length (S.fromList (M.elems (if withDense then exits else M.restrictKeys exits (S.fromList keys))))))

-- | Blocks for a search over sorted values: the address it starts at. Where
-- a value that is no case leaves is one of the list, by the block's number.
build :: Bool -> Maybe ([Integer], [Word64]) -> [Word64] -> (Integer -> Word64) -> [Integer] -> [Style] -> State (Word64, [TBlock]) Word64
build signed table others to = go
  where
    emit :: [Stmt] -> TTerm -> State (Word64, [TBlock]) Word64
    emit ss t = do
      (a, bs) <- get
      put (a + 0x10, bs ++ [Block a ss t])
      pure a
    plus :: Expr 'W32 -> Integer -> Expr 'W32
    plus e c = Bin Add e (cnst c)
    go [] _ = do
     (n, _) <- get
     let other = others !! (fromIntegral (n `div` 0x10) `mod` 7)
     case table of
      Nothing -> emit [] (TTGoto other)
      Just (vs, ts) -> do
        t <- emit [] (TTSwitch (RegE y) (tableCases ts))
        -- (the bounds check sets the index the table uses)
        emit [Set y (plus (RegE x) (negate (head vs)))] (TTIf (Rel UGe (RegE y) (cnst (toInteger (length vs)))) other t)
    go vs sts = do
      let i = length vs `div` 2
          v = vs !! i
          (style, c) = (sts ++ repeat (0, 0)) !! i
          le = if signed then Le else ULe
      lo <- go (take i vs) (take i sts)
      hi <- if i + 1 < length vs || i == 0 then go (drop (i + 1) vs) (drop (i + 1) sts) else emit [] (TTFall lo)
      case style of
        -- both flags at once, the second used a block later
        0 -> do
          b <- emit [] (TTIf (RegE below) lo hi)
          emit [Set same (Rel Eq (RegE x) (cnst v)), Set below (Rel le (RegE x) (cnst v))] (TTIf (RegE same) (to v) b)
        -- through a copy with an offset
        1 -> do
          b <- emit [] (TTIf (Rel le (RegE x) (cnst v)) lo hi)
          emit [Set y (plus (RegE x) c)] (TTIf (Rel Eq (RegE y) (cnst (v + c))) (to v) b)
        -- widened
        2 | not signed -> do
          b <- emit [] (TTIf (Rel UGt (ZExt (RegE x) :: Expr 'W64) (cnst v)) hi lo)
          emit [] (TTIf (Rel Eq (RegE x) (cnst v)) (to v) b)
        -- a range that may wrap round
        5 -> do
          b <- emit [] (TTIf (Rel ULe (plus (RegE x) c) (cnst v)) lo hi)
          emit [] (TTIf (Rel Eq (RegE x) (cnst v)) (to v) b)
        _ -> do
          b <- emit [] (TTIf (Rel le (RegE x) (cnst v)) lo hi)
          emit [] (TTIf (Rel Eq (plus (RegE x) c) (cnst (v + c))) (to v) b)

-- | A function whose returns are not checked to give its results (check
-- (1) fails) keeps its blocks: the theorem of a step needs it.
propUnchecked :: Property
propUnchecked = forAllShow search (\(Search bs _ _) -> unlines (map show bs)) $ \(Search bs _ _) ->
  map show (casesFromTests False lcfg (retsOf bs) 0 bs) === map show bs

propCases :: Property
propCases = forAllShow search (\(Search bs _ _) -> unlines (map show bs)) $ \(Search bs vs n) ->
  let after = casesFromTests True lcfg (retsOf bs) 0 bs
      at v b = case runBlocks cfg 400 0 (map lowerBlock b) (initSt (\r -> if r == "x" then v else 0) (const 0)) of
        Done _ _ rs   -> Right rs
        Undefined why -> Left why
        OutOfFuel     -> Left "out of fuel"
      left = length [ () | b <- after, TTIf {} <- [bTerm b] ] + length [ () | b <- after, TTSwitch _ _ <- [bTerm b] ]
  in counterexample ("becomes\n" ++ unlines (map show after)) $ conjoin $
       [ counterexample ("x = " ++ show v) (at v after === at v bs) | v <- vs ]
       ++ [ counterexample "not one switch" (left === 1) | n >= 3 ]
  where
    cfg = Cfg { cfgBits = const 32, cfgResults = [], cfgClobber = const [] }

-- | Liveness with no register model to speak of (no name overlaps another);
-- a return reads what its values read.
lcfg :: LiveCfg
lcfg = LiveCfg
  { lcRm = rmPlain, lcAll = S.empty, lcAtRet = \as -> S.fromList [ someName r | Arg _ e <- as, r <- regsOf e ], lcCallRd = const S.empty
  , lcResults = \_ _ -> [], lcUnit = 8, lcSigs = [] }

rmPlain :: RegModel
rmPlain = RegModel
  { rmViews = views []
  , rmVirtual = const False, rmUnlifted = const Nothing, rmModes = [], rmModesAtCalls = [], rmRareArgs = [], rmRareRets = [], rmPair = Nothing, rmFloatReg = const False
  , rmArgRegs = [], rmCallerSave = [], rmRetRegs = [], rmArgOrder = []
  , rmRegs = regFile [SomeReg x, SomeReg y, SomeReg out, SomeReg same, SomeReg below]
  , rmSP = Nothing, rmStackDown = True, rmLinkReg = Nothing, rmControl = const Nothing, rmDeclares = const [], rmDevice = const Nothing, rmHandler = Nothing
  , rmCodeBits = 0, rmCodePtr = const Nothing, rmCallPush = 0, rmMemSym = \_ _ -> Nothing, rmPtrSym = const Nothing
  , rmAddrBits = 32, rmIntBits = 32, rmPointerArgs = [] }
