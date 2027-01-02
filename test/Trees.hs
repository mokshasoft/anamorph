-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds #-}
-- | The readability rewrites ('sugar') on random structured code: loops,
-- switches and ifs in each other, with breaks and with jumps between any
-- two places. Random control-flow graphs seldom have these shapes.
module Trees
  ( treeTests
  ) where

import           Control.Monad.State.Strict (StateT, evalStateT, get, lift, put)
import           Data.Word (Word64)
import           Disasm.Decompile.CFG (Label(Default, Is))
import           Disasm.Decompile.Cond (Cond(Test))
import           Disasm.Decompile.RunC (runC)
import           Disasm.Decompile.Structure
  ( C(CBreak, CContinue, CGoto, CIf, CIfBreak, CIfGoto, CLabel, CLoop, CRet, CStmt, CSwitchS)
  , LoopKind(DoWhile, Forever, While)
  , sugar
  )
import           Disasm.IR.Eval
  ( Cfg(Cfg, cfgBits, cfgClobber, cfgResults)
  , Outcome(Done, OutOfFuel, Undefined)
  , initSt
  )
import           Disasm.IR.Typed
  ( Arg(Arg)
  , BinOp(Add, And, Mul)
  , Expr(Bin, RegE, Rel, Shift)
  , Reg(regName)
  , RelOp(Ne)
  , ShOp(Shr)
  , SomeExpr(SomeExpr)
  , Stmt(Set)
  , W(W1, W64)
  , cnst
  , reg
  )
import           Test.Tasty (TestTree, adjustOption)
import           Test.Tasty.QuickCheck
  ( Arbitrary(arbitrary)
  , Discard(Discard)
  , Gen
  , Property
  , QuickCheckTests(QuickCheckTests)
  , Testable(property)
  , chooseInt
  , chooseInteger
  , counterexample
  , elements
  , frequency
  , testProperty
  )

-- | The path taken (a hash of the steps), how many steps, and the random
-- bits that decide the conditions, one per step.
path, steps, coins :: Reg 'W64
path = reg "path"
steps = reg "steps"
coins = reg "coins"

-- | A step: makes the path visible and turns to the next coin.
step :: Integer -> [C]
step i = [ CStmt (Set path (Bin Add (Bin Mul (RegE path) (cnst 31)) (cnst i)))
         , CStmt (Set steps (Bin Add (RegE steps) (cnst 1))) ]

coin :: Integer -> Expr 'W64
coin m = Bin And (Shift Shr (RegE coins) (RegE steps)) (cnst m)

flipped :: Expr 'W1
flipped = Rel Ne (coin 1) (cnst 0)

newtype Tree = Tree [C]

instance Show Tree where
  show (Tree cs) = unlines (concatMap (drawn 0) cs)

-- | The shape only: a step is its number, every condition is a coin.
drawn :: Int -> C -> [String]
drawn i c = case c of
  CStmt (Set r e) | regName r == "path" -> [pad (show e)]
  CStmt _         -> []
  CIf _ a b       -> pad "if {" : body a ++ [ pad "} else {" | not (null b) ] ++ body b ++ [pad "}"]
  CLoop k b       -> pad (case k of { Forever -> "forever {"; DoWhile _ -> "do-while {"; _ -> "while {" }) : body b ++ [pad "}"]
  CSwitchS _ arms -> pad "switch {" : concat [ pad ("case " ++ show ls) : body b | (ls, b) <- arms ] ++ [pad "}"]
  _               -> [pad (show c)]
  where
    pad s = replicate (2 * i) ' ' ++ s
    body = concatMap (drawn (i + 1))

instance Arbitrary Tree where
  arbitrary = do
    n <- chooseInt (2, 5)
    (cs, labels) <- evalStateT ((,) <$> block n 3 (False, False) <*> get) 1
    Tree . (++ [CRet result]) <$> mapM (aim labels) cs
    where
      -- jumps get their targets once all labels are known (but those that
      -- have one)
      aim labels c = case c of
        CGoto 0     -> CGoto <$> target labels
        CIfGoto e 0 -> CIfGoto e <$> target labels
        CIf e a b   -> CIf e <$> mapM (aim labels) a <*> mapM (aim labels) b
        CLoop k b   -> CLoop k <$> mapM (aim labels) b
        CSwitchS e arms -> CSwitchS e <$> mapM (\(ls, b) -> (,) ls <$> mapM (aim labels) b) arms
        _           -> pure c
      target :: Word64 -> Gen Word64
      target labels = fromIntegral <$> chooseInt (0, fromIntegral labels - 1)

result :: [Arg]
result = [Arg path (RegE path)]

-- | Statements, each with a label of its own after it (0 is the label that
-- starts the program). The flags: a break, a continue may stand here.
block :: Int -> Int -> (Bool, Bool) -> StateT Word64 Gen [C]
block n depth (inLoop, inContinue) = do
  l0 <- get
  let start = [ CLabel 0 | l0 == 1, depth == 3 ]
  (start ++) . concat <$> mapM (const one) [1 .. n]
  where
    one = do
      i <- lift (chooseInteger (1, 30))
      body <- pick
      l <- get
      put (l + 1)
      pure (step i ++ body ++ [CLabel l])
    pick = do
      k <- lift (frequency ([ (2, pure 0), (4, pure 1), (3, pure (2 :: Int)), (1, pure 9), (1, pure 13) ]
                            ++ [ (3, pure j) | depth > 0, j <- [3, 4, 5, 6, 11, 12] ]
                            ++ [ (3, pure j) | inLoop, j <- [7, 8] ] ++ [ (3, pure 10) | inContinue ]))
      case k of
        0 -> pure []
        1 -> pure [CGoto 0]
        2 -> pure [CIfGoto (Test flipped) 0]
        3 -> (\a -> [CIf (Test flipped) a []]) <$> inner here
        4 -> (\a b -> [CIf (Test flipped) a b]) <$> inner here <*> inner here
        5 -> do
          kind <- lift (frequency [(2, pure Forever), (1, pure (DoWhile (Test flipped))), (1, pure (While (Test flipped)))])
          b <- inner (True, True)
          pure [CLoop kind b]
        6 -> do
          arms <- mapM (const (inner (True, inContinue))) [1 .. 3 :: Int]
          labels <- lift (elements [[[Is 0, Is 3], [Is 1], [Is 2]], [[Is 0], [Default], [Is 2]], [[Is 1, Default], [Is 3], [Is 0]]])
          pure [CSwitchS (SomeExpr (coin 3)) (zip labels arms)]
        -- tests that jump to the else, or away, after a statement
        11 -> do
          l <- get
          put (l + 1)
          tests <- mapM (const (early l)) [1 .. 2 :: Int]
          (\a b -> [CIf (Test flipped) (concat tests ++ a) (CLabel l : b)]) <$> inner here <*> inner here
        12 -> (\t -> [CIf (Test flipped) t []]) <$> early 0
        7 -> pure [CBreak]
        8 -> pure [CIfBreak (Test flipped)]
        10 -> pure [CContinue]
        -- what is returned is set just before
        13 -> pure (take 1 (step 31) ++ [CRet result])
        _ -> pure [CRet result]
    here = (inLoop, inContinue)
    early l = do
      some <- lift (elements [[], take 1 (step 1), drop 1 (step 1)])
      pure (some ++ [CIfGoto (Test flipped) l])
    inner b = do
      m <- lift (chooseInt (1, 2))
      block m (depth - 1) b

newtype Coins = Coins Integer
  deriving Show

instance Arbitrary Coins where
  arbitrary = Coins <$> chooseInteger (0, 2 ^ (64 :: Int) - 1)

propSugar :: Tree -> Coins -> Property
propSugar t@(Tree cs) (Coins w) = case run 600 cs of
  Right before -> counterexample (show t ++ "becomes\n" ++ show (Tree (sugar (const False) cs)))
                    (counterexample ("before " ++ show before ++ ", after " ++ show (run 6000 (sugar (const False) cs)))
                      (run 6000 (sugar (const False) cs) == Right before))
  Left _ -> property Discard
  where
    run fuel c = case runC cfg fuel c (initSt (\r -> if r == "coins" then w else 0) (const 0)) of
      Done _ _ vs   -> Right vs
      Undefined why -> Left why
      OutOfFuel     -> Left "out of fuel"
    cfg = Cfg { cfgBits = const 64, cfgResults = [("path", "path")], cfgClobber = const [] }

treeTests :: TestTree
treeTests = adjustOption (max (QuickCheckTests 5000)) $
  testProperty "structured code keeps its meaning (sugar)" propSugar
