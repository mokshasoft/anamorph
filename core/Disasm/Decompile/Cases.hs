-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE GADTs, RankNTypes, ScopedTypeVariables #-}
-- | A @switch@ from the comparisons a compiler made of it.
--
-- A switch with scattered cases becomes a binary search: @x == 35@,
-- @x <= 35@, ... down to single values, with jump tables for the dense
-- parts. Nothing here matches the shape of that search. The region is
-- every block reached from its root that only tests one value x (through
-- copies, constant offsets and extensions), and what it does is computed:
--
--  * Each test compares @x + c@ with a constant, so it can only change its
--    answer at a few values of x ('breaks'). Between two of those every
--    test of the region is constant.
--  * So the region is run once for each such interval, from its first
--    value, and that says where all the values in it leave: the exact map
--    from x to the region's exits.
--
-- It becomes one 'TTSwitch' at the root: the exit most values take is the
-- default, the others list their values.
module Disasm.Decompile.Cases
  ( casesFromTests
  , casesFromTestsBy
  , Known
  , casesLook
  , casesPick
  ) where

import qualified Anamorph.Flow.Cases as A
import qualified Anamorph.IR.Expr as UE
import qualified Anamorph.IR.Stmt as U
import           Data.List (sortOn)
import qualified Data.Map.Lazy as ML
import qualified Data.Map.Strict as M
import           Data.Maybe (listToMaybe, mapMaybe)
import qualified Data.Set as S
import           Data.Type.Equality ((:~:)(Refl), testEquality)
import           Data.Word (Word64)
import           Disasm.Decompile.Bridge (blockB, blocksFrom, blockU, casesU)
import           Disasm.Decompile.CFG
  ( BlockOf(bStart, bStmts, bTerm)
  , Cases(Cases, caseArms)
  , TBlock
  , TTerm(TTFall, TTGoto, TTIf, TTSwitch)
  , caseFor
  , caseTargets
  )
import           Disasm.Decompile.Flow (LiveCfg, liveCfgA, liveIns, predMap, pruneUnreachable)
import           Disasm.Decompile.Propagate (exprSize)
import           Disasm.IR.Eval (St(stRegs), initSt)
import           Disasm.IR.Typed
  ( BinOp(Add, Sub)
  , Expr(Bin, Const, Logic, Not, RegE, Rel, SExt, ZExt)
  , Reg(Reg, regName, regW)
  , SomeExpr(SomeExpr)
  , Stmt(Set)
  , bitsW
  , eqE
  , hasMem
  , hasUnk
  , mapExpr
  , regsOf
  , someName
  , substWith
  , widthOf
  )
import           Disasm.IR.Typed.Eval (evalT)
import           Disasm.IR.Typed.Simplify (simplifyT, toU)

-- | The registers' model, as liveness takes it; the function's entry; its
-- blocks.
--
-- What is found here is checked by Anamorph.Flow.Cases, extracted from the
-- Agda where it is proved (formal/Anamorph/Flow/Cases.agda, plan 0.16): it
-- works out the region's tests again, runs them at every value of x where
-- one may change its answer, and gives the blocks with the root's end the
-- switch, without what the region set (dse), where they agree and what the
-- region set is dead where the switch goes. Where the check fails the root
-- keeps its tests.
casesFromTests :: LiveCfg -> Word64 -> [TBlock] -> [TBlock]
casesFromTests = casesFromTestsBy (const True)

-- | The same, each step taken only where its input passes the check its
-- theorem needs (check (1): the returns give the function's results,
-- 'Anamorph.Flow.Rets').
casesFromTestsBy :: ([TBlock] -> Bool) -> LiveCfg -> Word64 -> [TBlock] -> [TBlock]
casesFromTestsBy ok cfg entry bs0 = go (map bStart bs0) bs0 (look bs0)
  where
    -- in order, so that the root of a search comes before its parts
    go [] bs _ = bs
    go (a : as) bs l@(byA, preds, live) = case switchAt live preds byA =<< M.lookup a byA of
      Just (TTSwitch x cs) | ok bs, Just us <- A.casesStep (liveCfgA cfg) (map blockU bs) (toInteger a) (toU x) (casesU cs) ->
        let bs' = pruneUnreachable entry (blocksFrom bs us) in go as bs' (look bs')
      _ -> go as bs l
    look bs = (M.fromList [ (bStart b, b) | b <- bs ], predMap bs, \t -> M.findWithDefault S.empty t (liveIns cfg bs))

-- | What the analysis knows of the blocks: each by its address, its
-- predecessors, what is live at each.
type Known = (M.Map Word64 TBlock, M.Map Word64 [Word64], Word64 -> S.Set String)

-- | It, of the blocks the proved driver gives
-- (formal/Anamorph/Flow/Pipeline.agda's casesFrom).
casesLook :: LiveCfg -> [U.Block] -> Known
casesLook cfg us = (M.fromList [ (bStart b, b) | b <- bs ], predMap bs, \t -> M.findWithDefault S.empty t (liveIns cfg bs))
  where bs = map blockB us

-- | The switch to look for at a block, if any: the analysis's choice, which
-- the step checks.
casesPick :: Known -> Integer -> Maybe (UE.Expr, U.Cases)
casesPick (byA, preds, live) a = case switchAt live preds byA =<< M.lookup (fromInteger a) byA of
  Just (TTSwitch x cs) -> Just (toU x, casesU cs)
  _ -> Nothing

-- | What a region does, from some block on: leave for an address, go on,
-- or test.
data Tree
  = Exit !Word64
  | Pass !Word64 Tree
  | If !Word64 !Test Tree Tree
  | Table !Word64 !SomeExpr !Cases (M.Map Word64 Tree)

-- | A condition over x alone, and the values of x where it may change.
data Test = Test !SomeExpr !(S.Set Integer)

-- | What registers hold, in terms of the values at the end of the root.
type Env = M.Map String SomeSet

data SomeSet = forall w. SomeSet !(Reg w) !(Expr w)

-- | The switch a search rooted at this block is, if it is one worth
-- having: at least three exits besides the default, and not many more
-- values to list than the tests name (@x < 100@ is no list of cases).
switchAt :: (Word64 -> S.Set String) -> M.Map Word64 [Word64] -> M.Map Word64 TBlock -> TBlock -> Maybe TTerm
switchAt live preds byA root = do
  SomeExpr x <- tested env0 (bTerm root)
  (tree, ends) <- settle x S.empty
  let size ivs = sum [ b - a + 1 | (a, b) <- ivs ]
      listed = [ (concat [ [a .. b] | (a, b) <- ivs ], t) | (t, ivs) <- drop 1 (bySize ends) ]
      bySize = sortOn (\(t, ivs) -> (negate (size ivs), t)) . M.toList
      total = sum (map (size . snd) (drop 1 (bySize ends)))
      weightOf n = case n of { If {} -> 1; Table _ _ c _ -> length (concatMap fst (caseArms c)); _ -> 0 }
      weight = sum (map weightOf (nodes tree))
  (dflt, _) <- listToMaybe (bySize ends)
  if length (filter ((> 0) . weightOf) (nodes tree)) >= 2 && length listed >= 3 && total <= 4 * toInteger weight
    then Just (TTSwitch x (Cases (sortOn (take 1 . fst) listed) (Just dflt)))
    else Nothing
  where
    a0 = bStart root
    env0 = foldl known M.empty (bStmts root)

    -- The region's blocks go away, and what they set with them. A block
    -- stays, as an exit, when something else jumps to it, or when it sets
    -- what an exit reads. Leaving one out makes new exits: again.
    settle :: Expr w -> S.Set Word64 -> Maybe (Tree, M.Map Word64 [(Integer, Integer)])
    settle x out
      | length (take limit (nodes tree)) >= limit = Nothing
      | null stay = (,) tree <$> exitsOf x tree
      | a0 `elem` stay = Nothing
      | otherwise = settle x (S.union out (S.fromList stay))
      where
        tree = treeAt byA root x env0 out
        region = S.delete a0 (S.fromList (map nodeAt (nodes tree)))
        exits = S.fromList (leaves tree)
        read' = S.unions (map live (S.toList exits))
        stay = [ a | a <- S.toList region
                   , a `S.member` exits
                     || any (\p -> p /= a0 && p `S.notMember` region) (M.findWithDefault [] a preds)
                     || or [ regName r `S.member` read' | Just b <- [M.lookup a byA], Set r _ <- bStmts b ] ]
        limit = 20000 :: Int

nodes :: Tree -> [Tree]
nodes t = case t of
  Exit _        -> []
  Pass _ a      -> t : nodes a
  If _ _ a b    -> t : nodes a ++ nodes b
  Table _ _ _ m -> t : concatMap nodes (M.elems m)

nodeAt :: Tree -> Word64
nodeAt t = case t of { Exit a -> a; Pass a _ -> a; If a _ _ _ -> a; Table a _ _ _ -> a }

leaves :: Tree -> [Word64]
leaves t = case t of
  Exit a        -> [a]
  Pass _ a      -> leaves a
  If _ _ a b    -> leaves a ++ leaves b
  Table _ _ _ m -> concatMap leaves (M.elems m)

-- | The value a terminator's tests are about, for the root of a search:
-- what one compares with a constant, without offsets and extensions.
tested :: Env -> TTerm -> Maybe SomeExpr
tested env t = case t of
  TTIf c _ _   -> inCond (substEnv env c)
  TTSwitch e _ -> core (substEnv env e)
  _            -> Nothing
  where
    inCond :: Expr w -> Maybe SomeExpr
    inCond c = case c of
      Not a           -> inCond a
      Logic _ a b     -> maybe (inCond b) Just (inCond a)
      Rel _ a (Const _) -> core a
      Rel _ (Const _) a -> core a
      _               -> Nothing
    core :: Expr w -> Maybe SomeExpr
    core e = case e of
      Bin Add a (Const _) -> core a
      Bin Add (Const _) a -> core a
      Bin Sub a (Const _) -> core a
      ZExt a -> core a
      SExt a -> core a
      _ | null (regsOf e) || not (pureE e) -> Nothing
        | otherwise -> Just (SomeExpr e)

pureE :: Expr w -> Bool
pureE e = not (hasMem e) && not (hasUnk e)

-- | The root's statements: registers that hold a function of others' final
-- values. (A call or an unknown instruction may change anything.)
known :: Env -> Stmt -> Env
known env s = case s of
  Set r e | pureE e, small env e, e' <- substEnv env e, regName r `notElem` map someName (regsOf e') -> M.insert (regName r) (SomeSet r e') (forget (regName r))
          | otherwise -> forget (regName r)
  _ -> M.empty
  where forget n = M.filterWithKey (\k (SomeSet _ e) -> k /= n && n `notElem` map someName (regsOf e)) env

substEnv :: Env -> Expr w -> Expr w
substEnv env = simplifyT . substIn env

substIn :: Env -> Expr w -> Expr w
substIn env = substWith (\r -> case M.lookup (regName r) env of
  Just (SomeSet r' e) | Just Refl <- testEquality (regW r') (regW r) -> Just e
  _ -> Nothing)

-- | What a value is, in the root's terms, is only kept while it is small:
-- x is a register through copies, offsets and extensions, and a value
-- that reads others several times (Hexagon's @sfmpy:lib@ reads each
-- operand some twenty times, and the library's division chains four)
-- grows by that factor with every definition substituted into it, which
-- ran out of memory. The size is counted on the substitution as it is
-- made, lazily, so a large one is never built.
small :: Env -> Expr w -> Bool
small env e = exprSize maxValue (substIn env e) <= maxValue

maxValue :: Int
maxValue = 200

-- | The tests from the root on. (As a tree: a block reached on two paths
-- is there twice, and knows different things in each.)
treeAt :: M.Map Word64 TBlock -> TBlock -> Expr w -> Env -> S.Set Word64 -> Tree
treeAt byA root x env0 out = maybe (Exit a0) id (test S.empty a0 env0 (bTerm root))
  where
    a0 = bStart root
    at path env a
      | a == a0 || a `S.member` out || a `S.member` path = Exit a     -- (round a loop: an exit)
      | Just b <- M.lookup a byA, Just env' <- sets env (bStmts b), Just t <- test path a env' (bTerm b) = t
      | otherwise = Exit a
    sets env ss = case ss of
      [] -> Just env
      Set r e : more | pureE e, small env e -> sets (M.insert (regName r) (SomeSet r (substEnv env e)) env) more
      _ -> Nothing
    test path a env t = case t of
      TTIf c y n | Just (c', ps) <- about (breaks var) c -> Just (If a (Test c' ps) (next y) (next n))
      TTSwitch e cs | Just (e', _) <- about (\e1 -> pull var e1 S.empty) e -> Just (Table a e' cs (ML.fromList [ (b, next b) | b <- caseTargets cs ]))
      -- a block that only goes on is a part of the search too
      TTFall n | a /= a0 -> Just (Pass a (next n))
      TTGoto n | a /= a0 -> Just (Pass a (next n))
      _ -> Nothing
      where
        next = at (S.insert a path) env
        about :: (forall v. Expr v -> Maybe b) -> Expr u -> Maybe (SomeExpr, b)
        about f e = let e' = inX x (substEnv env e) in (,) (SomeExpr e') <$> f e'
    var = xVar x

-- | x as a variable of its own, which nothing else is called.
xVar :: Expr w -> Reg w
xVar x = Reg "?x" (widthOf x)

inX :: Expr w -> Expr v -> Expr v
inX x = mapExpr (\e -> case testEquality (widthOf x) (widthOf e) of
  Just Refl | eqE x e -> RegE (xVar x)
  _ -> e)

-- | The values of x at which a condition may change its answer; none if
-- it is not about x and constants alone.
breaks :: forall w v. Reg w -> Expr v -> Maybe (S.Set Integer)
breaks x c = case c of
  Const _           -> Just S.empty
  Not a             -> breaks x a
  Logic _ a b       -> S.union <$> breaks x a <*> breaks x b
  Rel _ a (Const k) -> cmp a k
  Rel _ (Const k) a -> cmp a k
  _                 -> Nothing
  where
    -- (the sign bit: where a signed comparison turns round)
    cmp :: Expr u -> Integer -> Maybe (S.Set Integer)
    cmp a k = let w = bitsW (widthOf a)
              in pull x a (S.fromList [k, (k + 1) `mod` 2 ^ w, 2 ^ (w - 1)])

-- | Where an expression reaches one of these values, as values of x: for
-- x plus constants, extended. The expression goes up by one with x
-- everywhere else, as 0 (where it wraps) is always one of them.
pull :: Reg w -> Expr v -> S.Set Integer -> Maybe (S.Set Integer)
pull x e ps0 = case e of
  RegE r | regName r == regName x -> Just ps
  Bin Add a (Const k) -> pull x a (S.map (\p -> (p - k) `mod` size) ps)
  Bin Add (Const k) a -> pull x a (S.map (\p -> (p - k) `mod` size) ps)
  Bin Sub a (Const k) -> pull x a (S.map (\p -> (p + k) `mod` size) ps)
  ZExt a -> pull x a (S.filter (< 2 ^ bitsW (widthOf a)) ps)
  SExt a -> let s = 2 ^ bitsW (widthOf a)
                h = s `div` 2
                back p | p < h         = Just p
                       | p >= size - h = Just (p - size + s)
                       | otherwise     = Nothing
            in pull x a (S.insert h (S.fromList (mapMaybe back (S.toList ps))))
  _ -> Nothing
  where
    ps = S.insert 0 ps0
    size = 2 ^ bitsW (widthOf e) :: Integer

-- | Where each value of x leaves, as intervals (from, to) in order.
exitsOf :: Expr w -> Tree -> Maybe (M.Map Word64 [(Integer, Integer)])
exitsOf x tree = M.map joined . M.fromListWith (flip (++)) <$> mapM end (zip points (map (subtract 1) (drop 1 points) ++ [2 ^ bitsW (widthOf x) - 1]))
  where
    var = xVar x
    points = S.toAscList (S.insert 0 (S.unions (map pointsOf (nodes tree))))
    pointsOf t = case t of
      If _ (Test _ ps) _ _ -> ps
      Table _ (SomeExpr e) cs _ -> maybe S.empty id (pull var e (S.fromList [ p | (ks, _) <- caseArms cs, k <- ks, p <- [k, k + 1], p < 2 ^ bitsW (widthOf e) ]))
      _ -> S.empty
    end iv@(v, _) = (\a -> (a, [iv])) <$> run tree
      where
        st = let s = initSt (const 0) (const 0) in s { stRegs = M.singleton (regName var) v }
        run t = case t of
          Exit a -> Just a
          Pass _ a -> run a
          If _ (Test (SomeExpr c) _) yes no -> evalT st c >>= \k -> run (if k /= 0 then yes else no)
          -- (an index the table does not have: what happens is not known)
          Table _ (SomeExpr e) cs m -> evalT st e >>= caseFor cs >>= \a -> M.lookup a m >>= run
    joined ((a, b) : (c, d) : r) | c == b + 1 = joined ((a, d) : r)
    joined (iv : r) = iv : joined r
    joined [] = []
