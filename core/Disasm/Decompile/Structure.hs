-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds, ExistentialQuantification, GADTs, StandaloneDeriving #-}
-- | Structuring: loops, if / if-else, break, switch; anything else stays
-- goto+label. Every rewrite here is purely syntactic over address-ordered
-- blocks, and every label that is still jumped to is printed, so the C is
-- always a faithful rendering of the CFG even when a shape is not
-- recognised.
module Disasm.Decompile.Structure
  ( C(..)
  , Condition
  , LoopKind(..)
  , structured
  , sugar
  , gotoCounts
  ) where

import           Data.List (find, inits, sortOn)
import qualified Data.Map.Strict as M
import           Data.Maybe (isJust, listToMaybe)
import qualified Data.Set as S
import           Data.Type.Equality ((:~:)(Refl), testEquality)
import           Data.Word (Word64)
import           Disasm.Decompile.CFG
  ( BlockOf(bStart, bStmts, bTerm)
  , Cases
  , CfgStmt(succsOf)
  , Label(Default)
  , TBlock
  , TTerm(TTEnd, TTFall, TTGoto, TTIf, TTRet, TTSwitch)
  , caseTargets
  , labelled
  , mapCases
  , mapTargets
  )
import           Disasm.Decompile.Cond (Cond(After, Both, OneOf, Test), both, condParts, oneOf)
import           Disasm.Decompile.Frame (isLocal)
import           Disasm.Decompile.Layout (layout)
import           Disasm.IR.Typed
  ( Arg(Arg)
  , Expr(Const, Logic, Not, RegE, Rel)
  , LogOp(LAnd, LOr)
  , Reg(regName, regW)
  , RelOp(Eq, Ge, Gt, Le, Lt, Ne, UGe, UGt, ULe, ULt)
  , Res(Res)
  , SomeExpr(SomeExpr)
  , Stmt(Call, Set)
  , W(W1)
  , hasMem
  , hasUnk
  , regsOf
  , someName
  , stmtRegs
  )
import           Disasm.IR.Typed.Simplify (logicE)

-- | A function's blocks (the entry first) as structured code. They are put
-- in order first ('layout') and numbered: "before" and "after" below are
-- in that order, and the labels are the blocks' addresses again at the
-- end.
structured :: [TBlock] -> [C]
structured bs0 = map (relabel (\k -> M.findWithDefault k k starts)) (returns rets (structure rets Nothing bs))
  where
    order  = layout bs0
    rets   = returnTails bs
    starts = M.fromList (zip [0 ..] (map bStart order))
    number = M.fromList (zip (map bStart order) [0 ..])
    to a   = M.findWithDefault (maxBound - a) a number    -- (no block: there are none, 'checkFunction')
    bs     = [ b { bStart = to (bStart b), bTerm = mapTargets to (bTerm b) } | b <- order ]

relabel :: (Word64 -> Word64) -> C -> C
relabel f = go
  where
    go c = case c of
      CIf e a b       -> CIf e (map go a) (map go b)
      CLoop k b       -> CLoop k (map go b)
      CGoto a         -> CGoto (f a)
      CIfGoto e a     -> CIfGoto e (f a)
      CLabel a        -> CLabel (f a)
      CSwitch e cs    -> CSwitch e (mapCases f cs)
      CSwitchS e arms -> CSwitchS e [ (ls, map go b) | (ls, b) <- arms ]
      _               -> c

-- | Blocks that return (these values) after at most a few statements: a
-- jump to one is printed as the block itself. With how many blocks jump to
-- it.
type Rets = M.Map Word64 ([Stmt], [Arg], Int)

returnTails :: [TBlock] -> Rets
returnTails bs = M.fromList
  [ (bStart b, (bStmts b, rs, length (filter (bStart b `elem`) away))) | b <- drop 1 bs, length (bStmts b) <= 2, TTRet rs <- [bTerm b] ]
  where away = map (jumpsOf . bTerm) bs

-- | Where it jumps to, but for falling through.
jumpsOf :: TTerm -> [Word64]
jumpsOf t = case t of { TTGoto a -> [a]; TTIf _ a _ -> [a]; _ -> [] }

tailC :: ([Stmt], [Arg], Int) -> [C]
tailC (ss, rs, _) = map CStmt ss ++ [CRet rs]

-- | The jumps to a shared return that nothing made a break (or left out)
-- become the return itself.
returns :: Rets -> [C] -> [C]
returns rets = concatMap go
  where
    go c = case c of
      CGoto t     | Just r <- M.lookup t rets -> tailC r
      CIfGoto e t | Just r <- M.lookup t rets -> [CIf e (tailC r) []]
      CIf e a b       -> [CIf e (concatMap go a) (concatMap go b)]
      CLoop k b       -> [CLoop k (concatMap go b)]
      CSwitchS e arms -> [CSwitchS e [ (ls, concatMap go b) | (ls, b) <- arms ]]
      _               -> [c]

type Condition = Cond Stmt (Expr 'W1)

data LoopKind = DoWhile !Condition | Forever | While !Condition | For !Stmt !Condition !Stmt
  deriving (Show)

data C
  = CStmt    !Stmt
  | CIf      !Condition ![C] ![C]
  | CLoop    !LoopKind ![C]
  | CGoto    !Word64
  | CIfGoto  !Condition !Word64
  | CBreak
  | CIfBreak !Condition
  | CContinue
  | CLabel   !Word64
  | CRet     ![Arg]
  | CSwitch  !SomeExpr !Cases
  | CRetCall !Stmt                -- ^ return f(...);
  | forall w. CRetVal !(Reg w) !(Reg w) !(Expr w)
                                  -- ^ return e; (in this register: e, which the
                                  --   blocks assign to this variable first)
  | CSwitchS !SomeExpr ![([Label], [C])]
                                  -- ^ structured switch: case labels + body
                                  --   (a body of [CBreak] for cases that go
                                  --   straight to the join)

deriving instance Show C

-- | Structure a run of blocks (in address order). @end@ is the join the
-- run falls into when it is the body of an if/else arm: a jump there just
-- skips the rest of the arm. (It is 'Nothing' at top level and in loop
-- bodies, where skipping the rest would reach the loop test, not the join.)
structure :: Rets -> Maybe Word64 -> [TBlock] -> [C]
structure _ _ [] = []
structure rets end (b:bs)
  | Just (body, rest) <- loopAt rets b bs =
      let h = bStart b
          exitA | not (null leave) = Nothing    -- break would land on that goto
                | otherwise = case rest of (x:_) -> Just (bStart x); [] -> end
          -- a conditional jump back leaves to its fallthrough: when that is
          -- not the next block, say so
          leaveOf x after = case bTerm x of
            TTIf _ _ n | not (isNext n after) -> [CGoto n]
            _ -> []
          leave = leaveOf (last body) rest
          ended x = x { bTerm = TTEnd }
          plain run = straight rets Nothing (init run ++ [ended (last run)])
          -- the jumps back before the last one
          others = [ x | x <- init body, jumpsBack rets h x ]
          loop = case others of
            [] -> CLoop (case bTerm (last body) of { TTIf c _ _ -> DoWhile (Test c); _ -> Forever }) (breakify exitA (plain body))
            -- the first of them closes a do-while of its own, at the start
            x : _ | TTIf c _ _ <- bTerm x, (inner, _ : more) <- break ((== bStart x) . bStart) body
                  , out <- leaveOf x more
                  , exitI <- if null out then bStart <$> listToMaybe more else Nothing ->
              CLoop Forever (breakify exitA (continues h
                (CLoop (DoWhile (Test c)) (breakify exitI (plain (inner ++ [x]))) : out ++ structure rets Nothing (closing more))))
            _ -> CLoop Forever (breakify exitA (continues h (straight rets Nothing (closing body))))
          -- the last jump back is the end of the body; a conditional one
          -- leaves the loop otherwise
          closing run = init run ++ [ended (last run)]
          end' = case bTerm (last body) of
            TTIf c _ _ | not (null others) -> [CIfBreak (Test (negT c))]
            _ -> []
      in addTo end' loop : leave ++ structure rets end rest
  | otherwise = straight rets end (b:bs)
  where addTo e l = case l of { CLoop k body -> CLoop k (body ++ e); _ -> l }

-- | 'structure' for a run whose first block heads no loop (or one that is
-- being printed already).
straight :: Rets -> Maybe Word64 -> [TBlock] -> [C]
straight _ _ [] = []
straight rets end (b:bs) =
      let body = CLabel (bStart b) : map CStmt (bStmts b) in
      case bTerm b of
        TTRet rs     -> body ++ [CRet rs] ++ structure rets end bs
        TTEnd        -> body ++ structure rets end bs
        TTFall n
          | isNext n bs || (null bs && Just n == end) -> body ++ structure rets end bs
          | otherwise -> body ++ [CGoto n] ++ structure rets end bs
        -- the shapes below assume the fallthrough is the next block, as it
        -- is in lifted code; anything else gets an explicit goto
        TTIf c t n
          | not (isNext n bs || (null bs && Just n == end)) -> body ++ [CIfGoto (Test c) t] ++ [CGoto n] ++ structure rets end bs
        TTSwitch e cs
          | Just (arms, rest) <- switchArms rets end cs bs -> body ++ [CSwitchS (SomeExpr e) arms] ++ structure rets end rest
          | otherwise -> body ++ [CSwitch (SomeExpr e) cs] ++ structure rets end bs
        TTGoto t
          | isNext t bs || (null bs && Just t == end)
                        -> body ++ structure rets end bs
          | otherwise   -> body ++ [CGoto t] ++ structure rets end bs
        TTIf c t n   -> body ++ structureIf rets end c t n bs

-- | Is block b the head of a loop closed later in this run? Take the last
-- back edge to it; the body is [b .. that block].
loopAt :: Rets -> TBlock -> [TBlock] -> Maybe ([TBlock], [TBlock])
loopAt rets b bs =
  case [ i | (i, x) <- zip [0 :: Int ..] run, jumpsBack rets (bStart b) x ] of
    [] -> Nothing
    is -> Just (splitAt (last is + 1) run)
  where run = b : bs

-- | Ends with a jump to this loop head? (A jump back to a block that only
-- returns is no loop.)
jumpsBack :: Rets -> Word64 -> TBlock -> Bool
jumpsBack rets h x = case bTerm x of
  TTIf _ t _ -> t == h && not (M.member h rets)
  TTGoto t   -> t == h && not (M.member h rets)
  _          -> False

-- | Inside a 'Forever' loop, jumps to its head become continue: also from
-- a switch, not from a loop in it.
continues :: Word64 -> [C] -> [C]
continues h = concatMap go
  where
    go c = case c of
      CGoto t     | t == h -> [CContinue]
      CIfGoto e t | t == h -> [CIf e [CContinue] []]
      CIf e a b            -> [CIf e (concatMap go a) (concatMap go b)]
      CSwitchS e arms      -> [CSwitchS e [ (ls, concatMap go b) | (ls, b) <- arms ]]
      _                    -> [c]

-- | A switch whose cases are laid out right after it, running into each
-- other, returning, or jumping to a common join J, the code after the
-- switch: case i is the blocks from its target up to the next case's
-- target (or J), and jumps to J become break. Cases whose target is J
-- itself are just "break" (the default: nothing); other targets keep a
-- goto. If J only returns a value, they return instead.
--
-- Every block the run goes on with may be J, or the end the run falls
-- into: the one that leaves the fewest gotos is taken; then the one most
-- jumps go to; then the first that no case runs into.
switchArms :: Rets -> Maybe Word64 -> Cases -> [TBlock] -> Maybe ([([Label], [C])], [TBlock])
switchArms rets end cases bs = do
  first <- bStart <$> listToMaybe bs
  if first `elem` map snd arms then Just () else Nothing
  (j, inside) <- snd <$> listToMaybe (sortOn fst [ (cost c, c) | c <- cands ])
  let starts = startsIn inside
      region s = takeWhile (\b -> bStart b == s || bStart b `notElem` starts) (dropWhile ((/= s) . bStart) inside)
      labels t = concat [ ls | (ls, t') <- arms, t' == t ]
      -- a case runs into the next one, or ends with a break: J is then
      -- where it goes on
      bodies = [ (labels s, body s next) | (s, next) <- zip starts (map Just (drop 1 starts) ++ [Nothing]) ]
      body s next
        | Just n <- next, runsInto n (bTerm (last (region s))) = leaves (structure rets next (region s))
        | otherwise = leaves (structure rets j (region s)) ++ [leave]
      runsInto n t = fallOf t == Just n || (case t of { TTGoto g -> g == n; _ -> False })
      others = [ (ls, if Just t == j then [leave] else [CGoto t])
               | (ls, t) <- arms, t `notElem` starts, not (Just t == j && Default `elem` ls) ]
      -- Where J only returns a value, each case returns it itself. But a
      -- variable of the frame that is returned there is one the cases set,
      -- and break.
      given = case j of
        Just a | Just ([], rs@(_ : _), _) <- M.lookup a rets, not (any isLocal (argNames rs)) -> Just a
        _ -> Nothing
      argNames rs = concat [ names e | Arg _ e <- rs ]
      (leaves, leave) = case given of { Just a -> (id, CGoto a); _ -> (breakify j, CBreak) }
      past = case given of { Just _ | any ((Default `elem`) . fst) bodies -> drop 1; _ -> id }
  Just (bodies ++ others, past (drop (length inside) bs))
  where
    arms = labelled cases
    cands = [ (Just (bStart b), before) | (b, before) <- zip bs (inits bs), not (null before) ] ++ [(end, bs)]
    startsIn inside = [ bStart b | b <- inside, bStart b `elem` map snd arms ]
    -- The gotos of the whole run, so that those between two cases count
    -- the same wherever the switch ends.
    cost (j, inside) =
      ( length gotos, negate (length (filter ((== j) . Just) (concatMap (jumpsOf . bTerm) inside)))
      , length [ () | b <- take 1 (reverse inside), Just n <- [fallOf (bTerm b)], Just n == j ], length inside )
      where
        within = S.fromList (map bStart inside)
        seg = M.fromList (zip (map bStart bs) (drop 1 (scanl (\k b -> if bStart b `S.member` heads then k + 1 else k) (0 :: Int) bs)))
        heads = S.fromList (maybe id (:) j (startsIn bs))
        gotos = [ t | (b, n) <- zip bs (map (Just . bStart) (drop 1 bs) ++ [end]), t <- succsOf (bTerm b)
                    , not (Just t == j && bStart b `S.member` within), Just t /= n, t `M.notMember` rets
                    , M.lookup t seg /= M.lookup (bStart b) seg ]
                ++ [ t | (_, t) <- arms, Just t /= j, t `S.notMember` within, t `M.notMember` rets ]
    fallOf t = case t of { TTFall a -> Just a; TTIf _ _ a -> Just a; _ -> Nothing }

-- | Inside a loop body, jumps to the loop's exit become break. Nested
-- loops are not entered (break would bind to them).
breakify :: Maybe Word64 -> [C] -> [C]
breakify Nothing = id
breakify (Just x) = map go
  where
    go (CGoto t)     | t == x = CBreak
    go (CIfGoto c t) | t == x = CIfBreak c
    go (CIf c a b)   = CIf c (map go a) (map go b)
    go c             = c

-- | A forward conditional @if c goto t@ (fallthrough = n). When @t@ lies
-- inside the current run, the fallthrough region [n, t) is the then-body
-- of @if (!c)@. If that body ends in a forward jump to j past t (the
-- else-skip), [t, j) is the else-body. Other targets stay a goto.
structureIf :: Rets -> Maybe Word64 -> Expr 'W1 -> Word64 -> Word64 -> [TBlock] -> [C]
structureIf rets end c t _ bs
  | t == curStart = structure rets end bs                      -- branch to next
  | M.member t rets, not (around t) = CIfGoto (Test c) t : structure rets end bs    -- return early
  | t > curStart, Just _ <- blockAt t bs =
      let (thenBs, afterBs) = span ((< t) . bStart) bs
      in case elseSkip thenBs afterBs of
           Just j | not (clause j thenBs (takeWhile ((< j) . bStart) afterBs)) ->
             let (elseBs, rest) = span ((< j) . bStart) afterBs
             -- falling off the then-arm reaches the join j (its jump there
             -- is dropped), not t: a jump to t from inside it stays a goto
             in CIf (Test (negT c)) (structure rets (Just j) (dropSkip j thenBs)) (structure rets (Just j) elseBs)
                  : structure rets end rest
           _ -> CIf (Test (negT c)) (structure rets (Just t) thenBs) [] : structure rets end afterBs
  | Just t == end, not (null bs) =                        -- skip rest of this arm
      [CIf (Test (negT c)) (structure rets end bs) []]
  | otherwise = CIfGoto (Test c) t : structure rets end bs            -- backward / outside
  where
    curStart = case bs of (b:_) -> bStart b; [] -> maxBound
    -- The code up to the shared return r all runs on into it, and has no
    -- loop: a jump to r skips that code. Otherwise r is returned early.
    around r = isJust (blockAt r bs) && not (null body) && all onwards (zip [1 ..] body)
      where
        body = takeWhile ((/= r) . bStart) bs
        onwards (i, b) = not (null (succsOf (bTerm b))) && all (`elem` (r : drop i (map bStart body))) (succsOf (bTerm b))
    -- Code that jumps to the shared return j, and j is after what the other
    -- way does: an else, or a guard clause that returns. A clause if the
    -- other way returns there early as well; or if others do and some of
    -- this goes on with the rest (if none do, it is the test of an &&); or
    -- if all it does is give the result, and the rest does more. (Not where
    -- the return does something first: that would be there twice.)
    clause j thenBs elseBs = case M.lookup j rets of
      Just (ss, _, n) | sets ss -> any ((j `elem`) . jumpsOf . bTerm) elseBs || (n > 1 && t `elem` concatMap (succsOf . bTerm) thenBs)
                          || short thenBs elseBs
      _ -> False
    -- it only gives the result, and there is more to the rest
    short th el = case th of
      [b] -> sets (bStmts b) && size el > size th
      _   -> False
    sets = all (\s -> case s of { Set _ _ -> True; _ -> False })
    size bs' = sum (map (length . bStmts) bs') + length bs'
    -- (j may be where this run ends; if that only returns, a then-body that
    -- returns and no else reads better)
    elseSkip thenBs afterBs = case reverse thenBs of
      (lb:_) | TTGoto j <- bTerm lb, j > t, isJust (blockAt j afterBs) || (Just j == end && M.notMember j rets) -> Just j
               -- it ends with a loop, left for j
               | TTGoto h <- bTerm lb, h < t, j : js <- leaving, all (== j) js, j > t, isJust (blockAt j afterBs) -> Just j
      _ -> Nothing
      where leaving = [ x | b <- thenBs, x <- succsOf (bTerm b), x `notElem` map bStart thenBs ]
    dropSkip j xs = case bTerm (last xs) of
      TTGoto g | g == j -> init xs ++ [(last xs) { bTerm = TTEnd }]
      _ -> xs

blockAt :: Word64 -> [TBlock] -> Maybe TBlock
blockAt a = lookup a . map (\b -> (bStart b, b))

isNext :: Word64 -> [TBlock] -> Bool
isNext t (b:_) = bStart b == t
isNext _ []    = False

-- | How often each label is jumped to.
gotoCounts :: [C] -> M.Map Word64 Int
gotoCounts = M.fromListWith (+) . map (\t -> (t, 1)) . concatMap go
  where
    go (CGoto t)      = [t]
    go (CIfGoto _ t)  = [t]
    go (CSwitch _ cs) = caseTargets cs
    go (CSwitchS _ arms) = concatMap (concatMap go . snd) arms
    go (CIf _ a b)    = concatMap go a ++ concatMap go b
    go (CLoop _ b)    = concatMap go b
    go _              = []

-- | Readability rewrites once the shape is known; each is an exact
-- equivalence:
--
--  * @goto L; do { B; L: T } while (c);@ (a loop entered at its test)
--    becomes @for (;;) { T; if (!c) break; B }@, i.e. @while (c) { B }@
--    when T is empty;
--  * @for (;;) { if (c) break; ... }@ becomes @while (!c) { ... }@;
--  * @v = init; while (c) { ...; v = step; }@ becomes a @for@ loop;
--  * @do { A; L: B } while (c); X; goto L;@ (a loop in a loop) becomes
--    @for (;;) { A; while (B, !c) { X } }@;
--  * @if (a) { A; goto L; } else { B } C; L:@ becomes
--    @if (a) { A } else { B; C } L:@, either way round, also where A ends
--    with @if (c) goto L; return x;@;
--  * @if (a) { if (b) { X } }@ becomes @if (a && b) { X }@;
--  * a test that jumps to the else, or away, after a statement joins the
--    condition: @if (a) { s; if (b) goto L; B } else { L: X }@ becomes
--    @if (a && (s, !b)) { B } else { X }@;
--  * @r = f(...); return r;@ becomes @return f(...);@;
--  * @r = e; return r;@ becomes @return e;@, unless r is one whose writes
--    are seen outside the function (@seen@);
--  * jumps to where control goes anyway go away ('joins').
sugar :: (String -> Bool) -> [C] -> [C]
sugar seen cs0 = iterate pass cs0 !! 3
  where
    pass cs = let cs' = reached (gotoCounts cs) cs in joins False S.empty S.empty (tails (top (gotoCounts cs') cs'))
    top used = goList
      where
        goList (CGoto l : CLoop (DoWhile c) body : rest)
          | M.lookup l used == Just 1
          , (pre, CLabel l' : post) <- break isLabelL body, l' == l
          , all isPlain post, not (any continuing pre)
          = goList (loopOf (map go post ++ [CIfBreak (negC c)]) pre : rest)
          where isLabelL (CLabel x) = x == l
                isLabelL _          = False
        goList (CGoto l : CLoop Forever body : rest)
          | M.lookup l used == Just 1
          , (pre, CLabel l' : post) <- break isLabelL body, l' == l
          , all isPlain post
          , not (any continuing (post ++ pre))                    -- (it would now go to the new start)
          = goList (CLoop Forever (post ++ pre) : rest)
          where isLabelL (CLabel x) = x == l
                isLabelL _          = False
        goList (CLoop (DoWhile c) body : rest)
          | (more, CGoto l : rest') <- break isGoto rest
          , (pre, CLabel l' : post) <- break (isLabelOf l) body, l' == l, M.lookup l used == Just 1
          , not (any loose body), not (any loose more)
          = goList (CLoop Forever (pre ++ [CLoop Forever (post ++ [CIfBreak c] ++ more)]) : rest')
        goList (CIf e a b : rest)
          | Just (a', l) <- jumping a, falls b, Just (mid, after) <- upTo l rest = goList (CIf e a' (b ++ mid) : after)
          | Just (b', l) <- jumping b, falls a, Just (mid, after) <- upTo l rest = goList (CIf e (a ++ mid) b' : after)
        goList (CStmt s@(Set v _) : CLoop (While c) body : rest)
          | regName v `elem` condNames c
          , not (null body), CStmt u@(Set v' e) <- last body, regName v' == regName v, regName v `elem` names e
          , not (any hasGotoOrLabel body), not (any continuing body)
          = goList (CLoop (For s c u) (init body) : rest)
        goList (CStmt (Call t ks args [r@(Res m v)]) : CRet [Arg r' (RegE r'')] : rest)
          | regName m == regName r', regName v == regName r'' = CRetCall (Call t ks args [r]) : goList rest
        -- (of several results, in the order this function returns them)
        goList (CStmt (Call t ks args res@(_ : _ : _)) : CRet as : rest)
          | Just res' <- mapM (\a -> find (`returnedAs` a) res) as, length res' == length res = CRetCall (Call t ks args res') : goList rest
        goList (CStmt (Set v e) : CRet [Arg r (RegE v')] : rest)
          | regName v == regName v', not (seen (regName v)), Just Refl <- testEquality (regW v) (regW r) = CRetVal r v e : goList rest
        goList (x : rest) = go x : goList rest
        goList [] = []
        returnedAs (Res m v) (Arg r' e) = case e of { RegE r'' -> regName m == regName r' && regName v == regName r''; _ -> False }

        isGoto c = case c of { CGoto _ -> True; _ -> False }
        isLabelOf l c = case c of { CLabel x -> x == l; _ -> False }
        falls cs = null cs || not (stops (last cs))
        -- a branch that ends by going to l, or by leaving the function where
        -- it does not
        jumping cs = case break jumps cs of
          (a, [CGoto l])                                                      -> Just (a, l)
          (a, CIfGoto c l : out@(_ : _)) | stops (last out), all isPlain (init out) -> Just (a ++ [CIf (negC c) out []], l)
          _ -> Nothing
        jumps c = case c of { CGoto _ -> True; CIfGoto _ _ -> True; _ -> False }
        -- what is between here and the label, if nothing else goes there
        upTo l cs = case break isUsed cs of
          (mid@(_ : _), after@(CLabel x : _)) | x == l -> Just (mid, after)
          _ -> Nothing
        isUsed c = case c of { CLabel x -> M.member x used; _ -> False }

        loopOf body pre = CLoop Forever (map go body ++ map go pre)

        go (CLoop Forever body) =
          case dropUnused (goList body) of
            (CIfBreak c : rest) -> CLoop (While (negC c)) rest
            body'               -> CLoop Forever body'
        go (CLoop k body) = CLoop k (goList body)
        go (CIf a th [])
          | [CIf b th2 []] <- dropUnused (goList th) = CIf (andC a b) th2 []
          -- (the goto may well stay: no calls for that)
          | Just (b, l, []) <- leaving th, not (calls b) = CIfGoto (andC a b) l
        go (CIf a th el)
          | Just (b, l, rest) <- leaving th, l `elem` [ x | CLabel x <- takeWhile isLabel el ] = go (CIf (andC a (negC b)) rest el)
        go (CIf c a b)    = CIf c (goList a) (goList b)
        go (CSwitchS e arms) = CSwitchS e [ (ls, goList body) | (ls, body) <- arms ]
        go c              = c

        -- starts with a test that may jump away, or one after a statement
        -- that a condition can hold
        leaving cs = case dropUnused cs of
          CIfGoto e l : rest -> Just (e, l, rest)
          CStmt s : more | inCond s, CIfGoto e l : rest <- dropUnused more -> Just (After s e, l, rest)
          _ -> Nothing
        inCond s = case s of
          Set _ e       -> not (hasUnk e)
          Call _ _ _ rs -> length rs <= 1
          _             -> False
        calls c = not (null [ () | Left (Call _ _ _ _) <- condParts c ])
        isLabel c = case c of { CLabel _ -> True; _ -> False }

        dropUnused = filter (\c -> case c of
                                     CLabel l -> M.member l used
                                     _        -> True)
        isPlain (CStmt _)  = True
        isPlain (CLabel x) = not (M.member x used)
        isPlain _          = False
        -- a continue of the loop this is in
        continuing c = case c of
          CContinue       -> True
          CIf _ a b       -> any continuing a || any continuing b
          CSwitchS _ arms -> any (any continuing . snd) arms
          _               -> False
        hasGotoOrLabel c = case c of
          CGoto _     -> True
          CIfGoto _ _ -> True
          CLabel x    -> M.member x used
          CIf _ a b   -> any hasGotoOrLabel a || any hasGotoOrLabel b
          CLoop _ b   -> any hasGotoOrLabel b
          CSwitchS _ arms -> any (any hasGotoOrLabel . snd) arms
          _           -> False

-- | Code that only one jump goes to, and that leaves the function itself, is
-- where the jump is: @if (c) goto L; B; return; L: T; return x;@ becomes
-- @if (c) { T; return x; } B; return;@. A case of a switch likewise.
tails :: [C] -> [C]
tails cs0 = go cs0
  where
    used = gotoCounts cs0
    moved = M.fromList (apart cs0)
    go (c : rest@(CLabel l : _)) | stops c, M.member l moved = go [c] ++ go (past rest)
    go (c : rest) = case c of
      CGoto l | Just t <- M.lookup l moved     -> go t ++ go rest
      CIfGoto e l | Just t <- M.lookup l moved -> CIf e (go t) [] : go rest
      CSwitch e cs | arms <- labelled cs, any ((`M.member` moved) . snd) arms
        -> CSwitchS e [ (ls, maybe [CGoto t] go (M.lookup t moved)) | (ls, t) <- arms ] : go rest
      CIf e a b       -> CIf e (go a) (go b) : go rest
      CLoop k b       -> CLoop k (go b) : go rest
      CSwitchS e arms -> CSwitchS e [ (ls, go b) | (ls, b) <- arms ] : go rest
      _               -> c : go rest
    go [] = []
    -- (one may follow another)
    past (CLabel l : rest) | Just t <- M.lookup l moved = past (drop (length t) rest)
    past cs = cs
    -- each such code, by its label
    apart (c : rest@(CLabel l : more)) =
      [ (l, t) | stops c, M.lookup l used == Just 1, Just t <- [leaves more], not (any loose t), alone l t ]
      ++ inside c ++ apart rest
    apart (c : rest) = inside c ++ apart rest
    apart [] = []
    -- (the one jump is not its own, and nothing jumps into it)
    alone l t = M.notMember l own && and [ M.lookup x own == M.lookup x used | x <- concatMap labels t ]
      where own = gotoCounts t
    labels c = case c of
      CLabel l        -> [l]
      CIf _ a b       -> concatMap labels (a ++ b)
      CLoop _ b       -> concatMap labels b
      CSwitchS _ arms -> concatMap (concatMap labels . snd) arms
      _               -> []
    inside c = case c of
      CIf _ a b       -> apart a ++ apart b
      CLoop _ b       -> apart b
      CSwitchS _ arms -> concatMap (apart . snd) arms
      _               -> []
    -- up to where it leaves, if nothing jumps into it before
    leaves (CLabel l : _) | M.member l used = Nothing
    leaves (c : rest) | stops c   = Just [c]
                      | otherwise = (c :) <$> leaves rest
    leaves [] = Nothing

-- | Control does not go on after this.
stops :: C -> Bool
stops c = case c of
  CRet _        -> True
  CRetCall _    -> True
  CRetVal {}    -> True
  CGoto _       -> True
  CBreak        -> True
  CContinue     -> True
  CIf _ a b     -> ends a && ends b
  _             -> False
  where ends cs = not (null cs) && stops (last cs)

-- | Has a break or a continue of the loop around it: elsewhere, another one.
loose :: C -> Bool
loose c = case c of
  CBreak          -> True
  CIfBreak _      -> True
  CContinue       -> True
  CIf _ a b       -> any loose a || any loose b
  CSwitchS _ arms -> any (any again . snd) arms
  _               -> False
  where
    again c = case c of
      CContinue       -> True
      CIf _ a b       -> any again a || any again b
      CSwitchS _ arms -> any (any again . snd) arms
      _               -> False

-- | Jumps to where control goes anyway. @again@: running off the end of this
-- list starts the loop it is in again, as a continue does. @fall@ holds the labels reached by
-- running off the end of this list, @brk@ those a break here reaches:
--
--  * a jump to the next statement is nothing, one to a label in @brk@ a break;
--  * @if (c) goto L; B@ with L in @fall@ is @if (!c) { B }@;
--  * @if (c) { A; goto L; } B@ with L in @fall@ is @if (c) { A } else { B }@.
--
-- Labels inside B may still be jumped to from outside: C allows a jump into
-- a block, and it means the same there.
joins :: Bool -> S.Set Word64 -> S.Set Word64 -> [C] -> [C]
joins again fall brk = go
  where
    go [] = []
    go (c : rest) = case c of
      CGoto l
        | l `S.member` next -> go rest
        | l `S.member` brk  -> CBreak : go rest
      CIfGoto e l
        | l `S.member` next -> [ c | observed e ] ++ go rest       -- (it may read a device)
        | l `S.member` brk  -> CIfBreak e : go rest
        | l `S.member` fall -> [CIf (negC e) (go rest) []]
      CContinue | again, null rest -> []
      CIf e a []
        | (CContinue : a') <- reverse a, again, not (null rest)
        -> [tidy e (go (reverse a')) (go rest)]
        | (CGoto l : a') <- reverse a, l `S.member` fall, l `S.notMember` next
        -> [tidy e (go (reverse a')) (go rest)]
      CIf e a b       -> tidy e (joins again' next brk a) (joins again' next brk b) : go rest
      CLoop Forever b -> CLoop Forever (joins True (entry next b S.empty) next b) : go rest
      CLoop k b       -> CLoop k (joins False S.empty next b) : go rest
      CSwitchS e arms -> CSwitchS e (arm arms) : go rest
      _               -> c : go rest
      where
        next = entry brk rest fall
        again' = again && null rest
        arm ((ls, b) : more) = (ls, joins (again' && null more) (foldr (entry next . snd) next more) next b) : arm more
        arm [] = []
    -- the labels at the start of a list, and what follows an empty one
    -- (what a break reaches, when it starts with one)
    entry out (CLabel l : cs) after = S.insert l (entry out cs after)
    entry out (CBreak : _) _ = out
    entry _ [] after = after
    entry _ _ _ = S.empty
    tidy e [] b@(_ : _) = CIf (negC e) b []
    tidy e a b = CIf e a b

-- | Without the code after a return or jump that no label leads to (a
-- shared return printed at each of its jumps instead).
reached :: M.Map Word64 Int -> [C] -> [C]
reached used = go
  where
    go (c : rest) | leaves c  = inner c : go (dropWhile (not . entered) rest)
                  | otherwise = inner c : go rest
    go [] = []
    inner c = case c of
      CIf e a b       -> CIf e (go a) (go b)
      CLoop k b       -> CLoop k (go b)
      CSwitchS e arms -> CSwitchS e [ (ls, go b) | (ls, b) <- arms ]
      _               -> c
    leaves c = case c of
      CRet _     -> True
      CRetCall _ -> True
      CRetVal {} -> True
      CGoto _    -> True
      CBreak     -> True
      CContinue  -> True
      CIf _ a b  -> not (null b) && ends a && ends b
      _          -> False
    ends cs = not (null cs) && leaves (last cs)
    entered c = case c of
      CLabel l        -> M.member l used
      CIf _ a b       -> any entered a || any entered b
      CLoop _ b       -> any entered b
      CSwitchS _ arms -> any (any entered . snd) arms
      _               -> False

andC :: Condition -> Condition -> Condition
andC = both (logicE LAnd)

negC :: Condition -> Condition
negC c = case c of
  Test e    -> Test (negT e)
  After s d -> After s (negC d)
  Both a b  -> oneOf (logicE LOr) (negC a) (negC b)
  OneOf a b -> andC (negC a) (negC b)

condNames :: Condition -> [String]
condNames c = concat [ either (map someName . stmtRegs) names p | p <- condParts c ]

-- | Evaluating it is more than a test: it changes something, or may read a
-- device.
observed :: Condition -> Bool
observed = any (either (const True) hasMem) . condParts

names :: Expr w -> [String]
names = map someName . regsOf

-- | Negate a condition, flipping a comparison where possible (and through
-- && / || by De Morgan).
negT :: Expr 'W1 -> Expr 'W1
negT e = case e of
  Rel o a b | Just o' <- lookup o flips -> Rel o' a b
  Logic LAnd a b -> logicE LOr (negT a) (negT b)
  Logic LOr a b  -> logicE LAnd (negT a) (negT b)
  Not a          -> a
  Const k        -> Const (if k == 0 then 1 else 0)
  _              -> Not e
  where
    flips = [ (Eq, Ne), (Ne, Eq), (Lt, Ge), (Ge, Lt), (Gt, Le), (Le, Gt)
            , (ULt, UGe), (UGe, ULt), (UGt, ULe), (ULe, UGt) ]
