-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds, GADTs #-}
-- | Structuring: loops, if / if-else, break, switch; anything else stays
-- goto+label. Every rewrite here is purely syntactic over address-ordered
-- blocks, and every label that is still jumped to is printed, so the C is
-- always a faithful rendering of the CFG even when a shape is not
-- recognised.
module Disasm.Decompile.Structure
  ( C(..)
  , LoopKind(..)
  , structure
  , returnTails
  , sugar
  , gotoCounts
  , Rets
  , negT
  ) where

import           Data.List (nub, sort, sortOn)
import qualified Data.Map.Strict as M
import           Data.Maybe (isJust)
import qualified Data.Set as S
import           Data.Word (Word64)
import           Disasm.Decompile.CFG
  ( BlockOf(bStart, bStmts, bTerm)
  , TBlock
  , TTerm(TTEnd, TTFall, TTGoto, TTIf, TTRet, TTSwitch)
  )
import           Disasm.IR.Typed
  ( Arg(Arg)
  , Expr(Const, Logic, Not, RegE, Rel)
  , LogOp(LAnd, LOr)
  , Reg(regName)
  , RelOp(Eq, Ge, Gt, Le, Lt, Ne, UGe, UGt, ULe, ULt)
  , SomeExpr(SomeExpr)
  , Stmt(Call, Set)
  , W(W1)
  , hasMem
  , regsOf
  , someName
  )

-- | Blocks that return (these values) after at most a few statements: a
-- jump to one is printed as the block itself.
type Rets = M.Map Word64 ([Stmt], [Arg])

returnTails :: Word64 -> [TBlock] -> Rets
returnTails entry bs = M.fromList
  [ (bStart b, (bStmts b, rs)) | b <- bs, length (bStmts b) <= 2, TTRet rs <- [bTerm b], bStart b /= entry ]

tailC :: ([Stmt], [Arg]) -> [C]
tailC (ss, rs) = map CStmt ss ++ [CRet rs]

data LoopKind = DoWhile !(Expr 'W1) | Forever | While !(Expr 'W1) | For !Stmt !(Expr 'W1) !Stmt
  deriving (Show)

data C
  = CStmt    !Stmt
  | CIf      !(Expr 'W1) ![C] ![C]
  | CLoop    !LoopKind ![C]
  | CGoto    !Word64
  | CIfGoto  !(Expr 'W1) !Word64
  | CBreak
  | CIfBreak !(Expr 'W1)
  | CLabel   !Word64
  | CRet     ![Arg]
  | CSwitch  !SomeExpr ![Word64]
  | CRetCall !Stmt                -- ^ return f(...);
  | CSwitchS !SomeExpr ![([Int], [C])]
                                  -- ^ structured switch: case labels + body
                                  --   (a body of [CBreak] for cases that go
                                  --   straight to the join)
  deriving (Show)

-- | Structure a run of blocks (in address order). @end@ is the join the
-- run falls into when it is the body of an if/else arm: a jump there just
-- skips the rest of the arm. (It is 'Nothing' at top level and in loop
-- bodies, where skipping the rest would reach the loop test, not the join.)
structure :: Rets -> Maybe Word64 -> [TBlock] -> [C]
structure _ _ [] = []
structure rets end (b:bs)
  | Just (kind, body, rest) <- loopAt rets b bs =
      let exitA | not (null leave) = Nothing    -- break would land on that goto
                | otherwise = case rest of (x:_) -> Just (bStart x); [] -> end
          -- the loop's last block leaves to its fallthrough: when that is
          -- not the next block, say so
          leave = case bTerm (last body0) of
            TTIf _ _ n | not (isNext n rest) -> [CGoto n]
            _ -> []
          body0 = b : take (length body - 1) bs
      in CLoop kind (breakify exitA (structure rets Nothing body)) : leave ++ structure rets end rest
  | otherwise =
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
          | not (isNext n bs || (null bs && Just n == end)) -> body ++ [CIfGoto c t, CGoto n] ++ structure rets end bs
        TTSwitch e ts
          | Just (arms, rest) <- switchArms rets end ts bs -> body ++ [CSwitchS (SomeExpr e) arms] ++ structure rets end rest
          | otherwise -> body ++ [CSwitch (SomeExpr e) ts] ++ structure rets end bs
        TTGoto t
          | isNext t bs || (null bs && Just t == end)
                        -> body ++ structure rets end bs
          | Just r <- M.lookup t rets -> body ++ tailC r ++ structure rets end bs
          | otherwise   -> body ++ [CGoto t] ++ structure rets end bs
        TTIf c t n   -> body ++ structureIf rets end c t n bs

-- | Is block b the head of a loop closed later in this run? Take the last
-- back edge to it; the body is [b .. that block] with the back edge
-- removed (it becomes the loop's own repetition).
loopAt :: Rets -> TBlock -> [TBlock] -> Maybe (LoopKind, [TBlock], [TBlock])
loopAt rets b bs =
  case [ i | (i, x) <- zip [0 :: Int ..] run, backTo (bTerm x) ] of
    [] -> Nothing
    is ->
      let i            = last is
          (body, rest) = splitAt (i + 1) run
          lastB        = last body
          kind         = case bTerm lastB of
                           TTIf c _ _ -> DoWhile c
                           _         -> Forever
          body'        = init body ++ [lastB { bTerm = TTEnd }]
      in Just (kind, body', rest)
  where
    run = b : bs
    h   = bStart b
    -- a jump back to a block that only returns is not a loop
    backTo (TTIf _ t _) = t == h && not (M.member h rets)
    backTo (TTGoto t)   = t == h && not (M.member h rets)
    backTo _           = False

-- | A jump table whose cases are laid out in order right after it, each
-- running into the next or jumping to one common join J (the most common
-- forward jump target past the last case): case i is the blocks from its
-- target up to the next case's target (or J), jumps to J become break.
-- Cases whose target is J itself are just "break"; cases jumping past J
-- keep a goto.
switchArms :: Rets -> Maybe Word64 -> [Word64] -> [TBlock] -> Maybe ([([Int], [C])], [TBlock])
switchArms rets end ts bs = do
  first <- case bs of { (b : _) -> Just (bStart b); [] -> Nothing }
  let lastStart = maximum ts
      cands = [ t | b <- bs, bStart b >= first, bStart b <= lastStart
                  , t <- jumps (bTerm b), t > bStart b, t >= lastStart ]
  j <- case sortOn (\(t, n) -> (negate n, t)) (M.toList (M.fromListWith (+) [ (t, 1 :: Int) | t <- cands ])) of
         ((t, _) : _) -> Just t
         []           -> Nothing
  let starts = sort (nub [ t | t <- ts, t < j ])
  -- break lands right after the switch: the join must be the next block of
  -- this run, or the end the run falls into (when nothing follows in it)
  if isJust (blockAt j bs) || (Just j == end && all ((< j) . bStart) bs) then Just () else Nothing
  if null starts || head starts /= first then Nothing else do
    _ <- mapM (\t -> lookup t [ (bStart b, ()) | b <- bs ]) starts
    let region s = takeWhile ((< nextAfter s) . bStart) (dropWhile ((< s) . bStart) bs)
        nextAfter s = case [ t | t <- starts, t > s ] of { (t : _) -> t; [] -> j }
        labels t = [ i | (i, t') <- zip [0 :: Int ..] ts, t' == t ]
        -- the last case runs into J; an explicit break keeps it from
        -- running into the goto arms listed after it
        arms = [ (labels s, breakify (Just j) (structure rets Nothing (region s)) ++ [ CBreak | s == last starts ])
               | s <- starts ]
               ++ [ (labels j, [CBreak]) | not (null (labels j)) ]
               ++ [ (labels t, [CGoto t]) | t <- nub ts, t > j ]
        rest = dropWhile ((< j) . bStart) bs
    Just (arms, rest)
  where
    jumps (TTGoto t)   = [t]
    jumps (TTIf _ t _) = [t]
    jumps _           = []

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
  | Just r <- M.lookup t rets = CIf c (tailC r) [] : structure rets end bs   -- jump to a shared return
  | t > curStart, Just _ <- blockAt t bs =
      let (thenBs, afterBs) = span ((< t) . bStart) bs
      in case elseSkip thenBs afterBs of
           Just j ->
             let (elseBs, rest) = span ((< j) . bStart) afterBs
             -- falling off the then-arm reaches the join j (its jump there
             -- is dropped), not t: a jump to t from inside it stays a goto
             in CIf (negT c) (structure rets (Just j) (dropLastTerm thenBs)) (structure rets (Just j) elseBs)
                  : structure rets end rest
           Nothing -> CIf (negT c) (structure rets (Just t) thenBs) [] : structure rets end afterBs
  | Just t == end, not (null bs) =                        -- skip rest of this arm
      [CIf (negT c) (structure rets end bs) []]
  | otherwise = CIfGoto c t : structure rets end bs            -- backward / outside
  where
    curStart = case bs of (b:_) -> bStart b; [] -> maxBound
    elseSkip thenBs afterBs = case reverse thenBs of
      (lb:_) | TTGoto j <- bTerm lb, j > t, Just _ <- blockAt j afterBs -> Just j
      _ -> Nothing
    dropLastTerm xs = init xs ++ [(last xs) { bTerm = TTEnd }]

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
    go (CSwitch _ ts) = ts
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
--  * @if (a) { if (b) { X } }@ becomes @if (a && b) { X }@;
--  * @r = f(...); return r;@ becomes @return f(...);@;
--  * jumps to where control goes anyway go away ('joins').
sugar :: [C] -> [C]
sugar cs0 = iterate pass cs0 !! 3
  where
    pass cs = let cs' = reached (gotoCounts cs) cs in joins S.empty S.empty (top (gotoCounts cs') cs')
    top used = goList
      where
        goList (CGoto l : CLoop (DoWhile c) body : rest)
          | M.lookup l used == Just 1
          , (pre, CLabel l' : post) <- break isLabelL body, l' == l
          , all isPlain post
          = goList (loopOf (map go post ++ [CIfBreak (negT c)]) pre : rest)
          where isLabelL (CLabel x) = x == l
                isLabelL _          = False
        goList (CGoto l : CLoop Forever body : rest)
          | M.lookup l used == Just 1
          , (pre, CLabel l' : post) <- break isLabelL body, l' == l
          , all isPlain post
          = goList (CLoop Forever (post ++ pre) : rest)
          where isLabelL (CLabel x) = x == l
                isLabelL _          = False
        goList (CStmt s@(Set v _) : CLoop (While c) body : rest)
          | regName v `elem` names c
          , not (null body), CStmt u@(Set v' e) <- last body, regName v' == regName v, regName v `elem` names e
          , not (any hasGotoOrLabel body)
          = goList (CLoop (For s c u) (init body) : rest)
        goList (CStmt (Call t ks args [r]) : CRet [Arg r' (RegE r'')] : rest)
          | someName r == regName r', regName r' == regName r'' = CRetCall (Call t ks args [r]) : goList rest
        goList (x : rest) = go x : goList rest
        goList [] = []

        loopOf body pre = CLoop Forever (map go body ++ map go pre)

        go (CLoop Forever body) =
          case dropUnused (goList body) of
            (CIfBreak c : rest) -> CLoop (While (negT c)) rest
            body'               -> CLoop Forever body'
        go (CLoop k body) = CLoop k (goList body)
        go (CIf a th [])
          | [CIf b th2 []] <- dropUnused (goList th) = CIf (Logic LAnd a b) th2 []
        go (CIf c a b)    = CIf c (goList a) (goList b)
        go (CSwitchS e arms) = CSwitchS e [ (ls, goList body) | (ls, body) <- arms ]
        go c              = c

        dropUnused = filter (\c -> case c of
                                     CLabel l -> M.member l used
                                     _        -> True)
        isPlain (CStmt _)  = True
        isPlain (CLabel x) = not (M.member x used)
        isPlain _          = False
        hasGotoOrLabel c = case c of
          CGoto _     -> True
          CIfGoto _ _ -> True
          CLabel x    -> M.member x used
          CIf _ a b   -> any hasGotoOrLabel a || any hasGotoOrLabel b
          CLoop _ b   -> any hasGotoOrLabel b
          CSwitchS _ arms -> any (any hasGotoOrLabel . snd) arms
          _           -> False

-- | Jumps to where control goes anyway. @fall@ holds the labels reached by
-- running off the end of this list, @brk@ those a break here reaches:
--
--  * a jump to the next statement is nothing, one to a label in @brk@ a break;
--  * @if (c) goto L; B@ with L in @fall@ is @if (!c) { B }@;
--  * @if (c) { A; goto L; } B@ with L in @fall@ is @if (c) { A } else { B }@.
--
-- Labels inside B may still be jumped to from outside: C allows a jump into
-- a block, and it means the same there.
joins :: S.Set Word64 -> S.Set Word64 -> [C] -> [C]
joins fall brk = go
  where
    go [] = []
    go (c : rest) = case c of
      CGoto l
        | l `S.member` next -> go rest
        | l `S.member` brk  -> CBreak : go rest
      CIfGoto e l
        | l `S.member` next -> [ c | hasMem e ] ++ go rest       -- (it may read a device)
        | l `S.member` brk  -> CIfBreak e : go rest
        | l `S.member` fall -> [CIf (negT e) (go rest) []]
      CIf e a []
        | (CGoto l : a') <- reverse a, l `S.member` fall, l `S.notMember` next
        -> [tidy e (go (reverse a')) (go rest)]
      CIf e a b       -> tidy e (joins next brk a) (joins next brk b) : go rest
      CLoop Forever b -> CLoop Forever (joins (entry b S.empty) next b) : go rest
      CLoop k b       -> CLoop k (joins S.empty next b) : go rest
      CSwitchS e arms -> CSwitchS e (arm arms) : go rest
      _               -> c : go rest
      where
        next = entry rest fall
        arm ((ls, b) : more) = (ls, joins (foldr (entry . snd) next more) next b) : arm more
        arm [] = []
    -- the labels at the start of a list, and what follows an empty one
    entry (CLabel l : cs) after = S.insert l (entry cs after)
    entry [] after = after
    entry _ _ = S.empty
    tidy e [] b@(_ : _) = CIf (negT e) b []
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
      CGoto _    -> True
      CBreak     -> True
      CIf _ a b  -> not (null b) && ends a && ends b
      _          -> False
    ends cs = not (null cs) && leaves (last cs)
    entered c = case c of
      CLabel l        -> M.member l used
      CIf _ a b       -> any entered a || any entered b
      CLoop _ b       -> any entered b
      CSwitchS _ arms -> any (any entered . snd) arms
      _               -> False

names :: Expr w -> [String]
names = map someName . regsOf

-- | Negate a condition, flipping a comparison where possible (and through
-- && / || by De Morgan).
negT :: Expr 'W1 -> Expr 'W1
negT e = case e of
  Rel o a b | Just o' <- lookup o flips -> Rel o' a b
  Logic LAnd a b -> Logic LOr (negT a) (negT b)
  Logic LOr a b  -> Logic LAnd (negT a) (negT b)
  Not a          -> a
  Const k        -> Const (if k == 0 then 1 else 0)
  _              -> Not e
  where
    flips = [ (Eq, Ne), (Ne, Eq), (Lt, Ge), (Ge, Lt), (Gt, Le), (Le, Gt)
            , (ULt, UGe), (UGe, ULt), (UGt, ULe), (ULe, UGt) ]
