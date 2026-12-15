-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Structuring: loops, if / if-else, break, switch; anything else stays
-- goto+label. Every rewrite here is purely syntactic over address-ordered
-- blocks, and every label that is still jumped to is printed, so the C is
-- always a faithful rendering of the CFG even when a shape is not
-- recognised.
module Disasm.Decompile.Structure
  ( C(..)
  , LoopKind(..)
  , structure
  , sugar
  , gotoCounts
  , Rets
  ) where

import           Data.List (nub, sort, sortOn)
import           Data.Maybe (isJust)
import qualified Data.Map.Strict as M
import           Data.Word (Word64)

import Disasm.Decompile.CFG
import Disasm.Decompile.Expr
import Disasm.IR

-- | Blocks that do nothing but return (with these values): a jump to one
-- is printed as the return itself.
type Rets = M.Map Word64 [(String, Expr)]

data LoopKind = DoWhile !Expr | Forever | While !Expr | For !Stmt !Expr !Stmt
  deriving (Show)

data C
  = CStmt    !Stmt
  | CIf      !Expr ![C] ![C]
  | CLoop    !LoopKind ![C]
  | CGoto    !Word64
  | CIfGoto  !Expr !Word64
  | CBreak
  | CIfBreak !Expr
  | CLabel   !Word64
  | CRet     ![(String, Expr)]
  | CSwitch  !Expr ![Word64]
  | CRetCall !Stmt                -- ^ return f(...);
  | CSwitchS !Expr ![([Int], [C])]
                                  -- ^ structured switch: case labels + body
                                  --   (a body of [CBreak] for cases that go
                                  --   straight to the join)
  deriving (Show)

-- | Structure a run of blocks (in address order). @end@ is the join the
-- run falls into when it is the body of an if/else arm: a jump there just
-- skips the rest of the arm. (It is 'Nothing' at top level and in loop
-- bodies, where skipping the rest would reach the loop test, not the join.)
structure :: Rets -> Maybe Word64 -> [Block] -> [C]
structure _ _ [] = []
structure rets end (b:bs)
  | Just (kind, body, rest) <- loopAt rets b bs =
      let exitA | not (null leave) = Nothing    -- break would land on that goto
                | otherwise = case rest of (x:_) -> Just (bStart x); [] -> end
          -- the loop's last block leaves to its fallthrough: when that is
          -- not the next block, say so
          leave = case bTerm (last body0) of
            TIf _ _ n | not (isNext n rest) -> [CGoto n]
            _ -> []
          body0 = b : take (length body - 1) bs
      in CLoop kind (breakify exitA (structure rets Nothing body)) : leave ++ structure rets end rest
  | otherwise =
      let body = CLabel (bStart b) : map CStmt (bStmts b) in
      case bTerm b of
        TRet rs     -> body ++ [CRet rs] ++ structure rets end bs
        TEnd        -> body ++ structure rets end bs
        TFall n
          | isNext n bs || (null bs && Just n == end) -> body ++ structure rets end bs
          | otherwise -> body ++ [CGoto n] ++ structure rets end bs
        -- the shapes below assume the fallthrough is the next block, as it
        -- is in lifted code; anything else gets an explicit goto
        TIf c t n
          | not (isNext n bs || (null bs && Just n == end)) -> body ++ [CIfGoto c t, CGoto n] ++ structure rets end bs
        TSwitch e ts
          | Just (arms, rest) <- switchArms rets end ts bs -> body ++ [CSwitchS e arms] ++ structure rets end rest
          | otherwise -> body ++ [CSwitch e ts] ++ structure rets end bs
        TGoto t
          | isNext t bs || (null bs && Just t == end)
                        -> body ++ structure rets end bs
          | Just rs <- M.lookup t rets -> body ++ [CRet rs] ++ structure rets end bs
          | otherwise   -> body ++ [CGoto t] ++ structure rets end bs
        TIf c t n   -> body ++ structureIf rets end c t n bs

-- | Is block b the head of a loop closed later in this run? Take the last
-- back edge to it; the body is [b .. that block] with the back edge
-- removed (it becomes the loop's own repetition).
loopAt :: Rets -> Block -> [Block] -> Maybe (LoopKind, [Block], [Block])
loopAt rets b bs =
  case [ i | (i, x) <- zip [0 :: Int ..] run, backTo (bTerm x) ] of
    [] -> Nothing
    is ->
      let i            = last is
          (body, rest) = splitAt (i + 1) run
          lastB        = last body
          kind         = case bTerm lastB of
                           TIf c _ _ -> DoWhile c
                           _         -> Forever
          body'        = init body ++ [lastB { bTerm = TEnd }]
      in Just (kind, body', rest)
  where
    run = b : bs
    h   = bStart b
    -- a jump back to a block that only returns is not a loop
    backTo (TIf _ t _) = t == h && not (M.member h rets)
    backTo (TGoto t)   = t == h && not (M.member h rets)
    backTo _           = False

-- | A jump table whose cases are laid out in order right after it, each
-- running into the next or jumping to one common join J (the most common
-- forward jump target past the last case): case i is the blocks from its
-- target up to the next case's target (or J), jumps to J become break.
-- Cases whose target is J itself are just "break"; cases jumping past J
-- keep a goto.
switchArms :: Rets -> Maybe Word64 -> [Word64] -> [Block] -> Maybe ([([Int], [C])], [Block])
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
    jumps (TGoto t)   = [t]
    jumps (TIf _ t _) = [t]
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
structureIf :: Rets -> Maybe Word64 -> Expr -> Word64 -> Word64 -> [Block] -> [C]
structureIf rets end c t _ bs
  | t == curStart = structure rets end bs                      -- branch to next
  | Just rs <- M.lookup t rets = CIf c [CRet rs] [] : structure rets end bs   -- jump to a shared return
  | t > curStart, Just _ <- blockAt t bs =
      let (thenBs, afterBs) = span ((< t) . bStart) bs
      in case elseSkip thenBs afterBs of
           Just j ->
             let (elseBs, rest) = span ((< j) . bStart) afterBs
             -- falling off the then-arm reaches the join j (its jump there
             -- is dropped), not t: a jump to t from inside it stays a goto
             in CIf (neg c) (structure rets (Just j) (dropLastTerm thenBs)) (structure rets (Just j) elseBs)
                  : structure rets end rest
           Nothing -> CIf (neg c) (structure rets (Just t) thenBs) [] : structure rets end afterBs
  | Just t == end, not (null bs) =                        -- skip rest of this arm
      [CIf (neg c) (structure rets end bs) []]
  | otherwise = CIfGoto c t : structure rets end bs            -- backward / outside
  where
    curStart = case bs of (b:_) -> bStart b; [] -> maxBound
    elseSkip thenBs afterBs = case reverse thenBs of
      (lb:_) | TGoto j <- bTerm lb, j > t, Just _ <- blockAt j afterBs -> Just j
      _ -> Nothing
    dropLastTerm xs = init xs ++ [(last xs) { bTerm = TEnd }]

blockAt :: Word64 -> [Block] -> Maybe Block
blockAt a = lookup a . map (\b -> (bStart b, b))

isNext :: Word64 -> [Block] -> Bool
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
--  * @r = f(...); return r;@ becomes @return f(...);@.
sugar :: [C] -> [C]
sugar cs0 = iterate pass cs0 !! 3
  where
    pass cs = top (gotoCounts cs) cs
    top used = goList
      where
        goList (CGoto l : CLoop (DoWhile c) body : rest)
          | M.lookup l used == Just 1
          , (pre, CLabel l' : post) <- break isLabelL body, l' == l
          , all isPlain post
          = goList (loopOf (map go post ++ [CIfBreak (neg c)]) pre : rest)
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
          | v `elem` regsOf c
          , not (null body), CStmt u@(Set v' e) <- last body, v' == v, v `elem` regsOf e
          , not (any hasGotoOrLabel body)
          = goList (CLoop (For s c u) (init body) : rest)
        goList (CStmt (Call t ks args [r]) : CRet [(r', RegE r'')] : rest)
          | r == r', r' == r'' = CRetCall (Call t ks args [r]) : goList rest
        goList (x : rest) = go x : goList rest
        goList [] = []

        loopOf body pre = CLoop Forever (map go body ++ map go pre)

        go (CLoop Forever body) =
          case dropUnused (goList body) of
            (CIfBreak c : rest) -> CLoop (While (neg c)) rest
            body'               -> CLoop Forever body'
        go (CLoop k body) = CLoop k (goList body)
        go (CIf a th [])
          | [CIf b th2 []] <- dropUnused (goList th) = CIf (Bin LAnd a b) th2 []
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
