-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | The order to print a function's blocks in. The structurer reads the
-- shapes off the order (a body lies between its test and its join), and
-- the order of the addresses is nearly always the right one. Compilers
-- leave it in two ways. Code stands before what enters it:
--
-- > goto T; BODY; T: if (c) goto BODY;          a loop entered at its test
-- > goto T; CASES; T: switch (x) { ... }        a switch after its cases
--
-- Such code goes right after the first block that enters it. Or the tests
-- of a search stand before all the bodies:
--
-- > if (a) goto A; if (b) goto B; goto C; A: ...; B: ...; C: ...
--
-- There the bodies only the last test enters go right after it.
module Disasm.Decompile.Layout
  ( layout
  ) where

import           Data.List (sort)
import qualified Data.Map.Strict as M
import           Disasm.Decompile.CFG
  ( BlockOf(bStart, bTerm)
  , CfgStmt(succsOf)
  , TBlock
  , TTerm(TTGoto, TTRet, TTSwitch)
  )
import           Disasm.Decompile.Flow (onward, predMap)

-- | The same blocks, the entry first; what goes on to the block after it
-- says so in its terminator ('onward').
layout :: [TBlock] -> [TBlock]
layout bs = onward (go (length bs) bs)
  where
    preds = predMap bs
    -- (each move puts right one jump; the bound is for the ones that
    -- undo each other)
    go :: Int -> [TBlock] -> [TBlock]
    go n order
      | n > 0, next : _ <- [ o | Just o <- map (move order) (zip [0 ..] order) ] = go (n - 1) next
      | otherwise = order

    -- Nothing up to the block at i goes on to the ones right after it
    -- ('over'), so something further down does.
    move order (i, b) = case rest of
      -- Nothing goes on to the next block, and some that only this enters
      -- are further down: those are next (not one that tests: what it goes
      -- on to would stay behind)
      o : _ | bStart o `notElem` succsOf (bTerm b), case bTerm b of { TTSwitch _ _ -> False; _ -> True }
            , mine@(_ : _) <- [ x | x <- rest, bStart x `elem` succsOf (bTerm b), entering x == [i], ends (bTerm x) ]
            -> Just (a ++ mine ++ [ x | x <- rest, bStart x `notElem` map bStart mine ])
      o : _ | e : _ <- [ q | q <- sort (concatMap entering over), q > i + length over ]
            , (b', c) <- splitAt (e - i - length over) (drop (length over) rest)
            , x : _ <- reverse b', goesTo (bStart o) (bTerm x) -> Just (a ++ b' ++ over ++ c)
      _ -> Nothing
      where
        at = M.fromList (zip (map bStart order) [0 :: Int ..])
        (a, rest) = splitAt (i + 1) order
        over = takeWhile (all (> i) . entering) rest
        entering o = [ q | p <- M.findWithDefault [] (bStart o) preds, Just q <- [M.lookup p at] ]
    ends t = case t of { TTRet _ -> True; TTGoto _ -> True; _ -> False }
    -- (a switch may enter them anywhere)
    goesTo o t = case t of { TTSwitch _ _ -> True; _ -> o `elem` succsOf t }
