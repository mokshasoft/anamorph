-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | What nobody has said yet about an image: asked of its C and the notes,
-- so that it is never out of date.
module Disasm.Decompile.Todo
  ( Want(..)
  , Open(..)
  , Kind(..)
  , todo
  ) where

import           Data.List (sortOn)
import qualified Data.Map.Strict as M
import           Data.Ord (Down(Down))
import qualified Data.Set as S
import           Disasm.Decompile
  ( Decl(dcItem, dcName)
  , Printed(prBody, prDecls, prEntry, prName, prNames, prVars)
  )
import           Disasm.Decompile.Modules (common, homes)
import           Disasm.Notes
  ( FuncNote(fnComment, fnName, fnSkips, fnVars)
  , GlobalNote(gnComment, gnName, gnType)
  , Item(OfFunc, OfGlobal, OfStruct)
  , Notes(nFiles, nFuncs, nGlobals, nSkips, nStructs, nUnclear)
  , noFunc
  , noGlobal
  )
import           Numeric (showHex)

-- | What a thing lacks; or that it is marked as not understood.
data Want = Name | File | Type | Comment | Unclear
  deriving (Eq, Show, Enum, Bounded)

data Kind = Function | Variable | Global | Struct
  deriving (Eq, Show, Enum, Bounded)

-- | A thing that lacks it: what it is, what it is called now (as the
-- commands take it), where it is, how many lines of C a function is, how
-- many functions use it, whether it is a variable of a function that has no
-- name itself, and the comment of a thing that is not understood.
data Open = Open { opKind :: !Kind, opName :: !String, opAt :: !(Maybe Integer), opLines :: !(Maybe Int), opUses :: !Int
                 , opUnread :: !Bool, opSays :: !(Maybe String) }
  deriving (Eq, Show)

-- | What lacks it, the most used first; of one module, or of all.
--
-- A variable of a function that has no name comes after all else: nobody has
-- read that function yet. A global or a struct lacks a file only where several
-- modules use it, as it else goes to the one that does.
todo :: Notes -> [Printed] -> Want -> Maybe FilePath -> [Open]
todo notes ps want only = sortOn (\o -> (opUnread o, Down (opUses o), opName o)) $ if want == Unclear then unclear else
  [ Open Function (prName p) (Just (toInteger (prEntry p))) (Just (length (lines (prBody p)))) (uses p) False Nothing | p <- functions, lacks p ]
  ++ [ Open Variable (prName p ++ ":" ++ v) Nothing Nothing 1 (fnName f == Nothing) Nothing
     | want == Name, p <- functions, let f = note p
     , v <- prVars p, v `M.notMember` fnVars f, v `S.notMember` fnSkips f ]
  ++ [ Open Global n (Just a) Nothing (length us) False Nothing | (a, (n, us)) <- M.toList globals, OfGlobal a `S.notMember` nSkips notes
     , inModule (OfGlobal a), let g = M.findWithDefault noGlobal a (nGlobals notes)
     , case want of { Name -> gnName g == Nothing; Type -> gnType g == Nothing; Comment -> gnComment g == Nothing; File -> shared (OfGlobal a); Unclear -> False } ]
  ++ [ Open Struct n Nothing Nothing (length [ () | p <- ps, n `S.member` prNames p ]) False Nothing
     | want == File, n <- M.keys (nStructs notes), OfStruct n `S.notMember` nSkips notes, inModule (OfStruct n), shared (OfStruct n) ]
  where
    unclear =
      [ Open Function (prName p) (Just (toInteger (prEntry p))) (Just (length (lines (prBody p)))) (uses p) False (fnComment (note p))
      | p <- ps, OfFunc (prEntry p) `S.member` nUnclear notes, maybe True (\m -> M.lookup (OfFunc (prEntry p)) (nFiles notes) == Just m) only ]
      ++ [ Open Global (maybe n id (gnName g)) (Just a) Nothing (length us) False (gnComment g)
         | OfGlobal a <- S.toList (nUnclear notes), inModule (OfGlobal a), let g = M.findWithDefault noGlobal a (nGlobals notes)
         , let (n, us) = M.findWithDefault ("g_" ++ showHex a "", S.empty) a globals ]
      ++ [ Open Struct n Nothing Nothing (length [ () | p <- ps, n `S.member` prNames p ]) False Nothing
         | OfStruct n <- S.toList (nUnclear notes), inModule (OfStruct n) ]
    functions = [ p | p <- ps, OfFunc (prEntry p) `S.notMember` nSkips notes, maybe True (\m -> M.lookup (OfFunc (prEntry p)) (nFiles notes) == Just m) only ]
    note p = M.findWithDefault noFunc (prEntry p) (nFuncs notes)
    lacks p = case want of
      Name    -> fnName (note p) == Nothing
      Comment -> fnComment (note p) == Nothing
      File    -> OfFunc (prEntry p) `M.notMember` nFiles notes
      Type    -> False
      Unclear -> False
    used = M.fromListWith (+) [ (n, 1 :: Int) | p <- ps, n <- S.toList (prNames p) ]
    uses p = M.findWithDefault 1 ("sub_" ++ showHex (prEntry p) "") used - 1   -- (its own text has it too)
    -- (one global can have several names in the C, by how it is accessed)
    globals = M.fromListWith (\(n, x) (m, y) -> (min n m, S.union x y))
      [ (a, (dcName d, S.singleton (prEntry p))) | p <- ps, d <- prDecls p, Just (OfGlobal a) <- [dcItem d] ]
    homeOf = M.fromList [ (i, m) | (m, d) <- M.elems (homes notes ps), Just i <- [dcItem d] ]
    shared i = M.lookup i homeOf == Just common
    inModule i = maybe True (\m -> M.lookup i homeOf == Just m) only
