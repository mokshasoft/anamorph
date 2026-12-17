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
  , Notes(nFiles, nFuncs, nGlobals, nSkips, nStructs)
  , noFunc
  , noGlobal
  )
import           Numeric (showHex)

data Want = Name | File | Type | Comment
  deriving (Eq, Show, Enum, Bounded)

data Kind = Function | Variable | Global | Struct
  deriving (Eq, Show, Enum, Bounded)

-- | A thing that lacks it: what it is, what it is called now (as the
-- commands take it), where it is, how many lines of C a function is, and how
-- many functions use it.
data Open = Open { opKind :: !Kind, opName :: !String, opAt :: !(Maybe Integer), opLines :: !(Maybe Int), opUses :: !Int }
  deriving (Eq, Show)

-- | What lacks it, the most used first; of one module, or of all.
--
-- A variable lacks a name only in a function that has one: before that
-- nobody has read it. A global or a struct lacks a file only where several
-- modules use it, as it else goes to the one that does.
todo :: Notes -> [Printed] -> Want -> Maybe FilePath -> [Open]
todo notes ps want only = sortOn (\o -> (Down (opUses o), opName o)) $
  [ Open Function (prName p) (Just (toInteger (prEntry p))) (Just (length (lines (prBody p)))) (uses p) | p <- functions, lacks p ]
  ++ [ Open Variable (prName p ++ ":" ++ v) Nothing Nothing 1
     | want == Name, p <- functions, let f = note p, fnName f /= Nothing
     , v <- prVars p, v `M.notMember` fnVars f, v `S.notMember` fnSkips f ]
  ++ [ Open Global n (Just a) Nothing (length us) | (a, (n, us)) <- M.toList globals, OfGlobal a `S.notMember` nSkips notes
     , inModule (OfGlobal a), let g = M.findWithDefault noGlobal a (nGlobals notes)
     , case want of { Name -> gnName g == Nothing; Type -> gnType g == Nothing; Comment -> gnComment g == Nothing; File -> shared (OfGlobal a) } ]
  ++ [ Open Struct n Nothing Nothing (length [ () | p <- ps, n `S.member` prNames p ])
     | want == File, n <- M.keys (nStructs notes), OfStruct n `S.notMember` nSkips notes, inModule (OfStruct n), shared (OfStruct n) ]
  where
    functions = [ p | p <- ps, OfFunc (prEntry p) `S.notMember` nSkips notes, maybe True (\m -> M.lookup (OfFunc (prEntry p)) (nFiles notes) == Just m) only ]
    note p = M.findWithDefault noFunc (prEntry p) (nFuncs notes)
    lacks p = case want of
      Name    -> fnName (note p) == Nothing
      Comment -> fnComment (note p) == Nothing
      File    -> OfFunc (prEntry p) `M.notMember` nFiles notes
      Type    -> False
    used = M.fromListWith (+) [ (n, 1 :: Int) | p <- ps, n <- S.toList (prNames p) ]
    uses p = M.findWithDefault 1 ("sub_" ++ showHex (prEntry p) "") used - 1   -- (its own text has it too)
    -- (one global can have several names in the C, by how it is accessed)
    globals = M.fromListWith (\(n, x) (m, y) -> (min n m, S.union x y))
      [ (a, (dcName d, S.singleton (prEntry p))) | p <- ps, d <- prDecls p, Just (OfGlobal a) <- [dcItem d] ]
    homeOf = M.fromList [ (i, m) | (m, d) <- M.elems (homes notes ps), Just i <- [dcItem d] ]
    shared i = M.lookup i homeOf == Just common
    inModule i = maybe True (\m -> M.lookup i homeOf == Just m) only
