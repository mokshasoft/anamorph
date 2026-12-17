-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Renaming in printed C: the last step, after the printer.
--
-- The printer gives everything a name that is also its identity
-- (@sub_1234@ is the function at 0x1234, @local_8@ the stack slot 8 below
-- the entry stack pointer, @r3@ a register), so a name chosen by a person
-- replaces exactly that identifier, and no earlier pass knows about it. A
-- renaming here is a consistent one: a name that is already used in the
-- same text, or given twice, is refused ('Refused'), so two things never
-- become one.
module Disasm.Decompile.Rename
  ( Token(..)
  , tokens
  , identifiers
  , Refused(..)
  , rename
  , renameParts
  , namesFrom
  , globalIn
  ) where

import           Data.Char (isDigit)
import           Data.List (isPrefixOf)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import           Data.Word (Word64)
import           Disasm.Notes
  ( FuncNote(fnName, fnVars)
  , GlobalNote(gnName, gnType)
  , Notes(nFuncs, nGlobals)
  , Type(Array, Structs)
  , isPart
  , isStart
  , validName
  )
import           Numeric (readHex)

-- | C text as identifiers and everything else. A member name (after @.@
-- or @->@, or where its struct declares it) is not an identifier: it has
-- its struct's scope.
data Token = Ident !String | Other !String
  deriving (Eq, Show)

-- | Nothing is lost: the tokens' texts in a row are the input.
tokens :: String -> [Token]
tokens = members [] False . go False
  where
    -- the flag: the last thing was a member access
    go _ [] = []
    go m s@(c : cs)
      | "/*" `isPrefixOf` s = let (a, b) = comment (drop 2 s) in Other ("/*" ++ a) : go m b
      | "//" `isPrefixOf` s = let (a, b) = break (== '\n') s in Other a : go m b
      | c == '"' || c == '\'' = let (a, b) = quoted c cs in Other (c : a) : go False b
      | isStart c = let (a, b) = span isPart s in (if m then Other a else Ident a) : go False b
      -- a number takes its letters with it (0x1f, 1u), and its point
      | isDigit c = let (a, b) = span (\x -> isPart x || x == '.') s in Other a : go False b
      | "->" `isPrefixOf` s = Other "->" : go True (drop 2 s)
      | c == '.' = Other "." : go True cs
      | otherwise = Other [c] : go (m && c `elem` " \t\n") cs
    comment s = case s of
      _ | "*/" `isPrefixOf` s -> ("*/", drop 2 s)
      []     -> ("", "")
      c : cs -> let (a, b) = comment cs in (c : a, b)
    quoted q s = case s of
      '\\' : c : cs -> let (a, b) = quoted q cs in ('\\' : c : a, b)
      c : cs | c == q    -> ([c], cs)
             | otherwise -> let (a, b) = quoted q cs in (c : a, b)
      [] -> ("", "")

-- | The names of members where they are declared: the last identifier
-- before the end of a declarator, inside the braces of a struct or union.
-- (The braces around, whether each is one of those; and whether the next
-- opening one is.)
members :: [Bool] -> Bool -> [Token] -> [Token]
members _ _ [] = []
members braces next (t : ts) = case t of
  Ident i | i `elem` ["struct", "union"] -> t : members braces True ts
          | take 1 braces == [True], ends ts -> Other i : members braces False ts
          | otherwise -> t : members braces next ts
  Other "{" -> t : members (next : braces) False ts
  Other "}" -> t : members (drop 1 braces) False ts
  Other o | o `elem` [";", "(", ")", "*"] -> t : members braces False ts
  _ -> t : members braces next ts
  where
    ends (Other o : more) | o `elem` [" ", "\n", "\t"] = ends more
                          | otherwise = o `elem` [";", ",", "["]
    ends _ = False

identifiers :: String -> S.Set String
identifiers s = S.fromList [ i | Ident i <- tokens s ]

-- | A rename that was not made: the old name, the new one, and why.
data Refused = Refused { refOld :: !String, refNew :: !String, refWhy :: !String }
  deriving (Eq, Show)

-- | Rename the identifiers of a text. What is refused keeps its old name.
rename :: M.Map String String -> String -> (String, [Refused])
rename wanted text = let (ts, refused) = renameParts wanted [text] in (concat ts, refused)

-- | The same of a text in parts, each a whole piece of C: one renaming.
renameParts :: M.Map String String -> [String] -> ([String], [Refused])
renameParts wanted texts = (map (concatMap put) parts, refused)
  where
    parts = map tokens texts
    toks = concat parts
    used = S.fromList [ i | Ident i <- toks ]
    memberNames = S.fromList [ o | Other o@(c : _) <- toks, isStart c ]
    macro o = any (`isPrefixOf` o) ["arr_", "rec_"]
    relevant = M.filterWithKey (\o n -> o `S.member` used && o /= n) wanted
    count = M.fromListWith (+) [ (n, 1 :: Int) | n <- M.elems relevant ]
    why o n = case validName n of
      Left e -> Just e
      Right () | n `S.member` used -> Just "already a name here"
               | M.findWithDefault 0 n count > 1 -> Just "given to two things"
               | macro o, n `S.member` memberNames -> Just "a member has that name, and an array is a macro"
               | otherwise -> Nothing
    refused = [ Refused o n w | (o, n) <- M.toList relevant, Just w <- [why o n] ]
    good = M.filterWithKey (\o n -> why o n == Nothing) relevant
    put t = case t of
      Ident i -> M.findWithDefault i i good
      Other o -> o

-- | The renaming the notes ask for, of the names a function's text uses.
-- A global's name is for the variable; other ways the code gets at the
-- same memory are made from it: @x_arr@ for an array that starts there,
-- @x_raw@ for the variable where @x@ is an array of structs, or of numbers.
namesFrom :: Notes -> Word64 -> S.Set String -> M.Map String String
namesFrom notes entry used = M.union vars (M.fromList [ (i, n) | i <- S.toList used, Just n <- [new i] ])
  where
    vars = maybe M.empty fnVars (M.lookup entry (nFuncs notes))
    new i = case break (== '_') i of
      ("sub", '_' : h) | Just (a, "") <- hexAt h -> fnName =<< M.lookup (fromInteger a) (nFuncs notes)
      _ | Just (p, a, more) <- globalIn i, Just g <- M.lookup a (nGlobals notes) -> (++ suffix p (gnType g) ++ more) <$> gnName g
      _ -> Nothing
    suffix p t = case (p, t) of
      ("arr", Just (Array _ _))   -> ""
      ("arr", _)                  -> "_arr"
      ("rec", Just (Structs _ _)) -> ""
      ("rec", _)                  -> "_rec"
      (_, Just (Array _ _))       -> "_raw"
      (_, Just (Structs _ _))     -> "_raw"
      _                           -> ""

-- | The global that a name in printed C is for: how it is accessed, the
-- address, and what follows it in the name.
globalIn :: String -> Maybe (String, Integer, String)
globalIn i = case break (== '_') i of
  (p, '_' : h) | p `elem` ["g", "c", "rom", "arr", "rec"], Just (a, more) <- hexAt h -> Just (p, a, more)
  _ -> Nothing

hexAt :: String -> Maybe (Integer, String)
hexAt h = case readHex h of { [(a, more)] | all (/= ' ') more, take 1 more `elem` ["", "_"] -> Just (a, more); _ -> Nothing }
