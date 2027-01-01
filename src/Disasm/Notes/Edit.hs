-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Changes to the notes, as a person asks for them: things are called by
-- the name they print with, the decompiler's or a given one, and are
-- found back as what the notes key them by. A change that would give two
-- things one name in the same scope is refused.
module Disasm.Notes.Edit
  ( Thing(..)
  , resolve
  , setName
  , setComment
  , setType
  , setStruct
  , items
  , setFile
  , setSkip
  , setUnclear
  ) where

import           Control.Monad (unless, when)
import qualified Data.Map.Strict as M
import           Data.Maybe (mapMaybe)
import qualified Data.Set as S
import           Data.Word (Word64)
import           Disasm.Notes
  ( FuncNote(fnComment, fnName, fnSkips, fnTypes, fnVars)
  , GlobalNote(gnComment, gnName, gnType)
  , Item(OfFunc, OfGlobal, OfStruct)
  , Notes(nFiles, nFuncs, nGlobals, nSkips, nStructs, nUnclear)
  , Struct
  , Type(Pointer)
  , checkNotes
  , noFunc
  , noGlobal
  , readModule
  , readType
  , validName
  , validNotes
  )
import           Numeric (readHex, showHex)

-- | A function; a global variable; or a function's variable, by the
-- register or stack slot that holds it.
data Thing = Func !Word64 | Global !Integer | Var !Word64 !String
  deriving (Eq, Show)

-- | What a name stands for: @sub_1234@ or a given function name, @g_8050@
-- (or @c_@, @rom_@) or a given global name, and @function:variable@.
resolve :: Notes -> String -> Either String Thing
resolve notes s = case break (== ':') s of
  (f, ':' : v) -> do
    t <- resolve notes f
    case t of
      Func a -> case [ k | (k, n) <- maybe [] (M.toList . fnVars) (M.lookup a (nFuncs notes)), n == v ] of
        k : _ -> Right (Var a k)
        [] | null v    -> Left "no variable name after the ':'"
           | otherwise -> Right (Var a v)
      _ -> Left (f ++ " is not a function")
  _ | Just a <- from "sub" -> Right (Func (fromInteger a))
    | a : _ <- mapMaybe from ["g", "c", "rom"] -> Right (Global a)
    | a : _ <- [ a | (a, f) <- M.toList (nFuncs notes), fnName f == Just s ] -> Right (Func a)
    | a : _ <- [ a | (a, g) <- M.toList (nGlobals notes), gnName g == Just s ] -> Right (Global a)
    | otherwise -> Left ("nothing is called " ++ s)
  where
    from p = case break (== '_') s of
      (q, '_' : h) | q == p, [(a, "")] <- readHex h -> Just a
      _ -> Nothing

-- | Name a thing (an empty name takes it away). Besides the notes' own
-- names, those in the set are taken: the machine's registers.
setName :: S.Set String -> Thing -> String -> Notes -> Either String Notes
setName taken thing new notes = do
  unless (null new) $ do
    validName new
    when (new `S.member` taken) $ Left (new ++ " is a register")
    case [ what | (what, t) <- others, t /= thing ] of
      what : _ -> Left (new ++ " is already " ++ what)
      []       -> Right ()
  pure $ case thing of
    Func a   -> onFunc a (\f -> f { fnName = name }) notes
    Global a -> onGlobal a (\g -> g { gnName = name }) notes
    Var a v  -> onFunc a (\f -> f { fnVars = M.alter (const name) v (fnVars f) }) notes
  where
    name = if null new then Nothing else Just new
    others =
      [ ("the function sub_" ++ showHex a "", Func a) | (a, f) <- M.toList (nFuncs notes), fnName f == Just new ] ++
      [ ("the global at 0x" ++ showHex a "", Global a) | (a, g) <- M.toList (nGlobals notes), gnName g == Just new ] ++
      [ (v ++ " in " ++ maybe ("sub_" ++ showHex a "") id (fnName f), Var a v)
      | (a, f) <- M.toList (nFuncs notes), inScope a, (v, n) <- M.toList (fnVars f), n == new ]
    -- a function's variables hide a global name from its code
    inScope a = case thing of { Var b _ -> a == b; _ -> True }

setComment :: Thing -> String -> Notes -> Either String Notes
setComment thing text notes = case thing of
  Func a   -> Right (onFunc a (\f -> f { fnComment = c }) notes)
  Global a -> Right (onGlobal a (\g -> g { gnComment = c }) notes)
  Var _ _  -> Left "a comment goes on a function or a global"
  where c = if null text then Nothing else Just text

-- | Give a global a type, or a function's variable the struct it points at
-- (an empty one takes it away), on a machine with address units of so many
-- bits.
setType :: Int -> Thing -> String -> Notes -> Either String Notes
setType unitBits thing text notes = case thing of
  Global a
    | null text -> Right (onGlobal a (\g -> g { gnType = Nothing }) notes)
    | otherwise -> do
        t <- readType text
        validNotes <$> checkNotes unitBits (onGlobal a (\g -> g { gnType = Just t }) notes)
  Var a v
    | null text -> Right (typed a v Nothing)
    | otherwise -> readType text >>= \t -> case t of
        Pointer n -> validNotes <$> checkNotes unitBits (typed a v (Just n))
        _ -> Left "a variable's type is a pointer: struct NAME *"
  Func _ -> Left "a type goes on a global or a variable (FUNCTION:VARIABLE)"
  where typed a v t = onFunc a (\f -> f { fnTypes = M.alter (const t) v (fnTypes f) }) notes

setStruct :: Int -> String -> Struct -> Notes -> Either String Notes
setStruct unitBits name s notes =
  validNotes <$> checkNotes unitBits notes { nStructs = M.insert name s (nStructs notes) }

-- | What can be put in a module by this name: a function, a global or a
-- struct; a global and its struct if they have the same.
items :: Notes -> String -> Either String [Item]
items notes s = case (resolve notes s, [ OfStruct s | M.member s (nStructs notes) ]) of
  (Right (Func a), st)   -> Right (OfFunc a : st)
  (Right (Global a), st) -> Right (OfGlobal a : st)
  (Right (Var _ _), _)   -> Left (s ++ " is a function's variable")
  (Left e, [])           -> Left e
  (Left _, st)           -> Right st

-- | Put things in a module (an empty name takes them out).
setFile :: FilePath -> [Item] -> Notes -> Either String Notes
setFile f is notes
  | null f    = Right notes { nFiles = foldr M.delete (nFiles notes) is }
  | otherwise = readModule f >>= \m -> Right notes { nFiles = foldr (`M.insert` m) (nFiles notes) is }

-- | Leave a thing as the decompiler has it, or not after all.
setSkip :: Bool -> String -> Notes -> Either String Notes
setSkip on s notes = case resolve notes s of
  Right (Var a v) -> Right (onFunc a (\f -> f { fnSkips = change v (fnSkips f) }) notes)
  _               -> (\is -> notes { nSkips = foldr change (nSkips notes) is }) <$> items notes s
  where
    change :: Ord a => a -> S.Set a -> S.Set a
    change = if on then S.insert else S.delete

-- | Mark a function, global or struct as not understood, or take that away.
setUnclear :: Bool -> String -> Notes -> Either String Notes
setUnclear on s notes = (\is -> notes { nUnclear = foldr (if on then S.insert else S.delete) (nUnclear notes) is }) <$> items notes s

-- An entry that says nothing any more is no entry.
onFunc :: Word64 -> (FuncNote -> FuncNote) -> Notes -> Notes
onFunc a f notes = notes { nFuncs = M.alter (keep . f . maybe noFunc id) a (nFuncs notes) }
  where keep x = if x == noFunc then Nothing else Just x

onGlobal :: Integer -> (GlobalNote -> GlobalNote) -> Notes -> Notes
onGlobal a f notes = notes { nGlobals = M.alter (keep . f . maybe noGlobal id) a (nGlobals notes) }
  where keep x = if x == noGlobal then Nothing else Just x
