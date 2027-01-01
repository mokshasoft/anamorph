-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | The annotation file: 'Notes' as TOML, with the image they are about.
--
-- The tool rewrites the whole file after a change, sorted, so that a
-- change is a small diff. For the same reason a key it does not know is an
-- error when reading: it would be lost when writing. (TOML comments are
-- lost; @comment = "..."@ is for those.)
module Disasm.Notes.File
  ( NotesFile(..)
  , ImageRef(..)
  , parseNotes
  , renderNotes
  ) where

import           Control.Monad (when)
import           Data.Char (isAsciiLower, isAsciiUpper, isControl, isDigit, toLower)
import           Data.List (intercalate)
import qualified Data.Map.Strict as M
import           Data.Maybe (catMaybes)
import qualified Data.Set as S
import qualified Data.Text as Text
import           Data.Word (Word64)
import           Disasm.Checksum
  ( Checksum(Checksum, ckAt, ckFrom, ckKind, ckSize)
  , kindName
  , readKind
  )
import           Disasm.Image (Copy(Copy, cpFrom, cpSize, cpTo))
import           Disasm.Notes
  ( Field(Field, fdName, fdOffset, fdType)
  , FuncNote(FuncNote, fnComment, fnName, fnSkips, fnTypes, fnVars)
  , GlobalNote(GlobalNote, gnComment, gnName, gnType)
  , Item(OfFunc, OfGlobal, OfStruct)
  , Notes(Notes, nFiles, nFuncs, nGlobals, nSkips, nStructs, nUnclear)
  , Struct(Struct, stFields, stSize)
  , Type(Pointer)
  , noFunc
  , noGlobal
  , readScalar
  , readType
  , showScalar
  , showType
  )
import           Numeric (readHex, showHex)
import           Toml
  ( Position(posLine)
  , Table'(MkTable)
  , Value'(Bool', Integer', List', Table', Text')
  , parse
  )

-- | Which image the notes are about: its file (relative to the notes'
-- own), ISA and base address.
-- And which parts of it the program copies before it runs them, and the
-- checksums it keeps of itself.
data ImageRef = ImageRef { irFile :: !FilePath, irIsa :: !String, irBase :: !Word64, irCopies :: ![Copy], irChecksums :: ![Checksum] }
  deriving (Eq, Show)

data NotesFile = NotesFile { nfImage :: !ImageRef, nfNotes :: !Notes }
  deriving (Eq, Show)

type Parsed = Either String
type Val = (Position, Value' Position)

parseNotes :: String -> Parsed NotesFile
parseNotes src = do
  top <- parse (Text.pack src)
  t <- keys "the file" ["image", "function", "global", "struct"] top
  image <- case M.lookup "image" t of
    Nothing -> Left "no [image] table"
    Just v  -> do
      i <- keysOf "[image]" ["file", "isa", "base", "copies", "checksums"] v
      ImageRef <$> (string =<< need "[image]" "file" i) <*> (string =<< need "[image]" "isa" i)
               <*> (fmap fromInteger . natural =<< need "[image]" "base" i)
               <*> maybe (pure []) (\x -> list x >>= mapM copy) (M.lookup "copies" i)
               <*> maybe (pure []) (\x -> list x >>= mapM checksum) (M.lookup "checksums" i)
  funcs <- byAddress t "function" $ \v -> do
    f <- keysOf "a function" ["name", "comment", "var", "type", "file", "skip", "unclear", "skips"] v
    let each k g = maybe (pure M.empty) (\x -> entries x >>= traverse g) (M.lookup k f)
    vars <- each "var" string
    types <- each "type" (\x -> string x >>= at x . pointerTo)
    (,) <$> placed f <*> (FuncNote <$> opt f "name" string <*> opt f "comment" string <*> pure vars <*> pure types
                                  <*> maybe (pure S.empty) (\x -> S.fromList <$> (list x >>= mapM string)) (M.lookup "skips" f))
  globals <- byAddress t "global" $ \v -> do
    g <- keysOf "a global" ["name", "comment", "type", "file", "skip", "unclear"] v
    (,) <$> placed g <*> (GlobalNote <$> opt g "name" string <*> opt g "comment" string <*> opt g "type" (\x -> string x >>= at x . readType))
  structs <- maybe (pure M.empty) entries (M.lookup "struct" t) >>= traverse (\v -> do
    s <- keysOf "a struct" ["size", "fields", "file", "skip", "unclear"] v
    (,) <$> placed s <*> (Struct <$> (natural =<< need "a struct" "size" s) <*> maybe (pure []) (\x -> list x >>= mapM field) (M.lookup "fields" s)))
  let items = [ (OfFunc (fromInteger a), p) | (a, (p, _)) <- M.toList funcs ] ++ [ (OfGlobal a, p) | (a, (p, _)) <- M.toList globals ]
              ++ [ (OfStruct n, p) | (n, (p, _)) <- M.toList structs ]
      -- (an entry that says only where the thing belongs says nothing about it)
      about none = fmap snd . M.filter (\((f, s, u), n) -> n /= none || (f == Nothing && not s && not u))
  pure (NotesFile image (Notes (M.mapKeys fromInteger (about noFunc funcs)) (about noGlobal globals) (fmap snd structs)
                               (M.fromList [ (i, f) | (i, (Just f, _, _)) <- items ]) (S.fromList [ i | (i, (_, True, _)) <- items ])
                               (S.fromList [ i | (i, (_, _, True)) <- items ])))
  where
    placed m = (,,) <$> opt m "file" string <*> (maybe False id <$> opt m "skip" yes) <*> (maybe False id <$> opt m "unclear" yes)
    yes v = case v of { (_, Bool' _ b) -> Right b; _ -> at v (Left "must be true or false") }
    pointerTo s = readType s >>= \t -> case t of { Pointer n -> Right n; _ -> Left "a variable's type is a pointer: struct NAME *" }
    copy v = do
      c <- keysOf "a copy" ["from", "to", "size"] v
      let n k = fromInteger <$> (natural =<< need "a copy" k c)
      Copy <$> n "from" <*> n "to" <*> n "size"
    checksum v = do
      c <- keysOf "a checksum" ["kind", "from", "size", "at"] v
      let n k = fromInteger <$> (natural =<< need "a checksum" k c)
      k <- need "a checksum" "kind" c
      Checksum <$> (string k >>= at k . readKind) <*> n "from" <*> n "size" <*> n "at"
    field v = do
      f <- keysOf "a field" ["offset", "type", "name"] v
      ty <- need "a field" "type" f
      Field <$> (natural =<< need "a field" "offset" f) <*> (string ty >>= at ty . readScalar) <*> (string =<< need "a field" "name" f)

-- | A table's entries by address. Two spellings of one address are two
-- entries for the same thing: an error, not a choice.
byAddress :: M.Map String Val -> String -> (Val -> Parsed a) -> Parsed (M.Map Integer a)
byAddress t key f = do
  es <- maybe (pure M.empty) entries (M.lookup key t)
  kvs <- mapM (\(k, v) -> (,) <$> at v (address k) <*> f v) (M.toList es)
  let m = M.fromList kvs
  when (M.size m /= length kvs) $ Left ("the same address twice under [" ++ key ++ "]")
  pure m

address :: String -> Parsed Integer
address k = case map toLower k of
  '0' : 'x' : h | [(n, "")] <- readHex h -> Right n
  _ -> Left ("not an address (0x...): " ++ k)

at :: Val -> Parsed a -> Parsed a
at (p, _) = either (\e -> Left ("line " ++ show (posLine p) ++ ": " ++ e)) Right

keys :: String -> [String] -> Table' Position -> Parsed (M.Map String Val)
keys what known (MkTable m) = case [ (k, v) | (k, v) <- M.toList t, k `notElem` known ] of
  (k, v) : _ -> at v (Left ("unknown key in " ++ what ++ ": " ++ k))
  []         -> Right t
  where t = M.mapKeys Text.unpack m

keysOf :: String -> [String] -> Val -> Parsed (M.Map String Val)
keysOf what known v = case v of
  (_, Table' _ t) -> keys what known t
  _ -> at v (Left (what ++ " must be a table"))

entries :: Val -> Parsed (M.Map String Val)
entries v = case v of
  (_, Table' _ (MkTable m)) -> Right (M.mapKeys Text.unpack m)
  _ -> at v (Left "must be a table")

need :: String -> String -> M.Map String Val -> Parsed Val
need what k = maybe (Left (what ++ " needs " ++ k)) Right . M.lookup k

opt :: M.Map String Val -> String -> (Val -> Parsed a) -> Parsed (Maybe a)
opt m k f = traverse f (M.lookup k m)

string :: Val -> Parsed String
string v = case v of { (_, Text' _ t) -> Right (Text.unpack t); _ -> at v (Left "must be a string") }

natural :: Val -> Parsed Integer
natural v = case v of { (_, Integer' _ n) | n >= 0 -> Right n; _ -> at v (Left "must be a number, 0 or more") }

list :: Val -> Parsed [Val]
list v = case v of { (p, List' _ xs) -> Right [ (p, x) | x <- xs ]; _ -> at v (Left "must be a list") }

-- | Sorted by address, one blank line between entries; 'parseNotes' reads
-- back the same notes.
renderNotes :: NotesFile -> String
renderNotes (NotesFile image notes) = intercalate "\n" (map unlines (header : concat [structs, globals, funcs]))
  where
    header = ["[image]", "file = " ++ str (irFile image), "isa = " ++ str (irIsa image), "base = " ++ hex (irBase image)]
             ++ (if null (irCopies image) then [] else ["copies = ["] ++ [ "  { from = " ++ hex (cpFrom c) ++ ", to = " ++ hex (cpTo c) ++ ", size = " ++ hex (cpSize c) ++ " }," | c <- irCopies image ] ++ ["]"])
             ++ (if null (irChecksums image) then [] else ["checksums = ["] ++ [ "  { kind = " ++ str (kindName (ckKind c)) ++ ", from = " ++ hex (ckFrom c) ++ ", size = " ++ hex (ckSize c) ++ ", at = " ++ hex (ckAt c) ++ " }," | c <- irChecksums image ] ++ ["]"])
    structs = [ ["[struct." ++ bare n ++ "]", "size = " ++ hex (stSize s), "fields = ["]
                ++ [ "  { offset = " ++ hex (fdOffset f) ++ ", type = " ++ str (showScalar (fdType f)) ++ ", name = " ++ str (fdName f) ++ " }," | f <- stFields s ]
                ++ ["]"] ++ placed (OfStruct n) | (n, s) <- M.toList (nStructs notes) ]
    globals = [ ("[global." ++ hex a ++ "]")
                : catMaybes [line "name" (gnName g), line "comment" (gnComment g), line "type" (showType <$> gnType g)] ++ placed (OfGlobal a)
              | (a, g) <- M.toList (M.union (nGlobals notes) (M.fromList [ (a, noGlobal) | OfGlobal a <- only ])) ]
    funcs = [ ("[function." ++ hex a ++ "]") : catMaybes [line "name" (fnName f), line "comment" (fnComment f)]
              ++ [ "var." ++ bare v ++ " = " ++ str n | (v, n) <- M.toList (fnVars f) ]
              ++ [ "type." ++ bare v ++ " = " ++ str (showType (Pointer n)) | (v, n) <- M.toList (fnTypes f) ]
              ++ [ "skips = [" ++ intercalate ", " (map str (S.toList (fnSkips f))) ++ "]" | not (S.null (fnSkips f)) ]
              ++ placed (OfFunc a)
            | (a, f) <- M.toList (M.union (nFuncs notes) (M.fromList [ (a, noFunc) | OfFunc a <- only ])) ]
    only = M.keys (nFiles notes) ++ S.toList (nSkips notes) ++ S.toList (nUnclear notes)
    placed i = catMaybes [line "file" (M.lookup i (nFiles notes)), if S.member i (nSkips notes) then Just "skip = true" else Nothing
                         , if S.member i (nUnclear notes) then Just "unclear = true" else Nothing]
    line k = fmap (\v -> k ++ " = " ++ str v)
    hex :: Integral a => a -> String
    hex n = "0x" ++ showHex (toInteger n) ""
    bare k | not (null k), all (\c -> isAsciiLower c || isAsciiUpper c || isDigit c || c `elem` "_-") k = k
           | otherwise = str k
    str s = '"' : concatMap esc s ++ "\""
    esc c = case c of
      '"'  -> "\\\""
      '\\' -> "\\\\"
      '\n' -> "\\n"
      _ | isControl c -> "\\u" ++ pad (showHex (fromEnum c) "")
        | otherwise   -> [c]
    pad h = replicate (4 - length h) '0' ++ h
