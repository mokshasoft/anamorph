-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | CLI: what a person knows about an image ("Disasm.Notes"), kept in a
-- file next to it, @NAME.anamorph.toml@.
--
--   anamorph init FILE.anamorph.toml <isa> <image.bin> --base 0xHEX
--   anamorph show THING...                  a function's C, with the notes
--   anamorph name THING NAME                "" takes a name away
--   anamorph comment THING TEXT
--   anamorph type GLOBAL TYPE               u16, i32, struct NAME[COUNT], struct NAME *
--   anamorph type FUNCTION:VARIABLE TYPE    struct NAME *
--   anamorph struct NAME SIZE OFFSET:TYPE:FIELD...
--   anamorph orphans                        entries nothing in the image matches
--
-- The file is the one @*.anamorph.toml@ here, or the one after --notes.
module Cli.Notes
  ( main
  , commands
  , loadNotes
  , refusal
  ) where

import           Control.Monad (forM_, unless, when)
import           Data.Char (isDigit, toLower)
import           Data.List (isPrefixOf, isSuffixOf)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import           Data.Word (Word64)
import           Disasm.Core
  ( AddressUnit(ByteAddressed, WordAddressed)
  , Image
  , Isa(isaEndian, isaSem, isaUnit)
  , semRegs
  )
import           Disasm.Decompile
  ( Printed(prEntry, prNames, prRefused, prText)
  , decompileNoted
  , functionsOf
  )
import           Disasm.Decompile.Rename (Refused(refNew, refOld, refWhy))
import           Disasm.IR (RegModel(rmRegs))
import           Disasm.Image (loadImage)
import           Disasm.Notes
  ( Field(Field)
  , FuncNote(fnTypes, fnVars)
  , Notes(nFuncs, nGlobals)
  , Struct(Struct)
  , noNotes
  , readScalar
  )
import           Disasm.Notes.Edit
  ( Thing(Func, Var)
  , resolve
  , setComment
  , setName
  , setStruct
  , setType
  )
import           Disasm.Notes.File
  ( ImageRef(ImageRef, irBase, irFile, irIsa)
  , NotesFile(NotesFile, nfImage, nfNotes)
  , parseNotes
  , renderNotes
  )
import           Disasm.Registry (lookupIsa)
import           Numeric (readHex, showHex)
import           System.Directory (doesFileExist, listDirectory, renameFile)
import           System.Exit (exitFailure)
import           System.FilePath ((</>), takeDirectory)
import           System.IO
  ( IOMode(ReadMode, WriteMode)
  , hGetContents'
  , hPutStr
  , hPutStrLn
  , hSetEncoding
  , stderr
  , utf8
  , withFile
  )

commands :: [String]
commands = ["init", "show", "name", "comment", "type", "struct", "orphans"]

main :: String -> [String] -> IO ()
main "init" [path, isa, image, "--base", b] = do
  exists <- doesFileExist path
  when exists $ die (path ++ " exists")
  unless (".anamorph.toml" `isSuffixOf` path) $ die "the file's name must end in .anamorph.toml"
  base <- orDie (number b)
  let f = NotesFile (ImageRef image isa (fromInteger base)) noNotes
  _ <- openImage path f
  save path f
main cmd args0 = do
  (path, args) <- notesPath args0
  f <- loadNotes path
  let notes = nfNotes f
      image = openImage path f
      keep n = save path f { nfNotes = n }
  case (cmd, args) of
    ("show", _ : _) -> do
      fs <- mapM (function notes) args
      (isa, img) <- image
      printed <- orDie (decompileNoted isa img notes fs)
      forM_ printed $ \p -> putStr (prText p) >> mapM_ (hPutStrLn stderr . refusal) (prRefused p)
    ("name", [what, new]) -> do
      thing <- orDie (resolve notes what)
      (isa, img) <- image
      n <- orDie (setName (maybe S.empty (M.keysSet . rmRegs . semRegs) (isaSem isa)) thing new notes)
      -- a function's own names are checked against its text
      case thing of
        Var a v | not (null new) -> do
          ps <- orDie (decompileNoted isa img n [a])
          forM_ ps $ \p -> do
            unless (v `S.member` prNames p) $ die ("no variable " ++ v ++ " in that function")
            forM_ [ r | r <- prRefused p, refOld r == v ] (die . refusal)
        _ -> pure ()
      keep n
    ("comment", [what, text]) -> orDie (resolve notes what >>= \t -> setComment t text notes) >>= keep
    ("type", [what, text]) -> do
      (isa, img) <- image
      thing <- orDie (resolve notes what)
      n <- orDie (setType (unitOf isa) thing text notes)
      case thing of
        Var a v | not (null text) -> do
          ps <- orDie (decompileNoted isa img n [a])
          forM_ ps $ \p -> unless (v `S.member` prNames p) $ die ("no variable " ++ v ++ " in that function")
        _ -> pure ()
      keep n
    ("struct", name : size : fields) -> do
      (isa, _) <- image
      orDie (Struct <$> number size <*> mapM field fields >>= \s -> setStruct (unitOf isa) name s notes) >>= keep
    ("orphans", []) -> do
      (isa, img) <- image
      orphans isa img notes
    _ -> die ("usage: anamorph " ++ cmd ++ " ... (see anamorph without arguments)")

function :: Notes -> String -> IO Word64
function notes s = orDie (resolve notes s) >>= \t -> case t of
  Func a -> pure a
  _      -> die (s ++ " is not a function")

-- | Entries whose key is not there: a function the analysis does not find,
-- a variable its function does not use, a global no function mentions.
-- And the names that could not be given, with the reason.
orphans :: Isa -> Image -> Notes -> IO ()
orphans isa img notes = do
  let found = functionsOf isa img []
      known = S.fromList found
      noted = [ a | a <- M.keys (nFuncs notes), a `S.notMember` known ]
  printed <- orDie (decompileNoted isa img notes found)
  let byEntry = M.fromList [ (prEntry p, p) | p <- printed ]
      used = S.unions (map prNames printed)
      usedAt = S.fromList [ a | i <- S.toList used, (_, '_' : h) <- [break (== '_') i], [(a, more)] <- [readHex h], null more || "_" `isPrefixOf` more ]
  forM_ noted $ \a -> putStrLn ("no such function: 0x" ++ showHex a "")
  forM_ (M.toList (nFuncs notes)) $ \(a, f) -> forM_ (M.lookup a byEntry) $ \p ->
    forM_ [ v | v <- S.toList (S.union (M.keysSet (fnVars f)) (M.keysSet (fnTypes f))), v `S.notMember` prNames p ] $ \v ->
      putStrLn ("no such variable: " ++ v ++ " in sub_" ++ showHex a "")
  forM_ [ a | a <- M.keys (nGlobals notes), a `S.notMember` usedAt ] $ \a ->
    putStrLn ("no function uses the global at 0x" ++ showHex a "")
  forM_ printed $ \p -> forM_ (prRefused p) $ \r ->
    putStrLn ("in sub_" ++ showHex (prEntry p) "" ++ ": " ++ refusal r)

refusal :: Refused -> String
refusal r = "not renamed: " ++ refOld r ++ " to " ++ refNew r ++ ", " ++ refWhy r

-- | OFFSET:TYPE:NAME
field :: String -> Either String Field
field s = case break (== ':') s of
  (o, ':' : r) | (t, ':' : n) <- break (== ':') r, not (null n) -> Field <$> number o <*> readScalar t <*> pure n
  _ -> Left ("a field is OFFSET:TYPE:NAME, not " ++ s)

number :: String -> Either String Integer
number s = case map toLower s of
  '0' : 'x' : h | [(n, "")] <- readHex h -> Right n
  ds@(_ : _) | all isDigit ds -> Right (read ds)
  _ -> Left ("not a number: " ++ s)

unitOf :: Isa -> Int
unitOf isa = case isaUnit isa of { ByteAddressed -> 8; WordAddressed n -> n }

notesPath :: [String] -> IO (FilePath, [String])
notesPath args = case break (== "--notes") args of
  (a, _ : p : b) -> pure (p, a ++ b)
  (_, [_])       -> die "--notes needs a file"
  _ -> do
    here <- filter (".anamorph.toml" `isSuffixOf`) <$> listDirectory "."
    case here of
      [p] -> pure (p, args)
      []  -> die "no *.anamorph.toml here (anamorph init makes one; --notes FILE names one elsewhere)"
      _   -> die "more than one *.anamorph.toml here: choose one with --notes FILE"

loadNotes :: FilePath -> IO NotesFile
loadNotes path = do
  exists <- doesFileExist path
  unless exists $ die ("no such file: " ++ path)
  text <- withFile path ReadMode (\h -> hSetEncoding h utf8 >> hGetContents' h)
  either (\e -> die (path ++ ": " ++ e)) pure (parseNotes text)

-- | The image the notes are about: its path is relative to their file.
openImage :: FilePath -> NotesFile -> IO (Isa, Image)
openImage path f = case lookupIsa (irIsa ref) of
  Nothing  -> die ("unknown isa: " ++ irIsa ref)
  Just isa -> do
    let file = takeDirectory path </> irFile ref
    exists <- doesFileExist file
    unless exists $ die ("no such image: " ++ file)
    img <- loadImage (isaUnit isa) (isaEndian isa) (irBase ref) file
    pure (isa, img)
  where ref = nfImage f

-- | Written whole or not at all: the notes are somebody's work.
save :: FilePath -> NotesFile -> IO ()
save path f = do
  let new = path ++ ".new"
  withFile new WriteMode (\h -> hSetEncoding h utf8 >> hPutStr h (renderNotes f))
  renameFile new path

orDie :: Either String a -> IO a
orDie = either die pure

die :: String -> IO a
die msg = hPutStrLn stderr msg >> exitFailure
