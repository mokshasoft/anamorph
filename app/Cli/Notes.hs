-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | CLI: what a person knows about an image ("Disasm.Notes"), kept in a
-- file next to it, @NAME.anamorph.toml@.
--
--   anamorph init FILE.anamorph.toml <isa> <image.bin> --base 0xHEX
--   anamorph copy FROM TO SIZE              a part of the image that runs somewhere else
--   anamorph show [--out DIR] [FUNCTION...] its C, with the notes; or of all functions
--   anamorph name THING NAME ...            "" takes a name away
--   anamorph comment THING TEXT ...
--   anamorph type GLOBAL TYPE ...           u16, i32, u8[COUNT], struct NAME[COUNT], struct NAME *
--   anamorph type FUNCTION:VARIABLE TYPE    struct NAME *
--   anamorph struct NAME SIZE OFFSET:TYPE:FIELD...
--   anamorph orphans                        entries nothing in the image matches
--   anamorph rebuild --out DIR --code ADDRESS:SIZE ...   the whole image from its C ("Cli.Rebuild")
--
-- Several things are named in one go, or none of them if one cannot be.
-- With --out each function goes to DIR/0xADDR.c and what they need to DIR/image.h.
--
-- The file is the one @*.anamorph.toml@ here, or the one after --notes.
module Cli.Notes
  ( main
  , commands
  , loadNotes
  , refusal
  , writeOut
  ) where

import           Cli.Analysis
  ( Analysed(anImage, anIsa, anReady)
  , accesses
  , analysed
  , anProgram
  , fronts
  )
import           Cli.Rebuild (Wanted(Wanted, waCode, waFlags, waImage, waKeep), rebuild)
import           Cli.Replace (Order(Order, orFlags, orFree), replace)
import           Control.Monad (foldM, forM_, unless, when)
import qualified Data.ByteString as BS
import           Data.Char (isDigit, toLower)
import           Data.List (intercalate, isPrefixOf, isSuffixOf)
import qualified Data.Map.Strict as M
import           Data.Maybe (listToMaybe)
import qualified Data.Set as S
import           Data.Word (Word64)
import           Disasm.Checksum (Checksum(Checksum), checksumOf, readKind, stored)
import           Disasm.Core
  ( AddressUnit(ByteAddressed, WordAddressed)
  , Isa(isaEndian, isaSem, isaUnit)
  , semRegs
  )
import           Disasm.Decompile
  ( Form(AsC)
  , Printed(prEntry, prNames, prRefused)
  , decompileFrom
  , functionsOf
  , prText
  )
import           Disasm.Decompile.Covered (Covered(cvBy, cvMisfits, cvNoted), covered)
import           Disasm.Decompile.Modules (files)
import           Disasm.Decompile.Rename (Refused(refNew, refOld, refWhy))
import           Disasm.Decompile.Todo
  ( Kind(Variable)
  , Open(opAt, opKind, opLines, opName, opSays, opUnread, opUses)
  , Want(Unclear)
  , todo
  )
import           Disasm.IR (RegModel(rmAddrBits, rmRegs))
import           Disasm.Image (Copy(Copy), loadImage, withCopies)
import           Disasm.Notes
  ( Field(Field)
  , FuncNote(fnTypes, fnVars)
  , GlobalNote(gnName)
  , Item(OfFunc)
  , Notes(nFiles, nFuncs, nGlobals)
  , Struct(Struct)
  , checkNotes
  , noNotes
  , readModule
  , readScalar
  , validNotes
  )
import           Disasm.Notes.Edit
  ( Thing(Func, Global, Var)
  , items
  , resolve
  , setComment
  , setFile
  , setName
  , setSkip
  , setStruct
  , setType
  , setUnclear
  )
import           Disasm.Notes.File
  ( ImageRef(ImageRef, irBase, irChecksums, irCopies, irFile, irIsa)
  , NotesFile(NotesFile, nfImage, nfNotes)
  , parseNotes
  , renderNotes
  )
import           Disasm.Registry (lookupIsa)
import           Numeric (readHex, showHex)
import           System.Directory
  ( createDirectoryIfMissing
  , doesFileExist
  , listDirectory
  , renameFile
  )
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
commands = ["init", "copy", "checksum", "show", "name", "comment", "type", "struct", "file", "todo", "skip", "unclear", "orphans", "replace", "rebuild"]

main :: String -> [String] -> IO ()
main "init" [path, isa, image, "--base", b] = do
  exists <- doesFileExist path
  when exists $ die (path ++ " exists")
  unless (".anamorph.toml" `isSuffixOf` path) $ die "the file's name must end in .anamorph.toml"
  base <- orDie (number b)
  let f = NotesFile (ImageRef image isa (fromInteger base) [] []) noNotes
  _ <- located path f
  save path f
main cmd args0 = do
  (path, args) <- notesPath args0
  f <- loadNotes path
  let notes = nfNotes f
      isaOf = fst <$> located path f
      keep n = save path f { nfNotes = n }
      printed = printedOf path f
      -- a function's own names are checked against its text
      checked n things = do
        ps <- snd <$> printed n (S.toList (S.fromList [ a | (Var a _, new) <- things, not (null new) ]))
        forM_ [ (p, v) | p <- ps, (Var a v, new) <- things, a == prEntry p, not (null new) ] $ \(p, v) -> do
          unless (v `S.member` prNames p) $ die ("no variable " ++ v ++ " in sub_" ++ showHex (prEntry p) "")
          forM_ [ r | r <- prRefused p, refOld r == v ] (die . refusal)
        keep n
  case (cmd, args) of
    ("show", "--out" : dir : what) -> shown f path what >>= \(isa, ps) -> writeOut dir isa notes ps
    ("show", [m]) | Just fs <- inFile notes m, Left _ <- resolve notes m -> do
      (isa, ps) <- printed notes fs
      forM_ [ t | (name, t) <- files isa notes ps, name `elem` [ m' ++ end | Right m' <- [readModule m], end <- [".h", ".c"] ] ] putStr
      forM_ ps $ \p -> mapM_ (hPutStrLn stderr . refusal) (prRefused p)
    ("show", what) -> shown f path what >>= \(_, ps) ->
      forM_ ps $ \p -> putStr (prText p) >> mapM_ (hPutStrLn stderr . refusal) (prRefused p)
    ("name", _ : _) -> do
      isa <- isaOf
      pairs <- orDie (inPairs args)
      let one (n, done) (what, new) = do
            thing <- resolve n what
            n' <- setName (maybe S.empty (M.keysSet . rmRegs . semRegs) (isaSem isa)) thing new n
            pure (n', (thing, new) : done)
      orDie (foldM one (notes, []) pairs) >>= uncurry checked
    ("comment", _ : _) ->
      orDie (inPairs args >>= foldM (\n (what, text) -> resolve n what >>= \t -> setComment t text n) notes) >>= keep
    ("type", _ : _) -> do
      isa <- isaOf
      pairs <- orDie (inPairs args)
      let one (n, done) (what, text) = do
            thing <- resolve n what
            n' <- setType (unitOf isa) thing text n
            pure (n', (thing, text) : done)
      (new, done) <- orDie (foldM one (notes, []) pairs)
      checked new done
      -- (what the code does there only if that is known already: it is asked
      -- for after every type)
      let typed = [ a | (Global a, _ : _) <- done ]
      unless (null typed) $ do
        seen <- analysedFor path f [] >>= accesses True
        mapM_ (hPutStrLn stderr) [ l | c <- hidden isa new (maybe S.empty id seen), cvBy c `elem` typed, l <- hiding new c ]
    ("struct", name : size : fields) -> do
      isa <- isaOf
      orDie (Struct <$> number size <*> mapM field fields >>= \s -> setStruct (unitOf isa) name s notes) >>= keep
    ("file", m : what@(_ : _)) -> do
      isa <- isaOf
      is <- concat <$> mapM (orDie . items notes) what
      -- (checked whole: two modules must not differ by a letter's case)
      orDie (setFile m is notes >>= checkNotes (unitOf isa)) >>= keep . validNotes
    ("skip", "--undo" : what@(_ : _)) -> orDie (foldM (flip (setSkip False)) notes what) >>= keep
    ("skip", what@(_ : _)) -> orDie (foldM (flip (setSkip True)) notes what) >>= keep
    ("unclear", "--undo" : what@(_ : _)) -> orDie (foldM (flip (setUnclear False)) notes what) >>= keep
    ("unclear", what@(_ : _)) -> orDie (foldM (flip (setUnclear True)) notes what) >>= keep
    ("todo", what) | Just (want, counted) <- asked what -> do
      ps <- snd <$> shown f path []
      case want of
        Nothing -> forM_ [minBound .. maxBound] $ \w -> case todo notes ps w Nothing of
          [] -> pure ()
          os -> putStrLn ((if w == Unclear then "not understood" else "without a " ++ word w) ++ ": " ++ intercalate ", "
                  [ show n ++ " " ++ word k ++ (if n == 1 then "" else "s") ++ (if later > 0 then " (" ++ show later ++ " in functions without a name)" else "")
                  | k <- [minBound .. maxBound], let { these = filter ((== k) . opKind) os; n = length these; later = length (filter opUnread these) }, n > 0 ])
        Just (w, kinds, m) -> do
          only <- orDie (traverse readModule m)
          let os = [ o | o <- todo notes ps w only, null kinds || opKind o `elem` kinds ]
          if counted then print (length os)
            else forM_ os $ \o -> putStrLn (unwords ([word (opKind o), opName o] ++ [ "0x" ++ showHex a "" | Just a <- [opAt o] ]
                   ++ [ show n ++ " lines" | Just n <- [opLines o] ] ++ [ "used by " ++ show (opUses o) | opKind o /= Variable ]
                   ++ [ "(its function has no name)" | opUnread o ] ++ [ "/* " ++ t ++ " */" | Just t <- [opSays o] ]))
    ("copy", [from, to, size]) -> do
      c <- orDie (Copy <$> (fromInteger <$> number from) <*> (fromInteger <$> number to) <*> (fromInteger <$> number size))
      let ref = nfImage f
          copies = irCopies ref ++ [c]
      (isa, file) <- located path f
      img <- loadImage (isaUnit isa) (isaEndian isa) (irBase ref) file
      _ <- orDie (withCopies copies img)
      save path f { nfImage = ref { irCopies = copies } }
    ("replace", what : source : "--out" : out : more) -> do
      a <- function notes what
      order <- orDie (options more (Order a source out Nothing []))
      (_, file) <- located path f
      an <- analysedFor path f [a]
      done <- replace an file (irBase (nfImage f)) (irCopies (nfImage f)) (irChecksums (nfImage f)) notes order
      orDie done >>= mapM_ putStrLn
    ("rebuild", "--out" : dir : more) -> do
      wanted <- orDie (rebuilding notes more (Wanted dir (0, 0) [] Nothing []))
      (_, file) <- located path f
      an <- analysedFor path f (waKeep wanted)
      let ref = nfImage f
      done <- rebuild an file (irBase ref) (irCopies ref) (irChecksums ref) notes wanted
      orDie done >>= mapM_ putStrLn
    ("checksum", [kind, from, size, at]) -> do
      c <- orDie (Checksum <$> readKind kind <*> (fromInteger <$> number from) <*> (fromInteger <$> number size) <*> (fromInteger <$> number at))
      let ref = nfImage f
      (isa, file) <- located path f
      bytes <- BS.readFile file
      let layout = (irBase ref, isaUnit isa, isaEndian isa)
      (was, is) <- orDie ((,) <$> stored layout c bytes <*> checksumOf layout c bytes)
      when (was /= is) $ die (at ++ " keeps 0x" ++ showHex was "" ++ ", and the " ++ kind ++ " is 0x" ++ showHex is "" ++ ": not that checksum")
      save path f { nfImage = ref { irChecksums = irChecksums ref ++ [c] } }
    ("orphans", []) -> orphans path f
    _ -> die ("usage: anamorph " ++ cmd ++ " ... (see anamorph without arguments)")

-- | The functions of a module, if there is one.
inFile :: Notes -> String -> Maybe [Word64]
inFile notes s = case readModule s of
  Right m | fs@(_ : _) <- [ a | (OfFunc a, m') <- M.toList (nFiles notes), m' == m ] -> Just fs
  _ -> Nothing

-- | What @todo@ is asked: what lacks what, of which module; whether only how many.
asked :: [String] -> Maybe (Maybe (Want, [Kind], Maybe FilePath), Bool)
asked args = case filter (/= "--count") args of
  [] | not counted -> Just (Nothing, False)
  k : more | w : _ <- [ w | w <- [minBound .. maxBound], word w == k ]
           , (kinds, m) <- span (`elem` map word everyKind) more, length m < 2
    -> Just (Just (w, filter ((`elem` kinds) . word) everyKind, listToMaybe m), counted)
  _ -> Nothing
  where counted = "--count" `elem` args
        everyKind = [minBound .. maxBound] :: [Kind]

word :: Show a => a -> String
word = map toLower . show

-- | [--free ADDRESS:SIZE] [-- FLAGS...]
options :: [String] -> Order -> Either String Order
options args o = case args of
  [] -> Right o
  "--" : flags -> Right o { orFlags = flags }
  "--free" : v : more | (a, ':' : n) <- break (== ':') v -> do
    free <- (,) <$> (fromInteger <$> number a) <*> (fromInteger <$> number n)
    options more o { orFree = Just free }
  x : _ -> Left ("unexpected argument: " ++ x)

-- | --code ADDRESS:SIZE [--keep FUNCTION]... [--image FILE] [-- FLAGS...]
rebuilding :: Notes -> [String] -> Wanted -> Either String Wanted
rebuilding notes args w = case args of
  [] -> Right w
  "--" : flags -> Right w { waFlags = flags }
  "--code" : v : more | (a, ':' : n) <- break (== ':') v -> do
    code <- (,) <$> (fromInteger <$> number a) <*> (fromInteger <$> number n)
    rebuilding notes more w { waCode = code }
  "--image" : out : more -> rebuilding notes more w { waImage = Just out }
  "--keep" : what : more -> resolve notes what >>= \t -> case t of
    Func a -> rebuilding notes more w { waKeep = a : waKeep w }
    _      -> Left (what ++ " is not a function")
  x : _ -> Left ("unexpected argument: " ++ x)

inPairs :: [String] -> Either String [(String, String)]
inPairs (a : b : more) = ((a, b) :) <$> inPairs more
inPairs [a] = Left ("nothing given for " ++ a)
inPairs [] = Right []

-- | The functions asked for, or all.
shown :: NotesFile -> FilePath -> [String] -> IO (Isa, [Printed])
shown f path [] = do
  an <- analysedFor path f []
  printedBy an (nfNotes f) (functionsOf (anProgram an))
shown f path what = mapM (function (nfNotes f)) what >>= printedOf path f (nfNotes f)

printedOf :: FilePath -> NotesFile -> Notes -> [Word64] -> IO (Isa, [Printed])
printedOf path f n fs = analysedFor path f fs >>= \an -> printedBy an n fs

printedBy :: Analysed -> Notes -> [Word64] -> IO (Isa, [Printed])
printedBy an n fs = do
  front <- fronts an fs
  (,) (anIsa an) . snd <$> orDie (decompileFrom (anReady an) front AsC (anIsa an) (anImage an) n fs)

-- | The image, analysed with these functions and those that have notes.
analysedFor :: FilePath -> NotesFile -> [Word64] -> IO Analysed
analysedFor path f fs = do
  (isa, file) <- located path f
  orDie =<< analysed isa (irBase (nfImage f)) (irCopies (nfImage f)) file (fs ++ M.keys (nFuncs (nfNotes f)))

-- | The functions as files ("Disasm.Decompile.Modules").
writeOut :: FilePath -> Isa -> Notes -> [Printed] -> IO ()
writeOut dir isa notes ps = do
  let new = files isa notes ps
  forM_ new $ \(name, text) -> do
    createDirectoryIfMissing True (takeDirectory (dir </> name))
    writeFile (dir </> name) text
  -- (it may be anybody's, so it is not removed)
  old <- filter (\n -> "0x" `isPrefixOf` n && ".c" `isSuffixOf` n && n `S.notMember` S.fromList (map fst new)) <$> listDirectory dir
  unless (null old) $ hPutStrLn stderr ("from before, and not written now: " ++ unwords (map (dir </>) old))
  forM_ ps $ \p -> mapM_ (hPutStrLn stderr . refusal) (prRefused p)

function :: Notes -> String -> IO Word64
function notes s = orDie (resolve notes s) >>= \t -> case t of
  Func a -> pure a
  _      -> die (s ++ " is not a function")

-- | The globals that another one's type covers ("Disasm.Decompile.Covered").
hidden :: Isa -> Notes -> S.Set (Integer, Int) -> [Covered]
hidden isa notes seen = maybe [] (\sem -> covered (unitOf isa) (rmAddrBits (semRegs sem)) notes seen) (isaSem isa)

-- | That in words.
hiding :: Notes -> Covered -> [String]
hiding notes c =
  [ called (cvBy c) ++ "'s type covers " ++ called a ++ ", which has notes of its own" | a <- cvNoted c ]
  ++ [ called (cvBy c) ++ "'s type covers 0x" ++ showHex a "" ++ ", where code reads or writes " ++ show n ++ " bits that are no element or field of it" | (a, n) <- cvMisfits c ]
  where called a = maybe ("the global at 0x" ++ showHex a "") id (gnName =<< M.lookup a (nGlobals notes))

-- | Entries whose key is not there: a function the analysis does not find,
-- a variable its function does not use, a global no function mentions.
-- And the names that could not be given, with the reason.
orphans :: FilePath -> NotesFile -> IO ()
orphans path f = do
  let notes = nfNotes f
  (isa, file) <- located path f
  -- (without those that only the notes say are there)
  an <- orDie =<< analysed isa (irBase (nfImage f)) (irCopies (nfImage f)) file []
  let found = functionsOf (anProgram an)
      noted = [ a | a <- M.keys (nFuncs notes), a `S.notMember` S.fromList found ]
  (_, printed) <- printedBy an notes found
  let byEntry = M.fromList [ (prEntry p, p) | p <- printed ]
      used = S.unions (map prNames printed)
      usedAt = S.fromList [ a | i <- S.toList used, (_, '_' : h) <- [break (== '_') i], [(a, more)] <- [readHex h], null more || "_" `isPrefixOf` more ]
  forM_ noted $ \a -> putStrLn ("no such function: 0x" ++ showHex a "")
  forM_ (M.toList (nFuncs notes)) $ \(a, f) -> forM_ (M.lookup a byEntry) $ \p ->
    forM_ [ v | v <- S.toList (S.union (M.keysSet (fnVars f)) (M.keysSet (fnTypes f))), v `S.notMember` prNames p ] $ \v ->
      putStrLn ("no such variable: " ++ v ++ " in sub_" ++ showHex a "")
  forM_ [ a | a <- M.keys (nGlobals notes), a `S.notMember` usedAt ] $ \a ->
    putStrLn ("no function uses the global at 0x" ++ showHex a "")
  seen <- accesses False an
  mapM_ putStrLn (concatMap (hiding notes) (hidden isa notes (maybe S.empty id seen)))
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
located :: FilePath -> NotesFile -> IO (Isa, FilePath)
located path f = case lookupIsa (irIsa ref) of
  Nothing  -> die ("unknown isa: " ++ irIsa ref)
  Just isa -> do
    let file = takeDirectory path </> irFile ref
    exists <- doesFileExist file
    unless exists $ die ("no such image: " ++ file)
    pure (isa, file)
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
