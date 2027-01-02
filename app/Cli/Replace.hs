-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | One function of an image replaced by one in C; the rest stays as it
-- is, bit for bit.
--
-- The new one goes over the original if it fits in what is only the
-- original's, and else to space that the user says is free, with a jump
-- where the original started. Whatever is not certain to work is refused:
-- nothing is written then.
module Cli.Replace
  ( Order(..)
  , replace
  ) where

import           Cli.Analysis (Analysed(anImage, anIsa, anReady), anProgram)
import           Control.Monad (filterM, forM_, when)
import qualified Data.ByteString as BS
import           Data.Char (isSpace)
import           Data.List (dropWhileEnd, intercalate)
import qualified Data.Map.Strict as M
import           Data.Maybe (fromMaybe, isJust, isNothing)
import qualified Data.Set as S
import           Data.Word (Word16, Word64)
import           Disasm.Checksum
  ( Checksum(ckAt, ckFrom, ckKind, ckSize)
  , checksumOf
  , keptIn
  , kindName
  , rewriteAll
  , stored
  )
import           Disasm.Core
  ( AddressUnit(ByteAddressed, WordAddressed)
  , Build(Build, blAt, blByLink, blEntry, blFlags, blKeeps, blSource, blSymbols)
  , Builder(bdByLink, bdHint, bdJump, bdKeeps, bdSteps)
  , Endian(BigEndian, LittleEndian)
  , Image(imgRead)
  , Isa(isaBuild, isaEndian, isaSem, isaUnit)
  , semRegs
  )
import           Disasm.Decompile
  ( Form(AsC)
  , Printed(prEntry, prInImage, prName, prProto, prVia)
  , declaredPointers
  , decompileFrom
  , frontOfReady
  , functionsOf
  , plainProto
  )
import           Disasm.Decompile.Place
  ( Fit(Fit, ftKeeps, ftLinks)
  , declaredAs
  , defined
  , replaceable
  , room
  )
import           Disasm.Decompile.Program (Program(pCalls), callersOf, sigOf)
import           Disasm.Decompile.Rename (identifiers)
import           Disasm.Elf (Loaded(ldAt, ldUnits, ldWritable), functionSymbols, loaded)
import           Disasm.Image (Copy(cpFrom, cpSize, cpTo))
import           Disasm.Notes (FuncNote(fnName), GlobalNote(gnName), Notes(nFuncs, nGlobals))
import           Disasm.Notes.Edit (Thing(Global), resolve)
import           Numeric (showHex)
import           System.Directory
  ( createDirectoryIfMissing
  , doesFileExist
  , makeAbsolute
  , removeFile
  )
import           System.Exit (ExitCode(ExitFailure, ExitSuccess))
import           System.FilePath ((<.>), (</>), takeDirectory)
import           System.Process (CreateProcess(cwd), proc, readCreateProcessWithExitCode)

data Order = Order
  { orEntry  :: !Word64
  , orSource :: !FilePath
  , orOut    :: !FilePath
  , orFree   :: !(Maybe (Word64, Word64))   -- ^ where there is space, and how many units
  , orFlags  :: ![String]                   -- ^ for the compiler
  }

-- | Given the image's file, where it starts, what is copied in it and the
-- checksums it keeps. Says what it did, or why it did nothing.
replace :: Analysed -> FilePath -> Word64 -> [Copy] -> [Checksum] -> Notes -> Order -> IO (Either String [String])
replace an file base copies sums notes o = do
  source <- readFile (orSource o)
  flags <- mapM absolute (orFlags o)
  path <- makeAbsolute (orSource o)
  seen <- withIncludes [ d | '-' : 'I' : d@(_ : _) <- flags ] path
  let work = orOut o <.> "build"
      isa = anIsa an
      img = anImage an
      prog = anProgram an
      entry0 = orEntry o
      names = identifiers source
      given a = fnName =<< M.lookup a (nFuncs notes)
      own = [ n | n <- maybe id (:) (given (orEntry o)) ["sub_" ++ hex (orEntry o)], n `S.member` names ]
      functions = [ (n, a, True) | a <- functionsOf prog, a /= orEntry o, n <- maybe id (:) (given a) ["sub_" ++ hex a], n `S.member` names ]
      globals = M.toList (M.fromList [ (n, fromInteger a) | n <- S.toList names ++ [ n | g <- M.elems (nGlobals notes), Just n <- [gnName g], n `S.member` names ]
                                                         , Right (Global a) <- [resolve notes n] ])
      build b entry (Fit links keeps) text at = do
        createDirectoryIfMissing True work
        -- (its lines are the source's, and so are its includes)
        own' <- makeAbsolute (work </> "source.c")
        when (isJust text) $ writeFile own' ("#line 1 \"" ++ path ++ "\"\n" ++ fromMaybe "" text)
        old <- doesFileExist (work </> "out")
        when old $ removeFile (work </> "out")
        let (fs, steps) = bdSteps b Build { blSource = if isJust text then own' else path
                                          , blFlags = [ "-I" ++ takeDirectory path | isJust text ] ++ flags, blEntry = entry, blAt = at
                                          , blByLink = [ (n, a, k) | (n, a, _) <- functions, Just k <- [lookup a links] ]
                                          , blKeeps = keeps
                                          , blSymbols = [ f | f@(_, a, _) <- functions, isNothing (lookup a links) ] ++ [ (n, a, False) | (n, a) <- globals ] }
        forM_ fs $ \(n, t) -> writeFile (work </> n) t
        ran <- runAll work steps
        case ran of
          Left e   -> pure (Left (fromMaybe e (bdHint b e)))
          Right () -> do
            out <- BS.readFile (work </> "out")
            -- (what the linker added: the compiler's helpers, and the function
            -- itself where something comes first that keeps registers)
            let first = (if null keeps then "" else "kept_") ++ entry
                added = [ (n, a) | (n, a) <- functionSymbols out, n /= first, a >= at ]
            pure ((\us -> (us, added)) <$> (loaded (isaUnit isa) out >>= inOnePiece at))
      space = maybe 0 (\sem -> room isa sem prog img (orEntry o)) (isaSem isa)
      checked = do
        b <- maybe (Left "it is not known how C is built for this CPU") Right (isaBuild isa)
        sem <- maybe (Left "not for this CPU") Right (isaSem isa)
        -- (what it and its callers call is all that is asked about)
        let near = entry0 : callersOf prog entry0
        (_, ps) <- decompileFrom (anReady an) (frontOfReady isa img (anReady an)) AsC isa img notes (S.toList (S.fromList (near ++ concat [ M.findWithDefault [] f (pCalls prog) | f <- near ])))
        fit <- replaceable isa sem prog (declaredPointers ps) (concat [ prVia p | p <- ps, prEntry p == orEntry o ]) img (orEntry o)
        when (not (null (ftLinks fit) || bdByLink b)) $ Left "it calls by the link register, as C does not"
        when (not (null (ftKeeps fit) || bdKeeps b (ftKeeps fit))) $ Left ("it is called, or calls, in a way C has no words for: a caller keeps " ++ intercalate ", " (ftKeeps fit) ++ " across the call")
        entry <- case own of
          n : _ -> Right n
          []    -> Left (orSource o ++ " has no function " ++ maybe "" (++ " or ") (given (orEntry o)) ++ "sub_" ++ hex (orEntry o))
        -- (the registers it takes and gives back are the image's: C with
        -- another prototype is compiled to pass them otherwise)
        sameProto entry [ p | p <- ps, prEntry p == orEntry o ]
        sameCallees sem ps
        written <- readAs entry [ p | p <- ps, prEntry p == orEntry o ]
        pure (b, entry, fit, written)
      -- A frame that is a part of the program's stack (`stack_sp`) is an
      -- array of its own here: the image has the machine's stack only.
      readAs entry ours
        | "stack_sp" `S.notMember` names = Right Nothing
        | p : _ <- ours = case prInImage p of
            Left why -> Left why
            Right frame
              | Just t <- withFrame entry frame source -> Right (Just t)
              | otherwise -> Left (orSource o ++ ": it uses stack_sp, which no image has, and does not declare it in " ++ entry ++ " as the C printed of it does")
        | otherwise = Right Nothing
      sameProto entry ours = case (defined entry source, [ q | p <- ours, l <- prProto p, Just q <- [defined (prName p) l] ]) of
        (Just theirs, mine : _)
          | theirs /= mine -> Left (orSource o ++ " defines " ++ shown entry theirs ++ ", and the image's is " ++ shown entry mine)
        (Nothing, _ : _) -> Left (orSource o ++ ": its " ++ entry ++ " is not defined as \"type name(type, ...)\" on one line, so its prototype is not known")
        _ -> Right ()
      shown n (r, as) = r ++ " " ++ n ++ "(" ++ intercalate ", " as ++ ")"
      -- (the functions it calls are declared to the compiler as the image
      -- has them, where it matters to how a call is made: 'declaredAs')
      sameCallees sem ps = either (Left . ((orSource o ++ " ") ++)) Right $ declaredAs (semRegs sem) seen
        [ (n, mine) | (n, a, _) <- functions
                    , mine : _ <- [ [ unlines (prProto p) | p <- ps, prEntry p == a, prName p == n ]
                                    ++ [ plainProto (semRegs sem) n s | Just s <- [sigOf prog a] ] ] ]
  case checked of
    Left e -> pure (Left e)
    Right (b, entry, fit, written) -> do
      here <- build b entry fit written (orEntry o)
      case here of
        -- (what cannot be there, by its alignment, may be in the free space)
        Left e | Nothing <- orFree o -> pure (Left e)
        Right (new, added)
          | size new <= space -> write isa [(orEntry o, new)] added (what new ++ ", over the original (" ++ show space ++ ")")
          | Nothing <- orFree o -> pure (Left (what new ++ ", and there is room for " ++ show space ++ ": say where there is free space, --free ADDRESS:SIZE"))
        _ | Just (at, n) <- orFree o -> do
              there <- build b entry fit written at
              let jump = bdJump b (orEntry o) at
              case there of
                Left e -> pure (Left e)
                Right (moved, added)
                  | size moved > n -> pure (Left (what moved ++ ", and " ++ show n ++ " are free"))
                  | taken at (size moved) -> pure (Left ("0x" ++ hex at ++ " is not free: there is code or data"))
                  | Just j <- jump, size j <= space -> write isa [(orEntry o, j), (at, moved)] added (what moved ++ ", at 0x" ++ hex at ++ ", with a jump to it")
                  | otherwise -> pure (Left "there is no room for a jump to it")
  where
    what new = show (size new) ++ " units"
    size :: [a] -> Word64
    size = fromIntegral . length
    -- (erased, or filled with 0)
    taken at n = not (any (\v -> all ((== Just v) . imgRead (anImage an)) [at .. at + n - 1]) [0, 0xFF, 0xFFFF])
    write isa parts added how = do
      bytes <- BS.readFile file
      let layout = (base, isaUnit isa, isaEndian isa)
          -- (a checksum that is wrong before is a wrong note)
          right c = do
            was <- stored layout c bytes
            is <- checksumOf layout c bytes
            if was == is then Right () else Left ("the image keeps 0x" ++ hex was ++ " at 0x" ++ hex (ckAt c) ++ ", and the " ++ kindName (ckKind c)
                                                  ++ " of 0x" ++ hex (ckFrom c) ++ " to 0x" ++ hex (ckFrom c + ckSize c - 1) ++ " is 0x" ++ hex is ++ ": the note is wrong")
          -- (new code over one would be changed by it, and run)
          clear (a, us) = case [ c | c <- sums, keptIn layout c a (size us) ] of
            c : _ -> Left ("the checksum at 0x" ++ hex (ckAt c) ++ " is where the new code goes")
            []    -> Right (a, us)
      case mapM_ right sums >> mapM (\p -> place p >>= clear) parts >>= foldr (\p r -> r >>= patch isa p) (Right bytes) >>= rewriteAll layout sums of
        Left e -> pure (Left e)
        Right new -> do
          BS.writeFile (orOut o) new
          pure (Right (("sub_" ++ hex (orEntry o) ++ ": " ++ how)
                       : [ "changed: 0x" ++ hex a ++ " to 0x" ++ hex (a + size us - 1) | (a, us) <- parts ]
                       ++ [ "with " ++ n ++ " at 0x" ++ hex a ++ " (the compiler's)" | (n, a) <- added ]
                       ++ [ "checksum at 0x" ++ hex (ckAt c) ++ ": " ++ kindName (ckKind c) ++ " 0x" ++ hex v
                          | c <- sums, Right v <- [stored layout c new] ]
                       ++ [ "(no checksum in the notes: if the image keeps one, it is wrong now)" | null sums ]))
    -- where the image has what runs there
    place (a, us) = case [ c | c <- copies, a >= cpTo c, a + size us <= cpTo c + cpSize c ] of
      c : _ -> Right (a - cpTo c + cpFrom c, us)
      []    -> if a < base then Left "not in the image" else Right (a, us)
    patch :: Isa -> (Word64, [Word16]) -> BS.ByteString -> Either String BS.ByteString
    patch isa (a, us) old
      | off + BS.length new > BS.length old = Left "not in the image"
      | otherwise = Right (BS.concat [BS.take off old, new, BS.drop (off + BS.length new) old])
      where
        (off, new) = case isaUnit isa of
          ByteAddressed -> (fromIntegral (a - base), BS.pack (map fromIntegral us))
          WordAddressed _ -> (2 * fromIntegral (a - base), BS.pack (concatMap halves us))
        halves u = let (h, l) = (fromIntegral (u `div` 256), fromIntegral (u `mod` 256)) in case isaEndian isa of { BigEndian -> [h, l]; LittleEndian -> [l, h] }
    absolute f = case f of
      '-' : 'I' : d@(_ : _) -> ("-I" ++) <$> makeAbsolute d
      _ -> pure f
    hex n = showHex n ""

-- | A C text where one function has a frame of its own: the lines of its
-- definition that declare the program's stack, each changed to one line.
-- Nothing if they are not there.
withFrame :: String -> (String, String) -> String -> Maybe String
withFrame entry (array, pointer) t = case break defines (lines t) of
  (before, d : more) ->
    let (body, after) = break (== "}") more
    in (\b -> unlines (before ++ d : b ++ after)) <$> (one "stack_[];" array body >>= one "stack_sp;" pointer)
  _ -> Nothing
  where
    defines l = entry `S.member` identifiers l && take 1 (reverse (trimmed l)) /= ";" && take 1 l `notElem` [" ", "#", "/"]
    trimmed = dropWhileEnd isSpace
    one what is ls = case break (declares what) ls of
      (before, l : after) -> Just (before ++ (takeWhile isSpace l ++ is) : after)
      _ -> Nothing
    declares what l = case words (trimmed l) of
      "extern" : ws@(_ : _) -> last ws == what
      _ -> False

-- | The text of a C file and of the files it includes with quotes, each
-- found beside the file that includes it or in one of these directories.
withIncludes :: [FilePath] -> FilePath -> IO String
withIncludes dirs = go (8 :: Int) S.empty
  where
    go depth done f
      | depth == 0 || f `S.member` done = pure ""
      | otherwise = do
          t <- readFile f
          more <- mapM (\i -> do
                          there <- filterM doesFileExist [ d </> i | d <- takeDirectory f : dirs ]
                          case there of
                            g : _ -> go (depth - 1) (S.insert f done) g
                            []    -> pure "")
                       [ i | l <- lines t, Just i <- [included l] ]
          pure (unlines (t : more))
    included l = case words (map (\c -> if c == '#' then ' ' else c) (dropWhile isSpace l)) of
      "include" : ('"' : i) : _ | not (null i), last i == '"' -> Just (init i)
      _ -> Nothing

-- | The units from that address on, if that is all there is. Variables of
-- its own would have no place in the image's RAM.
inOnePiece :: Word64 -> [Loaded] -> Either String [Word16]
inOnePiece at ls
  | any ldWritable ls = Left "it has variables of its own (static, or not in the image): there is no place for them"
  | null ls = Left "the linker put it elsewhere"
  -- (what runs from the entry on is what the linker put there: a gap before
  -- the first unit would run as code, as whatever fills it)
  | start /= at = Left ("the linker put it at 0x" ++ showHex start "" ++ ", not at 0x" ++ showHex at "")
  | otherwise = Right (go at (M.toList (M.fromList [ (ldAt l, ldUnits l) | l <- ls ])))
  where
    start = minimum (map ldAt ls)
    go _ [] = []
    go a ((b, us) : more) = replicate (fromIntegral (b - a)) 0 ++ us ++ go (b + fromIntegral (length us)) more

runAll :: FilePath -> [[String]] -> IO (Either String ())
runAll _ [] = pure (Right ())
runAll work (c : more) = case c of
  [] -> runAll work more
  cmd : args -> do
    (code, out, err) <- readCreateProcessWithExitCode (proc cmd args) { cwd = Just work } ""
    case code of
      ExitSuccess   -> runAll work more
      ExitFailure _ -> pure (Left (intercalate "\n" [unwords c, out ++ err]))
