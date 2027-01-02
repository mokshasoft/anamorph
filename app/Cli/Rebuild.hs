-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | A whole image built again from its C: the sources (the functions, the
-- rest of the image as assembler data, a linker script), and, if asked for,
-- the image they make.
--
-- The functions that are there for sure get new code, compiled from their
-- C, in the space that the user says is free. All else keeps its address
-- and its bytes ("Disasm.Rebuild"): data, start-up code, what runs in RAM,
-- and functions that C cannot take the place of, each listed with the
-- reason. Nothing is written as an image that is not, unit for unit, what
-- was planned.
module Cli.Rebuild
  ( Wanted(..)
  , rebuild
  ) where

import           Cli.Analysis (Analysed(anImage, anIsa, anReady), accesses, anProgram, fronts)
import           Cli.Target
  ( Target
        ( tgAssemble, tgCodeBits, tgCompile, tgHeader, tgJump, tgJumpSize, tgKnown, tgLink,
          tgStart, tgTrap )
  , targetOf
  )
import           Control.Monad (foldM, forM_, when)
import           Data.Bits ((.&.), complement)
import qualified Data.ByteString as BS
import           Data.Char (isAlphaNum, isSpace)
import           Data.List (intercalate, isInfixOf, isPrefixOf, isSuffixOf)
import qualified Data.Map.Lazy as ML
import qualified Data.Map.Strict as M
import           Data.Maybe (fromMaybe, isJust, isNothing, listToMaybe, mapMaybe)
import qualified Data.Set as S
import           Data.Word (Word16, Word64, Word8)
import           Disasm.Checksum
  ( Checksum(ckAt, ckFrom, ckKind, ckSize)
  , checksumOf
  , kindName
  , rewrite
  , stored
  )
import           Disasm.Core
  ( Builder(bdJump)
  , Image(imgRead, imgSpans)
  , Instruction(insnAddr, insnUnits)
  , Isa(isaBuild, isaEndian, isaEntries, isaName, isaSem, isaUnit)
  , inImage
  , semRegs
  )
import           Disasm.Decompile
  ( Form(AsC)
  , Printed(prBody, prCallees, prEntry, prInImage, prName, prVia)
  , declaredPointers
  , decompileFrom
  , functionsOf
  , prText
  )
import           Disasm.Decompile.Assembly (instructionsOf)
import           Disasm.Decompile.Modules (files)
import           Disasm.Decompile.Place (Fit(ftKeeps, ftLinks), replaceable)
import           Disasm.Decompile.Program (Program(pCalls, pFuncs, pKept), callersOf)
import           Disasm.Decompile.Rename (identifiers)
import           Disasm.Elf (Loaded(ldAt, ldUnits, ldWritable), functionSymbols, loaded)
import           Disasm.IR (RegModel(rmCodePtr))
import           Disasm.Image (Copy(cpFrom, cpSize, cpTo))
import           Disasm.Notes (FuncNote(fnName), Notes(nFuncs))
import           Disasm.Notes.Edit (Thing(Func, Global), resolve)
import           Disasm.Rebuild
  ( Code
  , Part(ptAt, ptSize, ptUse)
  , Span
  , Use(Jump, Stays, Trap)
  , covers
  , partsOf
  , settled
  , without
  , wrong
  )
import           Numeric (showHex)
import           System.Directory
  ( createDirectoryIfMissing
  , doesFileExist
  , makeAbsolute
  , removeFile
  )
import           System.Exit (ExitCode(ExitFailure, ExitSuccess))
import           System.FilePath ((</>), takeDirectory)
import           System.Process (CreateProcess(cwd), proc, readCreateProcessWithExitCode)

data Wanted = Wanted
  { waOut   :: !FilePath          -- ^ the directory for the sources
  , waCode  :: !Span              -- ^ where there is space for the new code
  , waKeep  :: ![Word64]          -- ^ functions that are to keep their code
  , waImage :: !(Maybe FilePath)  -- ^ the image to make of them
  , waFlags :: ![String]          -- ^ for the compiler
  }

-- | What is to be done with an image, before any of it is written.
data Plan = Plan
  { plMoved :: [Printed]               -- ^ the functions compiled from C
  , plSmall :: S.Set Word64            -- ^ those of them without room for a jump:
                                       --   their old code stays too
  , plKept  :: M.Map Word64 String     -- ^ those that only keep their code, and why
  , plGuess :: [Word64]                -- ^ what reads as a function, and nothing
                                       --   shows that it is one: it stays
  , plSpans :: [Span]                  -- ^ the image without the space for the code
  , plParts :: [Part]
  , plFill  :: Word8                   -- ^ what that space is filled with now
  }

-- | Given the image's file, where it starts, what is copied in it and the
-- checksums it keeps. Says what it did, or why it did nothing.
rebuild :: Analysed -> FilePath -> Word64 -> [Copy] -> [Checksum] -> Notes -> Wanted -> IO (Either String [String])
rebuild an file base copies sums notes w = case targetOf (isaName isa) of
  Nothing -> pure (Left (isaName isa ++ ": a whole image is built for x86-64 and ARM only"))
  Just tg -> do
    seen <- fromMaybe S.empty <$> accesses False an
    front <- fronts an certain
    case decompileFrom (anReady an) front AsC isa img notes certain >>= planned an base copies notes w tg certain seen . snd of
      Left e -> pure (Left e)
      Right plan -> do
        flags <- mapM absolute (waFlags w)
        let (texts, commands) = sources isa img base copies notes tg plan flags (waCode w)
            say = report isa notes plan
        forM_ texts $ \(name, t) -> do
          createDirectoryIfMissing True (takeDirectory (waOut w </> name))
          writeFile (waOut w </> name) t
        createDirectoryIfMissing True (waOut w </> "build")
        case waImage w of
          Nothing  -> pure (Right say)
          Just out -> do
            let elf = waOut w </> "build" </> "image.elf"
            old <- doesFileExist elf
            when old $ removeFile elf
            ran <- runAll (waOut w) commands
            case ran of
              Left e   -> pure (Left e)
              Right () -> do
                made <- BS.readFile elf
                before <- BS.readFile file
                case assembled isa img base copies sums tg plan (waCode w) made before of
                  Left e -> pure (Left e)
                  Right (new, more) -> BS.writeFile out new >> pure (Right (say ++ more))
  where
    isa = anIsa an
    img = anImage an
    prog = anProgram an
    -- What is there for sure: what the image says it starts with, what a
    -- person put in the notes, and all that these call. (The analysis finds
    -- functions also where data reads as a call: their old code is not taken
    -- away.)
    certain = S.toList (closed S.empty [ f | f <- isaEntries isa img ++ M.keys (nFuncs notes) ++ waKeep w, f `S.member` pFuncs prog ])
    closed have todo = case todo of
      [] -> have
      f : more | f `S.member` have -> closed have more
               | otherwise -> closed (S.insert f have) (M.findWithDefault [] f (pCalls prog) ++ more)
    absolute f = case f of
      '-' : 'I' : d@(_ : _) -> ("-I" ++) <$> makeAbsolute d
      _ -> pure f

planned :: Analysed -> Word64 -> [Copy] -> Notes -> Wanted -> Target -> [Word64] -> S.Set (Integer, Int) -> [Printed] -> Either String Plan
planned an base copies notes w tg certain seen ps0 = do
  sem <- maybe (Left "not for this CPU") Right (isaSem isa)
  when (null certain) $ Left "nothing says where its functions are: name one that runs (anamorph name or comment), and all it calls are found"
  fill <- free
  let pointers = declaredPointers ps0
      -- (asked only of those that machine code meets, and once of each)
      place = ML.fromList [ (prEntry p, case replaceable isa sem prog pointers (prVia p) img (prEntry p) of
                                         Left why -> Just why
                                         Right fit | not (null (ftLinks fit)) -> Just "it calls by the link register, as C does not"
                                                   | r : _ <- ftKeeps fit -> Just ("a caller keeps " ++ r ++ " across the call")
                                                   | otherwise -> Nothing) | p <- ps0 ]
      unitsOf f = S.fromList [ a | i <- fst (instructionsOf isa sem (pFuncs prog) img f), a <- take (max 1 (insnUnits i)) [insnAddr i ..] ]
      code = M.fromList [ (f, unitsOf f) | f <- certain ] :: Code
      guessed = [ f | f <- functionsOf prog, f `M.notMember` code ]
      guessedUnits = S.unions (map unitsOf guessed)
      accessed = S.fromList [ fromInteger a + k | (a, n) <- S.toList seen, a >= 0, k <- [0 .. fromIntegral (max 1 (n `div` 8)) - 1] ] :: S.Set Word64
      start = M.fromListWith (\_ x -> x) (
           [ (f, "the image starts with it: it runs before memory is as C has it") | f <- tgStart tg img (isaEntries isa img) ]
        ++ [ (f, "as asked") | f <- waKeep w ]
        ++ [ (f, "it runs where it is copied to") | f <- certain, any (\c -> f >= cpTo c && f - cpTo c < cpSize c) copies ]
        ++ [ (prEntry p, why) | p <- ps0, Left why <- [ownStack p] ]
        ++ [ (prEntry p, "its C is not all it does (TODO)") | p <- ps0, not (inAssembly p), "/* TODO" `isInfixOf` prBody p ]
        ++ [ (f, "its code is read or written as data, at 0x" ++ hex a) | (f, us) <- M.toList code, Just a <- [S.lookupMin (S.intersection us accessed)] ])
      -- One that keeps its code calls others by their old entries, and is
      -- called as its own code has it: both have to be as C does it, or the
      -- other keeps its code too.
      grown kept
        | M.null more = (kept, stays, big, small)
        | otherwise   = grown (M.union kept more)
        where
          stays = S.unions (guessedUnits : M.elems (M.intersection code kept))
          (big, small) = settled (tgJumpSize tg) stays (M.difference code kept)
          machine f = f `M.member` kept || f `M.member` small || f `M.notMember` code
          more = M.fromList [ (prEntry p, "it calls, or is called by, code that is kept, and " ++ why)
                            | p <- ps0, let f = prEntry p, f `M.notMember` kept
                            , f `M.member` pKept prog || any machine (callersOf prog f ++ filter (/= f) (M.findWithDefault [] f (pCalls prog)) ++ outside p)
                            , Just (Just why) <- [M.lookup f place] ]
      (kept, stays, big, small) = grown (M.filterWithKey (\f _ -> f `M.member` code) start)
      spans = without (waCode w) (imgSpans img)
      parts = partsOf (tgJumpSize tg) stays' big spans
      -- (those without room for a jump stay as well)
      stays' = S.unions (stays : M.elems small)
  when (not (covers spans parts)) $ Left "the parts do not make the image (a bug in anamorph)"
  moved <- mapM ownStack [ p | p <- ps0, prEntry p `M.notMember` kept ]
  Right Plan { plMoved = moved, plSmall = M.keysSet small, plKept = kept, plGuess = guessed
             , plSpans = spans, plParts = parts, plFill = fill }
  where
    isa = anIsa an
    img = anImage an
    prog = anProgram an
    (at, size) = waCode w
    -- what it calls that is not in the image (a boot loader's)
    outside p = [ a | c <- M.keys (prCallees p), Right (Func a) <- [resolve notes c], not (inImage img a) ]
    -- the space: erased, or filled with 0, and nothing uses it
    free
      | size == 0 = Left "say where the new code goes: --code ADDRESS:SIZE"
      | at < base = Left "the space for the code is before the image"
      | c : _ <- [ c | c <- copies, meets (cpFrom c) (cpSize c) || meets (cpTo c) (cpSize c) ] = Left ("the space for the code is in what is copied from 0x" ++ hex (cpFrom c))
      | (a, _) : _ <- [ s | s@(a, n) <- S.toList seen, a >= 0, meets (fromInteger a) (fromIntegral (max 1 (n `div` 8))) ] = Left ("the space for the code is not free: the program uses 0x" ++ showHex a "")
      | otherwise = case S.toList (S.fromList (mapMaybe (imgRead img) [at .. at + size - 1])) of
          []                     -> Right 0xFF
          [v] | v `elem` [0, 0xFF] -> Right (fromIntegral v)
          _                      -> Left ("0x" ++ hex at ++ " is not free: there is code or data")
    meets a n = a < at + size && at < a + n

inAssembly :: Printed -> Bool
inAssembly p = "/* Assembly" `isPrefixOf` prBody p

-- | The function with a frame of its own, where its C has it on the
-- program's stack: an image has the machine's only ('prInImage').
ownStack :: Printed -> Either String Printed
ownStack p
  | inAssembly p || "stack_sp" `S.notMember` identifiers (prBody p) = Right p
  | otherwise = do
      (array, pointer) <- prInImage p
      ls <- maybe (Left "its C does not declare its stack as expected") Right (foldM put (lines (prBody p)) [("stack_[];", array), ("stack_sp;", pointer)])
      Right p { prBody = unlines ls }
  where
    put ls (what, is) = case break (declares what) ls of
      (before, l : after) -> Just (before ++ (takeWhile isSpace l ++ is) : after)
      _ -> Nothing
    declares what l = case words l of
      "extern" : ws@(_ : _) -> last ws == what
      _ -> False

-- ---------------------------------------------------------------------------
-- The sources
-- ---------------------------------------------------------------------------

-- | The files, and the commands that make @build/image.elf@ of them, to be
-- run where they are.
sources :: Isa -> Image -> Word64 -> [Copy] -> Notes -> Target -> Plan -> [String] -> Span -> ([(FilePath, String)], [[String]])
sources isa img base copies notes tg plan flags (codeAt, codeSize) =
  ( cs ++ [ ("rest.s", rest isa img tg plan), ("known.s", known), ("helpers.c", helpers), ("image.ld", script), ("build.sh", sh) ]
  , commands )
  where
    -- (no stack.c: each function has its own frame here)
    cs = filter ((/= "stack.c") . fst) (files isa notes (plMoved plan))
    objects = zip ([ f | (f, _) <- cs, ".c" `isSuffixOf` f ] ++ ["helpers.c", "rest.s", "known.s"]) [ "build/" ++ show n ++ ".o" | n <- [0 :: Int ..] ]
    commands = [ (if ".s" `isSuffixOf` f then tgAssemble tg else tgCompile tg ++ [ "-fno-builtin" | f == "helpers.c" ] ++ flags) ++ ["-c", f, "-o", o] | (f, o) <- objects ]
               ++ [ tgLink tg ++ ["-nostdlib", "-Wl,-n", "-Wl,--gc-sections", "-Wl,--build-id=none", "-Wl,-T,image.ld", "-Wl,-e,0x" ++ hex base]
                    ++ map snd objects ++ ["-lgcc", "-o", "build/image.elf"] ]
    sh = unlines (["#!/bin/sh", "# what anamorph rebuild runs, in this directory", "set -e"] ++ map (unwords . map quoted) commands)
    quoted s | not (null s), all (\c -> isAlphaNum c || c `elem` "-_=./,+") s = s
             | otherwise = "'" ++ concatMap (\c -> if c == '\'' then "'\\''" else [c]) s ++ "'"

    -- What the C names and does not define: each at its address.
    known = unlines (tgHeader tg ++ concat [ symbol n | n <- S.toList (S.unions (map (identifiers . prText) (plMoved plan))) ])
    symbol n = case resolve notes n of
      Right (Func a) | a `S.notMember` moved -> tgKnown tg n a
      Right (Global a) -> [".globl " ++ n, ".set " ++ n ++ ", 0x" ++ showHex a ""]
      _ -> []
    moved = S.fromList (map prEntry (plMoved plan))

    script = unlines $
      [ "/* the image: what stays at its address, and the new code */", "SECTIONS", "{" ]
      ++ concat [ [ "  " ++ n ++ " 0x" ++ hex s ++ " : AT(0x" ++ hex (inFile copies s) ++ ") { KEEP(*(" ++ n ++ ")) }"
                  , "  ASSERT(SIZEOF(" ++ n ++ ") == 0x" ++ hex k ++ ", \"" ++ n ++ " has another size than in the image\")" ]
                | (s, k) <- plSpans plan, let n = stretch s ]
      -- (filled to its end, as it is now: too much code is an error here)
      ++ [ "  .code 0x" ++ hex codeAt ++ " : AT(0x" ++ hex codeAt ++ ")"
         , "  {"
         , "    *(.text .text.* .rodata .rodata.* .glue_7 .glue_7t)"
         , "    . = 0x" ++ hex codeSize ++ ";"
         , "  } =0x" ++ concat (replicate 4 (two (plFill plan)))
         , "  /* a variable of the new code's own has no place, and nothing would set it */"
         , "  .variables : { *(.data .data.* .bss .bss.* COMMON) }"
         , "  ASSERT(SIZEOF(.variables) == 0, \"the new code has variables of its own\")"
         , "  /DISCARD/ : { *(.ARM* .comment .note* .eh_frame*) }"
         , "}" ]

-- | All but the new code, for the assembler: a section for each stretch.
rest :: Isa -> Image -> Target -> Plan -> String
rest isa img tg plan = unlines $
  tgHeader tg
  ++ ["", "/* the functions' entries, where the program has them: what is there jumps to the new code */"]
  ++ [ ".set " ++ entryName e ++ ", 0x" ++ hex e | e <- S.toList used ]
  ++ concat [ ["", ".section " ++ stretch s ++ ",\"ax\""] ++ concat [ lines' p | p <- plParts plan, ptAt p >= s, ptAt p - s < n ] | (s, n) <- plSpans plan ]
  where
    names = M.fromList [ (prEntry p, prName p) | p <- plMoved plan ]
    lines' p = case ptUse p of
      Jump  -> ["/* 0x" ++ hex (ptAt p) ++ " */", "\t" ++ tgJump tg (M.findWithDefault "" (ptAt p) names)]
      Trap  -> bytes [ trapOf tg a | a <- within p ]
      Stays -> ("/* 0x" ++ hex (ptAt p) ++ " */") : stays (ptAt p) (ptAt p + ptSize p)
    within p = take (fromIntegral (ptSize p)) [ptAt p ..]
    stays a end
      | a >= end = []
      | Just t <- pointer end a = ("\t.word\t" ++ t) : stays (a + 4) end
      | otherwise = let here = a : takeWhile (\b -> b < end && b `mod` 16 /= 0 && isNothing (pointer end b)) [a + 1 ..]
                    in bytes (mapMaybe (imgRead img) here) ++ stays (a + fromIntegral (length here)) end
    bytes us = [ "\t.byte\t" ++ intercalate ", " [ "0x" ++ showHex u "" | u <- take 16 (drop k us) ] | k <- [0, 16 .. length us - 1] ]
    -- A word that is the address of a function, where a word says so
    -- (Thumb). Written by name for who reads it; its value is the same.
    pointer end a = do
      (e, v) <- if a `mod` 4 == 0 && a + 4 <= end then entryAt a else Nothing
      Just (entryName e ++ " + " ++ show (v - toInteger e))
    entryAt a = do
      us <- mapM (\k -> imgRead img (a + k)) [0 .. 3]
      sem <- isaSem isa
      let v = foldr (\u acc -> acc * 256 + toInteger u) 0 us
      e <- rmCodePtr (semRegs sem) v
      if e `S.member` entries then Just (e, v) else Nothing
    entries = S.fromList (M.keys names ++ M.keys (plKept plan))
    used = S.fromList [ e | p <- plParts plan, ptUse p == Stays, a <- within p, isJust (pointer (ptAt p + ptSize p) a), Just (e, _) <- [entryAt a] ]
    entryName e = "at_" ++ hex e

-- | What a compiler calls of its own, where the image's are not known by
-- these names. Only what is called is linked.
helpers :: String
helpers = unlines
  [ "/* what a compiler may call on its own; linked only if it does */"
  , "#include <stddef.h>"
  , "#define HELPER __attribute__((weak))"
  , "HELPER void *memcpy(void *d, const void *s, size_t n)"
  , "{ unsigned char *p = d; const unsigned char *q = s; while (n--) *p++ = *q++; return d; }"
  , "HELPER void *memmove(void *d, const void *s, size_t n)"
  , "{ unsigned char *p = d; const unsigned char *q = s;"
  , "  if (p < q) { while (n--) *p++ = *q++; } else { p += n; q += n; while (n--) *--p = *--q; } return d; }"
  , "HELPER void *memset(void *d, int c, size_t n)"
  , "{ unsigned char *p = d; while (n--) *p++ = (unsigned char)c; return d; }"
  , "HELPER int memcmp(const void *a, const void *b, size_t n)"
  , "{ const unsigned char *p = a, *q = b; for (; n; n--, p++, q++) if (*p != *q) return *p - *q; return 0; }" ]

-- | The section of the stretch that starts there.
stretch :: Word64 -> String
stretch s = ".image_" ++ hex s

-- | Where an address is in the file's own addresses, before the copies.
inFile :: [Copy] -> Word64 -> Word64
inFile copies a = case [ c | c <- copies, a >= cpTo c, a - cpTo c < cpSize c ] of
  c : _ -> inFile copies (a - cpTo c + cpFrom c)
  []    -> a

trapOf :: Target -> Word64 -> Word16
trapOf tg a = tgTrap tg !! fromIntegral (a `mod` fromIntegral (length (tgTrap tg)))

-- ---------------------------------------------------------------------------
-- The image
-- ---------------------------------------------------------------------------

-- | The image in what the linker made, held against the plan, with its
-- checksums right; and what there is to say of it.
assembled :: Isa -> Image -> Word64 -> [Copy] -> [Checksum] -> Target -> Plan -> Span -> BS.ByteString -> BS.ByteString -> Either String (BS.ByteString, [String])
assembled isa img base copies sums tg plan (codeAt, codeSize) elf old = do
  builder <- maybe (Left "it is not known how C is built for this CPU") Right (isaBuild isa)
  -- (a checksum that is wrong before is a wrong note)
  mapM_ right sums
  ls <- loaded (isaUnit isa) elf
  when (any ldWritable ls) $ Left "the linker made a part that can be written"
  let ranges = (codeAt, codeSize) : plSpans plan
      planned' a = any (\(s, n) -> a >= s && a - s < n) ranges
      units = [ (a, u) | l <- ls, (a, u) <- zip [ldAt l ..] (ldUnits l) ]
      -- (between two parts the linker may fill with 0)
      stray = [ a | (a, u) <- units, u /= 0, not (planned' a) ]
      there = M.fromList [ (fromIntegral (inFile copies a - base) :: Int, fromIntegral u :: Word8) | (a, u) <- units, planned' a ]
      size = maximum (BS.length old : [ fromIntegral (codeAt + codeSize - base) ])
      new = BS.pack [ M.findWithDefault (if i < BS.length old then BS.index old i else 0xFF) i there | i <- [0 .. size - 1] ]
      -- (no longer than the code needs)
      (body, added) = BS.splitAt (BS.length old) new
      cut = body <> BS.dropWhileEnd (== 0xFF) added
      at a = let i = fromIntegral (inFile copies a - base) in if i < BS.length cut then Just (fromIntegral (BS.index cut i)) else Nothing
      symbols = M.fromList [ (n, a .&. complement (tgCodeBits tg)) | (n, a) <- functionSymbols elf ]
      names = M.fromList [ (prEntry p, prName p) | p <- plMoved plan ]
      -- (by the plugin's own encoder, not the assembler's)
      jump e = M.lookup e names >>= (`M.lookup` symbols) >>= bdJump builder e
  case stray of
    a : _ -> Left ("the linker put something at 0x" ++ hex a)
    []    -> Right ()
  case wrong (imgRead img) at jump (trapOf tg) (plParts plan) of
    []      -> Right ()
    e : es  -> Left ("the image is not as planned (a bug in anamorph, or in a tool): " ++ intercalate "; " (take 3 (e : es)))
  case [ n | n <- M.elems names, Just a <- [M.lookup n symbols], a < codeAt || a - codeAt >= codeSize ] of
    n : _ -> Left ("the linker put " ++ n ++ " elsewhere")
    []    -> Right ()
  done <- foldM (flip (rewrite layout)) cut sums
  let used = codeSize - fromIntegral (length (takeWhile (== Just (plFill plan)) [ M.lookup (fromIntegral (a - base)) there | k <- [1 .. codeSize], let a = codeAt + codeSize - k ]))
  Right (done, [ "new code: 0x" ++ hex codeAt ++ " to 0x" ++ hex (codeAt + max 1 used - 1) ++ ", " ++ show used ++ " units of " ++ show codeSize
               , "checked: each unit outside the new code is the original's, a jump or a trap" ]
               ++ [ "checksum at 0x" ++ hex (ckAt c) ++ ": " ++ kindName (ckKind c) ++ " 0x" ++ hex v | c <- sums, Right v <- [stored layout c done] ]
               ++ [ "(no checksum in the notes: if the image keeps one, it is wrong now)" | null sums ])
  where
    layout = (base, isaUnit isa, isaEndian isa)
    right c = do
      was <- stored layout c old
      is <- checksumOf layout c old
      if was == is then Right () else Left ("the image keeps 0x" ++ hex was ++ " at 0x" ++ hex (ckAt c) ++ ", and the " ++ kindName (ckKind c)
                                            ++ " of 0x" ++ hex (ckFrom c) ++ " to 0x" ++ hex (ckFrom c + ckSize c - 1) ++ " is 0x" ++ hex is ++ ": the note is wrong")

report :: Isa -> Notes -> Plan -> [String]
report isa notes plan =
  [ isaName isa ++ ": " ++ show (length (plMoved plan)) ++ " functions from C, " ++ show (M.size (plKept plan)) ++ " keep their code" ]
  ++ [ "kept: " ++ called f ++ ": " ++ why | (f, why) <- M.toList (plKept plan) ]
  ++ [ "too small for a jump, so its old code stays beside its C: " ++ called f | f <- S.toList (plSmall plan) ]
  ++ [ "not known to be a function (a name or a comment says so), stays as it is: " ++ called f | f <- plGuess plan ]
  ++ [ show (sum [ ptSize p | p <- plParts plan, ptUse p == u ]) ++ " units " ++ what | (u, what) <- [(Stays, "stay as they are"), (Jump, "of jumps"), (Trap, "of old code are traps now")] ]
  where
    called f = fromMaybe ("sub_" ++ hex f) (listToMaybe ([ prName p | p <- plMoved plan, prEntry p == f ] ++ [ n | Just n <- [fnName =<< M.lookup f (nFuncs notes)] ]))

runAll :: FilePath -> [[String]] -> IO (Either String ())
runAll _ [] = pure (Right ())
runAll dir (c : more) = case c of
  [] -> runAll dir more
  cmd : args -> do
    (code, out, err) <- readCreateProcessWithExitCode (proc cmd args) { cwd = Just dir } ""
    case code of
      ExitSuccess   -> runAll dir more
      ExitFailure _ -> pure (Left (intercalate "\n" [unwords c, out ++ err]))

two :: Word8 -> String
two b = let h = showHex b "" in replicate (2 - length h) '0' ++ h

hex :: Integral a => a -> String
hex n = showHex (toInteger n) ""
