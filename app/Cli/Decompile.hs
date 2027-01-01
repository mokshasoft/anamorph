-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | CLI: decompile one function of a firmware image to C.
--
--   anamorph decompile <isa> <image.bin> --base 0xHEX [--copy FROM:TO:SIZE] --func 0xHEX [--func 0xHEX ...] [--out DIR] [--notes FILE] [--assembly] [--no-object-bounds]
--   anamorph lifted <isa> <image.bin> --base 0xHEX --func 0xHEX [--func 0xHEX ...] [--out DIR]
--
-- Addresses are program addresses (same space as --base). Several
-- functions share one whole-image analysis (call sites, parameters,
-- return values), so decompiling many at once is much faster. With
-- --out, each goes to DIR/0xADDR.c, and what they need declared to
-- DIR/image.h (it includes fwdec.h); otherwise all go to stdout.
-- With --assembly all are printed as assembly in C, not only those that C
-- cannot say.
--
-- "lifted" prints the functions as an emulator of them ("Disasm.Decompile.Lifted"),
-- to run the code where the CPU has no other; with --out as several files.
module Cli.Decompile (main, lift) where

import           Cli.Cores (onAllCores)
import           Cli.Notes (loadNotes, refusal, writeOut)
import           Control.Exception (IOException, evaluate, try)
import           Control.Monad (forM_, unless, when)
import           Data.Binary (decode, encode)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Lazy as BL
import           Data.Char (toLower)
import           Data.List (isPrefixOf, partition, sortOn)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import           Data.Word (Word64)
import           Disasm.Core (Isa(isaEndian, isaSem, isaUnit), inImage)
import           Disasm.Decompile
  ( Form(AsAssembly, AsC)
  , Printed(prRefused)
  , Work(wkDone, wkFunction, wkSize)
  , decompileInStepsB
  , prText
  )
import           Disasm.Decompile.Lifted
  ( Lifted(Lifted, lfRegisters, lfText)
  , inFiles
  , liftedFunction
  , whole
  )
import           Disasm.Image (Copy(Copy), loadImage, withCopies)
import           Disasm.Notes (Notes, noNotes)
import           Disasm.Notes.File (NotesFile(nfNotes))
import           Disasm.Registry (lookupIsa)
import           Numeric (readHex, showHex)
import           System.CPUTime (getCPUTime)
import           System.Directory (createDirectoryIfMissing, listDirectory)
import           System.Environment (getArgs)
import           System.Exit (exitFailure)
import           System.FilePath ((</>))
import           System.IO (hPutStrLn, stderr)

-- | The lifted instructions, as C to be run.
lift :: IO ()
lift = do
  args <- getArgs
  case args of
    isaName : path : rest | Just isa <- lookupIsa isaName, Just sem <- isaSem isa -> do
      fl <- parseFlags rest (Flags 0 [] [] Nothing noNotes AsC False)
      img <- loadImage (isaUnit isa) (isaEndian isa) (flBase fl) path >>= either die pure . withCopies (flCopies fl)
      let entries = S.fromList [ f | f <- flFuncs fl, inImage img f ]
          one f = let l = liftedFunction isa sem img entries f in BL.toStrict (encode (lfRegisters l, lfText l))
      done <- M.fromList <$> onAllCores one (S.toList entries)
      -- (in the order asked for, each once)
      let asked = M.fromListWith min (zip (flFuncs fl) [0 :: Int ..])
          back f = case decode . BL.fromStrict <$> M.lookup f done of
            Just (rs, t) -> Lifted f rs t
            Nothing      -> liftedFunction isa sem img entries f
          fs = map back (sortOn (`M.lookup` asked) (S.toList entries))
      case flOut fl of
        Nothing  -> mapM_ BS.putStr (whole fs)
        Just dir -> do
          createDirectoryIfMissing True dir
          old <- filter (\n -> "code_" `isPrefixOf` n && n `notElem` map fst (inFiles fs)) <$> listDirectory dir
          unless (null old) $ hPutStrLn stderr ("from before, and not written now: " ++ unwords (map (dir </>) old))
          -- (one that stays the same keeps its time, and is not compiled again)
          forM_ (inFiles fs) $ \(name, parts) -> do
            let new = BS.concat parts
            was <- try (BS.readFile (dir </> name)) :: IO (Either IOException BS.ByteString)
            unless (either (const False) (== new) was) $ BS.writeFile (dir </> name) new
    _ -> die "usage: anamorph lifted <isa> <image.bin> --base 0xHEX --func 0xHEX [--func ...] [--out DIR]"

main :: IO ()
main = do
  args <- getArgs
  case args of
    (isaName : path : rest) ->
      case lookupIsa isaName of
        Nothing  -> die ("unknown isa: " ++ isaName)
        Just isa -> do
          Flags base copies funcs out notes form strict <- parseFlags rest (Flags 0 [] [] Nothing noNotes AsC False)
          if null funcs then die "missing --func 0xADDR" else do
            img <- loadImage (isaUnit isa) (isaEndian isa) base path >>= either die pure . withCopies copies
            -- (a list of call targets can have some that are data read as code)
            let (inside, outside) = partition (inImage img) (reverse funcs)
            forM_ outside $ \f -> hPutStrLn stderr ("0x" ++ showHex f " is not in the image: left out")
            if null inside then exitFailure else case decompileInStepsB strict form isa img notes inside of
              Left err -> die err
              Right (steps, rs) -> mapM_ timed steps >> case out of
                Just dir -> writeOut dir isa notes rs
                Nothing  -> forM_ rs $ \p -> putStr (prText p) >> mapM_ (hPutStrLn stderr . refusal) (prRefused p)
    _ -> die "usage: anamorph decompile <isa> <image.bin> --base 0xHEX --func 0xHEX [--func ...] [--out DIR] [--notes FILE] [--assembly] [--no-object-bounds]"

-- | Do a part of the work, and say so if it takes far longer than its size
-- explains: that is a bug in here, not a property of the code. (Not in the
-- C, which must not depend on the clock.)
timed :: Work -> IO ()
timed w = do
  before <- getCPUTime
  _ <- evaluate (wkDone w)
  after <- getCPUTime
  let ms = (after - before) `div` 10 ^ (9 :: Int)
  -- (0.1 to 0.4 ms an instruction is usual, 2 in a small image)
  when (ms > 3000 && ms > 3 * toInteger (wkSize w)) $ hPutStrLn stderr $
    what ++ " took " ++ show (ms `div` 1000) ++ " s, for " ++ show (wkSize w) ++ " instructions: far longer than that explains, please report it"
  where
    what = maybe "the analysis of the whole image" (\f -> "sub_" ++ showHex f "") (wkFunction w)

data Flags = Flags { flBase :: !Word64, flCopies :: ![Copy], flFuncs :: ![Word64], flOut :: !(Maybe FilePath), flNotes :: !Notes, flForm :: !Form, flStrict :: !Bool }

parseFlags :: [String] -> Flags -> IO Flags
parseFlags [] acc = pure acc
parseFlags ("--base":v:xs) f = hexArg v >>= \b -> parseFlags xs f { flBase = b }
parseFlags ("--copy":v:xs) f = case words (map (\c -> if c == ':' then ' ' else c) v) of
  [from, to, size] -> Copy <$> hexArg from <*> hexArg to <*> hexArg size >>= \c -> parseFlags xs f { flCopies = flCopies f ++ [c] }
  _ -> die "--copy needs FROM:TO:SIZE"
parseFlags ("--func":v:xs) f = hexArg v >>= \x -> parseFlags xs f { flFuncs = x : flFuncs f }
parseFlags ("--out":d:xs)  f = parseFlags xs f { flOut = Just d }
parseFlags ("--notes":p:xs) f = loadNotes p >>= \n -> parseFlags xs f { flNotes = nfNotes n }
parseFlags ("--assembly":xs) f = parseFlags xs f { flForm = AsAssembly }
parseFlags ("--no-object-bounds":xs) f = parseFlags xs f { flStrict = True }
parseFlags (x:_) _ = die ("unexpected argument: " ++ x)

hexArg :: String -> IO Word64
hexArg s = case readHex (strip s) of
  [(n, "")] -> pure n
  _         -> die ("not a hex number: " ++ s)
  where strip t = case map toLower t of { ('0':'x':r) -> r; r -> r }

die :: String -> IO a
die msg = hPutStrLn stderr msg >> exitFailure
