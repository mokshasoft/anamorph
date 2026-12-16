-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | CLI: decompile one function of a firmware image to C.
--
--   anamorph decompile <isa> <image.bin> --base 0xHEX --func 0xHEX [--func 0xHEX ...] [--out DIR] [--notes FILE]
--
-- Addresses are program addresses (same space as --base). Several
-- functions share one whole-image analysis (call sites, parameters,
-- return values), so decompiling many at once is much faster. With
-- --out, each goes to DIR/0xADDR.c; otherwise all go to stdout.
module Cli.Decompile (main) where

import           Cli.Notes (loadNotes, refusal)
import           Control.Monad (forM_)
import           Data.Char (toLower)
import           Data.Word (Word64)
import           Disasm.Core (Isa(isaEndian, isaUnit))
import           Disasm.Decompile (Printed(prEntry, prRefused, prText), decompileNoted)
import           Disasm.Image (loadImage)
import           Disasm.Notes (Notes, noNotes)
import           Disasm.Notes.File (NotesFile(nfNotes))
import           Disasm.Registry (lookupIsa)
import           Numeric (readHex, showHex)
import           System.Environment (getArgs)
import           System.Exit (exitFailure)
import           System.IO (hPutStrLn, stderr)

main :: IO ()
main = do
  args <- getArgs
  case args of
    (isaName : path : rest) ->
      case lookupIsa isaName of
        Nothing  -> die ("unknown isa: " ++ isaName)
        Just isa -> do
          Flags base funcs out notes <- parseFlags rest (Flags 0 [] Nothing noNotes)
          if null funcs then die "missing --func 0xADDR" else do
            img <- loadImage (isaUnit isa) (isaEndian isa) base path
            case decompileNoted isa img notes (reverse funcs) of
              Left err -> die err
              Right rs -> forM_ rs $ \p -> do
                maybe putStr (\dir -> writeFile (dir ++ "/0x" ++ showHex (prEntry p) "" ++ ".c")) out (prText p)
                mapM_ (hPutStrLn stderr . refusal) (prRefused p)
    _ -> die "usage: anamorph decompile <isa> <image.bin> --base 0xHEX --func 0xHEX [--func ...] [--out DIR] [--notes FILE]"

data Flags = Flags { flBase :: !Word64, flFuncs :: ![Word64], flOut :: !(Maybe FilePath), flNotes :: !Notes }

parseFlags :: [String] -> Flags -> IO Flags
parseFlags [] acc = pure acc
parseFlags ("--base":v:xs) f = hexArg v >>= \b -> parseFlags xs f { flBase = b }
parseFlags ("--func":v:xs) f = hexArg v >>= \x -> parseFlags xs f { flFuncs = x : flFuncs f }
parseFlags ("--out":d:xs)  f = parseFlags xs f { flOut = Just d }
parseFlags ("--notes":p:xs) f = loadNotes p >>= \n -> parseFlags xs f { flNotes = nfNotes n }
parseFlags (x:_) _ = die ("unexpected argument: " ++ x)

hexArg :: String -> IO Word64
hexArg s = case readHex (strip s) of
  [(n, "")] -> pure n
  _         -> die ("not a hex number: " ++ s)
  where strip t = case map toLower t of { ('0':'x':r) -> r; r -> r }

die :: String -> IO a
die msg = hPutStrLn stderr msg >> exitFailure
