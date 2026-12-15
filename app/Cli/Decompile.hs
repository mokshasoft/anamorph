-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | CLI: decompile one function of a firmware image to C.
--
--   anamorph decompile <isa> <image.bin> --base 0xHEX --func 0xHEX [--func 0xHEX ...] [--out DIR]
--
-- Addresses are program addresses (same space as --base). Several
-- functions share one whole-image analysis (call sites, parameters,
-- return values), so decompiling many at once is much faster. With
-- --out, each goes to DIR/0xADDR.c; otherwise all go to stdout.
module Cli.Decompile (main) where

import           Data.Char (toLower)
import           Data.Word (Word64)
import           Disasm.Core (Isa(isaEndian, isaUnit))
import           Disasm.Decompile (decompileMany)
import           Disasm.Image (loadImage)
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
          (base, funcs, out) <- parseFlags rest (0, [], Nothing)
          if null funcs then die "missing --func 0xADDR" else do
            img <- loadImage (isaUnit isa) (isaEndian isa) base path
            case decompileMany isa img (reverse funcs) of
              Left err -> die err
              Right rs -> case out of
                Nothing  -> mapM_ (putStr . snd) rs
                Just dir -> mapM_ (\(a, c) -> writeFile (dir ++ "/0x" ++ showHex a "" ++ ".c") c) rs
    _ -> die "usage: anamorph decompile <isa> <image.bin> --base 0xHEX --func 0xHEX [--func ...] [--out DIR]"

parseFlags :: [String] -> (Word64, [Word64], Maybe FilePath) -> IO (Word64, [Word64], Maybe FilePath)
parseFlags [] acc = pure acc
parseFlags ("--base":v:xs) (_, f, o) = hexArg v >>= \b -> parseFlags xs (b, f, o)
parseFlags ("--func":v:xs) (b, f, o) = hexArg v >>= \x -> parseFlags xs (b, x : f, o)
parseFlags ("--out":d:xs)  (b, f, _) = parseFlags xs (b, f, Just d)
parseFlags (x:_) _ = die ("unexpected argument: " ++ x)

hexArg :: String -> IO Word64
hexArg s = case readHex (strip s) of
  [(n, "")] -> pure n
  _         -> die ("not a hex number: " ++ s)
  where strip t = case map toLower t of { ('0':'x':r) -> r; r -> r }

die :: String -> IO a
die msg = hPutStrLn stderr msg >> exitFailure
