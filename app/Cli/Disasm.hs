-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Command-line front end: disassemble a raw firmware image with a
-- chosen ISA.
--
-- Usage:
--   anamorph disasm <isa> <image.bin> [--base 0xHEX] [--start 0xHEX]
--
-- Addresses are in the ISA's addressable units (words for C28x).
module Cli.Disasm (main) where

import           Data.Char (toLower)
import           Data.Word (Word64)
import           Disasm.Core (Image(imgSpans), Isa(isaEndian, isaUnit))
import           Disasm.Image (loadImage)
import           Disasm.Registry (isaNames, lookupIsa)
import           Disasm.Sweep (renderLine, sweep)
import           Numeric (readHex)
import           System.Environment (getArgs)
import           System.Exit (exitFailure)
import           System.IO (hPutStrLn, stderr)

data Opts = Opts
  { optIsa   :: String
  , optPath  :: FilePath
  , optBase  :: Word64
  , optStart :: Maybe Word64
  }

main :: IO ()
main = do
  args <- getArgs
  case parse args of
    Left msg -> hPutStrLn stderr msg >> usage >> exitFailure
    Right o  -> run o

usage :: IO ()
usage = hPutStrLn stderr $
  "usage: anamorph disasm <isa> <image.bin> [--base 0xHEX] [--start 0xHEX]\n\
  \  isa one of: " ++ unwords isaNames

run :: Opts -> IO ()
run o = case lookupIsa (optIsa o) of
  Nothing  -> hPutStrLn stderr ("unknown isa: " ++ optIsa o) >> usage >> exitFailure
  Just isa -> do
    img <- loadImage (isaUnit isa) (isaEndian isa) (optBase o) (optPath o)
    let start = maybe (fst (head (imgSpans img))) id (optStart o)
    mapM_ (putStrLn . renderLine isa) (sweep isa img start)

parse :: [String] -> Either String Opts
parse (isa:path:rest) = do
  (base, start) <- flags rest (0, Nothing)
  pure Opts { optIsa = isa, optPath = path, optBase = base, optStart = start }
parse _ = Left "expected: <isa> <image.bin> [flags]"

flags :: [String] -> (Word64, Maybe Word64) -> Either String (Word64, Maybe Word64)
flags [] acc = Right acc
flags ("--base":v:xs) (_, s) = hexArg v >>= \b -> flags xs (b, s)
flags ("--start":v:xs) (b, _) = hexArg v >>= \s -> flags xs (b, Just s)
flags (x:_) _ = Left ("unexpected argument: " ++ x)

hexArg :: String -> Either String Word64
hexArg s = case readHex (strip s) of
  [(n, "")] -> Right n
  _         -> Left ("not a hex number: " ++ s)
  where strip t = case map toLower t of
                    ('0':'x':r) -> r
                    r           -> r
