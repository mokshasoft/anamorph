-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | The anamorph command: one executable, one subcommand per layer of use.
--
--   anamorph disasm    <isa> <image.bin> [--base 0xHEX] [--start 0xHEX]
--   anamorph decompile <isa> <image.bin> --base 0xHEX --func 0xHEX [--func ...] [--out DIR]
module Main (main) where

import qualified Cli.Decompile as Decompile
import qualified Cli.Disasm as Disasm
import           System.Environment (getArgs, withArgs)
import           System.Exit (exitFailure)
import           System.IO (hPutStrLn, stderr)

main :: IO ()
main = do
  args <- getArgs
  case args of
    ("disasm" : rest)    -> withArgs rest Disasm.main
    ("decompile" : rest) -> withArgs rest Decompile.main
    _ -> do
      hPutStrLn stderr "usage: anamorph (disasm | decompile) ARGS...\n\
                       \  anamorph disasm    <isa> <image.bin> [--base 0xHEX] [--start 0xHEX]\n\
                       \  anamorph decompile <isa> <image.bin> --base 0xHEX --func 0xHEX [--func ...] [--out DIR]"
      exitFailure
