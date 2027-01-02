-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | The anamorph command: one executable, one subcommand per layer of use.
--
--   anamorph disasm    <isa> <image.bin> [--base 0xHEX] [--start 0xHEX]
--   anamorph decompile <isa> <image.bin> --base 0xHEX [--copy FROM:TO:SIZE] --func 0xHEX [--func ...] [--out DIR]
module Main (main) where

import qualified Cli.Decompile as Decompile
import qualified Cli.Disasm as Disasm
import qualified Cli.Notes as Notes
import           System.Environment (getArgs, withArgs)
import           System.Exit (exitFailure)
import           System.IO (hPutStrLn, stderr)

main :: IO ()
main = do
  args <- getArgs
  case args of
    ("disasm" : rest)    -> withArgs rest Disasm.main
    ("decompile" : rest) -> withArgs rest Decompile.main
    ("lifted" : rest)    -> withArgs rest Decompile.lift   -- (for tests)
    (cmd : rest) | cmd `elem` Notes.commands -> Notes.main cmd rest
    _ -> do
      hPutStrLn stderr "usage: anamorph (disasm | decompile | init | copy | checksum | show | name | comment | type | struct | file | todo | skip | unclear | orphans | replace | rebuild) ARGS...\n\
                       \  anamorph disasm    <isa> <image.bin> [--base 0xHEX] [--start 0xHEX]\n\
                       \  anamorph decompile <isa> <image.bin> --base 0xHEX [--copy FROM:TO:SIZE] --func 0xHEX [--func ...] [--out DIR]\n\
                       \  anamorph init FILE.anamorph.toml <isa> <image.bin> --base 0xHEX\n\
                       \and, about the image of the *.anamorph.toml here (or --notes FILE):\n\
                       \  anamorph copy FROM TO SIZE   (a part that the program copies, and runs there)\n\
                       \  anamorph checksum (sum16 | sum32 | crc32) FROM SIZE AT   (one the image keeps of itself, made right by replace)\n\
                       \  anamorph show [--out DIR] [FUNCTION... | FILE]   (or all)\n\
                       \  anamorph name (FUNCTION | GLOBAL | FUNCTION:VARIABLE) NAME ...   (any number of pairs)\n\
                       \  anamorph comment (FUNCTION | GLOBAL) TEXT ...\n\
                       \  anamorph type GLOBAL (u8 | u16 | u32 | i8 | i16 | i32 | 'u8[COUNT]' | 'struct NAME[COUNT]' | 'struct NAME *')\n\
                       \  anamorph type FUNCTION:VARIABLE 'struct NAME *'\n\
                       \  anamorph struct NAME SIZE OFFSET:TYPE:FIELD...\n\
                       \  anamorph file FILE (FUNCTION | GLOBAL | STRUCT)...   (the module they belong to; '' for none)\n\
                       \  anamorph todo [(name | file | type | comment | unclear) [function | variable | global | struct] [FILE] [--count]]   (what lacks it)\n\
                       \  anamorph skip [--undo] (FUNCTION | GLOBAL | STRUCT | FUNCTION:VARIABLE)...   (not to be on that list)\n\
                       \  anamorph unclear [--undo] (FUNCTION | GLOBAL | STRUCT)...   (looked at and not understood: `todo unclear` lists them)\n\
                       \  anamorph orphans\n\
                       \  anamorph replace FUNCTION FILE.c --out IMAGE [--free ADDRESS:SIZE] [-- COMPILER FLAGS...]\n\
                       \  anamorph rebuild --out DIR --code ADDRESS:SIZE [--keep FUNCTION]... [--image IMAGE] [-- COMPILER FLAGS...]   (the whole image from its C: its sources, and the image they make)"
      exitFailure
