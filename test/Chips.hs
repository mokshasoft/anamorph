-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | The chip tables ("Disasm.Chip"): the name printed for an access to a
-- device is, with the declarations printed for it, an lvalue of exactly
-- the bits accessed. Checked by a C compiler, for every register and the
-- gaps between them, at every width.
module Chips (chipTests) where

import           Control.Exception (bracket)
import           Disasm.Chip (Block(bkBase, bkRegs, bkSize), Chip(chBlocks, chUnit), Reg(rgOffset))
import           Disasm.IR (MemSym(MemIO))
import qualified Disasm.ISA.C28x.F2806x as F2806x
import qualified Disasm.ISA.Thumb2.STM32F1 as STM32F1
import           System.Directory (getTemporaryDirectory, removeFile)
import           System.IO (hClose, hPutStr, openTempFile)
import           System.Process (readProcessWithExitCode)
import           Test.Tasty (TestTree, testGroup)
import           Test.Tasty.QuickCheck
  ( (===)
  , (.&&.)
  , counterexample
  , ioProperty
  , once
  , property
  , testProperty
  )

chipTests :: TestTree
chipTests = testGroup "a device's name is the bits accessed"
  [ testProperty "STM32F1" (once (named (STM32F1.declares (const True)) STM32F1.memSym STM32F1.chip bands))
  , testProperty "F2806x" (once (named (F2806x.declares (const True)) F2806x.memSym F2806x.chip []))
  ]
  where
    -- words of the bit-band aliases
    bands = [ (a, a, 32) | b <- [0x22000000, 0x42000000], o <- [0, 4, 0x1C, 0x20, 0x24, 0x7C, 0x218194], let a = b + o ]
    named decls sym chip more = ioProperty $ do
      let cases = more ++ [ (bkBase b, bkBase b + o, n) | b <- chBlocks chip, o <- [0 .. maximum (0 : map rgOffset (bkRegs b)) + 5]
                                                        , n <- [8, 16, 32], n >= chUnit chip, let k = toInteger (n `div` chUnit chip), o `mod` k == 0, o + k <= bkSize b ]
          -- part of an address unit is nothing C can name
          parts = [ c | c@(_, a, n) <- [ (b, b, n) | b <- map bkBase (chBlocks chip), n <- [8, 16], n < chUnit chip ], Just _ <- [sym a n] ]
          unnamed = [ c | c@(_, a, n) <- cases, Nothing <- [sym a n] ]
          -- the host counts bytes, so offsets are from the block's start
          line (b, a, n) = [ "  if ((uintptr_t)&(" ++ e ++ ") - " ++ show b ++ "u != " ++ show ((a - b) * toInteger (chUnit chip `div` 8)) ++ "u || sizeof(" ++ e ++ ") != "
                             ++ show (n `div` 8) ++ ") puts(" ++ show e ++ ");" | Just (MemIO e) <- [sym a n] ]
      out <- runC (unlines ([ "#include <stdint.h>", "#include <stdio.h>" ] ++ decls ++ [ "int main(void) {" ] ++ concatMap line cases ++ [ "  puts(\"end\"); return 0; }" ]))
      pure (counterexample ("no name: " ++ show (take 5 unnamed)) (property (null unnamed)) .&&. parts === [] .&&. out === "end\n")

runC :: String -> IO String
runC text = do
  tmp <- getTemporaryDirectory
  bracket (openTempFile tmp "chip.c") (removeFile . fst) $ \(c, h) -> do
    hPutStr h text >> hClose h
    (_, out, err) <- readProcessWithExitCode "clang" ["-w", "-O0", "-o", c ++ ".exe", c] ""
    if null (out ++ err)
      then do
        (_, o, e) <- readProcessWithExitCode (c ++ ".exe") [] ""
        removeFile (c ++ ".exe")
        pure (o ++ e)
      else pure (take 2000 (out ++ err))
