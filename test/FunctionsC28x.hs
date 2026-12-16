-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Small whole functions in C28x machine code, through the whole
-- decompiler. There is no C28x round trip, so each says what the manual
-- (SPRU430F) says of its instruction.
module FunctionsC28x
  ( c28xFunctionTests
  ) where

import           Data.List (isInfixOf)
import           Data.Word (Word16, Word64)
import           Disasm.Core (Image(Image, imgBase, imgRead, imgSize))
import           Disasm.Decompile (decompileFunc)
import           Disasm.ISA.C28x (isa)
import           Test.Tasty (TestTree, testGroup)
import           Test.Tasty.QuickCheck ((.&&.), conjoin, counterexample, once, testProperty)

flash :: Word64
flash = 0x3d8000

-- | The words given, then LRETR everywhere.
image :: [Word16] -> Image
image ws = Image { imgBase = flash, imgSize = 0x100, imgRead = word }
  where
    word a | a >= flash, a < flash + 0x100 = Just (case drop (fromIntegral (a - flash)) ws of { (w : _) -> w; [] -> 0x0006 })
           | otherwise = Nothing

c28xFunctionTests :: TestTree
c28xFunctionTests = testGroup "whole C28x functions"
  [ check "POP RPC takes the return address from the stack, two words down" [0x0007]
      ["RPC = "] ["TODO", "SP?"]
  , check "POP DP:ST1: ST1 is the low word, DP the high" [0x7601]
      ["ST1 = "] ["TODO", "SP?"]
    -- movw dp,#0x200; push dp:st1; movw dp,#0x300; pop dp:st1; mov al,@1
  , check "PUSH DP:ST1 and POP DP:ST1 restore the data page" [0x761F, 0x0200, 0x7609, 0x761F, 0x0300, 0x7601, 0x9201]
      ["g_8001"] ["TODO", "g_c001"]
  , check "TRAP runs the vector's handler" [0x0034] ["PieVectTable.USER1"] ["TODO"]
  , check "ESTOP0 does nothing else" [0x7625] ["ESTOP0;"] ["TODO"]
    -- rpt #2 || pread *xar4++,*xar7: XAR7 stays (mov al,*xar7)
  , check "a repeated PREAD copies one word more than the count" [0xF602, 0x2484, 0x92C7]
      ["(XAR7 + 1)", "(XAR7 + 2)", "| *(volatile uint16_t *)(XAR7);"] ["TODO", "+ 3"]
  , check "PREAD alone copies one" [0x2484] ["(XAR7)"] ["TODO", "+ 1"]
  , check "PREAD that changes XAR7 is left out" [0x2487] ["TODO: PREAD"] []
  , check "PREAD for any other count is left out" [0xF6FF, 0x2484] ["TODO: RPT"] []
    -- setc sxm; pop st0; mov acc,*+xar4[0]
  , check "an instruction not lifted may change the sign extension mode" [0x3B01, 0x7613, 0x85C4] ["TODO: POP ST0", "sxm"] []
  ]
  where
    check what ws has hasNot = testProperty what $ once $
      let text = either id id (decompileFunc isa (image ws) flash)
          says s = s `isInfixOf` text
      in counterexample text (conjoin [ counterexample ("not there: " ++ s) (says s) | s <- has ]
           .&&. conjoin [ counterexample ("there: " ++ s) (not (says s)) | s <- hasNot ])
