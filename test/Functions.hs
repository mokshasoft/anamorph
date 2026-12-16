-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Small whole functions, in Thumb-2 machine code, through the whole
-- decompiler: what the C of each must, or must not, say. For what only
-- shows when the passes work together (the frame, the signatures, the
-- printer); what the C computes is the round trip's job.
module Functions
  ( functionTests
  ) where

import           Data.List (isInfixOf)
import           Data.Word (Word16, Word64)
import           Disasm.Core (Image(Image, imgBase, imgRead, imgSize))
import           Disasm.Decompile (decompileFunc)
import           Disasm.ISA.Thumb2 (isa)
import           Test.Tasty (TestTree, testGroup)
import           Test.Tasty.QuickCheck (conjoin, counterexample, once, property, testProperty)

-- | Flash from 0x08000000: each function's halfwords 0x40 bytes apart, and
-- @bx lr@ everywhere else.
image :: [[Word16]] -> Image
image fs = Image { imgBase = flash, imgSize = 0x200, imgRead = byte }
  where
    byte a | a >= flash, a < flash + 0x200 =
               let w = halfword (fromIntegral (a - flash) `div` 2)
               in Just (fromIntegral (if even a then w `mod` 256 else w `div` 256))
           | otherwise = Nothing
    halfword i = case drop (i `mod` 32) (concat (take 1 (drop (i `div` 32) fs))) of { (x : _) -> x; [] -> 0x4770 }

flash :: Word64
flash = 0x08000000

functionTests :: TestTree
functionTests = testGroup "whole functions"
  [ -- push {r7}; sub sp,#12; add r7,sp,#0; str r0,[r7,#4]; ldr r3,[r7,#4];
    -- mov r0,r3; adds r7,#12; mov sp,r7; ldr r7,[sp],#4; bx lr
    check "a frame pointer changed in the epilogue keeps no frame in memory" 0
      [[0xB480, 0xB083, 0xAF00, 0x6078, 0x687B, 0x4618, 0x370C, 0x46BD, 0xF85D, 0x7B04, 0x4770]]
      ["return r0"] ["frame["]
  , -- sub sp,#16; mov r1,sp; str r1,[r0]; ldrh.w r0,[sp,#16]; add sp,#16; bx lr
    check "a frame in memory starts with the stack argument in it" 1 stackArg
      ["uint16_t stk_0)", "(sp0 + 0x0) = stk_0;"] []
  , -- push {lr}; sub sp,#12; strh.w r1,[sp]; bl (the function above); add sp,#12; pop {pc}
    check "a parameter only passed on, on the stack" 0 stackArg
      ["(uint32_t r0, uint32_t r1)", "(r0, r1 & 0xffff)"] ["r1 = 0"]
  , -- push {lr}; sub sp,#12; ldr r2,[sp,#16]; str r2,[sp]; bl (ldr r0,[sp]; bx lr); add sp,#12; pop {pc}
    check "a stack argument passed on as a stack argument" 0
      [[0xB500, 0xB083, 0x9A04, 0x9200, 0xF000, 0xF81A, 0xB003, 0xBD00], [0x9800, 0x4770]]
      ["(uint32_t stk_0)", "sub_8000040(stk_0)"] []
  , -- ldr r0,[pc,#0]; bx lr; .word 0x20000100
    check "a variable only its address is taken of" 0 [[0x4800, 0x4770, 0x0100, 0x2000]]
      ["extern uint8_t g_20000100;", "(uint32_t)&g_20000100"] []
  , -- push {r4,lr}; lsrs r0,r1; blx r3; pop {r4,pc}
    check "a call through a pointer keeps the code bit" 0 [[0xB510, 0x40C8, 0x4798, 0xBD10]]
      ["(*(uint32_t (*)())r3)("] ["0xfffffffe"]
  , -- push {r4,r5,r6,lr}; lsr.w r1,r5,r4; blx r3; pop {r4,r5,r6,pc}
    check "an argument of a call through a pointer has its register's width" 0
      [[0xB570, 0xFA25, 0xF104, 0x4798, 0xBD70]]
      ["(uint32_t)shr64("] [] ]
  where
    stackArg = [ [0xB500, 0xB083, 0xF8AD, 0x1000, 0xF000, 0xF81A, 0xB003, 0xBD00]
               , [0xB084, 0x4669, 0x6001, 0xF8BD, 0x0010, 0xB004, 0x4770] ]
    -- the C of function i has every text of the first list, none of the second
    check name i fs wants unwanted = testProperty name $ once $
      case decompileFunc isa (image fs) (flash + 0x40 * i) of
        Left err -> counterexample err (property False)
        Right c  -> counterexample c $ conjoin $
          [ counterexample ("missing: " ++ w) (w `isInfixOf` c) | w <- wants ] ++
          [ counterexample ("unwanted: " ++ w) (not (w `isInfixOf` c)) | w <- unwanted ]
