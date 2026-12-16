-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Small whole functions in C28x machine code, through the whole
-- decompiler. Each says what the manual (SPRU430F) says of its
-- instruction. The round trip (roundtrip/run_c28x.py) runs what TI's
-- compiler writes; these are the cases it does not write (FFC, RPT of an
-- ordinary instruction, device registers), and small ones for the bugs it
-- found, as it needs that compiler.
module FunctionsC28x
  ( c28xFunctionTests
  ) where

import           Data.List (isInfixOf, isPrefixOf, tails)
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
  , check "a PREAD repeated too often to write out is left out" [0xF6FF, 0x2484] ["TODO: RPT"] []
    -- rpt #3 || lsl acc,#1
  , check "RPT repeats an ordinary instruction too" [0xF603, 0xFF30] ["ACC << 4"] ["TODO"]
    -- movx tl,al; movl acc,xt
  , check "MOVX TL extends the sign into T" [0x5621, 0x00A9, 0xABA9] ["int16_t AL)", "ACC = AL;"] ["TODO"]
    -- mpy acc,al,#100; mov al,t
  , check "MPY ACC,loc16,#16bit leaves the operand in T" [0x34A9, 100, 0x92AC] ["0xffff0000) | AL;"] ["TODO", "T"]
    -- add al,ah; movb ah,#0; movb al,#0; movb al,#1,his
  , check "an addition sets the carry that HIS reads" [0x94A8, 0x9B00, 0x9A00, 0x56B7, 0x01A9] [">> 0x10"] ["TODO"]
    -- setc c (clrc c); movb acc,#k; and the instruction
  , check "ROL takes the carry from before it" [0x3B08, 0x0203, 0xFF53] ["return 7;"] ["TODO"]
  , check "ROR takes the carry from before it" [0x3B08, 0x0202, 0xFF52] ["return 0x80000001;"] ["TODO"]
  , check "ADDCU takes the carry from before it" [0x3B08, 0x0201, 0x0CA9] ["return 3;"] ["TODO"]
  , check "SBBU takes the carry from before it" [0x2908, 0x0210, 0x1DA8] ["return 0xf;"] ["TODO"]
    -- inc ar4; sb 3,eq; movb al,#5; lretr: the comparison is with the result
  , check "a read-modify-write sets the flags" [0x0AA4, 0x6103, 0x9A05] ["AR4 + 1", "if ("] ["TODO"]
    -- tbit ar4,#3; movb xar4,#0; movb al,#5; movb al,#7,tc
  , check "TC outlives the register it was read from" [0x43A4, 0xD400, 0x9A05, 0x56BD, 0x07A9] [">> 3"] ["TODO", "cmp.tc"]
    -- movl xar4,#0x3e1234; tbit *+xar4[0],#3; movw dp,#0x200;
    -- movb @2,#1,tc; movb @3,#1,tc
  , counted "a flag read from a device register reads it once"
      [(0, [0x8F3E, 0x1234, 0x43C4, 0x761F, 0x0200, 0x56BD, 0x0102, 0x56BD, 0x0103])] "c_3e1234" 2     -- (its declaration, and the read)
    -- and ier,#0; lcr 0x3d8020; or ier,#4
  , checkAt "a CPU control register is read again after a call" [(0, [0x7626, 0, 0x767D, 0x8020, 0x7623, 4]), (0x20, [0x7623, 8])]
      ["IER = IER | 4;"] ["TODO", "IER = 4;"]
    -- movb acc,#5; movl *+xar6[0],acc
  , check "the address for a struct result is a parameter" [0x0205, 0x1EC6] ["(uint32_t XAR6)"] ["TODO"]
    -- addb sp,#4; movl *-sp[2],acc; movl *-sp[4],xar4; ffc xar7,0x3d8020;
    -- subb sp,#4; lretr. There: movl acc,*-sp[2]; lb *xar7
  , checkAt "FFC pushes nothing: the argument next to the stack pointer is passed"
      [(0, [0xFE04, 0x1E42, 0xA844, 0x00FD, 0x8020, 0xFE84]), (0x20, [0x0642, 0x7620])] ["/*stk_m2*/ ACC)"] ["TODO", "XAR4)"]
    -- movl p,acc; lcr 0x3d8020; mov al,ph. There: mov pl,#7; mov al,pl
  , checkAt "a callee that changes PL leaves PH" [(0, [0xFF5A, 0x767D, 0x8020, 0x92AA]), (0x20, [0x28AB, 7, 0x92AB])]
      ["P = ACC;", "P >> 0x10"] ["TODO"]
  , checkAt "a jump table is a switch, as long as the comparison says" switch
      ["case 0:", "case 1:"] ["TODO", "case 3", "(*)"]
    -- setc sxm; pop st0; mov acc,*+xar4[0]
  , check "an instruction not lifted may change the sign extension mode" [0x3B01, 0x7613, 0x85C4] ["TODO: POP ST0", "sxm"] []
  ]
  where
    -- cmpb al,#2; sb d,hi; movz ar6,al; movl xar7,#0x3d8040; clrc sxm;
    -- movl acc,xar7; add acc,ar6<<1; movl xar7,acc; movl xar7,*+xar7[0];
    -- lb *xar7; d: movb al,#9; lretr; movb al,#4; lretr; movb al,#6; lretr
    switch = [ (0, [ 0x5202, 0x660B, 0x88A9, 0x76FD, 0x8040, 0x2901, 0x06A7, 0x5604, 0x01A6, 0x1EA7, 0xC5C7, 0x7620
                   , 0x9A09, 0x0006, 0x9A04, 0x0006, 0x9A06, 0x0006 ])
             , (0x40, [0x800E, 0x3D, 0x8010, 0x3D, 0x800C, 0x3D, 0x800E, 0x3D]) ]
    check what ws = checkAt what [(0, ws)]
    textOf parts = either id id (decompileFunc isa (image (laid parts)) flash)
    -- code at offsets from the start, LRETR between
    laid parts = foldl (\ws (o, x) -> take o (ws ++ repeat 0x0006) ++ x) [] parts
    counted what parts s n = testProperty what $ once $
      let text = textOf parts
      in counterexample text (length (filter (s `isPrefixOf`) (tails text)) == (n :: Int))
    checkAt what parts has hasNot = testProperty what $ once $
      let text = textOf parts
          says s = s `isInfixOf` text
      in counterexample text (conjoin [ counterexample ("not there: " ++ s) (says s) | s <- has ]
           .&&. conjoin [ counterexample ("there: " ++ s) (not (says s)) | s <- hasNot ])
