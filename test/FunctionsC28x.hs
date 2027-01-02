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
import           Data.Maybe (fromJust)
import           Data.Word (Word16, Word64)
import           Disasm.Core (Image(Image, imgRead, imgSpans), Isa(isaSem))
import           Disasm.Decompile
  ( Form(AsC)
  , analyse
  , declaredPointers
  , decompileFrom
  , decompileFunc
  , frontOfReady
  , functionsOf
  , ready
  )
import           Disasm.Decompile.Place (Fit(ftKeeps), replaceable)
import           Disasm.ISA.C28x (isa)
import           Disasm.Image (Copy(Copy), withCopies)
import           Disasm.Notes (noNotes)
import           Kept (keptSame)
import           Numeric (showHex)
import           Test.Tasty (TestTree, testGroup)
import           Test.Tasty.QuickCheck ((.&&.), (===), conjoin, counterexample, once, testProperty)

flash :: Word64
flash = 0x3d8000

-- | The words given, then LRETR everywhere.
image :: [Word16] -> Image
image ws = Image { imgSpans = [(flash, 0x100)], imgRead = word }
  where
    word a | a >= flash, a < flash + 0x100 = Just (case drop (fromIntegral (a - flash)) ws of { (w : _) -> w; [] -> 0x0006 })
           | otherwise = Nothing

c28xFunctionTests :: TestTree
c28xFunctionTests = testGroup "whole C28x functions"
    -- mov ph,@al; lcr 0x3d8020; xor al,@ph. There: movb al,#5
  [ replacing "a function whose caller keeps a register across the call is replaced with what saves it"
      [(0, [0x2FA9, 0x767D, 0x8020, 0x70AA]), (0x20, [0x9A05])] 0x20 (Just "keeps PH")
    -- (the caller itself, compiled, keeps its own)
  , replacing "the function that keeps one across its call is" [(0, [0x2FA9, 0x767D, 0x8020, 0x70AA]), (0x20, [0x9A05])] 0 Nothing
  , replacing "one whose caller does not is" [(0, [0x767D, 0x8020]), (0x20, [0x9A05])] 0x20 Nothing
    -- mov al,*+xar6[0]: nobody calls it, and C passes no pointer in XAR6
  , replacing "a function that takes a value where C would not put it is not replaced" [(0, [0x92C6])] 0 (Just "where C would not put them")
  , replacing "one that takes it where C puts it is" [(0, [0x92C4])] 0 Nothing
    -- FFC XAR7 to a helper that returns with LB *XAR7
  , replacing "a function that calls a helper by the link register is" [(0, [0x00FD, 0x8020]), (0x20, [0x0205, 0x7620])] 0 Nothing
  , replacing "but not if the helper changes a register that C keeps" [(0, [0x00FD, 0x8020]), (0x20, [0xD105, 0x0205, 0x7620])] 0 (Just "calling sub_3d8020")
  , check "POP RPC takes the return address from the stack, two words down" [0x0007]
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
      ["XAR4 = XAR4 + 1;", "= XAR7->f1;", "= XAR7->f2;", "| XAR7->f0;"] ["TODO", "->f3"]
  , check "PREAD alone copies one" [0x2484] ["*XAR4 = *XAR7;"] ["TODO", "+ 1"]
  , check "PREAD that changes XAR7 is left out" [0x2487] ["TODO: PREAD"] []
  , check "a PREAD repeated too often to write out is left out" [0xF6FF, 0x2484] ["TODO: RPT"] []
    -- rpt #3 || lsl acc,#1
  , check "RPT repeats an ordinary instruction too" [0xF603, 0xFF30] ["ACC << 4"] ["TODO"]
    -- movx tl,al; movl acc,xt
  , check "MOVX TL extends the sign into T" [0x5621, 0x00A9, 0xABA9] ["int16_t AL)", "return AL;"] ["TODO"]
    -- mpy acc,al,#100; mov al,t
  , check "MPY ACC,loc16,#16bit leaves the operand in T" [0x34A9, 100, 0x92AC] ["0xffff0000) | AL;"] ["TODO", "T"]
    -- add al,ah; movb ah,#0; movb al,#0; movb al,#1,his
  , check "an addition sets the carry that HIS reads" [0x94A8, 0x9B00, 0x9A00, 0x56B7, 0x01A9] ["cmp_c_ = (uint16_t)((uint32_t)AL + AH) < AL;"] ["TODO"]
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
  , check "the address for a struct result is a parameter" [0x0205, 0x1EC6] ["(volatile uint32_t *XAR6)"] ["TODO"]
    -- addb sp,#4; movl *-sp[2],acc; movl *-sp[4],xar4; ffc xar7,0x3d8020;
    -- subb sp,#4; lretr. There: movl acc,*-sp[2]; lb *xar7
  , checkAt "FFC pushes nothing: the argument next to the stack pointer is passed"
      [(0, [0xFE04, 0x1E42, 0xA844, 0x00FD, 0x8020, 0xFE84]), (0x20, [0x0642, 0x7620])] ["/*stk_m2*/ ACC)"] ["TODO", "XAR4)"]
    -- addb sp,#2; movl *-sp[2],acc; lcr 0x3d8020; movl acc,*-sp[2]; subb sp,#2;
    -- lretr. There: movl acc,*-sp[4]; lsl acc,#1; movl *-sp[4],acc; movb acc,#0
    -- (the proved check takes no result back in a call's slots, its (c):
    -- the frame is the shared stack's, the slot passed and read back)
  , checkAt "a result in the slot the argument came in"
      [(0, [0xFE02, 0x1E42, 0x767D, 0x8020, 0x0642, 0xFE82]), (0x20, [0x0644, 0xFF30, 0x1E44, 0x0200])]
      ["got_m4 = sub_3d8020(/*stk_m4*/ *(uint32_t *)(sp0));", "*(uint32_t *)(sp0) = got_m4;"] ["TODO"]
    -- addul p,*-sp[4]; addcl acc,*-sp[6]; lretr (no caller is known)
  , check "a 64-bit sum is returned whole: the carry is no use of its low half" [0x5657, 0x0044, 0x5640, 0x0046]
      ["uint64_t sub_3d8000("] ["TODO"]
    -- addb sp,#2; movl p,*-sp[6]; movl *-sp[2],p; movl p,*-sp[8]; movl acc,*-sp[2]; subb sp,#2
  , check "a register kept on the stack in between is a result all the same" [0xFE02, 0xA346, 0xA942, 0xA348, 0x0642, 0xFE82]
      ["uint64_t sub_3d8000("] ["TODO"]
    -- movl xar7,*-sp[10]; addul p,*-sp[4]; addcl acc,*-sp[6]; lcr *xar7
  , check "a 64-bit sum is passed whole through a pointer" [0xC54A, 0x5657, 0x0044, 0x5640, 0x0046, 0x3E67]
      ["/*P*/ P"] ["TODO"]
    -- movl xar7,*-sp[10]; movl p,*-sp[6]; movl xar1,p; lcr *xar7: the copy
    -- keeps P, it does not use it up
  , check "P copied before a call through a pointer is passed all the same" [0xC54A, 0xA346, 0xA9A1, 0x3E67]
      ["/*P*/ "] ["TODO"]
    -- movl acc,*-sp[4]; sb +3,eq; lcr 0x3d8020; lretr (no caller is known).
    -- There: addul p,*-sp[4]; addcl acc,*-sp[6]
  , checkAt "a 64-bit result of the call before a return that another way reaches too"
      [(0, [0x0644, 0x6103, 0x767D, 0x8020]), (0x20, [0x5657, 0x0044, 0x5640, 0x0046])]
      ["uint64_t sub_3d8000("] ["TODO"]
    -- addb sp,#2; movz ar4,sp; subb xar4,#2; mov *-sp[2],ar2; addl xar4,acc;
    -- mov al,*+xar4[0]; subb sp,#2: AR2 is stored where the pointer may read,
    -- not saved
  , check "a register stored in the frame whose address is known, and not loaded again, is no save" [0xFE02, 0x5CAD, 0xDC82, 0x7A42, 0x5601, 0x00A4, 0x92C4, 0xFE82]
      ["= AR2;"] ["TODO"]
    -- movl p,acc; lcr 0x3d8020; mov al,ph. There: mov pl,#7; mov al,pl
    -- movl xar4,#0x8040; lcr *xar7: C passes a pointer in XAR4, and only one
  , check "an argument in XAR4 of a call through a pointer is a pointer" [0x8F00, 0x8040, 0x3E67]
      ["void *))XAR7)(", "/*XAR4*/ (void *)"] ["TODO", "(*)())"]
  , checkAt "a callee that changes PL leaves PH" [(0, [0xFF5A, 0x767D, 0x8020, 0x92AA]), (0x20, [0x28AB, 7, 0x92AB])]
      ["PH = AH;", "| PH;"] ["TODO"]
  , checkAt "a jump table is a switch, as long as the comparison says" switch
      ["case 0:", "case 1:"] ["TODO", "case 3", "(*)"]
    -- movl xar7,acc; movb acc,#3; cmpl acc,xar7; sb default,lo; ...; addl xar7,acc; ...
  , checkAt "a jump table that the comparison jumps to" switchTo
      ["case 0:", "case 1:"] ["TODO", "case 3", "(*)"]
  , checkAt "a jump table whose comparison is two instructions before its branch" switchMoved
      ["case 0:", "case 1:"] ["TODO", "case 3", "(*)"]
    -- movl xar7,acc; movb acc,#3; cmpl acc,xar7; sb default,lo; ...; addl xar7,acc; ...
  , checkAt "a jump table with an index of 32 bits, added to XAR7" switch32
      ["case 0:", "case 1:"] ["TODO", "case 4", "(*)"]
    -- The FPU (SPRUHS1). movz ar6,al; rptb end,ar6; mov32 r0h,*xar4; mpyf32
    -- r0h,r1h,r0h; nop; addf32 r0h,#1.0,r0h; nop; mov32 *xar4++,r0h
  , check "a repeat block is a loop" [0x88A9, 0xB50A, 0x00A6, 0xE2AF, 0x00C4, 0xE700, 0x0008, 0x7700, 0xE88F, 0xE000, 0x7700, 0xE203, 0x0084]
      ["do {", "(R1H * *XAR4) + 1.0f;", "XAR4 = XAR4 + 1;", "while (RC != 0);"] ["TODO", "goto"]
    -- lcr 0x3fb510, whose second word would be an rptb; nops
  , check "an operand that looks like RPTB repeats nothing" (0x767F : 0xB510 : replicate 0x12 0x7700) ["sub_3fb510("] ["TODO", "RC", "do {"]
    -- rptb with an instruction across the end of its block
  , check "a repeat block that ends inside an instruction is a hole" [0xB501, 0x00A6, 0xE2AF, 0x00C4] ["TODO"] []
    -- rpt al || macf32 r7h,r3h,*xar4++,*xar7++; mov32 acc,r3h
  , check "a repeated MACF32 takes turns between two sums" [0xF7A9, 0xE250, 0x1F84, 0xBFA9, 0x0F1E]
      ["R3H = R3H + R2H;", "if (RC == 0) break;", "R7H = R7H + R6H;", "while (RC != 0);"] ["TODO", "goto"]
    -- rpt #99 || lsl acc,#1
  , check "an instruction repeated too often to write out is a loop" [0xF663, 0xFF30] ["RC = 0x64;", "while (RC != 0);"] ["TODO"]
    -- mpyf32 r1h,r2h,r3h || mov32 *xar4++,r1h
  , check "a store beside a product stores the register as it was" [0xE006, 0x8984] ["*XAR4 = R1H;"] ["TODO"]
    -- moviz r0h,#1.5; addf32 r0h,#2.0,r0h; mov32 acc,r0h
  , check "floats: constants, and a sum" [0xE801, 0xFE00, 0xE890, 0x0000, 0xBFA9, 0x0F12] ["return 0x40600000;"] ["TODO"]
    -- cmpf32 r0h,r1h; movst0 nf,zf; movb al,#1,gt
  , check "a comparison of floats, by way of ST0" [0xE694, 0x0008, 0xAD14, 0x56B2, 0x01A9] ["R1H < R0H"] ["TODO"]
  , check "MOVST0 of one flag of a comparison is left out" [0xE694, 0x0008, 0xAD10] ["TODO: MOVST0"] []
    -- setc sxm; lpaddr; mov acc,*+xar4[0]
  , check "an instruction not lifted may change the sign extension mode" [0x3B01, 0x561E, 0x85C4] ["TODO: LPADDR", "sxm"] []
    -- What an instruction computes, from constants: the C is one number.
    -- movb acc,#k (02kk), movl p,acc (ff5a), mov t,al (2da9), ...
  , check "CSB counts the sign bits less one" [0x0205, 0x5635, 0x92AC] ["return 0x1c;"] ["TODO"]
  , check "CSB of a negative number" [0x0205, 0xFF55, 0xFF54, 0x5635, 0x92AC] ["return 0x1c;"] ["TODO"]
  , check "CSB of 0" [0x0200, 0x5635, 0x92AC] ["return 0x1f;"] ["TODO"]
  , check "FLIP reverses the bits" [0x9A05, 0x5670] ["| 0xa000;"] ["TODO"]
  , check "ZALR" [0x9A05, 0x5613, 0x00A9] ["return 0x58000;"] ["TODO"]
    -- NORM: 5 is moved up 28 times, and XAR4 counts
  , check "NORM counts the steps in XARn" [0x0205, 0xD400, 0xF61F, 0xFF7C, 0x92A4] ["return 0x5000001c;"] ["TODO"]
  , check "NORM leaves the number normalized" [0x0205, 0xD400, 0xF61F, 0xFF7C] ["return 0x50000000;"] ["TODO"]
    -- acc = 1, p = 6, al = 1: sqra @al adds P, and P is 1 (the result is ACC:P)
  , check "SQRA adds the last product" [0x0206, 0xFF5A, 0x0201, 0x5615, 0x00A9] ["return 0x700000001;"] ["TODO"]
  , check "SQRA leaves the square in P" [0x0206, 0xFF5A, 0x0203, 0x5615, 0x00A9, 0xA9A9] ["return 9;"] ["TODO"]
  , check "SQRS subtracts it" [0x0206, 0xFF5A, 0x0208, 0x5611, 0x00A9] ["return 0x200000040;"] ["TODO"]
    -- p = 0x50; spm -2; movl acc,p << pm; and with spm +1
  , check "SPM -2 shifts the product right" [0x0250, 0xFF5A, 0xFF6B, 0x16AC] ["return 0x14;"] ["TODO"]
  , check "SPM +1 shifts it left" [0x0250, 0xFF5A, 0xFF68, 0x16AC] ["return 0xa0;"] ["TODO"]
    -- mov al,#3; mov pm,al; movl acc,p << pm
  , check "MOV PM,AX" [0x0250, 0xFF5A, 0x9A03, 0x5638, 0x16AC] ["return 0x14;"] ["TODO"]
    -- setc sxm; push st0; clrc sxm; pop st0; mov al,#-1; mov acc,al
  , check "POP ST0 puts the modes back" [0x3B01, 0x7618, 0x2901, 0x7613, 0x9AFF, 0x85A9] ["return 0xff;"] ["TODO", "ST0", "sxm"]
    -- V and OVC. twice: movb acc,#1; lsl acc,#16; lsl acc,#14; addl acc,@acc
    -- is 0x80000000, which overflows. zap ovc is 565c, movu al,ovc 5628 00a9.
    -- b *+3,ov; movb acc,#1
  , check "OV is taken after an overflow" (twice ++ [0x0200, 0xFFEB, 3, 0x0201]) ["ACC = 0;"] ["TODO", "if"]
  , check "OV clears the flag it tests" (twice ++ [0x0200, 0xFFEB, 3, 0x0209, 0xFFEB, 3, 0x0207]) ["ACC = 7;"] ["TODO", "if"]
  , check "OVC counts an overflow up" (0x565C : twice ++ ovc) ["return 1;"] ["TODO"]
  , check "and one at the other end down, in six bits" (twice ++ [0x565C, 0x07A9] ++ ovc) ["return 0x3f;"] ["TODO"]
  , check "ADDUL counts carries up" (twice ++ [0x565C, 0x5653, 0x00A9] ++ ovc) ["return 1;"] ["TODO"]
  , check "MOV loc16,OVC is its upper bits" (0x565C : twice ++ [0x0200, 0x5629, 0x00A9]) ["return 0x400;"] ["TODO"]
  , check "in overflow mode ACC saturates" (0x3B02 : twice) ["return 0x7fffffff;"] ["TODO", "OVM"]
  , check "and OVC does not count" ([0x565C, 0x3B02] ++ twice ++ ovc) ["return 0;"] ["TODO"]
  , check "SAT goes by OVC" (0x565C : twice ++ [0xFF57]) ["return 0x7fffffff;"] ["TODO"]
  , check "SAT64 fills P" (0x565C : twice ++ [0x563E, 0x06AB]) ["return 0xffffffff;"] ["TODO"]
    -- movb al,#0x3f; movu ovc,@al; sat acc, and 0x400 with mov ovc,@al
  , check "MOVU OVC takes the low six bits" [0x9A3F, 0x5662, 0x00A9, 0xFF57] ["return 0x80000000;"] ["TODO"]
  , check "MOV OVC takes the high six bits" [0x0201, 0xFF39, 0x5602, 0x00A9, 0xFF57] ["return 0x7fffffff;"] ["TODO"]
    -- cmp64 acc:p; b *+4,lt; movb acc,#7; lretr; movb acc,#9
  , check "CMP64 sees the sign there would be without the overflow" ([0x0200, 0xFF5A] ++ twice ++ [0x565E, 0xFFE4, 4, 0x0207, 0x0006, 0x0209])
      ["return 0x700000000;"] ["TODO", "return 9"]
  , check "POP ST0 puts OVC back" ([0x290D, 0x565C] ++ twice ++ [0x7618, 0x565C, 0x7613] ++ ovc) ["return 1;"] ["TODO"]
    -- ARP: the auxiliary register that * means. nop *,arp4 is 77b4
  , check "* is the register ARP was set to" [0x77B4, 0x92B9] ["*XAR4"] ["TODO", "arp", "XAR5"]
    -- mov al,*xar5++; add al,*
  , check "an access through XARn sets ARP" [0x9285, 0x94B8] ["XAR5"] ["TODO", "arp", "XAR4"]
  , check "an unknown ARP is seen" [0x92B8] ["arp"] ["TODO"]
  , check "ADRK" [0x77B4, 0xFC05, 0x06A4] ["XAR4 + 5"] ["TODO", "arp"]
  , check "SBRK" [0x77B4, 0xFD05, 0x06A4] ["XAR4 - 5"] ["TODO", "arp"]
    -- movb xar0,#5; movb xar4,#3; nop *,arp4; cmpr; b *+3,tc; movb acc,#1
  , check "CMPR 1 is AR0 above the current register" (compared 0x5619) ["ACC = 0;"] ["TODO", "if"]
  , check "CMPR 2 is AR0 below it" (compared 0x5618) ["ACC = 1;"] ["TODO", "if"]
    -- mov *++,al,eq
  , check "a conditional move through *++ stores before the step" [0x77B4, 0x562A, 0x01B9] ["= (uint32_t)XAR4;"] ["TODO", "arp", "XAR5"]
    -- movb xar1,#k; movb xar6,#7; nop *ar6%++; movl acc,xar6
  , check "*AR6%++ goes on in the buffer" [0xD109, 0xBE07, 0x77BF, 0x06A6] ["XAR6 = 8;"] ["TODO"]
  , check "and back to its start at the end" [0xD107, 0xBE07, 0x77BF, 0x06A6] ["XAR6 = 0;"] ["TODO"]
  , check "NORM ACC,*++ counts in the current register" [0x0205, 0xD400, 0x77B4, 0xF61F, 0x565A, 0x92A4] ["return 0x5000001c;"] ["TODO"]
    -- to the top 64K
    -- addb sp,#18; movl p,xar4; movl *-sp[16],p; lcr *xar7; subb sp,#18
  , check "P set and kept in the frame before a call through a pointer is its argument" [0xFE12, 0xA3A4, 0xA950, 0x3E67, 0xFE92] ["/*P*/"] ["TODO"]
  , check "XCALL" [0x56EF, 0x1234] ["sub_3f1234("] ["TODO"]
  , check "XB *AL" [0x5614] ["0x3f0000"] ["TODO"]
  , check "XRETC returns if the condition holds" [0x0200, 0x5200, 0x56F1, 0x0201] ["ACC = 0;"] ["TODO", "= 1"]
  , check "XBANZ tests the register before it moves" [0x77B4, 0xD401, 0x560B, 0x1234] ["code at 0x3f1234"] ["arp"]
  , check "XMAC has its table in the top 64K" [0x8484, 0x1000, 0x06AB] ["c_3f1000"] ["TODO"]
    -- loopz *+xar4[0],#8
  , check "LOOPZ waits for a bit" [0x2CC4, 8] ["& 8", "while (", "volatile"] ["TODO"]
    -- movb al,#7; push al; movb al,#0; pop ah; mov al,ah
  , check "PUSH and POP of a word" [0x9A07, 0x22A9, 0x9A00, 0x2AA8, 0x92A8] ["return 0x70007;"] ["TODO"]
    -- dmov *+xar4[0]
    -- Instructions that no program of the round trip has. Each gets its
    -- operands as constants: movb acc,#k; movl xar4,acc (movl p,acc; mov
    -- t,al), and leaves its result in ACC, or in ACC:P
  , gives "MINCUL with the high halves equal" [0x0209, 0xFF5A, 0x0205, 0x1EA4, 0x0200, 0x5659, 0x00A4, 0x06AB] 5
  , gives "MINCUL keeps P when its high half was less" [0x0209, 0xFF5A, 0x0205, 0x1EA4, 0x0200, 0xFF55, 0x5659, 0x00A4, 0x06AB] 9
  , gives "MINCUL takes the other when its high half was" [0x0203, 0xFF5A, 0x0205, 0x1EA4, 0x0201, 0x5659, 0x00A4, 0x06AB] 5
  , gives "QMPYAL adds the last product" [0x0210, 0x1EA4, 0xFF2F, 0x4000, 0x87A9, 0x0203, 0xFF5A, 0x0207, 0x5646, 0x00A4] 0xa00000002
  , gives "QMPYAL leaves the high half of the next" [0x0210, 0x1EA4, 0xFF2F, 0x4000, 0x87A9, 0x0203, 0xFF5A, 0x0207, 0x5646, 0x00A4, 0x06AB] 2
  , gives "QMPYSL subtracts the last product" [0x0210, 0x1EA4, 0xFF2F, 0x4000, 0x87A9, 0x0203, 0xFF5A, 0x0207, 0x5645, 0x00A4] 0x400000002
  , gives "QMPYL" [0x0210, 0x1EA4, 0xFF2F, 0x4000, 0x87A9, 0x5667, 0x00A4, 0x06AB] 2
  , gives "SUBRL takes the location from ACC" [0x0203, 0x1EA4, 0x020A, 0x5649, 0x00A4, 0x06A4] 7
  , gives "SUBR takes the location from AX" [0x0203, 0x1EA4, 0x020A, 0xEAA4, 0x06A4] 7
  , gives "SUBUL" [0x0203, 0x1EA4, 0x020A, 0x5655, 0x00A4] 7
  , gives "SUBL ACC,P" [0x0203, 0xFF5A, 0x020A, 0x11AC] 7
  , gives "TSET sets a bit" [0x0205, 0x560D, 0x03A9] 0xd
  , gives "TCLR clears a bit" [0x0205, 0x5609, 0x02A9] 1
  , gives "TBIT loc16,T counts from the top" [0x020C, 0x2DA9, 0x0208, 0x5625, 0x00A9, 0x0200, 0x56BD, 0x07A9] 7
  , gives "SFR ACC,T goes by SXM: signed" [0x0202, 0x2DA9, 0x3B01, 0x020F, 0xFF55, 0xFF51] 0xfffffffc
  , gives "SFR ACC,T goes by SXM: unsigned" [0x0202, 0x2DA9, 0x2901, 0x020F, 0xFF55, 0xFF51] 0x3ffffffc
  , gives "ASR AX,T" [0x0202, 0x2DA9, 0x020F, 0xFF55, 0xFF64] 0xfffffffc
  , gives "LSL ACC,T" [0x0202, 0x2DA9, 0x0205, 0xFF50] 0x14
  , gives "MOV ACC,loc16<<T" [0x0203, 0x2DA9, 0x0205, 0x1EA4, 0x5606, 0x00A4] 0x28
  , gives "ADD ACC,loc16<<T" [0x0203, 0x2DA9, 0x0205, 0x1EA4, 0x0202, 0x5623, 0x00A4] 0x2a
  , gives "SUB ACC,loc16<<T" [0x0203, 0x2DA9, 0x0205, 0x1EA4, 0x0230, 0x5627, 0x00A4] 8
  , gives "CMPL ACC,P" [0x0205, 0xFF5A, 0x0205, 0xFF59, 0x56B1, 0x07A9] 7
  , gives "MPYA P,loc16,#16bit adds the last product" [0x0205, 0x1EA4, 0x0203, 0xFF5A, 0x0204, 0x15A4, 0x0006] 0x70000001e
  , gives "MPYA P,loc16,#16bit makes the next" [0x0205, 0x1EA4, 0x0203, 0xFF5A, 0x0204, 0x15A4, 0x0006, 0x06AB] 0x1e
  , gives "MPYA P,T,loc16" [0x0205, 0x1EA4, 0x0206, 0x2DA9, 0x0203, 0xFF5A, 0x0204, 0x17A4] 0x70000001e
  , gives "MPYS P,T,loc16" [0x0205, 0x1EA4, 0x0206, 0x2DA9, 0x0203, 0xFF5A, 0x0204, 0x13A4] 0x10000001e
  , gives "MPY P,loc16,#16bit" [0x0205, 0x1EA4, 0x8CA4, 0x0006, 0x06AB] 0x1e
  , gives "MOVS T,loc16 subtracts the last product" [0x0205, 0x1EA4, 0x0203, 0xFF5A, 0x0204, 0x11A4] 1
  , gives "AND ACC,#16bit<<#16" [0x0200, 0xFF55, 0x5608, 0x1234] 0x12340000
  , gives "OR ACC,#16bit<<#16" [0x0205, 0x564A, 0x1234] 0x12340005
  , gives "XOR ACC,#16bit<<#16" [0x0200, 0xFF55, 0x564E, 0x1234] 0xedcbffff
  , gives "MOV loc16,ACC<<4" [0x0200, 0x1EA4, 0x0205, 0x562D, 0x03A4, 0x06A4] 0x50
  , gives "MOVH loc16,ACC<<4" [0x0200, 0x1EA4, 0x0200, 0xFF55, 0x562F, 0x03A4, 0x06A4] 0xffff
  , gives "MOVB AX.LSB,loc16" [0x0205, 0x1EA4, 0x0200, 0xC6A4] 5
  , gives "MOVB loc16,AX.MSB" [0x0200, 0x1EA4, 0x020F, 0xFF55, 0xC8A4, 0x06A4] 0xff
  , gives "BAR jumps if two registers are equal" [0xD405, 0xD505, 0x8FA5, 0x0003, 0x0201, 0x0202] 2
    -- (the two reads stay in order; whether a device is there was asked of
    -- a byte, which is no access here)
  , check "a device's register plus memory" [0x8F00, 0x7057, 0x92C4, 0x94C5] ["SciaRegs.SCIRXBUF;", "+ *XAR5"] ["TODO"]
  , check "two narrow arguments are two" [0x8F00, 0x9000, 0x96C4, 0x97CC, 0x0200] ["(uint16_t AL, uint16_t AH)"] ["TODO"]
  , check "and one wide is one" [0x8F00, 0x9000, 0x1EC4, 0x0200] ["(uint32_t ACC)"] ["TODO"]
  , finds "an interrupt handler, by the vector table it is written to" id
      [(0, [0x8F3D, 0x8020, 0x8F40, 0x0D1A, 0xA8C5]), (0x20, [0x7602])] [0] [0, 0x20] []
  , finds "no interrupt handler in what is written to other memory" id
      [(0, [0x8F3D, 0x8020, 0x8F40, 0x9000, 0xA8C5]), (0x20, [0x7602])] [0] [0] [0x20]
  , finds "a task, by its address given to a function, where code is" id
      [(0, [0x8F3D, 0x8020, 0x767D, 0x8030]), (0x20, [0x767D, 0x8030])] [0] [0, 0x20, 0x30] []
  , finds "no task where the address leads to a table" id
      [(0, [0x8F3D, 0x8020, 0x767D, 0x8030]), (0x20, [0x1234, 0x0007, 0xFFFF, 0x767D, 0x8030])] [0] [0, 0x30] [0x20]
  , check "a function's address goes by its name" [0x8F3D, 0x8000, 0x8F40, 0x0D1A, 0xA8C5] ["PieVectTable.TINT1.all = (uint32_t)sub_3d8000;"] ["TODO"]
  , finds "the function the image starts with a jump to" id [(0, [0x007D, 0x8020]), (0x20, [0x9A07])] [] [0x20] []
  , finds "no function where there is no instruction" id
      [(0, [0x767D, 0x8020, 0x767D, 0x8030]), (0x20, [0xFFFF])] [] [0x30] [0x20]
    -- (0x12000 is RAM)
  , finds "a function where it runs, not where it is copied from" (either error id . withCopies [Copy (flash + 0x20) 0x12000 0x10])
      [(0, [0x7641, 0x2000, 0x767D, 0x8020]), (0x20, [0x9A07])] [] [0x12000 - flash] [0x20]
  , testProperty "a copy is of the image, and not over it" $ once $
      let copied c = either (const False) (const True) (withCopies c (image []))
      in map copied [ [Copy flash 0x12000 0x100], [Copy flash 0x12000 0x101], [Copy (flash + 0x10) (flash + 0x80) 0x10]
                    , [Copy flash 0x12000 0x10, Copy flash 0x13000 0x10], [Copy flash 0x12000 0x20, Copy 0x12010 0x13000 0x10], [Copy flash 0x12000 0] ]
         === [True, False, False, False, True, False]
  , check "DMOV copies a word one up" [0xA5C4] ["XAR4->f1 = XAR4->f0;"] ["TODO"]
  ]
  where
    -- cmpb al,#2; sb d,hi; movz ar6,al; movl xar7,#0x3d8040; clrc sxm;
    -- movl acc,xar7; add acc,ar6<<1; movl xar7,acc; movl xar7,*+xar7[0];
    -- lb *xar7; d: movb al,#9; lretr; movb al,#4; lretr; movb al,#6; lretr
    switch = [ (0, [ 0x5202, 0x660B, 0x88A9, 0x76FD, 0x8040, 0x2901, 0x06A7, 0x5604, 0x01A6, 0x1EA7, 0xC5C7, 0x7620
                   , 0x9A09, 0x0006, 0x9A04, 0x0006, 0x9A06, 0x0006 ])
             , (0x40, [0x800E, 0x3D, 0x8010, 0x3D, 0x800C, 0x3D, 0x800E, 0x3D]) ]
    -- the same with: cmpb al,#2; sb table,los; movb al,#9; lretr; table: ...
    switchTo = [ (0, [ 0x5202, 0x6903, 0x9A09, 0x0006, 0x88A9, 0x76FD, 0x8040, 0x2901, 0x06A7, 0x5604, 0x01A6, 0x1EA7, 0xC5C7, 0x7620
                     , 0x9A04, 0x0006, 0x9A06, 0x0006 ])
               , (0x40, [0x800E, 0x3D, 0x8010, 0x3D, 0x8002, 0x3D, 0x800E, 0x3D]) ]
    -- the same with: cmpb al,#2; movz ar6,al; sb d,hi; movl xar7,#0x3d8040; ...
    switchMoved = [ (0, [ 0x5202, 0x88A9, 0x660A, 0x76FD, 0x8040, 0x2901, 0x06A7, 0x5604, 0x01A6, 0x1EA7, 0xC5C7, 0x7620
                        , 0x9A09, 0x0006, 0x9A04, 0x0006, 0x9A06, 0x0006 ])
                  , (0x40, [0x800E, 0x3D, 0x8010, 0x3D, 0x800C, 0x3D, 0x800E, 0x3D]) ]
    switch32 = [ (0, [ 0x1EA7, 0x0203, 0x0FA7, 0x6809, 0x06A7, 0x76FD, 0x8040, 0xFF30, 0x5601, 0x00A7, 0xC5C7, 0x7620
                     , 0x9A09, 0x0006, 0x9A04, 0x0006, 0x9A06, 0x0006 ])
               , (0x40, [0x800E, 0x3D, 0x8010, 0x3D, 0x800C, 0x3D, 0x800E, 0x3D]) ]
    compared op = [0x0200, 0xD005, 0xD403, 0x77B4, op, 0xFFED, 3, 0x0201]
    twice = [0x0201, 0xFF3F, 0xFF3D, 0x07A9]
    ovc = [0x0200, 0x5628, 0x00A9]
    gives name ws k = testProperty name $ once $
      let text = textOf [(0, ws)]
      in counterexample text (any (`elem` map (dropWhile (== ' ')) (lines text)) [ what ++ hexOf k ++ ";" | what <- ["return ", "ACC = ", "AL = ", "XAR4 = "] ])
    hexOf k = if k < (10 :: Integer) then show k else "0x" ++ showHex k ""
    finds what how parts roots there notThere = testProperty what $ once $
      let fs = functionsOf (analyse isa (how (image (laid parts))) (map (flash +) roots))
      in counterexample (unwords (map (`showHex` "") fs)) (all ((`elem` fs) . (flash +)) there && not (any ((`elem` fs) . (flash +)) notThere))
    check what ws = checkAt what [(0, ws)]
    -- whether replace refuses to put C in the place of the function at
    -- this offset (and why), with all the code's functions known
    replacing what parts at refused = testProperty what $ once $
      let img = image (laid parts)
          prog = analyse isa img [ flash + fromIntegral o | (o, _) <- parts ]
          got = do
            (_, ps) <- decompileFrom (ready isa img prog) (frontOfReady isa img (ready isa img prog)) AsC isa img noNotes (functionsOf prog)
            replaceable isa (fromJust (isaSem isa)) prog (declaredPointers ps) [] img (flash + at)
      in counterexample (show got) $ case (refused, got) of
           (Nothing, Right f)  -> null (ftKeeps f)
           (Just why, Right f) -> not (null (ftKeeps f)) && why `isInfixOf` ("keeps " ++ unwords (ftKeeps f))
           (Just why, Left e)  -> why `isInfixOf` e
           _                   -> False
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
           .&&. conjoin [ counterexample ("there: " ++ s) (not (says s)) | s <- hasNot ]
           .&&. keptSame isa (image (laid parts)) noNotes [flash])
