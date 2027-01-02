-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Small whole functions in x86-64 machine code, through the whole
-- decompiler: how floats are passed, returned, copied and compared, and
-- that an instruction it does not know hides only itself. (That the lifted
-- instructions are right is checked against the CPU, "Cpu".)
module FunctionsX86
  ( x86FunctionTests
  ) where

import           Data.List (isInfixOf)
import           Data.Word (Word64, Word8)
import           Disasm.Core (Image(Image, imgRead, imgSpans))
import           Disasm.Decompile (decompileFunc)
import           Disasm.ISA.X86_64 (isa)
import           Disasm.Notes (noNotes)
import           Kept (keptSame)
import           Test.Tasty (TestTree, testGroup)
import           Test.Tasty.QuickCheck ((.&&.), conjoin, counterexample, expectFailure, once, testProperty)

base :: Word64
base = 0x400000

-- | The bytes given, then RET everywhere.
image :: [Word8] -> Image
image bs = Image { imgSpans = [(base, 0x100)], imgRead = byte }
  where
    byte a | a >= base, a < base + 0x100 = Just (case drop (fromIntegral (a - base)) bs of { (b : _) -> fromIntegral b; [] -> 0xC3 })
           | otherwise = Nothing

x86FunctionTests :: TestTree
x86FunctionTests = testGroup "whole x86 functions"
  [ -- movaps xmm2,xmm0; movaps xmm0,xmm1; comiss xmm1,xmm2; ja +4; mulss xmm0,xmm2
    check "a float in a register copied whole is a float"
      [0x0F, 0x28, 0xD0, 0x0F, 0x28, 0xC1, 0x0F, 0x2F, 0xCA, 0x77, 0x04, 0xF3, 0x0F, 0x59, 0xC2]
      ["float sub_400000(float xmm0, float xmm1)", "xmm2 < xmm1", "xmm0_2 * xmm2"] ["TODO", "double", "as_"]
    -- movapd xmm1,xmm0; pxor xmm0,xmm0; cvtsi2sd xmm0,edi; mulsd xmm0,xmm1
  , check "a double is one"
      [0x66, 0x0F, 0x28, 0xC8, 0x66, 0x0F, 0xEF, 0xC0, 0xF2, 0x0F, 0x2A, 0xC7, 0xF2, 0x0F, 0x59, 0xC1]
      ["double sub_400000(uint64_t rdi, double xmm0d)", "(double)(int32_t)rdi * xmm0d"] ["TODO", "as_"]
    -- pxor xmm1,xmm1; ucomiss xmm0,xmm1; jp +6; jne +4; movss xmm0,xmm2
  , check "equal, and neither a NaN, is =="
      [0x66, 0x0F, 0xEF, 0xC9, 0x0F, 0x2E, 0xC1, 0x7A, 0x06, 0x75, 0x04, 0xF3, 0x0F, 0x10, 0xC2]
      ["!(xmm0 == 0.0f)"] ["TODO", "||", "&&", "double"]
    -- addsd xmm0,[rsp+8]: the caller knows the size of what is on the
    -- stack, not that it is a double
  , check "a parameter on the stack is not declared by its use"
      [0xF2, 0x0F, 0x58, 0x44, 0x24, 0x08] ["uint64_t stk_8", "as_f64(stk_8)"] ["TODO", "double stk"]
    -- sub rsp,8; pxor xmm0,xmm0; cvtsi2ss xmm0,esi; call rdi; add rsp,8;
    -- addss xmm0,xmm0
  , check "a call through a pointer passes a float and returns one"
      [ 0x48, 0x83, 0xEC, 0x08, 0x66, 0x0F, 0xEF, 0xC0, 0xF3, 0x0F, 0x2A, 0xC6, 0xFF, 0xD7, 0x48, 0x83, 0xC4, 0x08
      , 0xF3, 0x0F, 0x58, 0xC0 ]
      ["(*(float (*)(", ", float))rdi)", "(float)(int32_t)rsi)", "float sub_400000("] ["TODO", "double"]
    -- cmp edi,1; ja ret; mov edi,edi; jmp [rdi*8+table]; then mov eax,5;
    -- ret; mov eax,6; ret. After the table's two entries comes a pointer to
    -- this function
  , check "a jump table ends where the bounds check says"
      ([0x83, 0xFF, 0x01, 0x77, 0x0E, 0x89, 0xFF] ++ switched)
      ["rax = 5;", "return 6;"] ["case 2", "for (", "while (", "TODO"]
    -- and edi,1; nop; nop; nop; nop in place of the check
  , check "or where the index does"
      ([0x83, 0xE7, 0x01, 0x90, 0x90, 0x90, 0x90] ++ switched)
      ["rax = 5;", "return 6;"] ["case 2", "for (", "while (", "TODO"]
    -- jmp [rdi*8+0x400018]; jmp [rsi*8+0x400028]; mov eax,5; ret; nops;
    -- the first's two entries (the second jump, the mov), the second's two
  , check "or, where nothing says, where the next table begins"
      ([0xFF, 0x24, 0xFD, 0x18, 0, 0x40, 0, 0xFF, 0x24, 0xF5, 0x28, 0, 0x40, 0, 0xB8, 5, 0, 0, 0, 0xC3, 0x90, 0x90, 0x90, 0x90]
       ++ concat [ [t, 0, 0x40, 0, 0, 0, 0, 0] | t <- [0x07, 0x0E, 0x0E, 0x0E] ])
      ["switch (", "return 5;"] ["case 2", "TODO"]
    -- mov rax,rdi; cqo; idiv rsi; mov rax,rdx
  , check "a remainder alone of 64 bits" [0x48, 0x89, 0xF8, 0x48, 0x99, 0x48, 0xF7, 0xFE, 0x48, 0x89, 0xD0]
      ["(int64_t)rdi % (int64_t)rsi"] ["128", "?"]
    -- mov rdx,rdi; mov rax,rdx; sar rdx,63; idiv rsi (cqo written out)
  , check "what is not known is C all the same"
      [0x48, 0x89, 0xFA, 0x48, 0x89, 0xD0, 0x48, 0xC1, 0xFA, 0x3F, 0x48, 0xF7, 0xFE] [" / (int64_t)rsi"] [": 128"]
    -- vaddps ymm0,ymm1,[rdi+0x78]; mov eax,7. As bytes, the displacement
    -- would be a jump
  , check "what follows an instruction of which only the length is known"
      [0xC5, 0xF4, 0x58, 0x47, 0x78, 0xB8, 7, 0, 0, 0] ["TODO: (0f58)", "return 7;"] ["if (", "goto"]
    -- fld dword [rdi]; mov eax,7
  , check "and one of the x87" [0xD9, 0x07, 0xB8, 7, 0, 0, 0] ["TODO: (x87 d9)", "return 7;"] ["if ("]
    -- call two; add rax,rcx; ret; two: lea rax,[rdi+rdi*2]; lea rcx,[rdi+7]
    -- (wrong today: rcx is 0 after the call, and nothing says so; plan 0.23,
    -- part 1. Once it is right this fails, and `wrongToday` is to go)
  , wrongToday "a second value returned where the convention has none is a result"
      ([0xE8, 4, 0, 0, 0, 0x48, 0x01, 0xC8, 0xC3] ++ two)
      ["sub_400009(rdi)", ".r[1]"] ["rcx = 0", "TODO"]
    -- call two; mov cl,5; movzx ecx,cl; add rax,rcx; ret; two: as above
  , check "what a call leaves in bits that reach nothing is none"
      ([0xE8, 9, 0, 0, 0, 0xB1, 5, 0x0F, 0xB6, 0xC9, 0x48, 0x01, 0xC8, 0xC3] ++ two)
      ["rax = sub_40000e(rdi);"] ["fw_ret", ".r[", "TODO"]
  ]
  where
    two = [0x48, 0x8D, 0x04, 0x7F, 0x48, 0x8D, 0x4F, 0x07, 0xC3]
    switched = take 0x39 ([0xFF, 0x24, 0xFD, 0x40, 0x00, 0x40, 0x00, 0xB8, 5, 0, 0, 0, 0xC3, 0xB8, 6, 0, 0, 0, 0xC3] ++ repeat 0xC3)
               ++ concat [ [a, 0x00, 0x40, 0, 0, 0, 0, 0] | a <- [0x0E, 0x14, 0x00] ]
    check what bs has hasNot = testProperty what (once (holds bs has hasNot))
    wrongToday what bs has hasNot = testProperty what (expectFailure (once (holds bs has hasNot)))
    holds bs has hasNot =
      let text = either id id (decompileFunc isa (image bs) base)
          says s = s `isInfixOf` text
      in counterexample text (conjoin [ counterexample ("not there: " ++ s) (says s) | s <- has ]
           .&&. conjoin [ counterexample ("there: " ++ s) (not (says s)) | s <- hasNot ]
           .&&. keptSame isa (image bs) noNotes [base])
