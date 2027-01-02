-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Functions that nothing calls by name: found where the code makes their
-- address, in whatever way it does.
module Found
  ( foundTests
  ) where

import           Data.Bits ((.&.), shiftR)
import qualified Data.Set as S
import           Data.Word (Word32, Word64, Word8)
import           Disasm.Core (Image(Image, imgRead, imgSpans), Isa(isaSem))
import           Disasm.Decompile.Program (Program(pFuncs), buildProgram)
import qualified Disasm.ISA.ARMv7A as ARMv7A
import qualified Disasm.ISA.X86_64 as X86
import           Test.Tasty (TestTree, testGroup)
import           Test.Tasty.QuickCheck ((===), once, testProperty)

foundTests :: TestTree
foundTests = testGroup "functions found by their address"
  [ -- mov qword [rsp-8],0x400020; call 0x400030; ret. At 0x400020:
    -- call 0x400030; ret
    testProperty "stored without a register (x86-64)" $ once $
      found X86.isa 0x400000 (at 0x20 [0x48, 0xC7, 0x44, 0x24, 0xF8, 0x20, 0, 0x40, 0, 0xE8, 0x22, 0, 0, 0, 0xC3] ++ [0xE8, 0x0B, 0, 0, 0]) 0xC3
        === [0x400000, 0x400020, 0x400030]
    -- the same number, and what is there calls nothing: no function
  , testProperty "a number that is an address by chance is none (x86-64)" $ once $
      found X86.isa 0x400000 (at 0x20 [0x48, 0xC7, 0x44, 0x24, 0xF8, 0x20, 0, 0x40, 0, 0xE8, 0x22, 0, 0, 0, 0xC3] ++ [0x90]) 0xC3
        === [0x400000, 0x400030]
    -- movw r0,#0x20; movt r0,#1; bl 0x10030; bx lr. At 0x10020: bl
    -- 0x10030; bx lr
  , testProperty "made by two instructions (A32)" $ once $
      found ARMv7A.isa 0x10000 (at 0x20 (arm [0xE3000020, 0xE3400001, 0xEB000008, 0xE12FFF1E]) ++ at 0x10 (arm [0xEB000002, 0xE12FFF1E]) ++ arm [0xE12FFF1E]) 0
        === [0x10000, 0x10020, 0x10030]
  ]
  where
    arm = concatMap (\w -> [ fromIntegral (w `shiftR` k .&. 0xFF) | k <- [0, 8, 16, 24] ]) :: [Word32] -> [Word8]
    at n bs = take n (bs ++ repeat 0x90)

-- | The functions found in these bytes, then the filler to 0x40, given the
-- first.
found :: Isa -> Word64 -> [Word8] -> Word8 -> [Word64]
found isa base bs filler = case isaSem isa of
  Just sem -> S.toList (pFuncs (buildProgram isa sem Image { imgSpans = [(base, 0x40)], imgRead = byte } [base]))
  Nothing  -> []
  where byte a | a >= base, a < base + 0x40 = Just (case drop (fromIntegral (a - base)) bs of { (b : _) -> fromIntegral b; [] -> fromIntegral filler })
               | otherwise = Nothing
