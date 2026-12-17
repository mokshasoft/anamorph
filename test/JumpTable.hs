-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | What decoding a Thumb-2 instruction takes from the code around it: where a
-- jump table ends (it has no length field: what is read past its end is the
-- code after it, taken for case targets), and the condition of an IT block.
module JumpTable
  ( jumpTableTests
  ) where

import           Data.Word (Word16, Word64)
import           Disasm.Core
  ( Image(Image, imgBase, imgRead, imgSize)
  , Instruction(insnMnemonic, insnOps)
  , Isa(isaDecode)
  , Operand(Field)
  )
import           Disasm.ISA.Thumb2 (isa)
import           Test.Tasty (TestTree, testGroup)
import           Test.Tasty.QuickCheck (Property, (===), once, testProperty)

-- | Halfwords from address 0, followed by code that reads as small offsets.
image :: [Word16] -> Image
image ws = Image { imgBase = 0, imgSize = 0x200, imgRead = byte }
  where
    byte a | a < 0x200 = let w = case drop (fromIntegral (a `div` 2)) ws of { (x : _) -> x; [] -> 0x2915 }
                         in Just (if even a then w `mod` 256 else w `div` 256)
           | otherwise = Nothing

-- | The case targets the instruction at an address is decoded with.
casesAt :: Word64 -> [Word16] -> [Integer]
casesAt a ws = case isaDecode isa (image ws) a of
  Right insn -> [ t | Field "case" t <- insnOps insn ]
  Left _     -> []

cmpR0, bhs, nop :: Word16
cmpR0 = 0x2803          -- cmp r0, #3
bhs = 0xD240            -- bhs default
nop = 0xBF00

-- | tbh [pc, r0, lsl #1] and three entries.
table :: [Word16]
table = [0xE8DF, 0xF010, 0x20, 0x21, 0x22]

jumpTableTests :: TestTree
jumpTableTests = testGroup "jump tables"
  [ testProperty "the bounds check right before the table" $ once $
      casesAt 4 ([cmpR0, bhs] ++ table) === [0x48, 0x4A, 0x4C]
  , testProperty "the bounds check before a jump to the table" $ once $
      casesAt 10 ([cmpR0, bhs, 0xE001, nop, nop] ++ table) === [0x4E, 0x50, 0x52]
  , testProperty "a table of whole addresses, where ADR says" $ once $
      -- adr r1; ldr pc, [r1, r0, lsl #2]; nop; three entries, and a pointer
      casesAt 6 [cmpR0, bhs, 0xA101, 0xF851, 0xF020, nop, 0x49, 0, 0x4B, 0, 0x4D, 0, 0x51, 0] === [0x48, 0x4A, 0x4C]
  , testProperty "the last instruction of the longest IT block is predicated" $ once $
      -- ittt eq; three 4-byte instructions; bx lr (itttt)
      fmap insnMnemonic (either (const Nothing) Just (isaDecode isa
        (image [0xBF01, 0xF111, 0x0201, 0xF111, 0x0201, 0xF111, 0x0201, 0x4770]) 14)) === Just "bxeq"
  , testProperty "two jumps to the table, one without a check: no bound is known" noBound ]

noBound :: Property
noBound = once (length (casesAt 10 ([cmpR0, bhs, 0xE001, nop, 0xE7FF] ++ table)) > 3)
