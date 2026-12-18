-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | The Hexagon decoder: packets llvm-objdump (LLVM 21.1.8) prints so, and
-- what any words give. The decoder against llvm-objdump on many more, from
-- clang and at random, is isa-hexagon/tools/hexagon_check.py.
module HexagonT (hexagonTests) where

import           Data.Bits ((.&.), shiftR)
import           Data.Word (Word32, Word64)
import           Disasm.Core
  ( Image(Image, imgRead, imgSpans)
  , Instruction(insnUnits)
  , Isa(isaDecode, isaFormat)
  )
import           Disasm.ISA.Hexagon (Pos(posLast, posPacket, posSlot), slot)
import qualified Disasm.ISA.Hexagon as Hexagon
import           Test.Tasty (TestTree, testGroup)
import           Test.Tasty.QuickCheck
  ( (===)
  , choose
  , conjoin
  , counterexample
  , forAll
  , once
  , testProperty
  , vectorOf
  )

hexagonTests :: TestTree
hexagonTests = testGroup "Hexagon decoder"
  [ testProperty "packets as llvm-objdump prints them" $ once $ conjoin
      [ counterexample (showHex' a) (listing (map fst known) a === unwords (words t)) | (a, t) <- zip [0, 4 ..] (map snd known) ]
  , testProperty "a word is in one packet, and all of it decodes or none" $
      forAll (choose (1, 12)) $ \n -> forAll (vectorOf n (choose (0, maxBound :: Word32))) $ \ws ->
        let img = image ws
            at a = either (const Nothing) Just (isaDecode Hexagon.isa img a)
            ds = [ (a, at a) | a <- take n [0, 4 ..] ]
            ok (a, Just i) = insnUnits i == 4 && case slot i of
              Nothing -> True
              Just (_, p) -> posPacket p + 4 * fromIntegral (posSlot p) == a
                && posSlot p < 4
                && posLast p == ends (ws !! fromIntegral (a `div` 4))
                -- the other words of its packet are in it too
                && and [ fmap (fmap (posPacket . snd) . slot) (at b) == Just (Just (posPacket p))
                       | b <- [posPacket p, posPacket p + 4 .. a] ]
            ok (_, Nothing) = False
        in counterexample (unwords (map showHex' ws)) (all ok ds)
  ]
  where
    ends w = (w `shiftR` 14) .&. 3 `elem` [0, 3]

-- | The words, and what llvm-objdump prints for each (its whitespace made
-- single spaces, the <symbol> after a target left out). Assembled by llvm-mc
-- from: a conditional jump before another; both arms of one predicate; two
-- compares that jump; a new value stored; a new-value jump; extenders; a
-- duplex; the end of a hardware loop (in the first word, with a duplex);
-- allocframe and dealloc_return on r29 and r31:30.
known :: [(Word32, String)]
known =
  [ (0x10004000, "{ p0 = cmp.eq(r0,#0x0); if (p0.new) jump:nt 0x0")
  , (0x5800c020, "  jump 0x40 }")
  , (0x5cdf60fc, "{ if (p0) jump:nt 0x0")
  , (0x5c20c01c, "  if (!p0) jump:nt 0x40 }")
  , (0x10b165f8, "{ p0 = cmp.gt(r1,#0x5); if (p0.new) jump:t 0x0")
  , (0x1202c018, "  p1 = cmp.eq(r2,#0x0); if (p1.new) jump:nt 0x40 }")
  , (0xb0034022, "{ r2 = add(r3,#0x1)")
  , (0xa1a4d200, "  memw(r4+#0x0) = r2.new }")
  , (0xb0014021, "{ r1 = add(r1,#0x1)")
  , (0x2432e0f0, "  if (cmp.eq(r1.new,#0x0)) jump:t 0x0 }")
  , (0x01235159, "{ immext(#0x12345640)")
  , (0x7800c700, "  r0 = ##0x12345678 }")
  , (0x00004040, "{ immext(#0x1000)")
  , (0xa181c200, "  memw(r1+##0x1000) = r2 }")
  , (0x48103fc0, "{ r0 = #0x1; jumpr r31 }")
  , (0x6900c04a, "{ loop0(0x40,#0xa) }")
  , (0x7f008000, "{ nop")
  , (0x20213100, "  r1 = add(r1,#0x2); r0 = add(r0,#1) } :endloop0")
  , (0xa09dc002, "{ allocframe(#0x10) }")
  , (0x961ec01e, "{ dealloc_return }")
  , (0x961ed01e, "{ if (p0) dealloc_return }")
  , (0x3c231c34, "{ r3 = memw(r29+#0x8); r4 = memw(r29+#0xc) }")
  , (0xf5014004, "{ r5:4 = combine(r1,r0)")
  , (0x5cffe1f4, "  if (!p1) jump:nt 0x40 }")
  ]

image :: [Word32] -> Image
image ws = Image
  { imgSpans = [(0, fromIntegral (4 * length ws))]
  , imgRead = \a -> let (k, b) = a `divMod` 4 in
      if k < fromIntegral (length ws)
        then Just (fromIntegral ((ws !! fromIntegral k) `shiftR` (8 * fromIntegral b) .&. 0xFF))
        else Nothing
  }

listing :: [Word32] -> Word64 -> String
listing ws a = either show (unwords . words . isaFormat Hexagon.isa) (isaDecode Hexagon.isa (image ws) a)

showHex' :: (Integral a, Show a) => a -> String
showHex' n = "0x" ++ go (toInteger n)
  where go k = let (q, r) = k `divMod` 16 in (if q > 0 then go q else "") ++ ["0123456789abcdef" !! fromInteger r]
