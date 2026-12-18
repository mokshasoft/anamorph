-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Turn a raw firmware @.bin@ on disk into an 'Image' that an 'Isa'
-- can read, honouring the ISA's addressing unit and endianness.
--
-- Depends only on @bytestring@ (ships with GHC), so the tool builds
-- offline. 'Data.ByteString.index' is O(1), which is all the random
-- access the decoder needs.
module Disasm.Image
  ( Copy(..)
  , loadImage
  , withCopies
  ) where

import           Control.Monad (foldM)
import           Data.Bits ((.|.), shiftL)
import qualified Data.ByteString as BS
import           Data.List (sort)
import           Data.Word (Word64)
import           Disasm.Core
  ( AddressUnit(ByteAddressed, WordAddressed)
  , Endian(BigEndian, LittleEndian)
  , Image(Image, imgRead, imgSpans)
  )
import           Numeric (showHex)

-- | Load @path@ as an 'Image' of 16-bit units at the given base address.
--
-- 'ByteAddressed' surfaces each byte as a 16-bit unit (high byte zero)
-- so a decoder works in one unit type. @'WordAddressed' 16@ packs two
-- on-disk bytes per unit using 'isaEndian'; a lone trailing byte is
-- dropped.
loadImage :: AddressUnit -> Endian -> Word64 -> FilePath -> IO Image
loadImage unit endian base path = do
  raw <- BS.readFile path
  let nbytes = BS.length raw
      (nunits, readUnit) = case unit of
        ByteAddressed ->
          ( nbytes
          , \i -> fromIntegral (BS.index raw i) )
        WordAddressed 16 ->
          ( nbytes `div` 2
          , \i -> let lo = BS.index raw (2 * i)
                      hi = BS.index raw (2 * i + 1)
                  in case endian of
                       LittleEndian -> fromIntegral lo .|. (fromIntegral hi `shiftL` 8)
                       BigEndian    -> fromIntegral hi .|. (fromIntegral lo `shiftL` 8) )
        WordAddressed n -> error ("loadImage: unsupported word size " ++ show n)
      -- (bounds in Word64: an address far above the image, as one
      -- computed below 0 wraps to, would be a negative Int)
      readAt a
        | a < base || a - base >= fromIntegral nunits = Nothing
        | otherwise = Just (readUnit (fromIntegral (a - base)))
  pure Image { imgSpans = [(base, fromIntegral nunits)], imgRead = readAt }

-- | A part of the image that the program copies before it runs it (code in
-- RAM): from where, to where, how many address units.
data Copy = Copy { cpFrom :: !Word64, cpTo :: !Word64, cpSize :: !Word64 }
  deriving (Eq, Show)

-- | The image as it is when the copies are made.
withCopies :: [Copy] -> Image -> Either String Image
withCopies cs img0 = foldM one img0 cs
  where
    one img c@(Copy from to n)
      | n == 0 = Left (name c ++ " is empty")
      | not (any (holds from n) (imgSpans img)) = Left (name c ++ " is not a part of the image (or of one that is copied already)")
      | any (meets to n) (imgSpans img0) || any (meets to n) (imgSpans img) = Left (name c ++ " would go over the image")
      | otherwise = Right Image
          { imgSpans = sort ((to, n) : concatMap (without from n) (imgSpans img))
          , imgRead = \a -> if a >= to && a - to < n then imgRead img (a - to + from) else imgRead img a }
    holds a n (s, m) = a >= s && a + n <= s + m
    meets a n (s, m) = a < s + m && s < a + n
    without a n (s, m) | holds a n (s, m) = [ p | p@(_, k) <- [(s, a - s), (a + n, s + m - (a + n))], k > 0 ]
                       | otherwise = [(s, m)]
    name c = "the copy of 0x" ++ showHex (cpFrom c) ""
