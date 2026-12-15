-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Turn a raw firmware @.bin@ on disk into an 'Image' that an 'Isa'
-- can read, honouring the ISA's addressing unit and endianness.
--
-- Depends only on @bytestring@ (ships with GHC), so the tool builds
-- offline. 'Data.ByteString.index' is O(1), which is all the random
-- access the decoder needs.
module Disasm.Image
  ( loadImage
  ) where

import           Data.Bits ((.|.), shiftL)
import qualified Data.ByteString as BS
import           Data.Word (Word64)
import           Disasm.Core
  ( AddressUnit(ByteAddressed, WordAddressed)
  , Endian(BigEndian, LittleEndian)
  , Image(Image, imgBase, imgRead, imgSize)
  )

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
      readAt a
        | a < base          = Nothing
        | idx < nunits      = Just (readUnit idx)
        | otherwise         = Nothing
        where idx = fromIntegral (a - base)
  pure Image { imgBase = base, imgSize = fromIntegral nunits, imgRead = readAt }
