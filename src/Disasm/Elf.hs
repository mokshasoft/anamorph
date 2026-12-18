-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | What a linker made: the parts of an ELF file that are loaded.
module Disasm.Elf
  ( Loaded(..)
  , loaded
  , functionSymbols
  ) where

import           Control.Monad (unless, when)
import           Data.Bits ((.&.), (.|.), shiftL, shiftR, testBit)
import qualified Data.ByteString as BS
import           Data.Word (Word16, Word64)
import           Disasm.Core (AddressUnit(ByteAddressed, WordAddressed))

-- | A part: its address, its contents (as an image's, in units), and
-- whether the program may write there.
data Loaded = Loaded { ldAt :: !Word64, ldUnits :: ![Word16], ldWritable :: !Bool }
  deriving (Eq, Show)

-- | The loaded parts that are not empty. A part that is longer in memory
-- than in the file (variables that start as 0) has those units too.
loaded :: AddressUnit -> BS.ByteString -> Either String [Loaded]
loaded unit f = do
  unless (BS.take 4 f == BS.pack [0x7F, 0x45, 0x4C, 0x46] && BS.length f > 0x34) $ Left "not an ELF file"
  unless (byte 5 == 1) $ Left "not a little-endian ELF file"
  let wide = byte 4 == 2
      at n w o = if wide then num w o else num n o
      (start, size, count) = if wide then (num 8 0x20, num 2 0x36, num 2 0x38) else (num 4 0x1C, num 2 0x2A, num 2 0x2C)
      header k = let h = start + k * size in
        if wide then (num 4 h, num 8 (h + 8), num 8 (h + 0x10), num 8 (h + 0x20), num 8 (h + 0x28), num 4 (h + 4))
        else (at 4 8 h, num 4 (h + 4), num 4 (h + 8), num 4 (h + 0x10), num 4 (h + 0x14), num 4 (h + 0x18))
      parts = [ (off, addr, filesz, memsz, flags) | k <- [0 .. count - 1], let (ty, off, addr, filesz, memsz, flags) = header k, ty == 1, memsz > 0 ]
  when (start + count * size > BS.length f || or [ off + n > BS.length f || n > m || m > 0x1000000 | (off, _, n, m, _) <- parts ]) $ Left "a damaged ELF file"
  pure [ Loaded (fromIntegral addr) (units (BS.unpack (BS.take n (BS.drop off f)) ++ replicate (m - n) 0)) (testBit flags 1) | (off, addr, n, m, flags) <- parts ]
  where
    byte = BS.index f
    num :: Int -> Int -> Int
    num n o = if o < 0 || o + n > BS.length f then 0 else foldr (\i x -> x `shiftL` 8 .|. fromIntegral (byte (o + i))) 0 [0 .. n - 1]
    units bs = case unit of
      ByteAddressed   -> map fromIntegral bs
      WordAddressed _ -> pairs bs
    pairs (a : b : more) = (fromIntegral a .|. fromIntegral b `shiftL` 8) : pairs more
    pairs [a] = [fromIntegral a]
    pairs [] = []

-- | The global functions the symbol table names, with their addresses: not
-- the local ones, which TI's compiler makes of its labels. (Nothing for a
-- file that has none, or that is not a little-endian ELF file.)
functionSymbols :: BS.ByteString -> [(String, Word64)]
functionSymbols f
  | BS.take 4 f /= BS.pack [0x7F, 0x45, 0x4C, 0x46] || BS.length f <= 0x34 || BS.index f 5 /= 1 = []
  | otherwise =
      [ (name strs (num 4 e), fromIntegral (if wide then num 8 (e + 8) else num 4 (e + 4)))
      | (ty, off, size, link, entsize) <- sections, ty == 2, entsize > 0, link < length sections
      , let (_, strs, _, _, _) = sections !! link
      , k <- [0 .. size `div` entsize - 1], let e = off + k * entsize
      , let info = if wide then BS.index f (e + 4) else BS.index f (e + 12)
      , info .&. 0xF == 2, info `shiftR` 4 `elem` [1, 2] ]
  where
    wide = BS.index f 4 == 2
    (shoff, shsize, shnum) = if wide then (num 8 0x28, num 2 0x3A, num 2 0x3C) else (num 4 0x20, num 2 0x2E, num 2 0x30)
    sections = [ if wide then (num 4 (h + 4), num 8 (h + 0x18), num 8 (h + 0x20), num 4 (h + 0x28), num 8 (h + 0x38))
                 else (num 4 (h + 4), num 4 (h + 0x10), num 4 (h + 0x14), num 4 (h + 0x18), num 4 (h + 0x24))
               | k <- [0 .. shnum - 1], let h = shoff + k * shsize, h + shsize <= BS.length f ]
    name strs o = map (toEnum . fromIntegral) (BS.unpack (BS.takeWhile (/= 0) (BS.drop (strs + o) f)))
    num :: Int -> Int -> Int
    num n o = if o < 0 || o + n > BS.length f then 0 else foldr (\i x -> x `shiftL` 8 .|. fromIntegral (BS.index f (o + i))) 0 [0 .. n - 1]
