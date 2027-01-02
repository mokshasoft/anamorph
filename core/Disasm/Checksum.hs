-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Checksums that an image keeps of itself, so that a changed image can
-- have them made right again.
--
-- Addresses are the image's, as the notes give them; a range and a place
-- are in the file as it is, before anything is copied. A value of 16 or 32
-- bits is read and written as the CPU would: in its byte order, and on a
-- CPU whose unit is a 16-bit word the low word first.
module Disasm.Checksum
  ( Checksum(..)
  , SumKind(..)
  , kindName
  , readKind
  , checksumOf
  , stored
  , rewrite
  , rewriteAll
  , keptIn
  ) where

import           Data.Bits ((.&.), complement, shiftL, shiftR, xor)
import qualified Data.ByteString as BS
import qualified Data.List as L
import           Data.Word (Word32, Word64, Word8)
import           Disasm.Core (AddressUnit(ByteAddressed, WordAddressed), Endian(LittleEndian))
import           Numeric (showHex)

-- | What is summed, how, and where the result is kept.
data Checksum = Checksum
  { ckKind :: !SumKind
  , ckFrom :: !Word64   -- ^ the first address summed
  , ckSize :: !Word64   -- ^ how many address units
  , ckAt   :: !Word64   -- ^ where the result is
  } deriving (Eq, Show)

data SumKind
  = Sum16   -- ^ the sum of the range's 16-bit values, kept in 16 bits
  | Sum32   -- ^ the sum of its 32-bit values, in 32 bits
  | Crc32   -- ^ CRC-32 (that of zlib and Ethernet) of its bytes as in the file
  deriving (Eq, Show, Enum, Bounded)

kindName :: SumKind -> String
kindName k = case k of { Sum16 -> "sum16"; Sum32 -> "sum32"; Crc32 -> "crc32" }

readKind :: String -> Either String SumKind
readKind s = case [ k | k <- [minBound .. maxBound], kindName k == s ] of
  k : _ -> Right k
  []    -> Left ("not a kind of checksum: " ++ s ++ " (" ++ unwords (map kindName [minBound .. maxBound]) ++ ")")

-- | How a file is laid out: its first address, unit and byte order.
type Layout = (Word64, AddressUnit, Endian)

-- | The checksum of the range, as the file has it now.
checksumOf :: Layout -> Checksum -> BS.ByteString -> Either String Word32
checksumOf l c file = do
  bs <- bytes l (ckFrom c) (ckSize c) file
  let values n = [ value l (BS.take n (BS.drop i bs)) | i <- [0, n .. BS.length bs - n] ]
      whole n = if BS.length bs `mod` n == 0 then Right () else Left ("the range of the checksum at " ++ hex (ckAt c) ++ " is not a number of values of " ++ show (8 * n) ++ " bits")
  case ckKind c of
    Sum16 -> whole 2 >> Right (sum (values 2) .&. 0xFFFF)
    Sum32 -> whole 4 >> Right (sum (values 4))
    Crc32 -> Right (crc32 bs)

-- | The value kept at the checksum's place.
stored :: Layout -> Checksum -> BS.ByteString -> Either String Word32
stored l c file = value l <$> bytes l (ckAt c) (units l (width c)) file

-- | The file with the checksum made right; an error if its place is in
-- what it sums (no value could then be right).
rewrite :: Layout -> Checksum -> BS.ByteString -> Either String BS.ByteString
rewrite l c file
  | ckAt c < ckFrom c + ckSize c && ckFrom c < ckAt c + units l (width c) = Left ("the checksum at " ++ hex (ckAt c) ++ " is in what it sums")
  | otherwise = do
      v <- checksumOf l c file
      off <- offset l (ckAt c)
      _ <- bytes l (ckAt c) (units l (width c)) file
      let new = encode l (width c) v
      pure (BS.concat [BS.take off file, new, BS.drop (off + BS.length new) file])

-- | The file with all of them made right. One that is kept in what another
-- sums is made before that one, whatever order they come in; an error if
-- there is no such order, or two are kept in the same place. Each is right
-- at the end: formal/Anamorph/Image/Checksum/Sound.agda.
rewriteAll :: Layout -> [Checksum] -> BS.ByteString -> Either String BS.ByteString
rewriteAll l cs file = inOrder (L.nub cs) >>= foldl (\f c -> f >>= rewrite l c) (Right file)
  where
    inOrder [] = Right []
    inOrder rest = case [ c | c <- rest, and [ not (sums c d) | d <- rest, d /= c ] ] of
      c : _ | d : _ <- [ d | d <- rest, d /= c, keptIn l d (ckAt c) (units l (width c)) ] ->
                Left ("the checksums at " ++ hex (ckAt c) ++ " and " ++ hex (ckAt d) ++ " are kept in the same place")
            | otherwise -> (c :) <$> inOrder (L.delete c rest)
      []    -> Left ("the checksums at " ++ L.intercalate ", " (map (hex . ckAt) rest) ++ " are each in what another sums")
    sums c d = keptIn l d (ckFrom c) (ckSize c)

-- | Is some of a checksum's place in these units: from an address, so many?
keptIn :: Layout -> Checksum -> Word64 -> Word64 -> Bool
keptIn l c a n = ckAt c < a + n && a < ckAt c + units l (width c)

-- | How many bytes the result has.
width :: Checksum -> Int
width c = case ckKind c of { Sum16 -> 2; _ -> 4 }

units :: Layout -> Int -> Word64
units (_, u, _) n = case u of { ByteAddressed -> fromIntegral n; WordAddressed _ -> fromIntegral (n `div` 2) }

offset :: Layout -> Word64 -> Either String Int
offset (base, u, _) a
  | a < base = Left (hex a ++ " is before the image")
  | otherwise = Right (fromIntegral (case u of { ByteAddressed -> a - base; WordAddressed _ -> 2 * (a - base) }))

bytes :: Layout -> Word64 -> Word64 -> BS.ByteString -> Either String BS.ByteString
bytes l@(_, u, _) a n file = do
  off <- offset l a
  let k = fromIntegral (case u of { ByteAddressed -> n; WordAddressed _ -> 2 * n })
  if off + k > BS.length file then Left (hex a ++ " to " ++ hex (a + n - 1) ++ " is not all in the image") else Right (BS.take k (BS.drop off file))

-- | Bytes as the CPU reads them as one value.
value :: Layout -> BS.ByteString -> Word32
value (_, u, e) bs = L.foldl' (\acc b -> acc `shiftL` 8 + fromIntegral b) 0 (mostFirst (BS.unpack bs))
  where
    mostFirst = case u of
      ByteAddressed -> if e == LittleEndian then reverse else id
      -- words low first, each in the file's byte order
      WordAddressed _ -> concatMap (if e == LittleEndian then reverse else id) . reverse . pairs
    pairs (a : b : r) = [a, b] : pairs r
    pairs r = [r]

encode :: Layout -> Int -> Word32 -> BS.ByteString
encode (_, u, e) n v = BS.pack (case u of
  ByteAddressed -> if e == LittleEndian then little else reverse little
  WordAddressed _ -> concat [ if e == LittleEndian then [lo, hi] else [hi, lo] | [lo, hi] <- pairs little ])
  where
    little = [ fromIntegral (v `shiftR` (8 * i)) :: Word8 | i <- [0 .. n - 1] ]
    pairs (a : b : r) = [a, b] : pairs r
    pairs r = [r]

-- | CRC-32: reflected, polynomial 0xEDB88320, starting with all ones and
-- inverted at the end.
crc32 :: BS.ByteString -> Word32
crc32 = complement . BS.foldl' step 0xFFFFFFFF
  where
    step crc b = iterate bit (crc `xor` fromIntegral b) !! 8
    bit x = if x .&. 1 == 1 then (x `shiftR` 1) `xor` 0xEDB88320 else x `shiftR` 1

hex :: Word64 -> String
hex n = "0x" ++ showHex n ""
