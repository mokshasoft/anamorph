-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Checksums an image keeps: known values, and one made right is right.
module ChecksumT (checksumTests) where

import qualified Data.ByteString as BS
import qualified Data.ByteString.Char8 as BC
import           Data.Either (isLeft)
import           Data.Word (Word64)
import           Disasm.Checksum
  ( Checksum(Checksum)
  , SumKind(Crc32, Sum16, Sum32)
  , checksumOf
  , rewrite
  , rewriteAll
  , stored
  )
import           Disasm.Core
  ( AddressUnit(ByteAddressed, WordAddressed)
  , Endian(BigEndian, LittleEndian)
  )
import           Test.Tasty (TestTree, testGroup)
import           Test.Tasty.QuickCheck
  ( Arbitrary(arbitrary)
  , NonNegative(NonNegative)
  , (.&&.)
  , (===)
  , (==>)
  , conjoin
  , counterexample
  , elements
  , forAll
  , once
  , shuffle
  , testProperty
  , vector
  )

checksumTests :: TestTree
checksumTests = testGroup "checksums"
  [ testProperty "CRC-32 of 123456789 is that of zlib" $ once $
      checksumOf (0, ByteAddressed, LittleEndian) (Checksum Crc32 0 9 0) (BC.pack "123456789") === Right 0xCBF43926
  , testProperty "sum16 adds values in the byte order" $ once $
      checksumOf (0, ByteAddressed, LittleEndian) (Checksum Sum16 0 4 0) (BS.pack [0x01, 0x02, 0xFF, 0xFF]) === Right 0x0200
      .&&. checksumOf (0, ByteAddressed, BigEndian) (Checksum Sum16 0 4 0) (BS.pack [0x01, 0x02, 0xFF, 0xFF]) === Right 0x0101
    -- C28x: words big-endian in the file here, a 32-bit value low word first
  , testProperty "sum32 on a CPU of 16-bit words takes the low word first" $ once $
      checksumOf (0x100, WordAddressed 2, BigEndian) (Checksum Sum32 0x100 2 0) (BS.pack [0x56, 0x78, 0x12, 0x34]) === Right 0x12345678
  , testProperty "a value is kept as it is read" $ once $
      rewrite (0x100, WordAddressed 2, BigEndian) (Checksum Sum32 0x100 2 0x102) (BS.pack [0x56, 0x78, 0x12, 0x34, 0, 0, 0, 0])
        === Right (BS.pack [0x56, 0x78, 0x12, 0x34, 0x56, 0x78, 0x12, 0x34])
  , testProperty "one made right is right, and nothing else changes" $ \(Layout l) (NonNegative extra) -> forAll (elements [Sum16, Sum32, Crc32]) $ \k -> forAll (vector (2 * (8 + extra))) $ \ws ->
      let bs = BS.pack ws
          n = fromIntegral (BS.length bs `div` unit l)
          c = Checksum k (base l) (n - 4) (base l + n - 4)
          before = fromIntegral (n - 4) * unit l
      in k == Crc32 || before `mod` 4 == 0 ==>
           case rewrite l c bs of
             Left e   -> counterexample e False
             Right f' -> stored l c f' === checksumOf l c f' .&&. BS.take before f' === BS.take before bs
  , testProperty "one kept in what it sums is refused" $ once $
      isLeft (rewrite (0, ByteAddressed, LittleEndian) (Checksum Crc32 0 8 4) (BS.replicate 8 0))
    -- (each is kept after what it sums, and the next sums it too)
  , testProperty "all made right are right, in any order of the notes" $ \(Layout l) -> forAll (vector (2 * 40)) $ \ws ->
      let at n = base l + n
          cs = [ Checksum Sum16 (at 0) 8 (at 8), Checksum Sum32 (at 0) 16 (at 16), Checksum Crc32 (at 0) 32 (at 32) ]
      in forAll (shuffle cs) $ \order -> case rewriteAll l order (BS.pack ws) of
           Left e  -> counterexample e False
           Right f -> conjoin [ stored l c f === checksumOf l c f | c <- cs ]
  , testProperty "two that sum each other are refused, and two in one place" $ once $
      let l = (0, ByteAddressed, LittleEndian)
          both a b = isLeft (rewriteAll l [a, b] (BS.replicate 32 0))
      in both (Checksum Sum16 0 8 12) (Checksum Sum16 8 8 2) .&&. both (Checksum Sum16 0 8 12) (Checksum Sum32 0 8 12)
  , testProperty "one outside the image is refused" $ once $
      isLeft (rewrite (0, ByteAddressed, LittleEndian) (Checksum Sum16 0 4 8) (BS.replicate 8 0))
  ]
  where
    base (b, _, _) = b
    unit (_, u, _) = case u of { ByteAddressed -> 1; WordAddressed _ -> 2 }

newtype Layout = Layout (Word64, AddressUnit, Endian)
  deriving Show

instance Arbitrary Layout where
  arbitrary = (\b u e -> Layout (b, u, e)) <$> elements [0, 0x100, 0x3d8000] <*> elements [ByteAddressed, WordAddressed 2] <*> elements [LittleEndian, BigEndian]
