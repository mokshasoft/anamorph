-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Loading an image: it reads its own units and nothing else, wherever
-- the address comes from (a decoder computes some below 0, which wrap).
module ImageT (imageTests) where

import qualified Data.ByteString as BS
import           Data.Word (Word64)
import           Disasm.Core
  ( AddressUnit(ByteAddressed, WordAddressed)
  , Endian(LittleEndian)
  , Image(imgRead)
  , inImage
  )
import           Disasm.Image (loadImage)
import           System.Directory (getTemporaryDirectory, removeFile)
import           System.IO (hClose, openBinaryTempFile)
import           Test.Tasty (TestTree)
import           Test.Tasty.QuickCheck
  ( (===)
  , choose
  , counterexample
  , elements
  , forAll
  , ioProperty
  , oneof
  , testProperty
  )

imageTests :: TestTree
imageTests = testProperty "image reads only itself" $
  forAll (elements [ByteAddressed, WordAddressed 16]) $ \unit ->
  forAll (choose (0, 40 :: Int)) $ \len ->
  forAll (oneof [choose (0, 100), choose (maxBound - 100, maxBound :: Word64)]) $ \base ->
  forAll (oneof [ choose (0, 200), choose (maxBound - 200, maxBound :: Word64)
                , (base +) <$> choose (0, 50) ]) $ \a -> ioProperty $ do
    tmp <- getTemporaryDirectory
    (path, h) <- openBinaryTempFile tmp "image.bin"
    BS.hPut h (BS.pack (map fromIntegral [1 .. len]))
    hClose h
    img <- loadImage unit LittleEndian base path
    removeFile path
    pure (counterexample (show (base, a)) ((imgRead img a /= Nothing) === inImage img a))
