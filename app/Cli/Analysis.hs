-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | An image with its analysis, and its functions decompiled up to where the
-- notes come in, both kept between runs: together they take a minute or
-- more, and what is left to do after a change to the notes a second or two.
--
-- It is kept under the user's cache directory, one file for each image
-- (with how it is read). In the file is what it was made by, this very
-- program, so another version never reads it; a file that cannot be read is
-- no file. The two come together ('Analysed') and are made only here, so no
-- analysis is used with another image than its own. The functions are in a
-- second file beside the analysis, which is the same key for them: nothing
-- else goes into them ('frontOfReady'), no notes in particular.
module Cli.Analysis
  ( Analysed(anIsa, anImage, anReady)
  , anProgram
  , analysed
  , fronts
  ) where

import           Control.Concurrent (forkIO, getNumCapabilities, setNumCapabilities)
import           Control.Concurrent.MVar (modifyMVar, newEmptyMVar, newMVar, putMVar, takeMVar)
import           Control.Exception (IOException, SomeException, evaluate, try)
import           Control.Monad (replicateM, void)
import           Data.Binary (decodeOrFail, encode)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Lazy as BL
import qualified Data.Map.Strict as M
import           Data.Maybe (fromMaybe)
import qualified Data.Set as S
import           Data.Word (Word64)
import           Disasm.Core (Image, Isa(isaEndian, isaName, isaUnit), inImage)
import           Disasm.Decompile (Ready(readyProgram), analyse, frontOfReady, functionsOf, ready)
import           Disasm.Decompile.Front (Front, packed, unpacked)
import           Disasm.Decompile.Program (Program)
import           Disasm.Image (Copy, loadImage, withCopies)
import           GHC.Conc (getNumProcessors)
import           GHC.Fingerprint (fingerprintString, getFileHash)
import           System.Directory
  ( XdgDirectory(XdgCache)
  , createDirectoryIfMissing
  , getXdgDirectory
  , renameFile
  )
import           System.Environment (getExecutablePath)
import           System.FilePath ((<.>), (</>))
import           System.IO (readFile')
import           Text.Read (readMaybe)

data Analysed = Analysed
  { anIsa     :: Isa
  , anImage   :: Image
  , anReady   :: Ready
  , anKept    :: FilePath   -- ^ where its functions are kept
  , anTool    :: String     -- ^ what this program is known by
  }

anProgram :: Analysed -> Program
anProgram = readyProgram . anReady

-- | Load an image and analyse it. These functions are in it whether or not
-- anything shows that they are there.
analysed :: Isa -> Word64 -> [Copy] -> FilePath -> [Word64] -> IO (Either String Analysed)
analysed isa base copies path wanted = do
  loaded <- withCopies copies <$> loadImage (isaUnit isa) (isaEndian isa) base path
  either (pure . Left) (fmap Right . analysedImage isa (show (base, copies)) path wanted) loaded

analysedImage :: Isa -> String -> FilePath -> [Word64] -> Image -> IO Analysed
analysedImage isa how path wanted img = do
  bits <- getFileHash path
  tool <- getExecutablePath >>= getFileHash
  dir <- getXdgDirectory XdgCache "anamorph"
  let kept extra = dir </> show (fingerprintString (show (show bits, isaName isa, how, extra)))
      with extra = do
        old <- try (readFile' (kept extra)) :: IO (Either IOException String)
        case old of
          Right s | (by, '\n' : rest) <- break (== '\n') s, by == show tool, Just p <- readMaybe rest -> pure (p, kept extra)
          _ -> do
            let p = ready isa img (analyse isa img extra)
                text = show p
            _ <- evaluate (length text)
            -- (no cache, no harm)
            void (try (do createDirectoryIfMissing True dir
                          writeFile (kept extra <.> "new") (show tool ++ "\n" ++ text)
                          renameFile (kept extra <.> "new") (kept extra)) :: IO (Either IOException ()))
            pure (p, kept extra)
  found <- with []
  let asked = [ a | a <- S.toList (S.fromList wanted), inImage img a ]
      missing p = filter (`S.notMember` S.fromList (functionsOf (readyProgram p))) asked
  -- only what it does not find itself makes another analysis
  (p, at) <- case missing (fst found) of
    []    -> pure found
    extra -> do
      p <- with extra
      -- (one found before may not be now: a function that is asked for and
      -- jumps into it has it as a part of itself, if it is not asked for)
      if null (missing (fst p)) then pure p else with asked
  pure (Analysed isa img p (at <.> "functions") (show tool))

-- | These functions of the image, up to where the notes come in. All of them
-- are kept when all are asked for; a few are done again each time, which is
-- quicker than to keep them.
fronts :: Analysed -> [Word64] -> IO (Word64 -> Front)
fronts an wanted = do
  old <- try (BS.readFile (anKept an)) :: IO (Either IOException BS.ByteString)
  let have = either (const M.empty) (partsOf (anTool an)) old
      missing = filter (`M.notMember` have) wanted
      new = frontOfReady (anIsa an) (anImage an) (anReady an)
  more <- if length missing < 2 then pure [] else onAllCores (packed . new) missing
  let parts = M.union have (M.fromList more)
  if null more || any (`M.notMember` parts) (functionsOf (anProgram an)) then pure () else
    -- (no cache, no harm)
    void (try (do BL.writeFile (anKept an <.> "new") (encode (anTool an, [ (e, BS.length b) | (e, b) <- M.toList parts ]) <> BL.fromChunks (M.elems parts))
                  renameFile (anKept an <.> "new") (anKept an)) :: IO (Either IOException ()))
  pure (\e -> fromMaybe (new e) (M.lookup e parts >>= unpacked))

-- | The functions in a file of them, if this program wrote it: what wrote
-- it, where each ends, and their bytes one after another.
partsOf :: String -> BS.ByteString -> M.Map Word64 BS.ByteString
partsOf tool file = case decodeOrFail (BL.fromStrict file) of
  Right (rest, _, (by, sizes)) | by == tool, sum (map snd sizes) == fromIntegral (BL.length rest) -> M.fromList (cut (BL.toStrict rest) sizes)
  _ -> M.empty
  where
    cut _ [] = []
    cut b ((e, n) : more) = let (x, y) = BS.splitAt n b in (e, x) : cut y more

-- | A function of each of these, on as many cores as there are. One that
-- fails is left out: who needs it gets its error.
onAllCores :: (a -> BS.ByteString) -> [a] -> IO [(a, BS.ByteString)]
onAllCores f xs = do
  before <- getNumCapabilities
  cores <- max before <$> getNumProcessors
  setNumCapabilities cores
  queue <- newMVar xs
  let next = modifyMVar queue (\q -> pure (drop 1 q, take 1 q))
      work done = next >>= \got -> case got of
        x : _ -> (try (evaluate (f x)) :: IO (Either SomeException BS.ByteString)) >>= \r -> work (either (const done) (\b -> (x, b) : done) r)
        []    -> pure done
  ends <- replicateM cores (do { end <- newEmptyMVar; _ <- forkIO (work [] >>= putMVar end); pure end })
  done <- concat <$> mapM takeMVar ends
  setNumCapabilities before
  pure done
