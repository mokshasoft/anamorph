-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | An image with its analysis, which is kept between runs: it takes
-- seconds and one function's C a fraction of one.
--
-- It is kept under the user's cache directory, one file for each image
-- (with how it is read). In the file is what it was made by, this very
-- program, so another version never reads it; a file that cannot be read is
-- no file. The two come together ('Analysed') and are made only here, so no
-- analysis is used with another image than its own.
module Cli.Analysis
  ( Analysed(anIsa, anImage, anProgram)
  , analysed
  ) where

import           Control.Exception (IOException, evaluate, try)
import           Control.Monad (void)
import qualified Data.Set as S
import           Data.Word (Word64)
import           Disasm.Core (Image, Isa(isaEndian, isaName, isaUnit), inImage)
import           Disasm.Decompile (analyse, functionsOf)
import           Disasm.Decompile.Program (Program)
import           Disasm.Image (Copy, loadImage, withCopies)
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
  , anProgram :: Program
  }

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
          Right s | (by, '\n' : rest) <- break (== '\n') s, by == show tool, Just p <- readMaybe rest -> pure p
          _ -> do
            let p = analyse isa img extra
                text = show p
            _ <- evaluate (length text)
            -- (no cache, no harm)
            void (try (do createDirectoryIfMissing True dir
                          writeFile (kept extra <.> "new") (show tool ++ "\n" ++ text)
                          renameFile (kept extra <.> "new") (kept extra)) :: IO (Either IOException ()))
            pure p
  found <- with []
  let asked = [ a | a <- S.toList (S.fromList wanted), inImage img a ]
      missing p = filter (`S.notMember` S.fromList (functionsOf p)) asked
  -- only what it does not find itself makes another analysis
  Analysed isa img <$> case missing found of
    []    -> pure found
    extra -> do
      p <- with extra
      -- (one found before may not be now: a function that is asked for and
      -- jumps into it has it as a part of itself, if it is not asked for)
      if null (missing p) then pure p else with asked
