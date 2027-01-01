-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Work on many functions, on all the processor's cores.
module Cli.Cores (onAllCores) where

import           Control.Concurrent (forkIO, getNumCapabilities, setNumCapabilities)
import           Control.Concurrent.MVar (modifyMVar, newEmptyMVar, newMVar, putMVar, takeMVar)
import           Control.Exception (SomeException, evaluate, try)
import           Control.Monad (replicateM)
import qualified Data.ByteString as BS
import           GHC.Conc (getNumProcessors)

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
