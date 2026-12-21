-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | The sets and maps of formal/Anamorph/Prim/Names.agda: Data.Set and
-- Data.Map in the place of the lists there. Part of the trusted list
-- (formal/agda2hs.yaml): read as a set or a map, each is the Agda one.
module Anamorph.Prim.Containers
  ( NameSet
  , emptyN
  , memberN
  , insertN
  , deleteN
  , unionN
  , unionsN
  , differenceN
  , fromListN
  , filterN
  , subsetN
  , eqN
  , AddrSet
  , fromListA
  , unionA
  , maxViewA
  , AddrMap
  , emptyM
  , lookupM
  , memberM
  , findWithDefaultM
  , insertM
  , fromListM
  , insertWithM
  , fromListWithM
  ) where

import qualified Data.Map.Strict as M
import qualified Data.Set as S

type NameSet = S.Set String

emptyN :: NameSet
emptyN = S.empty

memberN :: String -> NameSet -> Bool
memberN = S.member

insertN :: String -> NameSet -> NameSet
insertN = S.insert

deleteN :: String -> NameSet -> NameSet
deleteN = S.delete

unionN :: NameSet -> NameSet -> NameSet
unionN = S.union

unionsN :: [NameSet] -> NameSet
unionsN = S.unions

differenceN :: NameSet -> NameSet -> NameSet
differenceN = S.difference

fromListN :: [String] -> NameSet
fromListN = S.fromList

filterN :: (String -> Bool) -> NameSet -> NameSet
filterN = S.filter

subsetN :: NameSet -> NameSet -> Bool
subsetN = S.isSubsetOf

eqN :: NameSet -> NameSet -> Bool
eqN = (==)

type AddrSet = S.Set Integer

fromListA :: [Integer] -> AddrSet
fromListA = S.fromList

unionA :: AddrSet -> AddrSet -> AddrSet
unionA = S.union

maxViewA :: AddrSet -> Maybe (Integer, AddrSet)
maxViewA = S.maxView

type AddrMap a = M.Map Integer a

emptyM :: AddrMap a
emptyM = M.empty

lookupM :: Integer -> AddrMap a -> Maybe a
lookupM = M.lookup

memberM :: Integer -> AddrMap a -> Bool
memberM = M.member

findWithDefaultM :: a -> Integer -> AddrMap a -> a
findWithDefaultM = M.findWithDefault

insertM :: Integer -> a -> AddrMap a -> AddrMap a
insertM = M.insert

fromListM :: [(Integer, a)] -> AddrMap a
fromListM = M.fromList

insertWithM :: (a -> a -> a) -> Integer -> a -> AddrMap a -> AddrMap a
insertWithM = M.insertWith

fromListWithM :: (a -> a -> a) -> [(Integer, a)] -> AddrMap a
fromListWithM = M.fromListWith
