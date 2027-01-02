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
  , NameMap
  , emptyNM
  , singletonNM
  , lookupNM
  , memberNM
  , findWithDefaultNM
  , insertNM
  , deleteNM
  , fromListNM
  , fromSetNM
  , toListNM
  , keysNM
  , sizeNM
  , filterNM
  , filterWithKeyNM
  , unionNM
  , mapMaybeNM
  , intersectionWithNM
  , tabulate
  ) where

import qualified Data.Map.Lazy as ML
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

type NameMap a = M.Map String a

emptyNM :: NameMap a
emptyNM = M.empty

singletonNM :: String -> a -> NameMap a
singletonNM = M.singleton

lookupNM :: String -> NameMap a -> Maybe a
lookupNM = M.lookup

memberNM :: String -> NameMap a -> Bool
memberNM = M.member

findWithDefaultNM :: a -> String -> NameMap a -> a
findWithDefaultNM = M.findWithDefault

insertNM :: String -> a -> NameMap a -> NameMap a
insertNM = M.insert

deleteNM :: String -> NameMap a -> NameMap a
deleteNM = M.delete

fromListNM :: [(String, a)] -> NameMap a
fromListNM = M.fromList

-- | Each name of the set, with the one value.
fromSetNM :: a -> NameSet -> NameMap a
fromSetNM v = M.fromSet (const v)

toListNM :: NameMap a -> [(String, a)]
toListNM = M.toList

keysNM :: NameMap a -> [String]
keysNM = M.keys

sizeNM :: NameMap a -> Int
sizeNM = M.size

filterNM :: (a -> Bool) -> NameMap a -> NameMap a
filterNM = M.filter

filterWithKeyNM :: (String -> a -> Bool) -> NameMap a -> NameMap a
filterWithKeyNM = M.filterWithKey

unionNM :: NameMap a -> NameMap a -> NameMap a
unionNM = M.union

mapMaybeNM :: (a -> Maybe b) -> NameMap a -> NameMap b
mapMaybeNM = M.mapMaybe

intersectionWithNM :: (a -> b -> c) -> NameMap a -> NameMap b -> NameMap c
intersectionWithNM = M.intersectionWith

-- | A function of names, its values at the given names kept: the same
-- function. The table is made once for each partial application.
tabulate :: [String] -> (String -> a) -> String -> a
tabulate ks f = \n -> ML.findWithDefault (f n) n table
  where table = ML.fromList [ (k, f k) | k <- ks ]
{-# NOINLINE tabulate #-}
