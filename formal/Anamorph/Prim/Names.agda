-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- Sets of register names and maps by block address, as the passes use them.
--
-- Each is a list here, and that list is what the proofs compute with. In
-- the Haskell, formal/agda2hs.yaml puts Data.Set and Data.Map in their
-- place (formal/ghc/Anamorph/Prim/Containers.hs). That is trusted, as the
-- integer primitives are: read as a set (what is a member) or as a map
-- (what a key finds), each operation here is GHC's. So nothing outside this
-- module looks at a list's order or its repeats: only these operations
-- touch them.
--
-- Nothing here is compiled itself; only its uses are, rewritten.
module Anamorph.Prim.Names where

open import Haskell.Prelude
open import Haskell.Data.Maybe using (isJust; fromMaybe; mapMaybe)

-- ---------------------------------------------------------------------------
-- Sets of names (Data.Set String)

NameSet : Set
NameSet = List String

emptyN : NameSet
emptyN = []

memberN : String → NameSet → Bool
memberN x s = elem x s

insertN : String → NameSet → NameSet
insertN x s = x ∷ s

deleteN : String → NameSet → NameSet
deleteN x s = filter (λ y → not (x == y)) s

unionN : NameSet → NameSet → NameSet
unionN a b = a ++ b

unionsN : List NameSet → NameSet
unionsN = concat

differenceN : NameSet → NameSet → NameSet
differenceN a b = filter (λ y → not (memberN y b)) a

fromListN : List String → NameSet
fromListN xs = xs

filterN : (String → Bool) → NameSet → NameSet
filterN p s = filter p s

subsetN : NameSet → NameSet → Bool
subsetN a b = all (λ x → memberN x b) a

-- Data.Set's (==): the same members.
eqN : NameSet → NameSet → Bool
eqN a b = subsetN a b && subsetN b a

-- ---------------------------------------------------------------------------
-- Sets of addresses (Data.Set Integer), for a worklist

AddrSet : Set
AddrSet = List Integer

fromListA : List Integer → AddrSet
fromListA xs = xs

unionA : AddrSet → AddrSet → AddrSet
unionA a b = a ++ b

maxOf : Integer → List Integer → Integer
maxOf m []       = m
maxOf m (x ∷ xs) = maxOf (if m < x then x else m) xs

-- Data.Set's maxView: the greatest member, and the others.
maxViewA : AddrSet → Maybe (Integer × AddrSet)
maxViewA []       = Nothing
maxViewA (x ∷ xs) = let m = maxOf x xs in Just (m , filter (λ y → not (y == m)) (x ∷ xs))

-- ---------------------------------------------------------------------------
-- Maps by address (Data.Map Integer a): a key finds its first pair

AddrMap : Set → Set
AddrMap a = List (Integer × a)

emptyM : {a : Set} → AddrMap a
emptyM = []

lookupM : {a : Set} → Integer → AddrMap a → Maybe a
lookupM k []             = Nothing
lookupM k ((j , v) ∷ m) = if k == j then Just v else lookupM k m

memberM : {a : Set} → Integer → AddrMap a → Bool
memberM k m = isJust (lookupM k m)

findWithDefaultM : {a : Set} → a → Integer → AddrMap a → a
findWithDefaultM d k m = fromMaybe d (lookupM k m)

insertM : {a : Set} → Integer → a → AddrMap a → AddrMap a
insertM k v m = (k , v) ∷ m

-- Data.Map's fromList: the last pair of a key wins.
fromListM : {a : Set} → List (Integer × a) → AddrMap a
fromListM xs = reverse xs

-- Data.Map's insertWith f k v: f v old where the key is there.
insertWithAt : {a : Set} → (a → a → a) → Integer → a → AddrMap a → Maybe a → AddrMap a
insertWithAt f k v m Nothing  = (k , v) ∷ m
insertWithAt f k v m (Just o) = (k , f v o) ∷ m

insertWithM : {a : Set} → (a → a → a) → Integer → a → AddrMap a → AddrMap a
insertWithM f k v m = insertWithAt f k v m (lookupM k m)

-- Data.Map's fromListWith f: each pair inserted in turn, with f.
fromListWithM : {a : Set} → (a → a → a) → List (Integer × a) → AddrMap a
fromListWithM f xs = foldl (λ m kv → insertWithM f (fst kv) (snd kv) m) [] xs

-- ---------------------------------------------------------------------------
-- Maps by name (Data.Map String a): a list of pairs, by name in order,
-- each name once, as Data.Map keeps them, so its toList is the Haskell one.

NameMap : Set → Set
NameMap a = List (String × a)

emptyNM : {a : Set} → NameMap a
emptyNM = []

singletonNM : {a : Set} → String → a → NameMap a
singletonNM k v = (k , v) ∷ []

lookupNM : {a : Set} → String → NameMap a → Maybe a
lookupNM k []             = Nothing
lookupNM k ((j , v) ∷ m) = if k == j then Just v else lookupNM k m

memberNM : {a : Set} → String → NameMap a → Bool
memberNM k m = isJust (lookupNM k m)

findWithDefaultNM : {a : Set} → a → String → NameMap a → a
findWithDefaultNM d k m = fromMaybe d (lookupNM k m)

mutual
  insertNM : {a : Set} → String → a → NameMap a → NameMap a
  insertNM k v []             = (k , v) ∷ []
  insertNM k v ((j , w) ∷ m) = insertAt k v j w m (compare k j)

  insertAt : {a : Set} → String → a → String → a → NameMap a → Ordering → NameMap a
  insertAt k v j w m LT = (k , v) ∷ (j , w) ∷ m
  insertAt k v j w m EQ = (k , v) ∷ m
  insertAt k v j w m GT = (j , w) ∷ insertNM k v m

deleteNM : {a : Set} → String → NameMap a → NameMap a
deleteNM k m = filter (λ kv → not (fst kv == k)) m

-- Data.Map's fromList: the last pair of a name wins.
fromListNM : {a : Set} → List (String × a) → NameMap a
fromListNM kvs = foldl (λ m kv → insertNM (fst kv) (snd kv) m) [] kvs

-- Data.Map's fromSet of one value: each name of the set has it.
fromSetNM : {a : Set} → a → NameSet → NameMap a
fromSetNM v s = foldr (λ n m → insertNM n v m) [] s

toListNM : {a : Set} → NameMap a → List (String × a)
toListNM m = m

keysNM : {a : Set} → NameMap a → List String
keysNM m = map fst m

sizeNM : {a : Set} → NameMap a → Int
sizeNM m = length m

filterNM : {a : Set} → (a → Bool) → NameMap a → NameMap a
filterNM p m = filter (λ kv → p (snd kv)) m

filterWithKeyNM : {a : Set} → (String → a → Bool) → NameMap a → NameMap a
filterWithKeyNM p m = filter (λ kv → p (fst kv) (snd kv)) m

-- Data.Map's union: the left one's where a name is in both.
unionNM : {a : Set} → NameMap a → NameMap a → NameMap a
unionNM l r = foldr (λ kv acc → insertNM (fst kv) (snd kv) acc) r l

mapMaybeNM : {a b : Set} → (a → Maybe b) → NameMap a → NameMap b
mapMaybeNM f m = mapMaybe (λ kv → fmap (λ y → (fst kv , y)) (f (snd kv))) m

intersectionWithNM : {a b c : Set} → (a → b → c) → NameMap a → NameMap b → NameMap c
intersectionWithNM f l r = mapMaybe (λ kv → fmap (λ y → (fst kv , f (snd kv) y)) (lookupNM (fst kv) r)) l
