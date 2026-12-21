-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- Sets of register names and maps by block address, as the passes use them
-- (plan 0.16, section 3).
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
open import Haskell.Data.Maybe using (isJust; fromMaybe)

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
insertWithM : {a : Set} → (a → a → a) → Integer → a → AddrMap a → AddrMap a
insertWithM f k v m = case lookupM k m of λ where
  Nothing  → (k , v) ∷ m
  (Just o) → (k , f v o) ∷ m

-- Data.Map's fromListWith f: each pair inserted in turn, with f.
fromListWithM : {a : Set} → (a → a → a) → List (Integer × a) → AddrMap a
fromListWithM f xs = foldl (λ m kv → insertWithM f (fst kv) (snd kv) m) [] xs
