-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- What a key finds in the maps by address of Anamorph.Prim.Names (plan
-- 0.16, section 3), built from a list of values each with its key: the
-- facts the proofs use, which hold of Data.Map's fromList as well (the last
-- value of a key is the one found).
module Anamorph.Prim.Names.Maps where

open import Haskell.Prelude
open import Haskell.Prim using (magic)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Haskell.Data.Maybe using (isJust; fromMaybe)
open import Relation.Binary.PropositionalEquality using (sym; cong; trans; subst)

open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws using (bool; if-T; if-F; &&-T; &&-I; T≢F)

private variable
  A B : Set

-- The map of a list, each value under its key.
keyed : (A → Integer) → (A → B) → List A → AddrMap B
keyed k f xs = fromListM (map (λ x → (k x , f x)) xs)

-- ---------------------------------------------------------------------------
-- Through map

fmapM : (A → B) → Maybe A → Maybe B
fmapM f Nothing  = Nothing
fmapM f (Just x) = Just (f x)

second : (A → B) → Integer × A → Integer × B
second f kv = (fst kv , f (snd kv))

lookup-if : ∀ (f : A → B) a j v (ps : AddrMap A) (b : Bool) → (a == j) ≡ b
          → lookupM a (map (second f) ps) ≡ fmapM f (lookupM a ps)
          → (if b then Just (f v) else lookupM a (map (second f) ps)) ≡ fmapM f (if b then Just v else lookupM a ps)
lookup-if f a j v ps True  e ih = refl
lookup-if f a j v ps False e ih = ih

lookup-second : ∀ (f : A → B) a (ps : AddrMap A) → lookupM a (map (second f) ps) ≡ fmapM f (lookupM a ps)
lookup-second f a []              = refl
lookup-second f a ((j , v) ∷ ps) = lookup-if f a j v ps (a == j) refl (lookup-second f a ps)

-- reverse, as fromListM is, commutes with map
rev-map : ∀ (h : A → B) (acc xs : List A) → foldl (flip _∷_) (map h acc) (map h xs) ≡ map h (foldl (flip _∷_) acc xs)
rev-map h acc []       = refl
rev-map h acc (x ∷ xs) = rev-map h (x ∷ acc) xs

keyed-map : ∀ (k : A → Integer) (f : A → B) xs → map (λ x → (k x , f x)) xs ≡ map (second f) (map (λ x → (k x , x)) xs)
keyed-map k f []       = refl
keyed-map k f (x ∷ xs) = cong ((k x , f x) ∷_) (keyed-map k f xs)

keyed-second : ∀ (k : A → Integer) (f : A → B) xs → keyed k f xs ≡ map (second f) (keyed k id xs)
keyed-second k f xs =
  trans (cong (foldl (flip _∷_) []) (keyed-map k f xs)) (rev-map (second f) [] (map (λ x → (k x , x)) xs))

-- What a key finds in the map of f is f of what it finds in the map of the
-- values themselves.
lookup-keyed : ∀ (k : A → Integer) (f : A → B) a xs → lookupM a (keyed k f xs) ≡ fmapM f (lookupM a (keyed k id xs))
lookup-keyed k f a xs = trans (cong (lookupM a) (keyed-second k f xs)) (lookup-second f a (keyed k id xs))

lookup-keyed-just : ∀ (k : A → Integer) (f : A → B) a xs x → lookupM a (keyed k id xs) ≡ Just x → lookupM a (keyed k f xs) ≡ Just (f x)
lookup-keyed-just k f a xs x h = trans (lookup-keyed k f a xs) (cong (fmapM f) h)

member-just : ∀ a (m : AddrMap A) x → lookupM a m ≡ Just x → memberM a m ≡ True
member-just a m x h = cong isJust h

findWithDefault-just : ∀ (d : A) a m x → lookupM a m ≡ Just x → findWithDefaultM d a m ≡ x
findWithDefault-just d a m x h = cong (fromMaybe d) h

-- ---------------------------------------------------------------------------
-- What a key finds is one of the values

all-if : ∀ (P : A → Bool) (a j : Integer) (v : A) (ps : AddrMap A) (x : A) (b : Bool) → P v ≡ True
       → (lookupM a ps ≡ Just x → P x ≡ True)
       → (if b then Just v else lookupM a ps) ≡ Just x → P x ≡ True
all-if P a j v ps x True  pv ih refl = pv
all-if P a j v ps x False pv ih h    = ih h

all-lookup : ∀ (P : A → Bool) (a : Integer) (ps : AddrMap A) (x : A) → all (λ kv → P (snd kv)) ps ≡ True → lookupM a ps ≡ Just x → P x ≡ True
all-lookup P a []              x h ()
all-lookup P a ((j , v) ∷ ps) x h l =
  all-if P a j v ps x (a == j) (fst (&&-T h)) (all-lookup P a ps x (snd (&&-T h))) l

all-rev : ∀ (P : A → Bool) (acc xs : List A) → all P acc ≡ True → all P xs ≡ True → all P (foldl (flip _∷_) acc xs) ≡ True
all-rev P acc []       ha hx = ha
all-rev P acc (x ∷ xs) ha hx = all-rev P (x ∷ acc) xs (&&-I (fst (&&-T hx)) ha) (snd (&&-T hx))

all-map : ∀ (P : A → Bool) (k : A → Integer) xs → all P xs ≡ True → all (λ kv → P (snd kv)) (map (λ x → (k x , x)) xs) ≡ True
all-map P k []       h = refl
all-map P k (x ∷ xs) h = &&-I (fst (&&-T h)) (all-map P k xs (snd (&&-T h)))

all-keyed : ∀ (P : A → Bool) (k : A → Integer) xs → all P xs ≡ True → all (λ kv → P (snd kv)) (keyed k id xs) ≡ True
all-keyed P k xs h = all-rev (λ kv → P (snd kv)) [] (map (λ x → (k x , x)) xs) refl (all-map P k xs h)

-- What a key finds meets what every value meets.
lookup-all : ∀ (P : A → Bool) (k : A → Integer) (a : Integer) (xs : List A) (x : A) → all P xs ≡ True → lookupM a (keyed k id xs) ≡ Just x → P x ≡ True
lookup-all P k a xs x h l = all-lookup P a (keyed k id xs) x (all-keyed P k xs h) l

-- ---------------------------------------------------------------------------
-- What a key finds is one of the values, as a member

data In {A : Set} (x : A) : List A → Set where
  in-here  : ∀ {xs} → In x (x ∷ xs)
  in-there : ∀ {y xs} → In x xs → In x (y ∷ xs)

in-lookup-if : ∀ (a j : Integer) (v : A) (ps : AddrMap A) (x : A) (b : Bool)
             → (lookupM a ps ≡ Just x → In x (map snd ps))
             → (if b then Just v else lookupM a ps) ≡ Just x → In x (v ∷ map snd ps)
in-lookup-if a j v ps x True  ih refl = in-here
in-lookup-if a j v ps x False ih h    = in-there (ih h)

in-lookup : ∀ (a : Integer) (ps : AddrMap A) (x : A) → lookupM a ps ≡ Just x → In x (map snd ps)
in-lookup a []              x ()
in-lookup a ((j , v) ∷ ps) x h = in-lookup-if a j v ps x (a == j) (in-lookup a ps x) h

in-rev′ : ∀ (x : A) (acc : List A) y ys → In x (y ∷ acc) ⊎ In x ys → In x acc ⊎ In x (y ∷ ys)
in-rev′ x acc y ys (inj₁ in-here)      = inj₂ in-here
in-rev′ x acc y ys (inj₁ (in-there h)) = inj₁ h
in-rev′ x acc y ys (inj₂ h)            = inj₂ (in-there h)

in-rev : ∀ (x : A) (acc ys : List A) → In x (foldl (flip _∷_) acc ys) → In x acc ⊎ In x ys
in-rev x acc []       h = inj₁ h
in-rev x acc (y ∷ ys) h = in-rev′ x acc y ys (in-rev x (y ∷ acc) ys h)

snd-keyed : ∀ (k : A → Integer) (xs : List A) → map snd (map (λ x → (k x , x)) xs) ≡ xs
snd-keyed k []       = refl
snd-keyed k (x ∷ xs) = cong (x ∷_) (snd-keyed k xs)

in-snd-keyed : ∀ (x : A) (k : A → Integer) (xs : List A) → In x (map snd (map (λ y → (k y , y)) xs)) → In x xs
in-snd-keyed x k xs h = subst (In x) (snd-keyed k xs) h

lookup-in′ : ∀ (k : A → Integer) (xs : List A) (x : A) → In x [] ⊎ In x (map snd (map (λ y → (k y , y)) xs)) → In x xs
lookup-in′ k xs x (inj₁ ())
lookup-in′ k xs x (inj₂ h) = in-snd-keyed x k xs h

-- What a key finds is one of the values.
lookup-in : ∀ (k : A → Integer) (a : Integer) (xs : List A) (x : A) → lookupM a (keyed k id xs) ≡ Just x → In x xs
lookup-in k a xs x h = lookup-in′ k xs x
  (in-rev x [] (map snd (map (λ y → (k y , y)) xs))
    (subst (In x) (sym (rev-map snd [] (map (λ y → (k y , y)) xs))) (in-lookup a (keyed k id xs) x h)))
