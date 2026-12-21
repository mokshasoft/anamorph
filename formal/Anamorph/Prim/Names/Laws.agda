-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- What is a member of a set of names made by each operation of
-- Anamorph.Prim.Names (plan 0.16, section 3): the only facts about them the
-- proofs use, so that they hold of Data.Set's as well.
module Anamorph.Prim.Names.Laws where

open import Haskell.Prelude
open import Haskell.Prim using (magic)
open import Relation.Binary.PropositionalEquality using (sym; cong; trans; subst)
open import Haskell.Law.Eq.Def using (IsLawfulEq; equality; equality')
open import Haskell.Law.Eq.Instances
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

open import Anamorph.Prim.Names

-- ---------------------------------------------------------------------------
-- Booleans

||-T : ∀ {a b : Bool} → (a || b) ≡ True → a ≡ True ⊎ b ≡ True
||-T {True}  _ = inj₁ refl
||-T {False} h = inj₂ h

||-l : ∀ {a : Bool} (b : Bool) → a ≡ True → (a || b) ≡ True
||-l b refl = refl

||-r : ∀ (a : Bool) {b : Bool} → b ≡ True → (a || b) ≡ True
||-r True  _ = refl
||-r False h = h

||-F : ∀ {a b : Bool} → (a || b) ≡ False → a ≡ False × b ≡ False
||-F {False} h = refl , h

&&-T : ∀ {a b : Bool} → (a && b) ≡ True → a ≡ True × b ≡ True
&&-T {True} h = refl , h

&&-I : ∀ {a b : Bool} → a ≡ True → b ≡ True → (a && b) ≡ True
&&-I refl h = h

not-T : ∀ {a : Bool} → not a ≡ True → a ≡ False
not-T {False} _ = refl

not-F : ∀ {a : Bool} → not a ≡ False → a ≡ True
not-F {True} _ = refl

not-I : ∀ {a : Bool} → a ≡ False → not a ≡ True
not-I refl = refl

T≢F : ∀ {a : Bool} → a ≡ True → a ≡ False → ⊥
T≢F refl ()

if-T : ∀ {A : Set} {b : Bool} {x y : A} → b ≡ True → (if b then x else y) ≡ x
if-T refl = refl

if-F : ∀ {A : Set} {b : Bool} {x y : A} → b ≡ False → (if b then x else y) ≡ y
if-F refl = refl

-- A boolean is one of the two.
bool : (b : Bool) → b ≡ True ⊎ b ≡ False
bool True  = inj₁ refl
bool False = inj₂ refl

-- ---------------------------------------------------------------------------
-- Names

infix 4 _∈N_ _∉N_

_∈N_ : String → NameSet → Set
x ∈N s = memberN x s ≡ True

_∉N_ : String → NameSet → Set
x ∉N s = memberN x s ≡ False

eqS : (x y : String) → (x == y) ≡ True → x ≡ y
eqS x y h = equality x y h

eqS-refl : (x : String) → (x == x) ≡ True
eqS-refl x = equality' x x refl

∈-here : ∀ x s → x ∈N (x ∷ s)
∈-here x s = ||-l (memberN x s) (eqS-refl x)

∈-there : ∀ y x s → y ∈N s → y ∈N (x ∷ s)
∈-there y x s h = ||-r (y == x) h

∈-∷′ : ∀ y x s → (y == x) ≡ True ⊎ y ∈N s → y ≡ x ⊎ y ∈N s
∈-∷′ y x s (inj₁ e) = inj₁ (eqS y x e)
∈-∷′ y x s (inj₂ e) = inj₂ e

∈-∷ : ∀ y x s → y ∈N (x ∷ s) → y ≡ x ⊎ y ∈N s
∈-∷ y x s h = ∈-∷′ y x s (||-T {y == x} h)

∉→¬∈ : ∀ y s → y ∉N s → y ∈N s → ⊥
∉→¬∈ y s f t = T≢F t f

¬∈→∉′ : ∀ y s → (y ∈N s → ⊥) → memberN y s ≡ True ⊎ memberN y s ≡ False → y ∉N s
¬∈→∉′ y s f (inj₁ t) = magic (f t)
¬∈→∉′ y s f (inj₂ e) = e

¬∈→∉ : ∀ y s → (y ∈N s → ⊥) → y ∉N s
¬∈→∉ y s f = ¬∈→∉′ y s f (bool (memberN y s))

-- ---------------------------------------------------------------------------
-- Union

∈-union-step : ∀ y x a b → y ∈N a ⊎ y ∈N b → y ∈N (x ∷ a) ⊎ y ∈N b
∈-union-step y x a b (inj₁ u) = inj₁ (∈-there y x a u)
∈-union-step y x a b (inj₂ u) = inj₂ u

mutual
  ∈-union : ∀ y a b → y ∈N unionN a b → y ∈N a ⊎ y ∈N b
  ∈-union y []      b h = inj₂ h
  ∈-union y (x ∷ a) b h = ∈-union-∷ y x a b (∈-∷ y x (a ++ b) h)

  ∈-union-∷ : ∀ y x a b → y ≡ x ⊎ y ∈N (a ++ b) → y ∈N (x ∷ a) ⊎ y ∈N b
  ∈-union-∷ y x a b (inj₁ refl) = inj₁ (∈-here y a)
  ∈-union-∷ y x a b (inj₂ t)    = ∈-union-step y x a b (∈-union y a b t)

mutual
  ∈-unionˡ : ∀ y a b → y ∈N a → y ∈N unionN a b
  ∈-unionˡ y []      b ()
  ∈-unionˡ y (x ∷ a) b h = ∈-unionˡ-∷ y x a b (∈-∷ y x a h)

  ∈-unionˡ-∷ : ∀ y x a b → y ≡ x ⊎ y ∈N a → y ∈N (x ∷ (a ++ b))
  ∈-unionˡ-∷ y x a b (inj₁ refl) = ∈-here y (a ++ b)
  ∈-unionˡ-∷ y x a b (inj₂ t)    = ∈-there y x (a ++ b) (∈-unionˡ y a b t)

∈-unionʳ : ∀ y a b → y ∈N b → y ∈N unionN a b
∈-unionʳ y []      b h = h
∈-unionʳ y (x ∷ a) b h = ∈-there y x (a ++ b) (∈-unionʳ y a b h)

unions-∷ : ∀ a ss → unionsN (a ∷ ss) ≡ unionN a (unionsN ss)
unions-∷ a ss = refl

-- ---------------------------------------------------------------------------
-- Filter, and what is made of it

mutual
  ∈-filter : ∀ (p : String → Bool) y s → y ∈N filter p s → y ∈N s × p y ≡ True
  ∈-filter p y []      ()
  ∈-filter p y (x ∷ s) h = ∈-filter-if p y x s (p x) refl h

  ∈-filter-if : ∀ (p : String → Bool) y x s (b : Bool) → p x ≡ b
              → y ∈N (if b then x ∷ filter p s else filter p s) → y ∈N (x ∷ s) × p y ≡ True
  ∈-filter-if p y x s True  e h = ∈-filter-here p y x s e (∈-∷ y x (filter p s) h)
  ∈-filter-if p y x s False e h = ∈-there y x s (fst (∈-filter p y s h)) , snd (∈-filter p y s h)

  ∈-filter-here : ∀ (p : String → Bool) y x s → p x ≡ True → y ≡ x ⊎ y ∈N filter p s
                → y ∈N (x ∷ s) × p y ≡ True
  ∈-filter-here p y x s e (inj₁ refl) = ∈-here y s , e
  ∈-filter-here p y x s e (inj₂ t)    = ∈-there y x s (fst (∈-filter p y s t)) , snd (∈-filter p y s t)

mutual
  ∈-filter-I : ∀ (p : String → Bool) y s → y ∈N s → p y ≡ True → y ∈N filter p s
  ∈-filter-I p y []      () _
  ∈-filter-I p y (x ∷ s) h py = ∈-filter-I-if p y x s (p x) refl (∈-∷ y x s h) py

  ∈-filter-I-if : ∀ (p : String → Bool) y x s (b : Bool) → p x ≡ b → y ≡ x ⊎ y ∈N s → p y ≡ True
                → y ∈N (if b then x ∷ filter p s else filter p s)
  ∈-filter-I-if p y x s True  e (inj₁ refl) py = ∈-here y (filter p s)
  ∈-filter-I-if p y x s True  e (inj₂ t)    py = ∈-there y x (filter p s) (∈-filter-I p y s t py)
  ∈-filter-I-if p y x s False e (inj₁ refl) py = magic (T≢F py e)
  ∈-filter-I-if p y x s False e (inj₂ t)    py = ∈-filter-I p y s t py

-- Delete

neqS : ∀ x y → not (x == y) ≡ True → y ≡ x → ⊥
neqS x y h refl = T≢F (eqS-refl x) (not-T h)

∈-delete : ∀ y x s → y ∈N deleteN x s → y ∈N s × (y ≡ x → ⊥)
∈-delete y x s h = fst (∈-filter (λ z → not (x == z)) y s h) , neqS x y (snd (∈-filter (λ z → not (x == z)) y s h))

neqS-I′ : ∀ x y → (y ≡ x → ⊥) → (x == y) ≡ True ⊎ (x == y) ≡ False → not (x == y) ≡ True
neqS-I′ x y f (inj₁ t) = magic (f (sym (eqS x y t)))
neqS-I′ x y f (inj₂ e) = not-I e

∈-delete-I : ∀ y x s → y ∈N s → (y ≡ x → ⊥) → y ∈N deleteN x s
∈-delete-I y x s h f = ∈-filter-I (λ z → not (x == z)) y s h (neqS-I′ x y f (bool (x == y)))

-- Difference

∈-difference : ∀ y a b → y ∈N differenceN a b → y ∈N a × y ∉N b
∈-difference y a b h = fst (∈-filter (λ z → not (memberN z b)) y a h) , not-T (snd (∈-filter (λ z → not (memberN z b)) y a h))

∈-difference-I : ∀ y a b → y ∈N a → y ∉N b → y ∈N differenceN a b
∈-difference-I y a b h n = ∈-filter-I (λ z → not (memberN z b)) y a h (not-I n)

-- Subset

mutual
  ∈-subset : ∀ y a b → subsetN a b ≡ True → y ∈N a → y ∈N b
  ∈-subset y []      b _ ()
  ∈-subset y (x ∷ a) b h t = ∈-subset-∷ y x a b (&&-T h) (∈-∷ y x a t)

  ∈-subset-∷ : ∀ y x a b → memberN x b ≡ True × subsetN a b ≡ True → y ≡ x ⊎ y ∈N a → y ∈N b
  ∈-subset-∷ y x a b (hx , ha) (inj₁ refl) = hx
  ∈-subset-∷ y x a b (hx , ha) (inj₂ t)    = ∈-subset y a b ha t
