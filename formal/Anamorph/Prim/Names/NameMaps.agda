-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The maps by name of Anamorph.Prim.Names (plan 0.16, section 3), by what a
-- lookup finds: insert, delete, filter and union find what they say. None
-- needs the list sorted: compare gives EQ only for the same name.
module Anamorph.Prim.Names.NameMaps where

open import Haskell.Prelude hiding (Eq)
open import Haskell.Prim using (magic; c2n)
open import Haskell.Law.Eq.Def using (equality; equality')
open import Haskell.Law.Eq.Instances
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (sym; cong; cong₂; trans; subst)

open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws using (bool; if-T; if-F; eqS; eqS-refl)

private variable
  A : Set

-- ---------------------------------------------------------------------------
-- compare on names: EQ only for the same name

LT≢EQ : ∀ {x y : Char} → LT ≡ EQ → x ≡ y
LT≢EQ ()

GT≢EQ : ∀ {x y : Char} → GT ≡ EQ → x ≡ y
GT≢EQ ()

char-EQ′ : ∀ (x y : Char) → compare x y ≡ EQ → (x < y) ≡ True ⊎ (x < y) ≡ False
         → (x == y) ≡ True ⊎ (x == y) ≡ False → x ≡ y
char-EQ′ x y h (inj₁ l) _        = LT≢EQ (trans (sym (if-T l)) h)
char-EQ′ x y h (inj₂ l) (inj₁ e) = equality x y e
char-EQ′ x y h (inj₂ l) (inj₂ e) = GT≢EQ (trans (sym (trans (if-F l) (if-F e))) h)

char-EQ : ∀ (x y : Char) → compare x y ≡ EQ → x ≡ y
char-EQ x y h = char-EQ′ x y h (bool (x < y)) (bool (x == y))

<>-EQ₁ : ∀ (o p : Ordering) → (o <> p) ≡ EQ → o ≡ EQ
<>-EQ₁ EQ p h = refl

<>-EQ₂ : ∀ (o p : Ordering) → (o <> p) ≡ EQ → p ≡ EQ
<>-EQ₂ EQ p h = h

str-EQ : ∀ (x y : String) → compare x y ≡ EQ → x ≡ y
str-EQ []       []       h = refl
str-EQ (c ∷ cs) (d ∷ ds) h =
  cong₂ _∷_ (char-EQ c d (<>-EQ₁ (compare c d) (compare cs ds) h))
            (str-EQ cs ds (<>-EQ₂ (compare c d) (compare cs ds) h))

-- ---------------------------------------------------------------------------
-- What a lookup finds

-- The lookup of a name in a map that begins with another.
look-other : ∀ (k j : String) (w : A) (m : NameMap A) → (k == j) ≡ False → lookupNM k ((j , w) ∷ m) ≡ lookupNM k m
look-other k j w m e = if-F e

look-same : ∀ (k j : String) (w : A) (m : NameMap A) → (k == j) ≡ True → lookupNM k ((j , w) ∷ m) ≡ Just w
look-same k j w m e = if-T e

-- An insert finds its value at its name and what was there elsewhere.
Ins : String → String → A → NameMap A → NameMap A → Set
Ins k i v m m′ = lookupNM k m′ ≡ (if k == i then Just v else lookupNM k m)

-- compare of a name with itself.
nat-lt-refl : ∀ (n : Nat) → (n < n) ≡ False
nat-lt-refl zero    = refl
nat-lt-refl (suc n) = nat-lt-refl n

char-refl : ∀ (c : Char) → compare c c ≡ EQ
char-refl c = trans (if-F (nat-lt-refl (c2n c))) (if-T (equality' c c refl))

str-refl : ∀ (x : String) → compare x x ≡ EQ
str-refl []       = refl
str-refl (c ∷ cs) = trans (cong (_<> compare cs cs) (char-refl c)) (str-refl cs)

GT-EQ : ∀ {B : Set} {x y : B} → GT ≡ EQ → x ≡ y
GT-EQ ()

Nothing≢Just′ : ∀ {B : Set} {x : A} {y z : B} → Nothing ≡ Just x → y ≡ z
Nothing≢Just′ ()

-- Inserting at a name equal to the first one.
ins-EQ : ∀ (k i : String) (v w : A) (m : NameMap A) (b : Bool) → (k == i) ≡ b
       → lookupNM k ((i , v) ∷ m) ≡ (if b then Just v else lookupNM k ((i , w) ∷ m))
ins-EQ k i v w m True  e = if-T e
ins-EQ k i v w m False e = trans (if-F e) (sym (if-F e))

-- Inserting after the first one, whose name is not the inserted one.
ins-GT : ∀ (k i j : String) (v w : A) (m : NameMap A) → compare i j ≡ GT → (b c : Bool) → (k == j) ≡ b → (k == i) ≡ c
       → lookupNM k (insertNM i v m) ≡ (if c then Just v else lookupNM k m)
       → lookupNM k ((j , w) ∷ insertNM i v m) ≡ (if c then Just v else lookupNM k ((j , w) ∷ m))
ins-GT k i j v w m g True  True  e f ih =
  GT-EQ (trans (sym g) (subst (λ z → compare z j ≡ EQ) (trans (sym (equality k j e)) (equality k i f)) (str-refl j)))
ins-GT k i j v w m g True  False e f ih = trans (if-T e) (sym (if-T e))
ins-GT k i j v w m g False True  e f ih = trans (if-F e) ih
ins-GT k i j v w m g False False e f ih = trans (if-F e) (trans ih (sym (if-F e)))

ins-cases : ∀ (k i j : String) (v w : A) (m : NameMap A) (o : Ordering) → compare i j ≡ o
          → Ins k i v m (insertNM i v m) → Ins k i v ((j , w) ∷ m) (insertAt i v j w m o)
ins-cases k i j v w m LT _ _  = refl
ins-cases k i j v w m EQ c _  = subst (λ z → Ins k i v ((z , w) ∷ m) ((i , v) ∷ m)) (str-EQ i j c) (ins-EQ k i v w m (k == i) refl)
ins-cases k i j v w m GT g ih = ins-GT k i j v w m g (k == j) (k == i) refl refl ih

lookup-insert : ∀ (k i : String) (v : A) (m : NameMap A) → Ins k i v m (insertNM i v m)
lookup-insert k i v []             = refl
lookup-insert k i v ((j , w) ∷ m) = ins-cases k i j v w m (compare i j) refl (lookup-insert k i v m)

-- ---------------------------------------------------------------------------
-- The pairs of a map. Facts about every binding of an environment are kept
-- of its pairs: a lookup finds one, and every operation's pairs come from
-- those it was given (so no map need hold each name once).

data In {B : Set} (x : B) : List B → Set where
  in-here  : ∀ {xs} → In x (x ∷ xs)
  in-there : ∀ {y xs} → In x xs → In x (y ∷ xs)

Nothing≢Just : ∀ {B : Set} {x : A} {y : B} → Nothing ≡ Just x → In y []
Nothing≢Just ()

just-inj : ∀ {x y : A} → Just x ≡ Just y → x ≡ y
just-inj refl = refl

lookup-inIf : ∀ (k j : String) (w x : A) (m : NameMap A) (b : Bool) → (k == j) ≡ b
            → (lookupNM k m ≡ Just x → In (k , x) m)
            → (if b then Just w else lookupNM k m) ≡ Just x → In (k , x) ((j , w) ∷ m)
lookup-inIf k j w x m True  e ih h = subst (λ z → In (k , z) ((j , w) ∷ m)) (just-inj h)
                                       (subst (λ z → In (k , w) ((z , w) ∷ m)) (equality k j e) in-here)
lookup-inIf k j w x m False e ih h = in-there (ih h)

lookup-in : ∀ (k : String) (m : NameMap A) (x : A) → lookupNM k m ≡ Just x → In (k , x) m
lookup-in k []             x ()
lookup-in k ((j , w) ∷ m) x h = lookup-inIf k j w x m (k == j) refl (lookup-in k m x) h

-- A name's binding, a pair of the map.
Has : String → A → NameMap A → Set
Has k x m = In (k , x) m

lookup-has : ∀ (k : String) (m : NameMap A) (x : A) → lookupNM k m ≡ Just x → Has k x m
lookup-has = lookup-in

-- The pairs of an insert.
in-insert-there : ∀ (p : String × A) (i j : String) (v w : A) (m : NameMap A)
                → p ≡ (i , v) ⊎ In p m → p ≡ (i , v) ⊎ In p ((j , w) ∷ m)
in-insert-there p i j v w m (inj₁ e) = inj₁ e
in-insert-there p i j v w m (inj₂ h) = inj₂ (in-there h)

in-insertAt : ∀ (p : String × A) (i j : String) (v w : A) (m : NameMap A) (o : Ordering)
            → (In p (insertNM i v m) → p ≡ (i , v) ⊎ In p m)
            → In p (insertAt i v j w m o) → p ≡ (i , v) ⊎ In p ((j , w) ∷ m)
in-insertAt p i j v w m LT ih in-here               = inj₁ refl
in-insertAt p i j v w m LT ih (in-there h)          = inj₂ h
in-insertAt p i j v w m EQ ih in-here               = inj₁ refl
in-insertAt p i j v w m EQ ih (in-there h)          = inj₂ (in-there h)
in-insertAt p i j v w m GT ih in-here               = inj₂ in-here
in-insertAt p i j v w m GT ih (in-there h)          = in-insert-there p i j v w m (ih h)

in-insert : ∀ (p : String × A) (i : String) (v : A) (m : NameMap A) → In p (insertNM i v m) → p ≡ (i , v) ⊎ In p m
in-insert p i v []             in-here      = inj₁ refl
in-insert p i v []             (in-there ())
in-insert p i v ((j , w) ∷ m) h            = in-insertAt p i j v w m (compare i j) (in-insert p i v m) h

-- The pairs of a filter.
in-filterIf : ∀ (q : String × A → Bool) (p y : String × A) (m : NameMap A) (b : Bool) → q y ≡ b
            → (In p (filter q m) → In p m)
            → In p (if b then y ∷ filter q m else filter q m) → In p (y ∷ m)
in-filterIf q p y m True  e ih in-here      = in-here
in-filterIf q p y m True  e ih (in-there h) = in-there (ih h)
in-filterIf q p y m False e ih h            = in-there (ih h)

in-filter : ∀ (q : String × A → Bool) (p : String × A) (m : NameMap A) → In p (filter q m) → In p m
in-filter q p []      ()
in-filter q p (y ∷ m) h = in-filterIf q p y m (q y) refl (in-filter q p m) h

passIf : ∀ (q : String × A → Bool) (p y : String × A) (m : NameMap A) (b : Bool) → q y ≡ b
       → (In p (filter q m) → q p ≡ True)
       → In p (if b then y ∷ filter q m else filter q m) → q p ≡ True
passIf q p y m True  e ih in-here      = e
passIf q p y m True  e ih (in-there h) = ih h
passIf q p y m False e ih h            = ih h

in-filter-pass : ∀ (q : String × A → Bool) (p : String × A) (m : NameMap A) → In p (filter q m) → q p ≡ True
in-filter-pass q p []      ()
in-filter-pass q p (y ∷ m) h = passIf q p y m (q y) refl (in-filter-pass q p m) h

-- A name a filter left out: the pair a lookup finds of it did not pass.
outIf : ∀ (q : String × A → Bool) (k j : String) (w x : A) (m : NameMap A) (b c : Bool) → (k == j) ≡ b → q (j , w) ≡ c
      → (lookupNM k m ≡ Just x → lookupNM k (filter q m) ≡ Nothing → q (k , x) ≡ False)
      → (if b then Just w else lookupNM k m) ≡ Just x
      → lookupNM k (if c then (j , w) ∷ filter q m else filter q m) ≡ Nothing → q (k , x) ≡ False
outIf q k j w x m True  True  e f ih h n = Nothing≢Just′ (trans (sym n) (if-T e))
outIf q k j w x m True  False e f ih h n = subst (λ z → q (k , z) ≡ False) (just-inj h) (subst (λ z → q (z , w) ≡ False) (sym (equality k j e)) f)
outIf q k j w x m False True  e f ih h n = ih h (trans (sym (if-F e)) n)
outIf q k j w x m False False e f ih h n = ih h n

lookup-filter-out : ∀ (q : String × A → Bool) (k : String) (m : NameMap A) (x : A)
                  → lookupNM k m ≡ Just x → lookupNM k (filter q m) ≡ Nothing → q (k , x) ≡ False
lookup-filter-out q k []             x () n
lookup-filter-out q k ((j , w) ∷ m) x h n = outIf q k j w x m (k == j) (q (j , w)) refl refl (lookup-filter-out q k m x) h n

-- ---------------------------------------------------------------------------
-- Unions: the left one's where it has the name

union-cons : ∀ (k j : String) (w : A) (l r : NameMap A) (b : Bool) → (k == j) ≡ b
           → lookupNM k (unionNM l r) ≡ maybe (lookupNM k r) Just (lookupNM k l)
           → (if b then Just w else lookupNM k (unionNM l r)) ≡ maybe (lookupNM k r) Just (if b then Just w else lookupNM k l)
union-cons k j w l r True  e ih = refl
union-cons k j w l r False e ih = ih

lookup-union : ∀ (k : String) (l r : NameMap A) → lookupNM k (unionNM l r) ≡ maybe (lookupNM k r) Just (lookupNM k l)
lookup-union k []             r = refl
lookup-union k ((j , w) ∷ l) r = trans (lookup-insert k j w (unionNM l r)) (union-cons k j w l r (k == j) refl (lookup-union k l r))

in-union-cons′ : ∀ (p : String × A) (j : String) (w : A) (l r : NameMap A) → In p l ⊎ In p r → In p ((j , w) ∷ l) ⊎ In p r
in-union-cons′ p j w l r (inj₁ h) = inj₁ (in-there h)
in-union-cons′ p j w l r (inj₂ h) = inj₂ h

mutual
  in-union : ∀ (p : String × A) (l r : NameMap A) → In p (unionNM l r) → In p l ⊎ In p r
  in-union p []             r h = inj₂ h
  in-union p ((j , w) ∷ l) r h = in-union-cons p j w l r (in-insert p j w (unionNM l r) h)

  in-union-cons : ∀ (p : String × A) (j : String) (w : A) (l r : NameMap A) → p ≡ (j , w) ⊎ In p (unionNM l r) → In p ((j , w) ∷ l) ⊎ In p r
  in-union-cons p j w l r (inj₁ refl) = inj₁ in-here
  in-union-cons p j w l r (inj₂ h)    = in-union-cons′ p j w l r (in-union p l r h)
