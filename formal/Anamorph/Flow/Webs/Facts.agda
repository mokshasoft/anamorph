-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- What is known of each name after each of Flow.Webs's operations, by
-- name: what a write of the output's name n, a call's clobbers, and a copy
-- to itself leave.
module Anamorph.Flow.Webs.Facts where

open import Haskell.Prelude hiding (Eq)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (sym; cong; cong₂; trans; subst)

open import Anamorph.IR.Expr
open import Anamorph.Prim.Names
open import Haskell.Prim using (magic)
open import Haskell.Data.Maybe using (isJust; fromMaybe)
open import Anamorph.Prim.Names.Laws using (bool; if-T; if-F; eqS; eqS-refl; &&-T; &&-I; not-T; T≢F)
open import Anamorph.Prim.Names.NameMaps using (lookup-insert)
open import Anamorph.Flow.Webs

-- ---------------------------------------------------------------------------
-- Booleans

or-F : ∀ {a b : Bool} → (a || b) ≡ False → a ≡ False × b ≡ False
or-F {False} h = refl , h

&&-F₂ : ∀ (a : Bool) → (a && False) ≡ False
&&-F₂ True  = refl
&&-F₂ False = refl

&&-F₁ : ∀ {a : Bool} (b : Bool) → a ≡ False → (a && b) ≡ False
&&-F₁ b refl = refl

not-F : ∀ {a : Bool} → a ≡ True → not a ≡ False
not-F refl = refl

eqS-F : ∀ (x y : String) → (x == y) ≡ False → x ≡ y → ⊥
eqS-F x .x h refl = T≢F (eqS-refl x) h

eqS-sym-by : ∀ (x y : String) → (x == y) ≡ False → (y == x) ≡ True ⊎ (y == x) ≡ False → (y == x) ≡ False
eqS-sym-by x y h (inj₁ t) = magic (eqS-F x y h (sym (eqS y x t)))
eqS-sym-by x y h (inj₂ f) = f

eqS-sym-F : ∀ (x y : String) → (x == y) ≡ False → (y == x) ≡ False
eqS-sym-F x y h = eqS-sym-by x y h (bool (y == x))

-- ---------------------------------------------------------------------------
-- Lookups

fo-same : ∀ (i : String) (v : Fact) (m : Facts) → factOf (insertNM i v m) i ≡ v
fo-same i v m = cong (fromMaybe (Full i)) (trans (lookup-insert i i v m) (if-T (eqS-refl i)))

fo-other : ∀ (k i : String) (v : Fact) (m : Facts) → (k == i) ≡ False → factOf (insertNM i v m) k ≡ factOf m k
fo-other k i v m h = cong (fromMaybe (Full k)) (trans (lookup-insert k i v m) (if-F h))

fo-eq : ∀ (k i : String) (v : Fact) (m : Facts) → (k == i) ≡ True → factOf (insertNM i v m) k ≡ v
fo-eq k i v m h = cong (fromMaybe (Full k)) (trans (lookup-insert k i v m) (if-T h))

-- A name that is no key holds its own value.
nokey-by : ∀ (k j : String) (w : Fact) (m : Facts) → (k == j) ≡ False
         → factOf ((j , w) ∷ m) k ≡ factOf m k
nokey-by k j w m h = cong (fromMaybe (Full k)) (if-F h)

nokey : ∀ (k : String) (m : Facts) → elem k (keysNM m) ≡ False → factOf m k ≡ Full k
nokey k []             h = refl
nokey k ((j , w) ∷ m) h = trans (nokey-by k j w m (fst (or-F h))) (nokey k m (snd (or-F h)))

nm-by : ∀ (k : String) (m : Facts) (r : Maybe Fact) → lookupNM k m ≡ r → isJust r ≡ False → factOf m k ≡ Full k
nm-by k m Nothing  e h = cong (fromMaybe (Full k)) e
nm-by k m (Just _) e ()

nomem : ∀ (k : String) (m : Facts) → memberNM k m ≡ False → factOf m k ≡ Full k
nomem k m h = nm-by k m (lookupNM k m) refl h


nokeyL-by : ∀ (k j : String) (w : Fact) (m : Facts) → (k == j) ≡ False → lookupNM k ((j , w) ∷ m) ≡ lookupNM k m
nokeyL-by k j w m h = if-F h

nokeyL : ∀ (k : String) (m : Facts) → elem k (keysNM m) ≡ False → lookupNM k m ≡ Nothing
nokeyL k []             h = refl
nokeyL k ((j , w) ∷ m) h = trans (nokeyL-by k j w m (fst (or-F h))) (nokeyL k m (snd (or-F h)))

nokeyM : ∀ (k : String) (m : Facts) → elem k (keysNM m) ≡ False → memberNM k m ≡ False
nokeyM k m h = cong isJust (nokeyL k m h)

-- ---------------------------------------------------------------------------
-- A pass over keys, each that passes P made Gone

gk : (String → Bool) → List String → Facts → Facts
gk P []      acc = acc
gk P (j ∷ l) acc = if P j then insertNM j Gone (gk P l acc) else gk P l acc

GK : (String → Bool) → List String → Facts → String → Facts → Set
GK P l acc k m′ = factOf m′ k ≡ Gone ⊎ (factOf m′ k ≡ factOf acc k × (elem k l ≡ False ⊎ P k ≡ False))

gk-T : ∀ (P : String → Bool) (j : String) (l : List String) (acc : Facts) (k : String) → P j ≡ True
     → (k == j) ≡ True ⊎ (k == j) ≡ False → GK P l acc k (gk P l acc) → GK P (j ∷ l) acc k (gk P (j ∷ l) acc)
gk-T P j l acc k c (inj₁ e) ih = inj₁ (trans (cong (λ z → factOf z k) (if-T c)) (fo-eq k j Gone (gk P l acc) e))
gk-T P j l acc k c (inj₂ e) (inj₁ g) =
  inj₁ (trans (cong (λ z → factOf z k) (if-T c)) (trans (fo-other k j Gone (gk P l acc) e) g))
gk-T P j l acc k c (inj₂ e) (inj₂ (q , inj₁ ni)) =
  inj₂ (trans (cong (λ z → factOf z k) (if-T c)) (trans (fo-other k j Gone (gk P l acc) e) q) , inj₁ (cong₂ _||_ e ni))
gk-T P j l acc k c (inj₂ e) (inj₂ (q , inj₂ pf)) =
  inj₂ (trans (cong (λ z → factOf z k) (if-T c)) (trans (fo-other k j Gone (gk P l acc) e) q) , inj₂ pf)

gk-F : ∀ (P : String → Bool) (j : String) (l : List String) (acc : Facts) (k : String) → P j ≡ False
     → (k == j) ≡ True ⊎ (k == j) ≡ False → GK P l acc k (gk P l acc) → GK P (j ∷ l) acc k (gk P (j ∷ l) acc)
gk-F P j l acc k c e (inj₁ g) = inj₁ (trans (cong (λ z → factOf z k) (if-F c)) g)
gk-F P j l acc k c e (inj₂ (q , inj₂ pf)) = inj₂ (trans (cong (λ z → factOf z k) (if-F c)) q , inj₂ pf)
gk-F P j l acc k c (inj₁ e) (inj₂ (q , inj₁ ni)) =
  inj₂ (trans (cong (λ z → factOf z k) (if-F c)) q , inj₂ (subst (λ z → P z ≡ False) (sym (eqS k j e)) c))
gk-F P j l acc k c (inj₂ e) (inj₂ (q , inj₁ ni)) =
  inj₂ (trans (cong (λ z → factOf z k) (if-F c)) q , inj₁ (cong₂ _||_ e ni))

gk-by : ∀ (P : String → Bool) (j : String) (l : List String) (acc : Facts) (k : String) → P j ≡ True ⊎ P j ≡ False
      → GK P l acc k (gk P l acc) → GK P (j ∷ l) acc k (gk P (j ∷ l) acc)
gk-by P j l acc k (inj₁ c) ih = gk-T P j l acc k c (bool (k == j)) ih
gk-by P j l acc k (inj₂ c) ih = gk-F P j l acc k c (bool (k == j)) ih

gk-fact : ∀ (P : String → Bool) (l : List String) (acc : Facts) (k : String) → GK P l acc k (gk P l acc)
gk-fact P []      acc k = inj₂ (refl , inj₁ refl)
gk-fact P (j ∷ l) acc k = gk-by P j l acc k (bool (P j)) (gk-fact P l acc k)

-- killKeys and clobKeys are such passes.
kill-gk : ∀ (x n : String) (m : Facts) (l : List String) (acc : Facts)
        → killKeys x n m l acc ≡ gk (λ k → not (k == x) && targets n (factOf m k)) l acc
kill-gk x n m []      acc = refl
kill-gk x n m (j ∷ l) acc =
  cong (λ z → if not (j == x) && targets n (factOf m j) then insertNM j Gone z else z) (kill-gk x n m l acc)

clob-gk : ∀ (ks : List String) (m : Facts) (l : List String) (acc : Facts)
        → clobKeys ks m l acc ≡ gk (λ k → not (elem k ks) && anyTargets ks (factOf m k)) l acc
clob-gk ks m []      acc = refl
clob-gk ks m (j ∷ l) acc =
  cong (λ z → if not (elem j ks) && anyTargets ks (factOf m j) then insertNM j Gone z else z) (clob-gk ks m l acc)

-- ---------------------------------------------------------------------------
-- A write of the output's name n, for the input's x

-- Of each other name: gone, or as it was and not resting on n.
KA : String → String → Facts → String → Facts → Set
KA x n m k m′ = factOf m′ k ≡ Gone ⊎ (factOf m′ k ≡ factOf m k × (not (k == x) && targets n (factOf m k)) ≡ False)

ka-xn-by : ∀ (x n : String) (m : Facts) → (x == n || memberNM n m) ≡ True → memberNM n m ≡ False → (x == n) ≡ True ⊎ (x == n) ≡ False
         → (not (n == x) && targets n (factOf m n)) ≡ False
ka-xn-by x n m e mf (inj₁ xn) = &&-F₁ (targets n (factOf m n)) (cong not (trans (cong (λ z → n == z) (eqS x n xn)) (eqS-refl n)))
ka-xn-by x n m e mf (inj₂ xn) = magic (T≢F (trans (sym (cong₂ _||_ xn mf)) e) refl)

ka-xn : ∀ (x n : String) (m : Facts) (k : String) → (x == n || memberNM n m) ≡ True → memberNM k m ≡ False → k ≡ n
      → (not (k == x) && targets n (factOf m k)) ≡ False
ka-xn x n m .n e mf refl = ka-xn-by x n m e mf (bool (x == n))

ka-nk-T : ∀ (x n : String) (m : Facts) (k : String) → (x == n || memberNM n m) ≡ True → elem k (keysNM m) ≡ False
        → (k == n) ≡ True ⊎ (k == n) ≡ False → (not (k == x) && targets n (factOf m k)) ≡ False
ka-nk-T x n m k e ni (inj₂ kn) =
  trans (cong (λ f → not (k == x) && targets n f) (nokey k m ni)) (trans (cong (λ z → not (k == x) && z) kn) (&&-F₂ (not (k == x))))
ka-nk-T x n m k e ni (inj₁ kn) = ka-xn x n m k e (nokeyM k m ni) (eqS k n kn)

ka-T : ∀ (x n : String) (m : Facts) (k : String) → (x == n || memberNM n m) ≡ True
     → GK (λ j → not (j == x) && targets n (factOf m j)) (keysNM m) m k (gk (λ j → not (j == x) && targets n (factOf m j)) (keysNM m) m)
     → KA x n m k (gk (λ j → not (j == x) && targets n (factOf m j)) (keysNM m) m)
ka-T x n m k e (inj₁ g) = inj₁ g
ka-T x n m k e (inj₂ (q , inj₂ c)) = inj₂ (q , c)
ka-T x n m k e (inj₂ (q , inj₁ ni)) = inj₂ (q , ka-nk-T x n m k e ni (bool (k == n)))

ka-F-by : ∀ (x n : String) (m : Facts) (k : String) → (k == n) ≡ True ⊎ (k == n) ≡ False
        → GK (λ j → not (j == x) && targets n (factOf m j)) (keysNM m) (insertNM n Gone m) k
             (gk (λ j → not (j == x) && targets n (factOf m j)) (keysNM m) (insertNM n Gone m))
        → KA x n m k (gk (λ j → not (j == x) && targets n (factOf m j)) (keysNM m) (insertNM n Gone m))
ka-F-by x n m k _ (inj₁ g) = inj₁ g
ka-F-by x n m k (inj₁ kn) (inj₂ (q , _)) = inj₁ (trans q (fo-eq k n Gone m kn))
ka-F-by x n m k (inj₂ kn) (inj₂ (q , inj₂ c)) = inj₂ (trans q (fo-other k n Gone m kn) , c)
ka-F-by x n m k (inj₂ kn) (inj₂ (q , inj₁ ni)) =
  inj₂ (trans q (fo-other k n Gone m kn) ,
        trans (cong (λ f → not (k == x) && targets n f) (nokey k m ni)) (trans (cong (λ z → not (k == x) && z) kn) (&&-F₂ (not (k == x)))))

ka-by : ∀ (x n : String) (m : Facts) (k : String) (b : Bool) → (x == n || memberNM n m) ≡ b
      → KA x n m k (killKeys x n m (keysNM m) (if b then m else insertNM n Gone m))
ka-by x n m k True e =
  subst (KA x n m k) (sym (kill-gk x n m (keysNM m) m)) (ka-T x n m k e (gk-fact _ (keysNM m) m k))
ka-by x n m k False e =
  subst (KA x n m k) (sym (kill-gk x n m (keysNM m) (insertNM n Gone m)))
        (ka-F-by x n m k (bool (k == n)) (gk-fact _ (keysNM m) (insertNM n Gone m) k))

kill-fact : ∀ (x n : String) (m : Facts) (k : String) → KA x n m k (killAt x n m)
kill-fact x n m k = ka-by x n m k (x == n || memberNM n m) refl

-- After the definition of x, held by n at width w.
AS : String → String → W → Facts → String → Set
AS x n w m k =
  ((k == x) ≡ True × factOf (assignF x n w m) k ≡ Part n w)
  ⊎ ((k == x) ≡ False × (factOf (assignF x n w m) k ≡ Gone ⊎ (factOf (assignF x n w m) k ≡ factOf m k × targets n (factOf m k) ≡ False)))

as-by : ∀ (x n : String) (w : Fact) (m : Facts) (k : String) → (k == x) ≡ False → KA x n m k (killAt x n m)
      → factOf (insertNM x w (killAt x n m)) k ≡ Gone ⊎ (factOf (insertNM x w (killAt x n m)) k ≡ factOf m k × targets n (factOf m k) ≡ False)
as-by x n w m k kx (inj₁ g) = inj₁ (trans (fo-other k x w (killAt x n m) kx) g)
as-by x n w m k kx (inj₂ (q , c)) =
  inj₂ (trans (fo-other k x w (killAt x n m) kx) q , trans (sym (cong (λ z → not z && targets n (factOf m k)) kx)) c)

as-cases : ∀ (x n : String) (w : W) (m : Facts) (k : String) → (k == x) ≡ True ⊎ (k == x) ≡ False → AS x n w m k
as-cases x n w m k (inj₁ e) = inj₁ (e , fo-eq k x (Part n w) (killAt x n m) e)
as-cases x n w m k (inj₂ e) = inj₂ (e , as-by x n (Part n w) m k e (kill-fact x n m k))

assign-fact : ∀ (x n : String) (w : W) (m : Facts) (k : String) → AS x n w m k
assign-fact x n w m k = as-cases x n w m k (bool (k == x))

-- ---------------------------------------------------------------------------
-- A call that changes the names ks

at-full : ∀ (ks : List String) (k : String) → anyTargets ks (Full k) ≡ elem k ks
at-full []       k = refl
at-full (j ∷ ks) k = cong (λ z → (k == j) || z) (at-full ks k)

SF : List String → Facts → String → Set
SF ks m k = (elem k ks ≡ True × factOf (setFull ks m) k ≡ Full k) ⊎ (elem k ks ≡ False × factOf (setFull ks m) k ≡ factOf m k)

sf-by : ∀ (j : String) (ks : List String) (m : Facts) (k : String) → (k == j) ≡ True ⊎ (k == j) ≡ False → SF ks m k → SF (j ∷ ks) m k
sf-by j ks m k (inj₁ e) ih = inj₁ (cong (λ z → z || elem k ks) e , trans (fo-eq k j (Full j) (setFull ks m) e) (cong Full (sym (eqS k j e))))
sf-by j ks m k (inj₂ e) (inj₁ (i , q)) = inj₁ (cong₂ _||_ e i , trans (fo-other k j (Full j) (setFull ks m) e) q)
sf-by j ks m k (inj₂ e) (inj₂ (i , q)) = inj₂ (cong₂ _||_ e i , trans (fo-other k j (Full j) (setFull ks m) e) q)

sf-fact : ∀ (ks : List String) (m : Facts) (k : String) → SF ks m k
sf-fact []       m k = inj₂ (refl , refl)
sf-fact (j ∷ ks) m k = sf-by j ks m k (bool (k == j)) (sf-fact ks m k)

CF : List String → Facts → String → Set
CF ks m k =
  (elem k ks ≡ True × factOf (clobFacts ks m) k ≡ Full k)
  ⊎ (elem k ks ≡ False × (factOf (clobFacts ks m) k ≡ Gone ⊎ (factOf (clobFacts ks m) k ≡ factOf m k × anyTargets ks (factOf m k) ≡ False)))

cf-out : ∀ (ks : List String) (m : Facts) (k : String) → elem k ks ≡ False
       → GK (λ j → not (elem j ks) && anyTargets ks (factOf m j)) (keysNM m) m k (gk (λ j → not (elem j ks) && anyTargets ks (factOf m j)) (keysNM m) m)
       → factOf (clobKeys ks m (keysNM m) m) k ≡ Gone ⊎ (factOf (clobKeys ks m (keysNM m) m) k ≡ factOf m k × anyTargets ks (factOf m k) ≡ False)
cf-out ks m k e (inj₁ g) = inj₁ (trans (cong (λ z → factOf z k) (clob-gk ks m (keysNM m) m)) g)
cf-out ks m k e (inj₂ (q , inj₂ c)) =
  inj₂ (trans (cong (λ z → factOf z k) (clob-gk ks m (keysNM m) m)) q , trans (sym (cong (λ z → not z && anyTargets ks (factOf m k)) e)) c)
cf-out ks m k e (inj₂ (q , inj₁ ni)) =
  inj₂ (trans (cong (λ z → factOf z k) (clob-gk ks m (keysNM m) m)) q ,
        trans (cong (anyTargets ks) (nokey k m ni)) (trans (at-full ks k) e))

tr-or : ∀ {A : Set} {a b g x : A} {Y : Set} → a ≡ b → (b ≡ g ⊎ (b ≡ x × Y)) → (a ≡ g ⊎ (a ≡ x × Y))
tr-or q (inj₁ e)       = inj₁ (trans q e)
tr-or q (inj₂ (e , y)) = inj₂ (trans q e , y)

cf-by : ∀ (ks : List String) (m : Facts) (k : String) → SF ks (clobKeys ks m (keysNM m) m) k → CF ks m k
cf-by ks m k (inj₁ (i , q)) = inj₁ (i , q)
cf-by ks m k (inj₂ (i , q)) = inj₂ (i , tr-or q (cf-out ks m k i (gk-fact _ (keysNM m) m k)))

clob-fact : ∀ (ks : List String) (m : Facts) (k : String) → CF ks m k
clob-fact ks m k = cf-by ks m k (sf-fact ks (clobKeys ks m (keysNM m) m) k)
