-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Sep, which agda2hs compiles.)
--
-- The holders after each change separating makes to them (plan 0.16,
-- section 3).
module Anamorph.Flow.Sep.Held where

open import Haskell.Prelude hiding (Eq)
open import Haskell.Law.Eq.Def using (equality)
open import Haskell.Prim using (magic)
open import Haskell.Data.Maybe using (fromMaybe)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import           Data.Sum.Base
open import Data.Product.Base using () renaming (_×_ to _×ˢ_; _,_ to _,ˢ_; proj₁ to p₁; proj₂ to p₂)
open import Relation.Binary.PropositionalEquality using (sym; cong; cong₂; trans; subst)

open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws using (bool; if-T; if-F; eqS; eqS-refl; T≢F)
open import Anamorph.Prim.Names.NameMaps using (lookup-insert)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)
open import Anamorph.Flow.Sep

-- ---------------------------------------------------------------------------
-- One name

held-ins-same : ∀ i x h → heldAt (insertNM i x h) i ≡ x
held-ins-same i x h = cong (fromMaybe InBoth) (trans (lookup-insert i i x h) (if-T (eqS-refl i)))

held-ins-other : ∀ k i x h → (k == i) ≡ False → heldAt (insertNM i x h) k ≡ heldAt h k
held-ins-other k i x h e = cong (fromMaybe InBoth) (trans (lookup-insert k i x h) (if-F e))

eqF-by : ∀ (a b : String) → (a == b) ≡ False → (c : Bool) → (b == a) ≡ c → (b == a) ≡ False
eqF-by a b f False e = e
eqF-by a b f True  e = magic (T≢F (subst (λ z → (a == z) ≡ True) (sym (eqS b a e)) (eqS-refl a)) f)

eqF-sym : ∀ (a b : String) → (a == b) ≡ False → (b == a) ≡ False
eqF-sym a b f = eqF-by a b f (b == a) refl

del-cons : ∀ k i (j : String) (w : Holder) (m : Held) (b c : Bool) → (j == i) ≡ b → (k == j) ≡ c
         → (k == i) ≡ False → lookupNM k (filter (λ kv → not (fst kv == i)) m) ≡ lookupNM k m
         → lookupNM k (if not b then (j , w) ∷ filter (λ kv → not (fst kv == i)) m else filter (λ kv → not (fst kv == i)) m)
           ≡ (if c then Just w else lookupNM k m)
del-cons k i j w m False True  e f n ih = if-T f
del-cons k i j w m False False e f n ih = trans (if-F f) ih
del-cons k i j w m True  True  e f n ih = magic (T≢F (subst (λ z → (z == i) ≡ True) (sym (eqS k j f)) e) n)
del-cons k i j w m True  False e f n ih = ih

look-del-other : ∀ k i (m : Held) → (k == i) ≡ False → lookupNM k (deleteNM i m) ≡ lookupNM k m
look-del-other k i []             n = refl
look-del-other k i ((j , w) ∷ m) n =
  del-cons k i j w m (j == i) (k == j) refl refl n (look-del-other k i m n)

del-same : ∀ i (j : String) (w : Holder) (m : Held) (b : Bool) → (j == i) ≡ b
         → lookupNM i (filter (λ kv → not (fst kv == i)) m) ≡ Nothing
         → lookupNM i (if not b then (j , w) ∷ filter (λ kv → not (fst kv == i)) m else filter (λ kv → not (fst kv == i)) m) ≡ Nothing
del-same i j w m False e ih = trans (if-F (eqF-sym j i e)) ih
del-same i j w m True  e ih = ih

look-del-same : ∀ i (m : Held) → lookupNM i (deleteNM i m) ≡ Nothing
look-del-same i []             = refl
look-del-same i ((j , w) ∷ m) = del-same i j w m (j == i) refl (look-del-same i m)

held-del-same : ∀ i h → heldAt (deleteNM i h) i ≡ InBoth
held-del-same i h = cong (fromMaybe InBoth) (look-del-same i h)

held-del-other : ∀ k i h → (k == i) ≡ False → heldAt (deleteNM i h) k ≡ heldAt h k
held-del-other k i h e = cong (fromMaybe InBoth) (look-del-other k i h e)

-- ---------------------------------------------------------------------------
-- Many names

set-cons : ∀ x p ps h n (b : Bool) → (n == p) ≡ b
         → (heldAt (setAll x ps h) n ≡ x ×ˢ In n ps) ⊎ heldAt (setAll x ps h) n ≡ heldAt h n
         → (heldAt (insertNM p x (setAll x ps h)) n ≡ x ×ˢ In n (p ∷ ps)) ⊎ heldAt (insertNM p x (setAll x ps h)) n ≡ heldAt h n
set-cons x p ps h n True  e ih =
  inj₁ (subst (λ z → heldAt (insertNM p x (setAll x ps h)) z ≡ x ×ˢ In z (p ∷ ps)) (sym (eqS n p e)) (held-ins-same p x (setAll x ps h) ,ˢ in-here))
set-cons x p ps h n False e ih =
  Data.Sum.Base.map (λ q → trans (held-ins-other n p x (setAll x ps h) e) (p₁ q) ,ˢ in-there (p₂ q)) (trans (held-ins-other n p x (setAll x ps h) e)) ih

-- A name set is what it was set to, or as it was.
set-or : ∀ x ps h n → (heldAt (setAll x ps h) n ≡ x ×ˢ In n ps) ⊎ heldAt (setAll x ps h) n ≡ heldAt h n
set-or x []       h n = inj₂ refl
set-or x (p ∷ ps) h n = set-cons x p ps h n (n == p) refl (set-or x ps h n)

mutual
  set-in : ∀ x ps h n → In n ps → heldAt (setAll x ps h) n ≡ x
  set-in x (p ∷ ps) h n t = set-in-by x p ps h n (n == p) refl t

  set-in-by : ∀ x p ps h n (b : Bool) → (n == p) ≡ b → In n (p ∷ ps) → heldAt (insertNM p x (setAll x ps h)) n ≡ x
  set-in-by x p ps h n True  e t            = subst (λ z → heldAt (insertNM p x (setAll x ps h)) z ≡ x) (sym (eqS n p e)) (held-ins-same p x (setAll x ps h))
  set-in-by x p ps h n False e in-here      = magic (T≢F (eqS-refl n) e)
  set-in-by x p ps h n False e (in-there t) = trans (held-ins-other n p x (setAll x ps h) e) (set-in x ps h n t)

set-np-by : ∀ ps h n → isPart (heldAt h n) ≡ False
          → (heldAt (setAll InWhole ps h) n ≡ InWhole ×ˢ In n ps) ⊎ heldAt (setAll InWhole ps h) n ≡ heldAt h n
          → isPart (heldAt (setAll InWhole ps h) n) ≡ False
set-np-by ps h n np (inj₁ q) = cong isPart (p₁ q)
set-np-by ps h n np (inj₂ q) = trans (cong isPart q) np

-- Setting wholes leaves no part newer than it was.
set-np : ∀ ps h n → isPart (heldAt h n) ≡ False → isPart (heldAt (setAll InWhole ps h) n) ≡ False
set-np ps h n np = set-np-by ps h n np (set-or InWhole ps h n)
