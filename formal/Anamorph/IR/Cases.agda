-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- A switch's cases (plan 0.16, section 3): where they send a value is one
-- of their targets, and with the targets mapped, they send it to its image.
module Anamorph.IR.Cases where

open import Haskell.Prelude hiding (Eq; _>>=_; map; _,_; _×_; _,_,_; _<_; reverse)
import Haskell.Prelude as HP
import Haskell.Prim.Tuple as HT
open import Haskell.Law.Eq.Def using (equality)
open import Haskell.Law.Eq.Instances using (iLawfulEqInteger)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (sym; cong; trans; subst)

open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names.Laws using (bool; if-T; if-F)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)

tf-absurd : ∀ {A : Set} → True ≡ False → A
tf-absurd ()

just-inj : ∀ {x y : Integer} → Just x ≡ Just y → x ≡ y
just-inj refl = refl

private
  in-++ˡ : ∀ (a : Integer) (xs ys : List Integer) → In a xs → In a (xs HP.++ ys)
  in-++ˡ a (x ∷ xs) ys in-here      = in-here
  in-++ˡ a (x ∷ xs) ys (in-there i) = in-there (in-++ˡ a xs ys i)

  in-++ʳ : ∀ (a : Integer) (xs ys : List Integer) → In a ys → In a (xs HP.++ ys)
  in-++ʳ a []       ys i = i
  in-++ʳ a (x ∷ xs) ys i = in-there (in-++ʳ a xs ys i)

  filter-by : ∀ (p : Integer → Bool) (a y : Integer) (ys : List Integer) → p a ≡ True → In a (y ∷ ys)
            → (In a ys → In a (filter p ys)) → (b : Bool) → p y ≡ b → In a (filter p (y ∷ ys))
  filter-by p a y ys pa in-here      ih True  e = subst (λ z → In a (if z then y ∷ filter p ys else filter p ys)) (sym e) in-here
  filter-by p a y ys pa (in-there i) ih True  e = subst (λ z → In a (if z then y ∷ filter p ys else filter p ys)) (sym e) (in-there (ih i))
  filter-by p a y ys pa in-here      ih False e = tf-absurd (trans (sym pa) e)
  filter-by p a y ys pa (in-there i) ih False e = subst (λ z → In a (if z then y ∷ filter p ys else filter p ys)) (sym e) (ih i)

  filter-in : ∀ (p : Integer → Bool) (a : Integer) (ys : List Integer) → p a ≡ True → In a ys → In a (filter p ys)
  filter-in p a (y ∷ ys) pa i = filter-by p a y ys pa i (filter-in p a ys pa) (p y) refl

  uniq-by : ∀ (a x : Integer) (xs : List Integer) → In a (targetsOnce xs) → (b : Bool) → (a == x) ≡ b → In a (targetsOnce (x ∷ xs))
  uniq-by a x xs i True  e = subst (λ z → In z (targetsOnce (x ∷ xs))) (sym (equality a x e)) in-here
  uniq-by a x xs i False e = in-there (filter-in (λ y → not (y == x)) a (targetsOnce xs) (cong not e) i)

uniq-in : ∀ (a : Integer) (xs : List Integer) → In a xs → In a (targetsOnce xs)
uniq-in a (x ∷ xs) in-here      = in-here
uniq-in a (x ∷ xs) (in-there i) = uniq-by a x xs (uniq-in a xs i) (a == x) refl

-- Where the cases send a value is one of their targets.
arm-by : ∀ (k a t : Integer) (ks : List Integer) (arms : List (List Integer HT.× Integer))
       → (armFor arms k ≡ Just a → In a (HP.map snd arms))
       → (b : Bool) → elem k ks ≡ b → armFor ((ks HT., t) ∷ arms) k ≡ Just a → In a (HP.map snd ((ks HT., t) ∷ arms))
arm-by k a t ks arms ih True  e h = subst (λ z → In z (t ∷ HP.map snd arms)) (just-inj (trans (sym (if-T e)) h)) in-here
arm-by k a t ks arms ih False e h = in-there (ih (trans (sym (if-F e)) h))

arm-in : ∀ (arms : List (List Integer HT.× Integer)) (k a : Integer) → armFor arms k ≡ Just a → In a (HP.map snd arms)
arm-in ((ks HT., t) ∷ arms) k a h = arm-by k a t ks arms (arm-in arms k a) (elem k ks) refl h

else-in : ∀ (o : Maybe Integer) (a : Integer) → o ≡ Just a → In a (maybeL o)
else-in (Just t) .t refl = in-here

or-in : ∀ (arms : List (List Integer HT.× Integer)) (o : Maybe Integer) (k a : Integer) (m : Maybe Integer) → armFor arms k ≡ m
      → orElse m o ≡ Just a → In a (HP.map snd arms HP.++ maybeL o)
or-in arms o k a (Just t) e refl = in-++ˡ a (HP.map snd arms) (maybeL o) (arm-in arms k a e)
or-in arms o k a Nothing  e h    = in-++ʳ a (HP.map snd arms) (maybeL o) (else-in o a h)

case-in : ∀ (cs : Cases) (k a : Integer) → caseFor cs k ≡ Just a → In a (caseTargets cs)
case-in (MkCases arms o) k a h = uniq-in a (HP.map snd arms HP.++ maybeL o) (or-in arms o k a (armFor arms k) refl h)

-- With the targets mapped.
arm-map-by : ∀ (h : Integer → Integer) (k t : Integer) (ks : List Integer) (arms : List (List Integer HT.× Integer))
           → (b : Bool) → elem k ks ≡ b
           → armFor (HP.map (λ x → (fst x HT., h (snd x))) ((ks HT., t) ∷ arms)) k
             ≡ (if b then Just (h t) else armFor (HP.map (λ x → (fst x HT., h (snd x))) arms) k)
arm-map-by h k t ks arms True  e = if-T e
arm-map-by h k t ks arms False e = if-F e

mutual
  arm-map : ∀ (h : Integer → Integer) (arms : List (List Integer HT.× Integer)) (k : Integer)
          → armFor (HP.map (λ x → (fst x HT., h (snd x))) arms) k ≡ fmap h (armFor arms k)
  arm-map h []                   k = refl
  arm-map h ((ks HT., t) ∷ arms) k = arm-map-c h k t ks arms (elem k ks) refl

  arm-map-c : ∀ (h : Integer → Integer) (k t : Integer) (ks : List Integer) (arms : List (List Integer HT.× Integer)) (b : Bool) → elem k ks ≡ b
            → armFor (HP.map (λ x → (fst x HT., h (snd x))) ((ks HT., t) ∷ arms)) k ≡ fmap h (armFor ((ks HT., t) ∷ arms) k)
  arm-map-c h k t ks arms True  e = trans (if-T e) (cong (fmap h) (sym (if-T e)))
  arm-map-c h k t ks arms False e = trans (if-F e) (trans (arm-map h arms k) (cong (fmap h) (sym (if-F e))))

or-map : ∀ (h : Integer → Integer) (m o : Maybe Integer) → orElse (fmap h m) (fmap h o) ≡ fmap h (orElse m o)
or-map h (Just t) o = refl
or-map h Nothing  o = refl

case-map : ∀ (h : Integer → Integer) (cs : Cases) (k : Integer) → caseFor (mapCases h cs) k ≡ fmap h (caseFor cs k)
case-map h (MkCases arms o) k = trans (cong (λ m → orElse m (fmap h o)) (arm-map h arms k)) (or-map h (armFor arms k) o)
