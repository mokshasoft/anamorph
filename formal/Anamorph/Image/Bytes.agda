{-# OPTIONS --safe #-}
-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- The bytes of an image file, and writing some of them.
--
-- An image is a byte for each place in the file; what is past its end is
-- never read here, which the code checks. What a write leaves as it was is
-- what the theorems on `replace` are made of.
module Anamorph.Image.Bytes where

open import Data.Bool.Base using (Bool; true; false; T; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; _≡ᵇ_; s≤s; z≤n)
open import Data.Nat.Properties
  using (≡ᵇ⇒≡; ≡⇒≡ᵇ; +-suc; <⇒≤; ≤-refl; ≤-trans; ≤-reflexive; <⇒≢; m<n⇒m<1+n; m≤m+n; n<1+n; <-≤-trans; m<m+n)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong₂; subst)
open import Relation.Nullary.Negation.Core using (¬_)

Image : Set
Image = ℕ → ℕ

set : Image → ℕ → ℕ → Image
set img a b i = if i ≡ᵇ a then b else img i

-- The bytes bs from a on.
write : Image → ℕ → List ℕ → Image
write img a []       = img
write img a (b ∷ bs) = write (set img a b) (suc a) bs

-- The n bytes from a on.
read : Image → ℕ → ℕ → List ℕ
read img a zero    = []
read img a (suc n) = img a ∷ read img (suc a) n

-- Two ranges, of n bytes from a and of m from b, that share none.
Apart : ℕ → ℕ → ℕ → ℕ → Set
Apart a n b m = (a + n ≤ b) ⊎ (b + m ≤ a)

-- A place in no byte of a range.
Outside : ℕ → ℕ → ℕ → Set
Outside i a n = (i < a) ⊎ (a + n ≤ i)

-- ---------------------------------------------------------------------------
-- One byte

if-true : ∀ {A : Set} (c : Bool) {x y : A} → T c → (if c then x else y) ≡ x
if-true true  _ = refl
if-true false ()

if-false : ∀ {A : Set} (c : Bool) {x y : A} → ¬ T c → (if c then x else y) ≡ y
if-false true  n = ⊥-elim (n tt)
if-false false _ = refl

set-same : ∀ img a b → set img a b a ≡ b
set-same img a b = if-true (a ≡ᵇ a) (≡⇒≡ᵇ a a refl)

set-other : ∀ img a b i → i ≢ a → set img a b i ≡ img i
set-other img a b i i≢a = if-false (i ≡ᵇ a) (i≢a ∘ ≡ᵇ⇒≡ i a)

-- ---------------------------------------------------------------------------
-- A write keeps what is outside it

write-below : ∀ img a bs i → i < a → write img a bs i ≡ img i
write-below img a []       i i<a = refl
write-below img a (b ∷ bs) i i<a =
  trans (write-below (set img a b) (suc a) bs i (m<n⇒m<1+n i<a))
        (set-other img a b i (<⇒≢ i<a))

write-above : ∀ img a bs i → a + length bs ≤ i → write img a bs i ≡ img i
write-above img a []       i le = refl
write-above img a (b ∷ bs) i le =
  trans (write-above (set img a b) (suc a) bs i le′)
        (set-other img a b i (<⇒≢ (≤-trans (m≤m+n (suc a) (length bs)) le′) ∘ sym))
  where
    le′ : suc a + length bs ≤ i
    le′ = ≤-trans (≤-reflexive (sym (+-suc a (length bs)))) le

write-outside : ∀ img a bs i → Outside i a (length bs) → write img a bs i ≡ img i
write-outside img a bs i (inj₁ lt) = write-below img a bs i lt
write-outside img a bs i (inj₂ le) = write-above img a bs i le

-- ---------------------------------------------------------------------------
-- What is read after a write

-- What was written, where it was.
read-write : ∀ img a bs → read (write img a bs) a (length bs) ≡ bs
read-write img a []       = refl
read-write img a (b ∷ bs) =
  cong₂ _∷_ (trans (write-below (set img a b) (suc a) bs a (n<1+n a)) (set-same img a b))
            (read-write (set img a b) (suc a) bs)

read-cong : ∀ f g a n → (∀ i → a ≤ i → i < a + n → f i ≡ g i) → read f a n ≡ read g a n
read-cong f g a zero    same = refl
read-cong f g a (suc n) same =
  cong₂ _∷_ (same a ≤-refl (m<m+n a (s≤s z≤n)))
            (read-cong f g (suc a) n λ i a<i i<  →
               same i (<⇒≤ a<i) (subst (i <_) (sym (+-suc a n)) i<))

-- What is read apart from it, as before.
read-apart : ∀ img b bs a n → Apart a n b (length bs) → read (write img b bs) a n ≡ read img a n
read-apart img b bs a n (inj₁ le) =
  read-cong _ _ a n λ i _ i< → write-below img b bs i (<-≤-trans i< le)
read-apart img b bs a n (inj₂ le) =
  read-cong _ _ a n λ i a≤i _ → write-above img b bs i (≤-trans le a≤i)
