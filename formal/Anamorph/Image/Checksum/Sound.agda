{-# OPTIONS --safe #-}
-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- Checksums made right one after the other are all right at the end, if
-- none is written in what an earlier one sums or keeps.
--
-- The order is a premise, and not for the proof's sake: a checksum of a
-- part, kept inside the range of one of the whole, has to be made first.
-- `ordered` decides it, so that the code can refuse, or sort and be checked.
module Anamorph.Image.Checksum.Sound where

open import Anamorph.Image.Bytes using (Apart; Image; Outside; read; read-apart; read-write; write; write-outside)
open import Anamorph.Image.Checksum
open import Data.Bool.Base using (Bool; true; T; _∧_; _∨_)
open import Data.Bool.Properties using (T-∧; T-∨)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Nat.Base using (ℕ; _+_; _≤ᵇ_)
open import Data.Nat.Properties using (≤ᵇ⇒≤)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using () renaming (map to map⊎)
open import Function.Bundles using (Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

-- Making c′ right leaves c as it is: it is written in neither c's range
-- nor c's place.
Spares : Checksum → Checksum → Set
Spares c c′ = Apart (from c) (size c) (at c′) (width (kind c′))
            × Apart (at c) (width (kind c)) (at c′) (width (kind c′))

-- Each spares those before it.
Ordered : List Checksum → Set
Ordered = AllPairs Spares

-- ---------------------------------------------------------------------------
-- One

fix-right : ∀ l img c → Own c → Right l (fix l img c) c
fix-right l img c own =
  trans (subst (λ n → read (fix l img c) (at c) n ≡ new) (length-kept l (kind c) range) (read-write img (at c) new))
        (cong (kept l (kind c)) (sym (read-apart img (at c) new (from c) (size c) own′)))
  where
    range new : List ℕ
    range = read img (from c) (size c)
    new   = kept l (kind c) range
    own′ : Apart (from c) (size c) (at c) (length new)
    own′ = subst (Apart (from c) (size c) (at c)) (sym (length-kept l (kind c) range)) own

fix-reads : ∀ l img c′ a n → Apart a n (at c′) (width (kind c′)) → read (fix l img c′) a n ≡ read img a n
fix-reads l img c′ a n ap =
  read-apart img (at c′) _ a n (subst (Apart a n (at c′)) (sym (length-kept l (kind c′) _)) ap)

fix-spares : ∀ l img c c′ → Spares c c′ → Right l img c → Right l (fix l img c′) c
fix-spares l img c c′ (inRange , inPlace) right =
  trans (fix-reads l img c′ (at c) (width (kind c)) inPlace)
        (trans right (cong (kept l (kind c)) (sym (fix-reads l img c′ (from c) (size c) inRange))))

-- ---------------------------------------------------------------------------
-- All

fixAll-keeps : ∀ l img c cs → All (Spares c) cs → Right l img c → Right l (fixAll l img cs) c
fixAll-keeps l img c []        []       right = right
fixAll-keeps l img c (c′ ∷ cs) (s ∷ ss) right =
  fixAll-keeps l (fix l img c′) c cs ss (fix-spares l img c c′ s right)

fixAll-right : ∀ l img cs → All Own cs → Ordered cs → All (Right l (fixAll l img cs)) cs
fixAll-right l img []       []         []         = []
fixAll-right l img (c ∷ cs) (own ∷ os) (sp ∷ sps) =
  fixAll-keeps l (fix l img c) c cs sp (fix-right l img c own) ∷ fixAll-right l (fix l img c) cs os sps

-- No other byte is changed.
fixAll-outside : ∀ l img cs i → All (λ c → Outside i (at c) (width (kind c))) cs → fixAll l img cs i ≡ img i
fixAll-outside l img []       i []       = refl
fixAll-outside l img (c ∷ cs) i (o ∷ os) =
  trans (fixAll-outside l (fix l img c) cs i os)
        (write-outside img (at c) _ i (subst (Outside i (at c)) (sym (length-kept l (kind c) _)) o))

-- ---------------------------------------------------------------------------
-- The premises, decided

apart : ℕ → ℕ → ℕ → ℕ → Bool
apart a n b m = (a + n ≤ᵇ b) ∨ (b + m ≤ᵇ a)

own : Checksum → Bool
own c = apart (from c) (size c) (at c) (width (kind c))

spares : Checksum → Checksum → Bool
spares c c′ = apart (from c) (size c) (at c′) (width (kind c′))
            ∧ apart (at c) (width (kind c)) (at c′) (width (kind c′))

every : ∀ {A : Set} → (A → Bool) → List A → Bool
every p []       = true
every p (x ∷ xs) = p x ∧ every p xs

ordered : List Checksum → Bool
ordered []       = true
ordered (c ∷ cs) = every (spares c) cs ∧ ordered cs

both : ∀ {x y} → T (x ∧ y) → T x × T y
both = Equivalence.to T-∧

apart-sound : ∀ a n b m → T (apart a n b m) → Apart a n b m
apart-sound a n b m t = map⊎ (≤ᵇ⇒≤ (a + n) b) (≤ᵇ⇒≤ (b + m) a) (Equivalence.to T-∨ t)

every-sound : ∀ {A : Set} {P : A → Set} (p : A → Bool) → (∀ x → T (p x) → P x) → ∀ xs → T (every p xs) → All P xs
every-sound p f []       _ = []
every-sound p f (x ∷ xs) t = f x (proj₁ (both t)) ∷ every-sound p f xs (proj₂ (both t))

own-sound : ∀ c → T (own c) → Own c
own-sound c = apart-sound (from c) (size c) (at c) (width (kind c))

spares-sound : ∀ c c′ → T (spares c c′) → Spares c c′
spares-sound c c′ t =
    apart-sound (from c) (size c) (at c′) (width (kind c′)) (proj₁ (both t))
  , apart-sound (at c) (width (kind c)) (at c′) (width (kind c′)) (proj₂ (both t))

ordered-sound : ∀ cs → T (ordered cs) → Ordered cs
ordered-sound []       _ = []
ordered-sound (c ∷ cs) t =
  every-sound (spares c) (spares-sound c) cs (proj₁ (both t)) ∷ ordered-sound cs (proj₂ (both t))

checked-right : ∀ l img cs → T (every own cs) → T (ordered cs) → All (Right l (fixAll l img cs)) cs
checked-right l img cs o s = fixAll-right l img cs (every-sound own own-sound cs o) (ordered-sound cs s)
