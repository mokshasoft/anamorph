{-# OPTIONS --safe #-}
-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- What `replace` does to an image: some parts are written (the function's
-- new code, or a jump and the code elsewhere), then the checksums are made
-- right. Which bytes change, and that every other is as it was.
--
-- That the new code does what the C means is the compiler's and the
-- linker's, and trusted.
module Anamorph.Image.Patch where

open import Anamorph.Image.Bytes using (Apart; Image; Outside; read; read-apart; read-write; write; write-outside)
open import Anamorph.Image.Checksum using (Checksum; Layout; Own; Right; at; fix; fixAll; kind; width)
open import Anamorph.Image.Checksum.Sound using (Ordered; fix-reads; fixAll-outside; fixAll-right)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)

record Part : Set where
  constructor part
  field
    start : ℕ
    code  : List ℕ

open Part public

patch : Image → List Part → Image
patch img []       = img
patch img (p ∷ ps) = patch (write img (start p) (code p)) ps

replaced : Layout → Image → List Part → List Checksum → Image
replaced l img ps cs = fixAll l (patch img ps) cs

-- ---------------------------------------------------------------------------

patch-outside : ∀ img ps i → All (λ p → Outside i (start p) (length (code p))) ps → patch img ps i ≡ img i
patch-outside img []       i []       = refl
patch-outside img (p ∷ ps) i (o ∷ os) =
  trans (patch-outside (write img (start p) (code p)) ps i os) (write-outside img (start p) (code p) i o)

patch-reads : ∀ img ps a n → All (λ p → Apart a n (start p) (length (code p))) ps → read (patch img ps) a n ≡ read img a n
patch-reads img []       a n []         = refl
patch-reads img (p ∷ ps) a n (ap ∷ aps) =
  trans (patch-reads (write img (start p) (code p)) ps a n aps) (read-apart img (start p) (code p) a n ap)

fixAll-reads : ∀ l img cs a n → All (λ c → Apart a n (at c) (width (kind c))) cs → read (fixAll l img cs) a n ≡ read img a n
fixAll-reads l img []       a n []         = refl
fixAll-reads l img (c ∷ cs) a n (ap ∷ aps) =
  trans (fixAll-reads l (fix l img c) cs a n aps) (fix-reads l img c a n ap)

-- No two parts share a byte.
Separate : List Part → Set
Separate = AllPairs (λ p q → Apart (start p) (length (code p)) (start q) (length (code q)))

patch-has : ∀ img ps → Separate ps → All (λ p → read (patch img ps) (start p) (length (code p)) ≡ code p) ps
patch-has img []       []       = []
patch-has img (p ∷ ps) (s ∷ ss) =
  trans (patch-reads (write img (start p) (code p)) ps (start p) (length (code p)) s)
        (read-write img (start p) (code p))
  ∷ patch-has (write img (start p) (code p)) ps ss

-- ---------------------------------------------------------------------------
-- The patched image

-- Each byte in no part and in no checksum's place is the image's.
replaced-outside : ∀ l img ps cs i
  → All (λ p → Outside i (start p) (length (code p))) ps
  → All (λ c → Outside i (at c) (width (kind c))) cs
  → replaced l img ps cs i ≡ img i
replaced-outside l img ps cs i ops ocs =
  trans (fixAll-outside l (patch img ps) cs i ocs) (patch-outside img ps i ops)

-- Each part is there as it was built, if no checksum is kept in one.
replaced-has : ∀ l img ps cs → Separate ps
  → All (λ p → All (λ c → Apart (start p) (length (code p)) (at c) (width (kind c))) cs) ps
  → All (λ p → read (replaced l img ps cs) (start p) (length (code p)) ≡ code p) ps
replaced-has l img ps cs sep = go ps (patch-has img ps sep)
  where
    go : ∀ qs → All (λ p → read (patch img ps) (start p) (length (code p)) ≡ code p) qs
       → All (λ p → All (λ c → Apart (start p) (length (code p)) (at c) (width (kind c))) cs) qs
       → All (λ p → read (replaced l img ps cs) (start p) (length (code p)) ≡ code p) qs
    go []       []       []         = []
    go (q ∷ qs) (h ∷ hs) (ap ∷ aps) =
      trans (fixAll-reads l (patch img ps) cs (start q) (length (code q)) ap) h ∷ go qs hs aps

-- And every checksum is right.
replaced-right : ∀ l img ps cs → All Own cs → Ordered cs → All (Right l (replaced l img ps cs)) cs
replaced-right l img ps cs = fixAll-right l (patch img ps) cs
