-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads modules agda2hs compiles; formal/check.sh refuses
-- what --safe would.)
--
-- A function's A32 words, each with its number (a fourth of its address),
-- as the instructions of Anamorph.Isa.Arm.Machine. Of no configuration, and
-- no world of calls.
module Anamorph.Isa.Arm.Words where

open import Data.Empty using (⊥-elim)
open import Data.Integer.Base using (+_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base as ℕ using (ℕ; suc; _<_; _^_)
import Data.Nat.Properties as NP
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (⊤)
open import Haskell.Prelude using (Maybe; Just; Nothing)
import Haskell.Prim.Tuple as HT
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)

open import Anamorph.Isa.Arm.A32 using (decode)
open import Anamorph.Isa.Arm.A32.Sound using (decode-good)
open import Anamorph.Isa.Arm.Insn
open import Anamorph.Isa.Arm.Machine using (Word; word; num; Listed)
import Anamorph.Prim.Names.Maps as Ix

-- | Its words decoded, each with its number (a fourth of its address);
-- nothing if one is no instruction of those decoded.
decoded : List (ℕ × ℕ) → Maybe (List Word)
decoded []             = Just []
decoded ((n , x) ∷ xs) = one (decode (+ x)) (decoded xs)
  module Decoded where
  one : Maybe (Cond HT.× Insn) → Maybe (List Word) → Maybe (List Word)
  one (Just (c HT., i)) (Just ws) = Just (word n c i ∷ ws)
  one _                 _         = Nothing

-- | In the order of their addresses, from lo up and in the lower 2^32.
Rising : ℕ → List (ℕ × ℕ) → Set
Rising lo []             = ⊤
Rising lo ((n , _) ∷ xs) = lo ℕ.≤ n × n ℕ.* 4 ℕ.+ 8 < 2 ^ 32 × Rising (suc n) xs

private
  record From (lo : ℕ) (ws : List Word) : Set where
    field
      above : ∀ {w} → Ix.In w ws → lo ℕ.≤ num w
      list  : Listed ws
  open From

  from : ∀ {lo} xs {ws} → Rising lo xs → decoded xs ≡ Just ws → From lo ws
  from []             r                refl = record { above = λ () ; list = record { once = λ () ; low = λ () ; good = λ () } }
  from {lo} ((n , x) ∷ xs) (l , h , r) e = by (decode (+ x)) (decoded xs) refl refl e
    where
    by : ∀ d ds {ws} → decode (+ x) ≡ d → decoded xs ≡ ds → Decoded.one n x xs d ds ≡ Just ws → From lo ws
    by Nothing           _         _ _  ()
    by (Just _)          Nothing   _ _  ()
    by (Just (c HT., i)) (Just ws) d ds refl = record
      { above = λ { Ix.in-here → l ; (Ix.in-there j) → NP.≤-trans l (NP.≤-trans (NP.n≤1+n n) (above rest j)) }
      ; list  = record
        { once = once′
        ; low  = λ { Ix.in-here → h ; (Ix.in-there j) → Listed.low (list rest) j }
        ; good = λ { Ix.in-here → decode-good x d ; (Ix.in-there j) → Listed.good (list rest) j } } }
      where
      rest = from xs r ds
      once′ : ∀ {v w} → Ix.In v (word n c i ∷ ws) → Ix.In w (word n c i ∷ ws) → num v ≡ num w → v ≡ w
      once′ Ix.in-here      Ix.in-here      q = refl
      once′ Ix.in-here      (Ix.in-there k) q = ⊥-elim (NP.<-irrefl q (above rest k))
      once′ (Ix.in-there j) Ix.in-here      q = ⊥-elim (NP.<-irrefl (sym q) (above rest j))
      once′ (Ix.in-there j) (Ix.in-there k) q = Listed.once (list rest) j k q

-- | Words in order, decoded: one instruction at each address, and each one
-- the lifter is proved for.
listed-of : ∀ {lo} xs {ws} → Rising lo xs → decoded xs ≡ Just ws → Listed ws
listed-of xs r d = list (from xs r d)
