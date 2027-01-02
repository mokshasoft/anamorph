-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# OPTIONS --safe #-}
--
-- Memory as the manuals have it: a cell of c bits at each address (8, but
-- 16 on the C28x), and a number of n cells at an address, its lowest part
-- in the first of them (little endian; of every machine here).
module Anamorph.Isa.Op.Memory where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _<_; _≤_; _≡ᵇ_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Anamorph.Word using (mod2; shiftRℕ)
open import Anamorph.Word.Laws using (mod2-<)

Mem : Set
Mem = ℕ → ℕ

-- One cell set.
set : ℕ → ℕ → Mem → Mem
set a b m x = if x ≡ᵇ a then b else m x

-- The number in the n cells from a, and the n cells from a set to v's.
readLE : ℕ → ℕ → Mem → ℕ → ℕ
readLE c zero    m a = 0
readLE c (suc n) m a = m a + 2 ^ c * readLE c n m (suc a)

writeLE : ℕ → ℕ → ℕ → ℕ → Mem → Mem
writeLE c zero    a v m = m
writeLE c (suc n) a v m = set a (mod2 c (+ v)) (writeLE c n (suc a) (shiftRℕ v c) m)

-- | Every cell holds a number of its width.
Cells : ℕ → Mem → Set
Cells c m = ∀ a → m a < 2 ^ c

-- What is read is n cells wide, and a write leaves cells that are.
readLE-< : ∀ c n m a → Cells c m → readLE c n m a < 2 ^ (n * c)
readLE-< c zero    m a h = s≤s z≤n
readLE-< c (suc n) m a h =
  NP.<-≤-trans (NP.+-monoˡ-< (2 ^ c * r) (h a))
    (NP.≤-trans (NP.≤-reflexive (trans (cong (λ z → z + 2 ^ c * r) (sym (NP.*-identityʳ (2 ^ c)))) (sym (NP.*-distribˡ-+ (2 ^ c) 1 r))))
      (NP.≤-trans (NP.*-monoʳ-≤ (2 ^ c) (readLE-< c n m (suc a) h)) (NP.≤-reflexive (sym (NP.^-distribˡ-+-* 2 c (n * c))))))
  where r = readLE c n m (suc a)

set-cells : ∀ {c m} a b → b < 2 ^ c → Cells c m → Cells c (set a b m)
set-cells {c} {m} a b lt h x = by (x ≡ᵇ a)
  where by : ∀ t → (if t then b else m x) < 2 ^ c
        by true  = lt
        by false = h x

writeLE-cells : ∀ c n a v m → Cells c m → Cells c (writeLE c n a v m)
writeLE-cells c zero    a v m h = h
writeLE-cells c (suc n) a v m h = set-cells {c} {writeLE c n (suc a) (shiftRℕ v c) m} a (mod2 c (+ v)) (mod2-< c (+ v)) (writeLE-cells c n (suc a) (shiftRℕ v c) m h)
