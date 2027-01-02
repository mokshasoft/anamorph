{-# OPTIONS --safe #-}
-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- The checksums an image keeps of itself: what each is, and what it is for
-- one to be right. This is what core/Disasm/Checksum.hs computes; places
-- and sizes are in bytes of the file here (its `offset`, `units`).
module Anamorph.Image.Checksum where

open import Anamorph.Image.Bytes using (Apart; Image; read; write)
open import Anamorph.Word using (odd; xorN)
open import Data.Bool.Base using (if_then_else_)
open import Data.List.Base using (List; []; _∷_; foldl; length; reverse)
open import Data.List.Properties using (length-reverse)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_)
open import Data.Nat.DivMod using (_/_; _%_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans)

-- ---------------------------------------------------------------------------
-- Values in bytes

-- How a CPU keeps a value: bytes or words of 16 bits are addressed (the
-- low word first), and a byte order.
data Layout : Set where
  byteLittle byteBig wordLittle wordBig : Layout

swapPairs : List ℕ → List ℕ
swapPairs (a ∷ b ∷ r) = b ∷ a ∷ swapPairs r
swapPairs r           = r

-- The bytes of one value from the file's order to the lowest first, and
-- back: each is its own inverse.
arrange : Layout → List ℕ → List ℕ
arrange byteLittle bs = bs
arrange byteBig    bs = reverse bs
arrange wordLittle bs = bs
arrange wordBig    bs = swapPairs bs

little : ℕ → ℕ → List ℕ
little zero    v = []
little (suc n) v = v % 256 ∷ little n (v / 256)

number : List ℕ → ℕ
number []       = 0
number (b ∷ bs) = b + 256 * number bs

encode : Layout → ℕ → ℕ → List ℕ
encode l n v = arrange l (little n v)

valueOf : Layout → List ℕ → ℕ
valueOf l bs = number (arrange l bs)

-- ---------------------------------------------------------------------------
-- The sums

data Kind : Set where
  sum16 sum32 crc32 : Kind

-- (The code refuses a range that is not whole values; what is left over
-- is not summed here.)
sumOf2 sumOf4 : Layout → List ℕ → ℕ
sumOf2 l (a ∷ b ∷ r) = valueOf l (a ∷ b ∷ []) + sumOf2 l r
sumOf2 l _           = 0
sumOf4 l (a ∷ b ∷ c ∷ d ∷ r) = valueOf l (a ∷ b ∷ c ∷ d ∷ []) + sumOf4 l r
sumOf4 l _                   = 0

-- CRC-32, that of zlib and Ethernet: reflected, a bit at a time.
crcBit : ℕ → ℕ
crcBit x = if odd x then xorN (x / 2) 0xEDB88320 else x / 2

crcByte : ℕ → ℕ → ℕ
crcByte c b = crcBit (crcBit (crcBit (crcBit (crcBit (crcBit (crcBit (crcBit (xorN c b))))))))

crcOf : List ℕ → ℕ
crcOf bs = xorN (foldl crcByte 0xFFFFFFFF bs) 0xFFFFFFFF

width : Kind → ℕ
width sum16 = 2
width sum32 = 4
width crc32 = 4

-- The bytes that are kept. (`encode` takes the value modulo 2^(8 n).)
kept : Layout → Kind → List ℕ → List ℕ
kept l sum16 bs = encode l 2 (sumOf2 l bs)
kept l sum32 bs = encode l 4 (sumOf4 l bs)
kept l crc32 bs = encode l 4 (crcOf bs)

-- ---------------------------------------------------------------------------
-- One checksum of an image

record Checksum : Set where
  constructor checksum
  field
    kind : Kind
    from : ℕ      -- the first byte summed
    size : ℕ      -- how many
    at   : ℕ      -- where the result is kept

open Checksum public

-- It is what its range gives.
Right : Layout → Image → Checksum → Set
Right l img c = read img (at c) (width (kind c)) ≡ kept l (kind c) (read img (from c) (size c))

fix : Layout → Image → Checksum → Image
fix l img c = write img (at c) (kept l (kind c) (read img (from c) (size c)))

fixAll : Layout → Image → List Checksum → Image
fixAll l img []       = img
fixAll l img (c ∷ cs) = fixAll l (fix l img c) cs

-- Its place is not in what it sums: else no value could be right.
Own : Checksum → Set
Own c = Apart (from c) (size c) (at c) (width (kind c))

-- ---------------------------------------------------------------------------
-- As many bytes as its place has

length-little : ∀ n v → length (little n v) ≡ n
length-little zero    v = refl
length-little (suc n) v = cong suc (length-little n (v / 256))

length-swapPairs : ∀ bs → length (swapPairs bs) ≡ length bs
length-swapPairs []          = refl
length-swapPairs (a ∷ [])    = refl
length-swapPairs (a ∷ b ∷ r) = cong (λ n → suc (suc n)) (length-swapPairs r)

length-arrange : ∀ l bs → length (arrange l bs) ≡ length bs
length-arrange byteLittle bs = refl
length-arrange byteBig    bs = length-reverse bs
length-arrange wordLittle bs = refl
length-arrange wordBig    bs = length-swapPairs bs

length-encode : ∀ l n v → length (encode l n v) ≡ n
length-encode l n v = trans (length-arrange l (little n v)) (length-little n v)

length-kept : ∀ l k bs → length (kept l k bs) ≡ width k
length-kept l sum16 bs = length-encode l 2 (sumOf2 l bs)
length-kept l sum32 bs = length-encode l 4 (sumOf4 l bs)
length-kept l crc32 bs = length-encode l 4 (crcOf bs)
