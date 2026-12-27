-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- A region of the frame as one number (plan 0.16, framePass's step 3a):
-- its n bytes from A, little-endian (`regionV`). A load of k bytes from
-- A + d inside it is its bits from 8d, 8k of them (`slice`); a store of k
-- bytes there makes it the number with those bits replaced (`insert`); a
-- store apart from it leaves it. Where the memory holds bytes and no
-- address passes 2^64 (the frame does not wrap).
-- (cp: the memory cell's bits less one, Flow.Sem's Floats' cellP)
open import Data.Nat.Base using (ℕ)

module Anamorph.Flow.Frame.Slots.Region (cp : ℕ) where

open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Bool.Properties using (∧-identityʳ; ∧-zeroʳ)
open import Data.List.Base using (applyUpTo)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _^_; _<_; _≤_; _<ᵇ_; _∸_; _/_; _%_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Nat.DivMod using (m≡m%n+[m/n]*n; m%n<n)
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Anamorph.Word using (mod2; shiftRℕ)
open import Anamorph.Word.Laws using (mod2-id)
open import Anamorph.Word.Bits using (bitAt; bit-ext; below-bit; div-bit; mod-bit)
open import Anamorph.Word.Slice using (slice; slice-bit)
open import Anamorph.Word.Insert using (insert; ins-lo; ins-mid; ins-hi; ltb-t; ltb-f)
open import Anamorph.Flow.Frame.Slots.Bytes cp

-- The region's n bytes from A, as one number.
regionV : (ℕ → ℤ) → ℕ → ℕ → ℕ
regionV μ A n = sumB (λ i → byteN μ (A + i)) n

-- ---------------------------------------------------------------------------
-- Bit numbers as a byte and a bit in it

dm8 : ∀ i → c * (i / c) + i % c ≡ i
dm8 i = sym (trans (m≡m%n+[m/n]*n i c) (trans (NP.+-comm (i % c) ((i / c) * c)) (cong (_+ i % c) (NP.*-comm (i / c) c))))

-- bits from w on, of a number below 2^w
above : ∀ w x i → x < 2 ^ w → w ≤ i → bitAt x i ≡ false
above w x i lt le = subst (λ z → bitAt x z ≡ false) (NP.m+[n∸m]≡n le) (below-bit w x (i ∸ w) lt)

-- 8j + t is below 8k where j is below k, t below 8
lt8 : ∀ j k t → j < k → t < c → c * j + t < c * k
lt8 j k t j< t< = NP.<-≤-trans (NP.+-monoʳ-< (c * j) t<) (subst (_≤ c * k) (trans (NP.*-suc c j) (NP.+-comm c (c * j))) (NP.*-monoʳ-≤ c j<))

-- and at or above 8k where j is
ge8 : ∀ j k t → k ≤ j → c * k ≤ c * j + t
ge8 j k t k≤ = NP.≤-trans (NP.*-monoʳ-≤ c k≤) (NP.m≤m+n (c * j) t)

-- 8d + (8j + t) as byte d + j
shift8 : ∀ d j t → c * d + (c * j + t) ≡ c * (d + j) + t
shift8 d j t = trans (sym (NP.+-assoc (c * d) (c * j) t)) (cong (_+ t) (sym (NP.*-distribˡ-+ c d j)))

-- ---------------------------------------------------------------------------
-- A load inside the region: its bits

-- the bytes of a region are bytes
regB< : ∀ μ A → ∀ i → byteN μ (A + i) < 2 ^ c
regB< μ A i = byte< μ (A + i)

slice-at : ∀ μ A n d k j t → d + k ≤ n → t < c → Dec (j < k)
         → bitAt (sumB (λ i → byteN μ (A + (d + i))) k) (c * j + t) ≡ bitAt (slice (c * d) (c * k) (regionV μ A n)) (c * j + t)
slice-at μ A n d k j t le t< (yes j<) =
  trans (sumB-bit (λ i → byteN μ (A + (d + i))) k j t (λ i → byte< μ (A + (d + i))) j< t<)
        (sym (trans (slice-bit (c * d) (c * k) (regionV μ A n) (c * j + t))
                    (trans (cong₂ _∧_ (trans (cong (bitAt (regionV μ A n)) (shift8 d j t))
                                             (sumB-bit (λ i → byteN μ (A + i)) n (d + j) t (regB< μ A)
                                                       (NP.<-≤-trans (NP.+-monoʳ-< d j<) le) t<))
                                      (ltb-t (c * j + t) (c * k) (lt8 j k t j< t<)))
                           (∧-identityʳ _))))
slice-at μ A n d k j t le t< (no ¬j<) =
  trans (above (c * k) (sumB (λ i → byteN μ (A + (d + i))) k) (c * j + t)
               (sumB-lt (λ i → byteN μ (A + (d + i))) k (λ i → byte< μ (A + (d + i)))) (ge8 j k t (NP.≮⇒≥ ¬j<)))
        (sym (trans (slice-bit (c * d) (c * k) (regionV μ A n) (c * j + t))
                    (trans (cong (bitAt (regionV μ A n) (c * d + (c * j + t)) ∧_) (ltb-f (c * j + t) (c * k) (ge8 j k t (NP.≮⇒≥ ¬j<))))
                           (∧-zeroʳ _))))

slice-load : ∀ μ A n d k → d + k ≤ n → sumB (λ i → byteN μ (A + (d + i))) k ≡ slice (c * d) (c * k) (regionV μ A n)
slice-load μ A n d k le =
  bit-ext _ _ (λ i → subst (λ z → bitAt (sumB (λ q → byteN μ (A + (d + q))) k) z ≡ bitAt (slice (c * d) (c * k) (regionV μ A n)) z)
                           (dm8 i) (slice-at μ A n d k (i / c) (i % c) le (m%n<n i c) (i / c NP.<? k)))

-- ---------------------------------------------------------------------------
-- A store inside the region: its bits replaced

-- bit t of a value's byte m is its bit 8m + t
byteOf-bit : ∀ v m t → t < c → bitAt (byteOf v m) t ≡ bitAt v (c * m + t)
byteOf-bit v m t t< =
  trans (mod-bit c (shiftRℕ v (c * m)) t)
        (trans (cong (bitAt (shiftRℕ v (c * m)) t ∧_) (ltb-t t c t<))
               (trans (∧-identityʳ _) (div-bit (c * m) v t)))

-- the store's bytes are in range
lim-in : ∀ A n d k → A + n ≤ 2 ^ 64 → d + k ≤ n → (A + d) + (0 + k) ≤ 2 ^ 64
lim-in A n d k lim le = NP.≤-trans (subst (_≤ A + n) (sym (NP.+-assoc A d k)) (NP.+-monoʳ-≤ A le)) lim

-- the stored memory
stIn : (ℕ → ℤ) → ℕ → ℕ → ℕ → (ℕ → ℤ)
stIn μ a k v = stF a v μ (applyUpTo (λ i → i) k)

-- a byte below the store's
byte-lo : ∀ μ A n d k v j → A + n ≤ 2 ^ 64 → d + k ≤ n → j < d → byteN (stIn μ (A + d) k v) (A + j) ≡ byteN μ (A + j)
byte-lo μ A n d k v j lim le j< =
  cong (mod2 c) (st-off (A + d) v μ k (λ i → i) 0 (A + j) (λ i → refl) (lim-in A n d k lim le)
                        (inj₁ (subst (A + j <_) (sym (NP.+-identityʳ (A + d))) (NP.+-monoʳ-< A j<))))

-- a byte above it
byte-hi : ∀ μ A n d k v j → A + n ≤ 2 ^ 64 → d + k ≤ n → d + k ≤ j → byteN (stIn μ (A + d) k v) (A + j) ≡ byteN μ (A + j)
byte-hi μ A n d k v j lim le k≤ =
  cong (mod2 c) (st-off (A + d) v μ k (λ i → i) 0 (A + j) (λ i → refl) (lim-in A n d k lim le)
                        (inj₂ (subst (_≤ A + j) (sym (NP.+-assoc A d k)) (NP.+-monoʳ-≤ A k≤))))

-- a byte it writes
byte-mid : ∀ μ A n d k v m → A + n ≤ 2 ^ 64 → d + k ≤ n → m < k → byteN (stIn μ (A + d) k v) (A + (d + m)) ≡ byteOf v m
byte-mid μ A n d k v m lim le m< =
  trans (cong (λ z → mod2 c (stIn μ (A + d) k v z)) (sym (NP.+-assoc A d m)))
        (trans (cong (mod2 c) (st-at (A + d) v μ k (λ i → i) 0 m (λ i → refl) m< (lim-in A n d k lim le)))
               (mod2-id c (byteOf< v m)))

-- a bit of byte j below n, before and after
reg-bit : ∀ μ A n j t → j < n → t < c → bitAt (regionV μ A n) (c * j + t) ≡ bitAt (byteN μ (A + j)) t
reg-bit μ A n j t j< t< = sumB-bit (λ i → byteN μ (A + i)) n j t (regB< μ A) j< t<

-- from o + w: x's, at any such bit
ins-hi′ : ∀ o w v x i → o + w ≤ i → bitAt (insert o w v x) i ≡ bitAt x i
ins-hi′ o w v x i le = subst (λ z → bitAt (insert o w v x) z ≡ bitAt x z) (NP.m+[n∸m]≡n le) (ins-hi o w v x (i ∸ (o + w)))

eight+ : ∀ d k → c * d + c * k ≡ c * (d + k)
eight+ d k = sym (NP.*-distribˡ-+ c d k)

-- bits of bytes the store writes
store-mid : ∀ μ A n d k v m t → A + n ≤ 2 ^ 64 → d + k ≤ n → m < k → t < c
          → bitAt (regionV (stIn μ (A + d) k v) A n) (c * (d + m) + t) ≡ bitAt (insert (c * d) (c * k) v (regionV μ A n)) (c * (d + m) + t)
store-mid μ A n d k v m t lim le m< t< =
  trans (reg-bit (stIn μ (A + d) k v) A n (d + m) t (NP.<-≤-trans (NP.+-monoʳ-< d m<) le) t<)
        (trans (cong (λ z → bitAt z t) (byte-mid μ A n d k v m lim le m<))
               (trans (byteOf-bit v m t t<)
                      (sym (trans (cong (bitAt (insert (c * d) (c * k) v (regionV μ A n))) (sym (shift8 d m t)))
                                  (ins-mid (c * d) (c * k) v (regionV μ A n) (c * m + t) (ltb-t (c * m + t) (c * k) (lt8 m k t m< t<)))))))

store-at : ∀ μ A n d k v j t → A + n ≤ 2 ^ 64 → d + k ≤ n → t < c → Dec (j < n) → Dec (j < d) → Dec (j < d + k)
         → bitAt (regionV (stIn μ (A + d) k v) A n) (c * j + t) ≡ bitAt (insert (c * d) (c * k) v (regionV μ A n)) (c * j + t)
store-at μ A n d k v j t lim le t< (no ¬j<n) _ _ =
  trans (above (c * n) (regionV (stIn μ (A + d) k v) A n) (c * j + t)
               (sumB-lt (λ i → byteN (stIn μ (A + d) k v) (A + i)) n (regB< (stIn μ (A + d) k v) A)) (ge8 j n t (NP.≮⇒≥ ¬j<n)))
        (sym (trans (ins-hi′ (c * d) (c * k) v (regionV μ A n) (c * j + t)
                             (NP.≤-trans (NP.≤-reflexive (eight+ d k)) (NP.≤-trans (NP.*-monoʳ-≤ c le) (ge8 j n t (NP.≮⇒≥ ¬j<n)))))
                    (above (c * n) (regionV μ A n) (c * j + t) (sumB-lt (λ i → byteN μ (A + i)) n (regB< μ A)) (ge8 j n t (NP.≮⇒≥ ¬j<n)))))
store-at μ A n d k v j t lim le t< (yes j<n) (yes j<d) _ =
  trans (reg-bit (stIn μ (A + d) k v) A n j t j<n t<)
        (trans (cong (λ z → bitAt z t) (byte-lo μ A n d k v j lim le j<d))
               (sym (trans (ins-lo (c * d) (c * k) v (regionV μ A n) (c * j + t) (ltb-t (c * j + t) (c * d) (lt8 j d t j<d t<)))
                           (reg-bit μ A n j t j<n t<))))
store-at μ A n d k v j t lim le t< (yes j<n) (no ¬j<d) (yes j<dk) =
  subst (λ z → bitAt (regionV (stIn μ (A + d) k v) A n) (c * z + t) ≡ bitAt (insert (c * d) (c * k) v (regionV μ A n)) (c * z + t))
        (NP.m+[n∸m]≡n (NP.≮⇒≥ ¬j<d))
        (store-mid μ A n d k v (j ∸ d) t lim le
                   (NP.+-cancelˡ-< d (j ∸ d) k (subst (_< d + k) (sym (NP.m+[n∸m]≡n (NP.≮⇒≥ ¬j<d))) j<dk)) t<)
store-at μ A n d k v j t lim le t< (yes j<n) (no ¬j<d) (no ¬j<dk) =
  trans (reg-bit (stIn μ (A + d) k v) A n j t j<n t<)
        (trans (cong (λ z → bitAt z t) (byte-hi μ A n d k v j lim le (NP.≮⇒≥ ¬j<dk)))
               (sym (trans (ins-hi′ (c * d) (c * k) v (regionV μ A n) (c * j + t)
                                    (NP.≤-trans (NP.≤-reflexive (eight+ d k)) (ge8 j (d + k) t (NP.≮⇒≥ ¬j<dk))))
                           (reg-bit μ A n j t j<n t<))))

-- A store of k bytes of v at A + d, inside the region: the region's bits
-- from 8d, 8k of them, are v's.
store-in : ∀ μ A n d k v → A + n ≤ 2 ^ 64 → d + k ≤ n
         → regionV (stIn μ (A + d) k v) A n ≡ insert (c * d) (c * k) v (regionV μ A n)
store-in μ A n d k v lim le =
  bit-ext _ _ (λ i → subst (λ z → bitAt (regionV (stIn μ (A + d) k v) A n) z ≡ bitAt (insert (c * d) (c * k) v (regionV μ A n)) z)
                           (dm8 i)
                           (store-at μ A n d k v (i / c) (i % c) lim le (m%n<n i c) (i / c NP.<? n) (i / c NP.<? d) (i / c NP.<? d + k)))

-- ---------------------------------------------------------------------------
-- A store apart from the region leaves it

sumB-cong : ∀ B B′ n → (∀ i → i < n → B i ≡ B′ i) → sumB B n ≡ sumB B′ n
sumB-cong B B′ zero    h = refl
sumB-cong B B′ (suc n) h = cong₂ (λ u w → u + 2 ^ c * w) (h 0 (s≤s z≤n)) (sumB-cong (λ i → B (suc i)) (λ i → B′ (suc i)) n (λ i i< → h (suc i) (s≤s i<)))

apart-i : ∀ A n a k i → i < n → (A + n ≤ a ⊎ a + k ≤ A) → (A + i < a + 0 ⊎ a + (0 + k) ≤ A + i)
apart-i A n a k i i< (inj₁ le) = inj₁ (subst (A + i <_) (sym (NP.+-identityʳ a)) (NP.<-≤-trans (NP.+-monoʳ-< A i<) le))
apart-i A n a k i i< (inj₂ le) = inj₂ (NP.≤-trans le (NP.m≤m+n A i))

store-apart : ∀ μ A n a k v → a + k ≤ 2 ^ 64 → (A + n ≤ a ⊎ a + k ≤ A) → regionV (stIn μ a k v) A n ≡ regionV μ A n
store-apart μ A n a k v lim ap =
  sumB-cong _ _ n (λ i i< → cong (mod2 c) (st-off a v μ k (λ q → q) 0 (A + i) (λ q → refl) lim (apart-i A n a k i i< ap)))
