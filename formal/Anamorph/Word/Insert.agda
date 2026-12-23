-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- Writing a part of a register (plan 0.16, item 6): the bits [o, o + w)
-- of x replaced by v's low w bits, the rest x's. Its laws, from the bits.
module Anamorph.Word.Insert where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; if_then_else_)
import Data.Bool.Properties as BP
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _^_; _<_; _≤_; _<ᵇ_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Product.Base using (Σ; ∃; _,_; _×_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Anamorph.Word using (orN; mod2; shiftRℕ)
open import Anamorph.Word.Bits
open import Anamorph.Word.Slice using (slice; slice-bit)

insert : ℕ → ℕ → ℕ → ℕ → ℕ
insert o w v x = orN (mod2 o (+ x)) (orN (mod2 w (+ v) * 2 ^ o) (shiftRℕ x (o + w) * 2 ^ (o + w)))

-- ---------------------------------------------------------------------------
-- Comparisons, as the bits read them

ltb-t : ∀ m n → m < n → (m <ᵇ n) ≡ true
ltb-t zero    (suc n) _         = refl
ltb-t (suc m) (suc n) (s≤s p) = ltb-t m n p

ltb-f : ∀ m n → n ≤ m → (m <ᵇ n) ≡ false
ltb-f m       zero    _         = refl
ltb-f (suc m) (suc n) (s≤s p) = ltb-f m n p

ltb-f+ : ∀ o j → ((o + j) <ᵇ o) ≡ false
ltb-f+ o j = ltb-f (o + j) o (NP.m≤m+n o j)

ltb-lt : ∀ m n → (m <ᵇ n) ≡ true → m < n
ltb-lt zero    (suc n) _ = s≤s z≤n
ltb-lt (suc m) (suc n) p = s≤s (ltb-lt m n p)

-- an index below o + w and from o: o + j, j below w
ltb-mid : ∀ o w j → (j <ᵇ w) ≡ true → ((o + j) <ᵇ (o + w)) ≡ true
ltb-mid o w j p = ltb-t (o + j) (o + w) (NP.+-monoʳ-< o (ltb-lt j w p))

ltb-lo : ∀ o w i → (i <ᵇ o) ≡ true → (i <ᵇ (o + w)) ≡ true
ltb-lo o w i p = ltb-t i (o + w) (NP.<-≤-trans (ltb-lt i o p) (NP.m≤m+n o w))

-- ---------------------------------------------------------------------------
-- The three parts, at each region

part-A : ∀ o x i → bitAt (mod2 o (+ x)) i ≡ (bitAt x i ∧ (i <ᵇ o))
part-A o x i = mod-bit o x i

part-B : ∀ o w v i → bitAt (mod2 w (+ v) * 2 ^ o) i ≡ (if i <ᵇ o then false else (bitAt v (i ∸ o) ∧ ((i ∸ o) <ᵇ w)))
part-B o w v i = trans (mul-bit o (mod2 w (+ v)) i) (cong (λ z → if i <ᵇ o then false else z) (mod-bit w v (i ∸ o)))

part-C : ∀ o w x i → bitAt (shiftRℕ x (o + w) * 2 ^ (o + w)) i ≡ (if i <ᵇ (o + w) then false else bitAt x ((o + w) + (i ∸ (o + w))))
part-C o w x i = trans (mul-bit (o + w) (shiftRℕ x (o + w)) i)
                       (cong (λ z → if i <ᵇ (o + w) then false else z) (div-bit (o + w) x (i ∸ (o + w))))

if-T : ∀ {A : Set} {b} {x y : A} → b ≡ true → (if b then x else y) ≡ x
if-T refl = refl

if-F : ∀ {A : Set} {b} {x y : A} → b ≡ false → (if b then x else y) ≡ y
if-F refl = refl

ins-bit : ∀ o w v x i → bitAt (insert o w v x) i
        ≡ (bitAt (mod2 o (+ x)) i ∨ (bitAt (mod2 w (+ v) * 2 ^ o) i ∨ bitAt (shiftRℕ x (o + w) * 2 ^ (o + w)) i))
ins-bit o w v x i =
  trans (orN-bit (mod2 o (+ x)) (orN (mod2 w (+ v) * 2 ^ o) (shiftRℕ x (o + w) * 2 ^ (o + w))) i)
        (cong (bitAt (mod2 o (+ x)) i ∨_) (orN-bit (mod2 w (+ v) * 2 ^ o) (shiftRℕ x (o + w) * 2 ^ (o + w)) i))

-- below o: x's
ins-lo : ∀ o w v x i → (i <ᵇ o) ≡ true → bitAt (insert o w v x) i ≡ bitAt x i
ins-lo o w v x i p =
  trans (ins-bit o w v x i)
        (trans (cong₂ _∨_ (trans (part-A o x i) (trans (cong (bitAt x i ∧_) p) (BP.∧-identityʳ (bitAt x i))))
                          (cong₂ _∨_ (trans (part-B o w v i) (if-T p)) (trans (part-C o w x i) (if-T (ltb-lo o w i p)))))
               (BP.∨-identityʳ (bitAt x i)))

-- from o, below o + w: v's
ins-mid : ∀ o w v x j → (j <ᵇ w) ≡ true → bitAt (insert o w v x) (o + j) ≡ bitAt v j
ins-mid o w v x j p =
  trans (ins-bit o w v x (o + j))
        (trans (cong₂ _∨_ (trans (part-A o x (o + j)) (trans (cong (bitAt x (o + j) ∧_) (ltb-f+ o j)) (BP.∧-zeroʳ (bitAt x (o + j)))))
                          (cong₂ _∨_ (trans (part-B o w v (o + j))
                                            (trans (if-F (ltb-f+ o j))
                                                   (trans (cong (λ k → bitAt v k ∧ (k <ᵇ w)) (NP.m+n∸m≡n o j))
                                                          (trans (cong (bitAt v j ∧_) p) (BP.∧-identityʳ (bitAt v j))))))
                                     (trans (part-C o w x (o + j)) (if-T (ltb-mid o w j p)))))
               (BP.∨-identityʳ (bitAt v j)))

lo-f : ∀ o w j → (((o + w) + j) <ᵇ o) ≡ false
lo-f o w j = ltb-f ((o + w) + j) o (NP.≤-trans (NP.m≤m+n o w) (NP.m≤m+n (o + w) j))

hi-B : ∀ o w v j → (bitAt v (((o + w) + j) ∸ o) ∧ ((((o + w) + j) ∸ o) <ᵇ w)) ≡ false
hi-B o w v j =
  trans (cong (λ k → bitAt v k ∧ (k <ᵇ w)) (trans (cong (_∸ o) (NP.+-assoc o w j)) (NP.m+n∸m≡n o (w + j))))
        (trans (cong (bitAt v (w + j) ∧_) (ltb-f+ w j)) (BP.∧-zeroʳ (bitAt v (w + j))))

-- from o + w: x's
ins-hi : ∀ o w v x j → bitAt (insert o w v x) ((o + w) + j) ≡ bitAt x ((o + w) + j)
ins-hi o w v x j =
  trans (ins-bit o w v x ((o + w) + j))
        (cong₂ _∨_ (trans (part-A o x ((o + w) + j)) (trans (cong (bitAt x ((o + w) + j) ∧_) (lo-f o w j)) (BP.∧-zeroʳ _)))
                   (cong₂ _∨_ (trans (part-B o w v ((o + w) + j)) (trans (if-F (lo-f o w j)) (hi-B o w v j)))
                              (trans (part-C o w x ((o + w) + j))
                                     (trans (if-F (ltb-f+ (o + w) j)) (cong (λ k → bitAt x ((o + w) + k)) (NP.m+n∸m≡n (o + w) j))))))

-- ---------------------------------------------------------------------------
-- Every index is below o, in the part, or above it

data Region (o w i : ℕ) : Set where
  r-lo  : (i <ᵇ o) ≡ true → Region o w i
  r-mid : ∀ j → i ≡ o + j → (j <ᵇ w) ≡ true → Region o w i
  r-hi  : ∀ j → i ≡ (o + w) + j → Region o w i

region-2 : ∀ o w i k → i ≡ o + k → (k <ᵇ w) ≡ true ⊎ ∃ (λ j → k ≡ w + j) → Region o w i
region-2 o w i k e (inj₁ p)       = r-mid k e p
region-2 o w i k e (inj₂ (j , q)) = r-hi j (trans e (trans (cong (λ k → o + k) q) (sym (NP.+-assoc o w j))))

region-1 : ∀ o w i → (i <ᵇ o) ≡ true ⊎ ∃ (λ k → i ≡ o + k) → Region o w i
region-1 o w i (inj₁ p)       = r-lo p
region-1 o w i (inj₂ (k , e)) = region-2 o w i k e (below-or w k)

region : ∀ o w i → Region o w i
region o w i = region-1 o w i (below-or o i)

-- a Bool, by its value
data Is (b : Bool) : Set where
  is : ∀ c → b ≡ c → Is b

is? : ∀ b → Is b
is? b = is b refl

-- ---------------------------------------------------------------------------
-- The part written reads as what was written

slice-ins-by : ∀ o w v x i → Is (i <ᵇ w) → (bitAt (insert o w v x) (o + i) ∧ (i <ᵇ w)) ≡ (bitAt v i ∧ (i <ᵇ w))
slice-ins-by o w v x i (is true  p) = cong (_∧ (i <ᵇ w)) (ins-mid o w v x i p)
slice-ins-by o w v x i (is false p) = trans (cong (bitAt (insert o w v x) (o + i) ∧_) p) (trans (BP.∧-zeroʳ _) (sym (trans (cong (bitAt v i ∧_) p) (BP.∧-zeroʳ _))))

slice-ins : ∀ o w v x → slice o w (insert o w v x) ≡ mod2 w (+ v)
slice-ins o w v x = bit-ext _ _ (λ i → trans (slice-bit o w (insert o w v x) i)
                                       (trans (slice-ins-by o w v x i (is? (i <ᵇ w))) (sym (mod-bit w v i))))

-- ---------------------------------------------------------------------------
-- A part elsewhere is left as it was

-- (the index, of a part below)
below-at : ∀ o o′ w′ i → o′ + w′ ≤ o → (i <ᵇ w′) ≡ true → ((o′ + i) <ᵇ o) ≡ true
below-at o o′ w′ i le p = ltb-t (o′ + i) o (NP.<-≤-trans (NP.+-monoʳ-< o′ (ltb-lt i w′ p)) le)

-- (the index, of a part above)
above-at : ∀ o w o′ i → o + w ≤ o′ → (o′ + i) ≡ (o + w) + ((o′ ∸ (o + w)) + i)
above-at o w o′ i le = trans (cong (_+ i) (sym (NP.m+[n∸m]≡n le))) (NP.+-assoc (o + w) (o′ ∸ (o + w)) i)

Apart : ℕ → ℕ → ℕ → ℕ → Set
Apart o w o′ w′ = (o′ + w′ ≤ o) ⊎ (o + w ≤ o′)

apart-bit : ∀ o w o′ w′ v x i → Apart o w o′ w′ → (i <ᵇ w′) ≡ true → bitAt (insert o w v x) (o′ + i) ≡ bitAt x (o′ + i)
apart-bit o w o′ w′ v x i (inj₁ le) p = ins-lo o w v x (o′ + i) (below-at o o′ w′ i le p)
apart-bit o w o′ w′ v x i (inj₂ le) p =
  trans (cong (bitAt (insert o w v x)) (above-at o w o′ i le))
        (trans (ins-hi o w v x ((o′ ∸ (o + w)) + i)) (cong (bitAt x) (sym (above-at o w o′ i le))))

slice-apart-by : ∀ o w o′ w′ v x i → Apart o w o′ w′ → Is (i <ᵇ w′)
               → (bitAt (insert o w v x) (o′ + i) ∧ (i <ᵇ w′)) ≡ (bitAt x (o′ + i) ∧ (i <ᵇ w′))
slice-apart-by o w o′ w′ v x i ap (is true  p) = cong (_∧ (i <ᵇ w′)) (apart-bit o w o′ w′ v x i ap p)
slice-apart-by o w o′ w′ v x i ap (is false p) =
  trans (cong (bitAt (insert o w v x) (o′ + i) ∧_) p) (trans (BP.∧-zeroʳ _) (sym (trans (cong (bitAt x (o′ + i) ∧_) p) (BP.∧-zeroʳ _))))

slice-apart : ∀ o w o′ w′ v x → Apart o w o′ w′ → slice o′ w′ (insert o w v x) ≡ slice o′ w′ x
slice-apart o w o′ w′ v x ap =
  bit-ext _ _ (λ i → trans (slice-bit o′ w′ (insert o w v x) i)
                           (trans (slice-apart-by o w o′ w′ v x i ap (is? (i <ᵇ w′))) (sym (slice-bit o′ w′ x i))))

-- ---------------------------------------------------------------------------
-- Written what it holds, nothing changes

self-at : ∀ o w x i → Region o w i → bitAt (insert o w (slice o w x) x) i ≡ bitAt x i
self-at o w x i (r-lo p) = ins-lo o w (slice o w x) x i p
self-at o w x .(o + j) (r-mid j refl p) =
  trans (ins-mid o w (slice o w x) x j p) (trans (slice-bit o w x j) (trans (cong (bitAt x (o + j) ∧_) p) (BP.∧-identityʳ _)))
self-at o w x .((o + w) + j) (r-hi j refl) = ins-hi o w (slice o w x) x j

ins-self : ∀ o w x → insert o w (slice o w x) x ≡ x
ins-self o w x = bit-ext _ _ (λ i → self-at o w x i (region o w i))

-- ---------------------------------------------------------------------------
-- Within the register

ins-<-at : ∀ o w W v x j → x < 2 ^ W → o + w ≤ W → bitAt (insert o w v x) (W + j) ≡ false
ins-<-at o w W v x j lt le =
  trans (cong (bitAt (insert o w v x)) (above-at o w W j le))
        (trans (ins-hi o w v x ((W ∸ (o + w)) + j)) (trans (cong (bitAt x) (sym (above-at o w W j le))) (below-bit W x j lt)))

ins-< : ∀ o w W v x → x < 2 ^ W → o + w ≤ W → insert o w v x < 2 ^ W
ins-< o w W v x lt le = bit-below W (insert o w v x) (λ j → ins-<-at o w W v x j lt le)
