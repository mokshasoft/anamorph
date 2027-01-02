-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: Anamorph.Word.Halves is not; formal/check.sh refuses what
-- --safe would.)
--
-- Parts of a word, as the lifters put them together and take them out: two
-- numbers that share no bit, joined by |; a rotation as two shifts; the low
-- bits by a mask; and the low n bits as a signed number, by a shift up and
-- down again and by the bias of a half.
module Anamorph.Isa.Op.Parts where

open import Data.Bool.Base using (Bool; true; false; T; if_then_else_; not; _∧_; _∨_; _xor_)
import Data.Bool.Properties as BP
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ℤP
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _∸_; _^_; _<_; _≤_; _<ᵇ_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Product.Base using (∃; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)

open import Anamorph.Isa.Op
open import Anamorph.Isa.Op.Sum
open import Anamorph.Isa.Op.Bits
import Anamorph.Word as Word
open Word using (mod2; modulus; signed; andN; orN; xorN; shl; shr; shiftRℕ)
open import Anamorph.Word.Arith using (mod2-+ˡ; mod2-+ʳ; mod2--ˡ)
open import Anamorph.Word.Bits using (bitAt; bit-ext; bitAt-0; div-bit; mod-bit; mul-bit; below-bit; below-or; bit-below; andN-bit; orN-bit; xorN-bit)
open import Anamorph.Word.BitLaws using (orN-<; mod2-andN; orN-comm)
open import Anamorph.Word.Halves using (high-div; low-mod; comb-<)
open import Anamorph.Word.Laws using (mod2-id; mod2-<; signed-small)
open import Anamorph.Word.Ring using (shl-mul)
open import Anamorph.Word.Slice using (slice)

-- ---------------------------------------------------------------------------
-- A low part with something above it

-- its bits: below m the low part's, from m the other's
comb-lo : ∀ m a b i → a < 2 ^ m → (i <ᵇ m) ≡ true → bitAt (a + 2 ^ m * b) i ≡ bitAt a i
comb-lo m a b i lt e =
  trans (sym (trans (mod-bit m (a + 2 ^ m * b) i) (trans (cong (bitAt (a + 2 ^ m * b) i ∧_) e) (BP.∧-identityʳ _))))
        (cong (λ z → bitAt z i) (low-mod m a b lt))

comb-hi : ∀ m a b j → a < 2 ^ m → bitAt (a + 2 ^ m * b) (m + j) ≡ bitAt b j
comb-hi m a b j lt = trans (sym (div-bit m (a + 2 ^ m * b) j)) (cong (λ z → bitAt z j) (high-div m a b lt))

-- | No bit shared: | is +.
or-join : ∀ m a b → a < 2 ^ m → orN a (2 ^ m * b) ≡ a + 2 ^ m * b
or-join m a b lt = bit-ext _ _ λ i → trans (orN-bit a (2 ^ m * b) i) (by i (below-or m i))
  where
  up : ∀ i → bitAt (2 ^ m * b) i ≡ (if i <ᵇ m then false else bitAt b (i ∸ m))
  up i = trans (cong (λ z → bitAt z i) (NP.*-comm (2 ^ m) b)) (mul-bit m b i)
  by : ∀ i → (i <ᵇ m) ≡ true ⊎ ∃ (λ j → i ≡ m + j) → (bitAt a i ∨ bitAt (2 ^ m * b) i) ≡ bitAt (a + 2 ^ m * b) i
  by i (inj₁ e) = trans (cong (bitAt a i ∨_) (trans (up i) (cong (λ c → if c then false else bitAt b (i ∸ m)) e)))
                    (trans (BP.∨-identityʳ _) (sym (comb-lo m a b i lt e)))
  by .(m + j) (inj₂ (j , refl)) =
    trans (cong₂ _∨_ (below-bit m a j lt)
             (trans (up (m + j)) (trans (cong (λ c → if c then false else bitAt b (m + j ∸ m)) (lt-f (NP.m≤m+n m j))) (cong (bitAt b) (NP.m+n∸m≡n m j)))))
          (sym (comb-hi m a b j lt))

-- | Two words joined, in a word wide enough: hi << n | lo.
join-or : ∀ w n hi lo → lo < 2 ^ n → hi < 2 ^ (w ∸ n) → n ≤ w → Word.or w (shl w hi n) lo ≡ join n hi lo
join-or w n hi lo ll lh le =
  trans (cong (λ z → mod2 w (+ orN z lo)) sh)
    (trans (cong (λ z → mod2 w (+ z)) (trans (orN-comm (2 ^ n * hi) lo) (or-join n lo hi ll)))
      (mod2-id w fit))
  where
  fit : lo + 2 ^ n * hi < 2 ^ w
  fit = subst (λ z → lo + 2 ^ n * hi < 2 ^ z) (NP.m+[n∸m]≡n le) (comb-< n (w ∸ n) lo hi ll lh)
  sh : shl w hi n ≡ 2 ^ n * hi
  sh = trans (shl-mul w hi n) (trans (cong (λ z → mod2 w (+ z)) (NP.*-comm hi (2 ^ n))) (mod2-id w (NP.≤-<-trans (NP.m≤n+m (2 ^ n * hi) lo) fit)))

-- ---------------------------------------------------------------------------
-- A rotation: two shifts, joined (for a count below the width; of 0, the
-- shift by the whole width gives 0)

private
  -- what a shift up by k leaves of x: its low w - k bits, k up
  up-mod : ∀ k m x → mod2 (k + m) (+ (x * 2 ^ k)) ≡ 2 ^ k * mod2 m (+ x)
  up-mod k m x = bit-ext _ _ λ i → trans (mod-bit (k + m) (x * 2 ^ k) i) (trans (cong (_∧ (i <ᵇ k + m)) (mul-bit k x i))
                   (sym (trans (cong (λ z → bitAt z i) (NP.*-comm (2 ^ k) (mod2 m (+ x)))) (trans (mul-bit k (mod2 m (+ x)) i) (by i (below-or k i))))))
    where
    plus-lt : ∀ k j m → (k + j <ᵇ k + m) ≡ (j <ᵇ m)
    plus-lt zero    j m = refl
    plus-lt (suc k) j m = plus-lt k j m
    by : ∀ i → (i <ᵇ k) ≡ true ⊎ ∃ (λ j → i ≡ k + j)
       → (if i <ᵇ k then false else bitAt (mod2 m (+ x)) (i ∸ k)) ≡ ((if i <ᵇ k then false else bitAt x (i ∸ k)) ∧ (i <ᵇ k + m))
    by i (inj₁ e) rewrite e = refl
    by .(k + j) (inj₂ (j , refl)) rewrite lt-f (NP.m≤m+n k j) | NP.m+n∸m≡n k j | plus-lt k j m = mod-bit m x j

  div-< : ∀ n m x → x < 2 ^ (n + m) → shiftRℕ x n < 2 ^ m
  div-< n m x lt = bit-below m (shiftRℕ x n) λ j →
    trans (div-bit n x (m + j)) (trans (cong (bitAt x) (sym (NP.+-assoc n m j))) (below-bit (n + m) x j lt))

-- | x >> n | x << (w - n), for w = n + m and m not 0.
rot-or : ∀ n m x → 0 < m → x < 2 ^ (n + m)
       → Word.or (n + m) (shr (n + m) x n) (shl (n + m) x m) ≡ rotr (n + m) x n
rot-or n m x pm lx =
  trans (cong₂ (λ p q → mod2 w (+ orN p q)) r s)
    (trans (cong (λ z → mod2 w (+ z)) (or-join m hi lo lh))
      (sym (trans (sym (mod2-+ʳ w (+ hi) (+ (x * 2 ^ (w ∸ n))))) (cong (λ z → mod2 w (+ (hi + z))) s′))))
  where
  w  = n + m
  hi = shiftRℕ x n
  lo = mod2 n (+ x)
  lh : hi < 2 ^ m
  lh = div-< n m x lx
  r : shr w x n ≡ hi
  r = cong (λ c → if c then shiftRℕ x n else 0) (lt-t (subst (_< n + m) (NP.+-identityʳ n) (NP.+-monoʳ-< n pm)))
  up : mod2 w (+ (x * 2 ^ m)) ≡ 2 ^ m * lo
  up = trans (cong (λ u → mod2 u (+ (x * 2 ^ m))) (NP.+-comm n m)) (up-mod m n x)
  s : shl w x m ≡ 2 ^ m * lo
  s = trans (shl-mul w x m) up
  s′ : mod2 w (+ (x * 2 ^ (w ∸ n))) ≡ 2 ^ m * lo
  s′ = trans (cong (λ k → mod2 w (+ (x * 2 ^ k))) (NP.m+n∸m≡n n m)) up

-- ---------------------------------------------------------------------------
-- The low n bits, by a mask, and as a signed number

mask-low : ∀ w n x → n ≤ w → Word.and w x (2 ^ n ∸ 1) ≡ mod2 n (+ x)
mask-low w n x le = trans (cong (λ z → mod2 w (+ z)) (sym (mod2-andN n x))) (mod2-id w (NP.<-≤-trans (mod2-< n (+ x)) (NP.^-monoʳ-≤ 2 le)))

-- | A field: shifted down, and masked.
field-mask : ∀ w o n x → o < w → n ≤ w → Word.and w (shr w x o) (2 ^ n ∸ 1) ≡ slice o n x
field-mask w o n x lo le = trans (cong (λ c → Word.and w (if c then shiftRℕ x o else 0) (2 ^ n ∸ 1)) (lt-t lo)) (mask-low w n (shiftRℕ x o) le)

-- | (t ^ s) - s, with s the half of n bits: t as a signed number of n bits.
bias : ∀ w v t → suc v ≤ w → t < 2 ^ suc v → Word.sub w (Word.xor w t (2 ^ v)) (2 ^ v) ≡ mod2 w (signed (suc v) t)
bias w v t le lt = by (halvesOf h t (subst (t <_) (dbl v) lt))
  where
  h = 2 ^ v
  hw : h < 2 ^ w
  hw = NP.<-≤-trans (subst (h <_) (sym (dbl v)) (NP.m<m+n h (NP.m^n>0 2 v))) (NP.^-monoʳ-≤ 2 le)
  tw : ∀ u → u < 2 ^ suc v → u < 2 ^ w
  tw u lu = NP.<-≤-trans lu (NP.^-monoʳ-≤ 2 le)
  hbit : ∀ i → bitAt h i ≡ (if i <ᵇ v then false else bitAt 1 (i ∸ v))
  hbit i = trans (cong (λ z → bitAt z i) (sym (NP.*-identityˡ h))) (mul-bit v 1 i)
  topb : ∀ b → top h b ≡ h * Word.bit b
  topb true  = sym (NP.*-identityʳ h)
  topb false = sym (NP.*-zeroʳ h)
  one : ∀ b j → (bitAt (Word.bit b) j xor bitAt 1 j) ≡ bitAt (Word.bit (not b)) j
  one true  zero    = refl
  one false zero    = refl
  one true  (suc j) = trans (cong₂ _xor_ (bitAt-0 j) (bitAt-0 j)) (sym (bitAt-0 j))
  one false (suc j) = trans (cong₂ _xor_ (bitAt-0 j) (bitAt-0 j)) (sym (bitAt-0 j))
  flip : ∀ b r → r < h → xorN (r + top h b) h ≡ r + top h (not b)
  flip b r lr = bit-ext _ _ λ i → trans (xorN-bit (r + top h b) h i)
      (trans (cong₂ _xor_ (cong (λ z → bitAt (r + z) i) (topb b)) (hbit i))
        (trans (at i (below-or v i)) (cong (λ z → bitAt (r + z) i) (sym (topb (not b))))))
    where
    at : ∀ i → (i <ᵇ v) ≡ true ⊎ ∃ (λ j → i ≡ v + j)
       → (bitAt (r + h * Word.bit b) i xor (if i <ᵇ v then false else bitAt 1 (i ∸ v))) ≡ bitAt (r + h * Word.bit (not b)) i
    at i (inj₁ e) = trans (cong₂ _xor_ (comb-lo v r (Word.bit b) i lr e) (cong (λ c → if c then false else bitAt 1 (i ∸ v)) e))
                      (trans (BP.xor-identityʳ _) (sym (comb-lo v r (Word.bit (not b)) i lr e)))
    at .(v + j) (inj₂ (j , refl)) =
      trans (cong₂ _xor_ (comb-hi v r (Word.bit b) j lr)
               (trans (cong (λ c → if c then false else bitAt 1 (v + j ∸ v)) (lt-f (NP.m≤m+n v j))) (cong (bitAt 1) (NP.m+n∸m≡n v j))))
        (trans (one b j) (sym (comb-hi v r (Word.bit (not b)) j lr)))
  less1 : ∀ b r → r < h → r + top h b < 2 ^ suc v
  less1 true  r lr = subst (r + h <_) (sym (dbl v)) (NP.+-monoˡ-< h lr)
  less1 false r lr = subst₂ _<_ (sym (NP.+-identityʳ r)) (sym (dbl v)) (NP.≤-trans lr (NP.m≤m+n h h))
  val : ∀ b r → + (r + top h (not b)) ℤ.- + h ≡ + r ℤ.- + top h b
  val true  r = cong (λ z → + z ℤ.- + h) (NP.+-identityʳ r)
  val false r = trans (ℤP.m-n≡m⊖n (r + h) h) (trans (ℤP.⊖-≥ (NP.m≤n+m h r)) (trans (cong +_ (NP.m+n∸n≡m r h)) (pos-diff r)))
  by : Halves h t → Word.sub w (Word.xor w t h) h ≡ mod2 w (signed (suc v) t)
  by (halves b r lr e) =
    trans (mod2--ˡ w (+ xorN t h) (+ h))
      (cong (mod2 w) (trans (cong (λ z → + xorN z h ℤ.- + h) e) (trans (cong (λ z → + z ℤ.- + h) (flip b r lr))
        (trans (val b r) (sym (trans (cong (signed (suc v)) e) (signed-top v b r lr)))))))
