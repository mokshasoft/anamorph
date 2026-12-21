-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# OPTIONS --safe #-}
-- Bits of a natural number: bit i of andN, orN and xorN is the operation on
-- bit i of each (Anamorph.Word computes them a bit at a time, with fuel),
-- and two numbers with the same bits are equal. So a law of the bitwise
-- operations is a law of Bool, at each bit. Also the bits of x mod 2^w,
-- x / 2^k and x * 2^k, and x < 2^w as its bits from w up being clear: what
-- the simplifier's mask and shift rules need (plan 0.16, section 2).
module Anamorph.Word.Bits where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; _xor_; not; if_then_else_; T)
open import Data.Bool.Properties as BP using ()
open import Data.Empty using (⊥-elim)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _∸_; _^_; _≤_; _<_; z≤n; s≤s; _<ᵇ_; _≡ᵇ_; _/_; _%_; NonZero)
open import Data.Nat.DivMod using (m≡m%n+[m/n]*n; m%n<n; +-distrib-/; m*n/n≡m; [m+kn]%n≡m%n; m<n⇒m/n≡0;
                                   m/n/o≡m/[n*o]; m%[n*o]/o≡m/o%n; m/n≤m; m<n⇒m%n≡m; n/1≡n; n%1≡0)
open import Data.Nat.Properties as NP using (m^n≢0; *-comm; +-comm; m+n≡0⇒m≡0; m+n≡0⇒n≡0; ≤-trans; ≤-refl;
                                            +-mono-<-≤; +-mono-≤-<; <-≤-trans; ≤-pred; n≤1+n)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (∃; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Anamorph.Word using (odd; bit; bitsOf; bitsAt; andN; orN; xorN; modulus; mod2; shiftRℕ)
open import Anamorph.Word.Laws using (mod2-<)

-- | Bit i of n.
bitAt : ℕ → ℕ → Bool
bitAt n zero    = odd n
bitAt n (suc i) = bitAt (n / 2) i

-- ---------------------------------------------------------------------------
-- Halving

bitN : Bool → ℕ
bitN b = if b then 1 else 0

-- (bit is Anamorph.Word's; the same)
bit≡ : ∀ b → bit b ≡ bitN b
bit≡ true  = refl
bit≡ false = refl

2*-/2 : ∀ r → (2 * r) / 2 ≡ r
2*-/2 r = trans (cong (_/ 2) (*-comm 2 r)) (m*n/n≡m r 2)

-- the bit, then twice the rest: halved, the rest; its low bit, the bit
half : ∀ b r → (bitN b + 2 * r) / 2 ≡ r
half false r = 2*-/2 r
half true  r = trans (+-distrib-/ 1 (2 * r) {2} (s≤s (s≤s z≤n′))) (2*-/2 r)
  where z≤n′ : (2 * r) % 2 ≤ 0
        z≤n′ = subst (_≤ 0) (sym (trans (cong (_% 2) (*-comm 2 r)) ([m+kn]%n≡m%n 0 r 2))) z≤n

low : ∀ b r → odd (bitN b + 2 * r) ≡ b
low b r = trans (cong (λ z → z ≡ᵇ 1) (trans (cong (λ z → (bitN b + z) % 2) (*-comm 2 r)) ([m+kn]%n≡m%n (bitN b) r 2)))
                (lowB b)
  where lowB : ∀ b → (bitN b % 2 ≡ᵇ 1) ≡ b
        lowB true  = refl
        lowB false = refl

-- | A number is its low bit and twice its half.
split : ∀ n → n ≡ bitN (odd n) + 2 * (n / 2)
split n = trans (m≡m%n+[m/n]*n n 2) (cong₂ _+_ (parity (n % 2) (m%n<n n 2)) (*-comm (n / 2) 2))
  where parity : ∀ r → r < 2 → r ≡ bitN (r ≡ᵇ 1)
        parity zero          _ = refl
        parity (suc zero)    _ = refl
        parity (suc (suc _)) (s≤s (s≤s ()))

bitAt-0 : ∀ i → bitAt 0 i ≡ false
bitAt-0 zero    = refl
bitAt-0 (suc i) = bitAt-0 i

-- ---------------------------------------------------------------------------
-- Two numbers with the same bits are one

-- (2 + m) / 2 = 1 + m / 2
step2 : ∀ m → suc (suc m) / 2 ≡ suc (m / 2)
step2 m = +-distrib-/ 2 m {2} (s≤s (≤-trans (≤-pred (m%n<n m 2)) (s≤s z≤n)))

-- | Halving a positive number makes it smaller.
sucHalf : ∀ m → suc m / 2 ≤ m
sucHalf zero          = z≤n
sucHalf (suc zero)    = s≤s z≤n
sucHalf (suc (suc m)) = subst (_≤ suc (suc m)) (sym (step2 (suc m))) (s≤s (≤-trans (sucHalf m) (n≤1+n m)))

half-≤ : ∀ k m → m ≤ suc k → m / 2 ≤ k
half-≤ k zero    _  = z≤n
half-≤ k (suc m) le = ≤-trans (sucHalf m) (≤-pred le)

private
  ext-k : ∀ k m n → m ≤ k → n ≤ k → (∀ i → bitAt m i ≡ bitAt n i) → m ≡ n
  ext-k zero    zero zero _ _ _ = refl
  ext-k (suc k) m n lm ln same =
    trans (split m) (trans (cong₂ (λ b h → bitN b + 2 * h) (same 0)
                                   (ext-k k (m / 2) (n / 2) (half-≤ k m lm) (half-≤ k n ln) (λ i → same (suc i))))
                           (sym (split n)))

bit-ext : ∀ m n → (∀ i → bitAt m i ≡ bitAt n i) → m ≡ n
bit-ext m n = ext-k (m + n) m n (NP.m≤m+n m n) (NP.m≤n+m n m)

bit-0 : ∀ n → (∀ i → bitAt n i ≡ false) → n ≡ 0
bit-0 n clear = bit-ext n 0 (λ i → trans (clear i) (sym (bitAt-0 i)))

-- ---------------------------------------------------------------------------
-- andN, orN, xorN: bit by bit

private
  halves< : ∀ x y → 0 < x + y → x / 2 + y / 2 < x + y
  halves< zero    zero    ()
  halves< zero    (suc y) _ = s≤s (sucHalf y)
  halves< (suc x) y _ = +-mono-<-≤ (s≤s (sucHalf x)) (m/n≤m y 2)

  bitsAt-bit : ∀ (f : Bool → Bool → Bool) → f false false ≡ false →
               ∀ k x y s → x + y ≡ s → x + y ≤ suc k → ∀ i → bitAt (bitsAt f k x y s) i ≡ f (bitAt x i) (bitAt y i)
  bitsOf-bit′ : ∀ (f : Bool → Bool → Bool) → f false false ≡ false →
                ∀ k x y → x + y ≤ k → ∀ i → bitAt (bitsOf f k x y) i ≡ f (bitAt x i) (bitAt y i)

  bitsOf-bit′ f ff zero zero zero _ i = trans (bitAt-0 i) (sym (trans (cong₂ f (bitAt-0 i) (bitAt-0 i)) ff))
  bitsOf-bit′ f ff zero zero (suc y) () i
  bitsOf-bit′ f ff zero (suc x) y () i
  bitsOf-bit′ f ff (suc k) x y le i = bitsAt-bit f ff k x y (x + y) refl le i

  bitsAt-bit f ff k x y zero eq _ i =
    trans (bitAt-0 i) (sym (trans (cong₂ f (cong (λ z → bitAt z i) (m+n≡0⇒m≡0 x eq))
                                          (cong (λ z → bitAt z i) (m+n≡0⇒n≡0 x eq)))
                                   (trans (cong₂ f (bitAt-0 i) (bitAt-0 i)) ff)))
  bitsAt-bit f ff k x y (suc s) eq le zero =
    trans (cong odd (cong (λ z → z + 2 * bitsOf f k (x / 2) (y / 2)) (bit≡ (f (odd x) (odd y)))))
          (low (f (odd x) (odd y)) (bitsOf f k (x / 2) (y / 2)))
  bitsAt-bit f ff k x y (suc s) eq le (suc i) =
    trans (cong (λ z → bitAt z i)
                (trans (cong (λ z → (z + 2 * bitsOf f k (x / 2) (y / 2)) / 2) (bit≡ (f (odd x) (odd y))))
                       (half (f (odd x) (odd y)) (bitsOf f k (x / 2) (y / 2)))))
          (bitsOf-bit′ f ff k (x / 2) (y / 2)
             (≤-pred (<-≤-trans (halves< x y (subst (0 <_) (sym eq) (s≤s z≤n))) le)) i)

andN-bit : ∀ m n i → bitAt (andN m n) i ≡ (bitAt m i ∧ bitAt n i)
andN-bit m n i = bitsOf-bit′ _∧_ refl (m + n) m n ≤-refl i

orN-bit : ∀ m n i → bitAt (orN m n) i ≡ (bitAt m i ∨ bitAt n i)
orN-bit m n i = bitsOf-bit′ _∨_ refl (m + n) m n ≤-refl i

xorN-bit : ∀ m n i → bitAt (xorN m n) i ≡ (bitAt m i xor bitAt n i)
xorN-bit m n i = bitsOf-bit′ _xor_ refl (m + n) m n ≤-refl i

-- ---------------------------------------------------------------------------
-- Powers of two

-- | x / 2^k: the bits from k up.
div-bit : ∀ k x i → bitAt (shiftRℕ x k) i ≡ bitAt x (k + i)
div-bit zero    x i = cong (λ z → bitAt z i) (n/1≡n x)
div-bit (suc k) x i =
  trans (cong (λ z → bitAt z i) (sym (m/n/o≡m/[n*o] x 2 (2 ^ k) ⦃ _ ⦄ ⦃ m^n≢0 2 k ⦄ ⦃ m^n≢0 2 (suc k) ⦄)))
        (div-bit k (x / 2) i)

-- the same number, divided by
%-cong : ∀ x {d e} .⦃ _ : NonZero d ⦄ .⦃ _ : NonZero e ⦄ → d ≡ e → x % d ≡ x % e
%-cong x refl = refl

-- x mod 2^(w+1), halved, is x halved mod 2^w; its low bit is x's
mod2-half : ∀ x w → (x % 2 ^ suc w) ⦃ m^n≢0 2 (suc w) ⦄ / 2 ≡ ((x / 2) % 2 ^ w) ⦃ m^n≢0 2 w ⦄
mod2-half x w =
  trans (cong (_/ 2) (%-cong x ⦃ m^n≢0 2 (suc w) ⦄ ⦃ NP.m*n≢0 (2 ^ w) 2 ⦃ m^n≢0 2 w ⦄ ⦄ (*-comm 2 (2 ^ w))))
        (m%[n*o]/o≡m/o%n x (2 ^ w) 2 ⦃ m^n≢0 2 w ⦄ ⦃ _ ⦄ ⦃ NP.m*n≢0 (2 ^ w) 2 ⦃ m^n≢0 2 w ⦄ ⦄)

mod2-low : ∀ x w → odd ((x % 2 ^ suc w) ⦃ m^n≢0 2 (suc w) ⦄) ≡ odd x
mod2-low x w = cong (λ z → z ≡ᵇ 1) (sym (trans (cong (_% 2) (m≡m%n+[m/n]*n x (2 ^ suc w) ⦃ m^n≢0 2 (suc w) ⦄))
  (trans (cong (λ z → ((x % 2 ^ suc w) ⦃ m^n≢0 2 (suc w) ⦄ + z) % 2) (rearr x w))
         ([m+kn]%n≡m%n ((x % 2 ^ suc w) ⦃ m^n≢0 2 (suc w) ⦄) ((x / 2 ^ suc w) ⦃ m^n≢0 2 (suc w) ⦄ * 2 ^ w) 2))))
  where rearr : ∀ x w → (x / 2 ^ suc w) ⦃ m^n≢0 2 (suc w) ⦄ * 2 ^ suc w ≡ (x / 2 ^ suc w) ⦃ m^n≢0 2 (suc w) ⦄ * 2 ^ w * 2
        rearr x w = trans (cong ((x / 2 ^ suc w) ⦃ m^n≢0 2 (suc w) ⦄ *_) (*-comm 2 (2 ^ w)))
                          (sym (NP.*-assoc ((x / 2 ^ suc w) ⦃ m^n≢0 2 (suc w) ⦄) (2 ^ w) 2))

-- | x mod 2^w: the bits below w.
mod-bit : ∀ w x i → bitAt (mod2 w (+ x)) i ≡ (bitAt x i ∧ (i <ᵇ w))
mod-bit zero    x i = trans (cong (λ z → bitAt z i) (n%1≡0 x)) (trans (bitAt-0 i) (sym (BP.∧-zeroʳ (bitAt x i))))
mod-bit (suc w) x zero = trans (mod2-low x w) (sym (BP.∧-identityʳ (odd x)))
mod-bit (suc w) x (suc i) =
  trans (cong (λ z → bitAt z i) (mod2-half x w)) (mod-bit w (x / 2) i)

twice : ∀ x k → x * 2 ^ suc k ≡ 2 * (x * 2 ^ k)
twice x k = trans (sym (NP.*-assoc x 2 (2 ^ k)))
                  (trans (cong (_* 2 ^ k) (*-comm x 2)) (NP.*-assoc 2 x (2 ^ k)))

-- | x * 2^k: the bits of x, k up.
mul-bit : ∀ k x i → bitAt (x * 2 ^ k) i ≡ (if i <ᵇ k then false else bitAt x (i ∸ k))
mul-bit zero    x i = cong (λ z → bitAt z i) (NP.*-identityʳ x)
mul-bit (suc k) x zero = trans (cong odd (twice x k)) (low false (x * 2 ^ k))
mul-bit (suc k) x (suc i) =
  trans (cong (λ z → bitAt z i) (trans (cong (_/ 2) (twice x k)) (2*-/2 (x * 2 ^ k)))) (mul-bit k x i)

-- | Below 2^w: no bit from w up.
below-bit : ∀ w x j → x < 2 ^ w → bitAt x (w + j) ≡ false
below-bit w x j lt =
  trans (sym (div-bit w x j))
        (trans (cong (λ z → bitAt z j) (m<n⇒m/n≡0 ⦃ m^n≢0 2 w ⦄ lt)) (bitAt-0 j))

-- i is below w, or w + j
below-or : ∀ w i → (i <ᵇ w) ≡ true ⊎ ∃ λ j → i ≡ w + j
below-or zero    i       = inj₂ (i , refl)
below-or (suc w) zero    = inj₁ refl
below-or (suc w) (suc i) = mapS (below-or w i)
  where mapS : (i <ᵇ w) ≡ true ⊎ ∃ (λ j → i ≡ w + j) → (suc i <ᵇ suc w) ≡ true ⊎ ∃ (λ j → suc i ≡ suc w + j)
        mapS (inj₁ p)       = inj₁ p
        mapS (inj₂ (j , e)) = inj₂ (j , cong suc e)

-- | No bit from w up: below 2^w.
bit-below : ∀ w x → (∀ j → bitAt x (w + j) ≡ false) → x < 2 ^ w
bit-below w x clear = subst (_< 2 ^ w) (bit-ext (mod2 w (+ x)) x same) (mod2-< w (+ x))
  where same : ∀ i → bitAt (mod2 w (+ x)) i ≡ bitAt x i
        same i = trans (mod-bit w x i) (by (below-or w i))
          where by : (i <ᵇ w) ≡ true ⊎ ∃ (λ j → i ≡ w + j) → (bitAt x i ∧ (i <ᵇ w)) ≡ bitAt x i
                by (inj₁ p) = trans (cong (bitAt x i ∧_) p) (BP.∧-identityʳ (bitAt x i))
                by (inj₂ (j , refl)) = trans (cong (_∧ ((w + j) <ᵇ w)) (clear j)) (sym (clear j))
