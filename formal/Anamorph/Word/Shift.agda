-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# OPTIONS --safe #-}
--
-- Shifts at w bits as the simplifier's rules use them:
-- a count of 0, two shifts one way, a shift and a product, a shift
-- through & and |, and a value shifted up and down again, where no bit is
-- lost at the top and where some are.
module Anamorph.Word.Shift where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; if_then_else_; T)
import Data.Bool.Properties as BP
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ℤP
open import Data.Integer.DivMod using (_/ℕ_; _%ℕ_; n%ℕd<d; a≡a%ℕn+[a/ℕn]*n)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _∸_; _^_; _≤_; _<_; z≤n; s≤s; _<ᵇ_; _/_; NonZero)
open import Data.Nat.DivMod using (n/1≡n; m*n/n≡m; m*n/o*n≡m/o; m/n/o≡m/[n*o]; m<n⇒m/n≡0; /-congˡ)
import Data.Nat.Properties as NP
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Anamorph.Word using (mod2; modulus; shl; shr; sar; shiftRℕ; shiftRℤ; signed; andN; orN)
open import Anamorph.Word.Laws using (mod2-id; mod2-0; mod2-signed)
open import Anamorph.Word.Arith using (mod2-*ˡ; mod2-*ʳ)
open import Anamorph.Word.Bits using (bitAt; bit-ext; bitAt-0; andN-bit; orN-bit; mod-bit; mul-bit; div-bit)
open import Anamorph.Word.BitLaws using (ones-bit)
open import Anamorph.Word.Ring using (shl-mul; <ᵇ-false)

-- ---------------------------------------------------------------------------
-- Small things

T⇒≡ : ∀ {b} → T b → b ≡ true
T⇒≡ {true} _ = refl

<ᵇ-true : ∀ {i n} → i < n → (i <ᵇ n) ≡ true
<ᵇ-true lt = T⇒≡ (NP.<⇒<ᵇ lt)

<ᵇ-T : ∀ i n → (i <ᵇ n) ≡ true → i < n
<ᵇ-T i n e = NP.<ᵇ⇒< i n (subst T (sym e) tt)

<ᵇ-F : ∀ {W i} → W ≤ i → (i <ᵇ W) ≡ false
<ᵇ-F {zero}  _         = refl
<ᵇ-F {suc W} (s≤s le) = <ᵇ-F {W} le

if-t : ∀ {A : Set} {b} {x y : A} → b ≡ true → (if b then x else y) ≡ x
if-t refl = refl

if-f : ∀ {A : Set} {b} {x y : A} → b ≡ false → (if b then x else y) ≡ y
if-f refl = refl

lt1 : ∀ {n} → n < 1 → n ≡ 0
lt1 (s≤s z≤n) = refl

divEq : ∀ m {a b} .⦃ _ : NonZero a ⦄ .⦃ _ : NonZero b ⦄ → a ≡ b → m / a ≡ m / b
divEq m refl = refl

-- ---------------------------------------------------------------------------
-- A count of 0

shl-0 : ∀ W x → 0 < W → x < 2 ^ W → shl W x 0 ≡ x
shl-0 (suc W) x _ lt = trans (cong (λ z → mod2 (suc W) (+ z)) (NP.*-identityʳ x)) (mod2-id (suc W) lt)

shr-0 : ∀ W x → 0 < W → shr W x 0 ≡ x
shr-0 (suc W) x _ = n/1≡n x

divℕ1 : ∀ z → (z /ℕ 1) ≡ z
divℕ1 z = sym (trans (a≡a%ℕn+[a/ℕn]*n z 1)
  (trans (cong (λ r → + r ℤ.+ (z /ℕ 1) ℤ.* + 1) (lt1 (n%ℕd<d z 1)))
    (trans (ℤP.+-identityˡ ((z /ℕ 1) ℤ.* + 1)) (ℤP.*-identityʳ (z /ℕ 1)))))

sar-0 : ∀ W x → 0 < W → x < 2 ^ W → sar W x 0 ≡ x
sar-0 (suc W) x _ lt =
  trans (cong (mod2 (suc W)) (divℕ1 (signed (suc W) x))) (trans (mod2-signed {suc W} {suc W} NP.≤-refl x) (mod2-id (suc W) lt))

-- ---------------------------------------------------------------------------
-- A shift left, a product

shl-bit : ∀ W y n i → bitAt (shl W y n) i ≡ ((if i <ᵇ n then false else bitAt y (i ∸ n)) ∧ (i <ᵇ W))
shl-bit W y n i =
  trans (cong (λ z → bitAt z i) (shl-mul W y n)) (trans (mod-bit W (y * 2 ^ n) i) (cong (_∧ (i <ᵇ W)) (mul-bit n y i)))

shl-zero : ∀ W m → shl W 0 m ≡ 0
shl-zero W m = trans (shl-mul W 0 m) (mod2-0 W)

-- (x * k) << n  is  x * (k * 2^n)
shlMul : ∀ W x k n → shl W (mod2 W (+ x ℤ.* + k)) n ≡ mod2 W (+ x ℤ.* + mod2 W (+ k ℤ.* + (2 ^ n)))
shlMul W x k n =
  trans (shl-mul W (mod2 W (+ x ℤ.* + k)) n)
    (trans (cong (mod2 W) (ℤP.pos-* (mod2 W (+ x ℤ.* + k)) (2 ^ n)))
      (trans (mod2-*ˡ W (+ x ℤ.* + k) (+ (2 ^ n)))
        (trans (cong (mod2 W) (ℤP.*-assoc (+ x) (+ k) (+ (2 ^ n)))) (sym (mod2-*ʳ W (+ x) (+ k ℤ.* + (2 ^ n)))))))

-- (x << k) << n  is  x << (k + n)
shlShl : ∀ W x k n → shl W (shl W x k) n ≡ shl W x (k + n)
shlShl W x k n =
  trans (shl-mul W (shl W x k) n)
    (trans (cong (λ z → mod2 W (+ (z * 2 ^ n))) (shl-mul W x k))
      (trans (cong (mod2 W) (ℤP.pos-* (mod2 W (+ (x * 2 ^ k))) (2 ^ n)))
        (trans (mod2-*ˡ W (+ (x * 2 ^ k)) (+ (2 ^ n)))
          (trans (cong (mod2 W) (sym (ℤP.pos-* (x * 2 ^ k) (2 ^ n))))
            (trans (cong (λ z → mod2 W (+ z)) (trans (NP.*-assoc x (2 ^ k) (2 ^ n)) (cong (λ z → x * z) (sym (NP.^-distribˡ-+-* 2 k n)))))
              (sym (shl-mul W x (k + n))))))))

-- (x >> k) >> n  is  x >> (k + n), where k + n < W
shrShr : ∀ W x k n → k + n < W → shr W (shr W x k) n ≡ shr W x (k + n)
shrShr W x k n lt =
  trans (cong (λ z → shr W z n) (if-t (<ᵇ-true (NP.≤-<-trans (NP.m≤m+n k n) lt))))
    (trans (if-t (<ᵇ-true (NP.≤-<-trans (NP.m≤n+m n k) lt)))
      (trans (m/n/o≡m/[n*o] x (2 ^ k) (2 ^ n) ⦃ NP.m^n≢0 2 k ⦄ ⦃ NP.m^n≢0 2 n ⦄ ⦃ NP.m*n≢0 (2 ^ k) (2 ^ n) ⦃ NP.m^n≢0 2 k ⦄ ⦃ NP.m^n≢0 2 n ⦄ ⦄)
        (trans (divEq x ⦃ NP.m*n≢0 (2 ^ k) (2 ^ n) ⦃ NP.m^n≢0 2 k ⦄ ⦃ NP.m^n≢0 2 n ⦄ ⦄ ⦃ NP.m^n≢0 2 (k + n) ⦄ (sym (NP.^-distribˡ-+-* 2 k n)))
          (sym (if-t (<ᵇ-true lt))))))

-- ---------------------------------------------------------------------------
-- (x >> n) << n: x with its low n bits cleared

mask-bit : ∀ W n i → bitAt (andN (2 ^ W ∸ 1) ((2 ^ W ∸ 1) * 2 ^ n)) i ≡ ((i <ᵇ W) ∧ (if i <ᵇ n then false else ((i ∸ n) <ᵇ W)))
mask-bit W n i =
  trans (andN-bit (2 ^ W ∸ 1) ((2 ^ W ∸ 1) * 2 ^ n) i)
    (cong₂ _∧_ (ones-bit W i) (trans (mul-bit n (2 ^ W ∸ 1) i) (cong (λ z → if i <ᵇ n then false else z) (ones-bit W (i ∸ n)))))

key0 : ∀ a {s b c t} → (a ≡ false → (s ∧ c) ≡ (b ∧ (c ∧ t))) →
       ((if a then false else s) ∧ c) ≡ (b ∧ (c ∧ (if a then false else t)))
key0 true  {s} {b} {c} _ = sym (trans (cong (b ∧_) (BP.∧-zeroʳ c)) (BP.∧-zeroʳ b))
key0 false h = h refl

cT : ∀ b c t → (c ≡ true → t ≡ true) → (b ∧ c) ≡ (b ∧ (c ∧ t))
cT b true  t h = cong (b ∧_) (sym (h refl))
cT b false t h = refl

hiT : ∀ W x n i → (n <ᵇ W) ≡ true → n ≤ i →
      (bitAt (shr W x n) (i ∸ n) ∧ (i <ᵇ W)) ≡ (bitAt x i ∧ ((i <ᵇ W) ∧ ((i ∸ n) <ᵇ W)))
hiT W x n i e le =
  trans (cong (λ z → bitAt z (i ∸ n) ∧ (i <ᵇ W)) (if-t e))
    (trans (cong (_∧ (i <ᵇ W)) (trans (div-bit n x (i ∸ n)) (cong (bitAt x) (NP.m+[n∸m]≡n le))))
      (cT (bitAt x i) (i <ᵇ W) ((i ∸ n) <ᵇ W) (λ c → <ᵇ-true (NP.≤-<-trans (NP.m∸n≤m i n) (<ᵇ-T i W c)))))

hiF : ∀ W x n i → (n <ᵇ W) ≡ false → n ≤ i →
      (bitAt (shr W x n) (i ∸ n) ∧ (i <ᵇ W)) ≡ (bitAt x i ∧ ((i <ᵇ W) ∧ ((i ∸ n) <ᵇ W)))
hiF W x n i e le =
  trans (cong (λ z → bitAt z (i ∸ n) ∧ (i <ᵇ W)) (if-f e))
    (trans (cong (_∧ (i <ᵇ W)) (bitAt-0 (i ∸ n)))
      (sym (trans (cong (λ z → bitAt x i ∧ (z ∧ ((i ∸ n) <ᵇ W))) (<ᵇ-F (NP.≤-trans (<ᵇ-false n W e) le)))
                  (BP.∧-zeroʳ (bitAt x i)))))

hi′ : ∀ W x n i b → (n <ᵇ W) ≡ b → n ≤ i →
      (bitAt (shr W x n) (i ∸ n) ∧ (i <ᵇ W)) ≡ (bitAt x i ∧ ((i <ᵇ W) ∧ ((i ∸ n) <ᵇ W)))
hi′ W x n i true  e le = hiT W x n i e le
hi′ W x n i false e le = hiF W x n i e le

shlShr : ∀ W x n → shl W (shr W x n) n ≡ andN x (andN (2 ^ W ∸ 1) ((2 ^ W ∸ 1) * 2 ^ n))
shlShr W x n =
  bit-ext (shl W (shr W x n) n) (andN x (andN (2 ^ W ∸ 1) ((2 ^ W ∸ 1) * 2 ^ n))) (λ i →
    trans (shl-bit W (shr W x n) n i)
      (trans (key0 (i <ᵇ n) {bitAt (shr W x n) (i ∸ n)} {bitAt x i} {i <ᵇ W} {(i ∸ n) <ᵇ W} (λ e → hi′ W x n i (n <ᵇ W) refl (<ᵇ-false i n e)))
        (sym (trans (andN-bit x (andN (2 ^ W ∸ 1) ((2 ^ W ∸ 1) * 2 ^ n)) i) (cong (bitAt x i ∧_) (mask-bit W n i))))))

-- ---------------------------------------------------------------------------
-- A shift through & and |: (x & p) << n  is  (x << n) & (p << n)

pmask-bit : ∀ W p n i → bitAt (andN (p * 2 ^ n) (2 ^ W ∸ 1)) i ≡ ((if i <ᵇ n then false else bitAt p (i ∸ n)) ∧ (i <ᵇ W))
pmask-bit W p n i = trans (andN-bit (p * 2 ^ n) (2 ^ W ∸ 1) i) (cong₂ _∧_ (mul-bit n p i) (ones-bit W i))

dist∧ : ∀ a s t c → ((if a then false else (s ∧ t)) ∧ c) ≡ (((if a then false else s) ∧ c) ∧ ((if a then false else t) ∧ c))
dist∧ true  s     t     c     = refl
dist∧ false true  true  true  = refl
dist∧ false true  true  false = refl
dist∧ false true  false true  = refl
dist∧ false true  false false = refl
dist∧ false false true  true  = refl
dist∧ false false true  false = refl
dist∧ false false false true  = refl
dist∧ false false false false = refl

dist∨ : ∀ a s t c → ((if a then false else (s ∨ t)) ∧ c) ≡ (((if a then false else s) ∧ c) ∨ ((if a then false else t) ∧ c))
dist∨ true  s     t     c     = refl
dist∨ false true  true  true  = refl
dist∨ false true  true  false = refl
dist∨ false true  false true  = refl
dist∨ false true  false false = refl
dist∨ false false true  true  = refl
dist∨ false false true  false = refl
dist∨ false false false true  = refl
dist∨ false false false false = refl

shlAnd : ∀ W x p n → shl W (andN x p) n ≡ andN (shl W x n) (andN (p * 2 ^ n) (2 ^ W ∸ 1))
shlAnd W x p n =
  bit-ext (shl W (andN x p) n) (andN (shl W x n) (andN (p * 2 ^ n) (2 ^ W ∸ 1))) (λ i →
    trans (shl-bit W (andN x p) n i)
      (trans (cong (λ z → (if i <ᵇ n then false else z) ∧ (i <ᵇ W)) (andN-bit x p (i ∸ n)))
        (trans (dist∧ (i <ᵇ n) (bitAt x (i ∸ n)) (bitAt p (i ∸ n)) (i <ᵇ W))
          (sym (trans (andN-bit (shl W x n) (andN (p * 2 ^ n) (2 ^ W ∸ 1)) i)
                      (cong₂ _∧_ (shl-bit W x n i) (pmask-bit W p n i)))))))

shlOr : ∀ W x p n → shl W (orN x p) n ≡ orN (shl W x n) (andN (p * 2 ^ n) (2 ^ W ∸ 1))
shlOr W x p n =
  bit-ext (shl W (orN x p) n) (orN (shl W x n) (andN (p * 2 ^ n) (2 ^ W ∸ 1))) (λ i →
    trans (shl-bit W (orN x p) n i)
      (trans (cong (λ z → (if i <ᵇ n then false else z) ∧ (i <ᵇ W)) (orN-bit x p (i ∸ n)))
        (trans (dist∨ (i <ᵇ n) (bitAt x (i ∸ n)) (bitAt p (i ∸ n)) (i <ᵇ W))
          (sym (trans (orN-bit (shl W x n) (andN (p * 2 ^ n) (2 ^ W ∸ 1)) i)
                      (cong₂ _∨_ (shl-bit W x n i) (pmask-bit W p n i)))))))

-- ---------------------------------------------------------------------------
-- (x << k) >> n, where x < 2^bb and bb + k ≤ W: no bit is lost at the top

exactShl : ∀ W x k bb → x < 2 ^ bb → bb + k ≤ W → shl W x k ≡ x * 2 ^ k
exactShl W x k bb lt le =
  trans (shl-mul W x k)
    (mod2-id W (NP.<-≤-trans (NP.*-monoˡ-< (2 ^ k) ⦃ NP.m^n≢0 2 k ⦄ lt)
                             (subst (_≤ 2 ^ W) (NP.^-distribˡ-+-* 2 bb k) (NP.^-monoʳ-≤ 2 le))))

-- (where the shift up reaches the top: x is 0)
bb0 : ∀ {x bb k n W} → x < 2 ^ bb → bb + k ≤ W → W ≤ n → n ≤ k → x ≡ 0
bb0 {x} {bb} {k} lt le1 le2 le3 =
  lt1 (subst (λ b → x < 2 ^ b) (NP.n≤0⇒n≡0 (NP.+-cancelʳ-≤ k bb 0 (NP.≤-trans le1 (NP.≤-trans le2 le3)))) lt)

shrShl-le′ : ∀ W x k n bb b → (n <ᵇ W) ≡ b → x < 2 ^ bb → bb + k ≤ W → n ≤ k → shr W (shl W x k) n ≡ shl W x (k ∸ n)
shrShl-le′ W x k n bb true e lt le nk =
  trans (cong (λ z → shr W z n) (exactShl W x k bb lt le))
    (trans (if-t e)
      (trans (/-congˡ ⦃ NP.m^n≢0 2 n ⦄
               (trans (cong (λ z → x * z) (trans (cong (2 ^_) (sym (NP.m∸n+n≡m nk))) (NP.^-distribˡ-+-* 2 (k ∸ n) n)))
                      (sym (NP.*-assoc x (2 ^ (k ∸ n)) (2 ^ n)))))
        (trans (m*n/n≡m (x * 2 ^ (k ∸ n)) (2 ^ n) ⦃ NP.m^n≢0 2 n ⦄)
          (sym (exactShl W x (k ∸ n) bb lt (NP.≤-trans (NP.+-monoʳ-≤ bb (NP.m∸n≤m k n)) le))))))
shrShl-le′ W x k n bb false e lt le nk =
  trans (if-f e) (sym (trans (cong (λ z → shl W z (k ∸ n)) (bb0 lt le (<ᵇ-false n W e) nk)) (shl-zero W (k ∸ n))))

shrShl-le : ∀ W x k n bb → x < 2 ^ bb → bb + k ≤ W → n ≤ k → shr W (shl W x k) n ≡ shl W x (k ∸ n)
shrShl-le W x k n bb lt le nk = shrShl-le′ W x k n bb (n <ᵇ W) refl lt le nk

gtF : ∀ W x k n bb c → ((n ∸ k) <ᵇ W) ≡ c → x < 2 ^ bb → bb ≤ n ∸ k → 0 ≡ shr W x (n ∸ k)
gtF W x k n bb true  e lt le =
  sym (trans (if-t e) (m<n⇒m/n≡0 ⦃ NP.m^n≢0 2 (n ∸ k) ⦄ (NP.<-≤-trans lt (NP.^-monoʳ-≤ 2 le))))
gtF W x k n bb false e _ _ = sym (if-f e)

shrShl-gt′ : ∀ W x k n bb b → (n <ᵇ W) ≡ b → x < 2 ^ bb → bb + k ≤ W → k < n → shr W (shl W x k) n ≡ shr W x (n ∸ k)
shrShl-gt′ W x k n bb true e lt le kn =
  trans (cong (λ z → shr W z n) (exactShl W x k bb lt le))
    (trans (if-t e)
      (trans (divEq (x * 2 ^ k) ⦃ NP.m^n≢0 2 n ⦄ ⦃ NP.m*n≢0 (2 ^ (n ∸ k)) (2 ^ k) ⦃ NP.m^n≢0 2 (n ∸ k) ⦄ ⦃ NP.m^n≢0 2 k ⦄ ⦄
               (trans (cong (2 ^_) (sym (NP.m∸n+n≡m (NP.<⇒≤ kn)))) (NP.^-distribˡ-+-* 2 (n ∸ k) k)))
        (trans (m*n/o*n≡m/o x (2 ^ k) (2 ^ (n ∸ k)) ⦃ NP.m^n≢0 2 (n ∸ k) ⦄ ⦃ NP.m*n≢0 (2 ^ (n ∸ k)) (2 ^ k) ⦃ NP.m^n≢0 2 (n ∸ k) ⦄ ⦃ NP.m^n≢0 2 k ⦄ ⦄)
          (sym (if-t (<ᵇ-true (NP.≤-<-trans (NP.m∸n≤m n k) (<ᵇ-T n W e))))))))
shrShl-gt′ W x k n bb false e lt le kn =
  trans (if-f e)
    (gtF W x k n bb ((n ∸ k) <ᵇ W) refl lt
      (NP.+-cancelʳ-≤ k bb (n ∸ k)
        (subst (bb + k ≤_) (sym (NP.m∸n+n≡m (NP.<⇒≤ kn))) (NP.≤-trans le (<ᵇ-false n W e)))))

shrShl-gt : ∀ W x k n bb → x < 2 ^ bb → bb + k ≤ W → k < n → shr W (shl W x k) n ≡ shr W x (n ∸ k)
shrShl-gt W x k n bb lt le kn = shrShl-gt′ W x k n bb (n <ᵇ W) refl lt le kn

-- ---------------------------------------------------------------------------
-- (x << k) >> n with any x: one shift, and its low W - n bits

<ᵇ-∸ : ∀ n i W → ((n + i) <ᵇ W) ≡ (i <ᵇ (W ∸ n))
<ᵇ-∸ zero    i W       = refl
<ᵇ-∸ (suc n) i zero    = refl
<ᵇ-∸ (suc n) i (suc W) = <ᵇ-∸ n i W

-- (the bit asked for, counted from either end of the difference)
ifLe : ∀ x i {k n} → n ≤ k →
       (if (n + i) <ᵇ k then false else bitAt x ((n + i) ∸ k)) ≡ (if i <ᵇ (k ∸ n) then false else bitAt x (i ∸ (k ∸ n)))
ifLe x i z≤n      = refl
ifLe x i (s≤s le) = ifLe x i le

ifGt : ∀ x i {k n} → k ≤ n → (if (n + i) <ᵇ k then false else bitAt x ((n + i) ∸ k)) ≡ bitAt x ((n ∸ k) + i)
ifGt x i z≤n      = refl
ifGt x i (s≤s le) = ifGt x i le

∧-in : ∀ b c d → (d ≡ true → c ≡ true) → (b ∧ d) ≡ ((b ∧ c) ∧ d)
∧-in b c true  h = trans (cong (b ∧_) (sym (h refl))) (sym (BP.∧-identityʳ (b ∧ c)))
∧-in b c false _ = trans (BP.∧-zeroʳ b) (sym (BP.∧-zeroʳ (b ∧ c)))

updown-bit : ∀ W x k n i → n < W →
             bitAt (shr W (shl W x k) n) i ≡ ((if (n + i) <ᵇ k then false else bitAt x ((n + i) ∸ k)) ∧ (i <ᵇ (W ∸ n)))
updown-bit W x k n i lt =
  trans (cong (λ z → bitAt z i) (if-t (<ᵇ-true lt)))
    (trans (div-bit n (shl W x k) i)
      (trans (shl-bit W x k (n + i)) (cong ((if (n + i) <ᵇ k then false else bitAt x ((n + i) ∸ k)) ∧_) (<ᵇ-∸ n i W))))

shrShlM-le : ∀ W x k n → n < W → n ≤ k → shr W (shl W x k) n ≡ andN (shl W x (k ∸ n)) (2 ^ (W ∸ n) ∸ 1)
shrShlM-le W x k n lt le =
  bit-ext (shr W (shl W x k) n) (andN (shl W x (k ∸ n)) (2 ^ (W ∸ n) ∸ 1)) (λ i →
    trans (updown-bit W x k n i lt)
      (trans (cong (_∧ (i <ᵇ (W ∸ n))) (ifLe x i le))
        (trans (∧-in (if i <ᵇ (k ∸ n) then false else bitAt x (i ∸ (k ∸ n))) (i <ᵇ W) (i <ᵇ (W ∸ n))
                     (λ e → <ᵇ-true (NP.<-≤-trans (<ᵇ-T i (W ∸ n) e) (NP.m∸n≤m W n))))
          (sym (trans (andN-bit (shl W x (k ∸ n)) (2 ^ (W ∸ n) ∸ 1) i) (cong₂ _∧_ (shl-bit W x (k ∸ n) i) (ones-bit (W ∸ n) i)))))))

shrShlM-gt : ∀ W x k n → n < W → k < n → shr W (shl W x k) n ≡ andN (shr W x (n ∸ k)) (2 ^ (W ∸ n) ∸ 1)
shrShlM-gt W x k n lt kn =
  bit-ext (shr W (shl W x k) n) (andN (shr W x (n ∸ k)) (2 ^ (W ∸ n) ∸ 1)) (λ i →
    trans (updown-bit W x k n i lt)
      (trans (cong (_∧ (i <ᵇ (W ∸ n))) (ifGt x i (NP.<⇒≤ kn)))
        (sym (trans (andN-bit (shr W x (n ∸ k)) (2 ^ (W ∸ n) ∸ 1) i)
          (cong₂ _∧_ (trans (cong (λ z → bitAt z i) (if-t (<ᵇ-true (NP.≤-<-trans (NP.m∸n≤m n k) lt)))) (div-bit (n ∸ k) x i))
                     (ones-bit (W ∸ n) i))))))
