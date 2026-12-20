{-# OPTIONS --safe #-}
-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- Laws of the words (Anamorph.Word) that the simplifier's rules need: what
-- every operation gives is a word of its width, a word is its own residue,
-- and the width rules of core/Disasm/IR/Typed/Simplify.hs (a ZExt, SExt or
-- Trunc of another) keep the value, at every width.
module Anamorph.Word.Laws where

open import Anamorph.Word
open import Anamorph.Word.Residue using (%ℕ--kd; %ℕ-+ℤkd; negRes; negRes-%ℕ)
open import Data.Bool.Base using (true; false; T; if_then_else_)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; _⊖_)
open import Data.Integer.DivMod using (n%ℕd<d; a≡a%ℕn+[a/ℕn]*n)
import Data.Integer.Properties as ℤP
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_; _^_; _<_; _≤_; _<ᵇ_; _+_; _*_; _%_; _/_; z≤n; s≤s)
open import Data.Nat.DivMod using (m<n⇒m%n≡m; m≡m%n+[m/n]*n; [m+kn]%n≡m%n)
open import Data.Nat.Properties
  using (m^n≢0; ^-monoʳ-≤; <⇒<ᵇ; <-≤-trans; ≤-trans; ≤-refl; ^-distribˡ-+-*; m∸n+n≡m; *-assoc;
         <⇒≤; ≮⇒≥; m∸[m∸n]≡n; m+n∸m≡n; m∸n≤m; ≤-<-trans; ∸-monoʳ-≤; ∸-suc; ≤⇒≯; <ᵇ⇒<;
         m≤m+n; m<m+n; m^n>0; +-identityʳ; n≤1+n; *-identityʳ; *-zeroʳ)
open import Data.Empty using (⊥-elim)
open import Data.Unit.Base using (tt)
open import Data.Integer.Properties using ([+m]-[+n]≡m⊖n; ⊖-<)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

-- ---------------------------------------------------------------------------
-- Words are below 2^w, and their own residue

mod2-< : ∀ w z → mod2 w z < modulus w
mod2-< w z = n%ℕd<d z (modulus w) ⦃ m^n≢0 2 w ⦄

mod2-id : ∀ w {x} → x < modulus w → mod2 w (+ x) ≡ x
mod2-id w lt = m<n⇒m%n≡m ⦃ m^n≢0 2 w ⦄ lt

-- 2^u ≤ 2^w for u ≤ w: a word of u bits is one of w bits.
modulus-mono : ∀ {u w} → u ≤ w → modulus u ≤ modulus w
modulus-mono u≤w = ^-monoʳ-≤ 2 u≤w

widen : ∀ {u w x} → u ≤ w → x < modulus u → x < modulus w
widen u≤w lt = <-≤-trans lt (modulus-mono u≤w)

-- ---------------------------------------------------------------------------
-- Residues of residues: x mod 2^v mod 2^w is x mod 2^w, for w ≤ v.

-- m % (k * d) % d ≡ m % d.
%-of-multiple : ∀ m k d .⦃ _ : ℕ.NonZero d ⦄ .⦃ _ : ℕ.NonZero (k * d) ⦄ →
                m % (k * d) % d ≡ m % d
%-of-multiple m k d =
  sym (trans (cong (_% d) (m≡m%n+[m/n]*n m (k * d)))
             (trans (cong (λ t → (m % (k * d) + t) % d) (sym (*-assoc (m / (k * d)) k d)))
                    ([m+kn]%n≡m%n (m % (k * d)) (m / (k * d) * k) d)))

-- 2^v = 2^(v ∸ w) * 2^w, for w ≤ v.
modulus-split : ∀ {w v} → w ≤ v → modulus v ≡ modulus (v ∸ w) * modulus w
modulus-split {w} {v} w≤v =
  trans (cong (2 ^_) (sym (m∸n+n≡m w≤v))) (^-distribˡ-+-* 2 (v ∸ w) w)

-- The same, for any divisor that is a multiple of d.
%-of-multiple′ : ∀ x m k d → m ≡ k * d → .⦃ _ : ℕ.NonZero m ⦄ .⦃ _ : ℕ.NonZero d ⦄ →
                 x % m % d ≡ x % d
%-of-multiple′ x .(k * d) k d refl = %-of-multiple x k d

mod2-mod2 : ∀ {w v} → w ≤ v → ∀ x → mod2 w (+ mod2 v (+ x)) ≡ mod2 w (+ x)
mod2-mod2 {w} {v} w≤v x =
  %-of-multiple′ x (modulus v) (modulus (v ∸ w)) (modulus w) (modulus-split w≤v)
    ⦃ m^n≢0 2 v ⦄ ⦃ m^n≢0 2 w ⦄

-- ---------------------------------------------------------------------------
-- Reading as signed

-- A word below half of 2^v reads as itself.
signed-small : ∀ v x → x < 2 ^ (v ∸ 1) → signed v x ≡ + x
signed-small v x lt with x <ᵇ 2 ^ (v ∸ 1) | <⇒<ᵇ lt
... | true | _ = refl

-- A word of u bits, u < v, is below half of 2^v.
below-half : ∀ {u v x} → u < v → x < modulus u → x < 2 ^ (v ∸ 1)
below-half {u} {suc v} (s≤s u≤v) lt = widen u≤v lt

-- ---------------------------------------------------------------------------
-- The width rules of simplifyT (core/Disasm/IR/Typed/Simplify.hs). x is a
-- word of u bits throughout; the outer node's width is w, the inner's v.

-- ZExt (ZExt x) = ZExt x: "twice is once".
zext-zext : ∀ u v w x → zext v w (zext u v x) ≡ zext u w x
zext-zext u v w x = refl

-- SExt (ZExt x) = ZExt x: "its sign bit is 0" (u < v ≤ w).
sext-zext : ∀ {u v w x} → u < v → v ≤ w → x < modulus u →
            sext v w (zext u v x) ≡ zext u w x
sext-zext {u} {v} {w} {x} u<v v≤w lt =
  trans (cong (mod2 w) (signed-small v x (below-half u<v lt)))
        (mod2-id w (widen (≤-trans (<⇒≤ u<v) v≤w) lt))

-- Trunc (ZExt x) = x's low w bits: as it was, if w ≥ u ...
trunc-zext-wide : ∀ {u v w x} → u ≤ w → x < modulus u → trunc v w (zext u v x) ≡ zext u w x
trunc-zext-wide {u} {v} {w} u≤w lt = mod2-id w (widen u≤w lt)

-- ... and x truncated, if w < u.
trunc-zext-narrow : ∀ u v w x → trunc v w (zext u v x) ≡ trunc u w x
trunc-zext-narrow u v w x = refl

-- Trunc (Trunc x) = Trunc x (w ≤ v).
trunc-trunc : ∀ {u v w} → w ≤ v → ∀ x → trunc v w (trunc u v x) ≡ trunc u w x
trunc-trunc {u} {v} {w} w≤v x = mod2-mod2 w≤v x

-- ---------------------------------------------------------------------------
-- Residues of integers

-- An integer's residue mod 2^v, then mod 2^w, is its residue mod 2^w (w ≤ v).
mod2-mod2ℤ : ∀ {w v} → w ≤ v → ∀ z → mod2 w (+ mod2 v z) ≡ mod2 w z
mod2-mod2ℤ {w} {v} w≤v z = sym (trans (cong (mod2 w) split) step)
  where
  instance _ = m^n≢0 2 v
  instance _ = m^n≢0 2 w
  q = z ℤ./ℕ modulus v
  k = q ℤ.* + modulus (v ∸ w)
  split : z ≡ + mod2 v z ℤ.+ k ℤ.* + modulus w
  split = trans (a≡a%ℕn+[a/ℕn]*n z (modulus v))
                (cong (λ t → + mod2 v z ℤ.+ t)
                      (trans (cong (λ m → q ℤ.* + m) (modulus-split w≤v))
                             (trans (cong (q ℤ.*_) (ℤP.pos-* (modulus (v ∸ w)) (modulus w)))
                                    (sym (ℤP.*-assoc q (+ modulus (v ∸ w)) (+ modulus w))))))
  step : mod2 w (+ mod2 v z ℤ.+ k ℤ.* + modulus w) ≡ mod2 w (+ mod2 v z)
  step = %ℕ-+ℤkd (+ mod2 v z) k (modulus w)

-- A word read as signed has the residue of the word, at a width w ≤ u.
mod2-signed : ∀ {w u} → w ≤ u → ∀ x → mod2 w (signed u x) ≡ mod2 w (+ x)
mod2-signed {w} {u} w≤u x with x <ᵇ 2 ^ (u ∸ 1)
... | true  = refl
... | false =
  trans (cong (λ m → mod2 w (+ x ℤ.- + m)) (modulus-split w≤u))
        (%ℕ--kd (+ x) (modulus (u ∸ w)) (modulus w) ⦃ m^n≢0 2 w ⦄)

-- Trunc (SExt x) = x sign-extended or truncated to w (simplifyT's
-- `sresize`); x of u bits, extended to v, truncated to w ≤ v.
trunc-sext-narrow : ∀ {u v w} → w ≤ v → w ≤ u → ∀ x → trunc v w (sext u v x) ≡ trunc u w x
trunc-sext-narrow {u} {v} {w} w≤v w≤u x =
  trans (mod2-mod2ℤ w≤v (signed u x)) (mod2-signed w≤u x)

trunc-sext-wide : ∀ {u v w} → w ≤ v → ∀ x → trunc v w (sext u v x) ≡ sext u w x
trunc-sext-wide {u} {v} {w} w≤v x = mod2-mod2ℤ w≤v (signed u x)

-- ---------------------------------------------------------------------------
-- Sign extension twice is once: SExt (SExt x) = SExt x (u < v < w).

-- A word at or above half of 2^v reads as itself less 2^v.
signed-big : ∀ v y → 2 ^ (v ∸ 1) ≤ y → signed v y ≡ + y ℤ.- + modulus v
signed-big v y h≤y with y <ᵇ 2 ^ (v ∸ 1) in eq
... | false = refl
... | true  = ⊥-elim (≤⇒≯ h≤y (<ᵇ⇒< y (2 ^ (v ∸ 1)) (subst T (sym eq) tt)))

-- -[1+ j ] at v + 1 bits, for 1 + j at most half of 2^(v+1), reads as
-- itself. (At 0 bits every word is 0.)
signed-neg : ∀ v j → suc j ≤ 2 ^ v → signed (suc v) (mod2 (suc v) -[1+ j ]) ≡ -[1+ j ]
signed-neg v j le =
  trans (cong (signed (suc v)) res)
        (trans (signed-big (suc v) (M ∸ suc j) big)
               (trans ([+m]-[+n]≡m⊖n (M ∸ suc j) M)
                      (trans (⊖-< (∸-< M (suc j) (s≤s z≤n) (≤-trans le h≤M)))
                             (cong (λ k → ℤ.- (+ k)) (m∸[m∸n]≡n (≤-trans le h≤M))))))
  where
  h = 2 ^ v
  M = modulus (suc v)                 -- h + h
  h≤M : h ≤ M
  h≤M = m≤m+n h (h + 0)
  sj<M : suc j < M
  sj<M = ≤-<-trans le (m<m+n h (<-≤-trans (m^n>0 2 v) (m≤m+n h 0)))
  res : mod2 (suc v) -[1+ j ] ≡ M ∸ suc j
  res = trans (negRes-%ℕ j M ⦃ m^n≢0 2 (suc v) ⦄)
              (cong (negRes M) (m<n⇒m%n≡m ⦃ m^n≢0 2 (suc v) ⦄ sj<M))
  -- M - (1 + j) ≥ M - h = h
  big : h ≤ M ∸ suc j
  big = subst (_≤ M ∸ suc j) (trans (m+n∸m≡n h (h + 0)) (+-identityʳ h)) (∸-monoʳ-≤ M le)
  ∸-< : ∀ d k → 0 < k → k ≤ d → d ∸ k < d
  ∸-< (suc d) (suc k) _ _ = s≤s (m∸n≤m d k)

-- x - 2^u, for x at or above half of 2^u, is -(2^u - x), and 2^u - x is
-- at most half of 2^v (u < v): sign-extended to v it reads as itself.
signed-sext-big : ∀ u v x → u < v → x < modulus u → 2 ^ (u ∸ 1) ≤ x →
                  signed v (mod2 v (+ x ℤ.- + modulus u)) ≡ + x ℤ.- + modulus u
signed-sext-big zero    v       x _         lt h≤x = ⊥-elim (≤⇒≯ h≤x lt)
signed-sext-big (suc u) zero    x ()
signed-sext-big (suc u) (suc v) x (s≤s u≤v) lt h≤x =
  subst (λ t → signed (suc v) (mod2 (suc v) t) ≡ t) (sym e) (signed-neg v (M ∸ suc x) le)
  where
  M = modulus (suc u)                -- 2^u + 2^u
  ∸-suc′ : ∀ {m n} → n < m → m ∸ n ≡ suc (m ∸ suc n)
  ∸-suc′ {suc m} (s≤s n≤m) = ∸-suc n≤m
  e : + x ℤ.- + M ≡ -[1+ (M ∸ suc x) ]
  e = trans ([+m]-[+n]≡m⊖n x M) (trans (⊖-< lt) (cong (λ k → ℤ.- (+ k)) (∸-suc′ lt)))
  -- 2^u + 2^u - x ≤ 2^u ≤ 2^v
  half : M ∸ 2 ^ u ≡ 2 ^ u
  half = trans (m+n∸m≡n (2 ^ u) (2 ^ u + 0)) (+-identityʳ (2 ^ u))
  le : suc (M ∸ suc x) ≤ 2 ^ v
  le = subst (_≤ 2 ^ v) (∸-suc′ lt)
         (≤-trans (∸-monoʳ-≤ M h≤x) (subst (_≤ 2 ^ v) (sym half) (modulus-mono (≤-trans (n≤1+n u) u≤v))))

-- A word of u bits sign-extended to v (u < v) reads, as signed at v, as it
-- did at u.
signed-sext : ∀ {u v x} → u < v → x < modulus u → signed v (mod2 v (signed u x)) ≡ signed u x
signed-sext {u} {v} {x} u<v lt with x <ᵇ 2 ^ (u ∸ 1) in eq
... | true  = trans (cong (signed v) (mod2-id v (widen (<⇒≤ u<v) lt)))
                    (signed-small v x (below-half u<v lt))
... | false = signed-sext-big u v x u<v lt (≮⇒≥ (λ x<h → subst T eq (<⇒<ᵇ x<h)))

-- SExt (SExt x) = SExt x: x of u bits, extended to v, then to w.
sext-sext : ∀ {u v w x} → u < v → x < modulus u → sext v w (sext u v x) ≡ sext u w x
sext-sext {u} {v} {w} u<v lt = cong (mod2 w) (signed-sext u<v lt)

-- ---------------------------------------------------------------------------
-- The identities of `bin` (Simplify.hs), on words of w bits.

add-0 : ∀ w {x} → x < modulus w → add w x 0 ≡ x
add-0 w {x} lt = trans (cong (λ n → mod2 w (+ n)) (+-identityʳ x)) (mod2-id w lt)

0-add : ∀ w {y} → y < modulus w → add w 0 y ≡ y
0-add w lt = mod2-id w lt

sub-0 : ∀ w {x} → x < modulus w → sub w x 0 ≡ x
sub-0 w {x} lt = trans (cong (λ n → mod2 w (+ n)) (+-identityʳ x)) (mod2-id w lt)

mod2-0 : ∀ w → mod2 w (+ 0) ≡ 0
mod2-0 w = mod2-id w (m^n>0 2 w)

-- An integer product of naturals is the natural product.
mul-ℕ : ∀ w x y → mul w x y ≡ mod2 w (+ (x * y))
mul-ℕ w x y = cong (mod2 w) (sym (ℤP.pos-* x y))

mul-1 : ∀ w {x} → x < modulus w → mul w x 1 ≡ x
mul-1 w {x} lt = trans (mul-ℕ w x 1) (trans (cong (λ n → mod2 w (+ n)) (*-identityʳ x)) (mod2-id w lt))

1-mul : ∀ w {y} → y < modulus w → mul w 1 y ≡ y
1-mul w {y} lt = trans (mul-ℕ w 1 y) (trans (cong (λ n → mod2 w (+ n)) (+-identityʳ y)) (mod2-id w lt))

-- (Simplify.hs asks that x be stable, as x * 0 has a value even where x
-- has none: that is the IR's business, not the word's.)
mul-0 : ∀ w x → mul w x 0 ≡ 0
mul-0 w x = trans (mul-ℕ w x 0) (trans (cong (λ n → mod2 w (+ n)) (*-zeroʳ x)) (mod2-0 w))

0-mul : ∀ w y → mul w 0 y ≡ 0
0-mul w y = trans (mul-ℕ w 0 y) (mod2-0 w)
