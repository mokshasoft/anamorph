-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# OPTIONS --safe #-}
--
-- Word arithmetic as the simplifier's rules use it (plan 0.16, section 2):
-- +, - and * at w bits re-associated, constants merged, a shift a
-- product, and the compilers' remainder x - (x / k) * k.
module Anamorph.Word.Ring where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; _⊖_)
import Data.Integer.Properties as ℤP
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; _^_; _∸_; _/_; _%_; _<ᵇ_; z≤n; s≤s; NonZero)
open import Data.Nat.DivMod using (m≡m%n+[m/n]*n; m%n≡m∸m/n*n; m/n*n≤m; m/n≤m; m*n%n≡0)
import Data.Nat.Properties as NP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans; subst)

open import Anamorph.Word
open import Anamorph.Word.Laws using (mod2-id; mod2-0; mod2-signed; mul-ℕ)
open import Anamorph.Word.Arith

-- ---------------------------------------------------------------------------
-- Constants merged, terms re-associated (x - y is x + - y)

addAdd : ∀ w x p q → mod2 w (+ mod2 w (x ℤ.+ p) ℤ.+ q) ≡ mod2 w (x ℤ.+ + mod2 w (p ℤ.+ q))
addAdd w x p q =
  trans (mod2-+ˡ w (x ℤ.+ p) q) (trans (cong (mod2 w) (ℤP.+-assoc x p q)) (sym (mod2-+ʳ w x (p ℤ.+ q))))

addSub : ∀ w x p q → mod2 w (+ mod2 w (x ℤ.- p) ℤ.+ q) ≡ mod2 w (x ℤ.+ + mod2 w (q ℤ.- p))
addSub w x p q =
  trans (mod2-+ˡ w (x ℤ.- p) q)
    (trans (cong (mod2 w) (trans (ℤP.+-assoc x (ℤ.- p) q) (cong (λ z → x ℤ.+ z) (ℤP.+-comm (ℤ.- p) q))))
      (sym (mod2-+ʳ w x (q ℤ.- p))))

subAdd : ∀ w x p q → mod2 w (+ mod2 w (x ℤ.+ p) ℤ.- q) ≡ mod2 w (x ℤ.+ + mod2 w (p ℤ.- q))
subAdd w x p q =
  trans (mod2--ˡ w (x ℤ.+ p) q) (trans (cong (mod2 w) (ℤP.+-assoc x p (ℤ.- q))) (sym (mod2-+ʳ w x (p ℤ.- q))))

subSub : ∀ w x p q → mod2 w (+ mod2 w (x ℤ.- p) ℤ.- q) ≡ mod2 w (x ℤ.- + mod2 w (p ℤ.+ q))
subSub w x p q =
  trans (mod2--ˡ w (x ℤ.- p) q)
    (trans (cong (mod2 w) (trans (ℤP.+-assoc x (ℤ.- p) (ℤ.- q)) (cong (λ z → x ℤ.+ z) (sym (ℤP.neg-distrib-+ p q)))))
      (sym (mod2--ʳ w x (p ℤ.+ q))))

mulMul : ∀ w x c k → mod2 w (+ mod2 w (x ℤ.* c) ℤ.* k) ≡ mod2 w (x ℤ.* + mod2 w (c ℤ.* k))
mulMul w x c k =
  trans (mod2-*ˡ w (x ℤ.* c) k) (trans (cong (mod2 w) (ℤP.*-assoc x c k)) (sym (mod2-*ʳ w x (c ℤ.* k))))

addComm : ∀ w x y → mod2 w (x ℤ.+ y) ≡ mod2 w (y ℤ.+ x)
addComm w x y = cong (mod2 w) (ℤP.+-comm x y)

mulComm : ∀ w x y → mod2 w (x ℤ.* y) ≡ mod2 w (y ℤ.* x)
mulComm w x y = cong (mod2 w) (ℤP.*-comm x y)

subSelf : ∀ w x → mod2 w (x ℤ.- x) ≡ 0
subSelf w x = trans (cong (mod2 w) (ℤP.+-inverseʳ x)) (mod2-0 w)

-- ---------------------------------------------------------------------------
-- Products: x + x * t, x * c + x * d, x * t - x

addShl-eq : ∀ x t → x ℤ.* (t ℤ.+ + 1) ≡ x ℤ.+ x ℤ.* t
addShl-eq x t =
  trans (ℤP.*-distribˡ-+ x t (+ 1)) (trans (cong (λ z → x ℤ.* t ℤ.+ z) (ℤP.*-identityʳ x)) (ℤP.+-comm (x ℤ.* t) x))

addShl : ∀ w x t → mod2 w (x ℤ.+ + mod2 w (x ℤ.* t)) ≡ mod2 w (x ℤ.* + mod2 w (t ℤ.+ + 1))
addShl w x t =
  trans (mod2-+ʳ w x (x ℤ.* t)) (trans (cong (mod2 w) (sym (addShl-eq x t))) (sym (mod2-*ʳ w x (t ℤ.+ + 1))))

addMul : ∀ w x c d → mod2 w (+ mod2 w (x ℤ.* c) ℤ.+ + mod2 w (x ℤ.* d)) ≡ mod2 w (x ℤ.* + mod2 w (c ℤ.+ d))
addMul w x c d =
  trans (mod2-+ˡ w (x ℤ.* c) (+ mod2 w (x ℤ.* d)))
    (trans (mod2-+ʳ w (x ℤ.* c) (x ℤ.* d))
      (trans (cong (mod2 w) (sym (ℤP.*-distribˡ-+ x c d))) (sym (mod2-*ʳ w x (c ℤ.+ d)))))

subShl-eq : ∀ x t → x ℤ.* (t ℤ.- + 1) ≡ x ℤ.* t ℤ.- x
subShl-eq x t =
  trans (ℤP.*-distribˡ-+ x t (ℤ.- + 1))
    (cong (λ z → x ℤ.* t ℤ.+ z) (trans (sym (ℤP.neg-distribʳ-* x (+ 1))) (cong ℤ.-_ (ℤP.*-identityʳ x))))

subShl : ∀ w x t → mod2 w (+ mod2 w (x ℤ.* t) ℤ.- x) ≡ mod2 w (x ℤ.* + mod2 w (t ℤ.- + 1))
subShl w x t =
  trans (mod2--ˡ w (x ℤ.* t) x) (trans (cong (mod2 w) (sym (subShl-eq x t))) (sym (mod2-*ʳ w x (t ℤ.- + 1))))

-- ---------------------------------------------------------------------------
-- A shift left is a product, at any count

<ᵇ-false : ∀ k w → (k <ᵇ w) ≡ false → w ≤ k
<ᵇ-false k       zero    _  = z≤n
<ᵇ-false zero    (suc w) ()
<ᵇ-false (suc k) (suc w) eq = s≤s (<ᵇ-false k w eq)

-- (2^k for k ≥ w is a multiple of 2^w)
pow-split : ∀ w k → w ≤ k → 2 ^ k ≡ 2 ^ (k ∸ w) ℕ.* 2 ^ w
pow-split w k le = trans (cong (2 ^_) (sym (NP.m∸n+n≡m le))) (NP.^-distribˡ-+-* 2 (k ∸ w) w)

mul-big : ∀ w x k → w ≤ k → mod2 w (+ (x ℕ.* 2 ^ k)) ≡ 0
mul-big w x k le =
  trans (cong (λ z → mod2 w (+ z)) (trans (cong (λ z → x ℕ.* z) (pow-split w k le)) (sym (NP.*-assoc x (2 ^ (k ∸ w)) (2 ^ w)))))
        (m*n%n≡0 (x ℕ.* 2 ^ (k ∸ w)) (2 ^ w) ⦃ NP.m^n≢0 2 w ⦄)

shl-mul′ : ∀ w x k b → (k <ᵇ w) ≡ b → (if b then mod2 w (+ (x ℕ.* 2 ^ k)) else 0) ≡ mod2 w (+ (x ℕ.* 2 ^ k))
shl-mul′ w x k true  _  = refl
shl-mul′ w x k false eq = sym (mul-big w x k (<ᵇ-false k w eq))

shl-mul : ∀ w x k → shl w x k ≡ mod2 w (+ (x ℕ.* 2 ^ k))
shl-mul w x k = shl-mul′ w x k (k <ᵇ w) refl

-- ---------------------------------------------------------------------------
-- x - k * (x / k) is x % k: unsigned

sub-ℕ : ∀ w x y → y ≤ x → sub w x y ≡ mod2 w (+ (x ∸ y))
sub-ℕ w x y le = cong (mod2 w) (trans (ℤP.m-n≡m⊖n x y) (ℤP.⊖-≥ le))

nq≤ : ∀ x n .⦃ _ : NonZero n ⦄ → n ℕ.* (x / n) ≤ x
nq≤ x n = subst (_≤ x) (NP.*-comm (x / n) n) (m/n*n≤m x n)

umod-eq : ∀ w x n .⦃ _ : NonZero n ⦄ → x < 2 ^ w →
          sub w x (mul w n (mod2 w (+ (x / n)))) ≡ mod2 w (+ (x % n))
umod-eq w x n lt =
  trans (cong (sub w x) (trans (cong (mul w n) (mod2-id w (NP.≤-<-trans (m/n≤m x n) lt)))
                          (trans (mul-ℕ w n (x / n)) (mod2-id w (NP.≤-<-trans (nq≤ x n) lt)))))
    (trans (sub-ℕ w x (n ℕ.* (x / n)) (nq≤ x n))
      (cong (λ z → mod2 w (+ z)) (trans (cong (x ∸_) (NP.*-comm n (x / n))) (sym (m%n≡m∸m/n*n x n)))))

umod-idiom : ∀ w x k {q} → x < 2 ^ w → udiv w x k ≡ just q → umod w x k ≡ just (sub w x (mul w k q))
umod-idiom w x zero    lt ()
umod-idiom w x (suc d) lt refl = cong just (sym (umod-eq w x (suc d) lt))

-- ---------------------------------------------------------------------------
-- x - k * (x / k) is x % k: signed, truncating

-- n * (m / n) + m % n is m
core : ∀ m n .⦃ _ : NonZero n ⦄ → + n ℤ.* + (m / n) ℤ.+ + (m % n) ≡ + m
core m n =
  trans (cong (λ z → z ℤ.+ + (m % n)) (sym (ℤP.pos-* n (m / n))))
    (trans (sym (ℤP.pos-+ (n ℕ.* (m / n)) (m % n)))
      (cong +_ (trans (NP.+-comm (n ℕ.* (m / n)) (m % n))
                 (trans (cong (λ z → m % n ℕ.+ z) (NP.*-comm n (m / n))) (sym (m≡m%n+[m/n]*n m n))))))

-- (the negative side: - (n * q) + - r)
coreN : ∀ m n .⦃ _ : NonZero n ⦄ → + n ℤ.* ℤ.- + (m / n) ℤ.+ ℤ.- + (m % n) ≡ ℤ.- + m
coreN m n =
  trans (cong (λ z → z ℤ.+ ℤ.- + (m % n)) (sym (ℤP.neg-distribʳ-* (+ n) (+ (m / n)))))
    (trans (sym (ℤP.neg-distrib-+ (+ n ℤ.* + (m / n)) (+ (m % n)))) (cong ℤ.-_ (core m n)))

-- -n * -q is n * q
negneg : ∀ a b → ℤ.- a ℤ.* ℤ.- b ≡ a ℤ.* b
negneg a b = trans (sym (ℤP.neg-distribˡ-* a (ℤ.- b)))
               (trans (cong ℤ.-_ (sym (ℤP.neg-distribʳ-* a b))) (ℤP.neg-involutive (a ℤ.* b)))

-- | An integer that is not 0.
data NZ : ℤ → Set where
  nzP : ∀ n → NZ (+ suc n)
  nzN : ∀ n → NZ -[1+ n ]

-- (-a * b is a * -b)
negswap : ∀ a b → ℤ.- a ℤ.* b ≡ a ℤ.* ℤ.- b
negswap a b = trans (sym (ℤP.neg-distribˡ-* a b)) (ℤP.neg-distribʳ-* a b)

-- b * tdiv a b + tmod a b is a
tdiv-tmod : ∀ a {b} → NZ b → b ℤ.* tdiv a b ℤ.+ tmod a b ≡ a
tdiv-tmod (+ m) (nzP d) =
  trans (cong₂ (λ t r → + suc d ℤ.* t ℤ.+ r) (ℤP.+◃n≡+n (m / suc d)) (ℤP.+◃n≡+n (m % suc d))) (core m (suc d))
tdiv-tmod -[1+ m ] (nzP d) =
  trans (cong₂ (λ t r → + suc d ℤ.* t ℤ.+ r) (ℤP.-◃n≡-n (suc m / suc d)) (ℤP.-◃n≡-n (suc m % suc d))) (coreN (suc m) (suc d))
tdiv-tmod (+ m) (nzN d) =
  trans (cong₂ (λ t r → -[1+ d ] ℤ.* t ℤ.+ r) (ℤP.-◃n≡-n (m / suc d)) (ℤP.+◃n≡+n (m % suc d)))
    (trans (cong (λ z → z ℤ.+ + (m % suc d)) (negneg (+ suc d) (+ (m / suc d)))) (core m (suc d)))
tdiv-tmod -[1+ m ] (nzN d) =
  trans (cong₂ (λ t r → -[1+ d ] ℤ.* t ℤ.+ r) (ℤP.+◃n≡+n (suc m / suc d)) (ℤP.-◃n≡-n (suc m % suc d)))
    (trans (cong (λ z → z ℤ.+ ℤ.- + (suc m % suc d)) (negswap (+ suc d) (+ (suc m / suc d)))) (coreN (suc m) (suc d)))

-- a - s is r, where s + r is a
minus-solve : ∀ a s r → s ℤ.+ r ≡ a → a ℤ.- s ≡ r
minus-solve a s r eq =
  trans (cong (λ z → z ℤ.- s) (sym eq))
    (trans (cong (λ z → z ℤ.- s) (ℤP.+-comm s r))
      (trans (ℤP.+-assoc r s (ℤ.- s)) (trans (cong (λ z → r ℤ.+ z) (ℤP.+-inverseʳ s)) (ℤP.+-identityʳ r))))

jinj : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
jinj refl = refl

nothing≢ : ∀ {A B : Set} {x : A} → nothing ≡ just x → B
nothing≢ ()

-- | A signed division that has a value: by no 0, its value, and the
-- remainder's.
data SDiv (w : ℕ) (p s : ℤ) (r : ℕ) : Set where
  sd : NZ s → r ≡ mod2 w (tdiv p s) → sdivOf tmod w p s ≡ just (mod2 w (tmod p s)) → SDiv w p s r

sdivMin : ∀ w p {r} b → isMin w p ≡ b →
          (if isMin w p then nothing else just (mod2 w (tdiv p -[1+ 0 ]))) ≡ just r → SDiv w p -[1+ 0 ] r
sdivMin w p {r} true  eq e = nothing≢ (subst (λ c → (if c then nothing else just (mod2 w (tdiv p -[1+ 0 ]))) ≡ just r) eq e)
sdivMin w p {r} false eq e =
  sd (nzN 0) (sym (jinj (subst (λ c → (if c then nothing else just (mod2 w (tdiv p -[1+ 0 ]))) ≡ just r) eq e)))
     (subst (λ c → (if c then nothing else just (mod2 w (tmod p -[1+ 0 ]))) ≡ just (mod2 w (tmod p -[1+ 0 ]))) (sym eq) refl)

sdiv-pair : ∀ w p s {r} → sdivOf tdiv w p s ≡ just r → SDiv w p s r
sdiv-pair w p (+ zero)     ()
sdiv-pair w p (+ suc n)    e = sd (nzP n) (sym (jinj e)) refl
sdiv-pair w p -[1+ zero ]  e = sdivMin w p (isMin w p) refl e
sdiv-pair w p -[1+ suc n ] e = sd (nzN (suc n)) (sym (jinj e)) refl

-- (k is signed k, under mod2 and a product)
k-signed : ∀ w k t → mod2 w (+ k ℤ.* + mod2 w t) ≡ mod2 w (signed w k ℤ.* t)
k-signed w k t =
  trans (mod2-*ʳ w (+ k) t)
    (trans (sym (mod2-*ˡ w (+ k) t))
      (trans (cong (λ z → mod2 w (+ z ℤ.* t)) (sym (mod2-signed {w} {w} NP.≤-refl k))) (mod2-*ˡ w (signed w k) t)))

smod-eq : ∀ w x k → NZ (signed w k) →
          sub w x (mul w k (mod2 w (tdiv (signed w x) (signed w k)))) ≡ mod2 w (tmod (signed w x) (signed w k))
smod-eq w x k nz =
  trans (cong (λ z → mod2 w (+ x ℤ.- + z)) (k-signed w k (tdiv (signed w x) (signed w k))))
    (trans (mod2--ʳ w (+ x) (signed w k ℤ.* tdiv (signed w x) (signed w k)))
      (trans (sym (mod2--ˡ w (+ x) (signed w k ℤ.* tdiv (signed w x) (signed w k))))
        (trans (cong (λ z → mod2 w (+ z ℤ.- signed w k ℤ.* tdiv (signed w x) (signed w k))) (sym (mod2-signed {w} {w} NP.≤-refl x)))
          (trans (mod2--ˡ w (signed w x) (signed w k ℤ.* tdiv (signed w x) (signed w k)))
            (cong (mod2 w) (minus-solve (signed w x) (signed w k ℤ.* tdiv (signed w x) (signed w k))
                                        (tmod (signed w x) (signed w k)) (tdiv-tmod (signed w x) nz)))))))

smod-idiom′ : ∀ w x k {q} → SDiv w (signed w x) (signed w k) q → smod w x k ≡ just (sub w x (mul w k q))
smod-idiom′ w x k (sd nz refl es) = trans es (cong just (sym (smod-eq w x k nz)))

smod-idiom : ∀ w x k {q} → sdiv w x k ≡ just q → smod w x k ≡ just (sub w x (mul w k q))
smod-idiom w x k e = smod-idiom′ w x k (sdiv-pair w (signed w x) (signed w k) e)
