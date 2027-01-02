-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# OPTIONS --safe #-}
--
-- Where the exact sum and difference of two words lie, and what follows
-- for the flags.
--
-- With h half of 2^w, a word is t or h + t for a t below h, and reads as
-- signed as t or t - h. So the exact signed sum of two, and the exact
-- difference, with a carry or a borrow, is s + k * h for an s below h and
-- k one of -2, -1, 0 and 1 (`Quarter`). In each of the four, whether it
-- fits, its sign, and the sign of its residue are known, so that every law
-- of the flags is a table of a few booleans: the signs of the two operands,
-- and whether the lower halves carried.
module Anamorph.Isa.Op.Sum where

open import Data.Bool.Base using (Bool; true; false; T; if_then_else_; not; _∧_; _∨_; _xor_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ℤP
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _∸_; _^_; _<_; _≤_; _<ᵇ_; _≤ᵇ_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)

open import Anamorph.Isa.Op
open import Anamorph.Word using (mod2; modulus; signed; bit)
open import Anamorph.Word.Arith using (mod2-+ˡ; mod2-+ʳ)
open import Anamorph.Word.Laws using (mod2-id; mod2-signed; signed-small; signed-big)
open import Anamorph.Word.Residue using (%ℕ-+ℤkd)

open +-*-Solver using (solve; _:+_; _:-_; _:*_; _:=_; :-_; con)

-- ---------------------------------------------------------------------------
-- Booleans from each other

T-iff : ∀ a b → (T a → T b) → (T b → T a) → a ≡ b
T-iff true  true  _ _ = refl
T-iff false false _ _ = refl
T-iff true  false f _ = ⊥-elim (f tt)
T-iff false true  _ g = ⊥-elim (g tt)

T-true : ∀ {b} → T b → b ≡ true
T-true {true} _ = refl

T-false : ∀ {b} → (T b → ⊥) → b ≡ false
T-false {false} _ = refl
T-false {true}  f = ⊥-elim (f tt)

lt-t : ∀ {m n} → m < n → (m <ᵇ n) ≡ true
lt-t l = T-true (NP.<⇒<ᵇ l)

lt-f : ∀ {m n} → n ≤ m → (m <ᵇ n) ≡ false
lt-f {m} {n} l = T-false (λ t → NP.≤⇒≯ l (NP.<ᵇ⇒< m n t))

le-t : ∀ {m n} → m ≤ n → (m ≤ᵇ n) ≡ true
le-t l = T-true (NP.≤⇒≤ᵇ l)

le-f : ∀ {m n} → n < m → (m ≤ᵇ n) ≡ false
le-f {m} {n} l = T-false (λ t → NP.<⇒≱ l (NP.≤ᵇ⇒≤ m n t))

-- ---------------------------------------------------------------------------
-- Integers as differences of naturals, compared

up-l : ∀ p n k → (p ℤ.- n) ℤ.+ (n ℤ.+ k) ≡ p ℤ.+ k
up-l = solve 3 (λ p n k → (p :- n) :+ (n :+ k) := p :+ k) refl

up-r : ∀ m n k → (m ℤ.- k) ℤ.+ (n ℤ.+ k) ≡ m ℤ.+ n
up-r = solve 3 (λ m n k → (m :- k) :+ (n :+ k) := m :+ n) refl

-- (both sides with n + k added)
module Diff (p n m k : ℕ) where
  L R : ℤ
  L = + p ℤ.- + n
  R = + m ℤ.- + k
  nk : ℤ
  nk = + n ℤ.+ + k

  lt→ : L ℤ.< R → p + k < m + n
  lt→ l = ℤP.drop‿+<+ (subst₂ ℤ._<_ (up-l (+ p) (+ n) (+ k)) (up-r (+ m) (+ n) (+ k)) (ℤP.+-monoˡ-< nk {L} {R} l))

  le→ : L ℤ.≤ R → p + k ≤ m + n
  le→ l = ℤP.drop‿+≤+ (subst₂ ℤ._≤_ (up-l (+ p) (+ n) (+ k)) (up-r (+ m) (+ n) (+ k)) (ℤP.+-monoˡ-≤ nk {L} {R} l))

  gt→ : R ℤ.< L → m + n < p + k
  gt→ l = ℤP.drop‿+<+ (subst₂ ℤ._<_ (up-r (+ m) (+ n) (+ k)) (up-l (+ p) (+ n) (+ k)) (ℤP.+-monoˡ-< nk {R} {L} l))

  ge→ : R ℤ.≤ L → m + n ≤ p + k
  ge→ l = ℤP.drop‿+≤+ (subst₂ ℤ._≤_ (up-r (+ m) (+ n) (+ k)) (up-l (+ p) (+ n) (+ k)) (ℤP.+-monoˡ-≤ nk {R} {L} l))

  lt≡ : (L ℤ.<ᵇ R) ≡ (p + k <ᵇ m + n)
  lt≡ = T-iff _ _ (λ t → NP.<⇒<ᵇ (lt→ (ℤP.<ᵇ⇒< {L} {R} t)))
                  (λ t → ℤP.<⇒<ᵇ {L} {R} (ℤP.≰⇒> (λ le → NP.<⇒≱ (NP.<ᵇ⇒< (p + k) (m + n) t) (ge→ le))))

  le≡ : (L ℤ.≤ᵇ R) ≡ (p + k ≤ᵇ m + n)
  le≡ = T-iff _ _ (λ t → NP.≤⇒≤ᵇ (le→ (ℤP.≤ᵇ⇒≤ {L} {R} t)))
                  (λ t → ℤP.≤⇒≤ᵇ {L} {R} (ℤP.≮⇒≥ (λ lt → NP.≤⇒≯ (NP.≤ᵇ⇒≤ (p + k) (m + n) t) (gt→ lt))))

lt-diff : ∀ p n m k → ((+ p ℤ.- + n) ℤ.<ᵇ (+ m ℤ.- + k)) ≡ (p + k <ᵇ m + n)
lt-diff p n m k = Diff.lt≡ p n m k

le-diff : ∀ p n m k → ((+ p ℤ.- + n) ℤ.≤ᵇ (+ m ℤ.- + k)) ≡ (p + k ≤ᵇ m + n)
le-diff p n m k = Diff.le≡ p n m k

-- (a natural number, and the opposite of one, as such differences)
pos-diff : ∀ m → + m ≡ + m ℤ.- + 0
pos-diff m = sym (ℤP.+-identityʳ (+ m))

neg-diff : ∀ m → ℤ.- + m ≡ + 0 ℤ.- + m
neg-diff m = sym (ℤP.+-identityˡ (ℤ.- + m))

neg?-diff : ∀ p n → ((+ p ℤ.- + n) ℤ.<ᵇ + 0) ≡ (p <ᵇ n)
neg?-diff p n = trans (lt-diff p n 0 0) (cong (_<ᵇ n) (NP.+-identityʳ p))

-- ---------------------------------------------------------------------------
-- A number of w = v + 1 bits, by halves

-- h, or nothing
top : ℕ → Bool → ℕ
top h b = if b then h else 0

data Halves (h n : ℕ) : Set where
  halves : ∀ b t → t < h → n ≡ t + top h b → Halves h n

halvesBy : ∀ h n b → n < h + h → (n <ᵇ h) ≡ b → Halves h n
halvesBy h n true  lt e = halves false n (NP.<ᵇ⇒< n h (subst T (sym e) tt)) (sym (NP.+-identityʳ n))
halvesBy h n false lt e = halves true (n ∸ h) (NP.+-cancelʳ-< h (n ∸ h) h (subst (_< h + h) (sym (NP.m∸n+n≡m le)) lt)) (sym (NP.m∸n+n≡m le))
  where le : h ≤ n
        le = NP.≮⇒≥ (λ l → subst T e (NP.<⇒<ᵇ l))

halvesOf : ∀ h n → n < h + h → Halves h n
halvesOf h n lt = halvesBy h n (n <ᵇ h) lt refl

dbl : ∀ v → 2 ^ suc v ≡ 2 ^ v + 2 ^ v
dbl v = cong (λ z → 2 ^ v + z) (NP.+-identityʳ (2 ^ v))

-- read as signed, and its sign
signed-top : ∀ v b t → t < 2 ^ v → signed (suc v) (t + top (2 ^ v) b) ≡ + t ℤ.- + top (2 ^ v) b
signed-top v false t lt = trans (signed-small (suc v) (t + 0) (subst (_< 2 ^ v) (sym (NP.+-identityʳ t)) lt))
                                (trans (cong +_ (NP.+-identityʳ t)) (pos-diff t))
signed-top v true  t lt = trans (signed-big (suc v) (t + 2 ^ v) (NP.m≤n+m (2 ^ v) t))
  (trans (cong (λ m → + (t + 2 ^ v) ℤ.- + m) (dbl v)) (eq (+ t) (+ (2 ^ v))))
  where eq : ∀ t h → (t ℤ.+ h) ℤ.- (h ℤ.+ h) ≡ t ℤ.- h
        eq = solve 2 (λ t h → (t :+ h) :- (h :+ h) := t :- h) refl

isNeg-top : ∀ v b t → t < 2 ^ v → isNeg (suc v) (t + top (2 ^ v) b) ≡ b
isNeg-top v b t lt = trans (cong (ℤ._<ᵇ + 0) (signed-top v b t lt)) (trans (neg?-diff t (top (2 ^ v) b)) (by b))
  where by : ∀ b → (t <ᵇ top (2 ^ v) b) ≡ b
        by true  = lt-t lt
        by false = refl

-- ---------------------------------------------------------------------------
-- The four quarters

data Q : Set where
  q-2 q-1 q0 q1 : Q

-- s + k * h, as a difference
qPos qNeg : ℕ → Q → ℕ → ℕ
qPos h q1 s = s + h
qPos h _  s = s
qNeg h q-2 s = h + h
qNeg h q-1 s = h
qNeg h _   s = 0

qAt : ℕ → Q → ℕ → ℤ
qAt h q s = + qPos h q s ℤ.- + qNeg h q s

-- whether it fits, whether it is below 0, and the sign of its residue
qFits qBelow qSign : Q → Bool
qFits q-2 = false
qFits q-1 = true
qFits q0  = true
qFits q1  = false
qBelow q-2 = true
qBelow q-1 = true
qBelow q0  = false
qBelow q1  = false
qSign q-2 = false
qSign q-1 = true
qSign q0  = false
qSign q1  = true

fits-q : ∀ v q s → s < 2 ^ v → fits (suc v) (qAt (2 ^ v) q s) ≡ qFits q
fits-q v q s lt = trans (cong₂ _∧_ lower upper) (by q)
  where
  h = 2 ^ v
  lower : (ℤ.- + h ℤ.≤ᵇ qAt h q s) ≡ (qNeg h q s ≤ᵇ qPos h q s + h)
  lower = trans (cong (ℤ._≤ᵇ qAt h q s) (neg-diff h)) (le-diff 0 h (qPos h q s) (qNeg h q s))
  upper : (qAt h q s ℤ.<ᵇ + h) ≡ (qPos h q s + 0 <ᵇ h + qNeg h q s)
  upper = trans (cong (qAt h q s ℤ.<ᵇ_) (pos-diff h)) (lt-diff (qPos h q s) (qNeg h q s) h 0)
  s0 : ∀ n → s + 0 < h + n
  s0 n = subst (_< h + n) (sym (NP.+-identityʳ s)) (NP.≤-trans lt (NP.m≤m+n h n))
  by : ∀ q → ((qNeg h q s ≤ᵇ qPos h q s + h) ∧ (qPos h q s + 0 <ᵇ h + qNeg h q s)) ≡ qFits q
  by q-2 = cong (_∧ (s + 0 <ᵇ h + (h + h))) (le-f (NP.+-monoˡ-< h lt))
  by q-1 = cong₂ _∧_ (le-t (NP.m≤n+m h s)) (lt-t (s0 h))
  by q0  = lt-t (s0 0)
  by q1  = lt-f (subst₂ _≤_ (sym (NP.+-identityʳ h)) (sym (NP.+-identityʳ (s + h))) (NP.m≤n+m h s))

below-q : ∀ v q s → s < 2 ^ v → (qAt (2 ^ v) q s ℤ.<ᵇ + 0) ≡ qBelow q
below-q v q s lt = trans (neg?-diff (qPos (2 ^ v) q s) (qNeg (2 ^ v) q s)) (by q)
  where
  by : ∀ q → (qPos (2 ^ v) q s <ᵇ qNeg (2 ^ v) q s) ≡ qBelow q
  by q-2 = lt-t (NP.≤-trans lt (NP.m≤m+n (2 ^ v) (2 ^ v)))
  by q-1 = lt-t lt
  by q0  = refl
  by q1  = refl

-- (the residue: s, or s + h)
mod-q : ∀ v q s → s < 2 ^ v → mod2 (suc v) (qAt (2 ^ v) q s) ≡ s + top (2 ^ v) (qSign q)
mod-q v q s lt = trans (cong (mod2 (suc v)) (shape q)) (trans (%ℕ-+ℤkd (+ (s + top h (qSign q))) (k q) (2 ^ suc v) ⦃ NP.m^n≢0 2 (suc v) ⦄) (mod2-id (suc v) (small (qSign q))))
  where
  h = 2 ^ v
  k : Q → ℤ
  k q-2 = ℤ.- + 1
  k q-1 = ℤ.- + 1
  k _   = + 0
  small : ∀ b → s + top h b < 2 ^ suc v
  small true  = subst (s + h <_) (sym (dbl v)) (NP.+-monoˡ-< h lt)
  small false = subst₂ _<_ (sym (NP.+-identityʳ s)) (sym (dbl v)) (NP.≤-trans lt (NP.m≤m+n h h))
  s2 : ∀ s h → s ℤ.- (h ℤ.+ h) ≡ (s ℤ.+ + 0) ℤ.+ (ℤ.- + 1) ℤ.* (h ℤ.+ h)
  s2 = solve 2 (λ s h → s :- (h :+ h) := (s :+ con (+ 0)) :+ (:- con (+ 1)) :* (h :+ h)) refl
  s1 : ∀ s h → s ℤ.- h ≡ (s ℤ.+ h) ℤ.+ (ℤ.- + 1) ℤ.* (h ℤ.+ h)
  s1 = solve 2 (λ s h → s :- h := (s :+ h) :+ (:- con (+ 1)) :* (h :+ h)) refl
  s0 : ∀ s m → s ℤ.- + 0 ≡ s ℤ.+ + 0 ℤ.* m
  s0 = solve 2 (λ s m → s :- con (+ 0) := s :+ con (+ 0) :* m) refl
  shape : ∀ q → qAt h q s ≡ + (s + top h (qSign q)) ℤ.+ k q ℤ.* + 2 ^ suc v
  shape q-2 = trans (s2 (+ s) (+ h)) (cong (λ m → + (s + 0) ℤ.+ (ℤ.- + 1) ℤ.* + m) (sym (dbl v)))
  shape q-1 = trans (s1 (+ s) (+ h)) (cong (λ m → + (s + h) ℤ.+ (ℤ.- + 1) ℤ.* + m) (sym (dbl v)))
  shape q0  = trans (cong (λ z → + z ℤ.- + 0) (sym (NP.+-identityʳ s))) (s0 (+ (s + 0)) (+ 2 ^ suc v))
  shape q1  = s0 (+ (s + h)) (+ 2 ^ suc v)

sign-q : ∀ v q s → s < 2 ^ v → isNeg (suc v) (mod2 (suc v) (qAt (2 ^ v) q s)) ≡ qSign q
sign-q v q s lt = trans (cong (isNeg (suc v)) (mod-q v q s lt)) (isNeg-top v (qSign q) s lt)

-- ---------------------------------------------------------------------------
-- The quarter of a sum: by the operands' signs, and the lower halves' carry

qAdd qSub : Bool → Bool → Bool → Q
qAdd false false false = q0
qAdd false false true  = q1
qAdd false true  false = q-1
qAdd false true  true  = q0
qAdd true  false false = q-1
qAdd true  false true  = q0
qAdd true  true  false = q-2
qAdd true  true  true  = q-1

-- (j: the lower halves borrowed)
qSub false false false = q0
qSub false false true  = q-1
qSub false true  false = q1
qSub false true  true  = q0
qSub true  false false = q-1
qSub true  false true  = q-2
qSub true  true  false = q0
qSub true  true  true  = q-1

-- An integer is in quarter f a b j, with a and b the signs of x and y.
data InQ (f : Bool → Bool → Bool → Q) (v x y : ℕ) (z : ℤ) : Set where
  inQ : ∀ a b j s → s < 2 ^ v → isNeg (suc v) x ≡ a → isNeg (suc v) y ≡ b → z ≡ qAt (2 ^ v) (f a b j) s → InQ f v x y z

private
  bit≤1 : ∀ c → bit c ≤ 1
  bit≤1 true  = s≤s z≤n
  bit≤1 false = z≤n

  -- t + u + c < h + h
  low-sum : ∀ {h t u} c → t < h → u < h → t + u + bit c < h + h
  low-sum {h} {t} {u} c lt lu =
    NP.≤-trans (s≤s (NP.+-monoʳ-≤ (t + u) (bit≤1 c))) (subst (_≤ h + h) eq (NP.+-mono-≤ lt lu))
    where eq : suc t + suc u ≡ suc (t + u + 1)
          eq = cong suc (trans (NP.+-suc t u) (NP.+-comm 1 (t + u)))

  add-eq : ∀ h a b j s → qAt h (qAdd a b j) s ≡ (+ s ℤ.+ + top h j) ℤ.- + top h a ℤ.- + top h b
  add-eq h a b j s = by a b j
    where
    e0 : ∀ s → s ℤ.- + 0 ≡ (s ℤ.+ + 0) ℤ.- + 0 ℤ.- + 0
    e0 = solve 1 (λ s → s :- con (+ 0) := (s :+ con (+ 0)) :- con (+ 0) :- con (+ 0)) refl
    e1 : ∀ s h → (s ℤ.+ h) ℤ.- + 0 ≡ (s ℤ.+ h) ℤ.- + 0 ℤ.- + 0
    e1 = solve 2 (λ s h → (s :+ h) :- con (+ 0) := (s :+ h) :- con (+ 0) :- con (+ 0)) refl
    e2 : ∀ s h → s ℤ.- h ≡ (s ℤ.+ + 0) ℤ.- + 0 ℤ.- h
    e2 = solve 2 (λ s h → s :- h := (s :+ con (+ 0)) :- con (+ 0) :- h) refl
    e3 : ∀ s h → s ℤ.- + 0 ≡ (s ℤ.+ h) ℤ.- + 0 ℤ.- h
    e3 = solve 2 (λ s h → s :- con (+ 0) := (s :+ h) :- con (+ 0) :- h) refl
    e4 : ∀ s h → s ℤ.- h ≡ (s ℤ.+ + 0) ℤ.- h ℤ.- + 0
    e4 = solve 2 (λ s h → s :- h := (s :+ con (+ 0)) :- h :- con (+ 0)) refl
    e5 : ∀ s h → s ℤ.- + 0 ≡ (s ℤ.+ h) ℤ.- h ℤ.- + 0
    e5 = solve 2 (λ s h → s :- con (+ 0) := (s :+ h) :- h :- con (+ 0)) refl
    e6 : ∀ s h → s ℤ.- (h ℤ.+ h) ≡ (s ℤ.+ + 0) ℤ.- h ℤ.- h
    e6 = solve 2 (λ s h → s :- (h :+ h) := (s :+ con (+ 0)) :- h :- h) refl
    e7 : ∀ s h → s ℤ.- h ≡ (s ℤ.+ h) ℤ.- h ℤ.- h
    e7 = solve 2 (λ s h → s :- h := (s :+ h) :- h :- h) refl
    by : ∀ a b j → qAt h (qAdd a b j) s ≡ (+ s ℤ.+ + top h j) ℤ.- + top h a ℤ.- + top h b
    by false false false = e0 (+ s)
    by false false true  = e1 (+ s) (+ h)
    by false true  false = e2 (+ s) (+ h)
    by false true  true  = e3 (+ s) (+ h)
    by true  false false = e4 (+ s) (+ h)
    by true  false true  = e5 (+ s) (+ h)
    by true  true  false = e6 (+ s) (+ h)
    by true  true  true  = e7 (+ s) (+ h)

  sub-eq : ∀ h a b j s → qAt h (qSub a b j) s ≡ (+ s ℤ.- + top h j) ℤ.- + top h a ℤ.+ + top h b
  sub-eq h a b j s = by a b j
    where
    e0 : ∀ s → s ℤ.- + 0 ≡ (s ℤ.- + 0) ℤ.- + 0 ℤ.+ + 0
    e0 = solve 1 (λ s → s :- con (+ 0) := (s :- con (+ 0)) :- con (+ 0) :+ con (+ 0)) refl
    e1 : ∀ s h → s ℤ.- h ≡ (s ℤ.- h) ℤ.- + 0 ℤ.+ + 0
    e1 = solve 2 (λ s h → s :- h := (s :- h) :- con (+ 0) :+ con (+ 0)) refl
    e2 : ∀ s h → (s ℤ.+ h) ℤ.- + 0 ≡ (s ℤ.- + 0) ℤ.- + 0 ℤ.+ h
    e2 = solve 2 (λ s h → (s :+ h) :- con (+ 0) := (s :- con (+ 0)) :- con (+ 0) :+ h) refl
    e3 : ∀ s h → s ℤ.- + 0 ≡ (s ℤ.- h) ℤ.- + 0 ℤ.+ h
    e3 = solve 2 (λ s h → s :- con (+ 0) := (s :- h) :- con (+ 0) :+ h) refl
    e4 : ∀ s h → s ℤ.- h ≡ (s ℤ.- + 0) ℤ.- h ℤ.+ + 0
    e4 = solve 2 (λ s h → s :- h := (s :- con (+ 0)) :- h :+ con (+ 0)) refl
    e5 : ∀ s h → s ℤ.- (h ℤ.+ h) ≡ (s ℤ.- h) ℤ.- h ℤ.+ + 0
    e5 = solve 2 (λ s h → s :- (h :+ h) := (s :- h) :- h :+ con (+ 0)) refl
    e6 : ∀ s h → s ℤ.- + 0 ≡ (s ℤ.- + 0) ℤ.- h ℤ.+ h
    e6 = solve 2 (λ s h → s :- con (+ 0) := (s :- con (+ 0)) :- h :+ h) refl
    e7 : ∀ s h → s ℤ.- h ≡ (s ℤ.- h) ℤ.- h ℤ.+ h
    e7 = solve 2 (λ s h → s :- h := (s :- h) :- h :+ h) refl
    by : ∀ a b j → qAt h (qSub a b j) s ≡ (+ s ℤ.- + top h j) ℤ.- + top h a ℤ.+ + top h b
    by false false false = e0 (+ s)
    by false false true  = e1 (+ s) (+ h)
    by false true  false = e2 (+ s) (+ h)
    by false true  true  = e3 (+ s) (+ h)
    by true  false false = e4 (+ s) (+ h)
    by true  false true  = e5 (+ s) (+ h)
    by true  true  false = e6 (+ s) (+ h)
    by true  true  true  = e7 (+ s) (+ h)

-- The exact signed sum.
addIn : ∀ v x y c → x < 2 ^ suc v → y < 2 ^ suc v → InQ qAdd v x y (exactAddS (suc v) x y c)
addIn v x y c lx ly = by (halvesOf h x (subst (x <_) (dbl v) lx)) (halvesOf h y (subst (y <_) (dbl v) ly))
  where
  h = 2 ^ v
  rearr : ∀ t u c a b → (t ℤ.- a) ℤ.+ (u ℤ.- b) ℤ.+ c ≡ ((t ℤ.+ u) ℤ.+ c) ℤ.- a ℤ.- b
  rearr = solve 5 (λ t u c a b → (t :- a) :+ (u :- b) :+ c := ((t :+ u) :+ c) :- a :- b) refl
  low : ∀ a t b u → t < h → u < h → x ≡ t + top h a → y ≡ u + top h b → Halves h (t + u + bit c) → InQ qAdd v x y (exactAddS (suc v) x y c)
  low a t b u lt lu refl refl (halves j s ls e) =
    inQ a b j s ls (isNeg-top v a t lt) (isNeg-top v b u lu)
      (trans (cong₂ (λ p q → p ℤ.+ q ℤ.+ + bit c) (signed-top v a t lt) (signed-top v b u lu))
        (trans (rearr (+ t) (+ u) (+ bit c) (+ top h a) (+ top h b))
          (trans (cong (λ z → + z ℤ.- + top h a ℤ.- + top h b) e) (sym (add-eq h a b j s)))))
  by : Halves h x → Halves h y → InQ qAdd v x y (exactAddS (suc v) x y c)
  by (halves a t lt ex) (halves b u lu ey) = low a t b u lt lu ex ey (halvesOf h (t + u + bit c) (low-sum c lt lu))

-- The exact signed difference.
subIn : ∀ v x y c → x < 2 ^ suc v → y < 2 ^ suc v → InQ qSub v x y (exactSubS (suc v) x y c)
subIn v x y c lx ly = by (halvesOf h x (subst (x <_) (dbl v) lx)) (halvesOf h y (subst (y <_) (dbl v) ly))
  where
  h = 2 ^ v
  rearr : ∀ t u c a b → (t ℤ.- a) ℤ.- (u ℤ.- b) ℤ.- c ≡ (t ℤ.- (u ℤ.+ c)) ℤ.- a ℤ.+ b
  rearr = solve 5 (λ t u c a b → (t :- a) :- (u :- b) :- c := (t :- (u :+ c)) :- a :+ b) refl
  -- the lower halves' difference, in [-h, h)
  data Low (t n : ℕ) : Set where
    lowD : ∀ j s → s < h → + t ℤ.- + n ≡ + s ℤ.- + top h j → Low t n
  lowBy : ∀ t n b → t < h → n ≤ h → (t <ᵇ n) ≡ b → Low t n
  lowBy t n false lt ln e = lowD false (t ∸ n) (NP.≤-<-trans (NP.m∸n≤m t n) lt) (trans (sub-nat t n le) (pos-diff (t ∸ n)))
    where le : n ≤ t
          le = NP.≮⇒≥ (λ l → subst T e (NP.<⇒<ᵇ l))
          sub-nat : ∀ t n → n ≤ t → + t ℤ.- + n ≡ + (t ∸ n)
          sub-nat t n le = trans (ℤP.m-n≡m⊖n t n) (ℤP.⊖-≥ le)
  lowBy t n true lt ln e = lowD true ((t + h) ∸ n) small (trans (sh (+ t) (+ n) (+ h)) (cong (ℤ._- + h) (trans (ℤP.m-n≡m⊖n (t + h) n) (ℤP.⊖-≥ le))))
    where le : n ≤ t + h
          le = NP.≤-trans ln (NP.m≤n+m h t)
          sh : ∀ t n h → t ℤ.- n ≡ ((t ℤ.+ h) ℤ.- n) ℤ.- h
          sh = solve 3 (λ t n h → t :- n := ((t :+ h) :- n) :- h) refl
          small : (t + h) ∸ n < h
          small = NP.+-cancelʳ-< n ((t + h) ∸ n) h (subst₂ _<_ (sym (NP.m∸n+n≡m le)) (NP.+-comm n h) (NP.+-monoˡ-< h (NP.<ᵇ⇒< t n (subst T (sym e) tt))))
  n≤h : ∀ u → u < h → u + bit c ≤ h
  n≤h u lu = NP.≤-trans (NP.+-monoʳ-≤ u (bit≤1 c)) (subst (_≤ h) (NP.+-comm 1 u) lu)
  low : ∀ a t b u → t < h → u < h → x ≡ t + top h a → y ≡ u + top h b → Low t (u + bit c) → InQ qSub v x y (exactSubS (suc v) x y c)
  low a t b u lt lu refl refl (lowD j s ls e) =
    inQ a b j s ls (isNeg-top v a t lt) (isNeg-top v b u lu)
      (trans (cong₂ (λ p q → p ℤ.- q ℤ.- + bit c) (signed-top v a t lt) (signed-top v b u lu))
        (trans (rearr (+ t) (+ u) (+ bit c) (+ top h a) (+ top h b))
          (trans (cong (λ z → z ℤ.- + top h a ℤ.+ + top h b) e) (sym (sub-eq h a b j s)))))
  by : Halves h x → Halves h y → InQ qSub v x y (exactSubS (suc v) x y c)
  by (halves a t lt ex) (halves b u lu ey) = low a t b u lt lu ex ey (lowBy t (u + bit c) (t <ᵇ u + bit c) lt (n≤h u lu) refl)
