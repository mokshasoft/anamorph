-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# OPTIONS --safe #-}
--
-- The flags of an addition and a subtraction, as lifters compute them:
-- each trick gives what the operation (Anamorph.Isa.Op) says, for words of
-- any width but 0.
--
-- * the carry from a compare of the result with an operand, the borrow from
--   one of the operands;
-- * the overflow from three signs;
-- * N xor V, and Z or that, from the exact signed sum compared with 0, and
--   after a compare from the operands themselves;
-- * a subtraction is an addition of the complement, and adding a number is
--   subtracting its negation, except for 0 and the smallest one.
module Anamorph.Isa.Op.Laws where

open import Data.Bool.Base using (Bool; true; false; if_then_else_; not; _∧_; _∨_; _xor_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ℤP
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _∸_; _^_; _<_; _≤_; _<ᵇ_; _≤ᵇ_; _≡ᵇ_; z≤n; s≤s)
open import Data.Nat.DivMod using (m<n⇒m%n≡m; [m+n]%n≡m%n)
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)

open import Anamorph.Isa.Op
open import Anamorph.Isa.Op.Sum
open import Anamorph.Word using (mod2; modulus; signed; bit; inv; neg; ult; ule; slt; sle)
open import Anamorph.Word.Arith using (mod2-+ˡ; mod2-+ʳ; mod2--ˡ; mod2--ʳ)
open import Anamorph.Word.Laws using (mod2-id; mod2-<; mod2-signed; mod2-0; signed-small; signed-big)
open import Anamorph.Word.Slice using (inv-eq)

open +-*-Solver using (solve; _:+_; _:-_; _:*_; _:=_; :-_; con)

-- ---------------------------------------------------------------------------
-- The value from the signed operands: the same

mod2-+ : ∀ w {a a′ b b′} → mod2 w a ≡ mod2 w a′ → mod2 w b ≡ mod2 w b′ → mod2 w (a ℤ.+ b) ≡ mod2 w (a′ ℤ.+ b′)
mod2-+ w {a} {a′} {b} {b′} p q =
  trans (sym (mod2-+ˡ w a b)) (trans (cong (λ z → mod2 w (+ z ℤ.+ b)) p) (trans (mod2-+ˡ w a′ b)
    (trans (sym (mod2-+ʳ w a′ b)) (trans (cong (λ z → mod2 w (a′ ℤ.+ + z)) q) (mod2-+ʳ w a′ b′)))))

mod2-- : ∀ w {a a′ b b′} → mod2 w a ≡ mod2 w a′ → mod2 w b ≡ mod2 w b′ → mod2 w (a ℤ.- b) ≡ mod2 w (a′ ℤ.- b′)
mod2-- w {a} {a′} {b} {b′} p q =
  trans (sym (mod2--ˡ w a b)) (trans (cong (λ z → mod2 w (+ z ℤ.- b)) p) (trans (mod2--ˡ w a′ b)
    (trans (sym (mod2--ʳ w a′ b)) (trans (cong (λ z → mod2 w (a′ ℤ.- + z)) q) (mod2--ʳ w a′ b′)))))

same : ∀ w x → mod2 w (+ x) ≡ mod2 w (signed w x)
same w x = sym (mod2-signed {w} {w} NP.≤-refl x)

addS-value : ∀ w x y c → value (addWith w x y c) ≡ mod2 w (exactAddS w x y c)
addS-value w x y c = mod2-+ w {+ x ℤ.+ + y} {signed w x ℤ.+ signed w y} {+ bit c} {+ bit c}
                       (mod2-+ w {+ x} {signed w x} {+ y} {signed w y} (same w x) (same w y)) refl

subS-value : ∀ w x y b → value (subWith w x y b) ≡ mod2 w (exactSubS w x y b)
subS-value w x y b = mod2-- w {+ x ℤ.- + y} {signed w x ℤ.- signed w y} {+ bit b} {+ bit b}
                       (mod2-- w {+ x} {signed w x} {+ y} {signed w y} (same w x) (same w y)) refl

-- ---------------------------------------------------------------------------
-- What a quarter says of an integer and of its residue

isNeg-of : ℕ → ℤ → Bool
isNeg-of w z = isNeg w (mod2 w z)

module At (v : ℕ) (q : Q) (s : ℕ) (lt : s < 2 ^ v) {z : ℤ} (e : z ≡ qAt (2 ^ v) q s) where
  fitsZ : fits (suc v) z ≡ qFits q
  fitsZ = trans (cong (fits (suc v)) e) (fits-q v q s lt)

  belowZ : (z ℤ.<ᵇ + 0) ≡ qBelow q
  belowZ = trans (cong (ℤ._<ᵇ + 0) e) (below-q v q s lt)

  signZ : isNeg-of (suc v) z ≡ qSign q
  signZ = trans (cong (isNeg-of (suc v)) e) (sign-q v q s lt)

  private
    h = 2 ^ v

    eq0 : ∀ q → ((s + top h (qSign q) ≡ᵇ 0) ∨ qBelow q) ≡ (qPos h q s + 0 ≤ᵇ 0 + qNeg h q s)
    eq0 q-2 = trans (∨t (s + 0 ≡ᵇ 0)) (sym (le-t (subst (_≤ h + h) (sym (NP.+-identityʳ s)) (NP.≤-trans (NP.<⇒≤ lt) (NP.m≤m+n h h)))))
      where ∨t : ∀ b → (b ∨ true) ≡ true
            ∨t true  = refl
            ∨t false = refl
    eq0 q-1 = trans (∨t (s + h ≡ᵇ 0)) (sym (le-t (subst (_≤ h) (sym (NP.+-identityʳ s)) (NP.<⇒≤ lt))))
      where ∨t : ∀ b → (b ∨ true) ≡ true
            ∨t true  = refl
            ∨t false = refl
    eq0 q0  = z0 (s + 0)
      where z0 : ∀ n → ((n ≡ᵇ 0) ∨ false) ≡ (n ≤ᵇ 0)
            z0 zero    = refl
            z0 (suc n) = refl
    eq0 q1  = z1 (s + h) (NP.≤-trans (NP.m^n>0 2 v) (NP.m≤n+m h s))
      where z1 : ∀ n → 0 < n → ((n ≡ᵇ 0) ∨ false) ≡ (n + 0 ≤ᵇ 0)
            z1 (suc n) _ = refl

  zeroZ : (isZero (mod2 (suc v) z) ∨ qBelow q) ≡ (z ℤ.≤ᵇ + 0)
  zeroZ = trans (cong (λ r → isZero r ∨ qBelow q) (trans (cong (mod2 (suc v)) e) (mod-q v q s lt)))
            (trans (eq0 q) (sym (trans (cong (ℤ._≤ᵇ + 0) e) (le-diff (qPos h q s) (qNeg h q s) 0 0))))

-- (the tables)
less-q : ∀ q → (qSign q xor not (qFits q)) ≡ qBelow q
less-q q-2 = refl
less-q q-1 = refl
less-q q0  = refl
less-q q1  = refl

over-add-q : ∀ a b j → not (qFits (qAdd a b j)) ≡ ((a xor qSign (qAdd a b j)) ∧ (b xor qSign (qAdd a b j)))
over-add-q false false false = refl
over-add-q false false true  = refl
over-add-q false true  false = refl
over-add-q false true  true  = refl
over-add-q true  false false = refl
over-add-q true  false true  = refl
over-add-q true  true  false = refl
over-add-q true  true  true  = refl

over-sub-q : ∀ a b j → not (qFits (qSub a b j)) ≡ ((a xor b) ∧ (a xor qSign (qSub a b j)))
over-sub-q false false false = refl
over-sub-q false false true  = refl
over-sub-q false true  false = refl
over-sub-q false true  true  = refl
over-sub-q true  false false = refl
over-sub-q true  false true  = refl
over-sub-q true  true  false = refl
over-sub-q true  true  true  = refl

-- ---------------------------------------------------------------------------
-- Overflow from the signs

private
  over-add′ : ∀ v x y z → InQ qAdd v x y z
            → not (fits (suc v) z) ≡ ((isNeg (suc v) x xor isNeg-of (suc v) z) ∧ (isNeg (suc v) y xor isNeg-of (suc v) z))
  over-add′ v x y z (inQ a b j s lt ea eb e) =
    trans (cong not (At.fitsZ v (qAdd a b j) s lt e)) (trans (over-add-q a b j)
      (sym (cong₂ _∧_ (cong₂ _xor_ ea (At.signZ v (qAdd a b j) s lt e)) (cong₂ _xor_ eb (At.signZ v (qAdd a b j) s lt e)))))

  over-sub′ : ∀ v x y z → InQ qSub v x y z
            → not (fits (suc v) z) ≡ ((isNeg (suc v) x xor isNeg (suc v) y) ∧ (isNeg (suc v) x xor isNeg-of (suc v) z))
  over-sub′ v x y z (inQ a b j s lt ea eb e) =
    trans (cong not (At.fitsZ v (qSub a b j) s lt e)) (trans (over-sub-q a b j)
      (sym (cong₂ _∧_ (cong₂ _xor_ ea eb) (cong₂ _xor_ ea (At.signZ v (qSub a b j) s lt e)))))

  less′ : ∀ f v x y z → InQ f v x y z → (isNeg-of (suc v) z xor not (fits (suc v) z)) ≡ (z ℤ.<ᵇ + 0)
  less′ f v x y z (inQ a b j s lt ea eb e) =
    trans (cong₂ (λ n o → n xor not o) (At.signZ v (f a b j) s lt e) (At.fitsZ v (f a b j) s lt e))
      (trans (less-q (f a b j)) (sym (At.belowZ v (f a b j) s lt e)))

  lessEq′ : ∀ f v x y z → InQ f v x y z
          → (isZero (mod2 (suc v) z) ∨ (isNeg-of (suc v) z xor not (fits (suc v) z))) ≡ (z ℤ.≤ᵇ + 0)
  lessEq′ f v x y z i@(inQ a b j s lt ea eb e) =
    trans (cong (isZero (mod2 (suc v) z) ∨_) (trans (less′ f v x y z i) (At.belowZ v (f a b j) s lt e))) (At.zeroZ v (f a b j) s lt e)

-- | V of an addition: both operands' signs differ from the result's.
over-add : ∀ w x y c → 0 < w → x < 2 ^ w → y < 2 ^ w
         → over (addWith w x y c)
           ≡ ((isNeg w x xor isNeg w (value (addWith w x y c))) ∧ (isNeg w y xor isNeg w (value (addWith w x y c))))
over-add (suc v) x y c _ lx ly =
  trans (over-add′ v x y (exactAddS (suc v) x y c) (addIn v x y c lx ly))
    (cong (λ r → (isNeg (suc v) x xor isNeg (suc v) r) ∧ (isNeg (suc v) y xor isNeg (suc v) r)) (sym (addS-value (suc v) x y c)))

-- | V of a subtraction: the operands' signs differ, and the first's from
-- the result's.
over-sub : ∀ w x y b → 0 < w → x < 2 ^ w → y < 2 ^ w
         → over (subWith w x y b) ≡ ((isNeg w x xor isNeg w y) ∧ (isNeg w x xor isNeg w (value (subWith w x y b))))
over-sub (suc v) x y b _ lx ly =
  trans (over-sub′ v x y (exactSubS (suc v) x y b) (subIn v x y b lx ly))
    (cong (λ r → (isNeg (suc v) x xor isNeg (suc v) y) ∧ (isNeg (suc v) x xor isNeg (suc v) r)) (sym (subS-value (suc v) x y b)))

-- ---------------------------------------------------------------------------
-- N xor V, and Z or that

-- | N and V, of a result.
signLess : ℕ → Sum → Bool
signLess w s = isNeg w (value s) xor over s

less-add : ∀ w x y c → 0 < w → x < 2 ^ w → y < 2 ^ w
         → signLess w (addWith w x y c) ≡ (exactAddS w x y c ℤ.<ᵇ + 0)
less-add (suc v) x y c _ lx ly =
  trans (cong (λ r → isNeg (suc v) r xor over (addWith (suc v) x y c)) (addS-value (suc v) x y c))
    (less′ qAdd v x y (exactAddS (suc v) x y c) (addIn v x y c lx ly))

less-sub : ∀ w x y b → 0 < w → x < 2 ^ w → y < 2 ^ w
         → signLess w (subWith w x y b) ≡ (exactSubS w x y b ℤ.<ᵇ + 0)
less-sub (suc v) x y b _ lx ly =
  trans (cong (λ r → isNeg (suc v) r xor over (subWith (suc v) x y b)) (subS-value (suc v) x y b))
    (less′ qSub v x y (exactSubS (suc v) x y b) (subIn v x y b lx ly))

lessEq-add : ∀ w x y c → 0 < w → x < 2 ^ w → y < 2 ^ w
           → (isZero (value (addWith w x y c)) ∨ signLess w (addWith w x y c)) ≡ (exactAddS w x y c ℤ.≤ᵇ + 0)
lessEq-add (suc v) x y c _ lx ly =
  trans (cong (λ r → isZero r ∨ (isNeg (suc v) r xor over (addWith (suc v) x y c))) (addS-value (suc v) x y c))
    (lessEq′ qAdd v x y (exactAddS (suc v) x y c) (addIn v x y c lx ly))

lessEq-sub : ∀ w x y b → 0 < w → x < 2 ^ w → y < 2 ^ w
           → (isZero (value (subWith w x y b)) ∨ signLess w (subWith w x y b)) ≡ (exactSubS w x y b ℤ.≤ᵇ + 0)
lessEq-sub (suc v) x y b _ lx ly =
  trans (cong (λ r → isZero r ∨ (isNeg (suc v) r xor over (subWith (suc v) x y b))) (subS-value (suc v) x y b))
    (lessEq′ qSub v x y (exactSubS (suc v) x y b) (subIn v x y b lx ly))

-- After a compare: the operands', compared as signed.
private
  minus0 : ∀ a b → a ℤ.- b ℤ.- + 0 ≡ a ℤ.- b
  minus0 a b = ℤP.+-identityʳ (a ℤ.- b)

  lt-sub : ∀ a b → (a ℤ.- b ℤ.- + 0 ℤ.<ᵇ + 0) ≡ (a ℤ.<ᵇ b)
  lt-sub a b = trans (cong (ℤ._<ᵇ + 0) (minus0 a b)) (T-iff _ _
    (λ t → ℤP.<⇒<ᵇ {a} {b} (subst₂ ℤ._<_ (back a b) (ℤP.+-identityˡ b) (ℤP.+-monoˡ-< b {a ℤ.- b} {+ 0} (ℤP.<ᵇ⇒< {a ℤ.- b} {+ 0} t))))
    (λ t → ℤP.<⇒<ᵇ {a ℤ.- b} {+ 0} (subst (a ℤ.- b ℤ.<_) (ℤP.+-inverseʳ b) (ℤP.+-monoˡ-< (ℤ.- b) {a} {b} (ℤP.<ᵇ⇒< {a} {b} t)))))
    where back : ∀ a b → (a ℤ.- b) ℤ.+ b ≡ a
          back = solve 2 (λ a b → (a :- b) :+ b := a) refl

  le-sub : ∀ a b → (a ℤ.- b ℤ.- + 0 ℤ.≤ᵇ + 0) ≡ (a ℤ.≤ᵇ b)
  le-sub a b = trans (cong (ℤ._≤ᵇ + 0) (minus0 a b)) (T-iff _ _
    (λ t → ℤP.≤⇒≤ᵇ {a} {b} (subst₂ ℤ._≤_ (back a b) (ℤP.+-identityˡ b) (ℤP.+-monoˡ-≤ b {a ℤ.- b} {+ 0} (ℤP.≤ᵇ⇒≤ {a ℤ.- b} {+ 0} t))))
    (λ t → ℤP.≤⇒≤ᵇ {a ℤ.- b} {+ 0} (subst (a ℤ.- b ℤ.≤_) (ℤP.+-inverseʳ b) (ℤP.+-monoˡ-≤ (ℤ.- b) {a} {b} (ℤP.≤ᵇ⇒≤ {a} {b} t)))))
    where back : ∀ a b → (a ℤ.- b) ℤ.+ b ≡ a
          back = solve 2 (λ a b → (a :- b) :+ b := a) refl

less-cmp : ∀ w x y → 0 < w → x < 2 ^ w → y < 2 ^ w → less (cmpFlags w x y) ≡ slt w x y
less-cmp w x y p lx ly = trans (less-sub w x y false p lx ly) (lt-sub (signed w x) (signed w y))

lessEq-cmp : ∀ w x y → 0 < w → x < 2 ^ w → y < 2 ^ w → lessEq (cmpFlags w x y) ≡ sle w x y
lessEq-cmp w x y p lx ly = trans (lessEq-sub w x y false p lx ly) (le-sub (signed w x) (signed w y))

-- ---------------------------------------------------------------------------
-- The carry and the borrow

private
  ge-false : ∀ {m n} → n ≤ m → (m <ᵇ n) ≡ false
  ge-false = lt-f

-- | The result compared with an operand: below it, or with a carry in, not
-- above it.
carry-add : ∀ w x y c → x < 2 ^ w → y < 2 ^ w
          → carry (addWith w x y c) ≡ (if c then ule (value (addWith w x y c)) x else ult (value (addWith w x y c)) x)
carry-add w x y c lx ly = by (modulus w ≤ᵇ x + y + bit c) refl
  where
  M = modulus w
  instance _ = NP.m^n≢0 2 w
  by : ∀ b → (M ≤ᵇ x + y + bit c) ≡ b → b ≡ (if c then ule (mod2 w (+ (x + y + bit c))) x else ult (mod2 w (+ (x + y + bit c))) x)
  by false e = sym (trans (cong (λ r → if c then ule r x else ult r x) (mod2-id w small)) (no c))
    where
    small : x + y + bit c < M
    small = NP.≰⇒> (λ le → subst (λ b → b ≡ false → ⊥) (sym (le-t le)) (λ ()) e)
    no : ∀ c → (if c then ule (x + y + bit c) x else ult (x + y + bit c) x) ≡ false
    no true  = ge-false (subst (_≤ x + y + 1) (NP.+-comm x 1) (subst (x + 1 ≤_) (sym (NP.+-assoc x y 1)) (NP.+-monoʳ-≤ x (NP.m≤n+m 1 y))))
    no false = ge-false (subst (x ≤_) (sym (NP.+-assoc x y 0)) (NP.m≤m+n x (y + 0)))
  by true e = sym (trans (cong (λ r → if c then ule r x else ult r x) red) (yes c refl))
    where
    big : M ≤ x + y + bit c
    big = NP.≤ᵇ⇒≤ M (x + y + bit c) (subst (λ b → Data.Bool.Base.T b) (sym e) _)
    r = (x + y + bit c) ∸ M
    re : r + M ≡ x + y + bit c
    re = NP.m∸n+n≡m big
    yc : ∀ c → y + bit c ≤ M
    yc true  = subst (_≤ M) (NP.+-comm 1 y) ly
    yc false = subst (_≤ M) (sym (NP.+-identityʳ y)) (NP.<⇒≤ ly)
    r≤x : r ≤ x
    r≤x = NP.+-cancelʳ-≤ M r x (subst₂ _≤_ (sym (trans re (NP.+-assoc x y (bit c)))) refl (NP.+-monoʳ-≤ x (yc c)))
    red : mod2 w (+ (x + y + bit c)) ≡ r
    red = trans (cong (λ n → mod2 w (+ n)) (sym re)) (trans ([m+n]%n≡m%n r M) (m<n⇒m%n≡m (NP.≤-<-trans r≤x lx)))
    yes : ∀ c′ → c′ ≡ c → (if c′ then ule r x else ult r x) ≡ true
    yes true  _  = lt-t (s≤s r≤x)
    yes false e′ = lt-t (NP.+-cancelʳ-< M r x (subst₂ _<_ (sym (trans re (NP.+-assoc x y (bit c)))) refl
                          (NP.+-monoʳ-< x (subst (λ b → y + bit b < M) e′ (subst (_< M) (sym (NP.+-identityʳ y)) ly)))))

-- x - y - b is x - (y + b)
subBorrow : ∀ x y b → exactSub x y b ≡ + x ℤ.- + (y + bit b)
subBorrow x y b = eq (+ x) (+ y) (+ bit b)
  where eq : ∀ x y b → x ℤ.- y ℤ.- b ≡ x ℤ.- (y ℤ.+ b)
        eq = solve 3 (λ x y b → x :- y :- b := x :- (y :+ b)) refl

-- | The operands compared.
borrow-lt : ∀ w x y b → carry (subWith w x y b) ≡ (x <ᵇ y + bit b)
borrow-lt w x y b = trans (cong (ℤ._<ᵇ + 0) (subBorrow x y b)) (neg?-diff x (y + bit b))

borrow-sub : ∀ w x y b → carry (subWith w x y b) ≡ (if b then ule x y else ult x y)
borrow-sub w x y true  = trans (borrow-lt w x y true) (cong (x <ᵇ_) (NP.+-comm y 1))
borrow-sub w x y false = trans (borrow-lt w x y false) (cong (x <ᵇ_) (NP.+-identityʳ y))

-- | Zero after a compare: equal.
zero-sub : ∀ w x y → x < 2 ^ w → y < 2 ^ w → isZero (value (subWith w x y false)) ≡ (x ≡ᵇ y)
zero-sub w x y lx ly = T-iff _ _
  (λ t → NP.≡⇒≡ᵇ x y (eq (NP.≡ᵇ⇒≡ _ 0 t)))
  (λ t → NP.≡⇒≡ᵇ _ 0 (trans (cong (mod2 w) (trans (minus0 (+ x) (+ y)) (trans (cong (λ z → + z ℤ.- + y) (NP.≡ᵇ⇒≡ x y t)) (ℤP.+-inverseʳ (+ y))))) (mod2-0 w)))
  where
  back : ∀ a b → (a ℤ.- b ℤ.- + 0) ℤ.+ b ≡ a
  back = solve 2 (λ a b → (a :- b :- con (+ 0)) :+ b := a) refl
  eq : mod2 w (exactSub x y false) ≡ 0 → x ≡ y
  eq e = trans (sym (mod2-id w lx)) (trans (cong (mod2 w) (sym (back (+ x) (+ y))))
           (trans (sym (mod2-+ˡ w (exactSub x y false) (+ y))) (trans (cong (λ r → mod2 w (+ r ℤ.+ + y)) e) (mod2-id w ly))))

-- ---------------------------------------------------------------------------
-- A subtraction is an addition of the complement (ARM's SBC)

-- the complement, as an integer: its two readings
invZ : ∀ w y → y < 2 ^ w → + inv w y ≡ + (2 ^ w) ℤ.- + y ℤ.- + 1
invZ w y ly = trans (cong +_ (inv-eq w y ly))
  (trans (sym (trans (ℤP.m-n≡m⊖n (2 ^ w) (suc y)) (ℤP.⊖-≥ ly))) (eq (+ (2 ^ w)) (+ y)))
  where eq : ∀ m y → m ℤ.- (+ 1 ℤ.+ y) ≡ m ℤ.- y ℤ.- + 1
        eq = solve 2 (λ m y → m :- (con (+ 1) :+ y) := m :- y :- con (+ 1)) refl

-- m - t - 1 for a t below m, as a natural number
restLt : ∀ m t → t < m → m ∸ suc t < m
restLt (suc m) t _ = s≤s (NP.m∸n≤m m t)

invS : ∀ v y → y < 2 ^ suc v → signed (suc v) (inv (suc v) y) ≡ ℤ.- signed (suc v) y ℤ.- + 1
invS v y ly = by (halvesOf h y (subst (y <_) (dbl v) ly))
  where
  h = 2 ^ v
  natEq : ∀ t b → t < h → (h + h) ∸ suc (t + top h b) ≡ (h ∸ suc t) + top h (not b)
  natEq t true  lt = trans (cong ((h + h) ∸_) (cong suc (NP.+-comm t h)))
                       (trans (cong ((h + h) ∸_) (sym (NP.+-suc h t))) (trans (NP.[m+n]∸[m+o]≡n∸o h h (suc t)) (sym (NP.+-identityʳ _))))
  natEq t false lt = trans (cong (λ z → (h + h) ∸ suc z) (NP.+-identityʳ t)) (trans (NP.+-∸-comm h lt) refl)
  ze : ∀ t b → t < h → + (h ∸ suc t) ℤ.- + top h (not b) ≡ ℤ.- (+ t ℤ.- + top h b) ℤ.- + 1
  ze t b lt = trans (cong (ℤ._- + top h (not b)) (sym (trans (ℤP.m-n≡m⊖n h (suc t)) (ℤP.⊖-≥ lt)))) (cs b)
    where
    c1 : ∀ h t → (h ℤ.- (+ 1 ℤ.+ t)) ℤ.- + 0 ≡ ℤ.- (t ℤ.- h) ℤ.- + 1
    c1 = solve 2 (λ h t → (h :- (con (+ 1) :+ t)) :- con (+ 0) := :- (t :- h) :- con (+ 1)) refl
    c0 : ∀ h t → (h ℤ.- (+ 1 ℤ.+ t)) ℤ.- h ≡ ℤ.- (t ℤ.- + 0) ℤ.- + 1
    c0 = solve 2 (λ h t → (h :- (con (+ 1) :+ t)) :- h := :- (t :- con (+ 0)) :- con (+ 1)) refl
    cs : ∀ b → (+ h ℤ.- + suc t) ℤ.- + top h (not b) ≡ ℤ.- (+ t ℤ.- + top h b) ℤ.- + 1
    cs true  = c1 (+ h) (+ t)
    cs false = c0 (+ h) (+ t)
  by : Halves h y → signed (suc v) (inv (suc v) y) ≡ ℤ.- signed (suc v) y ℤ.- + 1
  by (halves b t lt e) =
    trans (cong (signed (suc v)) (trans (inv-eq (suc v) y ly) (trans (cong₂ (λ m n → m ∸ suc n) (dbl v) e) (natEq t b lt))))
      (trans (signed-top v (not b) (h ∸ suc t) (restLt h t lt))
        (trans (ze t b lt) (cong (λ z → ℤ.- z ℤ.- + 1) (sym (trans (cong (signed (suc v)) e) (signed-top v b t lt))))))

private
  notC : ∀ c → + bit c ≡ + 1 ℤ.- + bit (not c)
  notC true  = refl
  notC false = refl

  via : ∀ x y c d → c ≡ + 1 ℤ.- d → x ℤ.+ (ℤ.- y ℤ.- + 1) ℤ.+ c ≡ x ℤ.- y ℤ.- d
  via x y c d refl = eq x y d
    where eq : ∀ x y d → x ℤ.+ (ℤ.- y ℤ.- + 1) ℤ.+ (+ 1 ℤ.- d) ≡ x ℤ.- y ℤ.- d
          eq = solve 3 (λ x y d → x :+ (:- y :- con (+ 1)) :+ (con (+ 1) :- d) := x :- y :- d) refl

compl-exactS : ∀ w x y c → 0 < w → y < 2 ^ w → exactAddS w x (inv w y) c ≡ exactSubS w x y (not c)
compl-exactS (suc v) x y c _ ly =
  trans (cong (λ z → signed (suc v) x ℤ.+ z ℤ.+ + bit c) (invS v y ly)) (via (signed (suc v) x) (signed (suc v) y) (+ bit c) (+ bit (not c)) (notC c))

compl-value : ∀ w x y c → 0 < w → y < 2 ^ w → value (addWith w x (inv w y) c) ≡ value (subWith w x y (not c))
compl-value w x y c p ly =
  trans (addS-value w x (inv w y) c) (trans (cong (mod2 w) (compl-exactS w x y c p ly)) (sym (subS-value w x y (not c))))

compl-over : ∀ w x y c → 0 < w → y < 2 ^ w → over (addWith w x (inv w y) c) ≡ over (subWith w x y (not c))
compl-over w x y c p ly = cong (λ z → not (fits w z)) (compl-exactS w x y c p ly)

compl-carry : ∀ w x y c → y < 2 ^ w → carry (addWith w x (inv w y) c) ≡ noBorrow (subWith w x y (not c))
compl-carry w x y c ly = trans (T-iff _ _ to from) (cong not (sym (borrow-lt w x y (not c))))
  where
  M = 2 ^ w
  -- the sum and y + borrow, in the naturals: M + x
  tot : (x + inv w y + bit c) + (y + bit (not c)) ≡ M + x
  tot = ℤP.+-injective (trans (cong (λ z → (+ x ℤ.+ z ℤ.+ + bit c) ℤ.+ (+ y ℤ.+ + bit (not c))) (invZ w y ly))
          (trans (cong (λ z → (+ x ℤ.+ (+ M ℤ.- + y ℤ.- + 1) ℤ.+ z) ℤ.+ (+ y ℤ.+ + bit (not c))) (notC c)) (eq (+ x) (+ y) (+ bit (not c)) (+ M))))
    where eq : ∀ x y d m → (x ℤ.+ (m ℤ.- y ℤ.- + 1) ℤ.+ (+ 1 ℤ.- d)) ℤ.+ (y ℤ.+ d) ≡ m ℤ.+ x
          eq = solve 4 (λ x y d m → (x :+ (m :- y :- con (+ 1)) :+ (con (+ 1) :- d)) :+ (y :+ d) := m :+ x) refl
  nt : ∀ {b} → b ≡ false → Data.Bool.Base.T (not b)
  nt refl = _
  nf : ∀ {b} → Data.Bool.Base.T (not b) → b ≡ true → ⊥
  nf {false} _ ()
  to : Data.Bool.Base.T (M ≤ᵇ x + inv w y + bit c) → Data.Bool.Base.T (not (x <ᵇ y + bit (not c)))
  to t = nt (lt-f (NP.+-cancelˡ-≤ M _ _ (subst (M + (y + bit (not c)) ≤_) tot (NP.+-monoˡ-≤ (y + bit (not c)) (NP.≤ᵇ⇒≤ M _ t)))))
  from : Data.Bool.Base.T (not (x <ᵇ y + bit (not c))) → Data.Bool.Base.T (M ≤ᵇ x + inv w y + bit c)
  from t = NP.≤⇒≤ᵇ (NP.+-cancelʳ-≤ (y + bit (not c)) M _ (subst (M + (y + bit (not c)) ≤_) (sym tot)
             (NP.+-monoʳ-≤ M (NP.≮⇒≥ (λ l → nf t (lt-t l))))))

-- ---------------------------------------------------------------------------
-- Adding m + 1 is subtracting its negation (so the lifters write ADDS and
-- CMN of a constant)

-- the complement of -(m + 1) is m
inv-neg : ∀ w m → suc m < 2 ^ w → inv w (neg w (suc m)) ≡ m
inv-neg w m lt =
  trans (cong (mod2 w) (ℤP.+-comm (ℤ.- + neg w (suc m)) (ℤ.- + 1)))
    (trans (mod2--ʳ w (ℤ.- + 1) (ℤ.- + suc m))
      (trans (cong (mod2 w) (eq (+ m))) (mod2-id w (NP.<-trans (NP.n<1+n m) lt))))
  where eq : ∀ m → ℤ.- + 1 ℤ.- (ℤ.- (+ 1 ℤ.+ m)) ≡ m
        eq = solve 1 (λ m → :- con (+ 1) :- (:- (con (+ 1) :+ m)) := m) refl

private
  one-more : ∀ x m → x + m + 1 ≡ x + suc m + 0
  one-more x m = trans (NP.+-assoc x m 1) (trans (cong (λ z → x + z) (NP.+-comm m 1)) (sym (NP.+-identityʳ (x + suc m))))

  neg-< : ∀ w y → neg w y < 2 ^ w
  neg-< w y = mod2-< w (ℤ.- + y)

neg-value : ∀ w x m → 0 < w → suc m < 2 ^ w
          → value (addWith w x (suc m) false) ≡ value (subWith w x (neg w (suc m)) false)
neg-value w x m p lt =
  trans (cong (λ n → mod2 w (+ n)) (sym (one-more x m)))
    (trans (cong (λ y → value (addWith w x y true)) (sym (inv-neg w m lt)))
      (compl-value w x (neg w (suc m)) true p (neg-< w (suc m))))

neg-carry : ∀ w x m → suc m < 2 ^ w
          → carry (addWith w x (suc m) false) ≡ noBorrow (subWith w x (neg w (suc m)) false)
neg-carry w x m lt =
  trans (cong (modulus w ≤ᵇ_) (sym (one-more x m)))
    (trans (cong (λ y → carry (addWith w x y true)) (sym (inv-neg w m lt)))
      (compl-carry w x (neg w (suc m)) true (neg-< w (suc m))))

-- (of the smallest number the negation is itself, and V differs)
signed-suc : ∀ v m → suc m < 2 ^ suc v → (suc m ≡ 2 ^ v → ⊥) → signed (suc v) (suc m) ≡ signed (suc v) m ℤ.+ + 1
signed-suc v m lt ne = by (suc m <ᵇ 2 ^ v) refl
  where
  by : ∀ b → (suc m <ᵇ 2 ^ v) ≡ b → signed (suc v) (suc m) ≡ signed (suc v) m ℤ.+ + 1
  by true  e = trans (signed-small (suc v) (suc m) l)
                 (trans (cong +_ (NP.+-comm 1 m)) (cong (ℤ._+ + 1) (sym (signed-small (suc v) m (NP.<-trans (NP.n<1+n m) l)))))
    where l : suc m < 2 ^ v
          l = NP.<ᵇ⇒< (suc m) (2 ^ v) (subst (λ b → Data.Bool.Base.T b) (sym e) _)
  by false e = trans (signed-big (suc v) (suc m) ge)
                 (trans (eq (+ m) (+ (2 ^ suc v))) (cong (ℤ._+ + 1) (sym (signed-big (suc v) m (NP.≤-pred (NP.≤∧≢⇒< ge (λ q → ne (sym q))))))))
    where ge : 2 ^ v ≤ suc m
          ge = NP.≮⇒≥ (λ l → subst (λ b → b ≡ false → ⊥) (sym (lt-t l)) (λ ()) e)
          eq : ∀ m h → (+ 1 ℤ.+ m) ℤ.- h ≡ (m ℤ.- h) ℤ.+ + 1
          eq = solve 2 (λ m h → (con (+ 1) :+ m) :- h := (m :- h) :+ con (+ 1)) refl

neg-over : ∀ v x m → suc m < 2 ^ suc v → (suc m ≡ 2 ^ v → ⊥)
         → over (addWith (suc v) x (suc m) false) ≡ over (subWith (suc v) x (neg (suc v) (suc m)) false)
neg-over v x m lt ne =
  trans (cong (λ z → not (fits (suc v) z)) (trans (cong (λ z → signed (suc v) x ℤ.+ z ℤ.+ + 0) (signed-suc v m lt ne)) (eq (signed (suc v) x) (signed (suc v) m))))
    (trans (cong (λ y → over (addWith (suc v) x y true)) (sym (inv-neg (suc v) m lt)))
      (compl-over (suc v) x (neg (suc v) (suc m)) true (s≤s z≤n) (neg-< (suc v) (suc m))))
  where eq : ∀ x m → x ℤ.+ (m ℤ.+ + 1) ℤ.+ + 0 ≡ x ℤ.+ m ℤ.+ + 1
        eq = solve 2 (λ x m → x :+ (m :+ con (+ 1)) :+ con (+ 0) := x :+ m :+ con (+ 1)) refl
