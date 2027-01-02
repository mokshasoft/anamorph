-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: Anamorph.Word.Halves, below it, is not; formal/check.sh
-- refuses what --safe would.)
--
-- What an arithmetic shift to the right shifts out last: that bit of the
-- word, and the sign for a count past the width; by any of the lifters'
-- spellings.
module Anamorph.Isa.Op.Sar where

open import Data.Bool.Base using (Bool; true; false; T; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
open import Data.Integer.DivMod using (_/ℕ_; _%ℕ_; a≡a%ℕn+[a/ℕn]*n)
import Data.Integer.Properties as ℤP
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _∸_; _^_; _<_; _≤_; _<ᵇ_; _/_; _%_; z≤n; s≤s; NonZero)
open import Data.Nat.DivMod using (m<n⇒m%n≡m; m%n<n; m≡m%n+[m/n]*n)
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)

open import Anamorph.Isa.Op
open import Anamorph.Isa.Op.Sum
open import Anamorph.Isa.Op.Bits
open import Anamorph.Word using (mod2; modulus; odd; signed; sar; shiftRℕ; shiftRℤ)
open import Anamorph.Word.Bits using (bitAt)
open import Anamorph.Word.Laws using (mod2-mod2ℤ; signed-small; signed-big)
open import Anamorph.Word.Residue using (%ℕ-+ℤkd)

open +-*-Solver using (solve; _:+_; _:-_; _:*_; _:=_; :-_; con)

-- ---------------------------------------------------------------------------
-- Division rounding down, known by its remainder

-- (a term added on the left, taken away)
add-cancel : ∀ r {a b} → r ℤ.+ a ≡ r ℤ.+ b → a ≡ b
add-cancel r {a} {b} e = trans (sym (un r a)) (trans (cong (λ z → ℤ.- r ℤ.+ z) e) (un r b))
  where un : ∀ r a → ℤ.- r ℤ.+ (r ℤ.+ a) ≡ a
        un = solve 2 (λ r a → :- r :+ (r :+ a) := a) refl

div-unique : ∀ r q d .⦃ _ : NonZero d ⦄ → r < d → (+ r ℤ.+ q ℤ.* + d) /ℕ d ≡ q
div-unique r q d@(suc _) lt = ℤP.*-cancelʳ-≡ _ _ (+ d) (add-cancel (+ r)
  (sym (trans (a≡a%ℕn+[a/ℕn]*n z d) (cong (λ m → + m ℤ.+ (z /ℕ d) ℤ.* + d) (trans (%ℕ-+ℤkd (+ r) q d) (m<n⇒m%n≡m lt))))))
  where z = + r ℤ.+ q ℤ.* + d

-- a multiple of 2^k more: so many more
shift-more : ∀ x m k → shiftRℤ (+ x ℤ.+ m ℤ.* + (2 ^ k)) k ≡ + shiftRℕ x k ℤ.+ m
shift-more x m k = trans (cong (λ z → (z /ℕ 2 ^ k) ⦃ nz ⦄) eq) (div-unique r (+ q ℤ.+ m) (2 ^ k) ⦃ nz ⦄ (m%n<n x (2 ^ k) ⦃ nz ⦄))
  where
  nz = NP.m^n≢0 2 k
  r = (x % 2 ^ k) ⦃ nz ⦄
  q = shiftRℕ x k
  rearr : ∀ r q m d → (r ℤ.+ q ℤ.* d) ℤ.+ m ℤ.* d ≡ r ℤ.+ (q ℤ.+ m) ℤ.* d
  rearr = solve 4 (λ r q m d → (r :+ q :* d) :+ m :* d := r :+ (q :+ m) :* d) refl
  eq : + x ℤ.+ m ℤ.* + (2 ^ k) ≡ + r ℤ.+ (+ q ℤ.+ m) ℤ.* + (2 ^ k)
  eq = trans (cong (λ z → z ℤ.+ m ℤ.* + (2 ^ k)) (trans (cong +_ (m≡m%n+[m/n]*n x (2 ^ k) ⦃ nz ⦄)) (cong (λ z → + r ℤ.+ z) (ℤP.pos-* q (2 ^ k)))))
             (rearr (+ r) (+ q) m (+ (2 ^ k)))

-- ---------------------------------------------------------------------------
-- The low bit of the shifted

lowBit : ℤ → Bool
lowBit z = odd (mod2 1 z)

low-ℕ : ∀ n → lowBit (+ n) ≡ odd n
low-ℕ n = cong (ℕ._≡ᵇ 1) (Data.Nat.DivMod.m%n%n≡m%n n 2)

-- | By less than the width: the word's bit. By more: its sign.
sar-low : ∀ v x k → x < 2 ^ suc v → lowBit (shiftRℤ (signed (suc v) x) k) ≡ (if k <ᵇ suc v then bitAt x k else isNeg (suc v) x)
sar-low v x k lx = by (x <ᵇ 2 ^ v) refl (k <ᵇ suc v) refl
  where
  W = 2 ^ suc v
  tr : ∀ {m n} → (m <ᵇ n) ≡ true → m < n
  tr {m} {n} e = NP.<ᵇ⇒< m n (subst T (sym e) _)
  fa : ∀ {m n} → (m <ᵇ n) ≡ false → n ≤ m
  fa e = NP.≮⇒≥ (λ l → subst (λ b → b ≡ false → ⊥) (sym (lt-t l)) (λ ()) e)
  neg? : ∀ b → (x <ᵇ 2 ^ v) ≡ b → isNeg (suc v) x ≡ Data.Bool.Base.not b
  neg? true  e = cong (ℤ._<ᵇ + 0) (signed-small (suc v) x (tr e))
  neg? false e = trans (cong (ℤ._<ᵇ + 0) (signed-big (suc v) x (fa e))) (trans (neg?-diff x W) (lt-t lx))
  by : ∀ s → (x <ᵇ 2 ^ v) ≡ s → ∀ b → (k <ᵇ suc v) ≡ b → lowBit (shiftRℤ (signed (suc v) x) k) ≡ (if b then bitAt x k else isNeg (suc v) x)
  by true  s true  e = trans (cong (λ z → lowBit (shiftRℤ z k)) (signed-small (suc v) x (tr s))) (trans (low-ℕ (shiftRℕ x k)) (odd-shr x k))
  by true  s false e = trans (cong (λ z → lowBit (shiftRℤ z k)) (signed-small (suc v) x (tr s)))
                         (trans (low-ℕ (shiftRℕ x k)) (trans (cong odd gone) (sym (neg? true s))))
    where gone : shiftRℕ x k ≡ 0
          gone = Data.Nat.DivMod.m<n⇒m/n≡0 ⦃ NP.m^n≢0 2 k ⦄ (NP.<-≤-trans lx (NP.^-monoʳ-≤ 2 (fa {k} {suc v} e)))
  by false s true  e = trans (cong (λ z → lowBit (shiftRℤ z k)) (trans (signed-big (suc v) x (fa s)) split))
                         (trans (cong lowBit (shift-more x (ℤ.- + (2 * 2 ^ j)) k)) (trans even (trans (low-ℕ (shiftRℕ x k)) (odd-shr x k))))
    where
    j = v ∸ k
    k≤v : k ≤ v
    k≤v = NP.≤-pred (tr {k} {suc v} e)
    W≡ : W ≡ (2 * 2 ^ j) * 2 ^ k
    W≡ = trans (cong (λ n → 2 ^ suc n) (sym (NP.m∸n+n≡m k≤v))) (NP.^-distribˡ-+-* 2 (suc j) k)
    split : + x ℤ.- + W ≡ + x ℤ.+ (ℤ.- + (2 * 2 ^ j)) ℤ.* + (2 ^ k)
    split = cong (λ z → + x ℤ.+ z) (trans (cong ℤ.-_ (trans (cong +_ W≡) (ℤP.pos-* (2 * 2 ^ j) (2 ^ k)))) (ℤP.neg-distribˡ-* (+ (2 * 2 ^ j)) (+ (2 ^ k))))
    even : lowBit (+ shiftRℕ x k ℤ.+ (ℤ.- + (2 * 2 ^ j))) ≡ lowBit (+ shiftRℕ x k)
    even = cong odd (trans (cong (λ z → mod2 1 (+ shiftRℕ x k ℤ.+ z))
                       (trans (cong ℤ.-_ (trans (cong +_ (NP.*-comm 2 (2 ^ j))) (ℤP.pos-* (2 ^ j) 2))) (ℤP.neg-distribˡ-* (+ (2 ^ j)) (+ 2))))
                     (%ℕ-+ℤkd (+ shiftRℕ x k) (ℤ.- + (2 ^ j)) 2))
  by false s false e = trans (cong (λ z → lowBit (shiftRℤ z k)) (trans (signed-big (suc v) x (fa s)) split))
                         (trans (cong lowBit (trans (shift-more r (ℤ.- + 1) k) (cong (λ n → + n ℤ.- + 1) gone))) (sym (neg? false s)))
    where
    W≤ : W ≤ 2 ^ k
    W≤ = NP.^-monoʳ-≤ 2 (fa {k} {suc v} e)
    r = x + (2 ^ k ∸ W)
    r< : r < 2 ^ k
    r< = subst (r <_) (NP.m+[n∸m]≡n W≤) (NP.+-monoˡ-< (2 ^ k ∸ W) lx)
    gone : shiftRℕ r k ≡ 0
    gone = Data.Nat.DivMod.m<n⇒m/n≡0 ⦃ NP.m^n≢0 2 k ⦄ r<
    eq : ∀ x d w K → d ℤ.+ w ≡ K → x ℤ.- w ≡ (x ℤ.+ d) ℤ.+ (ℤ.- + 1) ℤ.* K
    eq x d w K refl = solve 3 (λ x d w → x :- w := (x :+ d) :+ (:- con (+ 1)) :* (d :+ w)) refl x d w
    split : + x ℤ.- + W ≡ + r ℤ.+ (ℤ.- + 1) ℤ.* + (2 ^ k)
    split = eq (+ x) (+ (2 ^ k ∸ W)) (+ W) (+ (2 ^ k)) (cong +_ (NP.m∸n+n≡m W≤))

-- | The last bit out, from an arithmetic shift by one less, at the width.
sarOut-sar : ∀ v x n → x < 2 ^ suc v → sarOut (suc v) x n ≡ odd (mod2 1 (+ sar (suc v) x (n ∸ 1)))
sarOut-sar v x n lx =
  trans (sar-low v x k lx) (sym (trans (cong odd (mod2-mod2ℤ {1} {suc v} (s≤s z≤n) (shiftRℤ (signed (suc v) x) c))) (trans (sar-low v x c lx) (by (k <ᵇ suc v) refl))))
  where
  k = n ∸ 1
  c = if k <ᵇ suc v then k else suc v
  by : ∀ b → (k <ᵇ suc v) ≡ b → (if c <ᵇ suc v then bitAt x c else isNeg (suc v) x) ≡ (if k <ᵇ suc v then bitAt x k else isNeg (suc v) x)
  by true  e rewrite e | e = refl
  by false e rewrite e | lt-f (NP.≤-refl {suc v}) = refl

-- | The same as a bit of the word, of the sign's place at most.
sarOut-bit : ∀ v x n → x < 2 ^ suc v → sarOut (suc v) x n ≡ bitAt x (if n ∸ 1 <ᵇ suc v then n ∸ 1 else v)
sarOut-bit v x n lx = trans (sar-low v x (n ∸ 1) lx) (by (n ∸ 1 <ᵇ suc v))
  where by : ∀ b → (if b then bitAt x (n ∸ 1) else isNeg (suc v) x) ≡ bitAt x (if b then n ∸ 1 else v)
        by true  = refl
        by false = isNeg-bit v x lx
