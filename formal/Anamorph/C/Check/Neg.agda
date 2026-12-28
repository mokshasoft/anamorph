-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it imports Anamorph.IR.Expr, whose COMPILE pragmas --safe
-- refuses.)
--
-- The check's negation of a test (Anamorph.C.Check's negT) comes out the
-- other way (plan 0.16, section 4, C4's proof): where the test is not 0
-- its negation is 0, and where it is 0 its negation is not.
module Anamorph.C.Check.Neg where

open import Data.Nat.Base using (ℕ; _<ᵇ_; _≤ᵇ_) renaming (zero to z; suc to 1+)
open import Data.Integer.Base using (ℤ; +_; -[1+_]) renaming (_≤ᵇ_ to _≤ᶻ_; _<ᵇ_ to _<ᶻ_)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; map)
open import Data.Bool.Base using (Bool; true; false; not)
open import Data.Bool.Properties using (not-involutive)
open import Data.Product.Base using (Σ) renaming (_×_ to _⊗_; _,_ to _⸴_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

open import Anamorph.IR.Expr
open import Anamorph.IR.Eval
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Word using (slt; sle; signed)
open import Anamorph.C.Check using (negT)
open import Anamorph.C.Check.EvalLogic using (module Logic1)

-- (comparisons: one is the other's negation)
lt-suc : ∀ x y → (y <ᵇ 1+ x) ≡ not (x <ᵇ y)
lt-suc z      z      = refl
lt-suc z      (1+ _) = refl
lt-suc (1+ _) z      = refl
lt-suc (1+ x) (1+ y) = lt-suc x y

le-lt : ∀ m n → (n ≤ᵇ m) ≡ not (m <ᵇ n)
le-lt _ z      = refl
le-lt m (1+ n) = trans (sym (not-involutive (n <ᵇ m))) (cong not (sym (lt-suc n m)))

zle-lt : ∀ (i j : ℤ) → (j ≤ᶻ i) ≡ not (i <ᶻ j)
zle-lt (+ m)    (+ n)    = le-lt m n
zle-lt (+ _)    -[1+ _ ] = refl
zle-lt -[1+ _ ] (+ _)    = refl
zle-lt -[1+ m ] -[1+ n ] = le-lt n m

not-sym : ∀ {a b : Bool} → a ≡ not b → b ≡ not a
not-sym {a} {b} h = trans (sym (not-involutive b)) (cong not (sym h))

module Neg1 (M : Machine) where
  open Meaning M
  open Logic1 M

  relG : RelOp → ℕ → Maybe ℕ → Maybe ℕ → Maybe ℕ
  relG o w ma mb = ma >>= λ x → mb >>= λ y → map bool (relOp o w x y)

  -- Each flipped comparison the negation of the other.
  Flips : RelOp → RelOp → Set
  Flips o o2 = ∀ w x y → relOp o2 w x y ≡ map not (relOp o w x y)

  fl-eq : Flips Eq Ne
  fl-eq _ _ _ = refl
  fl-ne : Flips Ne Eq
  fl-ne _ x y = cong just (sym (not-involutive _))
  fl-lt : Flips Lt Ge
  fl-lt w x y = cong just (zle-lt (signed w x) (signed w y))
  fl-ge : Flips Ge Lt
  fl-ge w x y = cong just (not-sym (zle-lt (signed w x) (signed w y)))
  fl-gt : Flips Gt Le
  fl-gt w x y = cong just (zle-lt (signed w y) (signed w x))
  fl-le : Flips Le Gt
  fl-le w x y = cong just (not-sym (zle-lt (signed w y) (signed w x)))
  fl-ult : Flips ULt UGe
  fl-ult _ x y = cong just (lt-suc x y)
  fl-uge : Flips UGe ULt
  fl-uge _ x y = cong just (not-sym (lt-suc x y))
  fl-ugt : Flips UGt ULe
  fl-ugt _ x y = cong just (lt-suc y x)
  fl-ule : Flips ULe UGt
  fl-ule _ x y = cong just (not-sym (lt-suc y x))

  rb-T : ∀ (r r2 : Maybe Bool) {v} → r2 ≡ map not r → map bool r ≡ just (1+ v) → map bool r2 ≡ just 0
  rb-T (just true)  _ refl refl = refl
  rb-T (just false) _ _    ()
  rb-T nothing      _ _    ()

  rb-F : ∀ (r r2 : Maybe Bool) → r2 ≡ map not r → map bool r ≡ just 0 → Σ ℕ (λ w → map bool r2 ≡ just (1+ w))
  rb-F (just false) _ refl refl = 0 ⸴ refl
  rb-F (just true)  _ _    ()
  rb-F nothing      _ _    ()

  flipG-T : ∀ o o2 w ma mb {v} → Flips o o2 → relG o w ma mb ≡ just (1+ v) → relG o2 w ma mb ≡ just 0
  flipG-T o o2 w (just x) (just y) fl h = rb-T (relOp o w x y) (relOp o2 w x y) (fl w x y) h
  flipG-T _ _  _ (just _) nothing  _  ()
  flipG-T _ _  _ nothing  _        _  ()

  flipG-F : ∀ o o2 w ma mb → Flips o o2 → relG o w ma mb ≡ just 0 → Σ ℕ (λ v → relG o2 w ma mb ≡ just (1+ v))
  flipG-F o o2 w (just x) (just y) fl h = rb-F (relOp o w x y) (relOp o2 w x y) (fl w x y) h
  flipG-F _ _  _ (just _) nothing  _  ()
  flipG-F _ _  _ nothing  _        _  ()

  -- (a test of a junction or a negation, by its parts)
  andG-invT : ∀ ma mb {v} → andG ma mb ≡ just (1+ v) → Σ ℕ (λ x → ma ≡ just (1+ x)) ⊗ Σ ℕ (λ y → mb ≡ just (1+ y))
  andG-invT (just (1+ x)) (just (1+ y)) _ = (x ⸴ refl) ⸴ (y ⸴ refl)
  andG-invT (just (1+ _)) (just z)      ()
  andG-invT (just (1+ _)) nothing       ()
  andG-invT (just z)      _             ()
  andG-invT nothing       _             ()

  andG-invF : ∀ ma mb → andG ma mb ≡ just 0 → ma ≡ just 0 ⊎ (Σ ℕ (λ x → ma ≡ just (1+ x)) ⊗ mb ≡ just 0)
  andG-invF (just z)      _             _ = inj₁ refl
  andG-invF (just (1+ x)) (just z)      _ = inj₂ ((x ⸴ refl) ⸴ refl)
  andG-invF (just (1+ _)) (just (1+ _)) ()
  andG-invF (just (1+ _)) nothing       ()
  andG-invF nothing       _             ()

  orG-invT : ∀ ma mb {v} → orG ma mb ≡ just (1+ v) → Σ ℕ (λ x → ma ≡ just (1+ x)) ⊎ (ma ≡ just 0 ⊗ Σ ℕ (λ y → mb ≡ just (1+ y)))
  orG-invT (just (1+ x)) _             _ = inj₁ (x ⸴ refl)
  orG-invT (just z)      (just (1+ y)) _ = inj₂ (refl ⸴ (y ⸴ refl))
  orG-invT (just z)      (just z)      ()
  orG-invT (just z)      nothing       ()
  orG-invT nothing       _             ()

  orG-invF : ∀ ma mb → orG ma mb ≡ just 0 → ma ≡ just 0 ⊗ mb ≡ just 0
  orG-invF (just z)      (just z)      _ = refl ⸴ refl
  orG-invF (just z)      (just (1+ _)) ()
  orG-invF (just z)      nothing       ()
  orG-invF (just (1+ _)) _             ()
  orG-invF nothing       _             ()

  notG-invT : ∀ ma {v} → notG ma ≡ just (1+ v) → ma ≡ just 0
  notG-invT (just z)      _ = refl
  notG-invT (just (1+ _)) ()
  notG-invT nothing       ()

  notG-invF : ∀ ma → notG ma ≡ just 0 → Σ ℕ (λ x → ma ≡ just (1+ x))
  notG-invF (just (1+ x)) _ = x ⸴ refl
  notG-invF (just z)      ()
  notG-invF nothing       ()

  -- (Not of anything)
  notE-T : ∀ e {v} → eval e ≡ just (1+ v) → eval (Not e) ≡ just 0
  notE-T e h = trans (not-eq e) (notG-T h)

  notE-F : ∀ e → eval e ≡ just 0 → Σ ℕ (λ w → eval (Not e) ≡ just (1+ w))
  notE-F e h = 0 ⸴ trans (not-eq e) (notG-F h)

  mutual
    negT-T : ∀ c {v} → eval c ≡ just (1+ v) → eval (negT c) ≡ just 0
    negT-T (Rel Eq a b)  h = flipG-T Eq Ne (bits (widthOf a)) (eval a) (eval b) fl-eq h
    negT-T (Rel Ne a b)  h = flipG-T Ne Eq (bits (widthOf a)) (eval a) (eval b) fl-ne h
    negT-T (Rel Lt a b)  h = flipG-T Lt Ge (bits (widthOf a)) (eval a) (eval b) fl-lt h
    negT-T (Rel Ge a b)  h = flipG-T Ge Lt (bits (widthOf a)) (eval a) (eval b) fl-ge h
    negT-T (Rel Gt a b)  h = flipG-T Gt Le (bits (widthOf a)) (eval a) (eval b) fl-gt h
    negT-T (Rel Le a b)  h = flipG-T Le Gt (bits (widthOf a)) (eval a) (eval b) fl-le h
    negT-T (Rel ULt a b) h = flipG-T ULt UGe (bits (widthOf a)) (eval a) (eval b) fl-ult h
    negT-T (Rel UGe a b) h = flipG-T UGe ULt (bits (widthOf a)) (eval a) (eval b) fl-uge h
    negT-T (Rel UGt a b) h = flipG-T UGt ULe (bits (widthOf a)) (eval a) (eval b) fl-ugt h
    negT-T (Rel ULe a b) h = flipG-T ULe UGt (bits (widthOf a)) (eval a) (eval b) fl-ule h
    negT-T (Rel (FpIs o) a b) h = notE-T (Rel (FpIs o) a b) h
    negT-T (Logic LAnd a b) h = andT a b (andG-invT (eval a) (eval b) h)
    negT-T (Logic LOr a b)  h = orT a b (orG-invT (eval a) (eval b) h)
    negT-T (Not a)        h = notG-invT (eval a) h
    negT-T (Const w k)    h = notE-T (Const w k) h
    negT-T (RegE r)       h = notE-T (RegE r) h
    negT-T (MemE w a)     h = notE-T (MemE w a) h
    negT-T (Bin o a b)    h = notE-T (Bin o a b) h
    negT-T (Shift o a b)  h = notE-T (Shift o a b) h
    negT-T (Un o a)       h = notE-T (Un o a) h
    negT-T (ZExt w a)     h = notE-T (ZExt w a) h
    negT-T (SExt w a)     h = notE-T (SExt w a) h
    negT-T (Trunc w a)    h = notE-T (Trunc w a) h
    negT-T (Sel c a b)    h = notE-T (Sel c a b) h
    negT-T (Unk w x)      h = notE-T (Unk w x) h

    negT-F : ∀ c → eval c ≡ just 0 → Σ ℕ (λ w → eval (negT c) ≡ just (1+ w))
    negT-F (Rel Eq a b)  h = flipG-F Eq Ne (bits (widthOf a)) (eval a) (eval b) fl-eq h
    negT-F (Rel Ne a b)  h = flipG-F Ne Eq (bits (widthOf a)) (eval a) (eval b) fl-ne h
    negT-F (Rel Lt a b)  h = flipG-F Lt Ge (bits (widthOf a)) (eval a) (eval b) fl-lt h
    negT-F (Rel Ge a b)  h = flipG-F Ge Lt (bits (widthOf a)) (eval a) (eval b) fl-ge h
    negT-F (Rel Gt a b)  h = flipG-F Gt Le (bits (widthOf a)) (eval a) (eval b) fl-gt h
    negT-F (Rel Le a b)  h = flipG-F Le Gt (bits (widthOf a)) (eval a) (eval b) fl-le h
    negT-F (Rel ULt a b) h = flipG-F ULt UGe (bits (widthOf a)) (eval a) (eval b) fl-ult h
    negT-F (Rel UGe a b) h = flipG-F UGe ULt (bits (widthOf a)) (eval a) (eval b) fl-uge h
    negT-F (Rel UGt a b) h = flipG-F UGt ULe (bits (widthOf a)) (eval a) (eval b) fl-ugt h
    negT-F (Rel ULe a b) h = flipG-F ULe UGt (bits (widthOf a)) (eval a) (eval b) fl-ule h
    negT-F (Rel (FpIs o) a b) h = notE-F (Rel (FpIs o) a b) h
    negT-F (Logic LAnd a b) h = andF a b (andG-invF (eval a) (eval b) h)
    negT-F (Logic LOr a b)  h = orF a b (orG-invF (eval a) (eval b) h)
    negT-F (Not a)        h = notG-invF (eval a) h
    negT-F (Const w k)    h = notE-F (Const w k) h
    negT-F (RegE r)       h = notE-F (RegE r) h
    negT-F (MemE w a)     h = notE-F (MemE w a) h
    negT-F (Bin o a b)    h = notE-F (Bin o a b) h
    negT-F (Shift o a b)  h = notE-F (Shift o a b) h
    negT-F (Un o a)       h = notE-F (Un o a) h
    negT-F (ZExt w a)     h = notE-F (ZExt w a) h
    negT-F (SExt w a)     h = notE-F (SExt w a) h
    negT-F (Trunc w a)    h = notE-F (Trunc w a) h
    negT-F (Sel c a b)    h = notE-F (Sel c a b) h
    negT-F (Unk w x)      h = notE-F (Unk w x) h

    -- a && b not 0: both parts not 0, so both negations 0, and their || 0
    andT : ∀ a b → Σ ℕ (λ x → eval a ≡ just (1+ x)) ⊗ Σ ℕ (λ y → eval b ≡ just (1+ y)) → eval (Logic LOr (negT a) (negT b)) ≡ just 0
    andT a b ((_ ⸴ ha) ⸴ (_ ⸴ hb)) = orG-FF (negT-T a ha) (negT-T b hb)

    andF : ∀ a b → eval a ≡ just 0 ⊎ (Σ ℕ (λ x → eval a ≡ just (1+ x)) ⊗ eval b ≡ just 0) → Σ ℕ (λ w → eval (Logic LOr (negT a) (negT b)) ≡ just (1+ w))
    andF a b (inj₁ ha) = 0 ⸴ orG-T {mb = eval (negT b)} (Σ.proj₂ (negT-F a ha))
    andF a b (inj₂ ((_ ⸴ ha) ⸴ hb)) = 0 ⸴ orG-FT (negT-T a ha) (Σ.proj₂ (negT-F b hb))

    orT : ∀ a b → Σ ℕ (λ x → eval a ≡ just (1+ x)) ⊎ (eval a ≡ just 0 ⊗ Σ ℕ (λ y → eval b ≡ just (1+ y))) → eval (Logic LAnd (negT a) (negT b)) ≡ just 0
    orT a b (inj₁ (_ ⸴ ha)) = andG-F {mb = eval (negT b)} (negT-T a ha)
    orT a b (inj₂ (ha ⸴ (_ ⸴ hb))) = andG-TF (Σ.proj₂ (negT-F a ha)) (negT-T b hb)

    orF : ∀ a b → eval a ≡ just 0 ⊗ eval b ≡ just 0 → Σ ℕ (λ w → eval (Logic LAnd (negT a) (negT b)) ≡ just (1+ w))
    orF a b (ha ⸴ hb) = 0 ⸴ andG-TT (Σ.proj₂ (negT-F a ha)) (Σ.proj₂ (negT-F b hb))
