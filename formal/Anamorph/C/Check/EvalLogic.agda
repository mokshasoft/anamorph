-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it imports Anamorph.IR.Expr, whose COMPILE pragmas --safe
-- refuses.)
--
-- How a test of `&&`, `||` and `!` comes out, by its parts' (plan 0.16,
-- section 4, C4's proof): the IR evaluates `&&` and `||` as C does, the
-- second part only when the first does not decide, and `!` is 1 of 0
-- and 0 of all else. The check takes such a test part by part.
module Anamorph.C.Check.EvalLogic where

open import Data.Nat.Base using (ℕ; _≡ᵇ_) renaming (zero to z; suc to 1+)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; map)
open import Data.Bool.Base using (if_then_else_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Anamorph.IR.Expr
open import Anamorph.IR.Eval

module Logic1 (M : Machine) where
  open Meaning M

  andG : Maybe ℕ → Maybe ℕ → Maybe ℕ
  andG ma mb = ma >>= λ x → if nonzero x then map (λ y → bool (nonzero y)) mb else just 0

  orG : Maybe ℕ → Maybe ℕ → Maybe ℕ
  orG ma mb = ma >>= λ x → if nonzero x then just 1 else map (λ y → bool (nonzero y)) mb

  notG : Maybe ℕ → Maybe ℕ
  notG ma = map (λ x → bool (x ≡ᵇ 0)) ma

  and-eq : ∀ a b → eval (Logic LAnd a b) ≡ andG (eval a) (eval b)
  and-eq _ _ = refl

  or-eq : ∀ a b → eval (Logic LOr a b) ≡ orG (eval a) (eval b)
  or-eq _ _ = refl

  not-eq : ∀ a → eval (Not a) ≡ notG (eval a)
  not-eq _ = refl

  andG-TT : ∀ {ma mb v w} → ma ≡ just (1+ v) → mb ≡ just (1+ w) → andG ma mb ≡ just 1
  andG-TT refl refl = refl

  andG-TF : ∀ {ma mb v} → ma ≡ just (1+ v) → mb ≡ just z → andG ma mb ≡ just 0
  andG-TF refl refl = refl

  andG-F : ∀ {ma mb} → ma ≡ just z → andG ma mb ≡ just 0
  andG-F refl = refl

  orG-T : ∀ {ma mb v} → ma ≡ just (1+ v) → orG ma mb ≡ just 1
  orG-T refl = refl

  orG-FT : ∀ {ma mb w} → ma ≡ just z → mb ≡ just (1+ w) → orG ma mb ≡ just 1
  orG-FT refl refl = refl

  orG-FF : ∀ {ma mb} → ma ≡ just z → mb ≡ just z → orG ma mb ≡ just 0
  orG-FF refl refl = refl

  notG-T : ∀ {ma v} → ma ≡ just (1+ v) → notG ma ≡ just 0
  notG-T refl = refl

  notG-F : ∀ {ma} → ma ≡ just z → notG ma ≡ just 1
  notG-F refl = refl
