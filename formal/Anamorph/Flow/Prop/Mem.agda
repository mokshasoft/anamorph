-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Prop, which agda2hs compiles.)
--
-- An expression that reads no memory has its value from the registers
-- alone (plan 0.16, section 3): a store keeps the bindings of such.
module Anamorph.Flow.Prop.Mem where

open import Data.Nat.Base using (ℕ)
open import Haskell.Prelude using (Bool; True; False; _||_)
open import Data.Bool.Base using (if_then_else_)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; map)
import Data.Nat.Base
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans)

open import Anamorph.Word using (mod2; sext; trunc)
open import Anamorph.IR.Typing using (bits)
open import Anamorph.IR.Expr
open import Anamorph.IR.Eval
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Eval using (module Ops; >>=-cong)
open import Anamorph.Flow.Prop using (hasMem)

or-F₁ : ∀ (a b : Bool) → (a || b) ≡ False → a ≡ False
or-F₁ False b h = refl

or-F₂ : ∀ (a b : Bool) → (a || b) ≡ False → b ≡ False
or-F₂ False b h = h

module NoMem {cp : ℕ} (F : Floats cp) (σ₁ σ₂ : St) (hr : ∀ n → regs σ₁ n ≡ regs σ₂ n) where
  private
    module E₁ = Meaning (mach F σ₁)
    module E₂ = Meaning (mach F σ₂)
  open Ops F σ₁ σ₂

  eval-nomem : ∀ e → hasMem e ≡ False → E₁.eval e ≡ E₂.eval e
  eval-nomem (Const w k)   h = refl
  eval-nomem (RegE r)      h = cong (λ z → just (mod2 (bits (regW r)) z)) (hr (regName r))
  eval-nomem (MemE w a)    ()
  eval-nomem (Bin o a b)   h =
    trans (cong₂ (λ p q → p >>= λ x → q >>= λ y → E₁.binOp o (bits (widthOf a)) x y)
                 (eval-nomem a (or-F₁ (hasMem a) (hasMem b) h)) (eval-nomem b (or-F₂ (hasMem a) (hasMem b) h)))
          (>>=-cong (E₂.eval a) (λ x → >>=-cong (E₂.eval b) (λ y → binOp-eq o (bits (widthOf a)) x y)))
  eval-nomem (Shift o a c) h =
    cong₂ (λ p q → p >>= λ x → map (E₁.shOp o (bits (widthOf a)) x) q)
          (eval-nomem a (or-F₁ (hasMem a) (hasMem c) h)) (eval-nomem c (or-F₂ (hasMem a) (hasMem c) h))
  eval-nomem (Rel o a b)   h =
    trans (cong₂ (λ p q → p >>= λ x → q >>= λ y → map E₁.bool (E₁.relOp o (bits (widthOf a)) x y))
                 (eval-nomem a (or-F₁ (hasMem a) (hasMem b) h)) (eval-nomem b (or-F₂ (hasMem a) (hasMem b) h)))
          (>>=-cong (E₂.eval a) (λ x → >>=-cong (E₂.eval b) (λ y → cong (map E₂.bool) (relOp-eq o (bits (widthOf a)) x y))))
  eval-nomem (Logic LAnd a b) h =
    cong₂ (λ p q → p >>= λ x → if E₁.nonzero x then map (λ y → E₁.bool (E₁.nonzero y)) q else just 0)
          (eval-nomem a (or-F₁ (hasMem a) (hasMem b) h)) (eval-nomem b (or-F₂ (hasMem a) (hasMem b) h))
  eval-nomem (Logic LOr a b) h =
    cong₂ (λ p q → p >>= λ x → if E₁.nonzero x then just 1 else map (λ y → E₁.bool (E₁.nonzero y)) q)
          (eval-nomem a (or-F₁ (hasMem a) (hasMem b) h)) (eval-nomem b (or-F₂ (hasMem a) (hasMem b) h))
  eval-nomem (Not a)       h = cong (map (λ x → E₁.bool (x Data.Nat.Base.≡ᵇ 0))) (eval-nomem a h)
  eval-nomem (Un o a)      h = trans (cong (λ p → p >>= E₁.unOp o (bits (widthOf a))) (eval-nomem a h)) (>>=-cong (E₂.eval a) (unOp-eq o (bits (widthOf a))))
  eval-nomem (ZExt w a)    h = eval-nomem a h
  eval-nomem (SExt w a)    h = cong (map (sext (bits (widthOf a)) (bits w))) (eval-nomem a h)
  eval-nomem (Trunc w a)   h = cong (map (trunc (bits (widthOf a)) (bits w))) (eval-nomem a h)
  eval-nomem (Sel c a b)   h =
    trans (cong (λ p → p >>= λ v → if E₁.nonzero v then E₁.eval a else E₁.eval b) (eval-nomem c (or-F₁ (hasMem c) _ h)))
          (>>=-cong (E₂.eval c) (λ v → cong₂ (λ p q → if E₁.nonzero v then p else q)
             (eval-nomem a (or-F₁ (hasMem a) (hasMem b) (or-F₂ (hasMem c) _ h)))
             (eval-nomem b (or-F₂ (hasMem a) (hasMem b) (or-F₂ (hasMem c) _ h)))))
  eval-nomem (Unk w s)     h = refl
