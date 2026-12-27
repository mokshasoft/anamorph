-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Prop, which agda2hs compiles.)
--
-- An expression that reads no memory has the same value whatever memory
-- holds (plan 0.16, section 3: a store may come between a fold's write and
-- its use when what is folded reads no memory).
module Anamorph.Flow.Fold.NoMem where

open import Haskell.Prelude using (Bool; True; False; _||_; _≡_; refl)
import Haskell.Prim.Tuple as HT
open import Data.Bool.Base using (if_then_else_)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; map)
open import Data.Nat.Base using (ℕ; _≡ᵇ_)
open import Data.Integer.Base using (ℤ)
open import Relation.Binary.PropositionalEquality using (sym; cong; cong₂; trans)

open import Anamorph.IR.Expr
open import Anamorph.IR.Eval
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Word using (mod2; sext; trunc)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Eval using (module Ops; >>=-cong)
open import Anamorph.Flow.Prop using (hasMem)
open import Anamorph.Flow.Fold.Value using (cong₃)
open import Anamorph.Prim.Names.Laws using (||-F)

module NoMem {cp : ℕ} (F : Floats cp) (ρ : Name → ℤ) (μ₁ μ₂ : ℕ → ℤ) where
  private
    module E₁ = Meaning (mach F (st ρ μ₁))
    module E₂ = Meaning (mach F (st ρ μ₂))
    module O = Ops F (st ρ μ₁) (st ρ μ₂)

  l : ∀ {a b : Bool} → (a || b) ≡ False → a ≡ False
  l h = HT.fst (||-F h)

  r : ∀ {a b : Bool} → (a || b) ≡ False → b ≡ False
  r h = HT.snd (||-F h)

  nomem : ∀ e → hasMem e ≡ False → E₁.eval e ≡ E₂.eval e
  nomem (Const w k)   h = refl
  nomem (RegE q)      h = refl
  nomem (MemE w a)    ()
  nomem (Bin o a b)   h =
    trans (cong₂ (λ p q → p >>= λ x → q >>= λ y → E₁.binOp o (bits (widthOf a)) x y) (nomem a (l h)) (nomem b (r h)))
          (>>=-cong (E₂.eval a) (λ x → >>=-cong (E₂.eval b) (λ y → O.binOp-eq o (bits (widthOf a)) x y)))
  nomem (Shift o a c) h = cong₂ (λ p q → p >>= λ x → map (E₁.shOp o (bits (widthOf a)) x) q) (nomem a (l h)) (nomem c (r h))
  nomem (Rel o a b)   h =
    trans (cong₂ (λ p q → p >>= λ x → q >>= λ y → map E₁.bool (E₁.relOp o (bits (widthOf a)) x y)) (nomem a (l h)) (nomem b (r h)))
          (>>=-cong (E₂.eval a) (λ x → >>=-cong (E₂.eval b) (λ y → cong (map E₂.bool) (O.relOp-eq o (bits (widthOf a)) x y))))
  nomem (Logic LAnd a b) h =
    cong₂ (λ p q → p >>= λ x → if E₁.nonzero x then map (λ y → E₁.bool (E₁.nonzero y)) q else just 0) (nomem a (l h)) (nomem b (r h))
  nomem (Logic LOr a b) h =
    cong₂ (λ p q → p >>= λ x → if E₁.nonzero x then just 1 else map (λ y → E₁.bool (E₁.nonzero y)) q) (nomem a (l h)) (nomem b (r h))
  nomem (Not a)       h = cong (map (λ x → E₁.bool (x ≡ᵇ 0))) (nomem a h)
  nomem (Un o a)      h =
    trans (cong (λ p → p >>= E₁.unOp o (bits (widthOf a))) (nomem a h))
          (>>=-cong (E₂.eval a) (λ x → O.unOp-eq o (bits (widthOf a)) x))
  nomem (ZExt w a)    h = nomem a h
  nomem (SExt w a)    h = cong (map (sext (bits (widthOf a)) (bits w))) (nomem a h)
  nomem (Trunc w a)   h = cong (map (trunc (bits (widthOf a)) (bits w))) (nomem a h)
  nomem (Sel c a b)   h =
    cong₃ (λ p q s → p >>= λ v → if E₁.nonzero v then q else s) (nomem c (l {hasMem c} h)) (nomem a (l {hasMem a} (r {hasMem c} h))) (nomem b (r {hasMem a} (r {hasMem c} h)))
  nomem (Unk w t)     h = refl
