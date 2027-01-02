-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it imports Anamorph.IR.Simplify; formal/check.sh refuses
-- what --safe would.)
--
-- An expression with its width and its value, in one machine: `Has e w x`.
-- A node has one from its operands', a rule each, so that a proof about a
-- builder has the shape of the builder; what is left of it is an equation
-- of words.
open import Anamorph.IR.Eval using (Machine)

module Anamorph.Isa.Build.Has (M : Machine) where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Bool.Base as B using (true; false; T)
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.Maybe.Base using (just; nothing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; _^_; _≡ᵇ_; _∸_; z≤n; s≤s)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; subst; sym; trans)

open import Anamorph.IR.Expr
open import Anamorph.IR.Typing
open import Anamorph.IR.Eval using (module Meaning)
open import Anamorph.IR.Range using (widthOf-sound; range)
open import Anamorph.IR.Simplify using (cnst; kOf)
open import Anamorph.IR.Simplify.Typing using (cnst-t; kOf-t)
open import Anamorph.IR.Simplify.Value.Base M using (bind≡; map≡; binE↑; shE↑; cnstE; kOfE)
open import Anamorph.Word using (mod2; sext)

open Meaning M public using (eval; bool; nonzero; binOp; shOp; relOp; unOp)

record Has (e : Expr) (w : W) (x : ℕ) : Set where
  constructor has
  field
    typed : e ∶ w
    value : eval e ≡ just x
open Has public

-- | The value is a word of the width.
below : ∀ {e w x} → Has e w x → x < 2 ^ bits w
below (has t v) = range M t v

-- | A width is not 0.
bits>0 : ∀ w → 0 < bits w
bits>0 W1  = s≤s z≤n
bits>0 W8  = s≤s z≤n
bits>0 W16 = s≤s z≤n
bits>0 W32 = s≤s z≤n
bits>0 W64 = s≤s z≤n

-- | The value, said another way.
to : ∀ {e w x y} → x ≡ y → Has e w x → Has e w y
to refl h = h

-- ---------------------------------------------------------------------------
-- The nodes

h-cnst : ∀ w k → Has (cnst w k) w (mod2 (bits w) k)
h-cnst w k = has (cnst-t w k) (cnstE w k)

h-kOf : ∀ {e w x} k → Has e w x → Has (kOf e k) w (mod2 (bits w) k)
h-kOf k h = has (kOf-t k (typed h)) (kOfE k (typed h))

h-bin : ∀ {o w a b x y v} → Has a w x → Has b w y → binOp o (bits w) x y ≡ just v → Has (Bin o a b) w v
h-bin {o} {a = a} {b} ha hb op = has (tBin (typed ha) (typed hb)) (binE↑ {o = o} {a = a} {b = b} (typed ha) (value ha) (value hb) op)

h-sh : ∀ {o w u a c x k} → Has a w x → Has c u k → Has (Shift o a c) w (shOp o (bits w) x k)
h-sh {o} {a = a} {c} ha hc = has (tShift (typed ha) (typed hc)) (shE↑ {o = o} {a = a} {c = c} (typed ha) (value ha) (value hc))

h-rel : ∀ {o w a b x y r} → Has a w x → Has b w y → relOp o (bits w) x y ≡ just r → Has (Rel o a b) W1 (bool r)
h-rel {o} {w} {x = x} {y} ha hb op =
  has (tRel (typed ha) (typed hb))
      (trans (bind≡ (value ha) _) (trans (bind≡ (value hb) _)
        (trans (cong (λ u → Data.Maybe.Base.map bool (relOp o (bits u) x y)) (widthOf-sound (typed ha))) (map≡ op bool))))

h-not : ∀ {a b} → Has a W1 (bool b) → Has (Not a) W1 (bool (B.not b))
h-not {b = b} h = has (tNot (typed h)) (trans (map≡ (value h) _) (cong (λ z → just (bool z)) (by b)))
  where by : ∀ b → (bool b ≡ᵇ 0) ≡ B.not b
        by true  = refl
        by false = refl

h-and : ∀ {a b p q} → Has a W1 (bool p) → Has b W1 (bool q) → Has (Logic LAnd a b) W1 (bool (p B.∧ q))
h-and {p = p} {q} ha hb = has (tLogic (typed ha) (typed hb)) (trans (bind≡ (value ha) _) (by p q (value hb)))
  where by : ∀ p q {m} → m ≡ just (bool q) → (B.if nonzero (bool p) then Data.Maybe.Base.map (λ y → bool (nonzero y)) m else just 0) ≡ just (bool (p B.∧ q))
        by true  true  refl = refl
        by true  false refl = refl
        by false q     e    = refl

h-or : ∀ {a b p q} → Has a W1 (bool p) → Has b W1 (bool q) → Has (Logic LOr a b) W1 (bool (p B.∨ q))
h-or {p = p} {q} ha hb = has (tLogic (typed ha) (typed hb)) (trans (bind≡ (value ha) _) (by p q (value hb)))
  where by : ∀ p q {m} → m ≡ just (bool q) → (B.if nonzero (bool p) then just 1 else Data.Maybe.Base.map (λ y → bool (nonzero y)) m) ≡ just (bool (p B.∨ q))
        by false true  refl = refl
        by false false refl = refl
        by true  q     e    = refl

h-sel : ∀ {c a b w p x y} → Has c W1 (bool p) → Has a w x → Has b w y → Has (Sel c a b) w (B.if p then x else y)
h-sel {p = p} hc ha hb = has (tSel (typed hc) (typed ha) (typed hb)) (trans (bind≡ (value hc) _) (by p (value ha) (value hb)))
  where by : ∀ p {m n x y} → m ≡ just x → n ≡ just y → (B.if nonzero (bool p) then m else n) ≡ just (B.if p then x else y)
        by true  e _ = e
        by false _ e = e

h-un : ∀ {o a w x v} → Has a w x → unOp o (bits w) x ≡ just v → Has (Un o a) w v
h-un {o} {x = x} h op = has (tUn (typed h)) (trans (bind≡ (value h) _) (trans (cong (λ u → unOp o (bits u) x) (widthOf-sound (typed h))) op))

h-zext : ∀ {a v w x} → v <W w → Has a v x → Has (ZExt w a) w x
h-zext l h = has (tZExt l (typed h)) (value h)

h-sext : ∀ {a v w x} → v <W w → Has a v x → Has (SExt w a) w (sext (bits v) (bits w) x)
h-sext {w = w} {x} l h =
  has (tSExt l (typed h)) (trans (map≡ (value h) _) (cong (λ u → just (sext (bits u) (bits w) x)) (widthOf-sound (typed h))))

h-trunc : ∀ {a v w x} → w <W v → Has a v x → Has (Trunc w a) w (mod2 (bits w) (+ x))
h-trunc l h = has (tTrunc l (typed h)) (map≡ (value h) _)
