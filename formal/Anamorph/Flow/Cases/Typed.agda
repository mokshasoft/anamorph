-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Cases, which agda2hs compiles.)
--
-- The switch's value is of its width (plan 0.16, section 3): where
-- Anamorph.Flow.Cases's typedE says so, the Typing relation holds.
module Anamorph.Flow.Cases.Typed where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Bool.Base using (Bool; true; false; T)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Data.Nat.Properties as NP
open import Data.Nat.Base using (_^_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans; subst)

import Haskell.Prelude as HP

open import Anamorph.IR.Expr
open import Anamorph.IR.Typing
open import Anamorph.IR.EvalI using (bitsI)
open import Anamorph.IR.EvalI.Model using (bitsI-ok)
open import Anamorph.IR.Simplify.Typing using (eqW-sound; ltW-sound)
open import Anamorph.Prim using (ltI; leI; pow2)
open import Anamorph.Flow.Cases using (typedE)

&&-l : ∀ (a b : Bool) → (a HP.&& b) ≡ true → a ≡ true
&&-l true  b e = refl
&&-l false b ()

&&-r : ∀ (a b : Bool) → (a HP.&& b) ≡ true → b ≡ true
&&-r true  b e = e
&&-r false b ()

const-t : ∀ w k → (leI (+ 0) k HP.&& ltI k (pow2 (bitsI w))) ≡ true → Const w k ∶ w
const-t w (+ n)    e =
  tConst (NP.<ᵇ⇒< n (2 ^ bits w) (subst T (sym (trans (sym (cong (λ b → ltI (+ n) (pow2 b)) (bitsI-ok w))) e)) tt))
const-t w -[1+ n ] ()

-- (b's width is a's)
same-t : ∀ {b} u v → eqW u v ≡ true → b ∶ v → b ∶ u
same-t u v e t = subst (λ z → _ ∶ z) (sym (eqW-sound u v e)) t

w1-t : ∀ {a} → eqW (widthOf a) W1 ≡ true → a ∶ widthOf a → a ∶ W1
w1-t {a} e t = subst (λ z → a ∶ z) (eqW-sound (widthOf a) W1 e) t

typedE-ok : ∀ e → typedE e ≡ true → e ∶ widthOf e
typedE-ok (Const w k)   h = const-t w k h
typedE-ok (RegE r)      h = tReg
typedE-ok (MemE w a)    h = tMem (typedE-ok a h)
typedE-ok (Bin o a b)   h =
  tBin (typedE-ok a (&&-l (typedE a) _ h))
       (same-t (widthOf a) (widthOf b) (&&-r (typedE b) _ (&&-r (typedE a) _ h))
               (typedE-ok b (&&-l (typedE b) _ (&&-r (typedE a) _ h))))
typedE-ok (Shift o a c) h = tShift (typedE-ok a (&&-l (typedE a) _ h)) (typedE-ok c (&&-r (typedE a) _ h))
typedE-ok (Rel o a b)   h =
  tRel (typedE-ok a (&&-l (typedE a) _ h))
       (same-t (widthOf a) (widthOf b) (&&-r (typedE b) _ (&&-r (typedE a) _ h))
               (typedE-ok b (&&-l (typedE b) _ (&&-r (typedE a) _ h))))
typedE-ok (Logic o a b) h =
  tLogic (w1-t (&&-l (eqW (widthOf a) W1) _ (&&-r (typedE b) _ (&&-r (typedE a) _ h))) (typedE-ok a (&&-l (typedE a) _ h)))
         (w1-t (&&-r (eqW (widthOf a) W1) _ (&&-r (typedE b) _ (&&-r (typedE a) _ h)))
               (typedE-ok b (&&-l (typedE b) _ (&&-r (typedE a) _ h))))
typedE-ok (Not a)       h = tNot (w1-t (&&-r (typedE a) _ h) (typedE-ok a (&&-l (typedE a) _ h)))
typedE-ok (Un o a)      h = tUn (typedE-ok a h)
typedE-ok (ZExt w a)    h = tZExt (ltW-sound (widthOf a) w (&&-r (typedE a) _ h)) (typedE-ok a (&&-l (typedE a) _ h))
typedE-ok (SExt w a)    h = tSExt (ltW-sound (widthOf a) w (&&-r (typedE a) _ h)) (typedE-ok a (&&-l (typedE a) _ h))
typedE-ok (Trunc w a)   h = tTrunc (ltW-sound w (widthOf a) (&&-r (typedE a) _ h)) (typedE-ok a (&&-l (typedE a) _ h))
typedE-ok (Sel c a b)   h =
  tSel (w1-t (&&-l (eqW (widthOf c) W1) _ (&&-r (typedE b) _ (&&-r (typedE a) _ (&&-r (typedE c) _ h))))
             (typedE-ok c (&&-l (typedE c) _ h)))
       (typedE-ok a (&&-l (typedE a) _ (&&-r (typedE c) _ h)))
       (same-t (widthOf a) (widthOf b) (&&-r (eqW (widthOf c) W1) _ (&&-r (typedE b) _ (&&-r (typedE a) _ (&&-r (typedE c) _ h))))
               (typedE-ok b (&&-l (typedE b) _ (&&-r (typedE a) _ (&&-r (typedE c) _ h)))))
typedE-ok (Unk w s)     h = tUnk
