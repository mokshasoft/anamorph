-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.IR.Equal, which agda2hs compiles.)
--
-- eqE and the operators' equalities say equal only of equal (plan 0.16,
-- section 4, C3: the structured C's check compares statements). Each
-- proof matches on the function's view (Anamorph.IR.Equal.Views).
module Anamorph.IR.Equal.Sound where

open import Haskell.Prelude hiding (Eq; ⊥)
open import Haskell.Law.Eq.Def using (equality)
open import Haskell.Law.Eq.Instances using (iLawfulEqList; iLawfulEqChar)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym)
open import Data.Empty using (⊥; ⊥-elim)

open import Anamorph.IR.Expr
open import Anamorph.IR.Equal
open import Anamorph.IR.Equal.Views
open import Anamorph.IR.Simplify.Typing using (&&-l; &&-r; eqW-sound)
open import Anamorph.Flow.Prop.EqE using (eqI-ok′)
open import Anamorph.Prim using (eqI)

-- (a Boolean's two values)
tf : ∀ {b : Bool} → b ≡ True → b ≡ False → ⊥
tf refl ()

-- A register: its name and width.
reg-eq : ∀ (r s : Reg) → regName r ≡ regName s → regW r ≡ regW s → r ≡ s
reg-eq (MkReg n w) (MkReg m v) refl refl = refl

cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a a′ b b′ c c′} → a ≡ a′ → b ≡ b′ → c ≡ c′ → f a b c ≡ f a′ b′ c′
cong₃ f refl refl refl = refl


eqFpOp-s : ∀ {a b} → eqFpOp-V a b → eqFpOp a b ≡ True → a ≡ b
eqFpOp-s eqFpOp-1 _ = refl
eqFpOp-s eqFpOp-2 _ = refl
eqFpOp-s eqFpOp-3 _ = refl
eqFpOp-s eqFpOp-4 _ = refl
eqFpOp-s (eqFpOp-5 o1 o2 f) h = ⊥-elim (tf h f)

eqFpOp-sound : ∀ a b → eqFpOp a b ≡ True → a ≡ b
eqFpOp-sound a b h = eqFpOp-s (eqFpOp-v a b) h

eqFpRel-s : ∀ {a b} → eqFpRel-V a b → eqFpRel a b ≡ True → a ≡ b
eqFpRel-s eqFpRel-1 _ = refl
eqFpRel-s eqFpRel-2 _ = refl
eqFpRel-s eqFpRel-3 _ = refl
eqFpRel-s (eqFpRel-4 o1 o2 f) h = ⊥-elim (tf h f)

eqFpRel-sound : ∀ a b → eqFpRel a b ≡ True → a ≡ b
eqFpRel-sound a b h = eqFpRel-s (eqFpRel-v a b) h

eqFpFun-s : ∀ {a b} → eqFpFun-V a b → eqFpFun a b ≡ True → a ≡ b
eqFpFun-s eqFpFun-1 _ = refl
eqFpFun-s eqFpFun-2 _ = refl
eqFpFun-s eqFpFun-3 _ = refl
eqFpFun-s eqFpFun-4 _ = refl
eqFpFun-s eqFpFun-5 _ = refl
eqFpFun-s eqFpFun-6 _ = refl
eqFpFun-s eqFpFun-7 _ = refl
eqFpFun-s eqFpFun-8 _ = refl
eqFpFun-s eqFpFun-9 _ = refl
eqFpFun-s eqFpFun-10 _ = refl
eqFpFun-s eqFpFun-11 _ = refl
eqFpFun-s eqFpFun-12 _ = refl
eqFpFun-s (eqFpFun-13 o1 o2 f) h = ⊥-elim (tf h f)

eqFpFun-sound : ∀ a b → eqFpFun a b ≡ True → a ≡ b
eqFpFun-sound a b h = eqFpFun-s (eqFpFun-v a b) h

eqBinOp-s : ∀ {a b} → eqBinOp-V a b → eqBinOp a b ≡ True → a ≡ b
eqBinOp-s eqBinOp-1 _ = refl
eqBinOp-s eqBinOp-2 _ = refl
eqBinOp-s eqBinOp-3 _ = refl
eqBinOp-s eqBinOp-4 _ = refl
eqBinOp-s eqBinOp-5 _ = refl
eqBinOp-s eqBinOp-6 _ = refl
eqBinOp-s eqBinOp-7 _ = refl
eqBinOp-s eqBinOp-8 _ = refl
eqBinOp-s eqBinOp-9 _ = refl
eqBinOp-s eqBinOp-10 _ = refl
eqBinOp-s eqBinOp-11 _ = refl
eqBinOp-s eqBinOp-12 _ = refl
eqBinOp-s (eqBinOp-13 a b) h = cong Fp (eqFpOp-sound a b h)
eqBinOp-s (eqBinOp-14 o1 o2 f) h = ⊥-elim (tf h f)

eqBinOp-sound : ∀ a b → eqBinOp a b ≡ True → a ≡ b
eqBinOp-sound a b h = eqBinOp-s (eqBinOp-v a b) h

eqShOp-s : ∀ {a b} → eqShOp-V a b → eqShOp a b ≡ True → a ≡ b
eqShOp-s eqShOp-1 _ = refl
eqShOp-s eqShOp-2 _ = refl
eqShOp-s eqShOp-3 _ = refl
eqShOp-s (eqShOp-4 o1 o2 f) h = ⊥-elim (tf h f)

eqShOp-sound : ∀ a b → eqShOp a b ≡ True → a ≡ b
eqShOp-sound a b h = eqShOp-s (eqShOp-v a b) h

eqRelOp-s : ∀ {a b} → eqRelOp-V a b → eqRelOp a b ≡ True → a ≡ b
eqRelOp-s eqRelOp-1 _ = refl
eqRelOp-s eqRelOp-2 _ = refl
eqRelOp-s eqRelOp-3 _ = refl
eqRelOp-s eqRelOp-4 _ = refl
eqRelOp-s eqRelOp-5 _ = refl
eqRelOp-s eqRelOp-6 _ = refl
eqRelOp-s eqRelOp-7 _ = refl
eqRelOp-s eqRelOp-8 _ = refl
eqRelOp-s eqRelOp-9 _ = refl
eqRelOp-s eqRelOp-10 _ = refl
eqRelOp-s (eqRelOp-11 a b) h = cong FpIs (eqFpRel-sound a b h)
eqRelOp-s (eqRelOp-12 o1 o2 f) h = ⊥-elim (tf h f)

eqRelOp-sound : ∀ a b → eqRelOp a b ≡ True → a ≡ b
eqRelOp-sound a b h = eqRelOp-s (eqRelOp-v a b) h

eqLogOp-s : ∀ {a b} → eqLogOp-V a b → eqLogOp a b ≡ True → a ≡ b
eqLogOp-s eqLogOp-1 _ = refl
eqLogOp-s eqLogOp-2 _ = refl
eqLogOp-s (eqLogOp-3 o1 o2 f) h = ⊥-elim (tf h f)

eqLogOp-sound : ∀ a b → eqLogOp a b ≡ True → a ≡ b
eqLogOp-sound a b h = eqLogOp-s (eqLogOp-v a b) h

eqUnOp-s : ∀ {a b} → eqUnOp-V a b → eqUnOp a b ≡ True → a ≡ b
eqUnOp-s eqUnOp-1 _ = refl
eqUnOp-s eqUnOp-2 _ = refl
eqUnOp-s eqUnOp-3 _ = refl
eqUnOp-s eqUnOp-4 _ = refl
eqUnOp-s eqUnOp-5 _ = refl
eqUnOp-s eqUnOp-6 _ = refl
eqUnOp-s (eqUnOp-7 a b) h = cong FpTo (eqFpFun-sound a b h)
eqUnOp-s (eqUnOp-8 o1 o2 f) h = ⊥-elim (tf h f)

eqUnOp-sound : ∀ a b → eqUnOp a b ≡ True → a ≡ b
eqUnOp-sound a b h = eqUnOp-s (eqUnOp-v a b) h

mutual
  eqE-s : ∀ {a b} → eqE-V a b → eqE a b ≡ True → a ≡ b
  eqE-s (eqE-1 w a v b) h = cong₂ Const (eqW-sound w v (&&-r (eqI a b) _ h)) (eqI-ok′ a b (&&-l (eqI a b) _ h))
  eqE-s (eqE-2 r s) h = cong RegE (reg-eq r s (equality (regName r) (regName s) (&&-l (regName r == regName s) _ h)) (eqW-sound (regW r) (regW s) (&&-r (regName r == regName s) _ h)))
  eqE-s (eqE-3 w a v b) h = cong₂ MemE (eqW-sound w v (&&-r (eqE a b) _ h)) (eqE-sound a b (&&-l (eqE a b) _ h))
  eqE-s (eqE-4 o a b p a' b') h = cong₃ Bin (eqBinOp-sound o p (&&-l (eqBinOp o p) _ h)) (eqE-sound a a' (&&-l (eqE a a') _ (&&-r (eqBinOp o p) _ h))) (eqE-sound b b' (&&-r (eqE a a') _ (&&-r (eqBinOp o p) _ h)))
  eqE-s (eqE-5 o a b p a' b') h = cong₃ Shift (eqShOp-sound o p (&&-l (eqShOp o p) _ h)) (eqE-sound a a' (&&-l (eqE a a') _ (&&-r (eqShOp o p) _ h))) (eqE-sound b b' (&&-r (eqE a a') _ (&&-r (eqShOp o p) _ h)))
  eqE-s (eqE-6 o a b p a' b') h = cong₃ Rel (eqRelOp-sound o p (&&-l (eqRelOp o p) _ h)) (eqE-sound a a' (&&-l (eqE a a') _ (&&-r (eqRelOp o p) _ h))) (eqE-sound b b' (&&-r (eqE a a') _ (&&-r (eqRelOp o p) _ h)))
  eqE-s (eqE-7 o a b p a' b') h = cong₃ Logic (eqLogOp-sound o p (&&-l (eqLogOp o p) _ h)) (eqE-sound a a' (&&-l (eqE a a') _ (&&-r (eqLogOp o p) _ h))) (eqE-sound b b' (&&-r (eqE a a') _ (&&-r (eqLogOp o p) _ h)))
  eqE-s (eqE-8 a b) h = cong Not (eqE-sound a b h)
  eqE-s (eqE-9 o a p b) h = cong₂ Un (eqUnOp-sound o p (&&-l (eqUnOp o p) _ h)) (eqE-sound a b (&&-r (eqUnOp o p) _ h))
  eqE-s (eqE-10 w a v b) h = cong₂ ZExt (eqW-sound w v (&&-r (eqE a b) _ h)) (eqE-sound a b (&&-l (eqE a b) _ h))
  eqE-s (eqE-11 w a v b) h = cong₂ SExt (eqW-sound w v (&&-r (eqE a b) _ h)) (eqE-sound a b (&&-l (eqE a b) _ h))
  eqE-s (eqE-12 w a v b) h = cong₂ Trunc (eqW-sound w v (&&-r (eqE a b) _ h)) (eqE-sound a b (&&-l (eqE a b) _ h))
  eqE-s (eqE-13 c a b c' a' b') h = cong₃ Sel (eqE-sound c c' (&&-l (eqE c c') _ h)) (eqE-sound a a' (&&-l (eqE a a') _ (&&-r (eqE c c') _ h))) (eqE-sound b b' (&&-r (eqE a a') _ (&&-r (eqE c c') _ h)))
  eqE-s (eqE-14 w s v t) h = cong₂ Unk (eqW-sound w v (&&-r (s == t) _ h)) (equality s t (&&-l (s == t) _ h))
  eqE-s (eqE-15 e1 e2 f) h = ⊥-elim (tf h f)

  eqE-sound : ∀ a b → eqE a b ≡ True → a ≡ b
  eqE-sound a b h = eqE-s (eqE-v a b) h
