-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: Anamorph.C.PrintE is compiled by agda2hs.)
--
-- An operator in its operands' own common type (plan 0.16, section 4,
-- C6b, Print.hs's choices in PrintE): where the conversions keep both
-- numbers and the result fits, C computes the numbers' result exactly,
-- with no undefined behaviour; its low bits are then the IR's.
module Anamorph.C.PrintE.Sound.Nat where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.Nat.Base as ℕ using (ℕ; suc; _^_; _<_)
open import Data.Maybe.Base using (Maybe; just; _>>=_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂; subst; sym)

open import Anamorph.C.Syntax using (CTy; Ty; COp; CE; EBin) renaming (bits to tbits)
open import Anamorph.C.Int using (fits; num; conv; cast; common; result; CEnv; module Sem)
open import Anamorph.Word using (mod2)
open import Anamorph.Word.Laws using (mod2-<)
open import Anamorph.C.IntLaws using (result-fits)
open import Anamorph.C.PrintE using (P; MkP; pe; pt; pneg; pw; commonTy; natP)
open import Anamorph.C.PrintE.Sound using (Bound; module Meaning)
open import Anamorph.C.PrintE.Sound.Base using (Shape; common-sh; num-conv-sh; cty2)

-- (an operation's result that fits its shaped type: defined, converted)
result-sh : ∀ U → Shape U → ∀ z → fits U z ≡ true → result U z ≡ just (conv U z)
result-sh .(Ty s (+ suc m)) (s , m , refl) z h = result-fits s m z h

module NatM (j : ℕ) (ρ : CEnv) where
  open Meaning j ρ

  -- (an operand's number, before the conversions)
  zOf : ∀ p {n v} → Ok n v p → ℤ
  zOf p o = num (CS.tyOf (pe p)) (Ok.okX o)

  zLow : ∀ p {n v} (o : Ok n v p) → mod2 n (zOf p o) ≡ v
  zLow p {n} o = trans (cong (λ U → mod2 n (num U (Ok.okX o))) (Ok.okTy o)) (Ok.okLow o)

  -- (the common type of the operands' types)
  TC : ∀ a b → CTy
  TC a b = common (CS.tyOf (pe a)) (CS.tyOf (pe b))

  -- (both operands evaluated, then the operation in their common type)
  bothEq : ∀ cop ea eb xa xb → CS.eval ea ≡ just xa → CS.eval eb ≡ just xb →
           CS.both cop ea eb ≡
           CS.arith cop (common (CS.tyOf ea) (CS.tyOf eb))
             (num (common (CS.tyOf ea) (CS.tyOf eb)) (cast (common (CS.tyOf ea) (CS.tyOf eb)) (CS.tyOf ea) xa))
             (num (common (CS.tyOf ea) (CS.tyOf eb)) (cast (common (CS.tyOf ea) (CS.tyOf eb)) (CS.tyOf eb) xb))
  bothEq cop ea eb xa xb e1 e2 =
    cong₂ (λ ma mb → ma >>= λ x → mb >>= λ y →
             CS.arith cop (common (CS.tyOf ea) (CS.tyOf eb))
               (num (common (CS.tyOf ea) (CS.tyOf eb)) (cast (common (CS.tyOf ea) (CS.tyOf eb)) (CS.tyOf ea) x))
               (num (common (CS.tyOf ea) (CS.tyOf eb)) (cast (common (CS.tyOf ea) (CS.tyOf eb)) (CS.tyOf eb) y)))
          e1 e2

  -- (the operands' common type: the printed one, shaped)
  tcEq : ∀ {n va vb} a b (oa : Ok n va a) (ob : Ok n vb b) → TC a b ≡ commonTy (pt a) (pt b)
  tcEq a b oa ob = trans (cong₂ common (Ok.okTy oa) (Ok.okTy ob)) (sym (cty2 (pt a) (pt b) (Ok.okSh oa) (Ok.okSh ob)))

  tcSh : ∀ {n va vb} a b (oa : Ok n va a) (ob : Ok n vb b) → Shape (TC a b)
  tcSh a b oa ob = subst Shape (sym (cong₂ common (Ok.okTy oa) (Ok.okTy ob))) (common-sh (pt a) (pt b) (Ok.okSh oa) (Ok.okSh ob))

  -- +, -, *: where both numbers keep in the common type and the result
  -- fits it, the operator in that type is the numbers' result, its low n
  -- bits the IR's, within the bound given.
  natGen : ∀ cop (op : ℤ → ℤ → ℤ) →
           (∀ X Y → CS.evalBin cop X Y ≡ CS.both cop X Y) →
           (∀ A B → CS.tyBin cop A B ≡ common A B) →
           (∀ U x y → CS.arith cop U x y ≡ result U (op x y)) →
           (∀ n x y → mod2 n (op (+ mod2 n x) y) ≡ mod2 n (op x y)) →
           (∀ n x y → mod2 n (op x (+ mod2 n y)) ≡ mod2 n (op x y)) →
           ∀ n va vb a b (oa : Ok n va a) (ob : Ok n vb b) neg w →
           num (TC a b) (cast (TC a b) (CS.tyOf (pe a)) (Ok.okX oa)) ≡ zOf a oa →
           num (TC a b) (cast (TC a b) (CS.tyOf (pe b)) (Ok.okX ob)) ≡ zOf b ob →
           fits (TC a b) (op (zOf a oa) (zOf b ob)) ≡ true →
           Bound neg (+ w) (op (zOf a oa) (zOf b ob)) →
           Ok n (mod2 n (op (+ va) (+ vb))) (natP cop a b neg (+ w))
  natGen cop op eb ty ar L R n va vb a b oa ob neg w ka kb ft bd =
    ok (trans (ty (CS.tyOf (pe a)) (CS.tyOf (pe b))) (tcEq a b oa ob))
       (conv (TC a b) (op (zOf a oa) (zOf b ob)))
       (trans (eb (pe a) (pe b))
       (trans (bothEq cop (pe a) (pe b) (Ok.okX oa) (Ok.okX ob) (Ok.okEv oa) (Ok.okEv ob))
       (trans (cong₂ (CS.arith cop (TC a b)) ka kb)
       (trans (ar (TC a b) (zOf a oa) (zOf b ob))
              (result-sh (TC a b) (tcSh a b oa ob) (op (zOf a oa) (zOf b ob)) ft)))))
       (trans (cong (λ U → mod2 n (num U (conv (TC a b) (op (zOf a oa) (zOf b ob))))) (sym (tcEq a b oa ob)))
       (trans (cong (mod2 n) (num-conv-sh (TC a b) (tcSh a b oa ob) (op (zOf a oa) (zOf b ob)) ft))
       (trans (sym (L n (zOf a oa) (zOf b ob)))
       (trans (sym (R n (+ mod2 n (zOf a oa)) (zOf b ob)))
              (cong₂ (λ u v → mod2 n (op (+ u) (+ v))) (zLow a oa) (zLow b ob))))))
       (subst (Bound neg (+ w))
              (sym (trans (cong (λ U → num U (conv (TC a b) (op (zOf a oa) (zOf b ob)))) (sym (tcEq a b oa ob)))
                          (num-conv-sh (TC a b) (tcSh a b oa ob) (op (zOf a oa) (zOf b ob)) ft)))
              bd)
       (subst Shape (tcEq a b oa ob) (tcSh a b oa ob))
       (w , refl)
       (subst (λ U → conv (TC a b) (op (zOf a oa) (zOf b ob)) < 2 ^ ℤ.∣ tbits U ∣) (tcEq a b oa ob)
              (mod2-< ℤ.∣ tbits (TC a b) ∣ (op (zOf a oa) (zOf b ob))))
