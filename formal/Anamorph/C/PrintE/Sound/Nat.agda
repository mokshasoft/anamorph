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
open import Anamorph.Word.Arith using (mod2-mod2)
open import Anamorph.C.IntLaws using (result-fits)
open import Anamorph.C.PrintE using (P; MkP; pe; pt; pneg; pw; commonTy; natP)
open import Anamorph.C.PrintE.Sound using (Bound; module Meaning)
open import Anamorph.C.PrintE.Sound.Base using (Shape; common-sh; num-conv-sh; cty2; cut2; bitCut; T-true)
open import Anamorph.Word.Slice using (slice)
open import Data.Nat.Properties using (<⇒<ᵇ)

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

  -- ---------------------------------------------------------------------------
  -- In an unsigned common type of suc k bits, n of them wanted: the
  -- operator wraps around there (never undefined), its low n bits right.

  -- (the printed common type, as that type)
  ptU : ∀ {n va vb} a b (oa : Ok n va a) (ob : Ok n vb b) k → TC a b ≡ Ty false (+ suc k) →
        commonTy (pt a) (pt b) ≡ Ty false (+ suc k)
  ptU a b oa ob k eqT = trans (sym (tcEq a b oa ob)) eqT

  module Wide {n va vb} (a b : P) (oa : Ok n va a) (ob : Ok n vb b) (k : ℕ) (eqT : TC a b ≡ Ty false (+ suc k)) where
    TU : CTy
    TU = Ty false (+ suc k)
    xU yU : ℕ
    xU = cast TU (CS.tyOf (pe a)) (Ok.okX oa)
    yU = cast TU (CS.tyOf (pe b)) (Ok.okX ob)

    -- (both operands, in that type)
    evU : ∀ cop → (∀ X Y → CS.evalBin cop X Y ≡ CS.both cop X Y) →
          CS.eval (EBin cop (pe a) (pe b)) ≡ CS.arith cop TU (+ xU) (+ yU)
    evU cop eb =
      trans (eb (pe a) (pe b))
      (trans (bothEq cop (pe a) (pe b) (Ok.okX oa) (Ok.okX ob) (Ok.okEv oa) (Ok.okEv ob))
             (cong (λ U → CS.arith cop U (num U (cast U (CS.tyOf (pe a)) (Ok.okX oa))) (num U (cast U (CS.tyOf (pe b)) (Ok.okX ob)))) eqT))

    -- A result R0 below 2^(suc k), its low n bits v: the printed operation.
    okU : ∀ cop v R0 → (∀ A B → CS.tyBin cop A B ≡ common A B) → CS.eval (EBin cop (pe a) (pe b)) ≡ just R0 →
          R0 < 2 ^ suc k → mod2 n (+ R0) ≡ v →
          Ok n v (MkP (EBin cop (pe a) (pe b)) (commonTy (pt a) (pt b)) false (+ suc k))
    okU cop v R0 ty ev lt low =
      ok (trans (ty (CS.tyOf (pe a)) (CS.tyOf (pe b))) (tcEq a b oa ob)) R0 ev
         (trans (cong (λ U → mod2 n (num U R0)) (ptU a b oa ob k eqT)) low)
         (subst (λ U → fits (Ty false (+ suc k)) (num U R0) ≡ true) (sym (ptU a b oa ob k eqT)) (T-true (R0 ℕ.<ᵇ 2 ^ suc k) (<⇒<ᵇ lt)))
         (subst Shape (sym (ptU a b oa ob k eqT)) (false , k , refl))
         (suc k , refl)
         (subst (λ U → R0 < 2 ^ ℤ.∣ tbits U ∣) (sym (ptU a b oa ob k eqT)) lt)

  -- +, -, *
  wideGen : ∀ cop (op : ℤ → ℤ → ℤ) →
            (∀ X Y → CS.evalBin cop X Y ≡ CS.both cop X Y) →
            (∀ A B → CS.tyBin cop A B ≡ common A B) →
            (∀ U x y → CS.arith cop U x y ≡ result U (op x y)) →
            (∀ n x y → mod2 n (op (+ mod2 n x) y) ≡ mod2 n (op x y)) →
            (∀ n x y → mod2 n (op x (+ mod2 n y)) ≡ mod2 n (op x y)) →
            ∀ n va vb a b (oa : Ok n va a) (ob : Ok n vb b) k →
            TC a b ≡ Ty false (+ suc k) → n ℕ.≤ suc k →
            Ok n (mod2 n (op (+ va) (+ vb))) (MkP (EBin cop (pe a) (pe b)) (commonTy (pt a) (pt b)) false (+ suc k))
  wideGen cop op eb ty ar L R n va vb a b oa ob k eqT le =
    Wide.okU a b oa ob k eqT cop (mod2 n (op (+ va) (+ vb)))
      (conv (Ty false (+ suc k)) (op (+ Wide.xU a b oa ob k eqT) (+ Wide.yU a b oa ob k eqT))) ty
      (trans (Wide.evU a b oa ob k eqT cop eb) (ar (Ty false (+ suc k)) _ _))
      (mod2-< (suc k) (op (+ Wide.xU a b oa ob k eqT) (+ Wide.yU a b oa ob k eqT)))
      (trans (cut2 op L R le (zOf a oa) (zOf b ob))
             (cong₂ (λ u v → mod2 n (op (+ u) (+ v))) (zLow a oa) (zLow b ob)))

  -- &, |, ^
  wideBit : ∀ cop (bop : ℕ → ℕ → ℕ) →
            (∀ X Y → CS.evalBin cop X Y ≡ CS.both cop X Y) →
            (∀ A B → CS.tyBin cop A B ≡ common A B) →
            (∀ U x y → CS.arith cop U x y ≡ just (bop (conv U x) (conv U y))) →
            (∀ o w W x y → o ℕ.+ w ℕ.≤ W → slice o w (mod2 W (+ bop x y)) ≡ mod2 w (+ bop (slice o w x) (slice o w y))) →
            (∀ W x y → x < 2 ^ W → y < 2 ^ W → bop x y < 2 ^ W) →
            ∀ n va vb a b (oa : Ok n va a) (ob : Ok n vb b) k →
            TC a b ≡ Ty false (+ suc k) → n ℕ.≤ suc k →
            Ok n (mod2 n (+ bop va vb)) (MkP (EBin cop (pe a) (pe b)) (commonTy (pt a) (pt b)) false (+ suc k))
  wideBit cop bop eb ty ar S Bd n va vb a b oa ob k eqT le =
    Wide.okU a b oa ob k eqT cop (mod2 n (+ bop va vb))
      (bop (conv (Ty false (+ suc k)) (+ Wide.xU a b oa ob k eqT)) (conv (Ty false (+ suc k)) (+ Wide.yU a b oa ob k eqT))) ty
      (trans (Wide.evU a b oa ob k eqT cop eb) (ar (Ty false (+ suc k)) _ _))
      (Bd (suc k) _ _ (mod2-< (suc k) (+ Wide.xU a b oa ob k eqT)) (mod2-< (suc k) (+ Wide.yU a b oa ob k eqT)))
      (trans (cong₂ (λ u v → mod2 n (+ bop u v)) (mod2-mod2 (suc k) (zOf a oa)) (mod2-mod2 (suc k) (zOf b ob)))
      (trans (bitCut bop S le (zOf a oa) (zOf b ob))
             (cong₂ (λ u v → mod2 n (+ bop u v)) (zLow a oa) (zLow b ob))))
