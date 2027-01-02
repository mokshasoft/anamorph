-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it imports Anamorph.IR.Simplify; formal/check.sh refuses
-- what --safe would.)
--
-- The flags of an addition and a subtraction: each builder of
-- Anamorph.Isa.Build has the value Anamorph.Isa.Op gives it, where its
-- operands have theirs, in every machine.
open import Anamorph.IR.Eval using (Machine)

module Anamorph.Isa.Build.Flags (M : Machine) where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Bool.Base as B using (Bool; true; false)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ℤP
open import Data.Maybe.Base using (just)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; _^_; _≡ᵇ_; _∸_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using (cong; cong₂; subst; sym; trans)

open import Anamorph.IR.Expr
open import Anamorph.IR.Typing
open import Anamorph.IR.Range using (widthOf-sound)
open import Anamorph.Isa.Build
open import Anamorph.Isa.Build.Has M
import Anamorph.Isa.Op as Op
open Op using (Sum; isNeg; isZero; addWith; subWith; exactAddS; exactSubS)
open import Anamorph.Isa.Op.Bits using (isNeg-and; isNeg-xor)
import Anamorph.Isa.Op.Laws as L
open import Anamorph.Isa.Op.Wide using (signed-fit; addS-in; subS-in)
import Anamorph.Word as Word
open Word using (mod2; signed; sext; bit)
open import Anamorph.Word.Arith using (mod2-+ˡ; mod2-+ʳ; mod2--ˡ; mod2--ʳ)
open import Anamorph.Word.Laws using (mod2-0; mod2-id; mod2-signed; signed-small)

-- ---------------------------------------------------------------------------
-- Of one value

private
  signed-0 : ∀ w → 0 < w → signed w 0 ≡ + 0
  signed-0 w _ = signed-small w 0 (NP.m^n>0 2 (w ∸ 1))

  slt-0 : ∀ w x → 0 < w → Word.slt w x (mod2 w (+ 0)) ≡ (signed w x ℤ.<ᵇ + 0)
  slt-0 w x p = cong (signed w x ℤ.<ᵇ_) (trans (cong (signed w) (mod2-0 w)) (signed-0 w p))

  sle-0 : ∀ w x → 0 < w → Word.sle w x (mod2 w (+ 0)) ≡ (signed w x ℤ.≤ᵇ + 0)
  sle-0 w x p = cong (signed w x ℤ.≤ᵇ_) (trans (cong (signed w) (mod2-0 w)) (signed-0 w p))

  bool-bit : ∀ b → bool b ≡ bit b
  bool-bit true  = refl
  bool-bit false = refl

  bool-if : ∀ c p q → (B.if c then bool p else bool q) ≡ bool (B.if c then p else q)
  bool-if true  p q = refl
  bool-if false p q = refl

zeroB-ok : ∀ {a w x} → Has a w x → Has (zeroB a) W1 (bool (isZero x))
zeroB-ok {w = w} {x} h = to (cong (λ z → bool (x ≡ᵇ z)) (mod2-0 (bits w))) (h-rel h (h-kOf (+ 0) h) refl)

negB-ok : ∀ {a w x} → Has a w x → Has (negB a) W1 (bool (isNeg (bits w) x))
negB-ok {w = w} {x} h = to (cong bool (slt-0 (bits w) x (bits>0 w))) (h-rel h (h-kOf (+ 0) h) refl)

-- ---------------------------------------------------------------------------
-- a + b, a - b

module _ {a b : Expr} {w : W} {x y : ℕ} (ha : Has a w x) (hb : Has b w y) where
  private
    n  = bits w
    p  = bits>0 w
    lx = below ha
    ly = below hb
    S  = addWith n x y false
    D  = subWith n x y false

  add-ok : Has (Bin Add a b) w (Op.value S)
  add-ok = h-bin ha hb (cong just (cong (mod2 n) (sym (ℤP.+-identityʳ (+ x ℤ.+ + y)))))

  sub-ok : Has (Bin Sub a b) w (Op.value D)
  sub-ok = h-bin ha hb (cong just (cong (mod2 n) (sym (ℤP.+-identityʳ (+ x ℤ.- + y)))))

  carryAdd-ok : Has (carryAdd a b) W1 (bool (Op.carry S))
  carryAdd-ok = to (cong bool (sym (L.carry-add n x y false lx ly))) (h-rel add-ok ha refl)

  borrow-ok : Has (borrow a b) W1 (bool (Op.carry D))
  borrow-ok = to (cong bool (sym (L.borrow-sub n x y false))) (h-rel ha hb refl)

  unborrowed-ok : Has (unborrowed a b) W1 (bool (Op.noBorrow D))
  unborrowed-ok = to (cong bool (trans (le-not y x) (cong B.not (sym (L.borrow-sub n x y false))))) (h-rel ha hb refl)
    where
    le-not : ∀ y x → Word.ule y x ≡ B.not (Word.ult x y)
    le-not zero    x       = refl
    le-not (suc y) zero    = refl
    le-not (suc y) (suc x) = le-not y x

  -- | After a compare, from its operands.
  equal-ok : Has (Rel Eq a b) W1 (bool (isZero (Op.value D)))
  equal-ok = to (cong bool (sym (L.zero-sub n x y lx ly))) (h-rel ha hb refl)

  less-ok : Has (Rel Lt a b) W1 (bool (Op.less (Op.cmpFlags n x y)))
  less-ok = to (cong bool (sym (L.less-cmp n x y p lx ly))) (h-rel ha hb refl)

  lessEq-ok : Has (Rel Le a b) W1 (bool (Op.lessEq (Op.cmpFlags n x y)))
  lessEq-ok = to (cong bool (sym (L.lessEq-cmp n x y p lx ly))) (h-rel ha hb refl)

  -- (below or equal, x86's BE, and its opposite, ARM's HI)
  belowEq-ok : Has (Rel ULe a b) W1 (bool (Op.belowEqB (Op.cmpFlags n x y)))
  belowEq-ok = to (cong bool (trans (le-or x y) (sym (cong₂ B._∨_ (L.borrow-sub n x y false) (L.zero-sub n x y lx ly))))) (h-rel ha hb refl)
    where
    le-or : ∀ x y → Word.ule x y ≡ (Word.ult x y B.∨ (x ≡ᵇ y))
    le-or zero    zero    = refl
    le-or zero    (suc y) = refl
    le-or (suc x) zero    = refl
    le-or (suc x) (suc y) = le-or x y

  above-ok : Has (Rel UGt a b) W1 (bool (B.not (Op.belowEqB (Op.cmpFlags n x y))))
  above-ok = to (cong bool (trans (gt-not x y) (cong B.not (sym (cong₂ B._∨_ (L.borrow-sub n x y false) (L.zero-sub n x y lx ly)))))) (h-rel ha hb refl)
    where
    gt-not : ∀ x y → Word.ult y x ≡ B.not (Word.ult x y B.∨ (x ≡ᵇ y))
    gt-not zero    zero    = refl
    gt-not zero    (suc y) = refl
    gt-not (suc x) zero    = refl
    gt-not (suc x) (suc y) = gt-not x y

-- | Overflow, from the signs: r has the result, however it is written.
module _ {a b r : Expr} {w : W} {x y : ℕ} (c : Bool) (ha : Has a w x) (hb : Has b w y) where
  private
    n  = bits w
    p  = bits>0 w
    lx = below ha
    ly = below hb

    -- the sign of (s ^ t) & (u ^ v)
    signs : ∀ {e f g h s t u v} → Has e w s → Has f w t → Has g w u → Has h w v
          → Has (negB (Bin And (Bin Xor e f) (Bin Xor g h))) W1
                (bool ((isNeg n s B.xor isNeg n t) B.∧ (isNeg n u B.xor isNeg n v)))
    signs {s = s} {t} {u} {v} he hf hg hh =
      to (cong bool (trans (isNeg-and n (Word.xor n s t) (Word.xor n u v) p (below l) (below q))
           (cong₂ B._∧_ (isNeg-xor n s t p (below he) (below hf)) (isNeg-xor n u v p (below hg) (below hh)))))
         (negB-ok (h-bin l q refl))
      where
      l : Has (Bin Xor _ _) w (Word.xor n s t)
      l = h-bin he hf refl
      q : Has (Bin Xor _ _) w (Word.xor n u v)
      q = h-bin hg hh refl

  overAdd-ok : Has r w (Op.value (addWith n x y c)) → Has (overAdd a b r) W1 (bool (Op.over (addWith n x y c)))
  overAdd-ok hr = to (cong bool (sym (L.over-add n x y c p lx ly))) (signs ha hr hb hr)

  overSub-ok : Has r w (Op.value (subWith n x y c)) → Has (overSub a b r) W1 (bool (Op.over (subWith n x y c)))
  overSub-ok hr = to (cong bool (sym (L.over-sub n x y c p lx ly))) (signs ha hb ha hr)

-- ---------------------------------------------------------------------------
-- With a carry in, or a borrow

private
  -- a width wider than one bit, known by the operand
  zextBit : ∀ {a c w x q} → W1 <W w → Has a w x → Has c W1 (bool q) → Has (ZExt (widthOf a) c) w (bit q)
  zextBit {a} {c} {w} {q = q} l ha hc =
    to (bool-bit q) (subst (λ u → Has (ZExt u c) w (bool q)) (sym (widthOf-sound (typed ha))) (h-zext l hc))

module _ {a b c : Expr} {w : W} {x y : ℕ} {q : Bool} (l : W1 <W w) (ha : Has a w x) (hb : Has b w y) (hc : Has c W1 (bool q)) where
  private
    n  = bits w
    lx = below ha
    ly = below hb

  addC-ok : Has (addC a b c) w (Op.value (addWith n x y q))
  addC-ok = h-bin (h-bin {o = Add} ha hb refl) (zextBit l ha hc) (cong just (mod2-+ˡ n (+ x ℤ.+ + y) (+ bit q)))

  subC-ok : Has (subC a b c) w (Op.value (subWith n x y q))
  subC-ok = h-bin (h-bin {o = Sub} ha hb refl) (zextBit l ha hc) (cong just (mod2--ˡ n (+ x ℤ.- + y) (+ bit q)))

  carryAddC-ok : ∀ {r} → Has r w (Op.value (addWith n x y q)) → Has (carryAddC a r c) W1 (bool (Op.carry (addWith n x y q)))
  carryAddC-ok hr = to (trans (bool-if q _ _) (cong bool (sym (L.carry-add n x y q lx ly)))) (h-sel hc (h-rel hr ha refl) (h-rel hr ha refl))

  borrowC-ok : Has (borrowC a b c) W1 (bool (Op.carry (subWith n x y q)))
  borrowC-ok = to (trans (bool-if q _ _) (cong bool (sym (L.borrow-sub n x y q)))) (h-sel hc (h-rel ha hb refl) (h-rel ha hb refl))

-- ---------------------------------------------------------------------------
-- Exact, in 64 bits

-- at most 32 bits, and two more are within 64
narrow : ∀ {w} → w <W W64 → suc (suc (bits w ∸ 1)) ≤ 63
narrow 1<64  = s≤s (s≤s z≤n)
narrow 8<64  = NP.≤ᵇ⇒≤ 9 63 _
narrow 16<64 = NP.≤ᵇ⇒≤ 17 63 _
narrow 32<64 = NP.≤ᵇ⇒≤ 33 63 _

private
  add64 : ∀ u v → Word.add 64 (mod2 64 u) (mod2 64 v) ≡ mod2 64 (u ℤ.+ v)
  add64 u v = trans (mod2-+ˡ 64 u (+ mod2 64 v)) (mod2-+ʳ 64 u v)

  sub64 : ∀ u v → Word.sub 64 (mod2 64 u) (mod2 64 v) ≡ mod2 64 (u ℤ.- v)
  sub64 u v = trans (mod2--ˡ 64 u (+ mod2 64 v)) (mod2--ʳ 64 u v)

  -- the exact results as signed 64-bit numbers
  addS-64 : ∀ n x y c → 0 < n → suc (suc (n ∸ 1)) ≤ 63 → x < 2 ^ n → y < 2 ^ n → signed 64 (mod2 64 (exactAddS n x y c)) ≡ exactAddS n x y c
  addS-64 (suc v) x y c _ le lx ly = signed-fit 63 (exactAddS (suc v) x y c) (addS-in v 63 x y c le lx ly)

  subS-64 : ∀ n x y c → 0 < n → suc (suc (n ∸ 1)) ≤ 63 → x < 2 ^ n → y < 2 ^ n → signed 64 (mod2 64 (exactSubS n x y c)) ≡ exactSubS n x y c
  subS-64 (suc v) x y c _ le lx ly = signed-fit 63 (exactSubS (suc v) x y c) (subS-in v 63 x y c le lx ly)

module _ {a b : Expr} {w : W} {x y : ℕ} (l : w <W W64) (ha : Has a w x) (hb : Has b w y) where
  private
    n = bits w

  exactAddB-ok : Has (exactAddB a b) W64 (mod2 64 (exactAddS n x y false))
  exactAddB-ok = h-bin (h-sext l ha) (h-sext l hb) (cong just (trans (add64 (signed n x) (signed n y)) (cong (mod2 64) (sym (ℤP.+-identityʳ (signed n x ℤ.+ signed n y))))))

  exactSubB-ok : Has (exactSubB a b) W64 (mod2 64 (exactSubS n x y false))
  exactSubB-ok = h-bin (h-sext l ha) (h-sext l hb) (cong just (trans (sub64 (signed n x) (signed n y)) (cong (mod2 64) (sym (ℤP.+-identityʳ (signed n x ℤ.- signed n y))))))

  exactAddCB-ok : ∀ {c q} → Has c W1 (bool q) → Has (exactAddCB a b c) W64 (mod2 64 (exactAddS n x y q))
  exactAddCB-ok {q = q} hc =
    h-bin (h-bin {o = Add} (h-sext l ha) (h-sext l hb) (cong just (add64 (signed n x) (signed n y)))) (to (bool-bit q) (h-zext 1<64 hc))
      (cong just (mod2-+ˡ 64 (signed n x ℤ.+ signed n y) (+ bit q)))

  exactSubCB-ok : ∀ {c q} → Has c W1 (bool q) → Has (exactSubCB a b c) W64 (mod2 64 (exactSubS n x y q))
  exactSubCB-ok {q = q} hc =
    h-bin (h-bin {o = Sub} (h-sext l ha) (h-sext l hb) (cong just (sub64 (signed n x) (signed n y)))) (to (bool-bit q) (h-zext 1<64 hc))
      (cong just (mod2--ˡ 64 (signed n x ℤ.- signed n y) (+ bit q)))

-- | N xor V, and Z or that: the exact sum e, compared with 0.
module _ {a b e : Expr} {w : W} {x y : ℕ} (c : Bool) (l : w <W W64) (ha : Has a w x) (hb : Has b w y) where
  private
    n  = bits w
    p  = bits>0 w
    lx = below ha
    ly = below hb

  module _ (he : Has e W64 (mod2 64 (exactAddS n x y c))) where
    lessAdd-ok : Has (belowZero e) W1 (bool (L.signLess n (addWith n x y c)))
    lessAdd-ok = to (cong bool (trans (slt-0 64 (mod2 64 (exactAddS n x y c)) (bits>0 W64)) (trans (cong (ℤ._<ᵇ + 0) (addS-64 n x y c p (narrow l) lx ly)) (sym (L.less-add n x y c p lx ly)))))
                    (h-rel he (h-kOf (+ 0) he) refl)

    lessEqAdd-ok : Has (notAboveZero e) W1 (bool (isZero (Op.value (addWith n x y c)) B.∨ L.signLess n (addWith n x y c)))
    lessEqAdd-ok = to (cong bool (trans (sle-0 64 (mod2 64 (exactAddS n x y c)) (bits>0 W64)) (trans (cong (ℤ._≤ᵇ + 0) (addS-64 n x y c p (narrow l) lx ly)) (sym (L.lessEq-add n x y c p lx ly)))))
                      (h-rel he (h-kOf (+ 0) he) refl)

  module _ (he : Has e W64 (mod2 64 (exactSubS n x y c))) where
    lessSub-ok : Has (belowZero e) W1 (bool (L.signLess n (subWith n x y c)))
    lessSub-ok = to (cong bool (trans (slt-0 64 (mod2 64 (exactSubS n x y c)) (bits>0 W64)) (trans (cong (ℤ._<ᵇ + 0) (subS-64 n x y c p (narrow l) lx ly)) (sym (L.less-sub n x y c p lx ly)))))
                    (h-rel he (h-kOf (+ 0) he) refl)

    lessEqSub-ok : Has (notAboveZero e) W1 (bool (isZero (Op.value (subWith n x y c)) B.∨ L.signLess n (subWith n x y c)))
    lessEqSub-ok = to (cong bool (trans (sle-0 64 (mod2 64 (exactSubS n x y c)) (bits>0 W64)) (trans (cong (ℤ._≤ᵇ + 0) (subS-64 n x y c p (narrow l) lx ly)) (sym (L.lessEq-sub n x y c p lx ly)))))
                      (h-rel he (h-kOf (+ 0) he) refl)
