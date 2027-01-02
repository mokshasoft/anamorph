-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it imports Anamorph.IR.Simplify; formal/check.sh refuses
-- what --safe would.)
--
-- The simplifier keeps the width: if e ∶ w, then simplifyT m e ∶ w.
-- The boundary in Disasm.IR.Typed.Simplify rebuilds the
-- GADT from the result; by this, it always can.
--
-- A lemma a function of Anamorph.IR.Simplify, by its view (Views.agda): a
-- case a clause. The fuel is an argument of each, so the termination
-- checker sees bin (More f) call with f; where logicE and shift call
-- themselves with the same fuel, they do on a part of their operand, and
-- so here on a part of its typing.
module Anamorph.IR.Simplify.Typing where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤; tt)
open import Data.Integer.Base using (+_)
open import Data.Maybe.Base using (just; nothing)
open import Relation.Binary.PropositionalEquality using (subst; sym; trans)

open import Haskell.Prelude hiding (Eq; ⊤; tt)

open import Anamorph.IR.Expr
open import Anamorph.IR.Equal using (eqE)
open import Anamorph.IR.Typing
open import Anamorph.IR.Eval using (Machine; module Meaning)
open import Anamorph.IR.EvalI
open import Anamorph.IR.EvalI.Model using (mod2I-okW; hs)
open import Anamorph.IR.EvalI.Closed using (ClosedAgree; closed-of)
open import Anamorph.IR.Range using (widthOf-sound; range)
open import Anamorph.IR.Simplify
open import Anamorph.Fuel
open import Anamorph.IR.Simplify.Views
open import Anamorph.Word.Laws using (mod2-<)
open import Anamorph.Prim

-- ---------------------------------------------------------------------------
-- Small things

-- agda2hs's if (dependent: each branch knows the condition), by cases
if-elim : ∀ {A : Set} (P : A → Set) (g : Bool) {x y : A} →
          (g ≡ True → P x) → (g ≡ False → P y) → P (if g then x else y)
if-elim P True  t _ = t refl
if-elim P False _ e = e refl

ifT : ∀ {w} (g : Bool) {x y : Expr} → (g ≡ True → x ∶ w) → y ∶ w → (if g then x else y) ∶ w
ifT {w} g t e = if-elim (_∶ w) g t (λ _ → e)

back : ∀ {A : Set} (P : A → Set) {x y : A} → x ≡ y → P y → P x
back P eq p = subst P (sym eq) p

&&-l : ∀ a b → (a && b) ≡ True → a ≡ True
&&-l True  _ _ = refl
&&-l False _ ()

&&-r : ∀ a b → (a && b) ≡ True → b ≡ True
&&-r True  _ p = p
&&-r False _ ()

eqW-sound : ∀ u v → eqW u v ≡ True → u ≡ v
eqW-sound W1  W1  _ = refl
eqW-sound W8  W8  _ = refl
eqW-sound W16 W16 _ = refl
eqW-sound W32 W32 _ = refl
eqW-sound W64 W64 _ = refl
eqW-sound W1  W8  ()
eqW-sound W1  W16 ()
eqW-sound W1  W32 ()
eqW-sound W1  W64 ()
eqW-sound W8  W1  ()
eqW-sound W8  W16 ()
eqW-sound W8  W32 ()
eqW-sound W8  W64 ()
eqW-sound W16 W1  ()
eqW-sound W16 W8  ()
eqW-sound W16 W32 ()
eqW-sound W16 W64 ()
eqW-sound W32 W1  ()
eqW-sound W32 W8  ()
eqW-sound W32 W16 ()
eqW-sound W32 W64 ()
eqW-sound W64 W1  ()
eqW-sound W64 W8  ()
eqW-sound W64 W16 ()
eqW-sound W64 W32 ()

ltW-sound : ∀ u v → ltW u v ≡ True → u <W v
ltW-sound W1  W8  _ = 1<8
ltW-sound W1  W16 _ = 1<16
ltW-sound W1  W32 _ = 1<32
ltW-sound W1  W64 _ = 1<64
ltW-sound W8  W16 _ = 8<16
ltW-sound W8  W32 _ = 8<32
ltW-sound W8  W64 _ = 8<64
ltW-sound W16 W32 _ = 16<32
ltW-sound W16 W64 _ = 16<64
ltW-sound W32 W64 _ = 32<64
ltW-sound W1  W1  ()
ltW-sound W8  W1  ()
ltW-sound W8  W8  ()
ltW-sound W16 W1  ()
ltW-sound W16 W8  ()
ltW-sound W16 W16 ()
ltW-sound W32 W1  ()
ltW-sound W32 W8  ()
ltW-sound W32 W16 ()
ltW-sound W32 W32 ()
ltW-sound W64 W1  ()
ltW-sound W64 W8  ()
ltW-sound W64 W16 ()
ltW-sound W64 W32 ()
ltW-sound W64 W64 ()

-- | A typed expression at its own width.
self : ∀ {e w} → e ∶ w → e ∶ widthOf e
self {e} te = subst (e ∶_) (sym (widthOf-sound te)) te

-- | Of the same width as a typed expression.
sameAs : ∀ {e x u w} → e ∶ u → eqW (widthOf e) w ≡ True → x ∶ u → x ∶ w
sameAs {e} {x} te p tx = subst (x ∶_) (trans (sym (widthOf-sound te)) (eqW-sound _ _ p)) tx

-- | Of the width of a typed expression, which is v.
toWidth : ∀ {e x v w} → e ∶ w → eqW (widthOf e) v ≡ True → x ∶ v → x ∶ w
toWidth {e} {x} te p tx = subst (x ∶_) (trans (sym (eqW-sound _ _ p)) (widthOf-sound te)) tx

-- | A maybe-expression, typed when it is one.
TM : W → Maybe Expr → Set
TM _ Nothing  = ⊤
TM w (Just e) = e ∶ w

TP : W → Maybe (Expr × Integer) → Set
TP _ Nothing        = ⊤
TP w (Just (x , _)) = x ∶ w

orElseM-t : ∀ {w} m d → TM w m → d ∶ w → orElseM m d ∶ w
orElseM-t (Just _) _ te _  = te
orElseM-t Nothing  _ _  td = td

mapE-t : ∀ {w} (f : Expr → Expr) m → (∀ {e} → e ∶ w → f e ∶ w) → TM w m → TM w (mapE f m)
mapE-t f (Just _) h te = h te
mapE-t f Nothing  _ _  = tt

cnst-t : ∀ w k → cnst w k ∶ w
cnst-t w k = back (λ z → Const w z ∶ w) (mod2I-okW w k) (tConst (mod2-< (bits w) k))

kOf-t : ∀ {x w} k → x ∶ w → kOf x k ∶ w
kOf-t {x} k tx = subst (kOf x k ∶_) (widthOf-sound tx) (cnst-t (widthOf x) k)

-- ---------------------------------------------------------------------------
-- Widths

zextTo-t : ∀ {u} v e → e ∶ u → TM v (zextTo v e)
zextTo-t v e te = if-elim (TM v) (eqW (widthOf e) v) (λ p → sameAs te p te)
  (λ _ → if-elim (TM v) (ltW (widthOf e) v) (λ p → tZExt (ltW-sound _ _ p) (self te)) (λ _ → tt))

sextTo-t : ∀ {u} v e → e ∶ u → TM v (sextTo v e)
sextTo-t v e te = if-elim (TM v) (eqW (widthOf e) v) (λ p → sameAs te p te)
  (λ _ → if-elim (TM v) (ltW (widthOf e) v) (λ p → tSExt (ltW-sound _ _ p) (self te)) (λ _ → tt))

truncTo-t : ∀ {u} v e → e ∶ u → TM v (truncTo v e)
truncTo-t v e te = if-elim (TM v) (eqW (widthOf e) v) (λ p → sameAs te p te)
  (λ _ → if-elim (TM v) (ltW v (widthOf e)) (λ p → tTrunc (ltW-sound _ _ p) (self te)) (λ _ → tt))

-- resize at a width u for widthOf e: every case of two widths, computed
R : W → W → Expr → Expr
R u v e = orElseM (if eqW u v then Just e else if ltW u v then Just (ZExt v e) else Nothing)
                  (orElseM (if eqW u v then Just e else if ltW v u then Just (Trunc v e) else Nothing) e)

SR : W → W → Expr → Expr
SR u v e = orElseM (if eqW u v then Just e else if ltW u v then Just (SExt v e) else Nothing)
                   (orElseM (if eqW u v then Just e else if ltW v u then Just (Trunc v e) else Nothing) e)

R-t : ∀ u v e → e ∶ u → R u v e ∶ v
R-t W1  W1  e te = te
R-t W1  W8  e te = tZExt 1<8 te
R-t W1  W16 e te = tZExt 1<16 te
R-t W1  W32 e te = tZExt 1<32 te
R-t W1  W64 e te = tZExt 1<64 te
R-t W8  W1  e te = tTrunc 1<8 te
R-t W8  W8  e te = te
R-t W8  W16 e te = tZExt 8<16 te
R-t W8  W32 e te = tZExt 8<32 te
R-t W8  W64 e te = tZExt 8<64 te
R-t W16 W1  e te = tTrunc 1<16 te
R-t W16 W8  e te = tTrunc 8<16 te
R-t W16 W16 e te = te
R-t W16 W32 e te = tZExt 16<32 te
R-t W16 W64 e te = tZExt 16<64 te
R-t W32 W1  e te = tTrunc 1<32 te
R-t W32 W8  e te = tTrunc 8<32 te
R-t W32 W16 e te = tTrunc 16<32 te
R-t W32 W32 e te = te
R-t W32 W64 e te = tZExt 32<64 te
R-t W64 W1  e te = tTrunc 1<64 te
R-t W64 W8  e te = tTrunc 8<64 te
R-t W64 W16 e te = tTrunc 16<64 te
R-t W64 W32 e te = tTrunc 32<64 te
R-t W64 W64 e te = te

SR-t : ∀ u v e → e ∶ u → SR u v e ∶ v
SR-t W1  W1  e te = te
SR-t W1  W8  e te = tSExt 1<8 te
SR-t W1  W16 e te = tSExt 1<16 te
SR-t W1  W32 e te = tSExt 1<32 te
SR-t W1  W64 e te = tSExt 1<64 te
SR-t W8  W1  e te = tTrunc 1<8 te
SR-t W8  W8  e te = te
SR-t W8  W16 e te = tSExt 8<16 te
SR-t W8  W32 e te = tSExt 8<32 te
SR-t W8  W64 e te = tSExt 8<64 te
SR-t W16 W1  e te = tTrunc 1<16 te
SR-t W16 W8  e te = tTrunc 8<16 te
SR-t W16 W16 e te = te
SR-t W16 W32 e te = tSExt 16<32 te
SR-t W16 W64 e te = tSExt 16<64 te
SR-t W32 W1  e te = tTrunc 1<32 te
SR-t W32 W8  e te = tTrunc 8<32 te
SR-t W32 W16 e te = tTrunc 16<32 te
SR-t W32 W32 e te = te
SR-t W32 W64 e te = tSExt 32<64 te
SR-t W64 W1  e te = tTrunc 1<64 te
SR-t W64 W8  e te = tTrunc 8<64 te
SR-t W64 W16 e te = tTrunc 16<64 te
SR-t W64 W32 e te = tTrunc 32<64 te
SR-t W64 W64 e te = te

resize-t : ∀ {u} v e → e ∶ u → resize v e ∶ v
resize-t {u} v e te = back (λ z → R z v e ∶ v) (widthOf-sound te) (R-t u v e te)

sresize-t : ∀ {u} v e → e ∶ u → sresize v e ∶ v
sresize-t {u} v e te = back (λ z → SR z v e ∶ v) (widthOf-sound te) (SR-t u v e te)

-- ---------------------------------------------------------------------------
-- The rules that call nothing

mapRel-t : ∀ {u} m x y → x ∶ u → y ∶ u → TM W1 (mapRel m x y)
mapRel-t (Just _) _ _ tx ty = tRel tx ty
mapRel-t Nothing  _ _ _  _  = tt

rZeroR-t : ∀ {w} a b n → a ∶ w → b ∶ w → n ∶ w → rZeroR a b n ∶ w
rZeroR-t a b n ta tb tn = ifT (isK 0 b) (λ _ → ta) tn
rZeroL-t : ∀ {w} a b n → a ∶ w → b ∶ w → n ∶ w → rZeroL a b n ∶ w
rZeroL-t a b n ta tb tn = ifT (isK 0 a) (λ _ → tb) tn
rOneR-t : ∀ {w} a b n → a ∶ w → b ∶ w → n ∶ w → rOneR a b n ∶ w
rOneR-t a b n ta tb tn = ifT (isK 1 b) (λ _ → ta) tn
rOneL-t : ∀ {w} a b n → a ∶ w → b ∶ w → n ∶ w → rOneL a b n ∶ w
rOneL-t a b n ta tb tn = ifT (isK 1 a) (λ _ → tb) tn
rMulZeroR-t : ∀ {w} a b n → a ∶ w → b ∶ w → n ∶ w → rMulZeroR a b n ∶ w
rMulZeroR-t a b n ta tb tn = ifT (isK 0 b && stable a) (λ _ → kOf-t 0 ta) tn
rMulZeroL-t : ∀ {w} a b n → a ∶ w → b ∶ w → n ∶ w → rMulZeroL a b n ∶ w
rMulZeroL-t a b n ta tb tn = ifT (isK 0 a && stable b) (λ _ → kOf-t 0 tb) tn
rSubSelf-t : ∀ {w} a b n → a ∶ w → b ∶ w → n ∶ w → rSubSelf a b n ∶ w
rSubSelf-t a b n ta tb tn = ifT (eqE a b && stable a) (λ _ → kOf-t 0 ta) tn
rSelf-t : ∀ {w} a b n → a ∶ w → b ∶ w → n ∶ w → rSelf a b n ∶ w
rSelf-t a b n ta tb tn = ifT (eqE a b && stable a) (λ _ → ta) tn
rXorSelf-t : ∀ {w} a b n → a ∶ w → b ∶ w → n ∶ w → rXorSelf a b n ∶ w
rXorSelf-t a b n ta tb tn = ifT (eqE a b && stable a) (λ _ → kOf-t 0 ta) tn

rMulMulR-T : ∀ {w a b n} → rMulMulR-V a b n → a ∶ w → b ∶ w → n ∶ w → rMulMulR a b n ∶ w
rMulMulR-T (rMulMulR-1 x _ c _ k _) (tBin tx _) _ _ = tBin tx (kOf-t (mulI c k) tx)
rMulMulR-T (rMulMulR-2 _ _ _ eq) _ _ tn = back (_∶ _) eq tn

rMulMulL-T : ∀ {w a b n} → rMulMulL-V a b n → a ∶ w → b ∶ w → n ∶ w → rMulMulL a b n ∶ w
rMulMulL-T (rMulMulL-1 _ k x _ c _) _ (tBin tx _) _ = tBin tx (kOf-t (mulI c k) tx)
rMulMulL-T (rMulMulL-2 _ _ _ eq) _ _ tn = back (_∶ _) eq tn

rAllOnes-T : ∀ {w a b n} → rAllOnes-V a b n → a ∶ w → b ∶ w → n ∶ w → rAllOnes a b n ∶ w
rAllOnes-T (rAllOnes-1 x _ q _) ta _ tn = ifT (eqI q (ones x)) (λ _ → ta) tn
rAllOnes-T (rAllOnes-2 _ _ _ eq) _ _ tn = back (_∶ _) eq tn

rMask-T : ∀ {w a b n} → rMask-V a b n → a ∶ w → b ∶ w → n ∶ w → rMask a b n ∶ w
rMask-T (rMask-1 x _ q _) ta _ tn =
  ifT (eqI (andI (mayBits x) q) (mayBits x)) (λ _ → ta)
      (ifT (eqI (andI (mayBits x) q) 0 && stable x) (λ _ → kOf-t 0 ta) tn)
rMask-T (rMask-2 _ _ _ eq) _ _ tn = back (_∶ _) eq tn

rUModL-T : ∀ {w a b n} → rUModL-V a b n → a ∶ w → b ∶ w → n ∶ w → rUModL a b n ∶ w
rUModL-T (rUModL-1 x _ k x' _ k' _) ta _ tn = ifT (eqE x x' && eqI k k') (λ _ → tBin ta (kOf-t k ta)) tn
rUModL-T (rUModL-2 _ _ _ eq) _ _ tn = back (_∶ _) eq tn

rUModR-T : ∀ {w a b n} → rUModR-V a b n → a ∶ w → b ∶ w → n ∶ w → rUModR a b n ∶ w
rUModR-T (rUModR-1 x x' _ k' _ k _) ta _ tn = ifT (eqE x x' && eqI k k') (λ _ → tBin ta (kOf-t k ta)) tn
rUModR-T (rUModR-2 _ _ _ eq) _ _ tn = back (_∶ _) eq tn

rSModL-T : ∀ {w a b n} → rSModL-V a b n → a ∶ w → b ∶ w → n ∶ w → rSModL a b n ∶ w
rSModL-T (rSModL-1 x _ k x' _ k' _) ta _ tn = ifT (eqE x x' && eqI k k') (λ _ → tBin ta (kOf-t k ta)) tn
rSModL-T (rSModL-2 _ _ _ eq) _ _ tn = back (_∶ _) eq tn

rSModR-T : ∀ {w a b n} → rSModR-V a b n → a ∶ w → b ∶ w → n ∶ w → rSModR a b n ∶ w
rSModR-T (rSModR-1 x x' _ k' _ k _) ta _ tn = ifT (eqE x x' && eqI k k') (λ _ → tBin ta (kOf-t k ta)) tn
rSModR-T (rSModR-2 _ _ _ eq) _ _ tn = back (_∶ _) eq tn

-- conditions
lAndK0-t : ∀ a b n → a ∶ W1 → b ∶ W1 → n ∶ W1 → lAndK0 a b n ∶ W1
lAndK0-t a b n ta tb tn = ifT (isK 0 a) (λ _ → cnst-t W1 0) tn

lAndK-t : ∀ a b n → a ∶ W1 → b ∶ W1 → n ∶ W1 → lAndK a b n ∶ W1
lAndK-t a b n ta tb tn = ifT (isConst a) (λ _ → tb) tn

lAndK1-t : ∀ a b n → a ∶ W1 → b ∶ W1 → n ∶ W1 → lAndK1 a b n ∶ W1
lAndK1-t a b n ta tb tn = ifT (isK 1 b) (λ _ → ta) tn

lOrK0-t : ∀ a b n → a ∶ W1 → b ∶ W1 → n ∶ W1 → lOrK0 a b n ∶ W1
lOrK0-t a b n ta tb tn = ifT (isK 0 a) (λ _ → tb) tn

lOrK-t : ∀ a b n → a ∶ W1 → b ∶ W1 → n ∶ W1 → lOrK a b n ∶ W1
lOrK-t a b n ta tb tn = ifT (isConst a) (λ _ → cnst-t W1 1) tn

lOrK0R-t : ∀ a b n → a ∶ W1 → b ∶ W1 → n ∶ W1 → lOrK0R a b n ∶ W1
lOrK0R-t a b n ta tb tn = ifT (isK 0 b) (λ _ → ta) tn

lAndNums-t : ∀ a b n → a ∶ W1 → b ∶ W1 → n ∶ W1 → lAndNums a b n ∶ W1
lAndNums-t a b n ta tb tn = ifT (numbers a b) (λ _ → tb) (ifT (numbers b a) (λ _ → ta) tn)

lOrRel-T : ∀ {a b n} → lOrRel-V a b n → a ∶ W1 → b ∶ W1 → n ∶ W1 → lOrRel a b n ∶ W1
lOrRel-T (lOrRel-1 x y x' y' _) (tRel tx ty) _ tn =
  ifT (eqE x x' && eqE y y' && eqW (widthOf x) (widthOf x') && eqW (widthOf y) (widthOf y'))
      (λ _ → tRel tx ty) tn
lOrRel-T (lOrRel-2 _ _ _ eq) _ _ tn = back (_∶ _) eq tn

lAndRel-T : ∀ {a b n} → lAndRel-V a b n → a ∶ W1 → b ∶ W1 → n ∶ W1 → lAndRel a b n ∶ W1
lAndRel-T (lAndRel-1 x y x' y' _) (tRel tx ty) _ tn =
  ifT (eqE x x' && eqE y y' && eqW (widthOf x) (widthOf x') && eqW (widthOf y) (widthOf y'))
      (λ _ → tRel tx ty) tn
lAndRel-T (lAndRel-2 _ _ _ eq) _ _ tn = back (_∶ _) eq tn

-- x * c, and x << k: x is of the width
multiple-T : ∀ {w e} → multiple-V e → e ∶ w → TP w (multiple e)
multiple-T (multiple-1 _ _ _) (tBin tx _) = tx
multiple-T {w} (multiple-2 x _ k) (tShift tx _) =
  if-elim (TP w) (ltI k 16) (λ _ → tx) (λ _ → tt)
multiple-T {w} (multiple-3 _ eq) _ = back (TP w) eq tt

-- ---------------------------------------------------------------------------
-- bin, sel, notE, logicE: the rules that call them, and they

mutual
  bin-t : ∀ {w} f o a b → a ∶ w → b ∶ w → bin f o a b ∶ w
  bin-t Done     o a b ta tb = tBin ta tb
  bin-t (More f) o a b ta tb = binM f (bin-v (More f) o a b) ta tb

  binM : ∀ {w} f {o a b} → bin-V (More f) o a b → a ∶ w → b ∶ w → bin (More f) o a b ∶ w
  binM f (bin-2 _ a b) ta tb = binAdd-t f a b ta tb
  binM f (bin-3 _ a b) ta tb = binSub-t f a b ta tb
  binM f (bin-4 _ a b) ta tb = binMul-t f a b ta tb
  binM f (bin-5 _ a b) ta tb = binAnd-t f a b ta tb
  binM f (bin-6 _ a b) ta tb = binOr-t f a b ta tb
  binM f (bin-7 _ a b) ta tb = binXor-t f a b ta tb
  binM f (bin-8 _ _ _ _ eq) ta tb = back (_∶ _) eq (tBin ta tb)

  binAdd-t : ∀ {w} f a b → a ∶ w → b ∶ w → binAdd f a b ∶ w
  binAdd-t f a b ta tb =
    rZeroR-t a b _ ta tb (rZeroL-t a b _ ta tb (rAddConst-T f (rAddConst-v f a b _) ta tb
      (rAddAdd-T f (rAddAdd-v f a b _) ta tb (rAddSub-T f (rAddSub-v f a b _) ta tb
      (rAddShl-T f (rAddShl-v f a b _) ta tb
      (rAddMulOf-T f (rAddMulOf-v f (multiple a) (multiple b) _)
         (multiple-T (multiple-v a) ta) (multiple-T (multiple-v b) tb) (tBin ta tb)))))))

  binSub-t : ∀ {w} f a b → a ∶ w → b ∶ w → binSub f a b ∶ w
  binSub-t f a b ta tb =
    rZeroR-t a b _ ta tb (rSubAdd-T f (rSubAdd-v f a b _) ta tb (rSubSub-T f (rSubSub-v f a b _) ta tb
      (rSubSelf-t a b _ ta tb (rUModL-T (rUModL-v a b _) ta tb (rUModR-T (rUModR-v a b _) ta tb
      (rSModL-T (rSModL-v a b _) ta tb (rSModR-T (rSModR-v a b _) ta tb
      (rSubShl-T f (rSubShl-v f a b _) ta tb (tBin ta tb)))))))))

  binMul-t : ∀ {w} f a b → a ∶ w → b ∶ w → binMul f a b ∶ w
  binMul-t f a b ta tb =
    rOneR-t a b _ ta tb (rOneL-t a b _ ta tb (rMulZeroR-t a b _ ta tb (rMulZeroL-t a b _ ta tb
      (rMulMulR-T (rMulMulR-v a b _) ta tb (rMulMulL-T (rMulMulL-v a b _) ta tb (tBin ta tb))))))

  binAnd-t : ∀ {w} f a b → a ∶ w → b ∶ w → binAnd f a b ∶ w
  binAnd-t f a b ta tb =
    rAllOnes-T (rAllOnes-v a b _) ta tb (rAndAnd-T f (rAndAnd-v f a b _) ta tb
      (rMask-T (rMask-v a b _) ta tb (rAndOr-T f (rAndOr-v f a b _) ta tb
      (rAndOrK-T f (rAndOrK-v f a b _) ta tb (rAndAssocL-T f (rAndAssocL-v f a b _) ta tb
      (rAndAssocR-T f (rAndAssocR-v f a b _) ta tb (rAndSelL-T f (rAndSelL-v f a b _) ta tb
      (rAndSelR-T f (rAndSelR-v f a b _) ta tb (rSelf-t a b _ ta tb (tBin ta tb))))))))))

  binOr-t : ∀ {w} f a b → a ∶ w → b ∶ w → binOr f a b ∶ w
  binOr-t f a b ta tb =
    rZeroR-t a b _ ta tb (rZeroL-t a b _ ta tb (rOrAnds-T f (rOrAnds-v f a b _) ta tb
      (rOrOrK-T f (rOrOrK-v f a b _) ta tb (rOrAssocL-T f (rOrAssocL-v f a b _) ta tb
      (rOrAssocR-T f (rOrAssocR-v f a b _) ta tb (rOrSels-T f (rOrSels-v f a b _) ta tb
      (rOrSelsR-T f (rOrSelsR-v f a b _) ta tb (rSelf-t a b _ ta tb (tBin ta tb)))))))))

  binXor-t : ∀ {w} f a b → a ∶ w → b ∶ w → binXor f a b ∶ w
  binXor-t f a b ta tb =
    rZeroR-t a b _ ta tb (rZeroL-t a b _ ta tb (rXorSelf-t a b _ ta tb (tBin ta tb)))

  rAddConst-T : ∀ {w} f {a b n} → rAddConst-V f a b n → a ∶ w → b ∶ w → n ∶ w → rAddConst f a b n ∶ w
  rAddConst-T f (rAddConst-1 _ _ p y _) _ tb tn =
    ifT (not (closed y)) (λ _ → bin-t f Add y (kOf y p) tb (kOf-t p tb)) tn
  rAddConst-T f (rAddConst-2 _ _ _ _ eq) _ _ tn = back (_∶ _) eq tn

  rAddAdd-T : ∀ {w} f {a b n} → rAddAdd-V f a b n → a ∶ w → b ∶ w → n ∶ w → rAddAdd f a b n ∶ w
  rAddAdd-T f (rAddAdd-1 _ x _ p _ q _) (tBin tx _) _ _ = bin-t f Add x (kOf x (addI p q)) tx (kOf-t (addI p q) tx)
  rAddAdd-T f (rAddAdd-2 _ _ _ _ eq) _ _ tn = back (_∶ _) eq tn

  rAddSub-T : ∀ {w} f {a b n} → rAddSub-V f a b n → a ∶ w → b ∶ w → n ∶ w → rAddSub f a b n ∶ w
  rAddSub-T f (rAddSub-1 _ x _ p _ q _) (tBin tx _) _ _ = bin-t f Add x (kOf x (subI q p)) tx (kOf-t (subI q p) tx)
  rAddSub-T f (rAddSub-2 _ _ _ _ eq) _ _ tn = back (_∶ _) eq tn

  rSubAdd-T : ∀ {w} f {a b n} → rSubAdd-V f a b n → a ∶ w → b ∶ w → n ∶ w → rSubAdd f a b n ∶ w
  rSubAdd-T f (rSubAdd-1 _ x _ p _ q _) (tBin tx _) _ _ = bin-t f Add x (kOf x (subI p q)) tx (kOf-t (subI p q) tx)
  rSubAdd-T f (rSubAdd-2 _ _ _ _ eq) _ _ tn = back (_∶ _) eq tn

  rSubSub-T : ∀ {w} f {a b n} → rSubSub-V f a b n → a ∶ w → b ∶ w → n ∶ w → rSubSub f a b n ∶ w
  rSubSub-T f (rSubSub-1 _ x _ p _ q _) (tBin tx _) _ _ = bin-t f Sub x (kOf x (addI p q)) tx (kOf-t (addI p q) tx)
  rSubSub-T f (rSubSub-2 _ _ _ _ eq) _ _ tn = back (_∶ _) eq tn

  rAddShl-T : ∀ {w} f {a b n} → rAddShl-V f a b n → a ∶ w → b ∶ w → n ∶ w → rAddShl f a b n ∶ w
  rAddShl-T f (rAddShl-1 _ x x' _ k _) ta _ tn =
    ifT (eqE x x' && ltI 0 k && ltI k 16) (λ _ → bin-t f Mul x (kOf x (addI (pow2 k) 1)) ta (kOf-t (addI (pow2 k) 1) ta)) tn
  rAddShl-T f (rAddShl-2 _ _ _ _ eq) _ _ tn = back (_∶ _) eq tn

  rAddMulOf-T : ∀ {w} f {m1 m2 n} → rAddMulOf-V f m1 m2 n → TP w m1 → TP w m2 → n ∶ w → rAddMulOf f m1 m2 n ∶ w
  rAddMulOf-T f (rAddMulOf-1 _ x c x' c' _) tx _ tn =
    ifT (eqE x x') (λ _ → bin-t f Mul x (kOf x (addI c c')) tx (kOf-t (addI c c') tx)) tn
  rAddMulOf-T f (rAddMulOf-2 _ _ _ _ eq) _ _ tn = back (_∶ _) eq tn

  rSubShl-T : ∀ {w} f {a b n} → rSubShl-V f a b n → a ∶ w → b ∶ w → n ∶ w → rSubShl f a b n ∶ w
  rSubShl-T f (rSubShl-1 _ x _ k x' _) (tShift tx _) _ tn =
    ifT (eqE x x' && ltI 0 k && ltI k 16) (λ _ → bin-t f Mul x (kOf x (subI (pow2 k) 1)) tx (kOf-t (subI (pow2 k) 1) tx)) tn
  rSubShl-T f (rSubShl-2 _ _ _ _ eq) _ _ tn = back (_∶ _) eq tn

  rAndAnd-T : ∀ {w} f {a b n} → rAndAnd-V f a b n → a ∶ w → b ∶ w → n ∶ w → rAndAnd f a b n ∶ w
  rAndAnd-T f (rAndAnd-1 _ x _ p _ q _) (tBin tx _) _ _ = bin-t f And x (kOf x (andI p q)) tx (kOf-t (andI p q) tx)
  rAndAnd-T f (rAndAnd-2 _ _ _ _ eq) _ _ tn = back (_∶ _) eq tn

  rAndOr-T : ∀ {w} f {a b n} → rAndOr-V f a b n → a ∶ w → b ∶ w → n ∶ w → rAndOr f a b n ∶ w
  rAndOr-T f (rAndOr-1 _ x y _ q _) (tBin tx ty) _ tn =
    ifT (eqI (andI (mayBits x) q) 0 && stable x) (λ _ → bin-t f And y (kOf y q) ty (kOf-t q ty))
        (ifT (eqI (andI (mayBits y) q) 0 && stable y) (λ _ → bin-t f And x (kOf x q) tx (kOf-t q tx)) tn)
  rAndOr-T f (rAndOr-2 _ _ _ _ eq) _ _ tn = back (_∶ _) eq tn

  rAndOrK-T : ∀ {w} f {a b n} → rAndOrK-V f a b n → a ∶ w → b ∶ w → n ∶ w → rAndOrK f a b n ∶ w
  rAndOrK-T f (rAndOrK-1 _ x _ p _ q _) (tBin tx _) _ _ =
    bin-t f Or (bin f And x (kOf x q)) (kOf x (andI p q))
      (bin-t f And x (kOf x q) tx (kOf-t q tx)) (kOf-t (andI p q) tx)
  rAndOrK-T f (rAndOrK-2 _ _ _ _ eq) _ _ tn = back (_∶ _) eq tn

  rOrAnds-T : ∀ {w} f {a b n} → rOrAnds-V f a b n → a ∶ w → b ∶ w → n ∶ w → rOrAnds f a b n ∶ w
  rOrAnds-T f (rOrAnds-1 _ x _ p x' _ q _) (tBin tx _) _ tn =
    ifT (eqE x x' && stable x) (λ _ → bin-t f And x (kOf x (orI p q)) tx (kOf-t (orI p q) tx)) tn
  rOrAnds-T f (rOrAnds-2 _ _ _ _ eq) _ _ tn = back (_∶ _) eq tn

  rOrOrK-T : ∀ {w} f {a b n} → rOrOrK-V f a b n → a ∶ w → b ∶ w → n ∶ w → rOrOrK f a b n ∶ w
  rOrOrK-T f (rOrOrK-1 _ x _ p _ q _) (tBin tx _) _ _ = bin-t f Or x (kOf x (orI p q)) tx (kOf-t (orI p q) tx)
  rOrOrK-T f (rOrOrK-2 _ _ _ _ eq) _ _ tn = back (_∶ _) eq tn

  rOrAssocL-T : ∀ {w} f {a b n} → rOrAssocL-V f a b n → a ∶ w → b ∶ w → n ∶ w → rOrAssocL f a b n ∶ w
  rOrAssocL-T f (rOrAssocL-1 _ x _ p y _) (tBin tx _) ty _ =
    bin-t f Or (bin f Or x y) (kOf x p) (bin-t f Or x y tx ty) (kOf-t p tx)
  rOrAssocL-T f (rOrAssocL-2 _ _ _ _ eq) _ _ tn = back (_∶ _) eq tn

  rOrAssocR-T : ∀ {w} f {a b n} → rOrAssocR-V f a b n → a ∶ w → b ∶ w → n ∶ w → rOrAssocR f a b n ∶ w
  rOrAssocR-T f (rOrAssocR-1 _ x y _ p _) tx (tBin ty _) _ =
    bin-t f Or (bin f Or x y) (kOf x p) (bin-t f Or x y tx ty) (kOf-t p tx)
  rOrAssocR-T f (rOrAssocR-2 _ _ _ _ eq) _ _ tn = back (_∶ _) eq tn

  rAndAssocL-T : ∀ {w} f {a b n} → rAndAssocL-V f a b n → a ∶ w → b ∶ w → n ∶ w → rAndAssocL f a b n ∶ w
  rAndAssocL-T f (rAndAssocL-1 _ x _ p y _) (tBin tx _) ty _ =
    bin-t f And (bin f And x y) (kOf x p) (bin-t f And x y tx ty) (kOf-t p tx)
  rAndAssocL-T f (rAndAssocL-2 _ _ _ _ eq) _ _ tn = back (_∶ _) eq tn

  rAndAssocR-T : ∀ {w} f {a b n} → rAndAssocR-V f a b n → a ∶ w → b ∶ w → n ∶ w → rAndAssocR f a b n ∶ w
  rAndAssocR-T f (rAndAssocR-1 _ x y _ p _) tx (tBin ty _) _ =
    bin-t f And (bin f And x y) (kOf x p) (bin-t f And x y tx ty) (kOf-t p tx)
  rAndAssocR-T f (rAndAssocR-2 _ _ _ _ eq) _ _ tn = back (_∶ _) eq tn

  rAndSelL-T : ∀ {w} f {a b n} → rAndSelL-V f a b n → a ∶ w → b ∶ w → n ∶ w → rAndSelL f a b n ∶ w
  rAndSelL-T f (rAndSelL-1 _ c p q x _) (tSel tc tp tq) tx tn =
    ifT (isMask p && isMask q && stable x)
      (λ _ → sel-t f c (bin f And x p) (bin f And x q) tc (bin-t f And x p tx tp) (bin-t f And x q tx tq)) tn
  rAndSelL-T f (rAndSelL-2 _ _ _ _ eq) _ _ tn = back (_∶ _) eq tn

  rAndSelR-T : ∀ {w} f {a b n} → rAndSelR-V f a b n → a ∶ w → b ∶ w → n ∶ w → rAndSelR f a b n ∶ w
  rAndSelR-T f (rAndSelR-1 _ x c p q _) tx (tSel tc tp tq) tn =
    ifT (isMask p && isMask q && stable x)
      (λ _ → sel-t f c (bin f And x p) (bin f And x q) tc (bin-t f And x p tx tp) (bin-t f And x q tx tq)) tn
  rAndSelR-T f (rAndSelR-2 _ _ _ _ eq) _ _ tn = back (_∶ _) eq tn

  rOrSels-T : ∀ {w} f {a b n} → rOrSels-V f a b n → a ∶ w → b ∶ w → n ∶ w → rOrSels f a b n ∶ w
  rOrSels-T f (rOrSels-1 _ c x z c' z' y _) (tSel tc tx _) (tSel _ _ ty) tn =
    ifT (isK 0 z && isK 0 z' && eqE c c' && stable c) (λ _ → sel-t f c x y tc tx ty) tn
  rOrSels-T f (rOrSels-2 _ _ _ _ eq) _ _ tn = back (_∶ _) eq tn

  rOrSelsR-T : ∀ {w} f {a b n} → rOrSelsR-V f a b n → a ∶ w → b ∶ w → n ∶ w → rOrSelsR f a b n ∶ w
  rOrSelsR-T f (rOrSelsR-1 _ c z y c' x z' _) (tSel tc _ ty) (tSel _ tx _) tn =
    ifT (isK 0 z && isK 0 z' && eqE c c' && stable c) (λ _ → sel-t f c x y tc tx ty) tn
  rOrSelsR-T f (rOrSelsR-2 _ _ _ _ eq) _ _ tn = back (_∶ _) eq tn

  sel-t : ∀ {w} f c a b → c ∶ W1 → a ∶ w → b ∶ w → sel f c a b ∶ w
  sel-t f c a b tc ta tb = sel-T f (sel-v f c a b) tc ta tb

  sel-T : ∀ {w} f {c a b} → sel-V f c a b → c ∶ W1 → a ∶ w → b ∶ w → sel f c a b ∶ w
  sel-T f (sel-1 _ _ k a b) _ ta tb = ifT (eqI k 0) (λ _ → tb) ta
  sel-T {w} f (sel-2 _ c a b eq) tc ta tb = back (_∶ w) eq
    (ifT (eqE a b) (λ _ → ta)
      (ifT (eqW (widthOf a) W1 && isK 1 a && isK 0 b)
           (λ p → toWidth ta (&&-l _ _ p) tc)
      (ifT (eqW (widthOf a) W1 && isK 0 a && isK 1 b)
           (λ p → toWidth ta (&&-l _ _ p) (notE-t f c tc))
           (tSel tc ta tb))))

  notE-t : ∀ f a → a ∶ W1 → notE f a ∶ W1
  notE-t f a ta = notE-T f (notE-v f a) ta

  notE-T : ∀ f {a} → notE-V f a → a ∶ W1 → notE f a ∶ W1
  notE-T f (notE-1 _ o x y) (tRel tx ty) =
    orElseM-t (mapRel (opposite o) x y) (Not (Rel o x y)) (mapRel-t (opposite o) x y tx ty) (tNot (tRel tx ty))
  notE-T f (notE-2 _ x) (tNot tx) = tx
  notE-T f (notE-3 _ o x y) (tLogic tx ty) =
    ifT (isRel x && isRel y) (λ _ → notLogic-t f o x y tx ty) (tNot (tLogic tx ty))
  notE-T f (notE-4 _ a eq) ta = back (_∶ W1) eq (tNot ta)

  notLogic-t : ∀ f o x y → x ∶ W1 → y ∶ W1 → notLogic f o x y ∶ W1
  notLogic-t Done     o    x y tx ty = tNot (tLogic tx ty)
  notLogic-t (More f) LAnd x y tx ty = logicE-t f LOr (notE f x) (notE f y) (notE-t f x tx) (notE-t f y ty)
  notLogic-t (More f) LOr  x y tx ty = logicE-t f LAnd (notE f x) (notE f y) (notE-t f x tx) (notE-t f y ty)

  logicE-t : ∀ f o a b → a ∶ W1 → b ∶ W1 → logicE f o a b ∶ W1
  logicE-t f LAnd a b ta tb =
    lAndK0-t a b _ ta tb (lAndK-t a b _ ta tb (lAndK1-t a b _ ta tb
      (lAndAbsR-T f (lAndAbsR-v f a b _) ta tb (lAndAbsL-T f (lAndAbsL-v f a b _) ta tb
      (lAndNums-t a b _ ta tb (lAndRel-T (lAndRel-v a b _) ta tb (tLogic ta tb)))))))
  logicE-t f LOr a b ta tb =
    lOrK0-t a b _ ta tb (lOrK-t a b _ ta tb (lOrK0R-t a b _ ta tb
      (lOrAbsR-T f (lOrAbsR-v f a b _) ta tb (lOrAbsL-T f (lOrAbsL-v f a b _) ta tb
      (lOrNotR-T f (lOrNotR-v f a b _) ta tb (lOrNotL-T f (lOrNotL-v f a b _) ta tb
      (lOrRel-T (lOrRel-v a b _) ta tb (tLogic ta tb))))))))

  lOrAbsR-T : ∀ f {a b n} → lOrAbsR-V f a b n → a ∶ W1 → b ∶ W1 → n ∶ W1 → lOrAbsR f a b n ∶ W1
  lOrAbsR-T f (lOrAbsR-1 _ p q r _) tp (tLogic tq tr) tn =
    ifT (stable p && eqE r (notE f p)) (λ _ → logicE-t f LOr p q tp tq)
      (ifT (stable p && eqE q (notE f p)) (λ _ → logicE-t f LOr p r tp tr) tn)
  lOrAbsR-T f (lOrAbsR-2 _ _ _ _ eq) _ _ tn = back (_∶ W1) eq tn

  lOrAbsL-T : ∀ f {a b n} → lOrAbsL-V f a b n → a ∶ W1 → b ∶ W1 → n ∶ W1 → lOrAbsL f a b n ∶ W1
  lOrAbsL-T f (lOrAbsL-1 _ q r p _) (tLogic tq tr) tp tn =
    ifT (stable p && eqE r (notE f p)) (λ _ → logicE-t f LOr q p tq tp)
      (ifT (stable p && total p && eqE q (notE f p)) (λ _ → logicE-t f LOr p r tp tr) tn)
  lOrAbsL-T f (lOrAbsL-2 _ _ _ _ eq) _ _ tn = back (_∶ W1) eq tn

  lAndAbsR-T : ∀ f {a b n} → lAndAbsR-V f a b n → a ∶ W1 → b ∶ W1 → n ∶ W1 → lAndAbsR f a b n ∶ W1
  lAndAbsR-T f (lAndAbsR-1 _ p q r _) tp (tLogic tq tr) tn =
    ifT (stable p && eqE r (notE f p)) (λ _ → logicE-t f LAnd p q tp tq)
      (ifT (stable p && eqE q (notE f p)) (λ _ → logicE-t f LAnd p r tp tr) tn)
  lAndAbsR-T f (lAndAbsR-2 _ _ _ _ eq) _ _ tn = back (_∶ W1) eq tn

  lAndAbsL-T : ∀ f {a b n} → lAndAbsL-V f a b n → a ∶ W1 → b ∶ W1 → n ∶ W1 → lAndAbsL f a b n ∶ W1
  lAndAbsL-T f (lAndAbsL-1 _ q r p _) (tLogic tq tr) tp tn =
    ifT (stable p && eqE r (notE f p)) (λ _ → logicE-t f LAnd q p tq tp)
      (ifT (stable p && total p && eqE q (notE f p)) (λ _ → logicE-t f LAnd p r tp tr) tn)
  lAndAbsL-T f (lAndAbsL-2 _ _ _ _ eq) _ _ tn = back (_∶ W1) eq tn

  lOrNotR-T : ∀ f {a b n} → lOrNotR-V f a b n → a ∶ W1 → b ∶ W1 → n ∶ W1 → lOrNotR f a b n ∶ W1
  lOrNotR-T f (lOrNotR-1 _ p q _) _ tb tn = ifT (numbers (notE f p) q) (λ _ → tb) tn
  lOrNotR-T f (lOrNotR-2 _ _ _ _ eq) _ _ tn = back (_∶ W1) eq tn

  lOrNotL-T : ∀ f {a b n} → lOrNotL-V f a b n → a ∶ W1 → b ∶ W1 → n ∶ W1 → lOrNotL f a b n ∶ W1
  lOrNotL-T f (lOrNotL-1 _ p q _) ta _ tn = ifT (numbers (notE f q) p) (λ _ → ta) tn
  lOrNotL-T f (lOrNotL-2 _ _ _ _ eq) _ _ tn = back (_∶ W1) eq tn

-- ---------------------------------------------------------------------------
-- Shifts, comparisons

count-t : ∀ k → count k ∶ W8
count-t k = cnst-t W8 k

sZero-t : ∀ {w u} a c n → a ∶ w → c ∶ u → n ∶ w → sZero a c n ∶ w
sZero-t a c n ta _ tn = ifT (isK 0 c) (λ _ → ta) tn

sShlMul-T : ∀ {w a k n} → sShlMul-V a k n → a ∶ w → n ∶ w → sShlMul a k n ∶ w
sShlMul-T (sShlMul-1 x _ k n _) (tBin tx _) tn = ifT (ltI n 16) (λ _ → tBin tx (kOf-t (mulI k (pow2 n)) tx)) tn
sShlMul-T (sShlMul-2 _ _ _ eq) _ tn = back (_∶ _) eq tn

sShlShl-T : ∀ {w a k n} → sShlShl-V a k n → a ∶ w → n ∶ w → sShlShl a k n ∶ w
sShlShl-T (sShlShl-1 x _ k n _) (tShift tx _) tn =
  ifT (ltI (addI k n) (bitsI (widthOf x))) (λ _ → tShift tx (count-t (addI k n))) tn
sShlShl-T (sShlShl-2 _ _ _ eq) _ tn = back (_∶ _) eq tn

sShrShr-T : ∀ {w a k n} → sShrShr-V a k n → a ∶ w → n ∶ w → sShrShr a k n ∶ w
sShrShr-T (sShrShr-1 x _ k n _) (tShift tx _) tn =
  ifT (ltI (addI k n) (bitsI (widthOf x))) (λ _ → tShift tx (count-t (addI k n))) tn
sShrShr-T (sShrShr-2 _ _ _ eq) _ tn = back (_∶ _) eq tn

mutual
  shift-t : ∀ {w u} f o a c → a ∶ w → c ∶ u → shift f o a c ∶ w
  shift-t f o a c ta tc = sZero-t a c (sShl f o a c c) ta tc (sShl-T f (sShl-v f o a c c) ta tc)

  sShl-T : ∀ {w u} f {o a c c'} → sShl-V f o a c c' → a ∶ w → c ∶ u → sShl f o a c c' ∶ w
  sShl-T f (sShl-1 _ a c _ n) ta tc = shlRules-t f a c n ta tc
  sShl-T f (sShl-2 _ a c _ n) ta tc = shrRules-t f a c n ta tc
  sShl-T f (sShl-3 _ _ _ _ _ eq) ta tc = back (_∶ _) eq (tShift ta tc)

  shlRules-t : ∀ {w u} f a c n → a ∶ w → c ∶ u → shlRules f a c n ∶ w
  shlRules-t f a c n ta tc =
    sShlMul-T (sShlMul-v a n _) ta (sShlShr-T f (sShlShr-v f a n _) ta
      (sShlAndShr-T f (sShlAndShr-v f a c n _) ta tc (sShlOr-T f (sShlOr-v f a c n _) ta tc
      (sShlShl-T (sShlShl-v a n _) ta (tShift ta tc)))))

  shrRules-t : ∀ {w u} f a c n → a ∶ w → c ∶ u → shrRules f a c n ∶ w
  shrRules-t f a c n ta tc =
    sShrShr-T (sShrShr-v a n _) ta (sShrShl-T f (sShrShl-v f a n _) ta (tShift ta tc))

  sShlShr-T : ∀ {w} f {a k n} → sShlShr-V f a k n → a ∶ w → n ∶ w → sShlShr f a k n ∶ w
  sShlShr-T f (sShlShr-1 _ x _ k n _) (tShift tx _) tn =
    ifT (eqI k n && ltI n 64)
      (λ _ → bin-t f And x (kOf x (andI (ones x) (mulI (ones x) (pow2 n)))) tx
               (kOf-t (andI (ones x) (mulI (ones x) (pow2 n))) tx)) tn
  sShlShr-T f (sShlShr-2 _ _ _ _ eq) _ tn = back (_∶ _) eq tn

  sShlAndShr-T : ∀ {w u} f {a c k n} → sShlAndShr-V f a c k n → a ∶ w → c ∶ u → n ∶ w → sShlAndShr f a c k n ∶ w
  sShlAndShr-T f (sShlAndShr-1 _ x _ p c n _) (tBin tx _) tc tn =
    sShlAndShrOf-T f (sShlAndShrOf-v f x x p c n _) tx tx tc tn
  sShlAndShr-T f (sShlAndShr-2 _ _ _ _ _ eq) _ _ tn = back (_∶ _) eq tn

  sShlAndShrOf-T : ∀ {w v u} f {x x' p c n next} → sShlAndShrOf-V f x x' p c n next →
                   x ∶ w → x' ∶ v → c ∶ u → next ∶ w → sShlAndShrOf f x x' p c n next ∶ w
  sShlAndShrOf-T f (sShlAndShrOf-1 _ x _ _ k p c n _) tx _ tc tn =
    ifT (eqI k n && ltI n 64)
      (λ _ → bin-t f And (shift f Shl x c) (kOf x (andI (mulI p (pow2 n)) (ones x)))
               (shift-t f Shl x c tx tc) (kOf-t (andI (mulI p (pow2 n)) (ones x)) tx)) tn
  sShlAndShrOf-T f (sShlAndShrOf-2 _ _ _ _ _ _ _ eq) _ _ _ tn = back (_∶ _) eq tn

  sShlOr-T : ∀ {w u} f {a c k n} → sShlOr-V f a c k n → a ∶ w → c ∶ u → n ∶ w → sShlOr f a c k n ∶ w
  sShlOr-T f (sShlOr-1 _ x _ p c n _) (tBin tx _) tc tn =
    ifT (ltI n 64)
      (λ _ → bin-t f Or (shift f Shl x c) (kOf x (andI (mulI p (pow2 n)) (ones x)))
               (shift-t f Shl x c tx tc) (kOf-t (andI (mulI p (pow2 n)) (ones x)) tx)) tn
  sShlOr-T f (sShlOr-2 _ _ _ _ _ eq) _ _ tn = back (_∶ _) eq tn

  sShrShl-T : ∀ {w} f {a k n} → sShrShl-V f a k n → a ∶ w → n ∶ w → sShrShl f a k n ∶ w
  sShrShl-T f (sShrShl-1 _ x _ k n _) (tShift tx _) tn =
    ifT (ltI k 64 && ltI n 64 && leI (addI (bitsBound x) k) (bitsI (widthOf x)))
      (λ _ → ifT (leI n k) (λ _ → shift-t f Shl x (count (subI k n)) tx (count-t (subI k n)))
                            (shift-t f Shr x (count (subI n k)) tx (count-t (subI n k))))
      (sShrShlMask-T f x k n tx tn)
  sShrShl-T f (sShrShl-2 _ _ _ _ eq) _ tn = back (_∶ _) eq tn

  sShrShlMask-T : ∀ {w} f x k n {next} → x ∶ w → next ∶ w → sShrShlMask f x k n next ∶ w
  sShrShlMask-T f x k n tx tn =
    ifT (ltI k (bitsI (widthOf x)) && ltI n (bitsI (widthOf x)))
      (λ _ → ifT (leI n k)
        (λ _ → bin-t f And (shift f Shl x (count (subI k n))) (lowBits x n)
                 (shift-t f Shl x (count (subI k n)) tx (count-t (subI k n))) (kOf-t (subI (pow2 (subI (bitsI (widthOf x)) n)) (+ 1)) tx))
        (bin-t f And (shift f Shr x (count (subI n k))) (lowBits x n)
                 (shift-t f Shr x (count (subI n k)) tx (count-t (subI n k))) (kOf-t (subI (pow2 (subI (bitsI (widthOf x)) n)) (+ 1)) tx))) tn

rel-T : ∀ {w o a b} → rel-V o a b → a ∶ w → b ∶ w → rel o a b ∶ W1
rel-T (rel-1 a b) ta tb = ifT (eqE a b && stable a) (λ _ → cnst-t W1 1) (tRel ta tb)
rel-T (rel-2 a b) ta tb = ifT (eqE a b && stable a) (λ _ → cnst-t W1 0) (tRel ta tb)
rel-T (rel-3 a b) ta tb = ifT (isK 0 b && stable a) (λ _ → cnst-t W1 1) (tRel ta tb)
rel-T (rel-4 a b) ta tb = ifT (isK 0 b && stable a) (λ _ → cnst-t W1 0) (tRel ta tb)
rel-T (rel-5 _ _ _ eq) ta tb = back (_∶ W1) eq (tRel ta tb)

-- ---------------------------------------------------------------------------
-- The width rules

unnarrowed-T : ∀ {u w e} → unnarrowed-V w e → e ∶ u → TM w (unnarrowed w e)
unnarrowed-T {w = w} (unnarrowed-1 _ v x) (tTrunc _ tx) =
  if-elim (TM w) (eqW w (widthOf x))
    (λ p → bin-t deep And x (cnst w (onesW v))
             (subst (x ∶_) (trans (sym (widthOf-sound tx)) (sym (eqW-sound _ _ p))) tx) (cnst-t w (onesW v)))
    (λ _ → tt)
unnarrowed-T {w = w} (unnarrowed-2 _ a _ k) (tBin ta _) =
  mapE-t (λ a' → bin deep And a' (cnst w k)) (unnarrowed w a)
    (λ {e} te → bin-t deep And e (cnst w k) te (cnst-t w k)) (unnarrowed-T (unnarrowed-v w a) ta)
unnarrowed-T {w = w} (unnarrowed-3 _ a _ k) (tBin ta _) =
  mapE-t (λ a' → bin deep Or a' (cnst w k)) (unnarrowed w a)
    (λ {e} te → bin-t deep Or e (cnst w k) te (cnst-t w k)) (unnarrowed-T (unnarrowed-v w a) ta)
unnarrowed-T {w = w} (unnarrowed-4 _ _ eq) _ = back (TM w) eq tt

zextOf-T : ∀ {v w a a'} → zextOf-V w a a' → v <W w → a ∶ v → a' ∶ v → zextOf w a a' ∶ w
zextOf-T (zextOf-1 w a _ x) lt ta (tZExt _ tx) = orElseM-t (zextTo w x) (ZExt w a) (zextTo-t w x tx) (tZExt lt ta)
zextOf-T (zextOf-2 w a _ _ _) lt ta _ =
  orElseM-t (unnarrowed w a) (ZExt w a) (unnarrowed-T (unnarrowed-v w a) ta) (tZExt lt ta)
zextOf-T (zextOf-3 _ _ _ eq) lt ta _ = back (_∶ _) eq (tZExt lt ta)

sextOf-T : ∀ {v w a a'} → sextOf-V w a a' → v <W w → a ∶ v → a' ∶ v → sextOf w a a' ∶ w
sextOf-T (sextOf-1 w a _ x) lt ta (tSExt _ tx) = orElseM-t (sextTo w x) (SExt w a) (sextTo-t w x tx) (tSExt lt ta)
sextOf-T (sextOf-2 w a _ x) lt ta (tZExt _ tx) = orElseM-t (zextTo w x) (SExt w a) (zextTo-t w x tx) (tSExt lt ta)
sextOf-T (sextOf-3 _ _ _ eq) lt ta _ = back (_∶ _) eq (tSExt lt ta)

unOf-T : ∀ {w o a} → unOf-V o a → a ∶ w → unOf o a ∶ w
unOf-T (unOf-1 c w p _ q) (tSel tc (tConst _) (tConst _)) =
  tSel tc (cnst-t w (subI (negI 1) p)) (cnst-t w (subI (negI 1) q))
unOf-T (unOf-2 _ _ eq) ta = back (_∶ _) eq (tUn ta)

-- (truncLow and shlLow: of the width asked)
sameLow-t : ∀ {w mx my} → sameLow-V mx my → TM w mx → TM w my → TM w (sameLow mx my)
sameLow-t {w} (sameLow-1 x y) tx _ = if-elim (TM w) (eqE x y) (λ _ → tx) (λ _ → tt)
sameLow-t {w} (sameLow-2 mx my eq) _ _ = back (TM w) eq tt

truncLow-t : ∀ {u w e} → truncLow-V w e → e ∶ u → TM w (truncLow w e)
truncLow-t {w = w} (truncLow-1 _ v x) (tZExt _ tx) =
  if-elim (TM w) (eqW (widthOf x) w) (λ g → subst (x ∶_) (eqW-sound (widthOf x) w g) (self tx)) (λ _ → tt)
truncLow-t {w = w} (truncLow-2 _ v x) (tSExt _ tx) =
  if-elim (TM w) (eqW (widthOf x) w) (λ g → subst (x ∶_) (eqW-sound (widthOf x) w g) (self tx)) (λ _ → tt)
truncLow-t {w = w} (truncLow-3 _ c x y) (tSel tc tx ty) =
  sameLow-t {w} (sameLow-v (truncLow w x) (truncLow w y)) (truncLow-t (truncLow-v w x) tx) (truncLow-t (truncLow-v w y) ty)
truncLow-t {w = w} (truncLow-4 _ _ eq) _ = back (TM w) eq tt

shlLow-t : ∀ {u w a v k c my} → shlLow-V w a v k my → w <W u → a ∶ u → Const v k ∶ c → TM w my → shlLow w a v k my ∶ w
shlLow-t {w = w} (shlLow-1 _ a v k y) lt ta tc ty =
  if-elim (_∶ w) (leI 0 k && ltI k (bitsI w)) (λ _ → tShift ty tc) (λ _ → tTrunc lt ta)
shlLow-t (shlLow-2 _ _ _ _) lt ta _ _ = tTrunc lt ta

-- ---------------------------------------------------------------------------
-- What folds: the evaluator, on a machine that a model gives meaning to

-- (C: the evaluator gives the model's value of a closed expression,
-- Anamorph.IR.EvalI.Closed; Corresponds gives it, as do the floats alone.)
module _ (M : Machine) (MI : MachineI) (C : ClosedAgree M MI) where
  open Meaning M

  foldOf : ∀ {w} e r → eval e ≡ r → e ∶ w → foldWith e (hs r) ∶ w
  foldOf {w} e (just n) eq te =
    back (λ u → Const u (+ n) ∶ w) (widthOf-sound te) (tConst (range M te eq))
  foldOf e nothing _ te = te

  fold-t : ∀ {w} e → e ∶ w → fold MI e ∶ w
  fold-t {w} e te =
    ifT (closed e && not (isConst e))
      (λ h → back (λ z → foldWith e z ∶ w) (C e (closed-of e h) te) (foldOf e (eval e) refl te)) te

  truncSelOf-T : ∀ {v w a c x y} → truncSelOf-V MI w a c x y → w <W v → a ∶ v → c ∶ W1 →
                 TM w x → TM w y → truncSelOf MI w a c x y ∶ w
  truncSelOf-T (truncSelOf-1 _ _ _ c x' y') lt ta tc tx ty =
    sel-t deep c (fold MI x') (fold MI y') tc (fold-t x' tx) (fold-t y' ty)
  truncSelOf-T (truncSelOf-2 _ _ _ _ _ _ eq) lt ta _ _ _ = back (_∶ _) eq (tTrunc lt ta)

  truncSel-T : ∀ {v u w a c x y b} → truncSel-V MI w a c x y b → w <W v → a ∶ v → c ∶ W1 →
               x ∶ u → y ∶ u → truncSel MI w a c x y b ∶ w
  truncSel-T (truncSel-1 _ w a c x y) lt ta tc tx ty =
    truncSelOf-T (truncSelOf-v MI w a c (truncTo w x) (truncTo w y)) lt ta tc (truncTo-t w x tx) (truncTo-t w y ty)
  truncSel-T (truncSel-2 _ w a _ _ _) lt ta _ _ _ = orElseM-t (truncLow w a) (Trunc w a) (truncLow-t (truncLow-v w a) ta) (tTrunc lt ta)

  truncOf-T : ∀ {v w a a'} → truncOf-V MI w a a' → w <W v → a ∶ v → a' ∶ v → truncOf MI w a a' ∶ w
  truncOf-T (truncOf-1 _ w _ _ x) lt ta (tZExt _ tx) = resize-t w x tx
  truncOf-T (truncOf-2 _ w _ _ x) lt ta (tSExt _ tx) = sresize-t w x tx
  truncOf-T (truncOf-3 _ w a _ x) lt ta (tTrunc _ tx) = orElseM-t (truncTo w x) (Trunc w a) (truncTo-t w x tx) (tTrunc lt ta)
  truncOf-T (truncOf-4 _ w a c x y) lt ta (tSel tc tx ty) =
    truncSel-T (truncSel-v MI w a c x y (isConst x && isConst y)) lt ta tc tx ty
  truncOf-T (truncOf-5 _ w a x v k) lt ta (tShift tx tc) =
    shlLow-t (shlLow-v w a v k (truncLow w x)) lt ta tc (truncLow-t (truncLow-v w x) tx)
  truncOf-T (truncOf-6 _ _ _ _ eq) lt ta _ = back (_∶ _) eq (tTrunc lt ta)

  -- the simplifier
  mutual
    simplifyT-t : ∀ {w} e → e ∶ w → simplifyT MI e ∶ w
    simplifyT-t e te = fold-t (simplifyNode MI e) (simplifyNode-T (simplifyNode-v MI e) te)

    simplifyNode-T : ∀ {w e} → simplifyNode-V MI e → e ∶ w → simplifyNode MI e ∶ w
    simplifyNode-T (simplifyNode-1 _ o a b) (tBin ta tb) =
      bin-t deep o (simplifyT MI a) (simplifyT MI b) (simplifyT-t a ta) (simplifyT-t b tb)
    simplifyNode-T (simplifyNode-2 _ o a c) (tShift ta tc) =
      shift-t deep o (simplifyT MI a) (simplifyT MI c) (simplifyT-t a ta) (simplifyT-t c tc)
    simplifyNode-T (simplifyNode-3 _ o a b) (tRel ta tb) =
      rel-T (rel-v o (simplifyT MI a) (simplifyT MI b)) (simplifyT-t a ta) (simplifyT-t b tb)
    simplifyNode-T (simplifyNode-4 _ o a b) (tLogic ta tb) =
      logicE-t deep o (simplifyT MI a) (simplifyT MI b) (simplifyT-t a ta) (simplifyT-t b tb)
    simplifyNode-T (simplifyNode-5 _ a) (tNot ta) = notE-t deep (simplifyT MI a) (simplifyT-t a ta)
    simplifyNode-T (simplifyNode-6 _ o a) (tUn ta) = unOf-T (unOf-v o (simplifyT MI a)) (simplifyT-t a ta)
    simplifyNode-T (simplifyNode-7 _ w a) (tZExt lt ta) =
      zextOf-T (zextOf-v w (simplifyT MI a) (simplifyT MI a)) lt (simplifyT-t a ta) (simplifyT-t a ta)
    simplifyNode-T (simplifyNode-8 _ w a) (tSExt lt ta) =
      sextOf-T (sextOf-v w (simplifyT MI a) (simplifyT MI a)) lt (simplifyT-t a ta) (simplifyT-t a ta)
    simplifyNode-T (simplifyNode-9 _ w a) (tTrunc lt ta) =
      truncOf-T (truncOf-v MI w (simplifyT MI a) (simplifyT MI a)) lt (simplifyT-t a ta) (simplifyT-t a ta)
    simplifyNode-T (simplifyNode-10 _ c a b) (tSel tc ta tb) =
      sel-t deep (simplifyT MI c) (simplifyT MI a) (simplifyT MI b) (simplifyT-t c tc) (simplifyT-t a ta) (simplifyT-t b tb)
    simplifyNode-T (simplifyNode-11 _ w a) (tMem ta) = tMem (simplifyT-t a ta)
    simplifyNode-T (simplifyNode-12 _ _ eq) te = back (_∶ _) eq te
