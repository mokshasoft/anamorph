-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- The low bits of a value as an expression of their width keep every
-- value: `truncLow` (an extension of a value of
-- that width; a choice of two whose low bits are the same expression) and
-- `shlLow` (a left shift of such a value, at the narrower width).

open import Anamorph.IR.Eval using (Machine)
open import Anamorph.IR.Simplify.Value.Laws using (FloatLaws)

module Anamorph.IR.Simplify.Value.Low (M : Machine) (L : FloatLaws M) where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Integer.Base as ℤ using (+_)
import Data.Integer.Properties as ℤP
import Data.Maybe.Base as DM
open import Data.Maybe.Base using (just)
open import Data.Nat.Base as ℕ using (ℕ; _^_)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (cong; subst; sym; trans)

open import Haskell.Prim using (Bool; True; False; if_then_else_)
open import Haskell.Prim.Maybe using (Maybe; Just; Nothing)
open import Haskell.Prim.Bool using (_&&_)
open import Haskell.Prim.Integer using (iNumberInteger)

open import Anamorph.IR.Expr
open import Anamorph.IR.Typing
open import Anamorph.IR.Eval using (module Meaning)
open import Anamorph.IR.Equal using (eqE)
open import Anamorph.IR.Equal.Sound using (eqE-sound)
open import Anamorph.IR.EvalI using (bitsI)
open import Anamorph.IR.Range using (widthOf-sound)
open import Anamorph.IR.Simplify
open import Anamorph.Fuel
open import Anamorph.IR.Simplify.Views
open import Anamorph.IR.Simplify.Typing using (TM)
open import Anamorph.Prim using (leI; ltI)
open import Anamorph.Word using (mod2; shl; trunc)
open import Anamorph.Word.Laws using (mod2-mod2)
open import Anamorph.Word.Arith using (mod2-*ˡ)
open import Anamorph.Word.Ring using (shl-mul)

open Meaning M
open import Anamorph.IR.Simplify.Value.Base M
open import Anamorph.IR.Simplify.Value.BinSem M using (selSame)
open import Anamorph.IR.Simplify.Value.Width M L using (KE; truncZ; truncS; truncSelV; bits≤)

-- ---------------------------------------------------------------------------
-- resize to the width a value has: the value

resizeSame : ∀ w x → eqW (widthOf x) w ≡ True → resize w x ≡ x
resizeSame w x g = cong (λ m → orElseM m (orElseM (truncTo w x) x)) (if-T {g = eqW (widthOf x) w} g)

sresizeSame : ∀ w x → eqW (widthOf x) w ≡ True → sresize w x ≡ x
sresizeSame w x g = cong (λ m → orElseM m (orElseM (truncTo w x) x)) (if-T {g = eqW (widthOf x) w} g)

-- ---------------------------------------------------------------------------
-- truncLow

sameLow-ok′ : ∀ {w} c x y {mx my} → sameLow-V mx my → KE (Trunc w x) mx → KE (Trunc w y) my →
              KE (Trunc w (Sel c x y)) (sameLow mx my)
sameLow-ok′ {w} c x y (sameLow-1 x' y') kx ky =
  if-elim (λ z → KE (Trunc w (Sel c x y)) z) (eqE x' y')
    (λ g → ⊑-trans (truncSelV {w} {c} {x} {y} {x'} {y'} kx ky) (selSame c x' y' (cong eval (eqE-sound x' y' g))))
    (λ _ → tt)
sameLow-ok′ {w} c x y (sameLow-2 mx my eq) _ _ = subst (KE (Trunc w (Sel c x y))) (sym eq) tt

truncLow-ok : ∀ {u w e} → truncLow-V w e → w <W u → e ∶ u → KE (Trunc w e) (truncLow w e)
truncLow-ok {w = w} (truncLow-1 _ v x) lt (tZExt _ tx) =
  if-elim (λ z → KE (Trunc w (ZExt v x)) z) (eqW (widthOf x) w)
    (λ g → ⊑-≡ (sym (resizeSame w x g)) (truncZ tx))
    (λ _ → tt)
truncLow-ok {w = w} (truncLow-2 _ v x) lt (tSExt _ tx) =
  if-elim (λ z → KE (Trunc w (SExt v x)) z) (eqW (widthOf x) w)
    (λ g → ⊑-≡ (sym (sresizeSame w x g)) (truncS lt tx))
    (λ _ → tt)
truncLow-ok {w = w} (truncLow-3 _ c x y) lt (tSel tc tx ty) =
  sameLow-ok′ {w} c x y (sameLow-v (truncLow w x) (truncLow w y))
    (truncLow-ok (truncLow-v w x) lt tx) (truncLow-ok (truncLow-v w y) lt ty)
truncLow-ok {w = w} {e} (truncLow-4 _ _ eq) _ _ = subst (KE (Trunc w e)) (sym eq) tt

-- ---------------------------------------------------------------------------
-- shlLow

-- (the low W bits of x shifted, of x's low W bits shifted)
shlMod : ∀ W U xv k → W ℕ.≤ U → mod2 W (+ shl U xv k) ≡ shl W (mod2 W (+ xv)) k
shlMod W U xv k le =
  trans (cong (λ z → mod2 W (+ z)) (shl-mul U xv k))
    (trans (mod2-mod2 {W} {U} le (xv ℕ.* 2 ^ k))
      (trans (trans (cong (mod2 W) (ℤP.pos-* xv (2 ^ k))) (sym (mod2-*ˡ W (+ xv) (+ (2 ^ k)))))
        (trans (cong (mod2 W) (sym (ℤP.pos-* (mod2 W (+ xv)) (2 ^ k)))) (sym (shl-mul W (mod2 W (+ xv)) k)))))

shlLowV″ : ∀ {u w x y c s val} → w <W u → x ∶ u → y ∶ w → Trunc w x ⊑ y →
           ShE Shl u x c s → mod2 (bits w) (+ s) ≡ val → eval (Shift Shl y c) ≡ just val
shlLowV″ {u} {w} {x} {y} {c} lt tx ty kxy (shE xv kv ex ek sh) r =
  trans (bind≡ (run kxy (map≡ ex (trunc (bits (widthOf x)) (bits w)))) (λ yv → DM.map (shl (bits (widthOf y)) yv) (eval c)))
    (trans (map≡ ek (shl (bits (widthOf y)) (mod2 (bits w) (+ xv))))
      (cong just (trans (cong (λ z → shl (bits z) (mod2 (bits w) (+ xv)) kv) (widthOf-sound ty))
        (trans (sym (shlMod (bits w) (bits u) xv kv (bits≤ lt))) (trans (cong (λ z → mod2 (bits w) (+ z)) sh) r)))))

shlLowV′ : ∀ {u w x y c val} → w <W u → x ∶ u → y ∶ w → Trunc w x ⊑ y →
           Bind (eval (Shift Shl x c)) (λ s → trunc (bits (widthOf x)) (bits w) s ≡ val) → eval (Shift Shl y c) ≡ just val
shlLowV′ {u} {w} {x} {y} {c} lt tx ty kxy (got s es r) = shlLowV″ {u} {w} {x} {y} {c} lt tx ty kxy (shE↓ tx es) r

shlLowV : ∀ {u w x y c} → w <W u → x ∶ u → y ∶ w → Trunc w x ⊑ y → Trunc w (Shift Shl x c) ⊑ Shift Shl y c
shlLowV {u} {w} {x} {y} {c} lt tx ty kxy =
  refines (λ p → shlLowV′ {u} {w} {x} {y} {c} lt tx ty kxy (map↓ (trunc (bits (widthOf x)) (bits w)) (eval (Shift Shl x c)) p))

shlLow-ok′ : ∀ {u w x v k a my} → shlLow-V w a v k my → a ≡ Shift Shl x (Const v k) → w <W u → x ∶ u →
             TM w my → KE (Trunc w x) my → Trunc w a ⊑ shlLow w a v k my
shlLow-ok′ {u} {w} {x} (shlLow-1 _ a v k y) refl lt tx ty kxy =
  if-elim (λ z → Trunc w a ⊑ z) (leI (+ 0) k && ltI k (bitsI w))
    (λ _ → shlLowV {u} {w} {x} {y} {Const v k} lt tx ty kxy)
    (λ _ → ⊑-refl)
shlLow-ok′ (shlLow-2 _ _ _ _) _ _ _ _ _ = ⊑-refl

shlLow-ok : ∀ {u w x v k} my → w <W u → x ∶ u → TM w my → KE (Trunc w x) my →
            Trunc w (Shift Shl x (Const v k)) ⊑ shlLow w (Shift Shl x (Const v k)) v k my
shlLow-ok {u} {w} {x} {v} {k} my lt tx ty kxy =
  shlLow-ok′ {u} {w} {x} (shlLow-v w (Shift Shl x (Const v k)) v k my) refl lt tx ty kxy
