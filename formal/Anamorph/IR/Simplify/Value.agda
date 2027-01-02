-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- The simplifier keeps every value: if e ∶ w,
-- then simplifyT e has every value e has. It may have one where e had
-- none. The rules are proved in Value/; here are fold (through the
-- compiled evaluator, which agrees with the model), Trunc of a choice,
-- each node with its operands simplified, and the theorem.

open import Anamorph.IR.Eval using (Machine)
open import Anamorph.IR.EvalI using (MachineI; evalI)
open import Anamorph.IR.EvalI.Closed using (ClosedAgree; closed-of)
open import Anamorph.IR.Simplify.Value.Laws using (FloatLaws)

module Anamorph.IR.Simplify.Value (M : Machine) (L : FloatLaws M) (MI : MachineI) (C : ClosedAgree M MI) where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Integer.Base as ℤ using (+_)
open import Data.Maybe.Base using (just)
open import Data.Nat.Base as ℕ using (ℕ; _≡ᵇ_)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans)

open import Haskell.Prim using (Bool; True; False; if_then_else_)
open import Haskell.Prim.Bool using (_&&_; not)

open import Anamorph.IR.Expr
open import Anamorph.IR.Typing
open import Anamorph.IR.Eval using (module Meaning)
open import Anamorph.IR.EvalI.Model using (hs)
open import Anamorph.IR.Range using (widthOf-sound; range)
open import Anamorph.IR.Simplify
open import Anamorph.Fuel
open import Anamorph.IR.Simplify.Views
open import Anamorph.IR.Simplify.Typing using (TM; truncTo-t; fold-t; simplifyT-t; simplifyNode-T; truncLow-t)
open import Anamorph.Word using (mod2; sext; trunc)
open import Anamorph.Word.Laws using (mod2-id)

open Meaning M
open import Anamorph.IR.Simplify.Value.Base M
open import Anamorph.IR.Simplify.Value.BinSem M using (binCongL; binCongR; selE; SelV; selv; sel↓)
open import Anamorph.IR.Simplify.Value.Logic M L
  using (rel↓; RelV; relv; relV; and↓; or↓; AndE; and0; and1; OrE; or0; or1; and↑0; and↑1; or↑0; or↑1; logicE-ok; notE-ok)
open import Anamorph.IR.Simplify.Value.Bin M L using (bin-ok; sel-ok; selCong)
open import Anamorph.IR.Simplify.Value.Shift M L using (shift-ok)
open import Anamorph.IR.Simplify.Value.Width M L
open import Anamorph.IR.Simplify.Value.Low M L using (truncLow-ok; shlLow-ok)

-- ---------------------------------------------------------------------------
-- fold: a closed node, its value

foldE : ∀ {w v} e → closed e ≡ True → e ∶ w → eval e ≡ just v → eval (foldWith e (evalI MI e)) ≡ just v
foldE {w} {v} e hc te p =
  trans (cong (λ r → eval (foldWith e r)) (trans (C e hc te) (cong hs p)))
    (cong just (trans (cong (λ u → mod2 (bits u) (+ v)) (widthOf-sound te)) (mod2-id (bits w) (range M te p))))

fold-ok : ∀ {w} e → e ∶ w → e ⊑ fold MI e
fold-ok e te =
  if-elim (λ z → e ⊑ z) (closed e && not (isConst e)) (λ h → refines (λ p → foldE e (closed-of e h) te p)) (λ _ → ⊑-refl)

-- ---------------------------------------------------------------------------
-- Trunc of a choice of two constants

truncSelOf-ok : ∀ {w a c x y mx my} → truncSelOf-V MI w a c mx my → c ∶ W1 → TM w mx → TM w my →
                KE (Trunc w x) mx → KE (Trunc w y) my → a ≡ Sel c x y → Trunc w a ⊑ truncSelOf MI w a c mx my
truncSelOf-ok {w} {x = x} {y} (truncSelOf-1 _ _ _ c x' y') tc tx' ty' kx ky refl =
  ⊑-trans (truncSelV {w} {c} {x} {y} {x'} {y'} kx ky)
    (⊑-trans (selCong c (fold-ok x' tx') (fold-ok y' ty'))
      (sel-ok deep c (fold MI x') (fold MI y') tc (fold-t M MI C x' tx') (fold-t M MI C y' ty')))
truncSelOf-ok (truncSelOf-2 _ _ _ _ _ _ eq) _ _ _ _ _ _ = ⊑-≡ eq ⊑-refl

truncSel-ok : ∀ {v u w a c x y b} → truncSel-V MI w a c x y b → w <W v → a ∶ v → c ∶ W1 → x ∶ u → y ∶ u → a ≡ Sel c x y →
              Trunc w a ⊑ truncSel MI w a c x y b
truncSel-ok (truncSel-1 _ w a c x y) _ _ tc tx ty e =
  truncSelOf-ok {w} {a} {c} {x} {y} (truncSelOf-v MI w a c (truncTo w x) (truncTo w y)) tc
    (truncTo-t w x tx) (truncTo-t w y ty) (truncTo-ok w x tx) (truncTo-ok w y ty) e
truncSel-ok (truncSel-2 _ w a _ _ _) lt ta _ _ _ _ =
  orElse-ok (truncLow w a) (Trunc w a) (truncLow-ok (truncLow-v w a) lt ta) ⊑-refl

truncOf-ok : ∀ {v w a a'} → truncOf-V MI w a a' → w <W v → a ∶ v → a' ∶ v → a ≡ a' → Trunc w a ⊑ truncOf MI w a a'
truncOf-ok (truncOf-1 _ w _ _ x) lt ta (tZExt _ tx) refl = truncZ tx
truncOf-ok (truncOf-2 _ w _ _ x) lt ta (tSExt _ tx) refl = truncS lt tx
truncOf-ok (truncOf-3 _ w a _ x) lt ta (tTrunc _ tx) refl =
  orElse-ok (truncTo w x) (Trunc w a) (KE-pre (truncTo w x) (truncT lt) (truncTo-ok w x tx)) ⊑-refl
truncOf-ok (truncOf-4 _ w a c x y) lt ta (tSel tc tx ty) refl =
  truncSel-ok (truncSel-v MI w a c x y (isConst x && isConst y)) lt ta tc tx ty refl
truncOf-ok (truncOf-5 _ w a x v k) lt ta (tShift tx tc) refl =
  shlLow-ok (truncLow w x) lt tx (truncLow-t (truncLow-v w x) tx) (truncLow-ok (truncLow-v w x) lt tx)
truncOf-ok (truncOf-6 _ _ _ _ eq) _ _ _ _ = ⊑-≡ eq ⊑-refl

-- ---------------------------------------------------------------------------
-- A node with its operands refined

binCong2 : ∀ o {w a a' b b'} → a ∶ w → a' ∶ w → a ⊑ a' → b ⊑ b' → Bin o a b ⊑ Bin o a' b'
binCong2 o {w} {a} {a'} {b} {b'} ta ta' ka kb =
  ⊑-trans (binCongL o {w} {a} {a'} {b} ta ta' ka) (binCongR o {w} {a'} {b} {b'} ta' kb)

shiftCong′ : ∀ {o w a a' c c' v} → a' ∶ w → a ⊑ a' → c ⊑ c' → ShE o w a c v → eval (Shift o a' c') ≡ just v
shiftCong′ {o} {w} {a} {a'} {c} {c'} ta' ka kc (shE x k ea ec op) =
  trans (shE↑ {o} {w} {a'} {c'} ta' (run ka ea) (run kc ec)) (cong just op)

shiftCong : ∀ o {w a a' c c'} → a ∶ w → a' ∶ w → a ⊑ a' → c ⊑ c' → Shift o a c ⊑ Shift o a' c'
shiftCong o {w} {a} {a'} {c} {c'} ta ta' ka kc =
  refines (λ p → shiftCong′ {o} {w} {a} {a'} {c} {c'} ta' ka kc (shE↓ {o} {w} {a} {c} ta p))

relCong′ : ∀ {o a a' b b' z} → widthOf a' ≡ widthOf a → a ⊑ a' → b ⊑ b' → RelV o a b z → eval (Rel o a' b') ≡ just z
relCong′ {o} {a} {a'} {b} {b'} wd ka kb (relv x y c ex ey ec bc) =
  trans (cong (λ u → evR o u (eval a') (eval b')) wd)
    (trans (relV o (widthOf a) (run ka ex) (run kb ey)) (trans (map≡ ec bool) (cong just bc)))

relCong : ∀ o {w a a' b b'} → a ∶ w → a' ∶ w → a ⊑ a' → b ⊑ b' → Rel o a b ⊑ Rel o a' b'
relCong o {w} {a} {a'} {b} {b'} ta ta' ka kb =
  refines (λ p → relCong′ {o} {a} {a'} {b} {b'} (trans (widthOf-sound ta') (sym (widthOf-sound ta))) ka kb (rel↓ o a b p))

andCong′ : ∀ {a a' b b' v} → b ∶ W1 → a ⊑ a' → b ⊑ b' → AndE a b v → eval (Logic LAnd a' b') ≡ just v
andCong′ {a' = a'} {b' = b'} tb ka kb (and0 ea v0) =
  trans (evalLogic LAnd a' b') (trans (and↑0 (eval b') (run ka ea)) (cong just (sym v0)))
andCong′ {a' = a'} {b' = b'} tb ka kb (and1 ea eb) =
  trans (evalLogic LAnd a' b') (and↑1 (range M tb eb) (run ka ea) (run kb eb))

orCong′ : ∀ {a a' b b' v} → b ∶ W1 → a ⊑ a' → b ⊑ b' → OrE a b v → eval (Logic LOr a' b') ≡ just v
orCong′ {a' = a'} {b' = b'} tb ka kb (or1 ea v1) =
  trans (evalLogic LOr a' b') (trans (or↑1 (eval b') (run ka ea)) (cong just (sym v1)))
orCong′ {a' = a'} {b' = b'} tb ka kb (or0 ea eb) =
  trans (evalLogic LOr a' b') (or↑0 (range M tb eb) (run ka ea) (run kb eb))

logicCong : ∀ o {a a' b b'} → a ∶ W1 → b ∶ W1 → a ⊑ a' → b ⊑ b' → Logic o a b ⊑ Logic o a' b'
logicCong LAnd {a} {a'} {b} {b'} ta tb ka kb = refines (λ p → andCong′ {a} {a'} {b} {b'} tb ka kb (and↓ ta tb p))
logicCong LOr  {a} {a'} {b} {b'} ta tb ka kb = refines (λ p → orCong′ {a} {a'} {b} {b'} tb ka kb (or↓ ta tb p))

notCong′ : ∀ {a a' val} → a ⊑ a' → Bind (eval a) (λ x → bool (x ≡ᵇ 0) ≡ val) → eval (Not a') ≡ just val
notCong′ ka (got x ea r) = trans (map≡ (run ka ea) (λ x → bool (x ≡ᵇ 0))) (cong just r)

notCong : ∀ {a a'} → a ⊑ a' → Not a ⊑ Not a'
notCong {a} {a'} ka = refines (λ p → notCong′ {a} {a'} ka (map↓ (λ x → bool (x ≡ᵇ 0)) (eval a) p))

unCong′ : ∀ {o a a' val} → widthOf a' ≡ widthOf a → a ⊑ a' →
          Bind (eval a) (λ x → unOp o (bits (widthOf a)) x ≡ just val) → eval (Un o a') ≡ just val
unCong′ {o} {a} {a'} wd ka (got x ea r) =
  trans (bind≡ (run ka ea) (unOp o (bits (widthOf a')))) (trans (cong (λ u → unOp o (bits u) x) wd) r)

unCong : ∀ o {w a a'} → a ∶ w → a' ∶ w → a ⊑ a' → Un o a ⊑ Un o a'
unCong o {w} {a} {a'} ta ta' ka =
  refines (λ p → unCong′ {o} {a} {a'} (trans (widthOf-sound ta') (sym (widthOf-sound ta))) ka
                   (bind↓ (eval a) (unOp o (bits (widthOf a))) p))

zextCong : ∀ w {a a'} → a ⊑ a' → ZExt w a ⊑ ZExt w a'
zextCong w ka = refines (λ p → run ka p)

sextCong′ : ∀ {w a a' val} → widthOf a' ≡ widthOf a → a ⊑ a' →
            Bind (eval a) (λ x → sext (bits (widthOf a)) (bits w) x ≡ val) → eval (SExt w a') ≡ just val
sextCong′ {w} {a} {a'} wd ka (got x ea r) =
  trans (map≡ (run ka ea) (sext (bits (widthOf a')) (bits w)))
    (trans (cong (λ u → just (sext (bits u) (bits w) x)) wd) (cong just r))

sextCong : ∀ w {v a a'} → a ∶ v → a' ∶ v → a ⊑ a' → SExt w a ⊑ SExt w a'
sextCong w {v} {a} {a'} ta ta' ka =
  refines (λ p → sextCong′ {w} {a} {a'} (trans (widthOf-sound ta') (sym (widthOf-sound ta))) ka
                   (map↓ (sext (bits (widthOf a)) (bits w)) (eval a) p))

truncCong′ : ∀ {w a a' val} → a ⊑ a' → Bind (eval a) (λ x → trunc (bits (widthOf a)) (bits w) x ≡ val) →
             eval (Trunc w a') ≡ just val
truncCong′ {w} {a} {a'} ka (got x ea r) = trans (map≡ (run ka ea) (trunc (bits (widthOf a')) (bits w))) (cong just r)

truncCong : ∀ w {a a'} → a ⊑ a' → Trunc w a ⊑ Trunc w a'
truncCong w {a} {a'} ka = refines (λ p → truncCong′ {w} {a} {a'} ka (map↓ (trunc (bits (widthOf a)) (bits w)) (eval a) p))

selCCong′ : ∀ {c c' a b val} → c ⊑ c' → SelV c a b val → eval (Sel c' a b) ≡ just val
selCCong′ {c} {c'} {a} {b} kc (selv n ec r) = trans (selE c' a b (run kc ec)) r

selCCong : ∀ {c c'} a b → c ⊑ c' → Sel c a b ⊑ Sel c' a b
selCCong {c} {c'} a b kc = refines (λ p → selCCong′ {c} {c'} {a} {b} kc (sel↓ c a b p))

memCong′ : ∀ {w a a' val} → a ⊑ a' → Bind (eval a) (λ x → mod2 (bits w) (load (bits w) x) ≡ val) → eval (MemE w a') ≡ just val
memCong′ {w} ka (got x ea r) = trans (map≡ (run ka ea) (λ x → mod2 (bits w) (load (bits w) x))) (cong just r)

memCong : ∀ w {a a'} → a ⊑ a' → MemE w a ⊑ MemE w a'
memCong w {a} {a'} ka = refines (λ p → memCong′ {w} {a} {a'} ka (map↓ (λ x → mod2 (bits w) (load (bits w) x)) (eval a) p))

-- ---------------------------------------------------------------------------
-- The simplifier

sT : ∀ {w} e → e ∶ w → simplifyT MI e ∶ w
sT = simplifyT-t M MI C

mutual
  -- | The theorem: every value of a typed expression is a value of it
  -- simplified.
  simplifyT-ok : ∀ {w} e → e ∶ w → e ⊑ simplifyT MI e
  simplifyT-ok e te =
    ⊑-trans (simplifyNode-ok (simplifyNode-v MI e) te)
            (fold-ok (simplifyNode MI e) (simplifyNode-T M MI C (simplifyNode-v MI e) te))

  simplifyNode-ok : ∀ {w e} → simplifyNode-V MI e → e ∶ w → e ⊑ simplifyNode MI e
  simplifyNode-ok (simplifyNode-1 _ o a b) (tBin ta tb) =
    ⊑-trans (binCong2 o ta (sT a ta) (simplifyT-ok a ta) (simplifyT-ok b tb))
            (bin-ok deep o (simplifyT MI a) (simplifyT MI b) (sT a ta) (sT b tb))
  simplifyNode-ok (simplifyNode-2 _ o a c) (tShift ta tc) =
    ⊑-trans (shiftCong o ta (sT a ta) (simplifyT-ok a ta) (simplifyT-ok c tc))
            (shift-ok deep o (simplifyT MI a) (simplifyT MI c) (sT a ta) (sT c tc))
  simplifyNode-ok (simplifyNode-3 _ o a b) (tRel ta tb) =
    ⊑-trans (relCong o ta (sT a ta) (simplifyT-ok a ta) (simplifyT-ok b tb))
            (rel-ok (rel-v o (simplifyT MI a) (simplifyT MI b)) (sT a ta) (sT b tb))
  simplifyNode-ok (simplifyNode-4 _ o a b) (tLogic ta tb) =
    ⊑-trans (logicCong o ta tb (simplifyT-ok a ta) (simplifyT-ok b tb))
            (logicE-ok deep o (simplifyT MI a) (simplifyT MI b) (sT a ta) (sT b tb))
  simplifyNode-ok (simplifyNode-5 _ a) (tNot ta) =
    ⊑-trans (notCong (simplifyT-ok a ta)) (notE-ok deep (simplifyT MI a) (sT a ta))
  simplifyNode-ok (simplifyNode-6 _ o a) (tUn ta) =
    ⊑-trans (unCong o ta (sT a ta) (simplifyT-ok a ta)) (unOf-ok (unOf-v o (simplifyT MI a)) (sT a ta))
  simplifyNode-ok (simplifyNode-7 _ w a) (tZExt lt ta) =
    ⊑-trans (zextCong w (simplifyT-ok a ta))
            (zextOf-ok (zextOf-v w (simplifyT MI a) (simplifyT MI a)) lt (sT a ta) refl)
  simplifyNode-ok (simplifyNode-8 _ w a) (tSExt lt ta) =
    ⊑-trans (sextCong w ta (sT a ta) (simplifyT-ok a ta))
            (sextOf-ok (sextOf-v w (simplifyT MI a) (simplifyT MI a)) lt (sT a ta) refl)
  simplifyNode-ok (simplifyNode-9 _ w a) (tTrunc lt ta) =
    ⊑-trans (truncCong w (simplifyT-ok a ta))
            (truncOf-ok (truncOf-v MI w (simplifyT MI a) (simplifyT MI a)) lt (sT a ta) (sT a ta) refl)
  simplifyNode-ok (simplifyNode-10 _ c a b) (tSel tc ta tb) =
    ⊑-trans (selCCong a b (simplifyT-ok c tc))
      (⊑-trans (selCong (simplifyT MI c) (simplifyT-ok a ta) (simplifyT-ok b tb))
               (sel-ok deep (simplifyT MI c) (simplifyT MI a) (simplifyT MI b) (sT c tc) (sT a ta) (sT b tb)))
  simplifyNode-ok (simplifyNode-11 _ w a) (tMem ta) = memCong w (simplifyT-ok a ta)
  simplifyNode-ok (simplifyNode-12 _ _ eq) _ = ⊑-≡ eq ⊑-refl
