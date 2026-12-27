-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it imports Anamorph.IR.Simplify; formal/check.sh refuses
-- what --safe would.)
--
-- What the simplifier's fold needs of the evaluator it is given: that on a
-- closed expression (no register, no memory, nothing unknown) it gives what
-- the model does. Corresponds gives that, and so do the float operations
-- alone, whatever the registers and memory: a machine with the model's
-- floats and the evaluator's registers and memory corresponds to it, and a
-- closed expression has the same value on both. So the simplifier keeps
-- every value on every state (plan 0.16, section 3), with the evaluator the
-- liveness is given.
module Anamorph.IR.EvalI.Closed where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Empty using (⊥; ⊥-elim)
import Data.Nat.Base
open import Data.Integer.Base using (+_)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; map)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym)

open import Haskell.Prim using (Bool; True; False)
open import Data.Bool.Base using (if_then_else_)
open import Haskell.Prim.Bool using (_&&_; not)

open import Anamorph.IR.Expr
open import Anamorph.IR.Typing
open import Anamorph.IR.Eval using (Machine; module Meaning)
open import Anamorph.IR.EvalI using (MachineI; evalI; regI; byteI; fpArithI; fpRelI; fpFunI)
open import Anamorph.IR.EvalI.Model using (Corresponds; agree; hs; hsB)
open import Anamorph.IR.Simplify using (closed; isConst)

ClosedAgree : Machine → MachineI → Set
ClosedAgree M MI = ∀ {w} e → closed e ≡ True → e ∶ w → evalI MI e ≡ hs (Meaning.eval M e)

from-corr : ∀ M MI → Corresponds M MI → ClosedAgree M MI
from-corr M MI C e _ te = agree M MI C te

-- The float operations of the evaluator are the model's.
record FloatsAgree (M : Machine) (MI : MachineI) : Set where
  field
    fpArith-ok : ∀ o w x y → fpArithI MI o (+ w) (+ x) (+ y) ≡ hs (Machine.fpArith M o w x y)
    fpRel-ok   : ∀ o w x y → fpRelI MI o (+ w) (+ x) (+ y) ≡ hsB (Machine.fpRel M o w x y)
    fpFun-ok   : ∀ o x → fpFunI MI o (+ x) ≡ hs (Machine.fpFun M o x)
open FloatsAgree

-- The model's floats, the evaluator's registers and memory, of bytes.
twin : Machine → MachineI → Machine
twin M MI = record M { reg = regI MI ; byte = λ n → byteI MI (+ n) ; cellP = 7 }

twin-corr : ∀ M MI → FloatsAgree M MI → Corresponds (twin M MI) MI
twin-corr M MI F = record
  { reg-ok = λ _ → refl ; byte-ok = λ _ → refl ; cell-8 = refl
  ; fpArith-ok = fpArith-ok F ; fpRel-ok = fpRel-ok F ; fpFun-ok = fpFun-ok F }

-- ---------------------------------------------------------------------------
-- A closed expression: the same on both

&&-T : ∀ {a b : Bool} → (a && b) ≡ True → a ≡ True × b ≡ True
&&-T {True} {True} _ = refl , refl

-- What the fold folds is closed.
closed-of : ∀ e → (closed e && not (isConst e)) ≡ True → closed e ≡ True
closed-of e h = proj₁ (&&-T {closed e} {not (isConst e)} h)

F≢T : False ≡ True → ⊥
F≢T ()

bind-cong : ∀ {A B : Set} (m : Maybe A) {f g : A → Maybe B} → (∀ x → f x ≡ g x) → (m >>= f) ≡ (m >>= g)
bind-cong nothing  h = refl
bind-cong (just x) h = h x

map-cong : ∀ {A B : Set} (m : Maybe A) {f g : A → B} → (∀ x → f x ≡ g x) → map f m ≡ map g m
map-cong nothing  h = refl
map-cong (just x) h = cong just (h x)

module _ (M : Machine) (MI : MachineI) where
  private
    module E = Meaning M
    module T = Meaning (twin M MI)

  binOp-same : ∀ o w x y → E.binOp o w x y ≡ T.binOp o w x y
  binOp-same Add    w x y = refl
  binOp-same Sub    w x y = refl
  binOp-same Mul    w x y = refl
  binOp-same And    w x y = refl
  binOp-same Or     w x y = refl
  binOp-same Xor    w x y = refl
  binOp-same UDiv   w x y = refl
  binOp-same UMod   w x y = refl
  binOp-same SDiv   w x y = refl
  binOp-same SMod   w x y = refl
  binOp-same UMulHi w x y = refl
  binOp-same SMulHi w x y = refl
  binOp-same (Fp o) w x y = refl

  shOp-same : ∀ o w x y → E.shOp o w x y ≡ T.shOp o w x y
  shOp-same Shl w x y = refl
  shOp-same Shr w x y = refl
  shOp-same Sar w x y = refl

  relOp-same : ∀ o w x y → E.relOp o w x y ≡ T.relOp o w x y
  relOp-same Eq       w x y = refl
  relOp-same Ne       w x y = refl
  relOp-same Lt       w x y = refl
  relOp-same Gt       w x y = refl
  relOp-same Le       w x y = refl
  relOp-same Ge       w x y = refl
  relOp-same ULt      w x y = refl
  relOp-same UGt      w x y = refl
  relOp-same ULe      w x y = refl
  relOp-same UGe      w x y = refl
  relOp-same (FpIs o) w x y = refl

  unOp-same : ∀ o w x → E.unOp o w x ≡ T.unOp o w x
  unOp-same Neg      w x = refl
  unOp-same Inv      w x = refl
  unOp-same Popcnt   w x = refl
  unOp-same Ctz      w x = refl
  unOp-same Clz      w x = refl
  unOp-same Sat32    w x = refl
  unOp-same (FpTo o) w x = refl

  bool-same : ∀ b → E.bool b ≡ T.bool b
  bool-same True  = refl
  bool-same False = refl

  nz-same : ∀ x → E.nonzero x ≡ T.nonzero x
  nz-same x = refl

  mutual
   closed-same : ∀ e → closed e ≡ True → E.eval e ≡ T.eval e
   closed-same (Const w k)   h = refl
   closed-same (RegE r)      h = ⊥-elim (F≢T h)
   closed-same (MemE w a)    h = ⊥-elim (F≢T h)
   closed-same (Unk w t)     h = ⊥-elim (F≢T h)
   closed-same (Bin o a b)   h =
     trans (cong₂ (λ p q → p >>= λ x → q >>= λ y → E.binOp o (bits (widthOf a)) x y)
                  (closed-same a (proj₁ (&&-T h))) (closed-same b (proj₂ (&&-T h))))
           (bind-cong (T.eval a) (λ x → bind-cong (T.eval b) (λ y → binOp-same o (bits (widthOf a)) x y)))
   closed-same (Shift o a c) h =
     trans (cong₂ (λ p q → p >>= λ x → map (E.shOp o (bits (widthOf a)) x) q)
                  (closed-same a (proj₁ (&&-T h))) (closed-same c (proj₂ (&&-T h))))
           (bind-cong (T.eval a) (λ x → map-cong (T.eval c) (λ y → shOp-same o (bits (widthOf a)) x y)))
   closed-same (Rel o a b)   h =
     trans (cong₂ (λ p q → p >>= λ x → q >>= λ y → map E.bool (E.relOp o (bits (widthOf a)) x y))
                  (closed-same a (proj₁ (&&-T h))) (closed-same b (proj₂ (&&-T h))))
           (bind-cong (T.eval a) (λ x → bind-cong (T.eval b) (λ y →
              trans (cong (map E.bool) (relOp-same o (bits (widthOf a)) x y)) (map-cong (T.relOp o (bits (widthOf a)) x y) bool-same))))
   closed-same (Logic LAnd a b) h =
     trans (cong₂ (λ p q → p >>= λ x → if E.nonzero x then map (λ y → E.bool (E.nonzero y)) q else just 0)
                  (closed-same a (proj₁ (&&-T h))) (closed-same b (proj₂ (&&-T h))))
           (bind-cong (T.eval a) (λ x → cong (λ f → if E.nonzero x then map f (T.eval b) else just 0) refl))
   closed-same (Logic LOr a b) h =
     trans (cong₂ (λ p q → p >>= λ x → if E.nonzero x then just 1 else map (λ y → E.bool (E.nonzero y)) q)
                  (closed-same a (proj₁ (&&-T h))) (closed-same b (proj₂ (&&-T h))))
           (bind-cong (T.eval a) (λ x → refl))
   closed-same (Not a)       h = cong (map (λ x → E.bool (x Data.Nat.Base.≡ᵇ 0))) (closed-same a h)
   closed-same (Un o a)      h =
     trans (cong (λ p → p >>= E.unOp o (bits (widthOf a))) (closed-same a h))
           (bind-cong (T.eval a) (λ x → unOp-same o (bits (widthOf a)) x))
   closed-same (ZExt w a)    h = closed-same a h
   closed-same (SExt w a)    h = cong (map _) (closed-same a h)
   closed-same (Trunc w a)   h = cong (map _) (closed-same a h)
   closed-same (Sel c a b)   h = closed-sel c a b (&&-T {closed c} {closed a && closed b} h)

   closed-sel : ∀ c a b → closed c ≡ True × (closed a && closed b) ≡ True → E.eval (Sel c a b) ≡ T.eval (Sel c a b)
   closed-sel c a b (hc , h) = closed-sel′ c a b hc (&&-T {closed a} {closed b} h)

   closed-sel′ : ∀ c a b → closed c ≡ True → closed a ≡ True × closed b ≡ True → E.eval (Sel c a b) ≡ T.eval (Sel c a b)
   closed-sel′ c a b hc (ha , hb) =
     trans (cong₂ (λ p q → p >>= λ v → if E.nonzero v then q else E.eval b) (closed-same c hc) (closed-same a ha))
           (bind-cong (T.eval c) (λ v → cong (λ q → if E.nonzero v then T.eval a else q) (closed-same b hb)))

-- On every machine with the evaluator's floats: what the fold needs.
floats-closed : ∀ M MI → FloatsAgree M MI → ClosedAgree M MI
floats-closed M MI F e h te = trans (agree (twin M MI) MI (twin-corr M MI F) te) (cong hs (sym (closed-same M MI e h)))
