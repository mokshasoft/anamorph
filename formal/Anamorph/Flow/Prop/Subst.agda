-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Prop, which agda2hs compiles.)
--
-- Substitution keeps values: where each register an
-- expression reads is given something that has, in the second state, the
-- value the register has in the first, and its width, the expression
-- substituted has in the second state the value it had in the first; and
-- its type.
module Anamorph.Flow.Prop.Subst where

open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; map)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym; subst)
import Haskell.Prim.Maybe as HM
open import Haskell.Prim.List using () renaming (_++_ to _++ʰ_)
open import Haskell.Data.Maybe using (fromMaybe)

open import Anamorph.IR.Expr
open import Anamorph.IR.Eval
open import Anamorph.IR.Typing using (bits; _∶_; tConst; tReg; tMem; tBin; tShift; tRel; tLogic; tNot; tUn; tZExt; tSExt; tTrunc; tSel; tUnk)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Ends using (SameMem)
open import Anamorph.Flow.Sem.Eval
open import Anamorph.Flow.Prop using (substWith; regsOf)
open import Anamorph.Word using (mod2; sext; trunc)
import Data.Nat.Base

-- ---------------------------------------------------------------------------
-- A register in a list

data _∈R_ (r : Reg) : List Reg → Set where
  here  : ∀ {rs} → r ∈R (r ∷ rs)
  there : ∀ {s rs} → r ∈R rs → r ∈R (s ∷ rs)

∈R-++ˡ : ∀ {r xs ys} → r ∈R xs → r ∈R (xs ++ʰ ys)
∈R-++ˡ here      = here
∈R-++ˡ (there t) = there (∈R-++ˡ t)

∈R-++ʳ : ∀ {r} xs {ys} → r ∈R ys → r ∈R (xs ++ʰ ys)
∈R-++ʳ []       t = t
∈R-++ʳ (x ∷ xs) t = there (∈R-++ʳ xs t)

-- In the first, second or third of three.
in1 : ∀ {r} xs ys zs → r ∈R xs → r ∈R (xs ++ʰ ys ++ʰ zs)
in1 xs ys zs t = ∈R-++ˡ t

in2 : ∀ {r} xs ys zs → r ∈R ys → r ∈R (xs ++ʰ ys ++ʰ zs)
in2 xs ys zs t = ∈R-++ʳ xs (∈R-++ˡ t)

in3 : ∀ {r} xs ys zs → r ∈R zs → r ∈R (xs ++ʰ ys ++ʰ zs)
in3 xs ys zs t = ∈R-++ʳ xs (∈R-++ʳ ys t)

-- ---------------------------------------------------------------------------
-- What a register is given

module _ (f : Reg → HM.Maybe Expr) where

  val : Reg → Expr
  val r = fromMaybe (RegE r) (f r)

  -- Each register an expression reads, given something of its width.
  Wd : Expr → Set
  Wd e = ∀ r → r ∈R regsOf e → widthOf (val r) ≡ regW r

  width-subst : ∀ e → Wd e → widthOf (substWith f e) ≡ widthOf e
  width-subst (Const w k)   h = refl
  width-subst (RegE r)      h = h r here
  width-subst (MemE w a)    h = refl
  width-subst (Bin o a b)   h = width-subst a (λ r t → h r (∈R-++ˡ t))
  width-subst (Shift o a b) h = width-subst a (λ r t → h r (∈R-++ˡ t))
  width-subst (Rel o a b)   h = refl
  width-subst (Logic o a b) h = refl
  width-subst (Not a)       h = refl
  width-subst (Un o a)      h = width-subst a h
  width-subst (ZExt w a)    h = refl
  width-subst (SExt w a)    h = refl
  width-subst (Trunc w a)   h = refl
  width-subst (Sel c a b)   h = width-subst a (λ r t → h r (in2 (regsOf c) (regsOf a) (regsOf b) t))
  width-subst (Unk w t)     h = refl

  -- Each register an expression reads, given something of its type.
  Ty : Expr → Set
  Ty e = ∀ r → r ∈R regsOf e → val r ∶ regW r

  subst-t : ∀ {w} e → e ∶ w → Ty e → substWith f e ∶ w
  subst-t (Const w k)   (tConst p)      h = tConst p
  subst-t (RegE r)      tReg            h = h r here
  subst-t (MemE w a)    (tMem ta)       h = tMem (subst-t a ta h)
  subst-t (Bin o a b)   (tBin ta tb)    h = tBin (subst-t a ta (λ r t → h r (∈R-++ˡ t))) (subst-t b tb (λ r t → h r (∈R-++ʳ (regsOf a) t)))
  subst-t (Shift o a c) (tShift ta tc)  h = tShift (subst-t a ta (λ r t → h r (∈R-++ˡ t))) (subst-t c tc (λ r t → h r (∈R-++ʳ (regsOf a) t)))
  subst-t (Rel o a b)   (tRel ta tb)    h = tRel (subst-t a ta (λ r t → h r (∈R-++ˡ t))) (subst-t b tb (λ r t → h r (∈R-++ʳ (regsOf a) t)))
  subst-t (Logic o a b) (tLogic ta tb)  h = tLogic (subst-t a ta (λ r t → h r (∈R-++ˡ t))) (subst-t b tb (λ r t → h r (∈R-++ʳ (regsOf a) t)))
  subst-t (Not a)       (tNot ta)       h = tNot (subst-t a ta h)
  subst-t (Un o a)      (tUn ta)        h = tUn (subst-t a ta h)
  subst-t (ZExt w a)    (tZExt p ta)    h = tZExt p (subst-t a ta h)
  subst-t (SExt w a)    (tSExt p ta)    h = tSExt p (subst-t a ta h)
  subst-t (Trunc w a)   (tTrunc p ta)   h = tTrunc p (subst-t a ta h)
  subst-t (Sel c a b)   (tSel tc ta tb) h =
    tSel (subst-t c tc (λ r t → h r (in1 (regsOf c) (regsOf a) (regsOf b) t)))
         (subst-t a ta (λ r t → h r (in2 (regsOf c) (regsOf a) (regsOf b) t)))
         (subst-t b tb (λ r t → h r (in3 (regsOf c) (regsOf a) (regsOf b) t)))
  subst-t (Unk w s)     tUnk            h = tUnk

  -- -------------------------------------------------------------------------
  -- Values

  module Values {cp : ℕ} (F : Floats cp) (σ₁ σ₂ : St) (hm : SameMem σ₁ σ₂) where
    private
      module E₁ = Meaning (mach F σ₁)
      module E₂ = Meaning (mach F σ₂)

    -- Each register an expression reads, given its value and width.
    Vs : Expr → Set
    Vs e = ∀ r → r ∈R regsOf e → E₂.eval (val r) ≡ E₁.eval (RegE r)

    -- the operands of a node of two
    l2 : ∀ {P : Reg → Set} a b → (∀ r → r ∈R (regsOf a ++ʰ regsOf b) → P r) → ∀ r → r ∈R regsOf a → P r
    l2 a b h r t = h r (∈R-++ˡ t)

    r2 : ∀ {P : Reg → Set} a b → (∀ r → r ∈R (regsOf a ++ʰ regsOf b) → P r) → ∀ r → r ∈R regsOf b → P r
    r2 a b h r t = h r (∈R-++ʳ (regsOf a) t)

    eval-subst : ∀ e → Wd e → Vs e → E₂.eval (substWith f e) ≡ E₁.eval e
    eval-subst (Const w k)   hw hv = refl
    eval-subst (RegE r)      hw hv = hv r here
    eval-subst (MemE w a)    hw hv =
      trans (cong (map (λ x → mod2 (bits w) (E₂.load (bits w) x))) (eval-subst a hw hv))
            (map-cong (E₁.eval a) (λ x → cong (mod2 (bits w)) (sym (load-eq F σ₁ σ₂ hm (bits w) x))))
    eval-subst (Bin o a b)   hw hv =
      trans (cong₂ (λ p q → p >>= λ x → q >>= λ y → E₂.binOp o (bits (widthOf (substWith f a))) x y)
                   (eval-subst a (l2 a b hw) (l2 a b hv)) (eval-subst b (r2 a b hw) (r2 a b hv)))
      (trans (cong (λ u → E₁.eval a >>= λ x → E₁.eval b >>= λ y → E₂.binOp o (bits u) x y) (width-subst a (l2 a b hw)))
             (>>=-cong (E₁.eval a) (λ x → >>=-cong (E₁.eval b) (λ y → sym (binOp-eq F σ₁ σ₂ hm o (bits (widthOf a)) x y)))))
    eval-subst (Shift o a c) hw hv =
      trans (cong₂ (λ p q → p >>= λ x → map (E₂.shOp o (bits (widthOf (substWith f a))) x) q)
                   (eval-subst a (l2 a c hw) (l2 a c hv)) (eval-subst c (r2 a c hw) (r2 a c hv)))
            (cong (λ u → E₁.eval a >>= λ x → map (E₁.shOp o (bits u) x) (E₁.eval c)) (width-subst a (l2 a c hw)))
    eval-subst (Rel o a b)   hw hv =
      trans (cong₂ (λ p q → p >>= λ x → q >>= λ y → map E₂.bool (E₂.relOp o (bits (widthOf (substWith f a))) x y))
                   (eval-subst a (l2 a b hw) (l2 a b hv)) (eval-subst b (r2 a b hw) (r2 a b hv)))
      (trans (cong (λ u → E₁.eval a >>= λ x → E₁.eval b >>= λ y → map E₂.bool (E₂.relOp o (bits u) x y)) (width-subst a (l2 a b hw)))
             (>>=-cong (E₁.eval a) (λ x → >>=-cong (E₁.eval b) (λ y → cong (map E₁.bool) (sym (relOp-eq F σ₁ σ₂ hm o (bits (widthOf a)) x y))))))
    eval-subst (Logic LAnd a b) hw hv =
      cong₂ (λ p q → p >>= λ x → if E₁.nonzero x then map (λ y → E₁.bool (E₁.nonzero y)) q else just 0)
            (eval-subst a (l2 a b hw) (l2 a b hv)) (eval-subst b (r2 a b hw) (r2 a b hv))
    eval-subst (Logic LOr a b) hw hv =
      cong₂ (λ p q → p >>= λ x → if E₁.nonzero x then just 1 else map (λ y → E₁.bool (E₁.nonzero y)) q)
            (eval-subst a (l2 a b hw) (l2 a b hv)) (eval-subst b (r2 a b hw) (r2 a b hv))
    eval-subst (Not a)       hw hv = cong (map (λ x → E₁.bool (Data.Nat.Base._≡ᵇ_ x 0))) (eval-subst a hw hv)
    eval-subst (Un o a)      hw hv =
      trans (cong (λ p → p >>= E₂.unOp o (bits (widthOf (substWith f a)))) (eval-subst a hw hv))
      (trans (cong (λ u → E₁.eval a >>= E₂.unOp o (bits u)) (width-subst a hw))
             (>>=-cong (E₁.eval a) (λ x → sym (unOp-eq F σ₁ σ₂ hm o (bits (widthOf a)) x))))
    eval-subst (ZExt w a)    hw hv = eval-subst a hw hv
    eval-subst (SExt w a)    hw hv =
      trans (cong (map (sext (bits (widthOf (substWith f a))) (bits w))) (eval-subst a hw hv))
            (cong (λ u → map (sext (bits u) (bits w)) (E₁.eval a)) (width-subst a hw))
    eval-subst (Trunc w a)   hw hv =
      trans (cong (map (trunc (bits (widthOf (substWith f a))) (bits w))) (eval-subst a hw hv))
            (cong (λ u → map (trunc (bits u) (bits w)) (E₁.eval a)) (width-subst a hw))
    eval-subst (Sel c a b)   hw hv =
      trans (cong (λ p → p >>= λ v → if E₁.nonzero v then E₂.eval (substWith f a) else E₂.eval (substWith f b))
                  (eval-subst c (λ r t → hw r (in1 (regsOf c) (regsOf a) (regsOf b) t)) (λ r t → hv r (in1 (regsOf c) (regsOf a) (regsOf b) t))))
            (>>=-cong (E₁.eval c) (λ v → cong₂ (λ p q → if E₁.nonzero v then p else q)
              (eval-subst a (λ r t → hw r (in2 (regsOf c) (regsOf a) (regsOf b) t)) (λ r t → hv r (in2 (regsOf c) (regsOf a) (regsOf b) t)))
              (eval-subst b (λ r t → hw r (in3 (regsOf c) (regsOf a) (regsOf b) t)) (λ r t → hv r (in3 (regsOf c) (regsOf a) (regsOf b) t)))))
    eval-subst (Unk w t)     hw hv = refl
