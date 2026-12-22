-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Fold, which agda2hs compiles.)
--
-- Folding keeps values (plan 0.16, section 3): the reads of e put first
-- (firstRead) keep an expression's value and width, the operands of what
-- it swaps commuting.
module Anamorph.Flow.Fold.Value where

open import Haskell.Prelude using (Bool; True; False; _&&_; not; _≡_; refl)
open import Data.Bool.Base using (if_then_else_)
import Haskell.Prim.Tuple as HT
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; map)
open import Data.Nat.Base using (ℕ)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (sym; cong; cong₂; trans; subst)

open import Anamorph.IR.Expr
open import Anamorph.IR.Eval
open import Anamorph.IR.Typing using (bits; _∶_; tConst; tReg; tMem; tBin; tShift; tRel; tLogic; tNot; tUn; tZExt; tSExt; tTrunc; tSel; tUnk)
open import Anamorph.IR.Simplify.Typing using (eqW-sound)
open import Anamorph.Word using (add; mul; and; or; xor; mod2; sext; trunc)
open import Anamorph.Flow.Sem.Eval using (>>=-cong)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (_≡ᵇ_)
open import Anamorph.Word.Ring using (addComm; mulComm)
open import Anamorph.Word.BitLaws using (andN-comm; orN-comm; xorN-comm)
open import Anamorph.Flow.Fold
open import Anamorph.Flow.Prop using (hasMem)
open import Anamorph.Prim.Names.Laws using (&&-T; if-T; if-F) renaming (bool to boolV)

-- ---------------------------------------------------------------------------
-- A swap: kept, or the operands of one that commutes at one width

data SwapV (e : Expr) (o : BinOp) (a b : Expr) : Set where
  kept    : swapB e o a b ≡ Bin o a b → SwapV e o a b
  swapped : swapB e o a b ≡ Bin o b a → commOp o ≡ True → widthOf a ≡ widthOf b → SwapV e o a b

and1 : ∀ a {r : Bool} → (a && r) ≡ True → a ≡ True
and1 True  h = refl
and1 False ()

and5 : ∀ a b c d (x : Bool) → (a && b && c && d && x) ≡ True → x ≡ True
and5 True  True  True  True  x h = h
and5 False _     _     _     _ ()
and5 True  False _     _     _ ()
and5 True  True  False _     _ ()
and5 True  True  True  False _ ()

swapV′ : ∀ e o a b (c : Bool)
       → (commOp o && hasMem a && not (sharesLoad e a) && sharesLoad e b && eqW (widthOf a) (widthOf b)) ≡ c
       → c ≡ True ⊎ c ≡ False → SwapV e o a b
swapV′ e o a b c h (inj₁ t) =
  swapped (if-T (trans h t)) (and1 (commOp o) (trans h t))
          (eqW-sound (widthOf a) (widthOf b)
            (and5 (commOp o) (hasMem a) (not (sharesLoad e a)) (sharesLoad e b) _ (trans h t)))
swapV′ e o a b c h (inj₂ f) = kept (if-F (trans h f))

swapV : ∀ e o a b → SwapV e o a b
swapV e o a b = swapV′ e o a b _ refl (boolV _)

-- ---------------------------------------------------------------------------
-- The width

mutual
 firstRead-w : ∀ e x → widthOf (firstRead e x) ≡ widthOf x
 firstRead-w e (Const w k)   = refl
 firstRead-w e (RegE r)      = refl
 firstRead-w e (MemE w a)    = refl
 firstRead-w e (Bin o a b)   = bin-w e o a b (swapV e o (firstRead e a) (firstRead e b))
 firstRead-w e (Shift o a b) = firstRead-w e a
 firstRead-w e (Rel o a b)   = refl
 firstRead-w e (Logic o a b) = refl
 firstRead-w e (Not a)       = refl
 firstRead-w e (Un o a)      = firstRead-w e a
 firstRead-w e (ZExt w a)    = refl
 firstRead-w e (SExt w a)    = refl
 firstRead-w e (Trunc w a)   = refl
 firstRead-w e (Sel c a b)   = firstRead-w e a
 firstRead-w e (Unk w t)     = refl

 bin-w : ∀ e o a b → SwapV e o (firstRead e a) (firstRead e b) → widthOf (swapB e o (firstRead e a) (firstRead e b)) ≡ widthOf a
 bin-w e o a b (kept h)        = trans (cong widthOf h) (firstRead-w e a)
 bin-w e o a b (swapped h _ w) = trans (cong widthOf h) (trans (sym w) (firstRead-w e a))

-- The type
mutual
  firstRead-t : ∀ e x {w} → x ∶ w → firstRead e x ∶ w
  firstRead-t e (Const w k)   t = t
  firstRead-t e (RegE r)      t = t
  firstRead-t e (MemE w a)    (tMem t) = tMem (firstRead-t e a t)
  firstRead-t e (Bin o a b)   (tBin ta tb) = bin-t e o a b (firstRead-t e a ta) (firstRead-t e b tb) (swapV e o (firstRead e a) (firstRead e b))
  firstRead-t e (Shift o a b) (tShift ta tb) = tShift (firstRead-t e a ta) (firstRead-t e b tb)
  firstRead-t e (Rel o a b)   (tRel ta tb) = tRel (firstRead-t e a ta) (firstRead-t e b tb)
  firstRead-t e (Logic o a b) (tLogic ta tb) = tLogic (firstRead-t e a ta) (firstRead-t e b tb)
  firstRead-t e (Not a)       (tNot t) = tNot (firstRead-t e a t)
  firstRead-t e (Un o a)      (tUn t) = tUn (firstRead-t e a t)
  firstRead-t e (ZExt w a)    (tZExt l t) = tZExt l (firstRead-t e a t)
  firstRead-t e (SExt w a)    (tSExt l t) = tSExt l (firstRead-t e a t)
  firstRead-t e (Trunc w a)   (tTrunc l t) = tTrunc l (firstRead-t e a t)
  firstRead-t e (Sel c a b)   (tSel tc ta tb) = tSel (firstRead-t e c tc) (firstRead-t e a ta) (firstRead-t e b tb)
  firstRead-t e (Unk w s)     t = t

  bin-t : ∀ e o a b {w} → firstRead e a ∶ w → firstRead e b ∶ w → SwapV e o (firstRead e a) (firstRead e b)
        → swapB e o (firstRead e a) (firstRead e b) ∶ w
  bin-t e o a b ta tb (kept h)        = subst (λ y → y ∶ _) (sym h) (tBin ta tb)
  bin-t e o a b ta tb (swapped h _ _) = subst (λ y → y ∶ _) (sym h) (tBin tb ta)

-- ---------------------------------------------------------------------------
-- The value

cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {x x′ y y′ z z′} → x ≡ x′ → y ≡ y′ → z ≡ z′ → f x y z ≡ f x′ y′ z′
cong₃ f refl refl refl = refl

module FirstV (M : Machine) where
  open Meaning M

  binOp-comm : ∀ o w x y → commOp o ≡ True → binOp o w x y ≡ binOp o w y x
  binOp-comm Add w x y _ = cong just (addComm w (+_ x) (+_ y))
  binOp-comm Mul w x y _ = cong just (mulComm w (+_ x) (+_ y))
  binOp-comm And w x y _ = cong just (cong (λ z → mod2 w (+_ z)) (andN-comm x y))
  binOp-comm Or  w x y _ = cong just (cong (λ z → mod2 w (+_ z)) (orN-comm x y))
  binOp-comm Xor w x y _ = cong just (cong (λ z → mod2 w (+_ z)) (xorN-comm x y))
  binOp-comm Sub    w x y ()
  binOp-comm UDiv   w x y ()
  binOp-comm UMod   w x y ()
  binOp-comm SDiv   w x y ()
  binOp-comm SMod   w x y ()
  binOp-comm UMulHi w x y ()
  binOp-comm SMulHi w x y ()
  binOp-comm (Fp _) w x y ()

  -- Two values asked for in either order.
  bind-swap : ∀ (ma mb : Maybe ℕ) (f : ℕ → ℕ → Maybe ℕ)
            → (mb >>= λ y → ma >>= λ x → f x y) ≡ (ma >>= λ x → mb >>= λ y → f x y)
  bind-swap nothing  nothing  f = refl
  bind-swap nothing  (just y) f = refl
  bind-swap (just x) nothing  f = refl
  bind-swap (just x) (just y) f = refl

  bin-eq : ∀ o a b a′ b′ → eval a′ ≡ eval a → eval b′ ≡ eval b → widthOf a′ ≡ widthOf a
         → eval (Bin o a′ b′) ≡ eval (Bin o a b)
  bin-eq o a b a′ b′ ha hb hw =
    trans (cong (λ u → eval a′ >>= λ x → eval b′ >>= λ y → binOp o (bits u) x y) hw)
          (cong₂ (λ p q → p >>= λ x → q >>= λ y → binOp o (bits (widthOf a)) x y) ha hb)

  -- Swapped where it commutes, at one width: the same value.
  swap-eq : ∀ o a b → commOp o ≡ True → widthOf a ≡ widthOf b → eval (Bin o b a) ≡ eval (Bin o a b)
  swap-eq o a b c w =
    trans (cong (λ u → eval b >>= λ y → eval a >>= λ x → binOp o (bits u) y x) (sym w))
          (trans (>>=-cong (eval b) (λ y → >>=-cong (eval a) (λ x → binOp-comm o (bits (widthOf a)) y x c)))
                 (bind-swap (eval a) (eval b) (λ x y → binOp o (bits (widthOf a)) x y)))

  mutual
    firstRead-v : ∀ e x → eval (firstRead e x) ≡ eval x
    firstRead-v e (Const w k)   = refl
    firstRead-v e (RegE r)      = refl
    firstRead-v e (MemE w a)    = cong (map (λ x → mod2 (bits w) (load (bits w) x))) (firstRead-v e a)
    firstRead-v e (Bin o a b)   = bin-v e o a b (swapV e o (firstRead e a) (firstRead e b))
    firstRead-v e (Shift o a c) =
      trans (cong (λ u → eval (firstRead e a) >>= λ x → map (shOp o (bits u) x) (eval (firstRead e c))) (firstRead-w e a))
            (cong₂ (λ p q → p >>= λ x → map (shOp o (bits (widthOf a)) x) q) (firstRead-v e a) (firstRead-v e c))
    firstRead-v e (Rel o a b)   =
      trans (cong (λ u → eval (firstRead e a) >>= λ x → eval (firstRead e b) >>= λ y → map bool (relOp o (bits u) x y)) (firstRead-w e a))
            (cong₂ (λ p q → p >>= λ x → q >>= λ y → map bool (relOp o (bits (widthOf a)) x y)) (firstRead-v e a) (firstRead-v e b))
    firstRead-v e (Logic LAnd a b) =
      cong₂ (λ p q → p >>= λ x → if nonzero x then map (λ y → bool (nonzero y)) q else just 0) (firstRead-v e a) (firstRead-v e b)
    firstRead-v e (Logic LOr a b) =
      cong₂ (λ p q → p >>= λ x → if nonzero x then just 1 else map (λ y → bool (nonzero y)) q) (firstRead-v e a) (firstRead-v e b)
    firstRead-v e (Not a)       = cong (map (λ x → bool (x ≡ᵇ 0))) (firstRead-v e a)
    firstRead-v e (Un o a)      =
      trans (cong (λ u → eval (firstRead e a) >>= unOp o (bits u)) (firstRead-w e a))
            (cong (λ p → p >>= unOp o (bits (widthOf a))) (firstRead-v e a))
    firstRead-v e (ZExt w a)    = firstRead-v e a
    firstRead-v e (SExt w a)    =
      trans (cong (λ u → map (sext (bits u) (bits w)) (eval (firstRead e a))) (firstRead-w e a))
            (cong (map (sext (bits (widthOf a)) (bits w))) (firstRead-v e a))
    firstRead-v e (Trunc w a)   =
      trans (cong (λ u → map (trunc (bits u) (bits w)) (eval (firstRead e a))) (firstRead-w e a))
            (cong (map (trunc (bits (widthOf a)) (bits w))) (firstRead-v e a))
    firstRead-v e (Sel c a b)   =
      cong₃ (λ p q r → p >>= λ v → if nonzero v then q else r) (firstRead-v e c) (firstRead-v e a) (firstRead-v e b)
    firstRead-v e (Unk w t)     = refl

    bin-v : ∀ e o a b → SwapV e o (firstRead e a) (firstRead e b) → eval (swapB e o (firstRead e a) (firstRead e b)) ≡ eval (Bin o a b)
    bin-v e o a b (kept h) =
      trans (cong eval h) (bin-eq o a b (firstRead e a) (firstRead e b) (firstRead-v e a) (firstRead-v e b) (firstRead-w e a))
    bin-v e o a b (swapped h c w) =
      trans (cong eval h)
            (trans (swap-eq o (firstRead e a) (firstRead e b) c w)
                   (bin-eq o a b (firstRead e a) (firstRead e b) (firstRead-v e a) (firstRead-v e b) (firstRead-w e a)))
