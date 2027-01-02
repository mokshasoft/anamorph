-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.IR.Stmt, which agda2hs compiles.)
--
-- An expression's value depends on the registers it names and on memory,
-- and on nothing else of the state.
module Anamorph.Flow.Sem.Eval where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Anamorph.Flow.Sem.Ends using (SameMem)
open import Anamorph.Word using (mod2; sext; trunc)
open import Anamorph.IR.Typing using (bits)
import Data.Nat.Base
open import Data.Nat.Base using (_⊔_; _^_; _*_)
open import Data.Nat.DivMod using (_/_)
open import Data.List.Base using (upTo)
open import Data.Integer.Base as ℤ using (ℤ)
open import Data.List.Base using (List; []; _∷_; foldr)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; map)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans)

open import Anamorph.IR.Expr
open import Anamorph.IR.Eval
open import Anamorph.IR.Stmt using (namesE)
open import Anamorph.Flow.Sem
open import Anamorph.Prim.Names.Laws using (∈-here; ∈-unionˡ; ∈-unionʳ)
open import Anamorph.Prim.Names.Member using (_∈N_)

-- Two states agree on a list of names, and on memory.
SameOn : List Name → St → St → Set
SameOn ns σ₁ σ₂ = ∀ n → n ∈N ns → regs σ₁ n ≡ regs σ₂ n


>>=-cong : ∀ {A B : Set} (m : Maybe A) {f g : A → Maybe B} → (∀ x → f x ≡ g x) → (m >>= f) ≡ (m >>= g)
>>=-cong nothing  h = refl
>>=-cong (just x) h = h x

map-cong : ∀ {A B : Set} (m : Maybe A) {f g : A → B} → (∀ x → f x ≡ g x) → map f m ≡ map g m
map-cong nothing  h = refl
map-cong (just x) h = cong just (h x)

foldr-cong : ∀ {A B : Set} {f g : A → B → B} (z : B) (xs : List A) → (∀ x y → f x y ≡ g x y) → foldr f z xs ≡ foldr g z xs
foldr-cong z []       h = refl
foldr-cong {f = f} {g = g} z (x ∷ xs) h = trans (cong (f x) (foldr-cong z xs h)) (h x (foldr g z xs))

-- The operators read nothing of the state.
module Ops {cp : ℕ} (F : Floats cp) (σ₁ σ₂ : St) where
  private
    M₁ = mach F σ₁
    M₂ = mach F σ₂
    module E₁ = Meaning M₁
    module E₂ = Meaning M₂

  binOp-eq : ∀ o w x y → E₁.binOp o w x y ≡ E₂.binOp o w x y
  binOp-eq Add    w x y = refl
  binOp-eq Sub    w x y = refl
  binOp-eq Mul    w x y = refl
  binOp-eq And    w x y = refl
  binOp-eq Or     w x y = refl
  binOp-eq Xor    w x y = refl
  binOp-eq UDiv   w x y = refl
  binOp-eq UMod   w x y = refl
  binOp-eq SDiv   w x y = refl
  binOp-eq SMod   w x y = refl
  binOp-eq UMulHi w x y = refl
  binOp-eq SMulHi w x y = refl
  binOp-eq (Fp o) w x y = refl

  relOp-eq : ∀ o w x y → E₁.relOp o w x y ≡ E₂.relOp o w x y
  relOp-eq Eq       w x y = refl
  relOp-eq Ne       w x y = refl
  relOp-eq Lt       w x y = refl
  relOp-eq Gt       w x y = refl
  relOp-eq Le       w x y = refl
  relOp-eq Ge       w x y = refl
  relOp-eq ULt      w x y = refl
  relOp-eq UGt      w x y = refl
  relOp-eq ULe      w x y = refl
  relOp-eq UGe      w x y = refl
  relOp-eq (FpIs o) w x y = refl

  unOp-eq : ∀ o w x → E₁.unOp o w x ≡ E₂.unOp o w x
  unOp-eq Neg      w x = refl
  unOp-eq Inv      w x = refl
  unOp-eq Popcnt   w x = refl
  unOp-eq Ctz      w x = refl
  unOp-eq Clz      w x = refl
  unOp-eq Sat32    w x = refl
  unOp-eq (FpTo o) w x = refl

module _ {cp : ℕ} (F : Floats cp) (σ₁ σ₂ : St) (hm : SameMem σ₁ σ₂) where
  private
    M₁ = mach F σ₁
    M₂ = mach F σ₂
    module E₁ = Meaning M₁
    module E₂ = Meaning M₂

  open Ops F σ₁ σ₂ public

  load-eq : ∀ w x → E₁.load w x ≡ E₂.load w x
  load-eq w x = foldr-cong (ℤ.+ 0) (upTo (1 ⊔ (w / ℕ.suc cp)))
    (λ i s → cong (λ b → b ℤ.* ℤ.+ (2 ^ (ℕ.suc cp * i)) ℤ.+ s) (hm (mod2 64 (ℤ.+ x ℤ.+ ℤ.+ i))))

  -- The value, from the registers named and memory.
  eval-same : ∀ e → SameOn (namesE e) σ₁ σ₂ → E₁.eval e ≡ E₂.eval e
  eval-same (Const w k)   h = refl
  eval-same (RegE r)      h = cong (λ z → just (mod2 (bits (regW r)) z)) (h (regName r) (∈-here (regName r) []))
  eval-same (MemE w a)    h = trans (cong (map (λ x → mod2 (bits w) (E₁.load (bits w) x))) (eval-same a h)) (map-cong (E₂.eval a) (λ x → cong (mod2 (bits w)) (load-eq (bits w) x)))
  eval-same (Bin o a b)   h =
    trans (cong₂ (λ p q → p >>= λ x → q >>= λ y → E₁.binOp o (bits (widthOf a)) x y)
                 (eval-same a (λ n t → h n (∈-unionˡ n (namesE a) (namesE b) t)))
                 (eval-same b (λ n t → h n (∈-unionʳ n (namesE a) (namesE b) t))))
          (>>=-cong (E₂.eval a) (λ x → >>=-cong (E₂.eval b) (λ y → binOp-eq o (bits (widthOf a)) x y)))
  eval-same (Shift o a c) h =
    cong₂ (λ p q → p >>= λ x → map (E₁.shOp o (bits (widthOf a)) x) q)
          (eval-same a (λ n t → h n (∈-unionˡ n (namesE a) (namesE c) t)))
          (eval-same c (λ n t → h n (∈-unionʳ n (namesE a) (namesE c) t)))
  eval-same (Rel o a b)   h =
    trans (cong₂ (λ p q → p >>= λ x → q >>= λ y → map E₁.bool (E₁.relOp o (bits (widthOf a)) x y))
                 (eval-same a (λ n t → h n (∈-unionˡ n (namesE a) (namesE b) t)))
                 (eval-same b (λ n t → h n (∈-unionʳ n (namesE a) (namesE b) t))))
          (>>=-cong (E₂.eval a) (λ x → >>=-cong (E₂.eval b) (λ y → cong (map E₂.bool) (relOp-eq o (bits (widthOf a)) x y))))
  eval-same (Logic LAnd a b) h =
    cong₂ (λ p q → p >>= λ x → if E₁.nonzero x then map (λ y → E₁.bool (E₁.nonzero y)) q else just 0)
          (eval-same a (λ n t → h n (∈-unionˡ n (namesE a) (namesE b) t)))
          (eval-same b (λ n t → h n (∈-unionʳ n (namesE a) (namesE b) t)))
  eval-same (Logic LOr a b) h =
    cong₂ (λ p q → p >>= λ x → if E₁.nonzero x then just 1 else map (λ y → E₁.bool (E₁.nonzero y)) q)
          (eval-same a (λ n t → h n (∈-unionˡ n (namesE a) (namesE b) t)))
          (eval-same b (λ n t → h n (∈-unionʳ n (namesE a) (namesE b) t)))
  eval-same (Not a)       h = cong (map (λ x → E₁.bool (x Data.Nat.Base.≡ᵇ 0))) (eval-same a h)
  eval-same (Un o a)      h = trans (cong (λ p → p >>= E₁.unOp o (bits (widthOf a))) (eval-same a h)) (>>=-cong (E₂.eval a) (unOp-eq o (bits (widthOf a))))
  eval-same (ZExt w a)    h = eval-same a h
  eval-same (SExt w a)    h = cong (map (sext (bits (widthOf a)) (bits w))) (eval-same a h)
  eval-same (Trunc w a)   h = cong (map (trunc (bits (widthOf a)) (bits w))) (eval-same a h)
  eval-same (Sel c a b)   h =
    trans (cong (λ p → p >>= λ v → if E₁.nonzero v then E₁.eval a else E₁.eval b)
                (eval-same c (λ n t → h n (∈-unionˡ n (namesE c) _ t))))
          (>>=-cong (E₂.eval c) (λ v → cong₂ (λ p q → if E₁.nonzero v then p else q)
             (eval-same a (λ n t → h n (∈-unionʳ n (namesE c) _ (∈-unionˡ n (namesE a) (namesE b) t))))
             (eval-same b (λ n t → h n (∈-unionʳ n (namesE c) _ (∈-unionʳ n (namesE a) (namesE b) t))))))
  eval-same (Unk w s)     h = refl
