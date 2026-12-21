-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Prop, which agda2hs compiles.)
--
-- Two expressions eqE says are one read the same registers, by name, and
-- memory alike (plan 0.16, section 3): what a filter of bindings looks at
-- (invalidate, noMem, survive) is the same for both. (Reg has no eta, so
-- not the same expression.)
module Anamorph.Flow.Prop.EqE where

open import Haskell.Prelude hiding (Eq; _>>=_; Maybe; Just; Nothing; _,_; _×_; _,_,_)
open import Haskell.Prim using (magic)
open import Haskell.Law.Eq.Def using (equality)
open import Haskell.Law.Eq.Instances using (iLawfulEqList; iLawfulEqChar)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (sym; cong; cong₂; trans; subst; subst₂)
import Haskell.Prim.Maybe as HM
import Data.Maybe.Base as DM
import Data.Bool.Base as DB
open import Data.Nat.Base using (ℕ)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Anamorph.IR.Eval using (Machine; module Meaning)

open import Anamorph.IR.Expr
open import Anamorph.IR.Equal
open import Anamorph.IR.Equal.Views
open import Anamorph.IR.Simplify.Typing using (&&-l; &&-r; eqW-sound)
open import Anamorph.IR.Typing using (_∶_; tConst; tReg; tMem; tBin; tShift; tRel; tLogic; tNot; tUn; tZExt; tSExt; tTrunc; tSel; tUnk)
open import Anamorph.Prim using (eqI)
open import Data.Integer.Base using (+_; -[1+_])
open import Data.Nat.Properties using (≡ᵇ⇒≡)
open import Data.Unit.Base using (tt)
open import Anamorph.Flow.Prop renaming (subst to substE)
open import Anamorph.Prim.Names.Laws using (T≢F)

-- The names an expression reads.
nm : Expr → List String
nm e = map regName (regsOf e)

map-++ : ∀ (xs ys : List Reg) → map regName (xs ++ ys) ≡ map regName xs ++ map regName ys
map-++ []       ys = refl
map-++ (x ∷ xs) ys = cong (regName x ∷_) (map-++ xs ys)

-- Read alike: the names, and memory.
Alike : Expr → Expr → Set
Alike a b = nm a ≡ nm b × hasMem a ≡ hasMem b

alike2 : ∀ (a b a′ b′ : Expr) → Alike a a′ → Alike b b′
       → map regName (regsOf a ++ regsOf b) ≡ map regName (regsOf a′ ++ regsOf b′) × (hasMem a || hasMem b) ≡ (hasMem a′ || hasMem b′)
alike2 a b a′ b′ (n₁ , m₁) (n₂ , m₂) =
  trans (map-++ (regsOf a) (regsOf b)) (trans (cong₂ _++_ n₁ n₂) (sym (map-++ (regsOf a′) (regsOf b′)))) ,
  cong₂ _||_ m₁ m₂

mutual
  eqE-alike′ : ∀ {a b} → eqE-V a b → eqE a b ≡ True → Alike a b
  eqE-alike′ (eqE-1 w a v b) p = refl , refl
  eqE-alike′ (eqE-2 r s) p = cong (_∷ []) (equality (regName r) (regName s) (&&-l (regName r == regName s) _ p)) , refl
  eqE-alike′ (eqE-3 w a v b) p = proj₁ (eqE-alike a b (&&-l (eqE a b) _ p)) , refl
  eqE-alike′ (eqE-4 o a b p′ a′ b′) q =
    alike2 a b a′ b′ (eqE-alike a a′ (&&-l (eqE a a′) _ (&&-r (eqBinOp o p′) _ q)))
                     (eqE-alike b b′ (&&-r (eqE a a′) _ (&&-r (eqBinOp o p′) _ q)))
  eqE-alike′ (eqE-5 o a b p′ a′ b′) q =
    alike2 a b a′ b′ (eqE-alike a a′ (&&-l (eqE a a′) _ (&&-r (eqShOp o p′) _ q)))
                     (eqE-alike b b′ (&&-r (eqE a a′) _ (&&-r (eqShOp o p′) _ q)))
  eqE-alike′ (eqE-6 o a b p′ a′ b′) q =
    alike2 a b a′ b′ (eqE-alike a a′ (&&-l (eqE a a′) _ (&&-r (eqRelOp o p′) _ q)))
                     (eqE-alike b b′ (&&-r (eqE a a′) _ (&&-r (eqRelOp o p′) _ q)))
  eqE-alike′ (eqE-7 o a b p′ a′ b′) q =
    alike2 a b a′ b′ (eqE-alike a a′ (&&-l (eqE a a′) _ (&&-r (eqLogOp o p′) _ q)))
                     (eqE-alike b b′ (&&-r (eqE a a′) _ (&&-r (eqLogOp o p′) _ q)))
  eqE-alike′ (eqE-8 a b) p = eqE-alike a b p
  eqE-alike′ (eqE-9 o a p′ b) q = eqE-alike a b (&&-r (eqUnOp o p′) _ q)
  eqE-alike′ (eqE-10 w a v b) p = eqE-alike a b (&&-l (eqE a b) _ p)
  eqE-alike′ (eqE-11 w a v b) p = eqE-alike a b (&&-l (eqE a b) _ p)
  eqE-alike′ (eqE-12 w a v b) p = eqE-alike a b (&&-l (eqE a b) _ p)
  eqE-alike′ (eqE-13 c a b c′ a′ b′) q =
    alike3 c a b c′ a′ b′ (eqE-alike c c′ (&&-l (eqE c c′) _ q))
                          (eqE-alike a a′ (&&-l (eqE a a′) _ (&&-r (eqE c c′) _ q)))
                          (eqE-alike b b′ (&&-r (eqE a a′) _ (&&-r (eqE c c′) _ q)))
  eqE-alike′ (eqE-14 w s v t) p = refl , refl
  eqE-alike′ (eqE-15 a b f) p = magic (T≢F p f)

  eqE-alike : ∀ a b → eqE a b ≡ True → Alike a b
  eqE-alike a b p = eqE-alike′ (eqE-v a b) p

  alike3 : ∀ (c a b c′ a′ b′ : Expr) → Alike c c′ → Alike a a′ → Alike b b′ → Alike (Sel c a b) (Sel c′ a′ b′)
  alike3 c a b c′ a′ b′ (n₀ , m₀) A B =
    trans (map-++ (regsOf c) (regsOf a ++ regsOf b))
          (trans (cong₂ _++_ n₀ (proj₁ (alike2 a b a′ b′ A B))) (sym (map-++ (regsOf c′) (regsOf a′ ++ regsOf b′)))) ,
    cong₂ _||_ m₀ (proj₂ (alike2 a b a′ b′ A B))

-- What eqMB says: a binding found, whose value reads alike.
eqMB-alike : ∀ (m : HM.Maybe Bind) (b : Bind) → eqMB m b ≡ True → Σ Bind (λ b′ → m ≡ HM.Just b′ × Alike (bVal b′) (bVal b))
eqMB-alike HM.Nothing   b ()
eqMB-alike (HM.Just b′) b t =
  b′ , refl , eqE-alike (bVal b′) (bVal b) (&&-r (eqW (regW (bReg b′)) (regW (bReg b))) _ (&&-r (regName (bReg b′) == regName (bReg b)) _ t))

-- ---------------------------------------------------------------------------
-- Two expressions eqE says are one: of one width.

eqI-ok′ : ∀ a b → eqI a b ≡ True → a ≡ b
eqI-ok′ (+ m)    (+ n)    p = cong +_ (≡ᵇ⇒≡ m n (subst DB.T (sym p) tt))
eqI-ok′ -[1+ m ] -[1+ n ] p = cong -[1+_] (≡ᵇ⇒≡ m n (subst DB.T (sym p) tt))
eqI-ok′ (+ _)    -[1+ _ ] ()

mutual
  eqE-ty′ : ∀ {a b w} → eqE-V a b → eqE a b ≡ True → b ∶ w → a ∶ w
  eqE-ty′ (eqE-1 w a v b) p (tConst lt) =
    subst₂ (λ u k → Const u k ∶ v) (sym (eqW-sound w v (&&-r (eqI a b) _ p))) (sym (eqI-ok′ a b (&&-l (eqI a b) _ p))) (tConst lt)
  eqE-ty′ (eqE-2 r s) p tReg = subst (λ u → RegE r ∶ u) (eqW-sound (regW r) (regW s) (&&-r (regName r == regName s) _ p)) tReg
  eqE-ty′ (eqE-3 w a v b) p (tMem t) =
    subst (λ u → MemE u a ∶ v) (sym (eqW-sound w v (&&-r (eqE a b) _ p))) (tMem (eqE-ty a b (&&-l (eqE a b) _ p) t))
  eqE-ty′ (eqE-4 o a b p′ a′ b′) q (tBin t u) =
    tBin (eqE-ty a a′ (&&-l (eqE a a′) _ (&&-r (eqBinOp o p′) _ q)) t) (eqE-ty b b′ (&&-r (eqE a a′) _ (&&-r (eqBinOp o p′) _ q)) u)
  eqE-ty′ (eqE-5 o a b p′ a′ b′) q (tShift t u) =
    tShift (eqE-ty a a′ (&&-l (eqE a a′) _ (&&-r (eqShOp o p′) _ q)) t) (eqE-ty b b′ (&&-r (eqE a a′) _ (&&-r (eqShOp o p′) _ q)) u)
  eqE-ty′ (eqE-6 o a b p′ a′ b′) q (tRel t u) =
    tRel (eqE-ty a a′ (&&-l (eqE a a′) _ (&&-r (eqRelOp o p′) _ q)) t) (eqE-ty b b′ (&&-r (eqE a a′) _ (&&-r (eqRelOp o p′) _ q)) u)
  eqE-ty′ (eqE-7 o a b p′ a′ b′) q (tLogic t u) =
    tLogic (eqE-ty a a′ (&&-l (eqE a a′) _ (&&-r (eqLogOp o p′) _ q)) t) (eqE-ty b b′ (&&-r (eqE a a′) _ (&&-r (eqLogOp o p′) _ q)) u)
  eqE-ty′ (eqE-8 a b) p (tNot t) = tNot (eqE-ty a b p t)
  eqE-ty′ (eqE-9 o a p′ b) q (tUn t) = tUn (eqE-ty a b (&&-r (eqUnOp o p′) _ q) t)
  eqE-ty′ (eqE-10 w a v b) p (tZExt lt t) =
    subst (λ u → ZExt u a ∶ v) (sym (eqW-sound w v (&&-r (eqE a b) _ p))) (tZExt lt (eqE-ty a b (&&-l (eqE a b) _ p) t))
  eqE-ty′ (eqE-11 w a v b) p (tSExt lt t) =
    subst (λ u → SExt u a ∶ v) (sym (eqW-sound w v (&&-r (eqE a b) _ p))) (tSExt lt (eqE-ty a b (&&-l (eqE a b) _ p) t))
  eqE-ty′ (eqE-12 w a v b) p (tTrunc lt t) =
    subst (λ u → Trunc u a ∶ v) (sym (eqW-sound w v (&&-r (eqE a b) _ p))) (tTrunc lt (eqE-ty a b (&&-l (eqE a b) _ p) t))
  eqE-ty′ (eqE-13 c a b c′ a′ b′) q (tSel tc ta tb) =
    tSel (eqE-ty c c′ (&&-l (eqE c c′) _ q) tc)
         (eqE-ty a a′ (&&-l (eqE a a′) _ (&&-r (eqE c c′) _ q)) ta)
         (eqE-ty b b′ (&&-r (eqE a a′) _ (&&-r (eqE c c′) _ q)) tb)
  eqE-ty′ (eqE-14 w s v t) p tUnk = subst (λ u → Unk u s ∶ v) (sym (eqW-sound w v (&&-r (s == t) _ p))) tUnk
  eqE-ty′ (eqE-15 a b f) p t = magic (T≢F p f)

  eqE-ty : ∀ a b {w} → eqE a b ≡ True → b ∶ w → a ∶ w
  eqE-ty a b p t = eqE-ty′ (eqE-v a b) p t

mutual
  eqE-tyr′ : ∀ {a b w} → eqE-V a b → eqE a b ≡ True → a ∶ w → b ∶ w
  eqE-tyr′ (eqE-1 w a v b) p (tConst lt) =
    subst₂ (λ u k → Const u k ∶ w) (eqW-sound w v (&&-r (eqI a b) _ p)) (eqI-ok′ a b (&&-l (eqI a b) _ p)) (tConst lt)
  eqE-tyr′ (eqE-2 r s) p tReg = subst (λ u → RegE s ∶ u) (sym (eqW-sound (regW r) (regW s) (&&-r (regName r == regName s) _ p))) tReg
  eqE-tyr′ (eqE-3 w a v b) p (tMem t) =
    subst (λ u → MemE u b ∶ w) (eqW-sound w v (&&-r (eqE a b) _ p)) (tMem (eqE-tyr a b (&&-l (eqE a b) _ p) t))
  eqE-tyr′ (eqE-4 o a b p′ a′ b′) q (tBin t u) =
    tBin (eqE-tyr a a′ (&&-l (eqE a a′) _ (&&-r (eqBinOp o p′) _ q)) t) (eqE-tyr b b′ (&&-r (eqE a a′) _ (&&-r (eqBinOp o p′) _ q)) u)
  eqE-tyr′ (eqE-5 o a b p′ a′ b′) q (tShift t u) =
    tShift (eqE-tyr a a′ (&&-l (eqE a a′) _ (&&-r (eqShOp o p′) _ q)) t) (eqE-tyr b b′ (&&-r (eqE a a′) _ (&&-r (eqShOp o p′) _ q)) u)
  eqE-tyr′ (eqE-6 o a b p′ a′ b′) q (tRel t u) =
    tRel (eqE-tyr a a′ (&&-l (eqE a a′) _ (&&-r (eqRelOp o p′) _ q)) t) (eqE-tyr b b′ (&&-r (eqE a a′) _ (&&-r (eqRelOp o p′) _ q)) u)
  eqE-tyr′ (eqE-7 o a b p′ a′ b′) q (tLogic t u) =
    tLogic (eqE-tyr a a′ (&&-l (eqE a a′) _ (&&-r (eqLogOp o p′) _ q)) t) (eqE-tyr b b′ (&&-r (eqE a a′) _ (&&-r (eqLogOp o p′) _ q)) u)
  eqE-tyr′ (eqE-8 a b) p (tNot t) = tNot (eqE-tyr a b p t)
  eqE-tyr′ (eqE-9 o a p′ b) q (tUn t) = tUn (eqE-tyr a b (&&-r (eqUnOp o p′) _ q) t)
  eqE-tyr′ (eqE-10 w a v b) p (tZExt lt t) =
    subst (λ u → ZExt u b ∶ w) (eqW-sound w v (&&-r (eqE a b) _ p)) (tZExt lt (eqE-tyr a b (&&-l (eqE a b) _ p) t))
  eqE-tyr′ (eqE-11 w a v b) p (tSExt lt t) =
    subst (λ u → SExt u b ∶ w) (eqW-sound w v (&&-r (eqE a b) _ p)) (tSExt lt (eqE-tyr a b (&&-l (eqE a b) _ p) t))
  eqE-tyr′ (eqE-12 w a v b) p (tTrunc lt t) =
    subst (λ u → Trunc u b ∶ w) (eqW-sound w v (&&-r (eqE a b) _ p)) (tTrunc lt (eqE-tyr a b (&&-l (eqE a b) _ p) t))
  eqE-tyr′ (eqE-13 c a b c′ a′ b′) q (tSel tc ta tb) =
    tSel (eqE-tyr c c′ (&&-l (eqE c c′) _ q) tc)
         (eqE-tyr a a′ (&&-l (eqE a a′) _ (&&-r (eqE c c′) _ q)) ta)
         (eqE-tyr b b′ (&&-r (eqE a a′) _ (&&-r (eqE c c′) _ q)) tb)
  eqE-tyr′ (eqE-14 w s v t) p tUnk = subst (λ u → Unk u t ∶ w) (eqW-sound w v (&&-r (s == t) _ p)) tUnk
  eqE-tyr′ (eqE-15 a b f) p t = magic (T≢F p f)

  eqE-tyr : ∀ a b {w} → eqE a b ≡ True → a ∶ w → b ∶ w
  eqE-tyr a b p t = eqE-tyr′ (eqE-v a b) p t

-- ---------------------------------------------------------------------------
-- What alwaysUnk says: no value, in any state.

module Unk (M : Machine) where
  open Meaning M

  bind-none : ∀ {A B : Set} (m : DM.Maybe A) (f : A → DM.Maybe B) → m ≡ DM.nothing → (m DM.>>= f) ≡ DM.nothing
  bind-none .DM.nothing f refl = refl

  bind-all : ∀ {A B : Set} (m : DM.Maybe A) (f : A → DM.Maybe B) → (∀ x → f x ≡ DM.nothing) → (m DM.>>= f) ≡ DM.nothing
  bind-all DM.nothing  f h = refl
  bind-all (DM.just x) f h = h x

  map-none : ∀ {A B : Set} (g : A → B) (m : DM.Maybe A) → m ≡ DM.nothing → DM.map g m ≡ DM.nothing
  map-none g .DM.nothing refl = refl

  or-cases : ∀ (a b : Bool) → (a || b) ≡ True → a ≡ True ⊎ b ≡ True
  or-cases True  b h = inj₁ refl
  or-cases False b h = inj₂ h

  sel-if : ∀ (c : DB.Bool) (x y : DM.Maybe ℕ) → x ≡ DM.nothing → y ≡ DM.nothing → (DB.if c then x else y) ≡ DM.nothing
  sel-if DB.true  x y hx hy = hx
  sel-if DB.false x y hx hy = hy

  mutual
    unk-none : ∀ e → alwaysUnk e ≡ True → eval e ≡ DM.nothing
    unk-none (Const w k)   ()
    unk-none (RegE r)      ()
    unk-none (MemE w a)    h = map-none _ (eval a) (unk-none a h)
    unk-none (Bin o a b)   h = unk-bin o a b (or-cases (alwaysUnk a) (alwaysUnk b) h)
    unk-none (Shift o a c) h = unk-sh o a c (or-cases (alwaysUnk a) (alwaysUnk c) h)
    unk-none (Rel o a b)   h = unk-rel o a b (or-cases (alwaysUnk a) (alwaysUnk b) h)
    unk-none (Logic LAnd a b) h = bind-none (eval a) _ (unk-none a h)
    unk-none (Logic LOr a b)  h = bind-none (eval a) _ (unk-none a h)
    unk-none (Not a)       h = map-none _ (eval a) (unk-none a h)
    unk-none (Un o a)      h = bind-none (eval a) _ (unk-none a h)
    unk-none (ZExt w a)    h = unk-none a h
    unk-none (SExt w a)    h = map-none _ (eval a) (unk-none a h)
    unk-none (Trunc w a)   h = map-none _ (eval a) (unk-none a h)
    unk-none (Sel c a b)   h = unk-sel c a b (or-cases (alwaysUnk c) (alwaysUnk a && alwaysUnk b) h)
    unk-none (Unk w s)     h = refl

    unk-bin : ∀ o a b → alwaysUnk a ≡ True ⊎ alwaysUnk b ≡ True → eval (Bin o a b) ≡ DM.nothing
    unk-bin o a b (inj₁ t) = bind-none (eval a) _ (unk-none a t)
    unk-bin o a b (inj₂ t) = bind-all (eval a) _ (λ x → bind-none (eval b) _ (unk-none b t))

    unk-sh : ∀ o a c → alwaysUnk a ≡ True ⊎ alwaysUnk c ≡ True → eval (Shift o a c) ≡ DM.nothing
    unk-sh o a c (inj₁ t) = bind-none (eval a) _ (unk-none a t)
    unk-sh o a c (inj₂ t) = bind-all (eval a) _ (λ x → map-none _ (eval c) (unk-none c t))

    unk-rel : ∀ o a b → alwaysUnk a ≡ True ⊎ alwaysUnk b ≡ True → eval (Rel o a b) ≡ DM.nothing
    unk-rel o a b (inj₁ t) = bind-none (eval a) _ (unk-none a t)
    unk-rel o a b (inj₂ t) = bind-all (eval a) _ (λ x → bind-none (eval b) _ (unk-none b t))

    unk-sel : ∀ c a b → alwaysUnk c ≡ True ⊎ (alwaysUnk a && alwaysUnk b) ≡ True → eval (Sel c a b) ≡ DM.nothing
    unk-sel c a b (inj₁ t) = bind-none (eval c) _ (unk-none c t)
    unk-sel c a b (inj₂ t) =
      bind-all (eval c) _ (λ v → sel-if (nonzero v) (eval a) (eval b) (unk-none a (&&-l (alwaysUnk a) _ t)) (unk-none b (&&-r (alwaysUnk a) _ t)))
