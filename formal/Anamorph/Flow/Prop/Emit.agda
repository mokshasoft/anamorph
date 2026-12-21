-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Prop, which agda2hs compiles.)
--
-- What propagation has given only grows at its front (plan 0.16, section
-- 3): every step of a block puts its statements before those given (they
-- are reversed at the end). So what is asked of all that a block gives
-- (Prop.agda's cleanOut) holds of what each step gave.
module Anamorph.Flow.Prop.Emit where

open import Haskell.Prelude hiding (Eq; _>>=_; map; Maybe; Just; Nothing; _,_; _×_; _,_,_)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import Data.List.Properties using (++-assoc)
open import Haskell.Data.Maybe using (fromMaybe)
open import Relation.Binary.PropositionalEquality using (sym; cong; trans; subst)
import Haskell.Prim.Maybe as HM

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Simplify using (Fuel; Done; More)
open import Anamorph.Flow.Prop renaming (subst to substE)
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

-- xs is what ys ends with.
Suf : List Stmt → List Stmt → Set
Suf xs ys = Σ (List Stmt) (λ zs → ys ≡ zs ++ˡ xs)

suf-refl : ∀ xs → Suf xs xs
suf-refl xs = [] , refl

suf-cons : ∀ x xs → Suf xs (x ∷ xs)
suf-cons x xs = x ∷ [] , refl

suf-trans : ∀ {xs ys zs} → Suf xs ys → Suf ys zs → Suf xs zs
suf-trans {xs} (a , refl) (b , refl) = b ++ˡ a , sym (++-assoc b a xs)

-- ---------------------------------------------------------------------------
-- The copies of flags

++-assoc-cons : ∀ (ys : List Stmt) (x : Stmt) (xs : List Stmt) → ys ++ x ∷ xs ≡ (ys ++ˡ x ∷ []) ++ˡ xs
++-assoc-cons []       x xs = refl
++-assoc-cons (y ∷ ys) x xs = cong (y ∷_) (++-assoc-cons ys x xs)

suf-app : ∀ (ys : List Stmt) (x : Stmt) (xs : List Stmt) → Suf xs (ys ++ x ∷ xs)
suf-app ys x xs = ys ++ˡ (x ∷ []) , ++-assoc-cons ys x xs

writeVar-suf : ∀ (cfg : PropCfg) (x r : Reg) (e : Expr) (st : State) → Suf (fst st) (fst (writeVar cfg x r e st))
writeVar-suf cfg x r e st = suf-app (dropped cfg (regName x) (regName r) (snd st)) (Assign x e) (fst st)

saveJ-suf : ∀ (cfg : PropCfg) (st : State) (b : Bind) → alwaysUnk (bVal b) ≡ True ⊎ alwaysUnk (bVal b) ≡ False
          → Suf (fst st) (fst (saveAt cfg st (HM.Just b)))
saveJ-suf cfg st b (inj₁ t) = subst (λ z → Suf (fst st) (fst z)) (sym (if-F (cong not t))) (suf-refl (fst st))
saveJ-suf cfg st b (inj₂ f) = subst (λ z → Suf (fst st) (fst z)) (sym (if-T (cong not f))) (writeVar-suf cfg (wasReg (bReg b)) (bReg b) (bVal b) st)

saveAt-suf : ∀ (cfg : PropCfg) (st : State) (m : HM.Maybe Bind) → Suf (fst st) (fst (saveAt cfg st m))
saveAt-suf cfg st HM.Nothing  = suf-refl (fst st)
saveAt-suf cfg st (HM.Just b) = saveJ-suf cfg st b (bool (alwaysUnk (bVal b)))

save-suf : ∀ (cfg : PropCfg) (st : State) (j : String) → Suf (fst st) (fst (save cfg st j))
save-suf cfg st j = saveAt-suf cfg st (lookupNM j (snd st))

copyDone-suf : ∀ (cfg : PropCfg) (var : Reg) (b : Bind) (st : State) → Suf (fst st) (fst (copyDone cfg var b st))
copyDone-suf cfg var b st = writeVar-suf cfg var (bReg b) (fromMaybe (RegE (bReg b)) (lookupE (bReg b) (snd st))) st

-- A fold whose steps each grow at the front.
foldl-suf : ∀ {A : Set} (g : State → A → State) → (∀ st x → Suf (fst st) (fst (g st x)))
          → ∀ (st : State) (xs : List A) → Suf (fst st) (fst (foldl g st xs))
foldl-suf g h st []       = suf-refl (fst st)
foldl-suf g h st (x ∷ xs) = suf-trans (h st x) (foldl-suf g h (g st x) xs)

mutual
  copyFlagIn-suf : ∀ (cfg : PropCfg) (f : Fuel) (busy : List String) (st : State) (k : String) → Suf (fst st) (fst (copyFlagIn cfg f busy st k))
  copyFlagIn-suf cfg Done     busy st k = save-suf cfg st k
  copyFlagIn-suf cfg (More f) busy st k = copyFound-suf cfg f busy st k (lookupNM k (snd st))

  copyFound-suf : ∀ (cfg : PropCfg) (f : Fuel) (busy : List String) (st : State) (k : String) (m : HM.Maybe Bind)
                → Suf (fst st) (fst (copyFound cfg f busy st k m))
  copyFound-suf cfg f busy st k HM.Nothing  = suf-refl (fst st)
  copyFound-suf cfg f busy st k (HM.Just b) = copyIf-suf cfg f busy st k b (bool (not (isFlagCopy k b) && not (alwaysUnk (bVal b))))

  copyIf-suf : ∀ (cfg : PropCfg) (f : Fuel) (busy : List String) (st : State) (k : String) (b : Bind)
             → (not (isFlagCopy k b) && not (alwaysUnk (bVal b))) ≡ True ⊎ (not (isFlagCopy k b) && not (alwaysUnk (bVal b))) ≡ False
             → Suf (fst st) (fst (copyFound cfg f busy st k (HM.Just b)))
  copyIf-suf cfg f busy st k b (inj₁ t) =
    subst (λ z → Suf (fst st) (fst z)) (sym (if-T t))
      (suf-trans (befores-suf cfg f busy k st (depsOf k (flagReg (bReg b)) (snd st)))
                 (copyDone-suf cfg (flagReg (bReg b)) b (foldl (before cfg f busy k) st (depsOf k (flagReg (bReg b)) (snd st)))))
  copyIf-suf cfg f busy st k b (inj₂ e) = subst (λ z → Suf (fst st) (fst z)) (sym (if-F e)) (suf-refl (fst st))

  before-suf : ∀ (cfg : PropCfg) (f : Fuel) (busy : List String) (k : String) (st : State) (j : String) → Suf (fst st) (fst (before cfg f busy k st j))
  before-suf cfg f busy k st j = beforeIf-suf cfg f busy k st j (bool (elem j busy))

  beforeIf-suf : ∀ (cfg : PropCfg) (f : Fuel) (busy : List String) (k : String) (st : State) (j : String)
               → elem j busy ≡ True ⊎ elem j busy ≡ False → Suf (fst st) (fst (before cfg f busy k st j))
  beforeIf-suf cfg f busy k st j (inj₁ t) = subst (λ z → Suf (fst st) (fst z)) (sym (if-T t)) (save-suf cfg st j)
  beforeIf-suf cfg f busy k st j (inj₂ e) = subst (λ z → Suf (fst st) (fst z)) (sym (if-F e)) (copyFlagIn-suf cfg f (k ∷ busy) st j)

  befores-suf : ∀ (cfg : PropCfg) (f : Fuel) (busy : List String) (k : String) (st : State) (js : List String)
              → Suf (fst st) (fst (foldl (before cfg f busy k) st js))
  befores-suf cfg f busy k st []       = suf-refl (fst st)
  befores-suf cfg f busy k st (j ∷ js) = suf-trans (before-suf cfg f busy k st j) (befores-suf cfg f busy k (before cfg f busy k st j) js)

copyFlag-suf : ∀ (cfg : PropCfg) (st : State) (k : String) → Suf (fst st) (fst (copyFlag cfg st k))
copyFlag-suf cfg st k = copyFlagIn-suf cfg (copyFuel (snd st)) [] st k
