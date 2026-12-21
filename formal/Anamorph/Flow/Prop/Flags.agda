-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Prop, which agda2hs compiles.)
--
-- What propagation gives, a step at a time (plan 0.16, section 3): each
-- step puts statements before those given; run in order (reversed) in the
-- second state they keep what is given. The output's check (Prop.agda's
-- cleanOut) is a premise of every step: its statements read no virtual
-- register the function sets but through a binding, and set none.
module Anamorph.Flow.Prop.Flags where

open import Haskell.Prelude hiding (Eq; _>>=_; map; Maybe; Just; Nothing; _,_; _×_; _,_,_; _<_; reverse)
open import Haskell.Prim using (magic)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.List.Base using (reverse) renaming (_++_ to _++ˡ_)
open import Data.List.Properties using (++-assoc; reverse-++)
open import Relation.Binary.PropositionalEquality using (sym; cong; cong₂; trans; subst)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
import Haskell.Prelude as HP

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Live using (LiveCfg)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Eval
open import Anamorph.Flow.Prop renaming (subst to substE)
open import Anamorph.Flow.Prop.Subst
open import Anamorph.Flow.Prop.Rel
open import Anamorph.Flow.Prop.Copy
open import Anamorph.Flow.Prop.Emit using (Suf; copyDone-suf; before-suf; befores-suf)
open import Anamorph.Flow.Prop.Values
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Live using (lcMachine)
open import Anamorph.IR.Simplify using (Fuel; Done; More)
open import Haskell.Data.Maybe using (fromMaybe)
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws
open import Anamorph.Prim.Names.NameMaps

private variable
  A B : Set

-- ---------------------------------------------------------------------------
-- Lists

in-map : ∀ (f : A → B) (x : A) (xs : List A) → In x xs → In (f x) (HP.map f xs)
in-map f x (x ∷ xs) in-here      = in-here
in-map f x (y ∷ xs) (in-there t) = in-there (in-map f x xs t)

in-map-inv-there : ∀ (f : A → B) (y : B) (x : A) (xs : List A) → Σ A (λ z → In z xs × y ≡ f z) → Σ A (λ z → In z (x ∷ xs) × y ≡ f z)
in-map-inv-there f y x xs (z , t , e) = z , in-there t , e

in-map-inv : ∀ (f : A → B) (y : B) (xs : List A) → In y (HP.map f xs) → Σ A (λ x → In x xs × y ≡ f x)
in-map-inv f y (x ∷ xs) in-here      = x , in-here , refl
in-map-inv f y (x ∷ xs) (in-there t) = in-map-inv-there f y x xs (in-map-inv f y xs t)

in-filter-intro-if : ∀ (q : A → Bool) (p y : A) (m : List A) (b : Bool) → q y ≡ b
                   → (In p m → q p ≡ True → In p (filter q m))
                   → In p (y ∷ m) → q p ≡ True → In p (if b then y ∷ filter q m else filter q m)
in-filter-intro-if q p p m True  e ih in-here      qp = in-here
in-filter-intro-if q p p m False e ih in-here      qp = magic (T≢F qp e)
in-filter-intro-if q p y m True  e ih (in-there t) qp = in-there (ih t qp)
in-filter-intro-if q p y m False e ih (in-there t) qp = ih t qp

in-filter-intro : ∀ (q : A → Bool) (p : A) (m : List A) → In p m → q p ≡ True → In p (filter q m)
in-filter-intro q p (y ∷ m) t qp = in-filter-intro-if q p y m (q y) refl (in-filter-intro q p m) t qp

in-++ˡ : ∀ (x : A) (xs ys : List A) → In x xs → In x (xs ++ ys)
in-++ˡ x (x ∷ xs) ys in-here      = in-here
in-++ˡ x (y ∷ xs) ys (in-there t) = in-there (in-++ˡ x xs ys t)

in-++ʳ : ∀ (x : A) (zs xs : List A) → In x xs → In x (zs ++ˡ xs)
in-++ʳ x []       xs t = t
in-++ʳ x (z ∷ zs) xs t = in-there (in-++ʳ x zs xs t)

in-++ʰʳ : ∀ (x : A) (xs ys : List A) → In x ys → In x (xs ++ ys)
in-++ʰʳ x []       ys t = t
in-++ʰʳ x (z ∷ xs) ys t = in-there (in-++ʰʳ x xs ys t)

in-++-there′ : ∀ {y x : A} {xs ys : List A} → In y xs ⊎ In y ys → In y (x ∷ xs) ⊎ In y ys
in-++-there′ (inj₁ t) = inj₁ (in-there t)
in-++-there′ (inj₂ t) = inj₂ t

in-++-inv : ∀ {y : A} (xs ys : List A) → In y (xs ++ ys) → In y xs ⊎ In y ys
in-++-inv []       ys t            = inj₂ t
in-++-inv (x ∷ xs) ys in-here      = inj₁ in-here
in-++-inv (x ∷ xs) ys (in-there t) = in-++-there′ (in-++-inv xs ys t)

-- The names statements set.
setsOf : List Stmt → List String
setsOf []       = []
setsOf (s ∷ ss) = setNames s ++ setsOf ss

mutual
  in-sets-l : ∀ (n : String) (z₂ z₁ : List Stmt) → In n (setsOf z₂) → In n (setsOf (z₂ ++ˡ z₁))
  in-sets-l n (s ∷ z₂) z₁ t = in-sets-l′ n s z₂ z₁ (in-++-inv (setNames s) (setsOf z₂) t)

  in-sets-l′ : ∀ (n : String) (s : Stmt) (z₂ z₁ : List Stmt) → In n (setNames s) ⊎ In n (setsOf z₂) → In n (setsOf (s ∷ (z₂ ++ˡ z₁)))
  in-sets-l′ n s z₂ z₁ (inj₁ t) = in-++ˡ n (setNames s) _ t
  in-sets-l′ n s z₂ z₁ (inj₂ t) = in-++ʰʳ n (setNames s) _ (in-sets-l n z₂ z₁ t)

in-sets-r : ∀ (n : String) (z₂ z₁ : List Stmt) → In n (setsOf z₁) → In n (setsOf (z₂ ++ˡ z₁))
in-sets-r n []       z₁ t = t
in-sets-r n (s ∷ z₂) z₁ t = in-++ʰʳ n (setNames s) _ (in-sets-r n z₂ z₁ t)

-- Nothing in a list: it is empty.
none-nil : ∀ (xs : List A) → (∀ x → In x xs → HP.⊥) → xs ≡ []
none-nil []       h = refl
none-nil (x ∷ xs) h = magic (h x in-here)

module Flags (cfg : LiveCfg) (pc : PropCfg) (F : Floats) (RF : RegFile cfg) (Wd : World) where
  open RegFile RF
  open Rels cfg pc F RF
  open Run cfg F RF Wd
  open Copy cfg pc F RF Wd

  -- What is asked of each statement given (Prop.agda's cleanOut).
  StmtOK : List String → Stmt → Set
  StmtOK asg s = (∀ e → In e (stmtExprs s) → Clean asg e) × (∀ r → r ∈R setRegs s → pcVirtual pc (regName r) ≡ False)

  -- (or a flag's copy right after a call, which reads the flag)
  OutOK : List String → List Stmt → Set
  OutOK asg ss = ∀ s → In s ss → StmtOK asg s ⊎ isRetCopy s ≡ True

  ok-stmt : ∀ {asg} (s : Stmt) → StmtOK asg s ⊎ isRetCopy s ≡ True → (isRetCopy s ≡ True → HP.⊥) → StmtOK asg s
  ok-stmt s (inj₁ o) n = o
  ok-stmt s (inj₂ t) n = magic (n t)

  -- What a copy after a call writes: a fresh name, a flag's.
  ret-name : ∀ (x : Reg) (e : Expr) → isRetE x e ≡ True → Σ String (λ k → regName x ≡ retName k)
  ret-name x (RegE k) t = regName k , eqS (regName x) (retName (regName k)) t

  ret-fresh : ∀ (x : Reg) (e : Expr) → isRetE x e ≡ True → Fresh (regName x)
  ret-fresh x e t = proj₁ (ret-name x e t) , inj₂ (inj₂ (proj₂ (ret-name x e t)))

  out-suf : ∀ {asg xs ys} → Suf xs ys → OutOK asg ys → OutOK asg xs
  out-suf (zs , refl) O s t = O s (in-++ʳ s zs _ t)

  -- Two runs, one after the other.
  exec-++ : ∀ {σ σ′ σ″ a b e e′} → Exec σ a σ′ e → Exec σ′ b σ″ e′ → Exec σ (a ++ˡ b) σ″ (e ++ˡ e′)
  exec-++ xNil y = y
  exec-++ {σ″ = σ″} {e′ = e′} (xCons {s = s} {ss = ss} {e = e₁} {e′ = e₂} x xs) y =
    subst (Exec _ (s ∷ (ss ++ˡ _)) σ″) (sym (++-assoc e₁ e₂ e′)) (xCons x (exec-++ xs y))

  -- -------------------------------------------------------------------------
  -- A step

  record Grew (asg : List String) (σ₁ σ₂ : St) (sa sb : State) : Set where
    constructor grew
    field
      zs    : List Stmt
      shape : fst sb ≡ zs ++ˡ fst sa
      after : St
      ran   : Exec σ₂ (reverse zs) after []
      kept  : Keeps asg (snd sb) σ₁ after
      -- what it does not set, as it was
      g-frame : ∀ n → (In n (setsOf zs) → HP.⊥) → regs after n ≡ regs σ₂ n
      g-mem   : SameMem after σ₂
  open Grew public

  Step : State → State → Set
  Step sa sb = ∀ {asg σ₁ σ₂} → Keeps asg (snd sa) σ₁ σ₂ → OutOK asg (fst sb) → Grew asg σ₁ σ₂ sa sb

  step-refl : ∀ sa → Step sa sa
  step-refl sa {σ₂ = σ₂} K O = grew [] refl σ₂ xNil K (λ n f → refl) (λ a → refl)

  step-trans′ : ∀ {asg σ₁ σ₂ sa sb sc} → (g : Grew asg σ₁ σ₂ sa sb) → Grew asg σ₁ (after g) sb sc → Grew asg σ₁ σ₂ sa sc
  step-trans′ {sa = sa} (grew z₁ s₁ a₁ r₁ k₁ f₁ m₁) (grew z₂ s₂ a₂ r₂ k₂ f₂ m₂) =
    grew (z₂ ++ˡ z₁) (trans s₂ (trans (cong (z₂ ++ˡ_) s₁) (sym (++-assoc z₂ z₁ (fst sa)))))
         a₂ (subst (λ z → Exec _ z a₂ []) (sym (reverse-++ z₂ z₁)) (exec-++ r₁ r₂)) k₂
         (λ n f → trans (f₂ n (λ t → f (in-sets-l n z₂ z₁ t))) (f₁ n (λ t → f (in-sets-r n z₂ z₁ t))))
         (λ a → trans (m₂ a) (m₁ a))

  step-trans : ∀ {sa sb sc} → Suf (fst sb) (fst sc) → Step sa sb → Step sb sc → Step sa sc
  step-trans {sa} {sb} {sc} u s₁ s₂ {asg} {σ₁} {σ₂} K O =
    step-trans′ (s₁ {asg} {σ₁} {σ₂} K (out-suf {asg} u O)) (s₂ {asg} {σ₁} (kept (s₁ {asg} {σ₁} {σ₂} K (out-suf {asg} u O))) O)

  -- -------------------------------------------------------------------------
  -- A variable written: one step

  module _ (FK : FreshOK) where

    module WV (x r : Reg) (e : Expr) (sa : State) {asg : List String} {σ₁ σ₂ : St}
              (K : Keeps asg (snd sa) σ₁ σ₂) (O : OutOK asg (fst (writeVar pc x r e sa))) where

      q′ : String HT.× Bind → Bool
      q′ kv = not (HT.fst kv == regName r) && pcVirtual pc (HT.fst kv) && bindMentions (regName x) (HT.snd kv)

      fw : String HT.× Bind → Stmt
      fw kv = Assign (bReg (HT.snd kv)) (bVal (HT.snd kv))

      D : List Stmt
      D = dropped pc (regName x) (regName r) (snd sa)

      -- A binding it would drop, of a virtual register, would be written: the check refuses it.
      absurd-in : ∀ k b → Has k b (snd sa) → q′ (HT._,_ k b) ≡ True → HP.⊥
      absurd-in k b h qp =
        T≢F (HT.fst (&&-T {pcVirtual pc k} (HT.snd (&&-T {not (k == regName r)} qp))))
            (subst (λ z → pcVirtual pc z ≡ False) (b-key (r-bind K k b h))
                   (proj₂ (ok-stmt {asg} (fw (HT._,_ k b)) (O (fw (HT._,_ k b)) (in-++ˡ _ D _ (in-map fw _ _ (in-filter-intro q′ _ (snd sa) h qp))))
                             (λ t → b-nf (r-bind K k b h) (subst Fresh (b-key (r-bind K k b h)) (ret-fresh (bReg b) (bVal b) t))))
                          (bReg b) here))

      absurd-pair : ∀ (kv : String HT.× Bind) → In kv (snd sa) → q′ kv ≡ True → HP.⊥
      absurd-pair (HT._,_ k b) h qp = absurd-in k b h qp

      absurd-D′ : ∀ s → Σ (String HT.× Bind) (λ kv → In kv (filter q′ (snd sa)) × s ≡ fw kv) → HP.⊥
      absurd-D′ s (kv , t , _) = absurd-pair kv (in-filter q′ kv (snd sa) t) (in-filter-pass q′ kv (snd sa) t)

      D-nil : D ≡ []
      D-nil = none-nil D (λ s t → absurd-D′ s (in-map-inv fw s (filter q′ (snd sa)) t))

      ce : (∀ k → regName x ≡ retName k → HP.⊥) → Clean asg e
      ce nret = proj₁ (ok-stmt {asg} (Assign x e) (O (Assign x e) (in-++ʰʳ _ D _ in-here))
                    (λ t → nret (proj₁ (ret-name x e t)) (proj₂ (ret-name x e t)))) e in-here

    writeVar-grew : ∀ (x r : Reg) (e : Expr) (sa : State) {asg σ₁ σ₂} → dropped pc (regName x) (regName r) (snd sa) ≡ []
                  → VarOK FK asg σ₁ σ₂ x e (snd (writeVar pc x r e sa)) → Grew asg σ₁ σ₂ sa (writeVar pc x r e sa)
    writeVar-grew x r e sa dn V =
      grew (Assign x e ∷ []) (cong (λ z → z ++ Assign x e ∷ fst sa) dn) (VarOK.after V) (VarOK.ran V) (VarOK.kept V)
           (λ n f → VarOK.v-frame V n (λ eq → f (subst (λ z → In z (setsOf (Assign x e ∷ []))) (sym eq) in-here)))
           (VarOK.v-mem V)

    writeVar-step : ∀ (x r : Reg) (e : Expr) (sa : State) → Fresh (regName x) → regW x ≡ regW r → (Fresh (regName r) → HP.⊥)
                  → NoRet (regName r) → (∀ k → regName x ≡ retName k → HP.⊥)
                  → (∀ {asg σ₁ σ₂} → Keeps asg (snd sa) σ₁ σ₂ → ev (hyb σ₁ σ₂) e ≡ ev σ₁ (RegE r))
                  → Step sa (writeVar pc x r e sa)
    writeVar-step x r e sa fx wx nr nr′ nret hv K O =
      writeVar-grew x r e sa (WV.D-nil x r e sa K O)
        (WriteVar.ok FK K x r e fx wx (hyb-same K e (WV.ce x r e sa K O nret)) (hv K) nr nr′)

  -- -------------------------------------------------------------------------
  -- A flag's value saved, and a flag copied

  module Copies (FK : FreshOK) (FO : FloatsOK cfg F) (pm : pcMachine pc ≡ lcMachine cfg) where
    open PropValues cfg pc F RF FO pm

    sub-step : ∀ {sa sb sc : State} → sb ≡ sc → Step sa sb → Step sa sc
    sub-step refl s = s

    saveJ-step : ∀ (sa : State) (j : String) (b : Bind) → lookupNM j (snd sa) ≡ HM.Just b
               → alwaysUnk (bVal b) ≡ True ⊎ alwaysUnk (bVal b) ≡ False → Step sa (saveAt pc sa (HM.Just b))
    saveJ-step sa j b eq (inj₁ t) = sub-step (sym (if-F (cong not t))) (step-refl sa)
    saveJ-step sa j b eq (inj₂ u) K O =
      sub-step (sym (if-T (cong not u)))
        (writeVar-step FK (wasReg (bReg b)) (bReg b) (bVal b) sa (regName (bReg b) , inj₂ (inj₁ refl)) refl
           (subst (λ z → Fresh z → HP.⊥) (sym (b-key (r-look K j b eq))) (b-nf (r-look K j b eq)))
           (subst NoRet (sym (b-key (r-look K j b eq))) (b-nr (r-look K j b eq)))
           (λ k → proj₂ (subst NoRet (sym (b-key (r-look K j b eq))) (b-nr (r-look K j b eq)) k))
           (λ K′ → b-val (r-look K′ j b eq)))
        K O

    saveAt-step : ∀ (sa : State) (j : String) (m : HM.Maybe Bind) → lookupNM j (snd sa) ≡ m → Step sa (saveAt pc sa m)
    saveAt-step sa j HM.Nothing  eq = step-refl sa
    saveAt-step sa j (HM.Just b) eq = saveJ-step sa j b eq (bool (alwaysUnk (bVal b)))

    save-step : ∀ (sa : State) (j : String) → Step sa (save pc sa j)
    save-step sa j = saveAt-step sa j (lookupNM j (snd sa)) refl

    -- The copy, once the flags before it are done: what the flag is bound to now.
    copyDone-step : ∀ (b : Bind) (sa : State) → (Fresh (regName (bReg b)) → HP.⊥) → NoRet (regName (bReg b))
                  → Step sa (copyDone pc (flagReg (bReg b)) b sa)
    copyDone-step b sa nr nr′ =
      writeVar-step FK (flagReg (bReg b)) (bReg b) (fromMaybe (RegE (bReg b)) (lookupE (bReg b) (snd sa))) sa
        (regName (bReg b) , inj₁ refl) refl nr nr′ (λ k → proj₁ (nr′ k))
        (λ K → p-v (pt K (bReg b) nr))

    mutual
      copyFlagIn-step : ∀ (f : Fuel) (busy : List String) (sa : State) (k : String) → Step sa (copyFlagIn pc f busy sa k)
      copyFlagIn-step Done     busy sa k = save-step sa k
      copyFlagIn-step (More f) busy sa k = copyFound-step f busy sa k (lookupNM k (snd sa)) refl

      copyFound-step : ∀ (f : Fuel) (busy : List String) (sa : State) (k : String) (m : HM.Maybe Bind) → lookupNM k (snd sa) ≡ m
                     → Step sa (copyFound pc f busy sa k m)
      copyFound-step f busy sa k HM.Nothing  eq = step-refl sa
      copyFound-step f busy sa k (HM.Just b) eq =
        copyIf-step f busy sa k b eq (bool (not (isFlagCopy k b) && not (alwaysUnk (bVal b))))

      copyIf-step : ∀ (f : Fuel) (busy : List String) (sa : State) (k : String) (b : Bind) → lookupNM k (snd sa) ≡ HM.Just b
                  → (not (isFlagCopy k b) && not (alwaysUnk (bVal b))) ≡ True ⊎ (not (isFlagCopy k b) && not (alwaysUnk (bVal b))) ≡ False
                  → Step sa (copyFound pc f busy sa k (HM.Just b))
      copyIf-step f busy sa k b eq (inj₂ c) = sub-step (sym (if-F c)) (step-refl sa)
      copyIf-step f busy sa k b eq (inj₁ c) {asg} {σ₁} {σ₂} K O =
        sub-step (sym (if-T c))
          (copied f busy sa k b (subst (λ z → Fresh z → HP.⊥) (sym (b-key (r-look K k b eq))) (b-nf (r-look K k b eq)))
                                (subst NoRet (sym (b-key (r-look K k b eq))) (b-nr (r-look K k b eq))))
          K O

      -- The flags that read its variable first, then the copy.
      copied : ∀ (f : Fuel) (busy : List String) (sa : State) (k : String) (b : Bind) → (Fresh (regName (bReg b)) → HP.⊥)
             → NoRet (regName (bReg b)) → Step sa (copyDone pc (flagReg (bReg b)) b (foldl (before pc f busy k) sa (depsOf k (flagReg (bReg b)) (snd sa))))
      copied f busy sa k b nr nr′ =
        step-trans (copyDone-suf pc (flagReg (bReg b)) b (foldl (before pc f busy k) sa (depsOf k (flagReg (bReg b)) (snd sa))))
          (befores-step f busy k sa (depsOf k (flagReg (bReg b)) (snd sa)))
          (copyDone-step b (foldl (before pc f busy k) sa (depsOf k (flagReg (bReg b)) (snd sa))) nr nr′)

      before-step : ∀ (f : Fuel) (busy : List String) (k : String) (sa : State) (j : String) → Step sa (before pc f busy k sa j)
      before-step f busy k sa j = beforeIf-step f busy k sa j (bool (elem j busy))

      beforeIf-step : ∀ (f : Fuel) (busy : List String) (k : String) (sa : State) (j : String)
                    → elem j busy ≡ True ⊎ elem j busy ≡ False → Step sa (before pc f busy k sa j)
      beforeIf-step f busy k sa j (inj₁ t) = sub-step (sym (if-T t)) (save-step sa j)
      beforeIf-step f busy k sa j (inj₂ e) = sub-step (sym (if-F e)) (copyFlagIn-step f (k ∷ busy) sa j)

      befores-step : ∀ (f : Fuel) (busy : List String) (k : String) (sa : State) (js : List String)
                   → Step sa (foldl (before pc f busy k) sa js)
      befores-step f busy k sa []       = step-refl sa
      befores-step f busy k sa (j ∷ js) =
        step-trans (befores-suf pc f busy k (before pc f busy k sa j) js)
          (before-step f busy k sa j) (befores-step f busy k (before pc f busy k sa j) js)

    copyFlag-step : ∀ (sa : State) (k : String) → Step sa (copyFlag pc sa k)
    copyFlag-step sa k = copyFlagIn-step (copyFuel (snd sa)) [] sa k
