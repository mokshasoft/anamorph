-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Prop, which agda2hs compiles.)
--
-- What propagation gives, a step at a time: each
-- step puts statements before those given; run in order (reversed) in the
-- second state they keep what is given. The output's check (Prop.agda's
-- cleanOut) is a premise of every step: its statements read no virtual
-- register the function sets but through a binding, and set none.
module Anamorph.Flow.Prop.Flags where

open import Data.Nat.Base using (ℕ)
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
open import Anamorph.Flow.Target using (lcMachine; LiveCfg)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Ends using (SameMem)
open import Anamorph.Flow.Sem.Eval
open import Anamorph.Flow.Prop renaming (subst to substE)
open import Anamorph.Flow.Prop.Subst
open import Anamorph.Flow.Prop.Rel
open import Anamorph.Flow.Prop.Copy
open import Anamorph.Flow.Prop.Emit using (Suf; copyDone-suf; before-suf; befores-suf)
open import Anamorph.Flow.Prop.Values
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Fuel using (Done; Fuel; More)
open import Haskell.Data.Maybe using (fromMaybe)
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws
open import Anamorph.Prim.Names.Member using (In; in-here; in-there)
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

-- A lookup that finds what a filter keeps finds it in the filter.
mutual
  lookup-filter-in : ∀ {B : Set} (q : String HT.× B → Bool) (k : String) (m : NameMap B) (b : B)
                   → lookupNM k m ≡ HM.Just b → q (HT._,_ k b) ≡ True → lookupNM k (filter q m) ≡ HM.Just b
  lookup-filter-in q k (HT._,_ j w ∷ m) b h t = lf-if q k j w m b (k == j) refl (q (HT._,_ j w)) refl h t

  lf-if : ∀ {B : Set} (q : String HT.× B → Bool) (k j : String) (w : B) (m : NameMap B) (b : B)
        → (c : Bool) → (k == j) ≡ c → (d : Bool) → q (HT._,_ j w) ≡ d
        → (if c then HM.Just w else lookupNM k m) ≡ HM.Just b → q (HT._,_ k b) ≡ True
        → lookupNM k (if d then HT._,_ j w ∷ filter q m else filter q m) ≡ HM.Just b
  lf-if q k j w m b True  c True  d h t = trans (if-T c) h
  lf-if q k j w m b True  c False d refl t =
    magic (T≢F (subst (λ z → q (HT._,_ z w) ≡ True) (eqS k j c) t) d)
  lf-if q k j w m b False c True  d h t = trans (if-F c) (lookup-filter-in q k m b h t)
  lf-if q k j w m b False c False d h t = lookup-filter-in q k m b h t

-- What a lookup in a filter finds: what it finds in the whole, or the whole
-- has a pair for the name the filter drops.
mutual
  lookup-filter-back : ∀ {B : Set} (q : String HT.× B → Bool) (k : String) (m : NameMap B) (b : B)
                     → lookupNM k (filter q m) ≡ HM.Just b
                     → lookupNM k m ≡ HM.Just b ⊎ Σ B (λ b′ → Has k b′ m × q (HT._,_ k b′) ≡ False)
  lookup-filter-back q k (HT._,_ j w ∷ m) b h = lfb-if q k j w m b (k == j) refl (q (HT._,_ j w)) refl h

  lfb-if : ∀ {B : Set} (q : String HT.× B → Bool) (k j : String) (w : B) (m : NameMap B) (b : B)
         → (c : Bool) → (k == j) ≡ c → (d : Bool) → q (HT._,_ j w) ≡ d
         → lookupNM k (if d then HT._,_ j w ∷ filter q m else filter q m) ≡ HM.Just b
         → (if c then HM.Just w else lookupNM k m) ≡ HM.Just b ⊎ Σ B (λ b′ → Has k b′ (HT._,_ j w ∷ m) × q (HT._,_ k b′) ≡ False)
  lfb-if q k j w m b True  c True  d h = inj₁ (trans (sym (if-T c)) h)
  lfb-if q k j w m b True  c False d h =
    inj₂ (w , subst (λ z → Has k w (HT._,_ z w ∷ m)) (eqS k j c) in-here , subst (λ z → q (HT._,_ z w) ≡ False) (sym (eqS k j c)) d)
  lfb-if q k j w m b False c True  d h = lfb-there q k j w m b c (lookup-filter-back q k m b (trans (sym (if-F c)) h))
  lfb-if q k j w m b False c False d h = lfb-there q k j w m b c (lookup-filter-back q k m b h)

  lfb-there : ∀ {B : Set} (q : String HT.× B → Bool) (k j : String) (w : B) (m : NameMap B) (b : B) → (k == j) ≡ False
            → lookupNM k m ≡ HM.Just b ⊎ Σ B (λ b′ → Has k b′ m × q (HT._,_ k b′) ≡ False)
            → (if False then HM.Just w else lookupNM k m) ≡ HM.Just b ⊎ Σ B (λ b′ → Has k b′ (HT._,_ j w ∷ m) × q (HT._,_ k b′) ≡ False)
  lfb-there q k j w m b c (inj₁ h)             = inj₁ h
  lfb-there q k j w m b c (inj₂ (b′ , h , f)) = inj₂ (b′ , in-there h , f)

-- A name a filter's whole has not, the filter has not.
mutual
  lookup-filter-none : ∀ {B : Set} (q : String HT.× B → Bool) (k : String) (m : NameMap B)
                     → lookupNM k m ≡ HM.Nothing → lookupNM k (filter q m) ≡ HM.Nothing
  lookup-filter-none q k []                n = refl
  lookup-filter-none q k (HT._,_ j w ∷ m) n = lfn-if q k j w m (k == j) refl (q (HT._,_ j w)) n

  lfn-if : ∀ {B : Set} (q : String HT.× B → Bool) (k j : String) (w : B) (m : NameMap B) (c : Bool) → (k == j) ≡ c → (d : Bool)
         → (if c then HM.Just w else lookupNM k m) ≡ HM.Nothing → lookupNM k (if d then HT._,_ j w ∷ filter q m else filter q m) ≡ HM.Nothing
  lfn-if q k j w m True  c d    ()
  lfn-if q k j w m False c True  n = trans (if-F c) (lookup-filter-none q k m n)
  lfn-if q k j w m False c False n = lookup-filter-none q k m n

-- A binding to a flag's copy: a register of that name.
copy-shape′ : ∀ (k : String) (m : HM.Maybe Reg) → isFlagCopyM k m ≡ True → Σ Reg (λ v → m ≡ HM.Just v × regName v ≡ flagVar k)
copy-shape′ k HM.Nothing  ()
copy-shape′ k (HM.Just v) t = v , refl , eqS (regName v) (flagVar k) t

named-reg : ∀ (e : Expr) (v : Reg) → regNamed e ≡ HM.Just v → e ≡ RegE v
named-reg (RegE q) v refl = refl

-- It reads no other name.
copy-mentions′ : ∀ (x : String) (v : Reg) → (regName v ≡ x → HP.⊥) → (c : Bool) → (x == regName v) ≡ c → (c || False) ≡ False
copy-mentions′ x v ne True  c = magic (ne (sym (eqS x (regName v) c)))
copy-mentions′ x v ne False c = refl

copy-ment : ∀ (x k : String) (b : Bind) → Σ Reg (λ v → regNamed (bVal b) ≡ HM.Just v × regName v ≡ flagVar k) → (flagVar k ≡ x → HP.⊥)
          → bindMentions x b ≡ False
copy-ment x k b (v , eq , nm) ne =
  trans (cong (mentions x) (named-reg (bVal b) v eq))
        (copy-mentions′ x v (λ e → ne (trans (sym nm) e)) (x == regName v) refl)

copy-mentions : ∀ (x k : String) (b : Bind) → isFlagCopy k b ≡ True → (flagVar k ≡ x → HP.⊥) → bindMentions x b ≡ False
copy-mentions x k b t ne =
  copy-ment x k b (copy-shape′ k (regNamed (bVal b)) t) ne

-- Nothing in a list: it is empty.
none-nil : ∀ (xs : List A) → (∀ x → In x xs → HP.⊥) → xs ≡ []
none-nil []       h = refl
none-nil (x ∷ xs) h = magic (h x in-here)

module Flags (cfg : LiveCfg) (pc : PropCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd : World) where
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

  -- A binding to a name propagation makes.
  FreshRef : Bind → Set
  FreshRef b = Σ Reg (λ x → bVal b ≡ RegE x × Fresh (regName x))

  -- A flag bound to its copy.
  IsCopyAt : String → Env → Set
  IsCopyAt k env = Σ Bind (λ b → lookupNM k env ≡ HM.Just b × isFlagCopy k b ≡ True)

  record Grew′ (P : String → Set) (asg : List String) (σ₁ σ₂ : St) (sa sb : State) : Set where
    constructor grew
    field
      zs    : List Stmt
      shape : fst sb ≡ zs ++ˡ fst sa
      after : St
      ran   : Exec σ₂ (reverse zs) after []
      kept  : Keeps′ P asg (snd sb) σ₁ after
      -- what it does not set, as it was
      g-frame : ∀ n → (In n (setsOf zs) → HP.⊥) → regs after n ≡ regs σ₂ n
      g-mem   : SameMem after σ₂
      -- of the virtual registers: a binding it makes reads a name it makes;
      -- it binds none not bound, and unbinds none; a flag bound to its copy stays
      g-look  : ∀ k b → pcVirtual pc k ≡ True → lookupNM k (snd sb) ≡ HM.Just b → lookupNM k (snd sa) ≡ HM.Just b ⊎ FreshRef b
      g-new   : ∀ k → pcVirtual pc k ≡ True → lookupNM k (snd sa) ≡ HM.Nothing → lookupNM k (snd sb) ≡ HM.Nothing
      g-keep  : ∀ k b → pcVirtual pc k ≡ True → lookupNM k (snd sa) ≡ HM.Just b → Σ Bind (λ b′ → lookupNM k (snd sb) ≡ HM.Just b′)
      g-copy  : ∀ k → keptFlag pc k ≡ True → IsCopyAt k (snd sa) → IsCopyAt k (snd sb)
  open Grew′ public

  Grew : List String → St → St → State → State → Set
  Grew = Grew′ NoP

  Step : State → State → Set
  Step sa sb = ∀ {asg σ₁ σ₂} → Keeps asg (snd sa) σ₁ σ₂ → OutOK asg (fst sb) → Grew asg σ₁ σ₂ sa sb

  step-refl : ∀ sa → Step sa sa
  step-refl sa {σ₂ = σ₂} K O = grew [] refl σ₂ xNil K (λ n f → refl) (λ a → refl) (λ k b v h → inj₁ h) (λ k v n → n) (λ k b v h → b , h) (λ k kf c → c)

  Looks : Env → Env → Set
  Looks e₁ e₂ = ∀ k b → pcVirtual pc k ≡ True → lookupNM k e₂ ≡ HM.Just b → lookupNM k e₁ ≡ HM.Just b ⊎ FreshRef b

  look-c : ∀ {e₁ e₂ : Env} → Looks e₁ e₂ → ∀ k b → pcVirtual pc k ≡ True → lookupNM k e₂ ≡ HM.Just b ⊎ FreshRef b → lookupNM k e₁ ≡ HM.Just b ⊎ FreshRef b
  look-c f₁ k b v (inj₁ h) = f₁ k b v h
  look-c f₁ k b v (inj₂ r) = inj₂ r

  look-trans : ∀ {e₁ e₂ e₃ : Env} → Looks e₁ e₂ → Looks e₂ e₃ → Looks e₁ e₃
  look-trans {e₁} {e₂} {e₃} f₁ f₂ k b v h = look-c {e₁} {e₂} f₁ k b v (f₂ k b v h)

  keep-c : ∀ {e₂ e₃ : Env} → (∀ k b → pcVirtual pc k ≡ True → lookupNM k e₂ ≡ HM.Just b → Σ Bind (λ b′ → lookupNM k e₃ ≡ HM.Just b′))
         → ∀ k → pcVirtual pc k ≡ True → Σ Bind (λ b′ → lookupNM k e₂ ≡ HM.Just b′) → Σ Bind (λ b′ → lookupNM k e₃ ≡ HM.Just b′)
  keep-c f k v (b , h) = f k b v h


  step-trans′ : ∀ {P Q asg σ₁ σ₂ sa sb sc} → (g : Grew′ Q asg σ₁ σ₂ sa sb) → Grew′ P asg σ₁ (after g) sb sc → Grew′ P asg σ₁ σ₂ sa sc
  step-trans′ {sa = sa} {sb} {sc} (grew z₁ s₁ a₁ r₁ k₁ f₁ m₁ o₁ n₁ e₁ c₁) (grew z₂ s₂ a₂ r₂ k₂ f₂ m₂ o₂ n₂ e₂ c₂) =
    grew (z₂ ++ˡ z₁) (trans s₂ (trans (cong (z₂ ++ˡ_) s₁) (sym (++-assoc z₂ z₁ (fst sa)))))
         a₂ (subst (λ z → Exec _ z a₂ []) (sym (reverse-++ z₂ z₁)) (exec-++ r₁ r₂)) k₂
         (λ n f → trans (f₂ n (λ t → f (in-sets-l n z₂ z₁ t))) (f₁ n (λ t → f (in-sets-r n z₂ z₁ t))))
         (λ a → trans (m₂ a) (m₁ a)) (look-trans {snd sa} {snd sb} {snd sc} o₁ o₂) (λ k v n → n₂ k v (n₁ k v n))
         (λ k b v h → keep-c {snd sb} {snd sc} e₂ k v (e₁ k b v h)) (λ k kf c → c₂ k kf (c₁ k kf c))

  step-trans : ∀ {sa sb sc} → Suf (fst sb) (fst sc) → Step sa sb → Step sb sc → Step sa sc
  step-trans {sa} {sb} {sc} u s₁ s₂ {asg} {σ₁} {σ₂} K O =
    step-trans′ (s₁ {asg} {σ₁} {σ₂} K (out-suf {asg} u O)) (s₂ {asg} {σ₁} (kept (s₁ {asg} {σ₁} {σ₂} K (out-suf {asg} u O))) O)

  -- -------------------------------------------------------------------------
  -- A variable written: one step

  module _ (FK : FreshOK) where

    module WV (x r : Reg) (e : Expr) (sa : State) {P : String → Set} {asg : List String} {σ₁ σ₂ : St}
              (K : Keeps′ P asg (snd sa) σ₁ σ₂) (O : OutOK asg (fst (writeVar pc x r e sa))) where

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

      -- So no binding of a virtual register but r's reads x.
      bool-F′ : ∀ (k : String) → (k ≡ regName r → HP.⊥) → (k == regName r) ≡ True ⊎ (k == regName r) ≡ False → (k == regName r) ≡ False
      bool-F′ k ne (inj₁ t) = magic (ne (eqS k (regName r) t))
      bool-F′ k ne (inj₂ f) = f

      bool-F : ∀ (k : String) → (k ≡ regName r → HP.⊥) → (k == regName r) ≡ False
      bool-F k ne = bool-F′ k ne (bool (k == regName r))

      dn-c : ∀ k b → Has k b (snd sa) → pcVirtual pc k ≡ True → (k ≡ regName r → HP.⊥) → (c : Bool)
           → bindMentions (regName x) b ≡ c → bindMentions (regName x) b ≡ False
      dn-c k b h v ne False m = m
      dn-c k b h v ne True  m =
        magic (absurd-in k b h (&&-I (not-I (bool-F k ne)) (&&-I v m)))

      dn : ∀ k b → Has k b (snd sa) → pcVirtual pc k ≡ True → (k ≡ regName r → HP.⊥) → bindMentions (regName x) b ≡ False
      dn k b h v ne = dn-c k b h v ne (bindMentions (regName x) b) refl

      ce : (∀ k → regName x ≡ retName k → HP.⊥) → Clean asg e
      ce nret = proj₁ (ok-stmt {asg} (Assign x e) (O (Assign x e) (in-++ʰʳ _ D _ in-here))
                    (λ t → nret (proj₁ (ret-name x e t)) (proj₂ (ret-name x e t)))) e in-here

    -- What the write binds: r to x; of the rest, the virtual ones as they were.
    DN : Env → Reg → Reg → Set
    DN env x r = ∀ k b → Has k b env → pcVirtual pc k ≡ True → (k ≡ regName r → HP.⊥) → bindMentions (regName x) b ≡ False

    look-back : ∀ (x r : Reg) (env : Env) (k : String) (b : Bind) → DN env x r → pcVirtual pc k ≡ True → (k == regName r) ≡ False
              → lookupNM k env ≡ HM.Just b ⊎ Σ Bind (λ b′ → Has k b′ env × not (bindMentions (regName x) b′) ≡ False)
              → lookupNM k env ≡ HM.Just b
    look-back x r env k b dn v c (inj₁ h)             = h
    look-back x r env k b dn v c (inj₂ (b′ , h , f)) = magic (T≢F (not-F f) (dn k b′ h v (ne-F k (regName r) c)))

    look-w : ∀ (x r : Reg) (env : Env) (k : String) (b : Bind) → Fresh (regName x) → DN env x r → pcVirtual pc k ≡ True
           → (c : Bool) → (k == regName r) ≡ c → (if c then HM.Just (MkBind r (RegE x)) else lookupNM k (fenv FK x env)) ≡ HM.Just b
           → lookupNM k env ≡ HM.Just b ⊎ FreshRef b
    look-w x r env k b fx dn v True  c refl = inj₂ (x , refl , fx)
    look-w x r env k b fx dn v False c h    =
      inj₁ (look-back x r env k b dn v c (lookup-filter-back (λ kv → not (bindMentions (regName x) (HT.snd kv))) k env b h))

    new-w : ∀ (x r : Reg) (env : Env) (k : String) → pcVirtual pc k ≡ True → (pcVirtual pc (regName r) ≡ True → lookupNM (regName r) env ≡ HM.Nothing → HP.⊥)
          → lookupNM k env ≡ HM.Nothing → (c : Bool) → (k == regName r) ≡ c
          → (if c then HM.Just (MkBind r (RegE x)) else lookupNM k (fenv FK x env)) ≡ HM.Nothing
    new-w x r env k v rk n True  c = magic (rk (subst (λ z → pcVirtual pc z ≡ True) (eqS k (regName r) c) v)
                                               (subst (λ z → lookupNM z env ≡ HM.Nothing) (eqS k (regName r) c) n))
    new-w x r env k v rk n False c = lookup-filter-none (λ kv → not (bindMentions (regName x) (HT.snd kv))) k env n

    keep-w : ∀ (x r : Reg) (env : Env) (k : String) (b : Bind) → DN env x r → pcVirtual pc k ≡ True → lookupNM k env ≡ HM.Just b
           → (c : Bool) → (k == regName r) ≡ c
           → Σ Bind (λ b′ → (if c then HM.Just (MkBind r (RegE x)) else lookupNM k (fenv FK x env)) ≡ HM.Just b′)
    keep-w x r env k b dn v h True  c = MkBind r (RegE x) , refl
    keep-w x r env k b dn v h False c =
      b , lookup-filter-in (λ kv → not (bindMentions (regName x) (HT.snd kv))) k env b h
            (not-I (dn k b (lookup-has k env b h) v (ne-F k (regName r) c)))

    ins-eq : ∀ (x r : Reg) (env : Env) (k : String) → lookupNM k (bind r (RegE x) (fenv FK x env))
           ≡ (if k == regName r then HM.Just (MkBind r (RegE x)) else lookupNM k (fenv FK x env))
    ins-eq x r env k = lookup-insert k (regName r) (MkBind r (RegE x)) (fenv FK x env)

    -- A flag bound to its copy stays: r only to its own, the others not reading x.
    copy-w : ∀ (x r : Reg) (env : Env) (k : String) (b : Bind) → keptFlag pc k ≡ True
           → (∀ j → keptFlag pc j ≡ True → flagVar j ≡ regName x → j ≡ regName r)
           → (keptFlag pc (regName r) ≡ True → IsCopyAt (regName r) env → regName x ≡ flagVar (regName r))
           → lookupNM k env ≡ HM.Just b → isFlagCopy k b ≡ True → (c : Bool) → (k == regName r) ≡ c
           → IsCopyAt k (bind r (RegE x) (fenv FK x env))
    copy-w x r env k b kf xk cp eq t True c =
      MkBind r (RegE x) , trans (lookup-insert k (regName r) (MkBind r (RegE x)) (fenv FK x env)) (if-T c) ,
      subst (λ z → (regName x == flagVar z) ≡ True) (sym (eqS k (regName r) c))
            (trans (cong (λ z → regName x == z) (sym (cp (subst (λ z → keptFlag pc z ≡ True) (eqS k (regName r) c) kf)
                                                           (b , subst (λ z → lookupNM z env ≡ HM.Just b) (eqS k (regName r) c) eq ,
                                                                subst (λ z → isFlagCopy z b ≡ True) (eqS k (regName r) c) t))))
                   (eqS-refl (regName x)))
    copy-w x r env k b kf xk cp eq t False c =
      b , trans (lookup-insert k (regName r) (MkBind r (RegE x)) (fenv FK x env))
                (trans (if-F c) (lookup-filter-in (λ kv → not (bindMentions (regName x) (HT.snd kv))) k env b eq
                                   (not-I (copy-mentions (regName x) k b t (λ e → ne-F k (regName r) c (xk k kf e)))))) ,
      t

    copy-w′ : ∀ (x r : Reg) (env : Env) (k : String) → keptFlag pc k ≡ True
            → (∀ j → keptFlag pc j ≡ True → flagVar j ≡ regName x → j ≡ regName r)
            → (keptFlag pc (regName r) ≡ True → IsCopyAt (regName r) env → regName x ≡ flagVar (regName r))
            → IsCopyAt k env → IsCopyAt k (bind r (RegE x) (fenv FK x env))
    copy-w′ x r env k kf xk cp (b , eq , t) = copy-w x r env k b kf xk cp eq t (k == regName r) refl

    keep-c′ : ∀ {m : HM.Maybe Bind} {l : HM.Maybe Bind} → Σ Bind (λ b′ → m ≡ HM.Just b′) → l ≡ m → Σ Bind (λ b′ → l ≡ HM.Just b′)
    keep-c′ (b′ , h) eq = b′ , trans eq h

    writeVar-grew : ∀ {P} (x r : Reg) (e : Expr) (sa : State) {asg σ₁ σ₂} → dropped pc (regName x) (regName r) (snd sa) ≡ []
                  → Fresh (regName x) → (∀ j → keptFlag pc j ≡ True → flagVar j ≡ regName x → j ≡ regName r)
                  → (keptFlag pc (regName r) ≡ True → IsCopyAt (regName r) (snd sa) → regName x ≡ flagVar (regName r))
                  → DN (snd sa) x r → (pcVirtual pc (regName r) ≡ True → lookupNM (regName r) (snd sa) ≡ HM.Nothing → HP.⊥)
                  → VarOK FK P asg σ₁ σ₂ x e (snd (writeVar pc x r e sa)) → Grew′ P asg σ₁ σ₂ sa (writeVar pc x r e sa)
    writeVar-grew x r e sa dl fx xk cp dn rk V =
      grew (Assign x e ∷ []) (cong (λ z → z ++ Assign x e ∷ fst sa) dl) (VarOK.after V) (VarOK.ran V) (VarOK.kept V)
           (λ n f → VarOK.v-frame V n (λ eq → f (subst (λ z → In z (setsOf (Assign x e ∷ []))) (sym eq) in-here)))
           (VarOK.v-mem V)
           (λ k b v h → look-w x r (snd sa) k b fx dn v (k == regName r) refl (trans (sym (ins-eq x r (snd sa) k)) h))
           (λ k v n → trans (ins-eq x r (snd sa) k) (new-w x r (snd sa) k v rk n (k == regName r) refl))
           (λ k b v h → keep-c′ (keep-w x r (snd sa) k b dn v h (k == regName r) refl) (ins-eq x r (snd sa) k))
           (λ k kf c → copy-w′ x r (snd sa) k kf xk cp c)

    writeVar-step : ∀ (x r : Reg) (e : Expr) (sa : State) → Fresh (regName x) → regW x ≡ regW r → (Fresh (regName r) → HP.⊥)
                  → NoRet (regName r) → (∀ k → regName x ≡ retName k → HP.⊥)
                  → (∀ {asg σ₁ σ₂} → Keeps asg (snd sa) σ₁ σ₂ → ev (hyb σ₁ σ₂) e ≡ ev σ₁ (RegE r))
                  → (∀ {asg σ₁ σ₂} → Keeps asg (snd sa) σ₁ σ₂ → FlagW (regName r) r)
                  → (∀ j → keptFlag pc j ≡ True → flagVar j ≡ regName x → j ≡ regName r)
                  → (∀ {asg σ₁ σ₂} → Keeps asg (snd sa) σ₁ σ₂ → keptFlag pc (regName r) ≡ True → IsCopyAt (regName r) (snd sa)
                     → regName x ≡ flagVar (regName r))
                  → (∀ {asg σ₁ σ₂} → Keeps asg (snd sa) σ₁ σ₂ → pcVirtual pc (regName r) ≡ True → lookupNM (regName r) (snd sa) ≡ HM.Nothing → HP.⊥)
                  → (∀ {asg σ₁ σ₂} → Keeps asg (snd sa) σ₁ σ₂ → Fits x × Fits r)
                  → Step sa (writeVar pc x r e sa)
    writeVar-step x r e sa fx wx nr nr′ nret hv rw xk cp rk ft K O =
      writeVar-grew x r e sa (WV.D-nil x r e sa K O) fx xk (cp K) (WV.dn x r e sa K O) (rk K)
        (WriteVar.ok FK K x r e fx wx (hyb-same K e (WV.ce x r e sa K O nret)) (hv K) nr nr′
           (var-in (rw K) xk (WV.dn x r e sa K O)) (proj₁ (ft K)) (proj₂ (ft K)))

  -- -------------------------------------------------------------------------
  -- A flag's value saved, and a flag copied

  module Copies (FK : FreshOK) (FO : FloatsOK cfg F) (pm : pcMachine pc ≡ lcMachine cfg) where
    open PropValues cfg pc F RF FO pm

    sub-step : ∀ {sa sb sc : State} → sb ≡ sc → Step sa sb → Step sa sc
    sub-step refl s = s

    nothing-just′ : ∀ {b : Bind} → HM.Nothing ≡ HM.Just b → HP.⊥
    nothing-just′ ()

    -- A flag bound to its copy is not saved.
    not-copy : ∀ (sa : State) (j : String) (b : Bind) → lookupNM j (snd sa) ≡ HM.Just b → saves b ≡ True
             → regName (bReg b) ≡ j → IsCopyAt (regName (bReg b)) (snd sa) → HP.⊥
    not-copy sa j b eq t k (b′ , eq′ , t′) =
      T≢F (subst (λ z → isFlagCopy (regName (bReg b)) z ≡ True) (just-inj (trans (sym eq′) (trans (cong (λ z → lookupNM z (snd sa)) k) eq))) t′)
          (not-T (HT.snd (&&-T {not (alwaysUnk (bVal b))} t)))

    saveJ-step : ∀ (sa : State) (j : String) (b : Bind) → lookupNM j (snd sa) ≡ HM.Just b
               → saves b ≡ True ⊎ saves b ≡ False → Step sa (saveAt pc sa (HM.Just b))
    saveJ-step sa j b eq (inj₂ f) = sub-step (sym (if-F f)) (step-refl sa)
    saveJ-step sa j b eq (inj₁ u) K O =
      sub-step (sym (if-T u))
        (writeVar-step FK (wasReg (bReg b)) (bReg b) (bVal b) sa (regName (bReg b) , inj₂ (inj₁ refl)) refl
           (subst (λ z → Fresh z → HP.⊥) (sym (b-key (r-look K j b eq))) (b-nf (r-look K j b eq)))
           (subst NoRet (sym (b-key (r-look K j b eq))) (b-nr (r-look K j b eq)))
           (λ k → proj₂ (subst NoRet (sym (b-key (r-look K j b eq))) (b-nr (r-look K j b eq)) k))
           (λ K′ → b-val (r-look K′ j b eq))
           (λ K′ → subst (λ z → FlagW z (bReg b)) (sym (b-key (r-look K′ j b eq))) (b-w (r-look K′ j b eq)))
           (λ k kf e → magic (flag-was FK k (regName (bReg b)) kf e))
           (λ K′ kf c → magic (not-copy sa j b eq u (b-key (r-look K′ j b eq)) c))
           (λ K′ v n → nothing-just′ (trans (sym n) (trans (cong (λ z → lookupNM z (snd sa)) (b-key (r-look K′ j b eq))) eq)))
           (λ K′ → proj₁ (fresh-fit FK (bReg b) (b-fit (r-look K′ j b eq))
                                       (subst (λ z → Fresh z → HP.⊥) (sym (b-key (r-look K′ j b eq))) (b-nf (r-look K′ j b eq)))) ,
                    b-fit (r-look K′ j b eq)))
        K O

    saveAt-step : ∀ (sa : State) (j : String) (m : HM.Maybe Bind) → lookupNM j (snd sa) ≡ m → Step sa (saveAt pc sa m)
    saveAt-step sa j HM.Nothing  eq = step-refl sa
    saveAt-step sa j (HM.Just b) eq = saveJ-step sa j b eq (bool (saves b))

    save-step : ∀ (sa : State) (j : String) → Step sa (save pc sa j)
    save-step sa j = saveAt-step sa j (lookupNM j (snd sa)) refl

    -- The copy, once the flags before it are done: what the flag is bound to now.
    copyDone-step : ∀ (b : Bind) (sa : State) → (Fresh (regName (bReg b)) → HP.⊥) → NoRet (regName (bReg b))
                  → FlagW (regName (bReg b)) (bReg b)
                  → (pcVirtual pc (regName (bReg b)) ≡ True → lookupNM (regName (bReg b)) (snd sa) ≡ HM.Nothing → HP.⊥)
                  → Fits (bReg b)
                  → Step sa (copyDone pc (flagReg (bReg b)) b sa)
    copyDone-step b sa nr nr′ rw bd fb =
      writeVar-step FK (flagReg (bReg b)) (bReg b) (fromMaybe (RegE (bReg b)) (lookupE (bReg b) (snd sa))) sa
        (regName (bReg b) , inj₁ refl) refl nr nr′ (λ k → proj₁ (nr′ k))
        (λ K → p-v (pt K (bReg b) nr)) (λ K → rw)
        (λ k kf e → flag-inj FK k (regName (bReg b)) kf e) (λ K kf c → refl) (λ K → bd)
        (λ K → proj₁ (proj₂ (fresh-fit FK (bReg b) fb nr)) , fb)

    -- Still bound after the flags before it.
    bound-after : ∀ {asg σ₁ σ₂} {sa sb : State} (g : Grew asg σ₁ σ₂ sa sb) (n : String) (b : Bind) → lookupNM n (snd sa) ≡ HM.Just b
                → pcVirtual pc n ≡ True → lookupNM n (snd sb) ≡ HM.Nothing → HP.⊥
    bound-after g n b eq v m = nothing-just′ (trans (sym m) (proj₂ (g-keep g n b v eq)))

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
                                (subst NoRet (sym (b-key (r-look K k b eq))) (b-nr (r-look K k b eq)))
                                (subst (λ z → FlagW z (bReg b)) (sym (b-key (r-look K k b eq))) (b-w (r-look K k b eq)))
                                (trans (cong (λ z → lookupNM z (snd sa)) (b-key (r-look K k b eq))) eq) (b-fit (r-look K k b eq)))
          K O

      -- The flags that read its variable first, then the copy.
      copied : ∀ (f : Fuel) (busy : List String) (sa : State) (k : String) (b : Bind) → (Fresh (regName (bReg b)) → HP.⊥)
             → NoRet (regName (bReg b)) → FlagW (regName (bReg b)) (bReg b) → lookupNM (regName (bReg b)) (snd sa) ≡ HM.Just b → Fits (bReg b)
             → Step sa (copyDone pc (flagReg (bReg b)) b (foldl (before pc f busy k) sa (depsOf k (flagReg (bReg b)) (snd sa))))
      copied f busy sa k b nr nr′ rw eqk fb {asg} K O =
        copied-c b sa (foldl (before pc f busy k) sa (depsOf k (flagReg (bReg b)) (snd sa))) nr nr′ rw eqk fb
          (befores-step f busy k sa (depsOf k (flagReg (bReg b)) (snd sa)) K
             (out-suf {asg} (copyDone-suf pc (flagReg (bReg b)) b (foldl (before pc f busy k) sa (depsOf k (flagReg (bReg b)) (snd sa)))) O))
          O

      copied-c : ∀ (b : Bind) (sa sb : State) → (Fresh (regName (bReg b)) → HP.⊥) → NoRet (regName (bReg b)) → FlagW (regName (bReg b)) (bReg b)
               → lookupNM (regName (bReg b)) (snd sa) ≡ HM.Just b → Fits (bReg b) → ∀ {asg σ₁ σ₂} → (g : Grew asg σ₁ σ₂ sa sb)
               → OutOK asg (fst (copyDone pc (flagReg (bReg b)) b sb)) → Grew asg σ₁ σ₂ sa (copyDone pc (flagReg (bReg b)) b sb)
      copied-c b sa sb nr nr′ rw eqk fb g O =
        step-trans′ g (copyDone-step b sb nr nr′ rw (bound-after g (regName (bReg b)) b eqk) fb (kept g) O)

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
