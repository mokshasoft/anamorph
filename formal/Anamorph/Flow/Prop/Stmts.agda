-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Prop, which agda2hs compiles.)
--
-- The other statements, propagated (plan 0.16, section 3): a store keeps
-- the bindings that read no memory, a call those of nothing it may
-- change; run in the second state, what is given holds of the first state
-- after the statement, and the calls seen are the same.
module Anamorph.Flow.Prop.Stmts where

open import Haskell.Prelude hiding (Eq; _>>=_; map; Maybe; Just; Nothing; _,_; _×_; _,_,_; _<_; reverse)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.List.Base using (reverse) renaming (_++_ to _++ˡ_)
open import Data.List.Properties using (++-assoc; reverse-++)
open import Relation.Binary.PropositionalEquality using (sym; cong; cong₂; trans; subst)
import Haskell.Prim.Maybe as HM
open import Haskell.Prim using (magic)
import Haskell.Prim.Tuple as HT
import Haskell.Prelude as HP

open import Anamorph.IR.Expr
open import Anamorph.IR.Eval
open import Anamorph.IR.Typing using (bits; _∶_)
open import Anamorph.IR.Range using (widthOf-sound)
open import Anamorph.IR.Simplify using (cnst)
open import Anamorph.Word using (mod2)
open import Anamorph.IR.Simplify.Typing using (cnst-t)
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Live using (LiveCfg; lcOverlaps; lcMachine)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Eval
open import Anamorph.Flow.Prop renaming (subst to substE)
open import Anamorph.Flow.Prop.Subst
open import Anamorph.Flow.Prop.Rel
open import Anamorph.Flow.Prop.Copy
open import Anamorph.Flow.Prop.Values
open import Anamorph.Flow.Prop.Flags
open import Anamorph.Flow.Prop.Mem
open import Anamorph.Flow.Prop.Emit using (Suf; suf-cons; suf-refl; suf-trans; foldl-suf; copyFlag-suf; writeVar-suf)
open import Anamorph.Flow.Prop.Assign
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws
open import Anamorph.Prim.Names.NameMaps

-- Lists.
in-++-there : ∀ {A : Set} {y x : A} {xs ys : List A} → In y xs ⊎ In y ys → In y (x ∷ xs) ⊎ In y ys
in-++-there (inj₁ t) = inj₁ (in-there t)
in-++-there (inj₂ t) = inj₂ t

in-++-inv : ∀ {A : Set} {y : A} (xs ys : List A) → In y (xs ++ ys) → In y xs ⊎ In y ys
in-++-inv []       ys t            = inj₂ t
in-++-inv (x ∷ xs) ys in-here      = inj₁ in-here
in-++-inv (x ∷ xs) ys (in-there t) = in-++-there (in-++-inv xs ys t)

in-cm-there : ∀ {A B : Set} {y : B} {f : A → List B} {x : A} {xs : List A} → Σ A (λ z → In z xs × In y (f z)) → Σ A (λ z → In z (x ∷ xs) × In y (f z))
in-cm-there (z , i , t) = z , in-there i , t

mutual
  in-concatMap : ∀ {A B : Set} {y : B} (f : A → List B) (xs : List A) → In y (concatMap f xs) → Σ A (λ x → In x xs × In y (f x))
  in-concatMap f (x ∷ xs) t = in-concatMap′ f x xs (in-++-inv (f x) (concatMap f xs) t)

  in-concatMap′ : ∀ {A B : Set} {y : B} (f : A → List B) (x : A) (xs : List A) → In y (f x) ⊎ In y (concatMap f xs)
                → Σ A (λ z → In z (x ∷ xs) × In y (f z))
  in-concatMap′ f x xs (inj₁ t) = x , in-here , t
  in-concatMap′ f x xs (inj₂ t) = in-cm-there (in-concatMap f xs t)

one-in : ∀ {A : Set} {y x : A} → In y (x ∷ []) → y ≡ x
one-in in-here       = refl
one-in (in-there ())

-- The pairs of a map made from a list.
in-fl-ins : ∀ {A : Set} (p : String HT.× A) (m : NameMap A) (kv : String HT.× A) (kvs : List (String HT.× A))
          → p ≡ HT._,_ (HT.fst kv) (HT.snd kv) ⊎ In p m → In p m ⊎ In p (kv ∷ kvs)
in-fl-ins p m (HT._,_ k v) kvs (inj₁ refl) = inj₂ in-here
in-fl-ins p m kv kvs (inj₂ t) = inj₁ t

in-fl-step : ∀ {A : Set} (p : String HT.× A) (m : NameMap A) (kv : String HT.× A) (kvs : List (String HT.× A))
           → In p (insertNM (HT.fst kv) (HT.snd kv) m) ⊎ In p kvs → In p m ⊎ In p (kv ∷ kvs)
in-fl-step p m kv kvs (inj₂ t) = inj₂ (in-there t)
in-fl-step p m kv kvs (inj₁ t) = in-fl-ins p m kv kvs (in-insert p (HT.fst kv) (HT.snd kv) m t)

in-fromList′ : ∀ {A : Set} (p : String HT.× A) (m : NameMap A) (kvs : List (String HT.× A))
             → In p (foldl (λ m′ kv → insertNM (HT.fst kv) (HT.snd kv) m′) m kvs) → In p m ⊎ In p kvs
in-fromList′ p m []         t = inj₁ t
in-fromList′ p m (kv ∷ kvs) t = in-fl-step p m kv kvs (in-fromList′ p (insertNM (HT.fst kv) (HT.snd kv) m) kvs t)

in-fl-done : ∀ {A : Set} {p : A} {kvs : List A} → In p [] ⊎ In p kvs → In p kvs
in-fl-done (inj₂ t) = t

in-fromList : ∀ {A : Set} (p : String HT.× A) (kvs : List (String HT.× A)) → In p (fromListNM kvs) → In p kvs
in-fromList p kvs t = in-fl-done (in-fromList′ p [] kvs t)

nothing-just : ∀ {A : Set} {x : A} → nothing ≡ just x → HP.⊥
nothing-just ()

-- A register of a list none of which a test passes.
any-F-∈R : ∀ (f : Reg → Bool) (rs : List Reg) (r : Reg) → any f rs ≡ False → r ∈R rs → f r ≡ False
any-F-∈R f (q ∷ rs) r h here      = HT.fst (||-F {f q} h)
any-F-∈R f (q ∷ rs) r h (there i) = any-F-∈R f rs r (HT.snd (||-F {f q} h)) i

module Stmts (cfg : LiveCfg) (pc : PropCfg) (F : Floats) (RF : RegFile cfg) (Wd : World)
             (FK : Copy.FreshOK cfg pc F RF Wd) (FO : FloatsOK cfg F) (pm : pcMachine pc ≡ lcMachine cfg)
             (SP : ∀ {asg env σ₁ σ₂} → Rels.Keeps cfg pc F RF asg env σ₁ σ₂ → Rels.Keeps cfg pc F RF asg (withSplits pc env) σ₁ σ₂)
             (LK : Links cfg pc) where
  open RegFile RF
  open Rels cfg pc F RF
  open Run cfg F RF Wd
  open Flags cfg pc F RF Wd
  open Copy cfg pc F RF Wd using (module WriteVar; other)
  open PropValues cfg pc F RF FO pm
  open Assign cfg pc F RF Wd FK FO pm SP LK

  -- -------------------------------------------------------------------------
  -- A store

  record Typed (e : Expr) : Set where
    constructor typed
    field
      t-w     : W
      t-ty    : e ∶ t-w
      t-input : Input e
  open Typed public

  stored : St → Expr → ℕ → ℕ → St
  stored σ e x v = st (regs σ) (storeAt (bits (widthOf e)) x v (bytes σ))

  -- The store: the bindings left read no memory.
  module StoreM {asg : List String} {st1 : State} {σ₁ σ₂ : St} {a e : Expr} {x v : ℕ}
                (K : Keeps asg (snd st1) σ₁ σ₂) (TA : Typed a) (TE : Typed e)
                (ha : ev σ₁ a ≡ just x) (he : ev σ₁ e ≡ just v)
                (O : OutOK asg (fst (storeAfter pc a e st1))) where

    a′ e′ : Expr
    a′ = substE pc (withSplits pc (snd st1)) a
    e′ = substE pc (withSplits pc (snd st1)) e

    w-eq : widthOf e′ ≡ widthOf e
    w-eq = trans (widthOf-sound (substT (SP K) e (t-input TE) (t-ty TE))) (sym (widthOf-sound (t-ty TE)))

    cl : ∀ y → In y (a′ ∷ e′ ∷ []) → Clean asg y
    cl = proj₁ (ok-stmt {asg} (Store a′ e′) (O (Store a′ e′) in-here) (λ ()))

    ha′ : evalS σ₂ a′ ≡ just x
    ha′ = trans (hyb-same K a′ (cl a′ in-here)) (substV (SP K) a (t-input TA) (t-ty TA) ha)

    he′ : evalS σ₂ e′ ≡ just v
    he′ = trans (hyb-same K e′ (cl e′ (in-there in-here))) (substV (SP K) e (t-input TE) (t-ty TE) he)

    σ₂′ : St
    σ₂′ = stored σ₂ e′ x v

    nomem-q : String HT.× Bind → Bool
    nomem-q kv = not (hasMem (bVal (HT.snd kv)))

    nomem-bind′ : ∀ k b → Has k b (noMem (snd st1)) → BindOK k b σ₁ σ₂ → BindOK k b (stored σ₁ e x v) σ₂′
    nomem-bind′ k b hb B =
      bind-ok (b-key B) (b-nf B) (b-nr B) (b-ty B)
        (trans (NoMem.eval-nomem F (hyb (stored σ₁ e x v) σ₂′) (hyb σ₁ σ₂) (λ n → refl) (bVal b)
                  (not-T (in-filter-pass nomem-q (HT._,_ k b) (snd st1) hb)))
               (b-val B))

    nomem-bind : ∀ k b → Has k b (noMem (snd st1)) → BindOK k b (stored σ₁ e x v) σ₂′
    nomem-bind k b hb = nomem-bind′ k b hb (r-bind K k b (in-filter nomem-q (HT._,_ k b) (snd st1) hb))

    sim-store : Sim asg (stored σ₁ e x v) σ₂ [] st1 (storeAfter pc a e st1)
    sim-store =
      sim (Store a′ e′ ∷ []) refl σ₂′ (xCons (xStore ha′ he′) xNil)
        (keeps (λ m → trans (storeAt-same (bytes σ₁) (bytes σ₂) (r-mem K) (bits (widthOf e)) x v m)
                            (cong (λ w → storeAt (bits w) x v (bytes σ₂) m) (sym w-eq)))
               (r-ok₁ K) (r-ok₂ K) (r-real K) (r-unas K) nomem-bind)

  -- The flags the store's bindings would lose copied, then the store.
  store-g : ∀ {asg σ₁ σ₂ a e x v} (sa : State) (TA : Typed a) (TE : Typed e) (ha : ev σ₁ a ≡ just x) (he : ev σ₁ e ≡ just v)
          → OutOK asg (fst (stepStore pc sa a e))
          → (g : Grew asg σ₁ σ₂ sa (keep pc (fst sa) (snd sa) (noMem (snd sa))))
          → Sim asg (stored σ₁ e x v) σ₂ [] sa (stepStore pc sa a e)
  store-g {asg = asg} sa TA TE ha he O g = grew-sim g (StoreM.sim-store {asg} (Grew.kept g) TA TE ha he O)

  store-sim : ∀ {asg σ₁ σ₂ a e x v} (sa : State) → Keeps asg (snd sa) σ₁ σ₂ → Typed a → Typed e
            → ev σ₁ a ≡ just x → ev σ₁ e ≡ just v
            → OutOK asg (fst (stepStore pc sa a e)) → Sim asg (stored σ₁ e x v) σ₂ [] sa (stepStore pc sa a e)
  store-sim {asg = asg} sa K TA TE ha he O =
    store-g sa TA TE ha he O (keepBut-step "" sa (noMem (snd sa)) K (out-suf {asg} (suf-cons _ _) O))

  -- -------------------------------------------------------------------------
  -- A call

  -- Two states the same on the registers that are not virtual.
  RealSame : St → St → Set
  RealSame σ σ′ = ∀ n → pcVirtual pc n ≡ False → (Fresh n → HP.⊥) → regs σ n ≡ regs σ′ n

  -- What is assumed of the world: a call changes what its convention says
  -- it may, from the registers that are not virtual and memory alone; and
  -- the modes the convention fixes hold after it.
  record CallOK : Set where
    field
      c-ok   : ∀ tv avs c σ → Ok (regs σ) → Ok (regs (call Wd tv avs c σ))
      c-keep : ∀ tv avs c rs σ n → elem n (changedOf pc c rs) ≡ False → regs (call Wd tv avs c σ) n ≡ regs σ n
      c-mem  : ∀ tv avs c σ σ′ → SameMem σ σ′ → RealSame σ σ′ → SameMem (call Wd tv avs c σ) (call Wd tv avs c σ′)
      c-dep  : ∀ tv avs c rs σ σ′ → SameMem σ σ′ → RealSame σ σ′
             → ∀ n → elem n (changedOf pc c rs) ≡ True → regs (call Wd tv avs c σ) n ≡ regs (call Wd tv avs c σ′) n
      c-reg  : ∀ n r → pcRegAt pc n ≡ HM.Just r → regName r ≡ n
      c-mnf  : ∀ n v → In (HT._,_ n v) (pcModesAtCalls pc) → Fresh n → HP.⊥
      c-mnr  : ∀ n v → In (HT._,_ n v) (pcModesAtCalls pc) → NoRet n
      c-mode : ∀ n v r tv avs c σ → In (HT._,_ n v) (pcModesAtCalls pc) → pcRegAt pc n ≡ HM.Just r
             → ev (call Wd tv avs c σ) (RegE r) ≡ ev (call Wd tv avs c σ) (cnst (regW r) v)
  open CallOK public

  -- Arguments, substituted: the same values.
  module ArgsM {asg : List String} {env : Env} {σ₁ σ₂ : St} (K : Keeps asg env σ₁ σ₂) where

    args-c : ∀ (x : Arg) (xs : List Arg) (v : ℕ) (vs : List ℕ) (avs : List ℕ)
           → evalS σ₂ (substE pc env (argVal x)) ≡ just v
           → evalAll σ₂ (HP.map argVal (HP.map (substArg pc env) xs)) ≡ just vs
           → just (v ∷ vs) ≡ just avs
           → evalAll σ₂ (HP.map argVal (HP.map (substArg pc env) (x ∷ xs))) ≡ just avs
    args-c x xs v vs avs h hs eq =
      trans (cong (λ z → z Data.Maybe.Base.>>= λ v′ → evalAll σ₂ (HP.map argVal (HP.map (substArg pc env) xs)) Data.Maybe.Base.>>= λ vs′ → just (v′ ∷ vs′)) h)
            (trans (cong (λ z → z Data.Maybe.Base.>>= λ vs′ → just (v ∷ vs′)) hs) eq)

    mutual
      args-ok : ∀ (xs : List Arg) (avs : List ℕ)
              → (∀ e → In e (HP.map argVal xs) → Typed e)
              → (∀ e → In e (HP.map argVal (HP.map (substArg pc env) xs)) → Clean asg e)
              → evalAll σ₁ (HP.map argVal xs) ≡ just avs
              → evalAll σ₂ (HP.map argVal (HP.map (substArg pc env) xs)) ≡ just avs
      args-ok []       avs ty cl h = h
      args-ok (x ∷ xs) avs ty cl h =
        args-1 x xs avs ty cl (evalS σ₁ (argVal x)) refl h

      args-1 : ∀ (x : Arg) (xs : List Arg) (avs : List ℕ)
             → (∀ e → In e (HP.map argVal (x ∷ xs)) → Typed e)
             → (∀ e → In e (HP.map argVal (HP.map (substArg pc env) (x ∷ xs))) → Clean asg e)
             → (m : Maybe ℕ) → evalS σ₁ (argVal x) ≡ m
             → (evalS σ₁ (argVal x) Data.Maybe.Base.>>= λ v → evalAll σ₁ (HP.map argVal xs) Data.Maybe.Base.>>= λ vs → just (v ∷ vs)) ≡ just avs
             → evalAll σ₂ (HP.map argVal (HP.map (substArg pc env) (x ∷ xs))) ≡ just avs
      args-1 x xs avs ty cl nothing  eq h = magic (nothing-just (trans (sym (cong (λ z → z Data.Maybe.Base.>>= λ v → evalAll σ₁ (HP.map argVal xs) Data.Maybe.Base.>>= λ vs → just (v ∷ vs)) eq)) h))
      args-1 x xs avs ty cl (just v) eq h =
        args-2 x xs v avs ty cl eq (evalAll σ₁ (HP.map argVal xs)) refl
          (trans (sym (cong (λ z → z Data.Maybe.Base.>>= λ v′ → evalAll σ₁ (HP.map argVal xs) Data.Maybe.Base.>>= λ vs → just (v′ ∷ vs)) eq)) h)

      args-2 : ∀ (x : Arg) (xs : List Arg) (v : ℕ) (avs : List ℕ)
             → (∀ e → In e (HP.map argVal (x ∷ xs)) → Typed e)
             → (∀ e → In e (HP.map argVal (HP.map (substArg pc env) (x ∷ xs))) → Clean asg e)
             → evalS σ₁ (argVal x) ≡ just v
             → (m : Maybe (List ℕ)) → evalAll σ₁ (HP.map argVal xs) ≡ m
             → (evalAll σ₁ (HP.map argVal xs) Data.Maybe.Base.>>= λ vs → just (v ∷ vs)) ≡ just avs
             → evalAll σ₂ (HP.map argVal (HP.map (substArg pc env) (x ∷ xs))) ≡ just avs
      args-2 x xs v avs ty cl hv nothing   eq h = magic (nothing-just (trans (sym (cong (λ z → z Data.Maybe.Base.>>= λ vs → just (v ∷ vs)) eq)) h))
      args-2 x xs v avs ty cl hv (just vs) eq h =
        args-c x xs v vs avs
          (trans (hyb-same K (substE pc env (argVal x)) (cl _ in-here))
                 (substV K (argVal x) (t-input (ty _ in-here)) (t-ty (ty _ in-here)) hv))
          (args-ok xs vs (λ e i → ty e (in-there i)) (λ e i → cl e (in-there i)) eq)
          (trans (sym (cong (λ z → z Data.Maybe.Base.>>= λ vs′ → just (v ∷ vs′)) eq)) h)

  module CallM (CO : CallOK) {asg : List String} {st1 : State} {σ₁ σ₂ : St}
               {t : Expr} {c : Conv} {args : List Arg} {rs : List Res} {tv : ℕ} {avs : List ℕ}
               (K : Keeps asg (snd st1) σ₁ σ₂) (TT : Typed t) (TA : ∀ e → In e (HP.map argVal args) → Typed e)
               (ht : ev σ₁ t ≡ just tv) (hs : evalAll σ₁ (HP.map argVal args) ≡ just avs)
               (O : OutOK asg (Call (substE pc (withSplits pc (snd st1)) t) c (HP.map (substArg pc (withSplits pc (snd st1))) args) rs ∷ fst st1)) where

    ch : List String
    ch = changedOf pc c rs

    envW : Env
    envW = withSplits pc (snd st1)

    t′ : Expr
    t′ = substE pc envW t

    args′ : List Arg
    args′ = HP.map (substArg pc envW) args

    σ₁′ σ₂′ : St
    σ₁′ = call Wd tv avs c σ₁
    σ₂′ = call Wd tv avs c σ₂

    cl : ∀ y → In y (t′ ∷ HP.map argVal args′) → Clean asg y
    cl = proj₁ (ok-stmt {asg} (Call t′ c args′ rs) (O (Call t′ c args′ rs) in-here) (λ ()))

    ht′ : evalS σ₂ t′ ≡ just tv
    ht′ = trans (hyb-same (SP K) t′ (cl t′ in-here)) (substV (SP K) t (t-input TT) (t-ty TT) ht)

    hs′ : evalAll σ₂ (HP.map argVal args′) ≡ just avs
    hs′ = ArgsM.args-ok (SP K) args avs TA (λ y i → cl y (in-there i)) hs

    -- Each name: changed in both alike, or in neither.
    same-or : ∀ n → (b : Bool) → elem n ch ≡ b → regs σ₁ n ≡ regs σ₂ n → regs σ₁′ n ≡ regs σ₂′ n
    same-or n True  e h = c-dep CO tv avs c rs σ₁ σ₂ (r-mem K) (r-real K) n e
    same-or n False e h = trans (c-keep CO tv avs c rs σ₁ n e) (trans h (sym (c-keep CO tv avs c rs σ₂ n e)))

    -- The hybrid, where the call changes nothing.
    hyb-keep : ∀ n → elem n ch ≡ False → pcVirtual pc n ≡ True ⊎ pcVirtual pc n ≡ False → regs (hyb σ₁′ σ₂′) n ≡ regs (hyb σ₁ σ₂) n
    hyb-keep n e (inj₁ v) = trans (if-T v) (trans (c-keep CO tv avs c rs σ₁ n e) (sym (if-T v)))
    hyb-keep n e (inj₂ v) = trans (if-F v) (trans (c-keep CO tv avs c rs σ₂ n e) (sym (if-F v)))

    surv-q : String HT.× Bind → Bool
    surv-q kv = survive ch (HT.fst kv) (HT.snd kv)

    -- A binding that survives: it, and what it reads, unchanged; no memory.
    surv-name : ∀ k b → survive ch k b ≡ True → ∀ n → Named (regsOf (bVal b)) n → regs (hyb σ₁′ σ₂′) n ≡ regs (hyb σ₁ σ₂) n
    surv-name k b s n (r , i , refl) =
      hyb-keep (regName r)
        (any-F-∈R (λ q → elem (regName q) ch) (regsOf (bVal b)) r
           (not-T (HT.snd (&&-T (HT.snd (&&-T {not (elem k ch)} s))))) i)
        (bool (pcVirtual pc (regName r)))

    surv-ok′ : ∀ k b → survive ch k b ≡ True → BindOK k b σ₁ σ₂ → BindOK k b σ₁′ σ₂′
    surv-ok′ k b s B =
      bind-ok (b-key B) (b-nf B) (b-nr B) (b-ty B)
        (trans (NoMem.eval-nomem F (hyb σ₁′ σ₂′) (st (regs (hyb σ₁′ σ₂′)) (bytes (hyb σ₁ σ₂))) (λ n → refl) (bVal b)
                  (not-T (HT.fst (&&-T (HT.snd (&&-T {not (elem k ch)} s))))))
          (trans (eval-same F (st (regs (hyb σ₁′ σ₂′)) (bytes (hyb σ₁ σ₂))) (hyb σ₁ σ₂) (λ a → refl) (bVal b)
                    (λ n i → surv-name k b s n (regs-in (bVal b) n i)))
            (trans (b-val B)
              (cong (λ z → just (mod2 (bits (regW (bReg b))) z))
                    (sym (c-keep CO tv avs c rs σ₁ (regName (bReg b))
                            (subst (λ z → elem z ch ≡ False) (sym (b-key B)) (not-T (HT.fst (&&-T s))))))))))

    surv-ok : ∀ k b → Has k b (filterWithKeyNM (survive ch) (snd st1)) → BindOK k b σ₁′ σ₂′
    surv-ok k b h = surv-ok′ k b (in-filter-pass surv-q (HT._,_ k b) (snd st1) h) (r-bind K k b (in-filter surv-q (HT._,_ k b) (snd st1) h))

    -- A mode the convention fixes.
    mode-q : String HT.× Integer → List (String HT.× Bind)
    mode-q nv = maybe [] (λ r → HT._,_ (regName r) (MkBind r (cnst (regW r) (HT.snd nv))) ∷ []) (pcRegAt pc (HT.fst nv))

    mode-one : ∀ k b n v r → In (HT._,_ n v) (pcModesAtCalls pc) → pcRegAt pc n ≡ HM.Just r
             → HT._,_ k b ≡ HT._,_ (regName r) (MkBind r (cnst (regW r) v)) → BindOK k b σ₁′ σ₂′
    mode-one .(regName r) .(MkBind r (cnst (regW r) v)) n v r i eq refl =
      bind-ok refl (λ f → c-mnf CO n v i (subst Fresh (c-reg CO n r eq) f)) (subst NoRet (sym (c-reg CO n r eq)) (c-mnr CO n v i)) (cnst-t (regW r) v)
        (sym (c-mode CO n v r tv avs c σ₁ i eq))

    mode-r : ∀ k b (nv : String HT.× Integer) → In nv (pcModesAtCalls pc) → (m : HM.Maybe Reg) → pcRegAt pc (HT.fst nv) ≡ m
           → In (HT._,_ k b) (maybe [] (λ r → HT._,_ (regName r) (MkBind r (cnst (regW r) (HT.snd nv))) ∷ []) m)
           → BindOK k b σ₁′ σ₂′
    mode-r k b nv i HM.Nothing  eq ()
    mode-r k b (HT._,_ n v) i (HM.Just r) eq t = mode-one k b n v r i eq (one-in t)

    mode-at : ∀ k b → Σ (String HT.× Integer) (λ nv → In nv (pcModesAtCalls pc) × In (HT._,_ k b) (mode-q nv)) → BindOK k b σ₁′ σ₂′
    mode-at k b (nv , i , t) = mode-r k b nv i (pcRegAt pc (HT.fst nv)) refl t

    mode-ok : ∀ k b → Has k b (modesAtCalls pc) → BindOK k b σ₁′ σ₂′
    mode-ok k b h = mode-at k b (in-concatMap mode-q (pcModesAtCalls pc) (in-fromList (HT._,_ k b) _ h))

    bind-after : ∀ k b → In (HT._,_ k b) (modesAtCalls pc) ⊎ In (HT._,_ k b) (filterWithKeyNM (survive ch) (snd st1)) → BindOK k b σ₁′ σ₂′
    bind-after k b (inj₁ h) = mode-ok k b h
    bind-after k b (inj₂ h) = surv-ok k b h

    core : State
    core = HT._,_ (Call t′ c args′ rs ∷ fst st1) (unionNM (modesAtCalls pc) (filterWithKeyNM (survive ch) (snd st1)))

    sim-call : Sim asg σ₁′ σ₂ (ECall tv avs ∷ []) st1 core
    sim-call =
      sim (Call t′ c args′ rs ∷ []) refl σ₂′ (xCons (xCall ht′ hs′) xNil)
        (keeps (c-mem CO tv avs c σ₁ σ₂ (r-mem K) (r-real K))
               (c-ok CO tv avs c σ₁ (r-ok₁ K)) (c-ok CO tv avs c σ₂ (r-ok₂ K))
               (λ n nv nf → same-or n (elem n ch) refl (r-real K n nv nf))
               (λ n nv na → same-or n (elem n ch) refl (r-unas K n nv na))
               (λ k b h → bind-after k b (in-union (HT._,_ k b) (modesAtCalls pc) (filterWithKeyNM (survive ch) (snd st1)) h)))

  -- The flags bound before the call that it may change: copied after it
  -- from the registers, where the two states agree on them.
  retStep : State → String HT.× Bind → State
  retStep sa kv = writeVar pc (retReg (bReg (HT.snd kv))) (bReg (HT.snd kv)) (RegE (bReg (HT.snd kv))) sa

  retQ : List String → String HT.× Bind → Bool
  retQ ch kv = keptFlag pc (HT.fst kv) && elem (HT.fst kv) ch

  module RetM (ch : List String) {asg : List String} {env0 : Env} {σa σb σ₁′ : St} (K0 : Keeps asg env0 σa σb) where

    -- The names the call may change: the same in both.
    Sync : St → Set
    Sync σ = ∀ n → elem n ch ≡ True → (Fresh n → HP.⊥) → regs σ₁′ n ≡ regs σ n

    hyb-at : ∀ (σc : St) (n : String) → regs σ₁′ n ≡ regs σc n → pcVirtual pc n ≡ True ⊎ pcVirtual pc n ≡ False
           → regs (hyb σ₁′ σc) n ≡ regs σc n
    hyb-at σc n eq (inj₁ v) = trans (if-T v) eq
    hyb-at σc n eq (inj₂ v) = if-F v

    ret1′ : ∀ (sa : State) (σc : St) (k : String) (b : Bind) → BindOK k b σa σb → retQ ch (HT._,_ k b) ≡ True
          → Keeps asg (snd sa) σ₁′ σc → Sync σc → OutOK asg (fst (retStep sa (HT._,_ k b)))
          → regs σ₁′ (regName (bReg b)) ≡ regs σc (regName (bReg b))
          → Σ (Grew asg σ₁′ σc sa (retStep sa (HT._,_ k b))) (λ g → Sync (Grew.after g))
    ret1′ sa σc k b B q K S O sy =
      writeVar-grew FK (retReg (bReg b)) (bReg b) (RegE (bReg b)) sa (WV.D-nil FK (retReg (bReg b)) (bReg b) (RegE (bReg b)) sa K O)
        (WriteVar.ok FK K (retReg (bReg b)) (bReg b) (RegE (bReg b)) (regName (bReg b) , inj₂ (inj₂ refl)) refl
           (cong (λ z → just (mod2 (bits (regW (bReg b))) z)) (sym (hyb-at σc (regName (bReg b)) sy (bool (pcVirtual pc (regName (bReg b)))))))
           (cong (λ z → just (mod2 (bits (regW (bReg b))) z)) (trans (hyb-at σc (regName (bReg b)) sy (bool (pcVirtual pc (regName (bReg b))))) (sym sy)))
           (subst (λ z → Fresh z → HP.⊥) (sym (b-key B)) (b-nf B))
           (subst NoRet (sym (b-key B)) (b-nr B))) ,
      (λ n e nf → trans (S n e nf) (sym (other FK (retReg (bReg b)) _ σc n (regName (bReg b) , inj₂ (inj₂ refl)) (λ eq → nf (subst Fresh (sym eq) (regName (bReg b) , inj₂ (inj₂ refl)))))))

    ret1 : ∀ (sa : State) (σc : St) (k : String) (b : Bind) → Has k b env0 → retQ ch (HT._,_ k b) ≡ True
         → Keeps asg (snd sa) σ₁′ σc → Sync σc → OutOK asg (fst (retStep sa (HT._,_ k b)))
         → Σ (Grew asg σ₁′ σc sa (retStep sa (HT._,_ k b))) (λ g → Sync (Grew.after g))
    ret1 sa σc k b h q K S O =
      ret1′ sa σc k b (r-bind K0 k b h) q K S O
        (S (regName (bReg b)) (subst (λ z → elem z ch ≡ True) (sym (b-key (r-bind K0 k b h))) (HT.snd (&&-T {keptFlag pc k} q)))
           (subst (λ z → Fresh z → HP.⊥) (sym (b-key (r-bind K0 k b h))) (b-nf (r-bind K0 k b h))))

    mutual
      retF : ∀ (sa : State) (σc : St) (kvs : List (String HT.× Bind)) → (∀ kv → In kv kvs → In kv env0 × retQ ch kv ≡ True)
           → Keeps asg (snd sa) σ₁′ σc → Sync σc → OutOK asg (fst (foldl retStep sa kvs)) → Grew asg σ₁′ σc sa (foldl retStep sa kvs)
      retF sa σc [] I K S O = grew [] refl σc xNil K
      retF sa σc (HT._,_ k b ∷ kvs) I K S O =
        retF-c sa σc k b kvs I O
          (ret1 sa σc k b (proj₁ (I _ in-here)) (proj₂ (I _ in-here)) K S
             (out-suf {asg} (foldl-suf retStep (λ s′ kv → writeVar-suf pc (retReg (bReg (HT.snd kv))) (bReg (HT.snd kv)) (RegE (bReg (HT.snd kv))) s′)
                                       (retStep sa (HT._,_ k b)) kvs) O))

      retF-c : ∀ (sa : State) (σc : St) (k : String) (b : Bind) (kvs : List (String HT.× Bind))
             → (∀ kv → In kv (HT._,_ k b ∷ kvs) → In kv env0 × retQ ch kv ≡ True)
             → OutOK asg (fst (foldl retStep (retStep sa (HT._,_ k b)) kvs))
             → Σ (Grew asg σ₁′ σc sa (retStep sa (HT._,_ k b))) (λ g → Sync (Grew.after g))
             → Grew asg σ₁′ σc sa (foldl retStep (retStep sa (HT._,_ k b)) kvs)
      retF-c sa σc k b kvs I O (g , S′) =
        step-trans′ g (retF (retStep sa (HT._,_ k b)) (Grew.after g) kvs (λ kv i → I kv (in-there i)) (Grew.kept g) S′ O)

  -- The flags the call's bindings would lose copied, then the call, then
  -- the flags it may change copied.
  call-suf : ∀ (ch : List String) (env0 : Env) (sa : State) → Suf (fst sa) (fst (retCopies pc ch env0 sa))
  call-suf ch env0 sa =
    foldl-suf retStep (λ s′ kv → writeVar-suf pc (retReg (bReg (HT.snd kv))) (bReg (HT.snd kv)) (RegE (bReg (HT.snd kv))) s′) sa
      (filter (retQ ch) (toListNM env0))

  callCore : List String → Expr → Conv → List Arg → List Res → State → State
  callCore ch t c args rs st1 =
    HT._,_ (Call (substE pc (withSplits pc (snd st1)) t) c (HP.map (substArg pc (withSplits pc (snd st1))) args) rs ∷ fst st1)
           (unionNM (modesAtCalls pc) (filterWithKeyNM (survive ch) (snd st1)))

  callAfter-suf : ∀ ch t c args rs (st1 : State) → Suf (fst st1) (fst (callAfter pc ch t c args rs st1))
  callAfter-suf ch t c args rs st1 = suf-trans (suf-cons _ (fst st1)) (call-suf ch (snd st1) (callCore ch t c args rs st1))

  call-r3 : ∀ (CO : CallOK) {asg σ₁ σ₂ st1 t c args rs tv avs} (K : Keeps asg (snd st1) σ₁ σ₂) (TT : Typed t)
          → (TA : ∀ e → In e (HP.map argVal args) → Typed e) (ht : ev σ₁ t ≡ just tv) (hs : evalAll σ₁ (HP.map argVal args) ≡ just avs)
          → (O′ : OutOK asg (Call (substE pc (withSplits pc (snd st1)) t) c (HP.map (substArg pc (withSplits pc (snd st1))) args) rs ∷ fst st1))
          → OutOK asg (fst (callAfter pc (changedOf pc c rs) t c args rs st1))
          → Sim asg (call Wd tv avs c σ₁) σ₂ (ECall tv avs ∷ []) st1 (callAfter pc (changedOf pc c rs) t c args rs st1)
  call-r3 CO {asg = asg} {σ₁ = σ₁} {σ₂ = σ₂} {st1 = st1} {c = c} {rs = rs} {tv = tv} {avs = avs} K TT TA ht hs O′ O =
    sim-grew (CallM.sim-call CO {asg} K TT TA ht hs O′)
      (RetM.retF (changedOf pc c rs) {asg} {snd st1} {σ₁′ = call Wd tv avs c σ₁} K (CallM.core CO K TT TA ht hs O′) (call Wd tv avs c σ₂)
         (filter (retQ (changedOf pc c rs)) (toListNM (snd st1)))
         (λ kv i → in-filter (retQ (changedOf pc c rs)) kv (snd st1) i , in-filter-pass (retQ (changedOf pc c rs)) kv (snd st1) i)
         (kept (CallM.sim-call CO {asg} K TT TA ht hs O′))
         (λ n e nf → c-dep CO tv avs c rs σ₁ σ₂ (r-mem K) (r-real K) n e)
         O)

  call-r : ∀ (CO : CallOK) {asg σ₁ σ₂ st1 t c args rs tv avs} (K : Keeps asg (snd st1) σ₁ σ₂) (TT : Typed t)
         → (TA : ∀ e → In e (HP.map argVal args) → Typed e) (ht : ev σ₁ t ≡ just tv) (hs : evalAll σ₁ (HP.map argVal args) ≡ just avs)
         → OutOK asg (fst (callAfter pc (changedOf pc c rs) t c args rs st1))
         → Sim asg (call Wd tv avs c σ₁) σ₂ (ECall tv avs ∷ []) st1 (callAfter pc (changedOf pc c rs) t c args rs st1)
  call-r CO {asg = asg} {st1 = st1} {t = t} {c = c} {args = args} {rs = rs} K TT TA ht hs O =
    call-r3 CO K TT TA ht hs (out-suf {asg} (call-suf (changedOf pc c rs) (snd st1) _) O) O

  call-g : ∀ (CO : CallOK) {asg σ₁ σ₂ t c args rs tv avs} (sa : State) (TT : Typed t) (TA : ∀ e → In e (HP.map argVal args) → Typed e)
         → (ht : ev σ₁ t ≡ just tv) (hs : evalAll σ₁ (HP.map argVal args) ≡ just avs)
         → OutOK asg (fst (stepCallCh pc (changedOf pc c rs) sa t c args rs))
         → (g : Grew asg σ₁ σ₂ sa (keep pc (fst sa) (snd sa) (filterWithKeyNM (survive (changedOf pc c rs)) (snd sa))))
         → Sim asg (call Wd tv avs c σ₁) σ₂ (ECall tv avs ∷ []) sa (stepCallCh pc (changedOf pc c rs) sa t c args rs)
  call-g CO {asg = asg} sa TT TA ht hs O g = grew-sim g (call-r CO {asg} (Grew.kept g) TT TA ht hs O)

  call-sim : ∀ (CO : CallOK) {asg σ₁ σ₂ t c args rs tv avs} (sa : State) → Keeps asg (snd sa) σ₁ σ₂
           → Typed t → (∀ e → In e (HP.map argVal args) → Typed e)
           → ev σ₁ t ≡ just tv → evalAll σ₁ (HP.map argVal args) ≡ just avs
           → OutOK asg (fst (stepCallCh pc (changedOf pc c rs) sa t c args rs))
           → Sim asg (call Wd tv avs c σ₁) σ₂ (ECall tv avs ∷ []) sa (stepCallCh pc (changedOf pc c rs) sa t c args rs)
  call-sim CO {asg = asg} {t = t} {c = c} {args = args} {rs = rs} sa K TT TA ht hs O =
    call-g CO sa TT TA ht hs O
      (keepBut-step "" sa (filterWithKeyNM (survive (changedOf pc c rs)) (snd sa)) K
         (out-suf {asg} (callAfter-suf (changedOf pc c rs) t c args rs (keep pc (fst sa) (snd sa) (filterWithKeyNM (survive (changedOf pc c rs)) (snd sa)))) O))

  -- -------------------------------------------------------------------------
  -- Any statement

  -- What is asked of a statement of the input.
  StmtIn : List String → Stmt → Set
  StmtIn asg (Assign r e)       = InAssign asg r e
  StmtIn asg (Store a e)        = Typed a × Typed e
  StmtIn asg (Call t c args rs) = Typed t × (∀ e → In e (HP.map argVal args) → Typed e)
  StmtIn asg _                  = HP.⊤

  -- The statement, then the rest.
  sim-trans : ∀ {asg σ₁′ σ₁″ σ₂ tr tr′ sa sb sc} → (s : Sim asg σ₁′ σ₂ tr sa sb) → Sim asg σ₁″ (after s) tr′ sb sc
            → Sim asg σ₁″ σ₂ (tr ++ˡ tr′) sa sc
  sim-trans {tr = tr} {tr′ = tr′} {sa = sa} (sim z₁ s₁ a₁ r₁ k₁) (sim z₂ s₂ a₂ r₂ k₂) =
    sim (z₂ ++ˡ z₁) (trans s₂ (trans (cong (z₂ ++ˡ_) s₁) (sym (++-assoc z₂ z₁ (fst sa)))))
        a₂ (subst (λ z → Exec _ z a₂ (tr ++ˡ tr′)) (sym (reverse-++ z₂ z₁)) (exec-++ r₁ r₂)) k₂

  keepBut-suf : ∀ (rn : String) (sa : State) (aft : Env) → Suf (fst sa) (fst (keepBut pc rn (fst sa) (snd sa) aft))
  keepBut-suf rn sa aft = foldl-suf (copyFlag pc) (copyFlag-suf pc) sa
    (HP.map fst (filter (λ kv → not (fst kv == rn) && keptFlag pc (fst kv) && not (isFlagCopy (fst kv) (snd kv))
                                 && not (eqMB (lookupNM (fst kv) aft) (snd kv)))
                        (toListNM (snd sa))))

  keepAll-suf : ∀ (sa : State) → Suf (fst sa) (fst (keepAll pc (fst sa) (snd sa)))
  keepAll-suf sa = foldl-suf (copyFlag pc) (copyFlag-suf pc) sa
    (HP.map fst (filter (λ kv → keptFlag pc (fst kv) && not (isFlagCopy (fst kv) (snd kv))) (toListNM (snd sa))))

  stepSet-suf′ : ∀ (sa : State) (r : Reg) (e : Expr) (b : Bool)
               → Suf (fst sa) (fst (if b then sa else setAfter pc r e (keepBut pc (regName r) (fst sa) (snd sa) (invalidate pc (regName r) (snd sa)))))
  stepSet-suf′ sa r e True  = suf-refl (fst sa)
  stepSet-suf′ sa r e False =
    suf-trans (keepBut-suf (regName r) sa (invalidate pc (regName r) (snd sa)))
              (setAfter-suf (keepBut pc (regName r) (fst sa) (snd sa) (invalidate pc (regName r) (snd sa))) r e)

  step-suf : ∀ (sa : State) (s : Stmt) → Suf (fst sa) (fst (step pc sa s))
  step-suf sa (Assign r e)       = stepSet-suf′ sa r e (selfSet pc r (regNamed (substE pc (withSplits pc (snd sa)) e)))
  step-suf sa (Store a e)        = suf-trans (keepBut-suf "" sa (noMem (snd sa))) (suf-cons _ _)
  step-suf sa (Call t c args rs) =
    suf-trans (keepBut-suf "" sa (filterWithKeyNM (survive (changedOf pc c rs)) (snd sa)))
              (callAfter-suf (changedOf pc c rs) t c args rs (keep pc (fst sa) (snd sa) (filterWithKeyNM (survive (changedOf pc c rs)) (snd sa))))
  step-suf sa (Todo t rd)        = suf-trans (keepAll-suf sa) (suf-cons _ _)
  step-suf sa Ret                = suf-cons _ _
  step-suf sa (Goto g)           = suf-cons _ _
  step-suf sa (IfGoto c g)       = suf-cons _ _
  step-suf sa (Switch e ts)      = suf-cons _ _
  step-suf sa (Intrinsic t)      = suf-cons _ _
  step-suf sa (Comment t)        = suf-cons _ _

  step-sim : ∀ (CO : CallOK) {asg σ₁ σ₁′ σ₂ tr} (sa : State) (s : Stmt) → Keeps asg (snd sa) σ₁ σ₂ → StmtIn asg s
           → Exec1 σ₁ s σ₁′ tr → OutOK asg (fst (step pc sa s)) → Sim asg σ₁′ σ₂ tr sa (step pc sa s)
  step-sim CO sa .(Assign _ _) K A (xAssign h) O = assign-sim sa K A h O
  step-sim CO sa .(Store _ _) K (TA , TE) (xStore ha he) O = store-sim sa K TA TE ha he O
  step-sim CO sa .(Call _ _ _ _) K (TT , TA) (xCall ht hs) O = call-sim CO sa K TT TA ht hs O
  step-sim CO {σ₂ = σ₂} sa .(Comment _) K _ xComment O = sim (Comment _ ∷ []) refl σ₂ (xCons xComment xNil) K
  step-sim CO {σ₂ = σ₂} sa .(Intrinsic _) K _ xIntrinsic O = sim (Intrinsic _ ∷ []) refl σ₂ (xCons xIntrinsic xNil) K

  mutual
    steps-sim : ∀ (CO : CallOK) {asg σ₁ σ₁′ σ₂ tr} (sa : State) (ss : List Stmt) → Keeps asg (snd sa) σ₁ σ₂
              → (∀ s → In s ss → StmtIn asg s) → Exec σ₁ ss σ₁′ tr → OutOK asg (fst (foldl (step pc) sa ss))
              → Sim asg σ₁′ σ₂ tr sa (foldl (step pc) sa ss)
    steps-sim CO {σ₂ = σ₂} sa [] K I xNil O = sim [] refl σ₂ xNil K
    steps-sim CO {asg = asg} sa (s ∷ ss) K I (xCons x xs) O =
      steps-c CO sa s ss I xs O
        (step-sim CO sa s K (I s in-here) x (out-suf {asg} (foldl-suf (step pc) step-suf (step pc sa s) ss) O))

    steps-c : ∀ (CO : CallOK) {asg σ₁′ σ₁″ σ₂ tr tr′} (sa : State) (s : Stmt) (ss : List Stmt)
            → (∀ s′ → In s′ (s ∷ ss) → StmtIn asg s′) → Exec σ₁′ ss σ₁″ tr′ → OutOK asg (fst (foldl (step pc) (step pc sa s) ss))
            → Sim asg σ₁′ σ₂ tr sa (step pc sa s) → Sim asg σ₁″ σ₂ (tr ++ˡ tr′) sa (foldl (step pc) (step pc sa s) ss)
    steps-c CO sa s ss I xs O S1 = sim-trans S1 (steps-sim CO (step pc sa s) ss (kept S1) (λ s′ i → I s′ (in-there i)) xs O)
