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
open import Data.List.Properties using (++-assoc; reverse-++; ++-identityʳ; unfold-reverse)
open import Relation.Binary.PropositionalEquality using (sym; cong; cong₂; trans; subst; subst₂)
import Haskell.Prim.Maybe as HM
open import Haskell.Prim using (magic)
import Haskell.Prim.Tuple as HT
import Haskell.Prelude as HP
import Anamorph.Prim.Names.Maps as MP

open import Anamorph.IR.Expr
open import Anamorph.IR.Eval
open import Anamorph.IR.Typing using (bits; _∶_)
open import Anamorph.IR.Range using (widthOf-sound)
open import Anamorph.IR.Simplify using (cnst)
open import Anamorph.Word using (mod2)
open import Anamorph.IR.Simplify.Typing using (cnst-t)
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Live using (LiveCfg; lcOverlaps; lcMachine; lcSigs)
import Anamorph.Flow.FixCall as FX
open import Anamorph.Flow.Sem.Params using (callRegs-in; ParamOf)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Eval
open import Anamorph.Flow.Prop renaming (subst to substE)
open import Anamorph.Flow.Prop.Subst
open import Anamorph.Flow.Prop.Rel
open import Anamorph.Flow.Prop.Copy
open import Anamorph.Flow.Prop.EqE using (Alike; nm)
open import Anamorph.Flow.Prop.Keep
open import Anamorph.Flow.Prop.Values
open import Anamorph.Flow.Prop.Flags
open import Anamorph.Flow.Prop.Mem
open import Anamorph.Flow.Prop.Emit using (Suf; suf-cons; suf-refl; suf-trans; foldl-suf; copyFlag-suf; writeVar-suf)
open import Anamorph.Flow.Prop.Assign
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws
open import Anamorph.Prim.Names.NameMaps

-- Lists.
in-cm-there : ∀ {A B : Set} {y : B} {f : A → List B} {x : A} {xs : List A} → Σ A (λ z → In z xs × In y (f z)) → Σ A (λ z → In z (x ∷ xs) × In y (f z))
in-cm-there (z , i , t) = z , in-there i , t

mutual
  in-concatMap : ∀ {A B : Set} {y : B} (f : A → List B) (xs : List A) → In y (concatMap f xs) → Σ A (λ x → In x xs × In y (f x))
  in-concatMap f (x ∷ xs) t = in-concatMap′ f x xs (in-++-inv (f x) (concatMap f xs) t)

  in-concatMap′ : ∀ {A B : Set} {y : B} (f : A → List B) (x : A) (xs : List A) → In y (f x) ⊎ In y (concatMap f xs)
                → Σ A (λ z → In z (x ∷ xs) × In y (f z))
  in-concatMap′ f x xs (inj₁ t) = x , in-here , t
  in-concatMap′ f x xs (inj₂ t) = in-cm-there (in-concatMap f xs t)

-- The two lists' memberships (Names.Maps, Names.NameMaps) one another.
mp→nm : ∀ {A : Set} {x : A} {xs : List A} → MP.In x xs → In x xs
mp→nm MP.in-here      = in-here
mp→nm (MP.in-there i) = in-there (mp→nm i)

nm→mp : ∀ {A : Set} {x : A} {xs : List A} → In x xs → MP.In x xs
nm→mp in-here      = MP.in-here
nm→mp (in-there i) = MP.in-there (nm→mp i)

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

mutual
  in-filterL : ∀ {A : Set} {x : A} (p : A → Bool) (xs : List A) → In x (filter p xs) → In x xs
  in-filterL p (y ∷ xs) t = in-filterL-if p y xs (p y) refl t

  in-filterL-if : ∀ {A : Set} {x : A} (p : A → Bool) (y : A) (xs : List A) (b : Bool) → p y ≡ b
                → In x (if b then y ∷ filter p xs else filter p xs) → In x (y ∷ xs)
  in-filterL-if p y xs True  e in-here      = in-here
  in-filterL-if p y xs True  e (in-there t) = in-there (in-filterL p xs t)
  in-filterL-if p y xs False e t            = in-there (in-filterL p xs t)

in-elem : ∀ (k : String) (xs : List String) → In k xs → elem k xs ≡ True
in-elem k (y ∷ xs) in-here      = ||-l (elem k xs) (eqS-refl k)
in-elem k (y ∷ xs) (in-there t) = ||-r (k == y) (in-elem k xs t)

mutual
  in-nubName : ∀ {r : Reg} (seen : List String) (rs : List Reg) → In r (nubName seen rs) → In r rs
  in-nubName seen (q ∷ rs) t = in-nub-if seen q rs (elem (regName q) seen) refl t

  in-nub-if : ∀ {r : Reg} (seen : List String) (q : Reg) (rs : List Reg) (b : Bool) → elem (regName q) seen ≡ b
            → In r (if b then nubName seen rs else q ∷ nubName (regName q ∷ seen) rs) → In r (q ∷ rs)
  in-nub-if seen q rs True  e t            = in-there (in-nubName seen rs t)
  in-nub-if seen q rs False e in-here      = in-here
  in-nub-if seen q rs False e (in-there t) = in-there (in-nubName (regName q ∷ seen) rs t)

nothing-just : ∀ {A : Set} {x : A} → nothing ≡ just x → HP.⊥
nothing-just ()

mutual
  elem-in : ∀ (k : String) (xs : List String) → elem k xs ≡ True → In k xs
  elem-in k (y ∷ xs) h = elem-in′ k y xs (||-T {k == y} h)

  elem-in′ : ∀ (k y : String) (xs : List String) → (k == y) ≡ True ⊎ elem k xs ≡ True → In k (y ∷ xs)
  elem-in′ k y xs (inj₁ e) = subst (λ z → In z (y ∷ xs)) (sym (eqS k y e)) in-here
  elem-in′ k y xs (inj₂ t) = in-there (elem-in k xs t)

in-cm-intro : ∀ {A B : Set} {y : B} (f : A → List B) (x : A) (xs : List A) → In x xs → In y (f x) → In y (concatMap f xs)
in-cm-intro f x (z ∷ xs) in-here      t = in-++ˡ _ (f z) (concatMap f xs) t
in-cm-intro f x (z ∷ xs) (in-there i) t = in-++ʰʳ _ (f z) (concatMap f xs) (in-cm-intro f x xs i t)

-- A register of a list: seen, or of the same name as one nubName keeps.
Cov : List String → Reg → List Reg → Set
Cov seen r l = elem (regName r) seen ≡ True ⊎ Σ Reg (λ q → In q l × regName q ≡ regName r)

cov-seen : ∀ (seen : List String) (q r : Reg) (l : List Reg) → (regName r == regName q) ≡ True ⊎ elem (regName r) seen ≡ True → Cov seen r (q ∷ l)
cov-seen seen q r l (inj₁ e) = inj₂ (q , in-here , sym (eqS (regName r) (regName q) e))
cov-seen seen q r l (inj₂ h) = inj₁ h

cov-there : ∀ (seen : List String) (q r : Reg) (l : List Reg) → Cov (regName q ∷ seen) r l → Cov seen r (q ∷ l)
cov-there seen q r l (inj₁ h)           = cov-seen seen q r l (||-T {regName r == regName q} h)
cov-there seen q r l (inj₂ (q′ , t , e)) = inj₂ (q′ , in-there t , e)


mutual
  nub-cover : ∀ (seen : List String) (rs : List Reg) (r : Reg) → In r rs → Cov seen r (nubName seen rs)
  nub-cover seen (q ∷ rs) r i = nub-c seen q rs r i (elem (regName q) seen) refl

  nub-c : ∀ (seen : List String) (q : Reg) (rs : List Reg) (r : Reg) → In r (q ∷ rs) → (b : Bool) → elem (regName q) seen ≡ b
        → Cov seen r (if b then nubName seen rs else q ∷ nubName (regName q ∷ seen) rs)
  nub-c seen q rs .q in-here      True  e = inj₁ e
  nub-c seen q rs r  (in-there t) True  e = nub-cover seen rs r t
  nub-c seen q rs .q in-here      False e = inj₂ (q , in-here , refl)
  nub-c seen q rs r  (in-there t) False e = cov-there seen q r (nubName (regName q ∷ seen) rs) (nub-cover (regName q ∷ seen) rs r t)

-- Of a list, what a filter keeps passes.
mutual
  in-filterP : ∀ {A : Set} {x : A} (p : A → Bool) (xs : List A) → In x (filter p xs) → p x ≡ True
  in-filterP p (y ∷ xs) t = in-filterP-if p y xs (p y) refl t

  in-filterP-if : ∀ {A : Set} {x : A} (p : A → Bool) (y : A) (xs : List A) (b : Bool) → p y ≡ b
                → In x (if b then y ∷ filter p xs else filter p xs) → p x ≡ True
  in-filterP-if p y xs True  e in-here      = e
  in-filterP-if p y xs True  e (in-there t) = in-filterP p xs t
  in-filterP-if p y xs False e t            = in-filterP p xs t

hjust-inj : ∀ {A : Set} {x y : A} → HM.Just x ≡ HM.Just y → x ≡ y
hjust-inj refl = refl

maybe-none : ∀ (m : HM.Maybe Bind) (y : HM.Maybe Bind) → maybe y HM.Just m ≡ HM.Nothing → y ≡ HM.Nothing
maybe-none HM.Nothing  y h = h
maybe-none (HM.Just b) y ()

union-none : ∀ (k : String) (l r : Env) → lookupNM k (unionNM l r) ≡ HM.Nothing → lookupNM k r ≡ HM.Nothing
union-none k l r n = maybe-none (lookupNM k l) (lookupNM k r) (trans (sym (lookup-union k l r)) n)

-- A binding to a name nothing changes survives a call that does not change its key.
surv-F : ∀ (a c : Bool) → a ≡ False → c ≡ False → (not a && (not False && not (c || False))) ≡ True
surv-F False False refl refl = refl

nojust : ∀ {b : Bind} → HM.Nothing ≡ HM.Just b → HP.⊥
nojust ()

-- A register of a list none of which a test passes.
any-F-∈R : ∀ (f : Reg → Bool) (rs : List Reg) (r : Reg) → any f rs ≡ False → r ∈R rs → f r ≡ False
any-F-∈R f (q ∷ rs) r h here      = HT.fst (||-F {f q} h)
any-F-∈R f (q ∷ rs) r h (there i) = any-F-∈R f rs r (HT.snd (||-F {f q} h)) i

-- Substitution keeps where each argument goes.
argRegs-subst : ∀ pc env (args : List Arg) → HP.map argReg (HP.map (substArg pc env) args) ≡ HP.map argReg args
argRegs-subst pc env []       = refl
argRegs-subst pc env (a ∷ as) = cong (argReg a ∷_) (argRegs-subst pc env as)

module Stmts (cfg : LiveCfg) (pc : PropCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd Wd′ : World)
             (FK : Copy.FreshOK cfg pc F RF Wd′) (FO : FloatsOK cfg F) (pm : pcMachine pc ≡ lcMachine cfg)
             (SP : ∀ {asg env σ₁ σ₂} → Rels.Keeps cfg pc F RF asg env σ₁ σ₂ → Rels.Keeps cfg pc F RF asg (withSplits pc env) σ₁ σ₂)
             (LK : Links cfg pc) where
  open RegFile RF
  open Rels cfg pc F RF
  open Run cfg F RF Wd
  module O = Run cfg F RF Wd′
  open Flags cfg pc F RF Wd′
  open Copy cfg pc F RF Wd′ using (module WriteVar; reg-fit; fresh-fit; other; VarOK; kept-virtual; var-in; kept-name; flag-ret)
  open PropValues cfg pc F RF FO pm
  open Assign cfg pc F RF Wd′ FK FO pm SP LK
  open Keep cfg pc F RF Wd′ FK FO pm

  -- A kept flag: not the name keep passes.
  kept-ne : ∀ {k : String} → keptFlag pc k ≡ True → k ≡ "" → HP.⊥
  kept-ne {k} kf e = T≢F (subst (λ z → keptFlag pc z ≡ True) e kf) (kept-name FK)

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
  stored σ e x v = st (regs σ) (storeAt cp (bits (widthOf e)) x v (bytes σ))

  -- The store: the bindings left read no memory.
  module StoreM {asg : List String} {st0 st1 : State} {σ₁ σ₂ : St} {a e : Expr} {x v : ℕ}
                (K : Keeps asg (snd st1) σ₁ σ₂) (TA : Typed a) (TE : Typed e)
                (ha : ev σ₁ a ≡ just x) (he : ev σ₁ e ≡ just v)
                (O : OutOK asg (fst (storeAfter pc a e st1)))
                (KBs : KB "" (snd st0) (λ kv → not (hasMem (bVal (HT.snd kv)))) st1) where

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
      bind-ok (b-key B) (b-nf B) (b-nr B) (b-ty B) (b-w B)
        (trans (NoMem.eval-nomem F (hyb (stored σ₁ e x v) σ₂′) (hyb σ₁ σ₂) (λ n → refl) (bVal b)
                  (not-T (in-filter-pass nomem-q (HT._,_ k b) (snd st1) hb)))
               (b-val B)) (b-fit B)

    nomem-bind : ∀ k b → Has k b (noMem (snd st1)) → BindOK k b (stored σ₁ e x v) σ₂′
    nomem-bind k b hb = nomem-bind′ k b hb (r-bind K k b (in-filter nomem-q (HT._,_ k b) (snd st1) hb))

    -- A flag the store unbinds: none; one it did not, as before.
    nomem-fr : ∀ k b → FreshRef b ⊎ nomem-q (HT._,_ k b) ≡ True → nomem-q (HT._,_ k b) ≡ True
    nomem-fr k b (inj₂ t)             = t
    nomem-fr k b (inj₁ (y , eq , fy)) = cong (λ z → not (hasMem z)) eq

    flag-st : ∀ k q → keptFlag pc k ≡ True → pcRegAt pc k ≡ HM.Just q → (m : HM.Maybe Bind) → lookupNM k (snd st1) ≡ m
            → lookupNM k (noMem (snd st1)) ≡ HM.Nothing → InVar (stored σ₁ e x v) σ₂′ k q ⊎ NoP k
    flag-st k q kf pq HM.Nothing  eq n = r-flag K k q kf pq eq
    flag-st k q kf pq (HM.Just b) eq n =
      magic (T≢F (nomem-fr k b (KBs k b kf (kept-ne kf) eq)) (lookup-filter-out nomem-q k (snd st1) b eq n))

    sim-store : Sim asg (stored σ₁ e x v) σ₂ [] st1 (storeAfter pc a e st1)
    sim-store =
      sim (Store a′ e′ ∷ []) refl σ₂′ (xCons (xStore ha′ he′) xNil)
        (keeps (λ m → trans (storeAt-same cp (bytes σ₁) (bytes σ₂) (r-mem K) (bits (widthOf e)) x v m)
                            (cong (λ w → storeAt cp (bits w) x v (bytes σ₂) m) (sym w-eq)))
               (r-ok₁ K) (r-ok₂ K) (r-real K) (r-unas K) nomem-bind
               (λ k q kf pq n → flag-st k q kf pq (lookupNM k (snd st1)) refl n))

  -- The flags the store's bindings would lose copied, then the store.
  store-g : ∀ {asg σ₁ σ₂ a e x v} (sa : State) (TA : Typed a) (TE : Typed e) (ha : ev σ₁ a ≡ just x) (he : ev σ₁ e ≡ just v)
          → OutOK asg (fst (stepStore pc sa a e))
          → Σ (Grew asg σ₁ σ₂ sa (keep pc (fst sa) (snd sa) (noMem (snd sa))))
              (λ _ → KB "" (snd sa) (λ kv → not (hasMem (bVal (HT.snd kv)))) (keep pc (fst sa) (snd sa) (noMem (snd sa))))
          → Sim asg (stored σ₁ e x v) σ₂ [] sa (stepStore pc sa a e)
  store-g {asg = asg} sa TA TE ha he O (g , kb) = grew-sim g (StoreM.sim-store {asg} {st0 = sa} (Grew′.kept g) TA TE ha he O kb)

  store-sim : ∀ {asg σ₁ σ₂ a e x v} (sa : State) → Keeps asg (snd sa) σ₁ σ₂ → Typed a → Typed e
            → ev σ₁ a ≡ just x → ev σ₁ e ≡ just v
            → OutOK asg (fst (stepStore pc sa a e)) → Sim asg (stored σ₁ e x v) σ₂ [] sa (stepStore pc sa a e)
  store-sim {asg = asg} sa K TA TE ha he O =
    store-g sa TA TE ha he O (keepBut-kb "" sa (λ kv → not (hasMem (bVal (HT.snd kv)))) (λ k b b′ al t → trans (cong not (sym (proj₂ al))) t) K (out-suf {asg} (suf-cons _ _) O))

  -- -------------------------------------------------------------------------
  -- A call

  -- Two states the same on the registers that are not virtual.
  RealSame : St → St → Set
  RealSame σ σ′ = ∀ n → pcVirtual pc n ≡ False → (Fresh n → HP.⊥) → regs σ n ≡ regs σ′ n

  -- What a call done from σ₁ in the input's world gives, done from σ₂ in
  -- the output's: memory the same, and the same in each name it may change.
  record Gives (c : Conv) (rs : List Res) (σ₁′ σ₂′ : St) : Set where
    constructor gives
    field
      g-mem : SameMem σ₁′ σ₂′
      g-dep : ∀ n → elem n (changedOf pc c rs) ≡ True → regs σ₁′ n ≡ regs σ₂′ n
  open Gives public

  -- What is assumed of the worlds: a call changes what its convention says
  -- it may, in each world; from the registers that are not virtual and
  -- memory alone, done in the input's world it is done in the output's,
  -- seen alike (and a cut inside it is too); and the modes the convention
  -- fixes hold after it.
  -- A call's results: what each overlaps is no virtual register and no
  -- name propagation makes (the program's names; frame's results, got_8).
  ResOK : List Res → Set
  ResOK rs = ∀ r → In r rs → ∀ n → elem n (pcOverlaps pc (regName (resVar r))) ≡ True → (pcVirtual pc n ≡ False) × (Fresh n → HP.⊥)

  -- A call's arguments' registers: no name propagation makes.
  ArgsNF : List Reg → Set
  ArgsNF gs = ∀ r → In r gs → Fresh (regName r) → HP.⊥

  -- A call's results, set after it (Flow.Sem's afterCall): each register
  -- one it may change, and no variable over a register the convention
  -- fixes at calls (it fixes them once the call is done).
  record ResAfter (c : Conv) (rs : List Res) : Set where
    field
      ra-ch    : ∀ x → In x rs → elem (regName (resReg x)) (changedOf pc c rs) ≡ True
      ra-modes : ∀ x → In x rs → ∀ nv → In nv (pcModesAtCalls pc) → elem (HT.fst nv) (pcOverlaps pc (regName (resVar x))) ≡ False
  open ResAfter public

  n→m′ : ∀ {A : Set} {x : A} {xs : List A} → MP.In x xs → In x xs
  n→m′ MP.in-here      = in-here
  n→m′ (MP.in-there t) = in-there (n→m′ t)

  elem-++-Fr : ∀ (x : String) (xs ys : List String) → elem x (xs ++ ys) ≡ False → elem x ys ≡ False
  elem-++-Fr x []       ys h = h
  elem-++-Fr x (y ∷ xs) ys h = elem-++-Fr x xs ys (HT.snd (||-F {x == y} h))

  cm-F : ∀ (f : String → List String) (xs : List String) (n y : String) → elem n (concatMap f xs) ≡ False → In y xs → elem n (f y) ≡ False
  cm-F f (x ∷ xs) n .x h in-here      = elem-++-F n (f x) (concatMap f xs) h
  cm-F f (x ∷ xs) n y  h (in-there i) = cm-F f xs n y (elem-++-Fr n (f x) (concatMap f xs) h) i

  in-var : ∀ x (rs : List Res) → In x rs → In (regName (resVar x)) (HP.map (λ y → regName (resVar y)) rs)
  in-var x (y ∷ ys) in-here      = in-here
  in-var x (y ∷ ys) (in-there i) = in-there (in-var x ys i)

  -- A name a call does not change: over no result's variable.
  ch-res-F : ∀ (c : Conv) (rs : List Res) (n : String) (x : Res) → elem n (changedOf pc c rs) ≡ False → In x rs → n ∉N lcOverlaps cfg (regName (resVar x))
  ch-res-F c rs n x h i =
    subst (λ (l : List String) → elem n l ≡ False) (l-overlaps LK (regName (resVar x)))
      (cm-F (pcOverlaps pc) (callChanges pc c rs) n (regName (resVar x)) h
            (in-++ʰʳ (regName (resVar x)) (pcClobbers pc c) (HP.map (λ y → regName (resVar y)) rs) (in-var x rs i)))

  record CallOK : Set where
    field
      c-ok₁   : ∀ {tv gs avs c σ σ′ e} → done Wd tv gs avs c σ σ′ e → Ok (regs σ) → Ok (regs σ′)
      c-ok₂   : ∀ {tv gs avs c σ σ′ e} → done Wd′ tv gs avs c σ σ′ e → Ok (regs σ) → Ok (regs σ′)
      c-keep₁ : ∀ {tv gs avs c σ σ′ e} rs n → done Wd tv gs avs c σ σ′ e → elem n (changedOf pc c rs) ≡ False → regs σ′ n ≡ regs σ n
      c-keep₂ : ∀ {tv gs avs c σ σ′ e} rs n → done Wd′ tv gs avs c σ σ′ e → elem n (changedOf pc c rs) ≡ False → regs σ′ n ≡ regs σ n
      c-step  : ∀ {tv gs avs c σ₁ σ₂ σ₁′ e} rs → ResOK rs → ArgsNF gs → SameMem σ₁ σ₂ → RealSame σ₁ σ₂ → Ok (regs σ₂) → done Wd tv gs avs c σ₁ σ₁′ e
              → Σ St (λ σ₂′ → done Wd′ tv gs avs c σ₂ σ₂′ e × Gives c rs σ₁′ σ₂′)
      c-cut   : ∀ {tv gs avs c σ₁ σ₂ e} → ArgsNF gs → SameMem σ₁ σ₂ → RealSame σ₁ σ₂ → Ok (regs σ₂) → cut Wd tv gs avs c σ₁ e → cut Wd′ tv gs avs c σ₂ e
      c-reg  : ∀ n r → pcRegAt pc n ≡ HM.Just r → regName r ≡ n
      -- the model's registers: not names propagation makes
      c-rnf  : ∀ n r → pcRegAt pc n ≡ HM.Just r → Fresh n → HP.⊥
      c-rnr  : ∀ n r → pcRegAt pc n ≡ HM.Just r → NoRet n
      c-mode : ∀ n v r {tv gs avs c σ σ′ e} → In (HT._,_ n v) (pcModesAtCalls pc) → pcRegAt pc n ≡ HM.Just r
             → elem n (pcClobbers pc c) ≡ True → done Wd tv gs avs c σ σ′ e → ev σ′ (RegE r) ≡ ev σ′ (cnst (regW r) v)
      -- a call changes no name propagation makes
      c-fresh : ∀ c rs n → ResOK rs → Fresh n → elem n (changedOf pc c rs) ≡ False
      -- a signature's parameters: real names (not virtual), not names
      -- propagation makes (the model's registers)
      c-sigs  : ∀ tv ps p → sigAt (lcSigs cfg) tv ≡ HM.Just ps → MP.In p (FX.params ps) → (pcVirtual pc (regName p) ≡ False) × (Fresh (regName p) → HP.⊥)
  open CallOK public

  -- The results set after a call leave a name it does not change, and a
  -- register the convention fixes at calls.
  kept-free : ∀ (c : Conv) (rs : List Res) (σc : St) n → elem n (changedOf pc c rs) ≡ False → regs (afterCall rs σc) n ≡ regs σc n
  kept-free c rs σc n e = put-frame σc rs σc n (λ x i → ch-res-F c rs n x e (n→m′ i))

  mode-free : ∀ (CO : CallOK) (c : Conv) (rs : List Res) (σc : St) → ResAfter c rs → ∀ n v r → In (HT._,_ n v) (pcModesAtCalls pc)
            → pcRegAt pc n ≡ HM.Just r → regs (afterCall rs σc) (regName r) ≡ regs σc (regName r)
  mode-free CO c rs σc RA n v r i eq =
    put-frame σc rs σc (regName r)
      (λ x j → subst (λ (l : List String) → elem (regName r) l ≡ False) (l-overlaps LK (regName (resVar x)))
                     (subst (λ (z : String) → elem z (pcOverlaps pc (regName (resVar x))) ≡ False) (sym (c-reg CO n r eq))
                            (ra-modes RA x (n→m′ j) (HT._,_ n v) i)))

  -- A flag a call may change: pending, until its copy after the call.
  Pend : List String → String → Set
  Pend ch k = elem k ch ≡ True

  survQ : List String → String HT.× Bind → Bool
  survQ ch kv = survive ch (HT.fst kv) (HT.snd kv)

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

  -- What a call gives: names not propagation's (an annotated register, or
  -- a parameter of its signature), and from states alike on the real
  -- names, alike.
  args-nf-or : ∀ (CO : CallOK) tv (args : List Arg) r → MP.In r (HP.map argReg args) ⊎ ParamOf (sigAt (lcSigs cfg) tv) r
             → ArgsNF (HP.map argReg args) → Fresh (regName r) → HP.⊥
  args-nf-or CO tv args r (inj₁ i)              AN f = AN r (mp→nm i) f
  args-nf-or CO tv args r (inj₂ (ps , e , i)) AN f = proj₂ (c-sigs CO tv ps r e i) f

  args-nf-gs : ∀ (CO : CallOK) tv (args : List Arg) avs → ArgsNF (HP.map argReg args) → ArgsNF (callGs cfg tv args avs)
  args-nf-gs CO tv args avs AN r i = args-nf-or CO tv args r (callRegs-in (sigAt (lcSigs cfg) tv) (HP.map argReg args) avs r (nm→mp i)) AN

  vals-real : ∀ (CO : CallOK) {σ₁ σ₂} → RealSame σ₁ σ₂ → ∀ tv (args : List Arg) avs → callGv cfg (regs σ₁) tv args avs ≡ callGv cfg (regs σ₂) tv args avs
  vals-real CO {σ₁} {σ₂} rsm tv args avs =
    callVals-cong (sigAt (lcSigs cfg) tv) (regs σ₁) (regs σ₂) (HP.map argReg args) avs
      (λ ps e p i _ → cong (mod2 (bits (regW p))) (rsm (regName p) (proj₁ (c-sigs CO tv ps p e i)) (proj₂ (c-sigs CO tv ps p e i))))

  module CallM (CO : CallOK) {asg : List String} {st1 : State} {σ₁ σ₂ : St}
               {t : Expr} {c : Conv} {args : List Arg} {rs : List Res} {tv : ℕ} {avs : List ℕ}
               (K : Keeps asg (snd st1) σ₁ σ₂) (TT : Typed t) (TA : ∀ e → In e (HP.map argVal args) → Typed e) (RO : ResOK rs)
               (ht : ev σ₁ t ≡ just tv) (hs : evalAll σ₁ (HP.map argVal args) ≡ just avs)
               (O : OutOK asg (Call (substE pc (withSplits pc (snd st1)) t) c (HP.map (substArg pc (withSplits pc (snd st1))) args) rs ∷ fst st1))
               {st0 : State} (KBc : KB "" (snd st0) (survQ (changedOf pc c rs)) st1)
               {σc₁ σc₂ : St} {tr : List Event}
               (d₁ : done Wd tv (callGs cfg tv args avs) (callGv cfg (regs σ₁) tv args avs) c σ₁ σc₁ tr) (d₂ : done Wd′ tv (callGs cfg tv args avs) (callGv cfg (regs σ₁) tv args avs) c σ₂ σc₂ tr)
               (G : Gives c rs σc₁ σc₂) (RA : ResAfter c rs) (fr : ∀ y → MP.In y rs → Fits (resVar y)) where

    -- After the callees, the results set.
    σ₁′ σ₂′ : St
    σ₁′ = afterCall rs σc₁
    σ₂′ = afterCall rs σc₂

    ch : List String
    ch = changedOf pc c rs

    -- What the call does not change, kept; what it may, alike in both.
    keepA₁ : ∀ n → elem n ch ≡ False → regs σ₁′ n ≡ regs σ₁ n
    keepA₁ n e = trans (kept-free c rs σc₁ n e) (c-keep₁ CO rs n d₁ e)

    keepA₂ : ∀ n → elem n ch ≡ False → regs σ₂′ n ≡ regs σ₂ n
    keepA₂ n e = trans (kept-free c rs σc₂ n e) (c-keep₂ CO rs n d₂ e)

    depA : ∀ n → elem n ch ≡ True → regs σ₁′ n ≡ regs σ₂′ n
    depA n e = put-same (λ m → elem m ch ≡ True) σc₁ σc₂ rs σc₁ σc₂ (λ x i → g-dep G _ (ra-ch RA x (n→m′ i))) (g-dep G) n e

    memA : SameMem σ₁′ σ₂′
    memA a = trans (cong (λ b → b a) (put-bytes σc₁ rs σc₁)) (trans (g-mem G a) (sym (cong (λ b → b a) (put-bytes σc₂ rs σc₂))))

    -- A register the convention fixes: no result sets it.
    modeA : ∀ n v r → In (HT._,_ n v) (pcModesAtCalls pc) → pcRegAt pc n ≡ HM.Just r → regs σ₁′ (regName r) ≡ regs σc₁ (regName r)
    modeA n v r i eq = mode-free CO c rs σc₁ RA n v r i eq

    envW : Env
    envW = withSplits pc (snd st1)

    t′ : Expr
    t′ = substE pc envW t

    args′ : List Arg
    args′ = HP.map (substArg pc envW) args

    cl : ∀ y → In y (t′ ∷ HP.map argVal args′) → Clean asg y
    cl = proj₁ (ok-stmt {asg} (Call t′ c args′ rs) (O (Call t′ c args′ rs) in-here) (λ ()))

    ht′ : evalS σ₂ t′ ≡ just tv
    ht′ = trans (hyb-same (SP K) t′ (cl t′ in-here)) (substV (SP K) t (t-input TT) (t-ty TT) ht)

    hs′ : evalAll σ₂ (HP.map argVal args′) ≡ just avs
    hs′ = ArgsM.args-ok (SP K) args avs TA (λ y i → cl y (in-there i)) hs

    -- Each name: changed in both alike, or in neither.
    same-or : ∀ n → (b : Bool) → elem n ch ≡ b → regs σ₁ n ≡ regs σ₂ n → regs σ₁′ n ≡ regs σ₂′ n
    same-or n True  e h = depA n e
    same-or n False e h = trans (keepA₁ n e) (trans h (sym (keepA₂ n e)))

    -- The hybrid, where the call changes nothing.
    hyb-keep : ∀ n → elem n ch ≡ False → pcVirtual pc n ≡ True ⊎ pcVirtual pc n ≡ False → regs (hyb σ₁′ σ₂′) n ≡ regs (hyb σ₁ σ₂) n
    hyb-keep n e (inj₁ v) = trans (if-T v) (trans (keepA₁ n e) (sym (if-T v)))
    hyb-keep n e (inj₂ v) = trans (if-F v) (trans (keepA₂ n e) (sym (if-F v)))

    surv-q : String HT.× Bind → Bool
    surv-q = survQ ch

    -- A binding that survives: it, and what it reads, unchanged; no memory.
    surv-name : ∀ k b → survive ch k b ≡ True → ∀ n → Named (regsOf (bVal b)) n → regs (hyb σ₁′ σ₂′) n ≡ regs (hyb σ₁ σ₂) n
    surv-name k b s n (r , i , refl) =
      hyb-keep (regName r)
        (any-F-∈R (λ q → elem (regName q) ch) (regsOf (bVal b)) r
           (not-T (HT.snd (&&-T (HT.snd (&&-T {not (elem k ch)} s))))) i)
        (bool (pcVirtual pc (regName r)))

    surv-ok′ : ∀ k b → survive ch k b ≡ True → BindOK k b σ₁ σ₂ → BindOK k b σ₁′ σ₂′
    surv-ok′ k b s B =
      bind-ok (b-key B) (b-nf B) (b-nr B) (b-ty B) (b-w B)
        (trans (NoMem.eval-nomem F (hyb σ₁′ σ₂′) (st (regs (hyb σ₁′ σ₂′)) (bytes (hyb σ₁ σ₂))) (λ n → refl) (bVal b)
                  (not-T (HT.fst (&&-T (HT.snd (&&-T {not (elem k ch)} s))))))
          (trans (eval-same F (st (regs (hyb σ₁′ σ₂′)) (bytes (hyb σ₁ σ₂))) (hyb σ₁ σ₂) (λ a → refl) (bVal b)
                    (λ n i → surv-name k b s n (regs-in (bVal b) n i)))
            (trans (b-val B)
              (cong (λ z → just (mod2 (bits (regW (bReg b))) z))
                    (sym (keepA₁ (regName (bReg b))
                            (subst (λ z → elem z ch ≡ False) (sym (b-key B)) (not-T (HT.fst (&&-T s)))))))))) (b-fit B)

    surv-ok : ∀ k b → Has k b (filterWithKeyNM (survive ch) (snd st1)) → BindOK k b σ₁′ σ₂′
    surv-ok k b h = surv-ok′ k b (in-filter-pass surv-q (HT._,_ k b) (snd st1) h) (r-bind K k b (in-filter surv-q (HT._,_ k b) (snd st1) h))

    -- A mode the convention fixes.
    mode-q : String HT.× Integer → List (String HT.× Bind)
    mode-q nv = maybe [] (λ r → HT._,_ (regName r) (MkBind r (cnst (regW r) (HT.snd nv))) ∷ []) (pcRegAt pc (HT.fst nv))

    mode-one : ∀ k b n v r → In (HT._,_ n v) (pcModesAtCalls pc) → pcRegAt pc n ≡ HM.Just r → elem k (pcClobbers pc c) ≡ True
             → HT._,_ k b ≡ HT._,_ (regName r) (MkBind r (cnst (regW r) v)) → BindOK k b σ₁′ σ₂′
    mode-one .(regName r) .(MkBind r (cnst (regW r) v)) n v r i eq cl refl =
      bind-ok refl (λ f → c-rnf CO n r eq (subst Fresh (c-reg CO n r eq) f)) (subst NoRet (sym (c-reg CO n r eq)) (c-rnr CO n r eq)) (cnst-t (regW r) v)
        (λ q kf pq → cong regW (hjust-inj (trans (sym (subst (λ z → pcRegAt pc z ≡ HM.Just r) (sym (c-reg CO n r eq)) eq)) pq)))
        (sym (trans (cong (λ z → just (mod2 (bits (regW r)) z)) (modeA n v r i eq)) (c-mode CO n v r i eq (subst (λ z → elem z (pcClobbers pc c) ≡ True) (c-reg CO n r eq) cl) d₁)))
        (reg-fit FK n r eq)

    mode-r : ∀ k b (nv : String HT.× Integer) → In nv (pcModesAtCalls pc) → (m : HM.Maybe Reg) → pcRegAt pc (HT.fst nv) ≡ m
           → elem k (pcClobbers pc c) ≡ True
           → In (HT._,_ k b) (maybe [] (λ r → HT._,_ (regName r) (MkBind r (cnst (regW r) (HT.snd nv))) ∷ []) m)
           → BindOK k b σ₁′ σ₂′
    mode-r k b nv i HM.Nothing  eq cl ()
    mode-r k b (HT._,_ n v) i (HM.Just r) eq cl t = mode-one k b n v r i eq cl (one-in t)

    mode-at : ∀ k b → elem k (pcClobbers pc c) ≡ True → Σ (String HT.× Integer) (λ nv → In nv (pcModesAtCalls pc) × In (HT._,_ k b) (mode-q nv)) → BindOK k b σ₁′ σ₂′
    mode-at k b cl (nv , i , t) = mode-r k b nv i (pcRegAt pc (HT.fst nv)) refl cl t

    -- (the modes the call clobbers)
    mode-cq : String HT.× Bind → Bool
    mode-cq kv = elem (HT.fst kv) (pcClobbers pc c)

    mode-ok : ∀ k b → Has k b (modesAfter pc c) → BindOK k b σ₁′ σ₂′
    mode-ok k b h =
      mode-at k b (in-filter-pass mode-cq (HT._,_ k b) (modesAtCalls pc) h)
        (in-concatMap mode-q (pcModesAtCalls pc) (in-fromList (HT._,_ k b) _ (in-filter mode-cq (HT._,_ k b) (modesAtCalls pc) h)))

    bind-after : ∀ k b → In (HT._,_ k b) (modesAfter pc c) ⊎ In (HT._,_ k b) (filterWithKeyNM (survive ch) (snd st1)) → BindOK k b σ₁′ σ₂′
    bind-after k b (inj₁ h) = mode-ok k b h
    bind-after k b (inj₂ h) = surv-ok k b h

    core : State
    core = HT._,_ (Call t′ c args′ rs ∷ fst st1) (unionNM (modesAfter pc c) (filterWithKeyNM (survive ch) (snd st1)))

    -- A flag not bound after the call: one it may change, pending; or
    -- not bound before either (a binding it dropped was copied), and in
    -- its variable still.
    keep-iv : ∀ k q → elem k ch ≡ False → InVar σ₁ σ₂ k q ⊎ NoP k → InVar σ₁′ σ₂′ k q ⊎ Pend ch k
    keep-iv k q e (inj₁ iv) =
      inj₁ (trans (cong (mod2 (bits (regW q))) (keepA₂ (flagVar k) (c-fresh CO c rs (flagVar k) RO (k , inj₁ refl))))
                  (trans iv (cong (mod2 (bits (regW q))) (sym (keepA₁ k e)))))
    keep-iv k q e (inj₂ ())

    surv-fresh : ∀ k b (x : Reg) → elem k ch ≡ False → bVal b ≡ RegE x → Fresh (regName x) → survive ch k b ≡ True
    surv-fresh k b x e bx fx =
      subst (λ z → (not (elem k ch) && (not (hasMem z) && not (any (λ r → elem (regName r) ch) (regsOf z)))) ≡ True) (sym bx)
            (surv-F (elem k ch) (elem (regName x) ch) e (c-fresh CO c rs (regName x) RO fx))

    surv-or : ∀ k b → elem k ch ≡ False → FreshRef b ⊎ surv-q (HT._,_ k b) ≡ True → surv-q (HT._,_ k b) ≡ True
    surv-or k b e (inj₂ t)             = t
    surv-or k b e (inj₁ (x , bx , fx)) = surv-fresh k b x e bx fx

    core-old : ∀ k q → keptFlag pc k ≡ True → pcRegAt pc k ≡ HM.Just q → elem k ch ≡ False
             → lookupNM k (filterWithKeyNM (survive ch) (snd st1)) ≡ HM.Nothing
             → (m : HM.Maybe Bind) → lookupNM k (snd st1) ≡ m → InVar σ₁′ σ₂′ k q ⊎ Pend ch k
    core-old k q kf pq e n HM.Nothing  eq = keep-iv k q e (r-flag K k q kf pq eq)
    core-old k q kf pq e n (HM.Just b) eq =
      magic (T≢F (surv-or k b e (KBc k b kf (kept-ne kf) eq)) (lookup-filter-out surv-q k (snd st1) b eq n))

    core-ch : ∀ k q → keptFlag pc k ≡ True → pcRegAt pc k ≡ HM.Just q
            → lookupNM k (filterWithKeyNM (survive ch) (snd st1)) ≡ HM.Nothing
            → (b : Bool) → elem k ch ≡ b → InVar σ₁′ σ₂′ k q ⊎ Pend ch k
    core-ch k q kf pq n True  e = inj₂ e
    core-ch k q kf pq n False e = core-old k q kf pq e n (lookupNM k (snd st1)) refl

    core-flag : ∀ k q → keptFlag pc k ≡ True → pcRegAt pc k ≡ HM.Just q → lookupNM k (snd core) ≡ HM.Nothing
              → InVar σ₁′ σ₂′ k q ⊎ Pend ch k
    core-flag k q kf pq n =
      core-ch k q kf pq (union-none k (modesAfter pc c) (filterWithKeyNM (survive ch) (snd st1)) n) (elem k ch) refl

    core-keeps : Keeps′ (Pend ch) asg (snd core) σ₁′ σ₂′
    core-keeps =
      keeps memA
            (put-ok σc₁ rs σc₁ (c-ok₁ CO d₁ (r-ok₁ K))) (put-ok σc₂ rs σc₂ (c-ok₂ CO d₂ (r-ok₂ K)))
            (λ n nv nf → same-or n (elem n ch) refl (r-real K n nv nf))
            (λ n nv na → same-or n (elem n ch) refl (r-unas K n nv na))
            (λ k b h → bind-after k b (in-union (HT._,_ k b) (modesAfter pc c) (filterWithKeyNM (survive ch) (snd st1)) h))
            core-flag

    d₂′ : done Wd′ tv (callGs cfg tv args′ avs) (callGv cfg (regs σ₂) tv args′ avs) c σ₂ σc₂ tr
    d₂′ = subst₂ (λ gs vs → done Wd′ tv gs vs c σ₂ σc₂ tr)
                 (sym (cong (λ z → callRegs (sigAt (lcSigs cfg) tv) z avs) (argRegs-subst pc envW args)))
                 (sym (cong (λ z → callVals (sigAt (lcSigs cfg) tv) (regs σ₂) z avs) (argRegs-subst pc envW args)))
                 (subst (λ vs → done Wd′ tv (callGs cfg tv args avs) vs c σ₂ σc₂ tr) (vals-real CO {σ₁} {σ₂} (r-real K) tv args avs) d₂)

    core-ran : O.Exec σ₂ (Call t′ c args′ rs ∷ []) σ₂′ tr
    core-ran = subst (O.Exec σ₂ (Call t′ c args′ rs ∷ []) σ₂′) (++-identityʳ tr) (xCons (xCall ht′ hs′ d₂′ fr) xNil)

  -- The flags the call may change: copied after it from the registers,
  -- where the two states agree on them.
  retStep : State → Reg → State
  retStep sa r = writeVar pc (retReg r) r (RegE r) sa

  -- What is asked of a register copied after a call.
  record RetIn (ch : List String) (r : Reg) : Set where
    constructor ret-in-c
    field
      ri-ch : elem (regName r) ch ≡ True
      ri-nf : Fresh (regName r) → HP.⊥
      ri-nr : NoRet (regName r)
      ri-at : pcRegAt pc (regName r) ≡ HM.Just r
      ri-kf : keptFlag pc (regName r) ≡ True
  open RetIn public

  -- What the copies after a call do: as Grew, but each binds its flag.
  record RetG (P : String → Set) (asg : List String) (σ₁ σ₂ : St) (sa sb : State) : Set where
    constructor retg
    field
      rzs    : List Stmt
      rshape : fst sb ≡ rzs ++ˡ fst sa
      rafter : St
      rran   : O.Exec σ₂ (reverse rzs) rafter []
      rkept  : Keeps′ P asg (snd sb) σ₁ rafter
      rkeep  : ∀ k b → pcVirtual pc k ≡ True → lookupNM k (snd sa) ≡ HM.Just b → Σ Bind (λ b′ → lookupNM k (snd sb) ≡ HM.Just b′)
  open RetG public

  retg-trans : ∀ {P asg σ₁ σ₂ sa sb sc} → (g : RetG P asg σ₁ σ₂ sa sb) → RetG P asg σ₁ (rafter g) sb sc → RetG P asg σ₁ σ₂ sa sc
  retg-trans {sa = sa} {sb} {sc} (retg z₁ s₁ a₁ r₁ k₁ e₁) (retg z₂ s₂ a₂ r₂ k₂ e₂) =
    retg (z₂ ++ˡ z₁) (trans s₂ (trans (cong (z₂ ++ˡ_) s₁) (sym (++-assoc z₂ z₁ (fst sa)))))
         a₂ (subst (λ z → O.Exec _ z a₂ []) (sym (reverse-++ z₂ z₁)) (exec-++ r₁ r₂)) k₂
         (λ k b v h → keep-c {snd sb} {snd sc} e₂ k v (e₁ k b v h))

  Bound : String → State → Set
  Bound k sb = Σ Bind (λ b → lookupNM k (snd sb) ≡ HM.Just b)

  AllB : List Reg → State → Set
  AllB rs sb = ∀ q → In q rs → Bound (regName q) sb

  all-c : ∀ {r : Reg} {rs : List Reg} {sb : State} → Bound (regName r) sb → AllB rs sb → AllB (r ∷ rs) sb
  all-c B A q in-here      = B
  all-c B A q (in-there t) = A q t

  module RetM (ch : List String) {P : String → Set} {asg : List String} {σ₁′ : St} where

    -- The names the call may change: the same in both.
    Sync : St → Set
    Sync σ = ∀ n → elem n ch ≡ True → (Fresh n → HP.⊥) → regs σ₁′ n ≡ regs σ n

    hyb-at : ∀ (σc : St) (n : String) → regs σ₁′ n ≡ regs σc n → pcVirtual pc n ≡ True ⊎ pcVirtual pc n ≡ False
           → regs (hyb σ₁′ σc) n ≡ regs σc n
    hyb-at σc n eq (inj₁ v) = trans (if-T v) eq
    hyb-at σc n eq (inj₂ v) = if-F v

    ret1-v : ∀ (sa : State) (σc : St) (r : Reg) → RetIn ch r
           → (K : Keeps′ P asg (snd sa) σ₁′ σc) → Sync σc → (O : OutOK asg (fst (retStep sa r)))
           → (V : VarOK FK P asg σ₁′ σc (retReg r) (RegE r) (snd (retStep sa r)))
           → Σ (RetG P asg σ₁′ σc sa (retStep sa r)) (λ g → Sync (rafter g) × Bound (regName r) (retStep sa r))
    ret1-v sa σc r I K S O V =
      retg (Assign (retReg r) (RegE r) ∷ []) (cong (λ z → z ++ Assign (retReg r) (RegE r) ∷ fst sa) (WV.D-nil FK (retReg r) r (RegE r) sa K O))
           (VarOK.after V) (VarOK.ran V) (VarOK.kept V)
           (λ k b v h → keep-c′ FK (keep-w FK (retReg r) r (snd sa) k b (WV.dn FK (retReg r) r (RegE r) sa K O) v h (k == regName r) refl)
                                   (ins-eq FK (retReg r) r (snd sa) k)) ,
      ((λ n e nf′ → trans (S n e nf′) (sym (VarOK.v-frame V n (λ eq → nf′ (subst Fresh (sym eq) (regName r , inj₂ (inj₂ refl))))))) ,
       (MkBind r (RegE (retReg r)) , trans (ins-eq FK (retReg r) r (snd sa) (regName r)) (if-T (eqS-refl (regName r)))))

    ret1′ : ∀ (sa : State) (σc : St) (r : Reg) → RetIn ch r
          → Keeps′ P asg (snd sa) σ₁′ σc → Sync σc → OutOK asg (fst (retStep sa r))
          → Σ (RetG P asg σ₁′ σc sa (retStep sa r)) (λ g → Sync (rafter g) × Bound (regName r) (retStep sa r))
    ret1′ sa σc r I K S O =
      ret1-v sa σc r I K S O
        (WriteVar.ok FK K (retReg r) r (RegE r) (regName r , inj₂ (inj₂ refl)) refl
           (cong (λ z → just (mod2 (bits (regW r)) z))
                 (sym (hyb-at σc (regName r) (S (regName r) (ri-ch I) (ri-nf I)) (bool (pcVirtual pc (regName r))))))
           (cong (λ z → just (mod2 (bits (regW r)) z))
                 (trans (hyb-at σc (regName r) (S (regName r) (ri-ch I) (ri-nf I)) (bool (pcVirtual pc (regName r))))
                        (sym (S (regName r) (ri-ch I) (ri-nf I)))))
           (ri-nf I) (ri-nr I)
           (var-in (λ q kf pq → cong regW (hjust-inj (trans (sym (ri-at I)) pq)))
                   (λ j kf e → magic (flag-ret FK j (regName r) kf e))
                   (WV.dn FK (retReg r) r (RegE r) sa K O))
           (proj₂ (proj₂ (fresh-fit FK r (reg-fit FK (regName r) r (ri-at I)) (ri-nf I)))) (reg-fit FK (regName r) r (ri-at I)))

    mutual
      retF : ∀ (sa : State) (σc : St) (rs : List Reg) → (∀ r → In r rs → RetIn ch r)
           → Keeps′ P asg (snd sa) σ₁′ σc → Sync σc → OutOK asg (fst (foldl retStep sa rs))
           → Σ (RetG P asg σ₁′ σc sa (foldl retStep sa rs)) (λ _ → AllB rs (foldl retStep sa rs))
      retF sa σc [] I K S O = retg [] refl σc xNil K (λ k b v h → b , h) , (λ q ())
      retF sa σc (r ∷ rs) I K S O =
        retF-c sa σc r rs I O
          (ret1′ sa σc r (I r in-here) K S
             (out-suf {asg} (foldl-suf retStep (λ s′ q → writeVar-suf pc (retReg q) q (RegE q) s′) (retStep sa r) rs) O))

      retF-c : ∀ (sa : State) (σc : St) (r : Reg) (rs : List Reg) → (∀ q → In q (r ∷ rs) → RetIn ch q)
             → OutOK asg (fst (foldl retStep (retStep sa r) rs))
             → Σ (RetG P asg σ₁′ σc sa (retStep sa r)) (λ g → Sync (rafter g) × Bound (regName r) (retStep sa r))
             → Σ (RetG P asg σ₁′ σc sa (foldl retStep (retStep sa r) rs)) (λ _ → AllB (r ∷ rs) (foldl retStep (retStep sa r) rs))
      retF-c sa σc r rs I O (g , S′ , B) =
        retF-d sa σc r rs I g B (retF (retStep sa r) (rafter g) rs (λ q i → I q (in-there i)) (rkept g) S′ O)

      retF-d : ∀ (sa : State) (σc : St) (r : Reg) (rs : List Reg) → (∀ q → In q (r ∷ rs) → RetIn ch q)
             → (g : RetG P asg σ₁′ σc sa (retStep sa r)) → Bound (regName r) (retStep sa r)
             → Σ (RetG P asg σ₁′ (rafter g) (retStep sa r) (foldl retStep (retStep sa r) rs)) (λ _ → AllB rs (foldl retStep (retStep sa r) rs))
             → Σ (RetG P asg σ₁′ σc sa (foldl retStep (retStep sa r) rs)) (λ _ → AllB (r ∷ rs) (foldl retStep (retStep sa r) rs))
      retF-d sa σc r rs I g (b , h) (g₂ , A) =
        retg-trans g g₂ , all-c {r} {rs} {foldl retStep (retStep sa r) rs} (rkeep g₂ (regName r) b (kept-virtual (regName r) (ri-kf (I r in-here))) h) A

  -- The pending flags all copied: none left.
  unpend-c : ∀ (ch : List String) {env σ₁ σ₂} (k : String) (q : Reg) → (elem k ch ≡ True → Σ Bind (λ b → lookupNM k env ≡ HM.Just b))
           → lookupNM k env ≡ HM.Nothing → InVar σ₁ σ₂ k q ⊎ Pend ch k → InVar σ₁ σ₂ k q ⊎ NoP k
  unpend-c ch k q B n (inj₁ iv) = inj₁ iv
  unpend-c ch k q B n (inj₂ p)  = magic (nojust (trans (sym n) (proj₂ (B p))))

  unpend : ∀ (ch : List String) {asg : List String} {env : Env} {σ₁ σ₂ : St} → Keeps′ (Pend ch) asg env σ₁ σ₂
         → (∀ k q → keptFlag pc k ≡ True → pcRegAt pc k ≡ HM.Just q → elem k ch ≡ True → Σ Bind (λ b → lookupNM k env ≡ HM.Just b))
         → Keeps asg env σ₁ σ₂
  unpend ch {asg} {env} {σ₁} {σ₂} K B = keeps (r-mem K) (r-ok₁ K) (r-ok₂ K) (r-real K) (r-unas K) (r-bind K)
                        (λ k q kf pq n → unpend-c ch {env} {σ₁} {σ₂} k q (B k q kf pq) n (r-flag K k q kf pq n))

  -- A register of retFlags: one of the model's, of a name the call may change.
  ret-maybe : ∀ (r : Reg) (k : String) (m : HM.Maybe Reg) → pcRegAt pc k ≡ m → In r (maybe [] (λ q → q ∷ []) m)
            → pcRegAt pc k ≡ HM.Just r
  ret-maybe r k HM.Nothing  eq ()
  ret-maybe r k (HM.Just q) eq t = trans eq (cong HM.Just (sym (one-in t)))

  ret-at : ∀ (ch : List String) (r : Reg) → Σ String (λ k → In k (filter (keptFlag pc) ch) × In r (maybe [] (λ q → q ∷ []) (pcRegAt pc k)))
         → Σ String (λ k → In k ch × (keptFlag pc k ≡ True × pcRegAt pc k ≡ HM.Just r))
  ret-at ch r (k , i , t) = k , in-filterL (keptFlag pc) ch i , in-filterP (keptFlag pc) ch i , ret-maybe r k (pcRegAt pc k) refl t

  ret-in′ : ∀ (CO : CallOK) (ch : List String) (r : Reg) → Σ String (λ k → In k ch × (keptFlag pc k ≡ True × pcRegAt pc k ≡ HM.Just r)) → RetIn ch r
  ret-in′ CO ch r (k , i , kf , eq) =
    ret-in-c (subst (λ z → elem z ch ≡ True) (sym (c-reg CO k r eq)) (in-elem k ch i))
             (λ f → c-rnf CO k r eq (subst Fresh (c-reg CO k r eq) f))
             (subst NoRet (sym (c-reg CO k r eq)) (c-rnr CO k r eq))
             (subst (λ z → pcRegAt pc z ≡ HM.Just r) (sym (c-reg CO k r eq)) eq)
             (subst (λ z → keptFlag pc z ≡ True) (sym (c-reg CO k r eq)) kf)

  ret-in : ∀ (CO : CallOK) (ch : List String) (r : Reg) → In r (retFlags pc ch) → RetIn ch r
  ret-in CO ch r t =
    ret-in′ CO ch r (ret-at ch r (in-concatMap (λ k → maybe [] (λ q → q ∷ []) (pcRegAt pc k)) (filter (keptFlag pc) ch)
                                   (in-nubName [] _ t)))

  -- Each flag the call may change, with a register: bound after the copies.
  ret-cover′ : ∀ (ch : List String) (sb : State) → AllB (retFlags pc ch) sb → ∀ k (q : Reg) → regName q ≡ k → Cov [] q (retFlags pc ch)
             → Σ Bind (λ b → lookupNM k (snd sb) ≡ HM.Just b)
  ret-cover′ ch sb A k q e (inj₁ ())
  ret-cover′ ch sb A k q e (inj₂ (q′ , t , e′)) = subst (λ z → Bound z sb) (trans e′ e) (A q′ t)

  ret-cover : ∀ (CO : CallOK) (ch : List String) (sb : State) → AllB (retFlags pc ch) sb
            → ∀ k q → keptFlag pc k ≡ True → pcRegAt pc k ≡ HM.Just q → elem k ch ≡ True → Σ Bind (λ b → lookupNM k (snd sb) ≡ HM.Just b)
  ret-cover CO ch sb A k q kf pq e =
    ret-cover′ ch sb A k q (c-reg CO k q pq)
      (nub-cover [] (concatMap (λ k′ → maybe [] (λ r → r ∷ []) (pcRegAt pc k′)) (filter (keptFlag pc) ch)) q
         (in-cm-intro (λ k′ → maybe [] (λ r → r ∷ []) (pcRegAt pc k′)) k (filter (keptFlag pc) ch)
            (in-filter-intro (keptFlag pc) k ch (elem-in k ch e) kf)
            (subst (λ m → In q (maybe [] (λ r → r ∷ []) m)) (sym pq) in-here)))

  call-suf : ∀ (ch : List String) (sa : State) → Suf (fst sa) (fst (retCopies pc ch sa))
  call-suf ch sa = foldl-suf retStep (λ s′ q → writeVar-suf pc (retReg q) q (RegE q) s′) sa (retFlags pc ch)

  callCore : List String → Expr → Conv → List Arg → List Res → State → State
  callCore ch t c args rs st1 =
    HT._,_ (Call (substE pc (withSplits pc (snd st1)) t) c (HP.map (substArg pc (withSplits pc (snd st1))) args) rs ∷ fst st1)
           (unionNM (modesAfter pc c) (filterWithKeyNM (survive ch) (snd st1)))

  callAfter-suf : ∀ ch t c args rs (st1 : State) → Suf (fst st1) (fst (callAfter pc ch t c args rs st1))
  callAfter-suf ch t c args rs st1 = suf-trans (suf-cons _ (fst st1)) (call-suf ch (callCore ch t c args rs st1))

  -- The call, then its copies.
  call-fin : ∀ (CO : CallOK) {asg σ₁′ σ₂ σ₂′ tr} (ch : List String) (st1 core : State) (s : Stmt)
           → fst core ≡ s ∷ fst st1 → O.Exec σ₂ (s ∷ []) σ₂′ tr
           → Σ (RetG (Pend ch) asg σ₁′ σ₂′ core (retCopies pc ch core)) (λ _ → AllB (retFlags pc ch) (retCopies pc ch core))
           → Sim asg σ₁′ σ₂ tr st1 (retCopies pc ch core)
  call-fin CO {σ₂ = σ₂} {tr = tr} ch st1 core s sh x (g , A) =
    sim (rzs g ++ˡ (s ∷ [])) (trans (rshape g) (trans (cong (rzs g ++ˡ_) sh) (sym (++-assoc (rzs g) (s ∷ []) (fst st1)))))
        (rafter g)
        (subst (λ z → O.Exec σ₂ z (rafter g) tr) (sym (reverse-++ (rzs g) (s ∷ [])))
               (subst (λ z → O.Exec σ₂ (s ∷ reverse (rzs g)) (rafter g) z) (++-identityʳ tr) (exec-++ x (rran g))))
        (unpend ch (rkept g) (ret-cover CO ch (retCopies pc ch core) A))

  call-r3 : ∀ (CO : CallOK) {asg σ₁ σ₂ st1 t c args rs tv avs σ₁′ tr} (K : Keeps asg (snd st1) σ₁ σ₂) (TT : Typed t)
          → (TA : ∀ e → In e (HP.map argVal args) → Typed e) (RO : ResOK rs) (ht : ev σ₁ t ≡ just tv) (hs : evalAll σ₁ (HP.map argVal args) ≡ just avs)
          → (O′ : OutOK asg (Call (substE pc (withSplits pc (snd st1)) t) c (HP.map (substArg pc (withSplits pc (snd st1))) args) rs ∷ fst st1))
          → ∀ {st0} → KB "" (snd st0) (survQ (changedOf pc c rs)) st1
          → OutOK asg (fst (callAfter pc (changedOf pc c rs) t c args rs st1))
          → (d₁ : done Wd tv (callGs cfg tv args avs) (callGv cfg (regs σ₁) tv args avs) c σ₁ σ₁′ tr) → ResAfter c rs → (∀ y → MP.In y rs → Fits (resVar y))
          → Σ St (λ σ₂′ → done Wd′ tv (callGs cfg tv args avs) (callGv cfg (regs σ₁) tv args avs) c σ₂ σ₂′ tr × Gives c rs σ₁′ σ₂′)
          → Sim asg (afterCall rs σ₁′) σ₂ tr st1 (callAfter pc (changedOf pc c rs) t c args rs st1)
  call-r3 CO {asg = asg} {σ₁ = σ₁} {σ₂ = σ₂} {st1 = st1} {c = c} {rs = rs} {σ₁′ = σ₁′} K TT TA RO ht hs O′ {st0} KBc O d₁ RA fr (σ₂′ , d₂ , G) =
    call-fin CO (changedOf pc c rs) st1 (CallM.core CO K TT TA RO ht hs O′ {st0} KBc d₁ d₂ G RA fr) _ refl (CallM.core-ran CO K TT TA RO ht hs O′ {st0} KBc d₁ d₂ G RA fr)
      (RetM.retF (changedOf pc c rs) {Pend (changedOf pc c rs)} {asg} {σ₁′ = afterCall rs σ₁′}
         (CallM.core CO K TT TA RO ht hs O′ {st0} KBc d₁ d₂ G RA fr) (afterCall rs σ₂′)
         (retFlags pc (changedOf pc c rs))
         (ret-in CO (changedOf pc c rs))
         (CallM.core-keeps CO K TT TA RO ht hs O′ {st0} KBc d₁ d₂ G RA fr)
         (λ n e nf → CallM.depA CO K TT TA RO ht hs O′ {st0} KBc d₁ d₂ G RA fr n e)
         O)

  call-r : ∀ (CO : CallOK) {asg σ₁ σ₂ st1 t c args rs tv avs σ₁′ tr} (K : Keeps asg (snd st1) σ₁ σ₂) (TT : Typed t)
         → (TA : ∀ e → In e (HP.map argVal args) → Typed e) (RO : ResOK rs) (AN : ArgsNF (HP.map argReg args)) (ht : ev σ₁ t ≡ just tv) (hs : evalAll σ₁ (HP.map argVal args) ≡ just avs)
         → ∀ {st0} → KB "" (snd st0) (survQ (changedOf pc c rs)) st1
         → OutOK asg (fst (callAfter pc (changedOf pc c rs) t c args rs st1))
         → done Wd tv (callGs cfg tv args avs) (callGv cfg (regs σ₁) tv args avs) c σ₁ σ₁′ tr → ResAfter c rs → (∀ y → MP.In y rs → Fits (resVar y))
         → Sim asg (afterCall rs σ₁′) σ₂ tr st1 (callAfter pc (changedOf pc c rs) t c args rs st1)
  call-r CO {asg = asg} {st1 = st1} {t = t} {c = c} {args = args} {rs = rs} K TT TA RO AN ht hs {st0} KBc O d₁ RA fr =
    call-r3 CO K TT TA RO ht hs (out-suf {asg} (call-suf (changedOf pc c rs) _) O) {st0} KBc O d₁ RA fr (c-step CO rs RO (args-nf-gs CO _ args _ AN) (r-mem K) (r-real K) (r-ok₂ K) d₁)

  call-g : ∀ (CO : CallOK) {asg σ₁ σ₂ t c args rs tv avs σ₁′ tr} (sa : State) (TT : Typed t) (TA : ∀ e → In e (HP.map argVal args) → Typed e) (RO : ResOK rs) (AN : ArgsNF (HP.map argReg args))
         → (ht : ev σ₁ t ≡ just tv) (hs : evalAll σ₁ (HP.map argVal args) ≡ just avs)
         → OutOK asg (fst (stepCallCh pc (changedOf pc c rs) sa t c args rs))
         → done Wd tv (callGs cfg tv args avs) (callGv cfg (regs σ₁) tv args avs) c σ₁ σ₁′ tr → ResAfter c rs → (∀ y → MP.In y rs → Fits (resVar y))
         → Σ (Grew asg σ₁ σ₂ sa (keep pc (fst sa) (snd sa) (filterWithKeyNM (survive (changedOf pc c rs)) (snd sa))))
             (λ _ → KB "" (snd sa) (survQ (changedOf pc c rs)) (keep pc (fst sa) (snd sa) (filterWithKeyNM (survive (changedOf pc c rs)) (snd sa))))
         → Sim asg (afterCall rs σ₁′) σ₂ tr sa (stepCallCh pc (changedOf pc c rs) sa t c args rs)
  call-g CO {asg = asg} sa TT TA RO AN ht hs O d₁ RA fr (g , kb) = grew-sim g (call-r CO {asg} (Grew′.kept g) TT TA RO AN ht hs {sa} kb O d₁ RA fr)

  -- What survive keeps, it keeps of what reads alike.
  any-map : ∀ (g : String → Bool) (xs : List Reg) → any (λ r → g (regName r)) xs ≡ any g (HP.map regName xs)
  any-map g []       = refl
  any-map g (x ∷ xs) = cong (g (regName x) ||_) (any-map g xs)

  surv-nm : ∀ (ch : List String) (k : String) (e : Expr)
          → (not (elem k ch) && (not (hasMem e) && not (any (λ r → elem (regName r) ch) (regsOf e))))
            ≡ (not (elem k ch) && (not (hasMem e) && not (any (λ n → elem n ch) (nm e))))
  surv-nm ch k e = cong (λ z → not (elem k ch) && (not (hasMem e) && not z)) (any-map (λ n → elem n ch) (regsOf e))

  surv-resp : ∀ (ch : List String) k b b′ → Alike (bVal b′) (bVal b) → survQ ch (HT._,_ k b′) ≡ True → survQ ch (HT._,_ k b) ≡ True
  surv-resp ch k b b′ (a₁ , a₂) t =
    trans (surv-nm ch k (bVal b))
      (trans (cong₂ (λ h l → not (elem k ch) && (not h && not (any (λ n → elem n ch) l))) (sym a₂) (sym a₁))
             (trans (sym (surv-nm ch k (bVal b′))) t))

  call-sim : ∀ (CO : CallOK) {asg σ₁ σ₂ t c args rs tv avs σ₁′ tr} (sa : State) → Keeps asg (snd sa) σ₁ σ₂
           → Typed t → (∀ e → In e (HP.map argVal args) → Typed e) → ResOK rs → ArgsNF (HP.map argReg args) → ResAfter c rs
           → ev σ₁ t ≡ just tv → evalAll σ₁ (HP.map argVal args) ≡ just avs
           → done Wd tv (callGs cfg tv args avs) (callGv cfg (regs σ₁) tv args avs) c σ₁ σ₁′ tr → (∀ y → MP.In y rs → Fits (resVar y))
           → OutOK asg (fst (stepCallCh pc (changedOf pc c rs) sa t c args rs))
           → Sim asg (afterCall rs σ₁′) σ₂ tr sa (stepCallCh pc (changedOf pc c rs) sa t c args rs)
  call-sim CO {asg = asg} {t = t} {c = c} {args = args} {rs = rs} sa K TT TA RO AN RA ht hs d₁ fr O =
    call-g CO sa TT TA RO AN ht hs O d₁ RA fr
      (keepBut-kb "" sa (survQ (changedOf pc c rs)) (surv-resp (changedOf pc c rs)) K
         (out-suf {asg} (callAfter-suf (changedOf pc c rs) t c args rs (keep pc (fst sa) (snd sa) (filterWithKeyNM (survive (changedOf pc c rs)) (snd sa)))) O))

  -- -------------------------------------------------------------------------
  -- Any statement

  -- What is asked of a statement of the input.
  StmtIn : List String → Stmt → Set
  StmtIn asg (Assign r e)       = InAssign asg r e
  StmtIn asg (Store a e)        = Typed a × Typed e
  StmtIn asg (Call t c args rs) = Typed t × ((∀ e → In e (HP.map argVal args) → Typed e) × (ResOK rs × (ArgsNF (HP.map argReg args) × ResAfter c rs)))
  StmtIn asg _                  = HP.⊤

  -- The statement, then the rest.
  sim-trans : ∀ {asg σ₁′ σ₁″ σ₂ tr tr′ sa sb sc} → (s : Sim asg σ₁′ σ₂ tr sa sb) → Sim asg σ₁″ (after s) tr′ sb sc
            → Sim asg σ₁″ σ₂ (tr ++ˡ tr′) sa sc
  sim-trans {tr = tr} {tr′ = tr′} {sa = sa} (sim z₁ s₁ a₁ r₁ k₁) (sim z₂ s₂ a₂ r₂ k₂) =
    sim (z₂ ++ˡ z₁) (trans s₂ (trans (cong (z₂ ++ˡ_) s₁) (sym (++-assoc z₂ z₁ (fst sa)))))
        a₂ (subst (λ z → O.Exec _ z a₂ (tr ++ˡ tr′)) (sym (reverse-++ z₂ z₁)) (exec-++ r₁ r₂)) k₂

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
  step-sim CO sa .(Assign _ _) K A (xAssign h f) O = assign-sim sa K A h f O
  step-sim CO sa .(Store _ _) K (TA , TE) (xStore ha he) O = store-sim sa K TA TE ha he O
  step-sim CO sa .(Call _ _ _ _) K (TT , TA , RO , AN , RA) (xCall ht hs d fr) O = call-sim CO sa K TT TA RO AN RA ht hs d fr O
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

  -- -------------------------------------------------------------------------
  -- Cut inside a call

  open RunL cfg F RF using (cut-++ʳ; exec-cut-++)

  -- What is read by the call substituted: clean.
  call-cls : ∀ {asg st1 t c args rs}
           → OutOK asg (Call (substE pc (withSplits pc (snd st1)) t) c (HP.map (substArg pc (withSplits pc (snd st1))) args) rs ∷ fst st1)
           → ∀ y → In y (substE pc (withSplits pc (snd st1)) t ∷ HP.map argVal (HP.map (substArg pc (withSplits pc (snd st1))) args)) → Clean asg y
  call-cls {asg} {st1} {t} {c} {args} {rs} O′ =
    proj₁ (ok-stmt {asg} (Call (substE pc (withSplits pc (snd st1)) t) c (HP.map (substArg pc (withSplits pc (snd st1))) args) rs)
             (O′ (Call (substE pc (withSplits pc (snd st1)) t) c (HP.map (substArg pc (withSplits pc (snd st1))) args) rs) in-here) (λ ()))

  -- The call, substituted, cut inside alike.
  call-cut1 : ∀ (CO : CallOK) {asg st1 σ₁ σ₂ t c args rs tv avs tr} (K : Keeps asg (snd st1) σ₁ σ₂) (TT : Typed t)
            → (TA : ∀ e → In e (HP.map argVal args) → Typed e) → ArgsNF (HP.map argReg args) → ev σ₁ t ≡ just tv → evalAll σ₁ (HP.map argVal args) ≡ just avs
            → OutOK asg (Call (substE pc (withSplits pc (snd st1)) t) c (HP.map (substArg pc (withSplits pc (snd st1))) args) rs ∷ fst st1)
            → cut Wd tv (callGs cfg tv args avs) (callGv cfg (regs σ₁) tv args avs) c σ₁ tr
            → O.Cut1 σ₂ (Call (substE pc (withSplits pc (snd st1)) t) c (HP.map (substArg pc (withSplits pc (snd st1))) args) rs) tr
  call-cut1 CO {asg} {st1} {σ₁} {σ₂} {t} {c} {args} {rs} {tv} {avs} {tr} K TT TA AN ht hs O′ k =
    xCallCut (trans (hyb-same (SP K) (substE pc (withSplits pc (snd st1)) t) (call-cls {asg} {st1} {t} {c} {args} {rs} O′ (substE pc (withSplits pc (snd st1)) t) in-here))
                    (substV (SP K) t (t-input TT) (t-ty TT) ht))
             (ArgsM.args-ok (SP K) args avs TA (λ y i → call-cls {asg} {st1} {t} {c} {args} {rs} O′ y (in-there i)) hs)
             (subst₂ (λ gs vs → cut Wd′ tv gs vs c σ₂ tr)
                     (sym (cong (λ z → callRegs (sigAt (lcSigs cfg) tv) z avs) (argRegs-subst pc (withSplits pc (snd st1)) args)))
                     (sym (cong (λ z → callVals (sigAt (lcSigs cfg) tv) (regs σ₂) z avs) (argRegs-subst pc (withSplits pc (snd st1)) args)))
               (subst (λ vs → cut Wd′ tv (callGs cfg tv args avs) vs c σ₂ tr) (vals-real CO {σ₁} {σ₂} (r-real K) tv args avs)
                      (c-cut CO (args-nf-gs CO tv args avs AN) (r-mem K) (r-real K) (r-ok₂ K) k)))

  -- Copies, then the call cut inside, then copies never reached.
  cut-fin2 : ∀ {σ₂ σm tr} {pre zs rz base sb : List Stmt} {s′ : Stmt}
           → O.Exec σ₂ (reverse zs) σm [] → O.Cut1 σm s′ tr
           → sb ≡ rz ++ˡ (s′ ∷ pre) → pre ≡ zs ++ˡ base
           → Σ (List Stmt) (λ z → (sb ≡ z ++ˡ base) × O.ExecCut σ₂ (reverse z) tr)
  cut-fin2 {σ₂} {tr = tr} {zs = zs} {rz} {base} {s′ = s′} r k e₁ e₂ =
    rz ++ˡ (s′ ∷ zs) ,
    trans e₁ (trans (cong (λ w → rz ++ˡ (s′ ∷ w)) e₂) (sym (++-assoc rz (s′ ∷ zs) base))) ,
    subst (λ l → O.ExecCut σ₂ l tr) (sym (trans (reverse-++ rz (s′ ∷ zs)) (cong (_++ˡ reverse rz) (unfold-reverse s′ zs))))
          (cut-++ʳ (exec-cut-++ r (cHere k)))

  cut-g : ∀ (CO : CallOK) {asg σ₁ σ₂ t c args rs tv avs tr} (sa : State) (TT : Typed t) (TA : ∀ e → In e (HP.map argVal args) → Typed e) (AN : ArgsNF (HP.map argReg args))
        → ev σ₁ t ≡ just tv → evalAll σ₁ (HP.map argVal args) ≡ just avs
        → OutOK asg (fst (stepCallCh pc (changedOf pc c rs) sa t c args rs))
        → cut Wd tv (callGs cfg tv args avs) (callGv cfg (regs σ₁) tv args avs) c σ₁ tr
        → Σ (Grew asg σ₁ σ₂ sa (keep pc (fst sa) (snd sa) (filterWithKeyNM (survive (changedOf pc c rs)) (snd sa))))
            (λ _ → KB "" (snd sa) (survQ (changedOf pc c rs)) (keep pc (fst sa) (snd sa) (filterWithKeyNM (survive (changedOf pc c rs)) (snd sa))))
        → Σ (List Stmt) (λ z → (fst (stepCallCh pc (changedOf pc c rs) sa t c args rs) ≡ z ++ˡ fst sa) × O.ExecCut σ₂ (reverse z) tr)
  cut-g CO {asg} {t = t} {c} {args} {rs} sa TT TA AN ht hs O k (g , kb) =
    cut-fin2 (Grew′.ran g)
      (call-cut1 CO (Grew′.kept g) TT TA AN ht hs (out-suf {asg} (call-suf (changedOf pc c rs) _) O) k)
      (proj₂ (call-suf (changedOf pc c rs)
                (callCore (changedOf pc c rs) t c args rs (keep pc (fst sa) (snd sa) (filterWithKeyNM (survive (changedOf pc c rs)) (snd sa))))))
      (Grew′.shape g)

  -- A statement cut inside: a call.
  step-cut : ∀ (CO : CallOK) {asg σ₁ σ₂ tr} (sa : State) (s : Stmt) → Keeps asg (snd sa) σ₁ σ₂ → StmtIn asg s
           → Cut1 σ₁ s tr → OutOK asg (fst (step pc sa s))
           → Σ (List Stmt) (λ z → (fst (step pc sa s) ≡ z ++ˡ fst sa) × O.ExecCut σ₂ (reverse z) tr)
  step-cut CO {asg} sa .(Call _ _ _ _) K (TT , TA , _ , AN , _) (xCallCut {t = t} {c} {args} {rs} ht hs k) O =
    cut-g CO {asg} sa TT TA AN ht hs O k
      (keepBut-kb "" sa (survQ (changedOf pc c rs)) (surv-resp (changedOf pc c rs)) K
         (out-suf {asg} (callAfter-suf (changedOf pc c rs) t c args rs (keep pc (fst sa) (snd sa) (filterWithKeyNM (survive (changedOf pc c rs)) (snd sa)))) O))

  cut-here : ∀ {σ₂ tr} {a b c : List Stmt} → Suf b c → Σ (List Stmt) (λ z → (b ≡ z ++ˡ a) × O.ExecCut σ₂ (reverse z) tr)
           → Σ (List Stmt) (λ z → (c ≡ z ++ˡ a) × O.ExecCut σ₂ (reverse z) tr)
  cut-here {σ₂} {tr} {a} (zr , e₁) (z , e₂ , q) =
    zr ++ˡ z , trans e₁ (trans (cong (zr ++ˡ_) e₂) (sym (++-assoc zr z a))) ,
    subst (λ l → O.ExecCut σ₂ l tr) (sym (reverse-++ zr z)) (cut-++ʳ q)

  cut-there : ∀ {asg σ₁′ σ₂ tr tr′ sa sb} {c : List Stmt} → (S1 : Sim asg σ₁′ σ₂ tr sa sb)
            → Σ (List Stmt) (λ z → (c ≡ z ++ˡ fst sb) × O.ExecCut (after S1) (reverse z) tr′)
            → Σ (List Stmt) (λ z → (c ≡ z ++ˡ fst sa) × O.ExecCut σ₂ (reverse z) (tr ++ˡ tr′))
  cut-there {σ₂ = σ₂} {tr} {tr′} {sa} (sim z₁ s₁ a₁ r₁ k₁) (z₂ , e₂ , q₂) =
    z₂ ++ˡ z₁ , trans e₂ (trans (cong (z₂ ++ˡ_) s₁) (sym (++-assoc z₂ z₁ (fst sa)))) ,
    subst (λ l → O.ExecCut σ₂ l (tr ++ˡ tr′)) (sym (reverse-++ z₂ z₁)) (exec-cut-++ r₁ q₂)

  mutual
    -- Statements cut inside one: what propagation gives of them, cut alike.
    steps-cut : ∀ (CO : CallOK) {asg σ₁ σ₂ tr} (sa : State) (ss : List Stmt) → Keeps asg (snd sa) σ₁ σ₂
              → (∀ s → In s ss → StmtIn asg s) → ExecCut σ₁ ss tr → OutOK asg (fst (foldl (step pc) sa ss))
              → Σ (List Stmt) (λ z → (fst (foldl (step pc) sa ss) ≡ z ++ˡ fst sa) × O.ExecCut σ₂ (reverse z) tr)
    steps-cut CO {asg} sa (s ∷ ss) K I (cHere k) O =
      cut-here (foldl-suf (step pc) step-suf (step pc sa s) ss)
        (step-cut CO sa s K (I s in-here) k (out-suf {asg} (foldl-suf (step pc) step-suf (step pc sa s) ss) O))
    steps-cut CO {asg} sa (s ∷ ss) K I (cThere x xs) O =
      cuts-c CO sa s ss I xs O (step-sim CO sa s K (I s in-here) x (out-suf {asg} (foldl-suf (step pc) step-suf (step pc sa s) ss) O))

    cuts-c : ∀ (CO : CallOK) {asg σ₁′ σ₂ tr tr′} (sa : State) (s : Stmt) (ss : List Stmt)
           → (∀ s′ → In s′ (s ∷ ss) → StmtIn asg s′) → ExecCut σ₁′ ss tr′ → OutOK asg (fst (foldl (step pc) (step pc sa s) ss))
           → Sim asg σ₁′ σ₂ tr sa (step pc sa s)
           → Σ (List Stmt) (λ z → (fst (foldl (step pc) (step pc sa s) ss) ≡ z ++ˡ fst sa) × O.ExecCut σ₂ (reverse z) (tr ++ˡ tr′))
    cuts-c CO sa s ss I xs O S1 = cut-there S1 (steps-cut CO (step pc sa s) ss (kept S1) (λ s′ i → I s′ (in-there i)) xs O)
