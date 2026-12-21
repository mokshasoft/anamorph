-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Prop, which agda2hs compiles.)
--
-- A variable written (Prop.agda's writeVar: a flag's copy, or its value
-- saved) keeps what is given (plan 0.16, section 3): run in the second
-- state, x := e, with e what the flag's register holds in the first, leaves
-- the bindings that do not read x as they were and binds the flag to x.
module Anamorph.Flow.Prop.Copy where

open import Haskell.Prelude hiding (Eq; _>>=_; map; Maybe; Just; Nothing; _,_; _×_; _,_,_; _<_)
open import Haskell.Prim using (magic)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; _<_; _^_)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (sym; cong; cong₂; trans; subst)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
import Haskell.Prelude as HP

open import Anamorph.IR.Expr
open import Anamorph.IR.Eval
open import Anamorph.IR.Typing using (bits; _∶_; tReg)
open import Anamorph.IR.Stmt
open import Anamorph.Word using (mod2)
open import Anamorph.Word.Laws using (mod2-<)
open import Anamorph.Flow.Live using (LiveCfg; lcOverlaps)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Eval
open import Anamorph.Flow.Prop renaming (subst to substE)
open import Anamorph.Flow.Prop.Subst
open import Anamorph.Flow.Prop.Rel
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws
open import Anamorph.Prim.Names.NameMaps

-- A register named: its name is one of the names read.
∈R-elem : ∀ (r : Reg) (rs : List Reg) → r ∈R rs → elem (regName r) (HP.map regName rs) ≡ True
∈R-elem r (r ∷ rs) here      = ||-l (elem (regName r) (HP.map regName rs)) (eqS-refl (regName r))
∈R-elem r (s ∷ rs) (there t) = ||-r (regName r == regName s) (∈R-elem r rs t)

module Copy (cfg : LiveCfg) (pc : PropCfg) (F : Floats) (RF : RegFile cfg) (Wd : World) where
  open RegFile RF
  open Rels cfg pc F RF
  open Run cfg F RF Wd

  -- The names propagation makes: no virtual register, and a write of one
  -- changes it alone.
  record FreshOK : Set where
    field
      fresh-virtual : ∀ n → Fresh n → pcVirtual pc n ≡ False
      fresh-own     : ∀ n m → Fresh m → n ∈N lcOverlaps cfg m → n ≡ m
  open FreshOK public

  module _ (FK : FreshOK) where

    -- A name read by an expression that does not mention x is not x.
    not-x-named : ∀ (x : String) (e : Expr) (n : String) → mentions x e ≡ False → n ≡ x → Named (regsOf e) n → ⊥
    not-x-named x e n m eq (r , i , k) =
      T≢F (subst (λ z → elem z (HP.map regName (regsOf e)) ≡ True) (trans k eq) (∈R-elem r (regsOf e) i)) m

    not-x : ∀ (x : String) (e : Expr) (n : String) → mentions x e ≡ False → n ∈N namesE e → n ≡ x → ⊥
    not-x x e n m t eq = not-x-named x e n m eq (regs-in e n t)

    -- A write of a fresh variable: every other name as it was.
    other : ∀ (x : Reg) (v : ℕ) (σ : St) (n : String) → Fresh (regName x) → (n ≡ regName x → ⊥)
          → regs (setReg x v σ) n ≡ regs σ n
    other x v σ n fx ne = frame x v (regs σ) n (¬∈→∉ n (lcOverlaps cfg (regName x)) (λ t → ne (fresh-own FK n (regName x) fx t)))

    -- So in the hybrid.
    hyb-other : ∀ (x : Reg) (v : ℕ) (σ₁ σ₂ : St) (n : String) → Fresh (regName x) → (n ≡ regName x → ⊥)
              → pcVirtual pc n ≡ True ⊎ pcVirtual pc n ≡ False
              → regs (hyb σ₁ (setReg x v σ₂)) n ≡ regs (hyb σ₁ σ₂) n
    hyb-other x v σ₁ σ₂ n fx ne (inj₁ t) = trans (if-T t) (sym (if-T t))
    hyb-other x v σ₁ σ₂ n fx ne (inj₂ f) = trans (if-F f) (trans (other x v σ₂ n fx ne) (sym (if-F f)))

    -- A binding that does not read x keeps its value.
    keeps-value : ∀ (x : Reg) (v : ℕ) (σ₁ σ₂ : St) (e : Expr) → Fresh (regName x) → mentions (regName x) e ≡ False
                → ev (hyb σ₁ (setReg x v σ₂)) e ≡ ev (hyb σ₁ σ₂) e
    keeps-value x v σ₁ σ₂ e fx m =
      eval-same F (hyb σ₁ (setReg x v σ₂)) (hyb σ₁ σ₂) (λ a → refl) e
        (λ n t → hyb-other x v σ₁ σ₂ n fx (not-x (regName x) e n m t) (bool (pcVirtual pc n)))

    -- Fresh names are not virtual, so not the virtual names, nor the real ones.
    fresh-not-virtual : ∀ (n m : String) → pcVirtual pc n ≡ True → Fresh m → n ≡ m → ⊥
    fresh-not-virtual n m v fm refl = T≢F v (fresh-virtual FK m fm)

    fresh-not-real : ∀ (n m : String) → (Fresh n → ⊥) → Fresh m → n ≡ m → ⊥
    fresh-not-real n m nf fm refl = nf fm

    -- -----------------------------------------------------------------------
    -- x := e, then the binding of r to x

    record VarOK (asg : List String) (σ₁ σ₂ : St) (x : Reg) (e : Expr) (env′ : Env) : Set where
      constructor var-ok
      field
        after : St
        ran   : Exec σ₂ (Assign x e ∷ []) after []
        kept  : Keeps asg env′ σ₁ after

    fenv : Reg → Env → Env
    fenv x env = filterNM (λ w → not (bindMentions (regName x) w)) env

    Just≢Nothing : ∀ {B C : Set} {b : B} → HM.Just b ≡ HM.Nothing → C
    Just≢Nothing ()

    module WriteVar {asg : List String} {env : Env} {σ₁ σ₂ : St} (K : Keeps asg env σ₁ σ₂) (x r : Reg) (e : Expr)
             (fx : Fresh (regName x)) (wx : regW x ≡ regW r) (ce : Clean asg e)
             (hv : ev (hyb σ₁ σ₂) e ≡ ev σ₁ (RegE r))
             (ND : ∀ k b → Has k b env → (k == regName r) ≡ False → bindMentions (regName x) b ≡ True → pcVirtual pc k ≡ False)
             (nr : Fresh (regName r) → ⊥)
             (XS : ∀ j → keptFlag pc j ≡ True → flagVar j ≡ regName x → j ≡ regName r) where

      v : ℕ
      v = mod2 (bits (regW r)) (regs σ₁ (regName r))

      σ₂′ : St
      σ₂′ = setReg x v σ₂

      env′ : Env
      env′ = bind r (RegE x) (fenv x env)

      q : String HT.× Bind → Bool
      q kv = not (bindMentions (regName x) (HT.snd kv))

      lt : v < 2 ^ bits (regW x)
      lt = subst (λ w → v < 2 ^ bits w) (sym wx) (mod2-< (bits (regW r)) (regs σ₁ (regName r)))

      new-val : ev (hyb σ₁ σ₂′) (RegE x) ≡ ev σ₁ (RegE r)
      new-val = cong just (trans (cong (mod2 (bits (regW x))) (if-F (fresh-virtual FK (regName x) fx)))
                                 (write-read x v (regs σ₂) (r-ok₂ K) lt))

      new-bind : ∀ k b → HT._,_ k b ≡ HT._,_ (regName r) (MkBind r (RegE x)) → BindOK k b σ₁ σ₂′
      new-bind .(regName r) .(MkBind r (RegE x)) refl = bind-ok refl nr (subst (RegE x ∶_) wx tReg) new-val

      old-bind′ : ∀ k b → Has k b (fenv x env) → BindOK k b σ₁ σ₂ → BindOK k b σ₁ σ₂′
      old-bind′ k b h B =
        bind-ok (b-key B) (b-nf B) (b-ty B)
                (trans (keeps-value x v σ₁ σ₂ (bVal b) fx (not-T (in-filter-pass q (HT._,_ k b) env h))) (b-val B))

      old-bind : ∀ k b → Has k b (fenv x env) → BindOK k b σ₁ σ₂′
      old-bind k b h = old-bind′ k b h (r-bind K k b (in-filter q (HT._,_ k b) env h))

      bind-case : ∀ k b → HT._,_ k b ≡ HT._,_ (regName r) (MkBind r (RegE x)) ⊎ Has k b (fenv x env) → BindOK k b σ₁ σ₂′
      bind-case k b (inj₁ eq) = new-bind k b eq
      bind-case k b (inj₂ h)  = old-bind k b h

      all-bind : ∀ k b → Has k b env′ → BindOK k b σ₁ σ₂′
      all-bind k b h = bind-case k b (in-insert (HT._,_ k b) (regName r) (MkBind r (RegE x)) (fenv x env) h)

      -- A kept flag left unbound: unbound before, its copy not x.
      not-r : ∀ j → keptFlag pc j ≡ True → (j == regName r) ≡ False → flagVar j ≡ regName x → ⊥
      not-r j kf f eq = T≢F (subst (λ z → (j == z) ≡ True) (XS j kf eq) (eqS-refl j)) f

      sync-old : ∀ j (w : Reg) → (j == regName r) ≡ False → (m : HM.Maybe Bind) → lookupNM j env ≡ m
               → keptFlag pc j ≡ True → pcRegAt pc j ≡ HM.Just w → lookupNM j (fenv x env) ≡ HM.Nothing
               → mod2 (bits (regW w)) (regs σ₁ j) ≡ mod2 (bits (regW w)) (regs σ₂′ (flagVar j))
      sync-old j w f HM.Nothing  eq kf ra lf =
        trans (r-sync K j w kf ra eq) (cong (mod2 (bits (regW w))) (sym (other x v σ₂ (flagVar j) fx (not-r j kf f))))
      sync-old j w f (HM.Just b) eq kf ra lf =
        magic (T≢F (HT.fst (&&-T kf))
                   (ND j b (lookup-has j env b eq) f (not-F (lookup-filter-out q j env b eq lf))))

      sync-at : ∀ j (w : Reg) → (c : Bool) → (j == regName r) ≡ c → keptFlag pc j ≡ True → pcRegAt pc j ≡ HM.Just w
              → (if c then HM.Just (MkBind r (RegE x)) else lookupNM j (fenv x env)) ≡ HM.Nothing
              → mod2 (bits (regW w)) (regs σ₁ j) ≡ mod2 (bits (regW w)) (regs σ₂′ (flagVar j))
      sync-at j w True  c kf ra ln = Just≢Nothing ln
      sync-at j w False c kf ra ln = sync-old j w c (lookupNM j env) refl kf ra ln

      all-sync : ∀ j (w : Reg) → keptFlag pc j ≡ True → pcRegAt pc j ≡ HM.Just w → lookupNM j env′ ≡ HM.Nothing
               → mod2 (bits (regW w)) (regs σ₁ j) ≡ mod2 (bits (regW w)) (regs σ₂′ (flagVar j))
      all-sync j w kf ra ln =
        sync-at j w (j == regName r) refl kf ra (trans (sym (lookup-insert j (regName r) (MkBind r (RegE x)) (fenv x env))) ln)

      ok : VarOK asg σ₁ σ₂ x e env′
      ok = var-ok σ₂′ (xCons (xAssign (trans (hyb-same K e ce) hv)) xNil)
             (keeps (r-mem K) (r-ok₁ K) (write-ok x v (regs σ₂) (r-ok₂ K))
                    (λ n nv nf → trans (r-real K n nv nf) (sym (other x v σ₂ n fx (fresh-not-real n (regName x) nf fx))))
                    (λ n vt na → trans (r-unas K n vt na) (sym (other x v σ₂ n fx (fresh-not-virtual n (regName x) vt fx))))
                    all-bind all-sync)
