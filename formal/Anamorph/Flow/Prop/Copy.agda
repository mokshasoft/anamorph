-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Prop, which agda2hs compiles.)
--
-- A variable written (Prop.agda's writeVar: a flag's copy, or its value
-- saved) keeps what is given: run in the second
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
open import Anamorph.Flow.Target using (lcOverlaps; LiveCfg)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Ends using (SameMem)
open import Anamorph.Flow.Sem.Eval
open import Anamorph.Flow.Prop renaming (subst to substE)
open import Anamorph.Flow.Prop.Subst
open import Anamorph.Flow.Prop.Rel
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws
open import Anamorph.Prim.Names.Member using (_∈N_)
open import Anamorph.Prim.Names.NameMaps

-- A register named: its name is one of the names read.
∈R-elem : ∀ (r : Reg) (rs : List Reg) → r ∈R rs → elem (regName r) (HP.map regName rs) ≡ True
∈R-elem r (r ∷ rs) here      = ||-l (elem (regName r) (HP.map regName rs)) (eqS-refl (regName r))
∈R-elem r (s ∷ rs) (there t) = ||-r (regName r == regName s) (∈R-elem r rs t)

module Copy (cfg : LiveCfg) (pc : PropCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd : World) where
  open RegFile RF
  open Rels cfg pc F RF
  open Run cfg F RF Wd

  -- The names propagation makes: no virtual register, and a write of one
  -- changes it alone.
  record FreshOK : Set where
    field
      fresh-virtual : ∀ n → Fresh n → pcVirtual pc n ≡ False
      fresh-own     : ∀ n m → Fresh m → n ∈N lcOverlaps cfg m → n ≡ m
      -- a flag's variable is its own: no other name's, nor where a value
      -- is saved or a flag copied after a call
      flag-inj      : ∀ a b → keptFlag pc a ≡ True → flagVar a ≡ flagVar b → a ≡ b
      flag-was      : ∀ a b → keptFlag pc a ≡ True → flagVar a ≡ flagVar b ++ "_was" → ⊥
      flag-ret      : ∀ a b → keptFlag pc a ≡ True → flagVar a ≡ retName b → ⊥
      -- a write changes a flag, or a fresh name, only if it is the one written
      touched-flag  : ∀ k n → keptFlag pc k ≡ True → elem k (touched pc n) ≡ True → k ≡ n
      touched-fresh : ∀ m n → Fresh m → elem m (touched pc n) ≡ True → m ≡ n
      -- no kept flag is the empty name (keep passes it)
      kept-name : keptFlag pc "" ≡ False
      -- the names it makes fit as the register they are made of does, and
      -- a register it looks up by name fits (the function's widths)
      -- (of a name not its own)
      fresh-fit : ∀ r → Fits r → (Fresh (regName r) → ⊥) → Fits (wasReg r) × (Fits (flagReg r) × Fits (retReg r))
      reg-fit   : ∀ n r → pcRegAt pc n ≡ HM.Just r → Fits r
  open FreshOK public

  -- Not equal, by the comparison.
  ne-F : ∀ (k j : String) → (k == j) ≡ False → k ≡ j → ⊥
  ne-F k .k f refl = T≢F (eqS-refl k) f

  kept-virtual : ∀ (k : String) → keptFlag pc k ≡ True → pcVirtual pc k ≡ True
  kept-virtual k t = HT.fst (&&-T t)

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

    record VarOK (P : String → Set) (asg : List String) (σ₁ σ₂ : St) (x : Reg) (e : Expr) (env′ : Env) : Set where
      constructor var-ok
      field
        after : St
        ran   : Exec σ₂ (Assign x e ∷ []) after []
        kept  : Keeps′ P asg env′ σ₁ after
        v-frame : ∀ n → (n ≡ regName x → ⊥) → regs after n ≡ regs σ₂ n
        v-mem   : SameMem after σ₂

    fenv : Reg → Env → Env
    fenv x env = filterNM (λ w → not (bindMentions (regName x) w)) env

    Just≢Nothing : ∀ {B C : Set} {b : B} → HM.Just b ≡ HM.Nothing → C
    Just≢Nothing ()

    -- What a write of x for r asks: the names (rw, xk), and that no
    -- binding of a virtual register but r's reads x (else it is written out).
    record VarIn (env : Env) (x r : Reg) : Set where
      constructor var-in
      field
        rw : FlagW (regName r) r
        xk : ∀ k → keptFlag pc k ≡ True → flagVar k ≡ regName x → k ≡ regName r
        dn : ∀ k b → Has k b env → pcVirtual pc k ≡ True → (k ≡ regName r → ⊥) → bindMentions (regName x) b ≡ False

    module WriteVar {P : String → Set} {asg : List String} {env : Env} {σ₁ σ₂ : St} (K : Keeps′ P asg env σ₁ σ₂) (x r : Reg) (e : Expr)
             (fx : Fresh (regName x)) (wx : regW x ≡ regW r) (se : ev σ₂ e ≡ ev (hyb σ₁ σ₂) e)
             (hv : ev (hyb σ₁ σ₂) e ≡ ev σ₁ (RegE r))
             (nr : Fresh (regName r) → ⊥) (nr′ : NoRet (regName r)) (VI : VarIn env x r) (fit : Fits x) (fr : Fits r) where
      open VarIn VI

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
                                 (write-read x v (regs σ₂) (r-ok₂ K) fit lt))

      new-bind : ∀ k b → HT._,_ k b ≡ HT._,_ (regName r) (MkBind r (RegE x)) → BindOK k b σ₁ σ₂′
      new-bind .(regName r) .(MkBind r (RegE x)) refl = bind-ok refl nr nr′ (subst (RegE x ∶_) wx tReg) rw new-val fr

      old-bind′ : ∀ k b → Has k b (fenv x env) → BindOK k b σ₁ σ₂ → BindOK k b σ₁ σ₂′
      old-bind′ k b h B =
        bind-ok (b-key B) (b-nf B) (b-nr B) (b-ty B) (b-w B)
                (trans (keeps-value x v σ₁ σ₂ (bVal b) fx (not-T (in-filter-pass q (HT._,_ k b) env h))) (b-val B)) (b-fit B)

      old-bind : ∀ k b → Has k b (fenv x env) → BindOK k b σ₁ σ₂′
      old-bind k b h = old-bind′ k b h (r-bind K k b (in-filter q (HT._,_ k b) env h))

      bind-case : ∀ k b → HT._,_ k b ≡ HT._,_ (regName r) (MkBind r (RegE x)) ⊎ Has k b (fenv x env) → BindOK k b σ₁ σ₂′
      bind-case k b (inj₁ eq) = new-bind k b eq
      bind-case k b (inj₂ h)  = old-bind k b h

      all-bind : ∀ k b → Has k b env′ → BindOK k b σ₁ σ₂′
      all-bind k b h = bind-case k b (in-insert (HT._,_ k b) (regName r) (MkBind r (RegE x)) (fenv x env) h)

      -- A flag not bound after was not bound before, and its variable is not x.
      flag-var : ∀ k qr → keptFlag pc k ≡ True → (k == regName r) ≡ False → InVar σ₁ σ₂ k qr ⊎ P k → InVar σ₁ σ₂′ k qr ⊎ P k
      flag-var k qr kf ne (inj₁ iv) =
        inj₁ (trans (cong (mod2 (bits (regW qr))) (other x v σ₂ (flagVar k) fx (λ eq → ne-F k (regName r) ne (xk k kf eq)))) iv)
      flag-var k qr kf ne (inj₂ p) = inj₂ p

      flag-old : ∀ k qr → keptFlag pc k ≡ True → pcRegAt pc k ≡ HM.Just qr → (k == regName r) ≡ False
               → (m : HM.Maybe Bind) → lookupNM k env ≡ m → lookupNM k (fenv x env) ≡ HM.Nothing → InVar σ₁ σ₂′ k qr ⊎ P k
      flag-old k qr kf pq ne HM.Nothing  eq n = flag-var k qr kf ne (r-flag K k qr kf pq eq)
      flag-old k qr kf pq ne (HM.Just b) eq n =
        magic (T≢F (not-F (lookup-filter-out q k env b eq n)) (dn k b (lookup-has k env b eq) (kept-virtual k kf) (ne-F k (regName r) ne)))

      flag-at : ∀ k qr → keptFlag pc k ≡ True → pcRegAt pc k ≡ HM.Just qr → (c : Bool) → (k == regName r) ≡ c
              → (if c then HM.Just (MkBind r (RegE x)) else lookupNM k (fenv x env)) ≡ HM.Nothing → InVar σ₁ σ₂′ k qr ⊎ P k
      flag-at k qr kf pq True  c ()
      flag-at k qr kf pq False c n = flag-old k qr kf pq c (lookupNM k env) refl n

      all-flag : ∀ k qr → keptFlag pc k ≡ True → pcRegAt pc k ≡ HM.Just qr → lookupNM k env′ ≡ HM.Nothing → InVar σ₁ σ₂′ k qr ⊎ P k
      all-flag k qr kf pq n =
        flag-at k qr kf pq (k == regName r) refl (trans (sym (lookup-insert k (regName r) (MkBind r (RegE x)) (fenv x env))) n)

      ok : VarOK P asg σ₁ σ₂ x e env′
      ok = var-ok σ₂′ (xCons (xAssign (trans se hv) fit) xNil)
             (keeps (r-mem K) (r-ok₁ K) (write-ok x v (regs σ₂) (r-ok₂ K))
                    (λ n nv nf → trans (r-real K n nv nf) (sym (other x v σ₂ n fx (fresh-not-real n (regName x) nf fx))))
                    (λ n vt na → trans (r-unas K n vt na) (sym (other x v σ₂ n fx (fresh-not-virtual n (regName x) vt fx))))
                    all-bind all-flag)
             (λ n ne → other x v σ₂ n fx ne) (λ a → refl)
