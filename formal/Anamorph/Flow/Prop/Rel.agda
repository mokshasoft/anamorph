-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Prop, which agda2hs compiles.)
--
-- What propagation keeps: the state the code runs
-- in (the first) and the state what propagation gives runs in (the second).
--
-- What propagation gives writes no virtual register (a flag, a mode): it
-- reads each through a binding, or a variable a flag is copied to (a fresh
-- name: flagVar of a name, or that and "_was"). So the two states agree on
-- the other registers and on memory, and on the virtual registers the
-- function never assigns; a binding holds in the second state with the
-- virtual registers of the first (the hybrid: what is given never reads
-- one the function assigns, so on what it reads the hybrid is the second);
-- and a flag not bound is in its variable.
module Anamorph.Flow.Prop.Rel where

open import Data.Nat.Base using (ℕ)
open import Haskell.Prelude hiding (Eq; _>>=_; map; Maybe; Just; Nothing; _,_; _×_; _,_,_)
open import Haskell.Prim using (magic)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _,_; _×_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (sym; cong; trans; subst)
import Haskell.Prim.Maybe as HM
import Haskell.Prelude as HP

open import Anamorph.IR.Expr
open import Anamorph.IR.Eval
open import Anamorph.IR.Typing using (bits; _∶_)
open import Anamorph.IR.Stmt using (namesE)
open import Anamorph.Word using (mod2)
open import Anamorph.Flow.Target using (LiveCfg)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Ends using (SameMem)
open import Anamorph.Flow.Sem.Eval
open import Anamorph.Flow.Prop
open import Anamorph.Flow.Prop.Subst
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws
open import Anamorph.Prim.Names.Member using (_∈N_)
open import Anamorph.Prim.Names.NameMaps using (Has; lookup-has)

-- ---------------------------------------------------------------------------
-- The registers an expression reads, by name

-- A register of a list with that name.
Named : List Reg → String → Set
Named rs n = Σ Reg (λ r → r ∈R rs × regName r ≡ n)

lift-named : ∀ {xs ys : List Reg} {n : String} → (∀ {r} → r ∈R xs → r ∈R ys) → Named xs n → Named ys n
lift-named f (r , i , e) = r , f i , e

one-is : ∀ (q r : String) → q ≡ r ⊎ q ∈N [] → q ≡ r
one-is q r (inj₁ e) = e

mutual
  regs-in : ∀ (e : Expr) (n : String) → n ∈N namesE e → Named (regsOf e) n
  regs-in (Const w k)   n ()
  regs-in (RegE r)      n t = r , here , sym (one-is n (regName r) (∈-∷ n (regName r) [] t))
  regs-in (MemE w a)    n t = regs-in a n t
  regs-in (Bin o a b)   n t = regs-in2 a b n (∈-union n (namesE a) (namesE b) t)
  regs-in (Shift o a b) n t = regs-in2 a b n (∈-union n (namesE a) (namesE b) t)
  regs-in (Rel o a b)   n t = regs-in2 a b n (∈-union n (namesE a) (namesE b) t)
  regs-in (Logic o a b) n t = regs-in2 a b n (∈-union n (namesE a) (namesE b) t)
  regs-in (Not a)       n t = regs-in a n t
  regs-in (Un o a)      n t = regs-in a n t
  regs-in (ZExt w a)    n t = regs-in a n t
  regs-in (SExt w a)    n t = regs-in a n t
  regs-in (Trunc w a)   n t = regs-in a n t
  regs-in (Sel c a b)   n t = regs-in3 c a b n (∈-union n (namesE c) (namesE a ++ namesE b) t)
  regs-in (Unk w s)     n ()

  regs-in2 : ∀ (a b : Expr) (n : String) → n ∈N namesE a ⊎ n ∈N namesE b → Named (regsOf a ++ regsOf b) n
  regs-in2 a b n (inj₁ t) = lift-named ∈R-++ˡ (regs-in a n t)
  regs-in2 a b n (inj₂ t) = lift-named (∈R-++ʳ (regsOf a)) (regs-in b n t)

  regs-in3 : ∀ (c a b : Expr) (n : String) → n ∈N namesE c ⊎ n ∈N (namesE a ++ namesE b) → Named (regsOf c ++ regsOf a ++ regsOf b) n
  regs-in3 c a b n (inj₁ t) = lift-named (in1 (regsOf c) (regsOf a) (regsOf b)) (regs-in c n t)
  regs-in3 c a b n (inj₂ t) = regs-in3′ c a b n (∈-union n (namesE a) (namesE b) t)

  regs-in3′ : ∀ (c a b : Expr) (n : String) → n ∈N namesE a ⊎ n ∈N namesE b → Named (regsOf c ++ regsOf a ++ regsOf b) n
  regs-in3′ c a b n (inj₁ t) = lift-named (in2 (regsOf c) (regsOf a) (regsOf b)) (regs-in a n t)
  regs-in3′ c a b n (inj₂ t) = lift-named (in3 (regsOf c) (regsOf a) (regsOf b)) (regs-in b n t)

-- ---------------------------------------------------------------------------
-- The relation

-- A string ends with what is appended to it.
||-l′ : ∀ (a : Bool) {b : Bool} → a ≡ True → (a || b) ≡ True
||-l′ True _ = refl

||-r′ : ∀ (a : Bool) {b : Bool} → b ≡ True → (a || b) ≡ True
||-r′ True  _ = refl
||-r′ False h = h

T≢F′ : True ≡ False → ⊥
T≢F′ ()

ends-++ : ∀ (x s : String) → endsWith s (x ++ s) ≡ True
ends-++ []       []       = eqS-refl []
ends-++ []       (c ∷ cs) = ||-l′ ((c ∷ cs) == (c ∷ cs)) (eqS-refl (c ∷ cs))
ends-++ (c ∷ cs) s        = ||-r′ (s == (c ∷ cs ++ s)) (ends-++ cs s)

module Rels (cfg : LiveCfg) (pc : PropCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) where
  open RegFile RF

  ev : St → Expr → Maybe Nat
  ev σ e = Meaning.eval (mach F σ) e

  -- The names propagation makes: a variable a name is copied to, and where
  -- its old value is saved.
  Fresh : String → Set
  Fresh n = Σ String (λ k → n ≡ flagVar k ⊎ (n ≡ flagVar k ++ "_was" ⊎ n ≡ retName k))

  -- A name propagation makes has their shape: one that has not is the
  -- program's own.
  fresh-shaped : ∀ n → Fresh n → freshShaped n ≡ True
  fresh-shaped n (k , inj₁ refl)        = ||-l′ (endsWith "_" (flagVar k)) (ends-++ (HP.map (λ c → if c == '.' then '_' else c) k) "_")
  fresh-shaped n (k , inj₂ (inj₁ refl)) = ||-r′ (endsWith "_" (flagVar k ++ "_was")) (||-l′ (endsWith "_was" (flagVar k ++ "_was")) (ends-++ (flagVar k) "_was"))
  fresh-shaped n (k , inj₂ (inj₂ refl)) = ||-r′ (endsWith "_" (retName k)) (||-r′ (endsWith "_was" (retName k)) (ends-++ (flagVar k) "_ret"))

  not-shaped : ∀ n → freshShaped n ≡ False → Fresh n → ⊥
  not-shaped n f h = T≢F′ (trans (sym (fresh-shaped n h)) f)

  -- A register's copies are not where a flag is copied after a call: what
  -- is asked of the names of the code's registers.
  NoRet : String → Set
  NoRet n = ∀ b → (flagVar n ≡ retName b → ⊥) × (flagVar n ++ "_was" ≡ retName b → ⊥)

  -- The second state, with the virtual registers of the first.
  hyb : St → St → St
  hyb σ₁ σ₂ = st (λ n → if pcVirtual pc n then regs σ₁ n else regs σ₂ n) (bytes σ₂)

  -- A flag's register has the width the register model gives the flag.
  FlagW : String → Reg → Set
  FlagW k r = ∀ q → keptFlag pc k ≡ True → pcRegAt pc k ≡ HM.Just q → regW r ≡ regW q

  -- A flag in its variable, read at its width.
  InVar : St → St → String → Reg → Set
  InVar σ₁ σ₂ k q = mod2 (bits (regW q)) (regs σ₂ (flagVar k)) ≡ mod2 (bits (regW q)) (regs σ₁ k)

  -- A binding holds: its register, in the first state, has the value its
  -- expression has in the hybrid.
  record BindOK (k : String) (b : Bind) (σ₁ σ₂ : St) : Set where
    constructor bind-ok
    field
      b-key : regName (bReg b) ≡ k
      b-nf  : Fresh k → ⊥
      b-nr  : NoRet k
      b-ty  : bVal b ∶ regW (bReg b)
      b-w   : FlagW k (bReg b)
      b-val : ev (hyb σ₁ σ₂) (bVal b) ≡ ev σ₁ (RegE (bReg b))
      b-fit : Fits (bReg b)
  open BindOK public

  -- asg: the virtual registers the function assigns. A flag not bound is
  -- in its variable, but where P says (a call's flags, until copied).
  record Keeps′ (P : String → Set) (asg : List String) (env : Env) (σ₁ σ₂ : St) : Set where
    constructor keeps
    field
      r-mem  : SameMem σ₁ σ₂
      r-ok₁  : Ok (regs σ₁)
      r-ok₂  : Ok (regs σ₂)
      r-real : ∀ n → pcVirtual pc n ≡ False → (Fresh n → ⊥) → regs σ₁ n ≡ regs σ₂ n
      r-unas : ∀ n → pcVirtual pc n ≡ True → elem n asg ≡ False → regs σ₁ n ≡ regs σ₂ n
      r-bind : ∀ k b → Has k b env → BindOK k b σ₁ σ₂
      r-flag : ∀ k q → keptFlag pc k ≡ True → pcRegAt pc k ≡ HM.Just q → lookupNM k env ≡ HM.Nothing → InVar σ₁ σ₂ k q ⊎ P k
  open Keeps′ public

  NoP : String → Set
  NoP _ = ⊥

  Keeps : List String → Env → St → St → Set
  Keeps = Keeps′ NoP

  -- What a lookup finds holds.
  r-look : ∀ {P asg env σ₁ σ₂} → Keeps′ P asg env σ₁ σ₂ → ∀ k b → lookupNM k env ≡ HM.Just b → BindOK k b σ₁ σ₂
  r-look {env = env} R k b h = r-bind R k b (lookup-has k env b h)

  -- An expression what is given may hold: it reads no virtual register
  -- the function assigns.
  Clean : List String → Expr → Set
  Clean asg e = ∀ r → r ∈R regsOf e → elem (regName r) asg ≡ False

  hyb-name : ∀ {P asg env σ₁ σ₂} → Keeps′ P asg env σ₁ σ₂ → (n : String) → elem n asg ≡ False
           → pcVirtual pc n ≡ True ⊎ pcVirtual pc n ≡ False → regs σ₂ n ≡ regs (hyb σ₁ σ₂) n
  hyb-name R n f (inj₁ v) = trans (sym (r-unas R n v f)) (sym (if-T v))
  hyb-name R n f (inj₂ v) = sym (if-F v)

  hyb-named : ∀ {P asg env σ₁ σ₂} → Keeps′ P asg env σ₁ σ₂ → (e : Expr) → Clean asg e → (n : String)
            → Named (regsOf e) n → regs σ₂ n ≡ regs (hyb σ₁ σ₂) n
  hyb-named R e c n (r , i , refl) = hyb-name R (regName r) (c r i) (bool (pcVirtual pc (regName r)))

  -- On what is given, the hybrid is the second state.
  hyb-same : ∀ {P asg env σ₁ σ₂} → Keeps′ P asg env σ₁ σ₂ → (e : Expr) → Clean asg e → ev σ₂ e ≡ ev (hyb σ₁ σ₂) e
  hyb-same {σ₁ = σ₁} {σ₂ = σ₂} R e c = eval-same F σ₂ (hyb σ₁ σ₂) (λ a → refl) e (λ n t → hyb-named R e c n (regs-in e n t))
