-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Prop, which agda2hs compiles.)
--
-- An expression substituted from the bindings and simplified (Prop.agda's
-- subst) has in the hybrid the value it had in the first state, and its
-- type (plan 0.16, section 3).
module Anamorph.Flow.Prop.Values where

open import Data.Nat.Base using (ℕ)
open import Haskell.Prelude hiding (Eq; _>>=_; map; Maybe; Just; Nothing; _,_; _×_; _,_,_)
open import Haskell.Prim using (magic)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (sym; cong; cong₂; trans; subst)
import Haskell.Prim.Maybe as HM
open import Haskell.Data.Maybe using (fromMaybe)

open import Anamorph.IR.Expr
open import Anamorph.IR.Eval
open import Anamorph.IR.EvalI using (MachineI)
open import Anamorph.IR.EvalI.Closed using (ClosedAgree; floats-closed)
open import Anamorph.IR.Typing using (bits; _∶_; tReg)
open import Anamorph.IR.Range using (widthOf-sound)
open import Anamorph.IR.Simplify using (simplifyT)
open import Anamorph.IR.Simplify.Typing using (eqW-sound; simplifyT-t)
open import Anamorph.IR.Simplify.Value.Base using (run)
import Anamorph.IR.Simplify.Value as V
open import Anamorph.Word using (mod2)
open import Anamorph.Flow.Live using (LiveCfg; lcMachine)
open import Anamorph.Flow.Live.Parts using (FloatsOK; fl; fa)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Eval
open import Anamorph.Flow.Prop renaming (subst to substE)
open import Anamorph.Flow.Prop.Subst
open import Anamorph.Flow.Prop.Rel
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws

module PropValues (cfg : LiveCfg) (pc : PropCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg)
              (FO : FloatsOK cfg F) (pm : pcMachine pc ≡ lcMachine cfg) where
  open RegFile RF
  open Rels cfg pc F RF

  CA : ∀ σ → ClosedAgree (mach F σ) (pcMachine pc)
  CA σ = subst (ClosedAgree (mach F σ)) (sym pm) (floats-closed (mach F σ) (lcMachine cfg) (fa FO σ))

  -- What a register is given, and what is asked of it.
  given : Env → Reg → Expr
  given env r = val (λ x → lookupE x env) r

  record PtOK (σ₁ σ₂ : St) (r : Reg) (x : Expr) : Set where
    constructor pt-ok
    field
      p-w : widthOf x ≡ regW r
      p-t : x ∶ regW r
      p-v : ev (hyb σ₁ σ₂) x ≡ ev σ₁ (RegE r)
  open PtOK public

  -- A register the code reads: no name propagation makes.
  Input : Expr → Set
  Input e = ∀ r → r ∈R regsOf e → Fresh (regName r) → ⊥

  -- Not bound: the register itself, in the hybrid as in the first state.
  hyb-reg : ∀ (σ₁ σ₂ : St) (n : String) → (Fresh n → ⊥) → (∀ m → pcVirtual pc m ≡ False → (Fresh m → ⊥) → regs σ₁ m ≡ regs σ₂ m)
          → pcVirtual pc n ≡ True ⊎ pcVirtual pc n ≡ False → regs (hyb σ₁ σ₂) n ≡ regs σ₁ n
  hyb-reg σ₁ σ₂ n nf re (inj₁ v) = if-T v
  hyb-reg σ₁ σ₂ n nf re (inj₂ v) = trans (if-F v) (sym (re n v nf))

  unbound : ∀ {asg env σ₁ σ₂} → Keeps asg env σ₁ σ₂ → (r : Reg) → (Fresh (regName r) → ⊥) → PtOK σ₁ σ₂ r (RegE r)
  unbound {σ₁ = σ₁} {σ₂ = σ₂} K r nf =
    pt-ok refl tReg (cong (λ z → just (mod2 (bits (regW r)) z)) (hyb-reg σ₁ σ₂ (regName r) nf (r-real K) (bool (pcVirtual pc (regName r)))))

  -- Bound at its width: what the binding holds.
  bound′ : ∀ {σ₁ σ₂} (r : Reg) (b : Bind) → BindOK (regName r) b σ₁ σ₂ → regW r ≡ regW (bReg b) → PtOK σ₁ σ₂ r (bVal b)
  bound′ {σ₁ = σ₁} r b B w =
    pt-ok (trans (widthOf-sound (b-ty B)) (sym w))
          (subst (bVal b ∶_) (sym w) (b-ty B))
          (trans (b-val B) (cong₂ (λ u n → just (mod2 (bits u) (regs σ₁ n))) (sym w) (b-key B)))

  -- What lookupE gives a register, by what the environment has for its name.
  at-ok : ∀ {asg env σ₁ σ₂} → Keeps asg env σ₁ σ₂ → (r : Reg) → (Fresh (regName r) → ⊥)
        → (m : HM.Maybe Bind) → lookupNM (regName r) env ≡ m → PtOK σ₁ σ₂ r (fromMaybe (RegE r) (lookupAt r m))
  at-w : ∀ {asg env σ₁ σ₂} → Keeps asg env σ₁ σ₂ → (r : Reg) → (Fresh (regName r) → ⊥) → (b : Bind)
       → lookupNM (regName r) env ≡ HM.Just b → eqW (regW r) (regW (bReg b)) ≡ True ⊎ eqW (regW r) (regW (bReg b)) ≡ False
       → PtOK σ₁ σ₂ r (fromMaybe (RegE r) (lookupAt r (HM.Just b)))
  at-ok K r nf HM.Nothing  eq = unbound K r nf
  at-ok K r nf (HM.Just b) eq = at-w K r nf b eq (bool (eqW (regW r) (regW (bReg b))))
  at-w K r nf b eq (inj₁ t) =
    subst (λ z → PtOK _ _ r (fromMaybe (RegE r) z)) (sym (if-T t)) (bound′ r b (r-look K (regName r) b eq) (eqW-sound (regW r) (regW (bReg b)) t))
  at-w K r nf b eq (inj₂ f) = subst (λ z → PtOK _ _ r (fromMaybe (RegE r) z)) (sym (if-F f)) (unbound K r nf)

  pt : ∀ {asg env σ₁ σ₂} → Keeps asg env σ₁ σ₂ → (r : Reg) → (Fresh (regName r) → ⊥) → PtOK σ₁ σ₂ r (given env r)
  pt {env = env} K r nf = at-ok K r nf (lookupNM (regName r) env) refl

  -- -------------------------------------------------------------------------
  -- Substituted and simplified

  substT : ∀ {asg env σ₁ σ₂ w} → Keeps asg env σ₁ σ₂ → (e : Expr) → Input e → e ∶ w → substE pc env e ∶ w
  substT {env = env} {σ₂ = σ₂} K e inp te =
    simplifyT-t (mach F σ₂) (pcMachine pc) (CA σ₂) (substWith (λ x → lookupE x env) e)
      (subst-t (λ x → lookupE x env) e te (λ r t → p-t (pt K r (inp r t))))

  substV : ∀ {asg env σ₁ σ₂ w v} → Keeps asg env σ₁ σ₂ → (e : Expr) → Input e → e ∶ w
         → ev σ₁ e ≡ just v → ev (hyb σ₁ σ₂) (substE pc env e) ≡ just v
  substV {env = env} {σ₁ = σ₁} {σ₂ = σ₂} K e inp te h =
    run (V.simplifyT-ok (mach F (hyb σ₁ σ₂)) (fl FO (hyb σ₁ σ₂)) (pcMachine pc) (CA (hyb σ₁ σ₂))
           (substWith (λ x → lookupE x env) e) (subst-t (λ x → lookupE x env) e te (λ r t → p-t (pt K r (inp r t)))))
        (trans (Values.eval-subst (λ x → lookupE x env) F σ₁ (hyb σ₁ σ₂) (r-mem K) e
                  (λ r t → p-w (pt K r (inp r t))) (λ r t → p-v (pt K r (inp r t))))
               h)
