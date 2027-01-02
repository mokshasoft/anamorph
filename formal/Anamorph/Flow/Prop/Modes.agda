-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Prop, which agda2hs compiles.)
--
-- Propagation as it runs (Prop.agda's propagateModes): where its checks
-- hold, propagation of the model as it is; where they do not, propagation
-- of the model with its modes real registers, under its own checks. Each
-- is propagation's theorem (Theorem), of the one model or of the other:
-- the same calls, and ends alike.
module Anamorph.Flow.Prop.Modes where

open import Data.Nat.Base using (ℕ)
open import Haskell.Prelude using (_≡_; Bool; True; False; if_then_else_; _&&_; all; Integer; List)
import Haskell.Prim.Maybe as HM
import Haskell.Prelude as HP
open import Data.Product.Base using (Σ; _,_; _×_)
open import Relation.Binary.PropositionalEquality using (sym; subst)
open import Anamorph.IR.Expr using (Reg; regName)
open import Anamorph.IR.Stmt using (Block)
open import Anamorph.Flow.Target using (lcMachine; LiveCfg)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Sem using (Floats; RegFile; World; St)
open import Anamorph.Flow.Sem.Graph using (Final; module Graph)
open import Anamorph.Flow.Prop renaming (subst to substE)
open import Anamorph.Flow.Prop.Rel using (module Rels)
open import Anamorph.Flow.Prop.Copy using (module Copy)
open import Anamorph.Flow.Prop.Assign using (Links)
open import Anamorph.Flow.Prop.BlockSim using (module BlockSim)
open import Anamorph.Flow.Prop.Stmts using (module Stmts)
open import Anamorph.Flow.Prop.Splits using (module Splits)
open import Anamorph.Flow.Prop.Theorem using (module Theorem)
open import Anamorph.Prim.Names using (AddrMap; emptyNM)
open import Anamorph.Prim.Names.Laws using (if-T; if-F)
open import Anamorph.Prim.Names.NameMaps using (Has)

module Modes (cfg : LiveCfg) (pc : PropCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd Wd′ : World)
             (FO : FloatsOK cfg F) (pm : pcMachine pc ≡ lcMachine cfg)
             (n-reg : ∀ n r → pcRegAt pc n ≡ HM.Just r → regName r ≡ n)
             -- the model as it is
             (FK : Copy.FreshOK cfg pc F RF Wd′) (LK : Links cfg pc)
             (n-rnf : ∀ n r → pcRegAt pc n ≡ HM.Just r → Rels.Fresh cfg pc F RF n → HP.⊥)
             (n-rnr : ∀ n r → pcRegAt pc n ≡ HM.Just r → Rels.NoRet cfg pc F RF n)
             -- the model with its modes real registers
             (FK′ : Copy.FreshOK cfg (modesReal pc) F RF Wd′) (LK′ : Links cfg (modesReal pc))
             (n-rnf′ : ∀ n r → pcRegAt pc n ≡ HM.Just r → Rels.Fresh cfg (modesReal pc) F RF n → HP.⊥)
             (n-rnr′ : ∀ n r → pcRegAt pc n ≡ HM.Just r → Rels.NoRet cfg (modesReal pc) F RF n) where

  private
    pc′ : PropCfg
    pc′ = modesReal pc

  module T  = Theorem cfg pc F RF Wd Wd′ FK FO pm LK n-reg n-rnf n-rnr
  module T′ = Theorem cfg pc′ F RF Wd Wd′ FK′ FO pm LK′ n-reg n-rnf′ n-rnr′
  module R  = Rels cfg pc F RF
  module R′ = Rels cfg pc′ F RF
  module B  = BlockSim cfg pc F RF Wd Wd′ FK FO pm (Splits.splits-ok cfg pc F RF LK n-reg n-rnf n-rnr (Copy.reg-fit FK)) LK
  module B′ = BlockSim cfg pc′ F RF Wd Wd′ FK′ FO pm (Splits.splits-ok cfg pc′ F RF LK′ n-reg n-rnf′ n-rnr′ (Copy.reg-fit FK′)) LK′
  module S  = Stmts cfg pc F RF Wd Wd′ FK FO pm (Splits.splits-ok cfg pc F RF LK n-reg n-rnf n-rnr (Copy.reg-fit FK)) LK
  module S′ = Stmts cfg pc′ F RF Wd Wd′ FK′ FO pm (Splits.splits-ok cfg pc′ F RF LK′ n-reg n-rnf′ n-rnr′ (Copy.reg-fit FK′)) LK′
  open Graph cfg F RF Wd using (Runs)
  module OG = Graph cfg F RF Wd′

  -- Where the checks of the model as it is hold.
  modes-first : ∀ (CO : S.CallOK) (entry : Integer) (seeds : AddrMap Env) (bs : List Block) {σ₁ σ₂ e fin}
              → T.Fn.Checks CO entry seeds bs
              → (∀ k b → Has k b (modesAtCalls pc) → R.BindOK k b σ₁ σ₂)
              → R.Keeps (assigned pc bs) emptyNM σ₁ σ₂ → B.InvF σ₁ σ₂ → Runs bs entry σ₁ e fin
              → Σ Final (λ fin₂ → OG.Runs (propagateModes pc entry seeds bs) entry σ₂ e fin₂ × T.Fn.PMatch CO entry seeds bs fin fin₂)
  modes-first CO entry seeds bs {σ₂ = σ₂} {e} {fin} C MA K I r =
    subst (λ z → Σ Final (λ f → OG.Runs z entry σ₂ e f × T.Fn.PMatch CO entry seeds bs fin f))
          (sym (if-T (T.Fn.checked-true CO entry seeds bs C)))
          (T.Fn.propagate-all-sim CO entry seeds bs C MA K I r)

  -- Where they do not, and those of the model with its modes real do.
  modes-retry : ∀ (CO′ : S′.CallOK) (entry : Integer) (seeds : AddrMap Env) (bs : List Block) {σ₁ σ₂ e fin}
              → (widthsOK pc bs && modesOK pc (assigned pc bs) entry bs seeds
                   && all (cleanOut pc (assigned pc bs)) (propagateAll pc entry seeds bs)) ≡ False
              → T′.Fn.Checks CO′ entry seeds bs
              → (∀ k b → Has k b (modesAtCalls pc′) → R′.BindOK k b σ₁ σ₂)
              → R′.Keeps (assigned pc′ bs) emptyNM σ₁ σ₂ → B′.InvF σ₁ σ₂ → Runs bs entry σ₁ e fin
              → Σ Final (λ fin₂ → OG.Runs (propagateModes pc entry seeds bs) entry σ₂ e fin₂ × T′.Fn.PMatch CO′ entry seeds bs fin fin₂)
  modes-retry CO′ entry seeds bs {σ₂ = σ₂} {e} {fin} f C MA K I r =
    subst (λ z → Σ Final (λ g → OG.Runs z entry σ₂ e g × T′.Fn.PMatch CO′ entry seeds bs fin g))
          (sym (if-F f))
          (T′.Fn.propagate-checked-sim CO′ entry seeds bs C MA K I r)
