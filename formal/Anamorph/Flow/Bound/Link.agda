-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- boundSwitches's step, for one function of the program (plan 0.16,
-- section 3, the whole program, item 3): its theorem as linking asks it
-- (`FunSim`, Sem.SameLink's relations). A run of the function in the
-- input program, its calls those of the input, crosses to the output's
-- calls (Sem.Same, from calls that keep the relations), where the step's
-- theorem (Bound.Sound) takes it to a run of the blocks with the keys
-- dropped.
module Anamorph.Flow.Bound.Link where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Nat.Base using (ℕ)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Live using (LiveCfg; lcAll)
open import Anamorph.Prim.Names.Laws using (_∈N_)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Live.Step using (module Steps)
open import Anamorph.Flow.Sem using (St; regs; Floats; RegFile; module RegFile)
open import Anamorph.Flow.Sem.Graph using (Final; fRet; fEnd; fOut; fCut; module Graph)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.Same using (module SameW)
open import Anamorph.Flow.Sem.SameLink
open import Anamorph.Flow.Bound using (boundStep)
open import Anamorph.Flow.Bound.Sound using (module BoundSound)
open import Anamorph.Prim.Names using (AddrMap; lookupM)
open import Anamorph.Flow.Sem using (Name)
open import Anamorph.Flow.Live using (lcOverlaps)
open import Data.Integer.Base using (+_)
import Data.Bool.Base as DB
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Anamorph.Prim.Names.Maps using (In)

module BoundLink (cfg : LiveCfg) (F : Floats) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env) (FO : FloatsOK cfg F)
                 (progP progQ : List Func)
                 (spMach : regName (pSp P) ∈N lcAll cfg)
                 (spNV : pVirtual P (regName (pSp P)) ≡ False) where
  open SameLink cfg F RFof P E progP progQ spMach spNV

  -- The step, of a function: the same entry and returns.
  boundF : AddrMap (List Integer) → Func → Func
  boundF kept f = MkFunc (fEntry f) (boundStep cfg (fEntry f) kept (fBlocks f)) (fRets f)

  boundF′ : (Func → AddrMap (List Integer)) → Func → Func
  boundF′ keptOf f = boundF (keptOf f) f

  -- The step's theorem, of one function: given that its calls meet
  -- liveness's premise in the output program (Sem.CallSpecs proves it of
  -- each call from the configuration's facts).
  bound-fun : ∀ tv kept f → (∀ n b → In b (fBlocks f) → Steps.AllCalls cfg F (RFof tv) (PQ.callsAt n tv) (PQ.callsAt n tv) (bStmts b))
            → FunSim tv f (boundF kept f)
  bound-fun tv kept f calls =
    one-world tv f (boundStep cfg (fEntry f) kept (fBlocks f))
      (λ n o r → BoundSound.bound-sound cfg F (RFof tv) (PQ.callsAt n tv) FO (fBlocks f) (fEntry f) kept (calls n) o r)

  -- Of every function (what each keeps, the analysis's): the whole program.
  module Whole (keptOf : Func → AddrMap (List Integer)) (pe : progQ ≡ map (boundF′ keptOf) progP) (ts : TailSub)
    (okMix : ∀ k (S : Name → Bool) ρ₁ ρ₂ → (∀ n m → m ∈N lcOverlaps cfg n → S n ≡ S m)
           → PP.OkAt k ρ₁ → PP.OkAt k ρ₂ → PP.OkAt k (λ m → DB.if S m then ρ₁ m else ρ₂ m))
    (clobClosed : ∀ c n m → m ∈N lcOverlaps cfg n → PQ.clobB c n ≡ PQ.clobB c m)
    (retsClosed : MappedWhole.RetsClosed (boundF′ keptOf) (λ _ → refl) (λ _ → refl) pe (λ {n} {tv} {f} {σ} {e} {a} {σ1} → ts {n} {tv} {f} {σ} {e} {a} {σ1}) progP)
    (modesClob : ∀ c r v → In (r HT., v) (pModes P) → PQ.clobB c (regName r) ≡ True)
    (facts : ∀ n tv f → lookupM (+ tv) PP.byEntry ≡ HM.Just f → ∀ b → In b (fBlocks f) → ∀ s → In s (bStmts b)
           → MappedWhole.Calls.CallFactsAt (boundF′ keptOf) (λ _ → refl) (λ _ → refl) pe (λ {n} {tv} {f} {σ} {e} {a} {σ1} → ts {n} {tv} {f} {σ} {e} {a} {σ1})
               okMix clobClosed retsClosed modesClob n tv s) where
    open MappedWhole (boundF′ keptOf) (λ _ → refl) (λ _ → refl) pe (λ {n} {tv} {f} {σ} {e} {a} {σ1} → ts {n} {tv} {f} {σ} {e} {a} {σ1}) public
    open Calls okMix clobClosed retsClosed modesClob
    open Whole (λ tv f e → bound-fun tv (keptOf f) f (λ n b i → allCalls n tv (bStmts b) (λ s j → facts n tv f e b i s j))) public
