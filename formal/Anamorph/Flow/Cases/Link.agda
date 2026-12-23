-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- casesFromTests's step, for one function of the program (plan 0.16,
-- section 3, the whole program, item 3): its theorem as linking asks it
-- (`FunSim`), from Cases.Sound's, which holds up to what is live
-- (`match-world`); given check (1), that the function's returns keep its
-- results, and that its calls meet liveness's premise (Sem.CallSpecs).
module Anamorph.Flow.Cases.Link where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Product.Base using (Σ; _,_; _×_)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Live using (LiveCfg; lcAll)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Live.Step using (module Steps)
open import Anamorph.Flow.Live.Dse using (module Dse; Match)
open import Anamorph.Flow.Sem.Graph using (Final; module Graph)
open import Anamorph.Flow.Sem using (Floats; RegFile)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.SameLink
open import Data.Nat.Base using (ℕ)
open import Anamorph.Flow.Cases using (casesStep)
open import Anamorph.Flow.Cases.Sound using (module CasesSound)
open import Anamorph.Flow.Live.Back using (ResRegsOf)
open import Anamorph.Prim.Names.Laws using (_∈N_)
open import Anamorph.Prim.Names.Maps using (In)
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Flow.Sem using (Name; module RegFile)
open import Anamorph.Flow.Live using (lcOverlaps)
open import Data.Integer.Base using (+_)
import Data.Bool.Base as DB
import Haskell.Prim.Tuple as HT

import Haskell.Prim.Maybe as HM

module CasesLink (cfg : LiveCfg) (F : Floats) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env) (FO : FloatsOK cfg F)
                 (progP progQ : List Func)
                 (spMach : regName (pSp P) ∈N lcAll cfg)
                 (spNV : pVirtual P (regName (pSp P)) ≡ False) (RA : ResRegsOf cfg) where
  open SameLink cfg F RFof P E progP progQ spMach spNV

  done-sim : ∀ n tv {bs′ a τ e fin} → Dse.Done cfg F (RFof tv) (PQ.callsAt n tv) (PQ.callsAt n tv) FO bs′ a τ e fin
           → Σ Final (λ fin′ → Graph.Runs cfg F (RFof tv) (PQ.callsAt n tv) bs′ a τ e fin′ × Match cfg fin fin′)
  done-sim n tv (Dse.done fin′ r m) = fin′ , r , m

  cases-fun : ∀ tv f a0 x cs us → casesStep cfg (fBlocks f) a0 x cs ≡ HM.Just us → RetsKept f → RetNames
            → (∀ n b → In b (fBlocks f) → Steps.AllCalls cfg F (RFof tv) (PQ.callsAt n tv) (PQ.callsAt n tv) (bStmts b))
            → FunSim tv f (MkFunc (fEntry f) us (fRets f))
  cases-fun tv f a0 x cs us h K RN calls =
    match-world tv f us K RN (λ n o r → done-sim n tv (CasesSound.cases-ok cfg F (RFof tv) (PQ.callsAt n tv) FO RA (fBlocks f) a0 x cs us h (calls n) o r))

  -- One step, of every function (where to look, the analysis's): its
  -- cases where the step finds them, else as it was. The whole program.
  module Whole (a0Of : Func → Integer) (xOf : Func → Expr) (csOf : Func → Cases) where
    stepOf : Func → HM.Maybe (List Block)
    stepOf f = casesStep cfg (fBlocks f) (a0Of f) (xOf f) (csOf f)

    casesF : Func → Func
    casesF f = HM.maybe f (λ us → MkFunc (fEntry f) us (fRets f)) (stepOf f)

    ent-m : ∀ f (m : HM.Maybe (List Block)) → fEntry (HM.maybe f (λ us → MkFunc (fEntry f) us (fRets f)) m) ≡ fEntry f
    ent-m f HM.Nothing   = refl
    ent-m f (HM.Just us) = refl

    rets-m : ∀ f (m : HM.Maybe (List Block)) → fRets (HM.maybe f (λ us → MkFunc (fEntry f) us (fRets f)) m) ≡ fRets f
    rets-m f HM.Nothing   = refl
    rets-m f (HM.Just us) = refl

    module Program (pe : progQ ≡ map casesF progP) (ts : TailSub)
      (okMix : ∀ k (S : Name → Bool) ρ₁ ρ₂ → (∀ n m → m ∈N lcOverlaps cfg n → S n ≡ S m)
             → PP.OkAt k ρ₁ → PP.OkAt k ρ₂ → PP.OkAt k (λ m → DB.if S m then ρ₁ m else ρ₂ m))
      (clobClosed : ∀ c n m → m ∈N lcOverlaps cfg n → PQ.clobB c n ≡ PQ.clobB c m)
      (retsClosed : MappedWhole.RetsClosed casesF (λ f → ent-m f (stepOf f)) (λ f → rets-m f (stepOf f)) pe
                      (λ {n} {tv} {f} {σ} {e} {a} {σ1} → ts {n} {tv} {f} {σ} {e} {a} {σ1}) progP)
      (modesClob : ∀ c r v → In (r HT., v) (pModes P) → PQ.clobB c (regName r) ≡ True)
      -- check (1), of each function; what a return reads the configuration keeps
      (kept : ∀ tv f → lookupM (+ tv) PP.byEntry ≡ HM.Just f → RetsKept f) (RN : RetNames)
      (facts : ∀ n tv f → lookupM (+ tv) PP.byEntry ≡ HM.Just f → ∀ b → In b (fBlocks f) → ∀ s → In s (bStmts b)
             → MappedWhole.Calls.CallFactsAt casesF (λ f → ent-m f (stepOf f)) (λ f → rets-m f (stepOf f)) pe
                 (λ {n} {tv} {f} {σ} {e} {a} {σ1} → ts {n} {tv} {f} {σ} {e} {a} {σ1}) okMix clobClosed retsClosed modesClob n tv s) where
      open MappedWhole casesF (λ f → ent-m f (stepOf f)) (λ f → rets-m f (stepOf f)) pe
        (λ {n} {tv} {f} {σ} {e} {a} {σ1} → ts {n} {tv} {f} {σ} {e} {a} {σ1}) public
      open Calls okMix clobClosed retsClosed modesClob

      sim-m : ∀ tv f → lookupM (+ tv) PP.byEntry ≡ HM.Just f → (m : HM.Maybe (List Block)) → stepOf f ≡ m
            → FunSim tv f (HM.maybe f (λ us → MkFunc (fEntry f) us (fRets f)) m)
      sim-m tv f e HM.Nothing  q = one-world tv f (fBlocks f) (λ n o r → r)
      sim-m tv f e (HM.Just us) q =
        cases-fun tv f (a0Of f) (xOf f) (csOf f) us q (kept tv f e) RN (λ n b i → allCalls n tv (bStmts b) (λ s j → facts n tv f e b i s j))

      open Whole (λ tv f e → sim-m tv f e (stepOf f) refl) public
