-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- dse, for one function of the program (plan 0.16, section 3, the whole
-- program, item 3): its theorem as linking asks it (`FunSim`), from
-- Live.Dse's, which holds up to what is live (`match-world`); given check
-- (1), what a return's values read kept, and that the function's calls
-- meet liveness's premise in the output program (Sem.CallSpecs).
module Anamorph.Flow.Live.Link where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Product.Base using (Σ; _,_; _×_)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Live using (LiveCfg; lcAll; lcClobbers; lcOverlaps; lcParts; lcSplit; lcRegAt; lcMachine; dse)
open import Anamorph.Flow.Sem.CfgTr using (module CfgTr)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Live.Step using (module Steps)
open import Anamorph.Flow.Live.Dse using (module Dse; Match)
open import Anamorph.Flow.Live.Back using (ResRegsOf)
open import Anamorph.Flow.Sem using (Floats; RegFile; module RegFile; Name)
open import Anamorph.Flow.Sem.CallSpecs using (module CallSpecOf)
open import Data.Integer.Base using (+_)
import Data.Bool.Base as DB
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Relation.Binary.PropositionalEquality using (subst; sym; trans)
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Prim.Names.Maps using (fmapM)
open import Anamorph.Flow.Sem.Graph using (Final; module Graph; fOut)
open import Anamorph.Flow.Sem.Prog
open import Data.Nat.Base using (ℕ)
open import Anamorph.Flow.Sem.SameLink
open import Anamorph.Prim.Names.Laws using (_∈N_)
open import Anamorph.Prim.Names.Maps using (In)

module DseLink (cfg : LiveCfg) (F : Floats) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env) (FO : FloatsOK cfg F)
               (progP progQ : List Func)
               (spMach : regName (pSp P) ∈N lcAll cfg)
                 (spNV : pVirtual P (regName (pSp P)) ≡ False)
                 -- a call's results, by the convention: machine registers
                 (ra : ResRegsOf cfg) where
  open SameLink cfg F RFof P E progP progQ spMach spNV

  done-sim : ∀ n tv {bs′ a τ e fin} → Dse.Done cfg F (RFof tv) (PQ.callsAt n tv) (PQ.callsAt n tv) FO bs′ a τ e fin
           → Σ Final (λ fin′ → Graph.Runs cfg F (RFof tv) (PQ.callsAt n tv) bs′ a τ e fin′ × Match cfg fin fin′)
  done-sim n tv (Dse.done fin′ r m) = fin′ , r , m

  dse-fun : ∀ tv f → RetsKept f → RetNames
          → (∀ n b → In b (fBlocks f) → Steps.AllCalls cfg F (RFof tv) (PQ.callsAt n tv) (PQ.callsAt n tv) (bStmts b))
          → FunSim tv f (MkFunc (fEntry f) (dse cfg (fBlocks f)) (fRets f))
  dse-fun tv f K RN calls =
    match-world tv f (dse cfg (fBlocks f)) K RN
      (λ n o r → done-sim n tv (Dse.dse-ok cfg F (RFof tv) (PQ.callsAt n tv) (PQ.callsAt n tv) FO ra (fBlocks f) (calls n) o r))

  -- dse with a configuration of its own (framePass's second step: only
  -- frame addresses to drop, its own reads at a return), naming the
  -- registers as the program's does: its run is the program's (Sem.CfgTr).
  module ByCfg (cfgA : LiveCfg)
               (ovA : ∀ x → lcOverlaps cfgA x ≡ lcOverlaps cfg x) (partsA : ∀ x → lcParts cfgA x ≡ lcParts cfg x)
               (splitA : ∀ x → lcSplit cfgA x ≡ lcSplit cfg x) (regAtA : ∀ x → lcRegAt cfgA x ≡ lcRegAt cfg x)
               (miA : lcMachine cfgA ≡ lcMachine cfg) (clobA : ∀ c → lcClobbers cfgA c ≡ lcClobbers cfg c)
               -- at a jump out it keeps at least the program's machine registers
               (allA : ∀ m → m ∈N lcAll cfg → m ∈N lcAll cfgA)
               (raA : ResRegsOf cfgA) where
    -- (of the function at tv: its file, as dse's configuration names it)
    module _ (tv : ℕ) where
      open CfgTr cfg cfgA F (RFof tv) ovA partsA splitA regAtA miA

      rfAt : RegFile cfgA
      rfAt = rfA

      back : ∀ n {bs′ a τ e fin} → Dse.Done cfgA F rfA (PQ.callsAt n tv) (PQ.callsAt n tv) (foA FO) bs′ a τ e fin
           → Σ Final (λ fin′ → Graph.Runs cfg F (RFof tv) (PQ.callsAt n tv) bs′ a τ e fin′ × Match cfgA fin fin′)
      back n (Dse.done fin′ r m) = fin′ , T.From.runs (PQ.callsAt n tv) r , m

      dseA-fun : ∀ f → RetsKept f → RetNamesOf cfgA
               → (∀ n b → In b (fBlocks f) → Steps.AllCalls cfgA F rfA (PQ.callsAt n tv) (PQ.callsAt n tv) (bStmts b))
               → FunSim tv f (MkFunc (fEntry f) (dse cfgA (fBlocks f)) (fRets f))
      dseA-fun f K RN calls =
        match-worldOf tv f (dse cfgA (fBlocks f)) cfgA K RN allA
          (λ n o r → back n (Dse.dse-ok cfgA F rfA (PQ.callsAt n tv) (PQ.callsAt n tv) (foA FO) raA (fBlocks f) (calls n) o (T.To.runs (PQ.callsAt n tv) r)))

    -- dse, of every function: the whole program
    dseFn : Func → Func
    dseFn f = MkFunc (fEntry f) (dse cfgA (fBlocks f)) (fRets f)

    inv-rets : ∀ (m : HM.Maybe Func) {g} → fmapM dseFn m ≡ HM.Just g → Σ Func (λ f → (m ≡ HM.Just f) × (fRets g ≡ fRets f))
    inv-rets (HM.Just f) refl = f , refl , refl
    inv-rets HM.Nothing ()

    RetsClosed : List Func → Set
    RetsClosed prog = ∀ tv f c → lookupM (+ tv) (Prog.byEntry cfg F RFof P E prog) ≡ HM.Just f → ∀ n m → m ∈N lcOverlaps cfg n
                    → (elem n (fRets f) || PQ.clobB c n) ≡ (elem m (fRets f) || PQ.clobB c m)

    rq2 : ∀ (rc : RetsClosed progP) tv g c n m → m ∈N lcOverlaps cfg n
        → Σ Func (λ f → (lookupM (+ tv) PP.byEntry ≡ HM.Just f) × (fRets g ≡ fRets f))
        → (elem n (fRets g) || PQ.clobB c n) ≡ (elem m (fRets g) || PQ.clobB c m)
    rq2 rc tv g c n m o (f , e , r) = subst (λ (rs : List Name) → (elem n rs || PQ.clobB c n) ≡ (elem m rs || PQ.clobB c m)) (sym r) (rc tv f c e n m o)

    -- what calls give a function's returns, of the output's functions: the input's
    retsQ : progQ ≡ map dseFn progP → RetsClosed progP → RetsClosed progQ
    retsQ pe rc tv g c h n m o =
      rq2 rc tv g c n m o (inv-rets (lookupM (+ tv) PP.byEntry) (trans (sym (Mapped.lookup-map dseFn (λ f → refl) pe (+ tv))) h))

    module Whole (prog-eq : progQ ≡ map dseFn progP)
      (okMix : ∀ k (S : Name → Bool) ρ₁ ρ₂ → (∀ n m → m ∈N lcOverlaps cfg n → S n ≡ S m)
             → PP.OkAt k ρ₁ → PP.OkAt k ρ₂ → PP.OkAt k (λ m → DB.if S m then ρ₁ m else ρ₂ m))
      (clobClosed : ∀ c n m → m ∈N lcOverlaps cfg n → PQ.clobB c n ≡ PQ.clobB c m)
      (retsClosed : RetsClosed progP)
      (modesClob : ∀ c r v → In (r HT., v) (pModes P) → PQ.clobB c (regName r) ≡ True)
      -- check (1), of each function: every return writes its results
      (kept : ∀ tv f → lookupM (+ tv) PP.byEntry ≡ HM.Just f → RetsKept f)
      -- the configuration's: what a return reads it keeps
      (RN : RetNamesOf cfgA)
      -- the configuration's, of each statement: what a call reads and
      -- sets, an assignment's types
      (facts : ∀ n tv f → lookupM (+ tv) PP.byEntry ≡ HM.Just f → ∀ b → In b (fBlocks f) → ∀ s → In s (bStmts b)
             → CallSpecOf.CallFacts cfg F RFof P E progQ okMix clobClosed
                 (retsQ prog-eq retsClosed) modesClob cfgA tv (rfAt tv) (λ _ o → o) (λ _ o → o) clobA partsA n s)
      -- a tail call returns at least what its caller returns (checked)
      (tailSub : ∀ {n tv f σ e a σ1} → lookupM (+ tv) PP.byEntry ≡ HM.Just f
               → Graph.Runs cfg F (RFof tv) (PP.callsAt n tv) (fBlocks f) (fEntry f) σ e (fOut (+ a) σ1)
               → ∀ m → elem m (fRets f) ≡ True → elem m (PP.bodyRets a) ≡ True) where
      open Mapped dseFn (λ f → refl) prog-eq

      funs : ∀ tv f → lookupM (+ tv) PP.byEntry ≡ HM.Just f → Found tv f
      funs tv f e =
        found (dseFn f) (found-at tv f e)
          (dseA-fun tv f (kept tv f e) RN
            (λ n b i → CallSpecOf.all-calls cfg F RFof P E progQ okMix clobClosed (retsQ prog-eq retsClosed) modesClob
                         cfgA tv (rfAt tv) (λ _ o → o) (λ _ o → o) clobA partsA n (bStmts b) (λ s j → facts n tv f e b i s j)))
          refl

      tailR : ∀ {n tv f σ e a σ1 σe τe} → lookupM (+ tv) PP.byEntry ≡ HM.Just f
            → Graph.Runs cfg F (RFof tv) (PP.callsAt n tv) (fBlocks f) (fEntry f) σ e (fOut (+ a) σ1)
            → RetE a (PP.bodyRets a) σe τe → RetE tv (fRets f) σe τe
      tailR {n} h r (hr , hm) = (λ m i → hr m (tailSub {n} h r m i)) , hm

      open SameTheorem funs outside-map
        (λ {n} {tv} {f} {σ} {e} {a} {σ1} {σe} {τe} → tailR {n} {tv} {f} {σ} {e} {a} {σ1} {σe} {τe}) public
