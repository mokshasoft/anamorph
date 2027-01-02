-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- framePass step 3's composition: what a run gives of each
-- call (RunAcc's AccR of a function of (1), Stale's AvR of one of (2)),
-- from what it gives of a smaller predicate and what the program's check
-- gives of each call statement of the function's blocks. A call a run
-- makes is a statement of one of its blocks (its block found by its
-- address), its target evaluated.
-- (cp: the memory cell's bits less one, Flow.Sem's Floats' cellP)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕC
import Data.Integer.Base as ℤC
open import Data.Bool.Base using (Bool)

module Anamorph.Flow.Frame.Slots.Link.Lift (cp : ℕ) (dn : Bool) where

open import Haskell.Prelude using (Bool; List; []; _∷_; Integer)
import Haskell.Prelude as HP
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Nat.Base using (ℕ)
open import Data.Unit.Base using (⊤; tt)
open import Data.Maybe.Base using (just)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Eval using (module Meaning)
open import Anamorph.Prim.Names.Maps using (lookup-in)
open import Anamorph.Prim.Names.Member using (In; in-here; in-there)
open import Anamorph.Flow.Target using (LiveCfg)
open import Anamorph.Flow.Sem using (St; regs; Floats; RegFile; World; module Run; module RunCore; callGs; callGv; mach)
open import Anamorph.Flow.Sem.Graph using (module Graph)
open import Anamorph.Flow.Frame.Sp using (SpCfg)
open import Anamorph.Flow.Frame.Slots (ℤC.+_ (ℕC.suc cp)) dn
open import Anamorph.Flow.Frame.Slots.Stmt cp dn using (module StmtAcc)
open import Anamorph.Flow.Frame.Slots.Run cp dn using (module RunAcc)
open import Anamorph.Flow.Frame.Slots.Stale cp dn using (module StaleP)

module LiftA (cfg : LiveCfg) (F : Floats cp) (RF : RegFile cfg) (Wld : World) (sc : SpCfg) (gs : List Region) (so : FrameIO)
  (s0 : ℕ) (base : Region → ℕ) (Dd : ℕ → Bool) (bs : List Block)
  (AccW₁ AccW₂ : Expr → Conv → List Arg → ∀ {tv gs′ avs c σ σ′ ev} → World.done Wld tv gs′ avs c σ σ′ ev → Set)
  (AccK₁ AccK₂ : Expr → Conv → List Arg → ∀ {tv gs′ avs c σ ev} → World.cut Wld tv gs′ avs c σ ev → Set)
  (cw : ∀ b → In b bs → ∀ t c xs rs → In (Call t c xs rs) (bStmts b) → ∀ {σ tv avs σ′ ev}
      → Meaning.eval (mach F σ) t ≡ just tv → Run.evalAll cfg F RF Wld σ (HP.map argVal xs) ≡ just avs
      → (dn : World.done Wld tv (callGs cfg tv xs avs) (callGv cfg (regs σ) tv xs avs) c σ σ′ ev) → AccW₁ t c xs dn → AccW₂ t c xs dn)
  (ck : ∀ b → In b bs → ∀ t c xs rs → In (Call t c xs rs) (bStmts b) → ∀ {σ tv avs ev}
      → Meaning.eval (mach F σ) t ≡ just tv → Run.evalAll cfg F RF Wld σ (HP.map argVal xs) ≡ just avs
      → (k : World.cut Wld tv (callGs cfg tv xs avs) (callGv cfg (regs σ) tv xs avs) c σ ev) → AccK₁ t c xs k → AccK₂ t c xs k) where

  module SA = StmtAcc cfg F RF Wld sc gs so s0 base Dd AccW₁ AccK₁
  module SB = StmtAcc cfg F RF Wld sc gs so s0 base Dd AccW₂ AccK₂
  module RA = RunAcc cfg F RF Wld sc gs so s0 base Dd AccW₁ AccK₁
  module RB = RunAcc cfg F RF Wld sc gs so s0 base Dd AccW₂ AccK₂
  module IA = Run cfg F RF Wld
  open Graph cfg F RF Wld

  accL : ∀ σ es → SA.AccL σ es → SB.AccL σ es
  accL σ []       h       = tt
  accL σ (e ∷ es) (a , r) = a , accL σ es r

  accS : ∀ σ s → SA.AccS σ s → SB.AccS σ s
  accS σ (Store a e)      h            = h
  accS σ (Assign r e)     h            = h
  accS σ (Call t c xs rs) (a , l , ev) = a , accL σ _ l , ev
  accS σ (IfGoto c _)     h            = h
  accS σ (Switch e _)     h            = h
  accS σ Ret              h            = h
  accS σ (Goto _)         h            = h
  accS σ (Intrinsic _)    h            = h
  accS σ (Comment _)      h            = h
  accS σ (Todo _ _)       h            = h

  liftE : ∀ b → In b bs → ∀ {σ s σ′ ev} → In s (bStmts b) → (x : IA.Exec1 σ s σ′ ev) → SA.AccE x → SB.AccE x
  liftE b bi si (RunCore.xCall {t = t} {c = c} {args = xs} {rs = rs} et ea dn _) h = cw b bi t c xs rs si et ea dn h
  liftE b bi si (RunCore.xAssign _ _) h = tt
  liftE b bi si (RunCore.xStore _ _)  h = tt
  liftE b bi si RunCore.xComment      h = tt
  liftE b bi si RunCore.xIntrinsic    h = tt

  liftE1 : ∀ b → In b bs → ∀ {σ s ev} → In s (bStmts b) → (k : IA.Cut1 σ s ev) → SA.AccE1 k → SB.AccE1 k
  liftE1 b bi si (RunCore.xCallCut {t = t} {c = c} {args = xs} {rs = rs} et ea k) h = ck b bi t c xs rs si et ea k h

  liftX : ∀ b → In b bs → ∀ {σ ss σ″ e} → (∀ s → In s ss → In s (bStmts b)) → (x : IA.Exec σ ss σ″ e) → RA.AccX x → RB.AccX x
  liftX b bi sub RunCore.xNil h = tt
  liftX b bi sub (RunCore.xCons {σ = σ} {s = s} x xs) (as , ae , ax) =
    accS σ s as , liftE b bi (sub s in-here) x ae , liftX b bi (λ s′ i → sub s′ (in-there i)) xs ax

  liftC : ∀ b → In b bs → ∀ {σ ss e} → (∀ s → In s ss → In s (bStmts b)) → (x : IA.ExecCut σ ss e) → RA.AccC x → RB.AccC x
  liftC b bi sub (RunCore.cHere {σ = σ} {s = s} k) (as , ak) = accS σ s as , liftE1 b bi (sub s in-here) k ak
  liftC b bi sub (RunCore.cThere {σ = σ} {s = s} x xs) (as , ae , ac) =
    accS σ s as , liftE b bi (sub s in-here) x ae , liftC b bi (λ s′ i → sub s′ (in-there i)) xs ac

  mutual
    liftR : ∀ {a σ e fin} (r : Runs bs a σ e fin) → RA.BlocksA.AccR bs r → RB.BlocksA.AccR bs r
    liftR rCut h = tt
    liftR (rStop {a = a} {b = b} hb x) h = liftX b (lookup-in bStart a bs b hb) (λ s i → i) x h
    liftR (rStopIn {a = a} {b = b} hb k) h = liftC b (lookup-in bStart a bs b hb) (λ s i → i) k h
    liftR (rOut hb) h = tt
    liftR (rBlock {a = a} {b = b} {σ′ = σ′} hb x g th) (ax , at , ath) =
      liftX b (lookup-in bStart a bs b hb) (λ s i → i) x ax , accL σ′ _ at , liftTh th ath

    liftTh : ∀ {nx σ e fin} (th : Then bs nx σ e fin) → RA.BlocksA.AccTh bs th → RB.BlocksA.AccTh bs th
    liftTh (tTo r) h = liftR r h
    liftTh tRet    h = tt
    liftTh tEnd    h = tt

module LiftP (cfg : LiveCfg) (F : Floats cp) (RF : RegFile cfg) (Wld : World) (g : ℕ → Bool) (bs : List Block)
  (AccW₁ AccW₂ : Expr → Conv → List Arg → ∀ {tv gs′ avs c σ σ′ ev} → World.done Wld tv gs′ avs c σ σ′ ev → Set)
  (AccK₁ AccK₂ : Expr → Conv → List Arg → ∀ {tv gs′ avs c σ ev} → World.cut Wld tv gs′ avs c σ ev → Set)
  (cw : ∀ b → In b bs → ∀ t c xs rs → In (Call t c xs rs) (bStmts b) → ∀ {σ tv avs σ′ ev}
      → Meaning.eval (mach F σ) t ≡ just tv → Run.evalAll cfg F RF Wld σ (HP.map argVal xs) ≡ just avs
      → (dn : World.done Wld tv (callGs cfg tv xs avs) (callGv cfg (regs σ) tv xs avs) c σ σ′ ev) → AccW₁ t c xs dn → AccW₂ t c xs dn)
  (ck : ∀ b → In b bs → ∀ t c xs rs → In (Call t c xs rs) (bStmts b) → ∀ {σ tv avs ev}
      → Meaning.eval (mach F σ) t ≡ just tv → Run.evalAll cfg F RF Wld σ (HP.map argVal xs) ≡ just avs
      → (k : World.cut Wld tv (callGs cfg tv xs avs) (callGv cfg (regs σ) tv xs avs) c σ ev) → AccK₁ t c xs k → AccK₂ t c xs k) where

  module PA = StaleP cfg F RF Wld g AccW₁ AccK₁
  module PB = StaleP cfg F RF Wld g AccW₂ AccK₂
  module IA = Run cfg F RF Wld
  open Graph cfg F RF Wld

  avS : ∀ σ s → PA.AvS σ s → PB.AvS σ s
  avS σ (Store a e)      h = h
  avS σ (Assign r e)     h = h
  avS σ (Call t c xs rs) h = h
  avS σ (IfGoto c _)     h = h
  avS σ (Switch e _)     h = h
  avS σ Ret              h = h
  avS σ (Goto _)         h = h
  avS σ (Intrinsic _)    h = h
  avS σ (Comment _)      h = h
  avS σ (Todo _ _)       h = h

  liftE : ∀ b → In b bs → ∀ {σ s σ′ ev} → In s (bStmts b) → (x : IA.Exec1 σ s σ′ ev) → PA.AccE x → PB.AccE x
  liftE b bi si (RunCore.xCall {t = t} {c = c} {args = xs} {rs = rs} et ea dn _) h = cw b bi t c xs rs si et ea dn h
  liftE b bi si (RunCore.xAssign _ _) h = tt
  liftE b bi si (RunCore.xStore _ _)  h = tt
  liftE b bi si RunCore.xComment      h = tt
  liftE b bi si RunCore.xIntrinsic    h = tt

  liftE1 : ∀ b → In b bs → ∀ {σ s ev} → In s (bStmts b) → (k : IA.Cut1 σ s ev) → PA.AccE1 k → PB.AccE1 k
  liftE1 b bi si (RunCore.xCallCut {t = t} {c = c} {args = xs} {rs = rs} et ea k) h = ck b bi t c xs rs si et ea k h

  liftX : ∀ b → In b bs → ∀ {σ ss σ″ e} → (∀ s → In s ss → In s (bStmts b)) → (x : IA.Exec σ ss σ″ e) → PA.AvX x → PB.AvX x
  liftX b bi sub RunCore.xNil h = tt
  liftX b bi sub (RunCore.xCons {σ = σ} {s = s} x xs) (as , ae , ax) =
    avS σ s as , liftE b bi (sub s in-here) x ae , liftX b bi (λ s′ i → sub s′ (in-there i)) xs ax

  liftC : ∀ b → In b bs → ∀ {σ ss e} → (∀ s → In s ss → In s (bStmts b)) → (x : IA.ExecCut σ ss e) → PA.AvC x → PB.AvC x
  liftC b bi sub (RunCore.cHere {σ = σ} {s = s} k) (as , ak) = avS σ s as , liftE1 b bi (sub s in-here) k ak
  liftC b bi sub (RunCore.cThere {σ = σ} {s = s} x xs) (as , ae , ac) =
    avS σ s as , liftE b bi (sub s in-here) x ae , liftC b bi (λ s′ i → sub s′ (in-there i)) xs ac

  mutual
    liftR : ∀ {a σ e fin} (r : Runs bs a σ e fin) → PA.BlocksP.AvR bs r → PB.BlocksP.AvR bs r
    liftR rCut h = tt
    liftR (rStop {a = a} {b = b} hb x) h = liftX b (lookup-in bStart a bs b hb) (λ s i → i) x h
    liftR (rStopIn {a = a} {b = b} hb k) h = liftC b (lookup-in bStart a bs b hb) (λ s i → i) k h
    liftR (rOut hb) h = tt
    liftR (rBlock {a = a} {b = b} {σ′ = σ′} hb x g th) (ax , at , ath) =
      liftX b (lookup-in bStart a bs b hb) (λ s i → i) x ax , at , liftTh th ath

    liftTh : ∀ {nx σ e fin} (th : Then bs nx σ e fin) → PA.BlocksP.AvTh bs th → PB.BlocksP.AvTh bs th
    liftTh (tTo r) h = liftR r h
    liftTh tRet    h = tt
    liftTh tEnd    h = tt
