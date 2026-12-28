-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- A run of the structured C from where the check's steps that read
-- nothing lead is one from where they start (plan 0.16, section 4, C4's
-- proof): C2's own such steps (next) are its silent steps, and a test of
-- `&&`, `||` or `!` taken part by part comes out as the whole test does
-- (Anamorph.C.Check.EvalLogic).
module Anamorph.C.Check.Lift where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; map)
import Haskell.Prelude as HP
open import Data.Maybe.Base using (just)
open import Data.Nat.Base using (ℕ) renaming (zero to z; suc to 1+)
open import Relation.Binary.PropositionalEquality using (trans)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.C.Tree
open import Anamorph.C.Cont
open import Anamorph.C.Check using (condNext; nextC)
open import Anamorph.C.Check.Reach using (Sil; sil0; sil+)
open import Anamorph.C.Check.EvalLogic using (module Logic1)
open import Anamorph.C.Sem
open import Anamorph.Flow.Live using (LiveCfg)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Graph using (Final; fCut)

module Lift (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd : World) (body : List CTree) where
  open Run cfg F RF Wd
  open CSemCore cfg F RF Wd body

  -- How a run from a test begins.
  data TestRun (x : Expr) (t f : Pos) (σ : St) : List Event → Final → Set where
    tCut : TestRun x t f σ [] fCut
    tT   : ∀ {v e fin} → evalS σ x ≡ just (1+ v) → Runs ⟪ t , σ ⟫ e fin → TestRun x t f σ e fin
    tF   : ∀ {e fin} → evalS σ x ≡ just z → Runs ⟪ f , σ ⟫ e fin → TestRun x t f σ e fin

  inv-test : ∀ {x t f σ e fin} → Runs ⟪ Cnd (Test x) t f , σ ⟫ e fin → TestRun x t f σ e fin
  inv-test rCut                = tCut
  inv-test (rStop ())
  inv-test (rStep (sNext ()) _)
  inv-test (rStep (sTestT h) r) = tT h r
  inv-test (rStep (sTestF h) r) = tF h r

  -- a && b, part by part
  and2 : ∀ {a b t f σ e fin v} → evalS σ a ≡ just (1+ v) → TestRun b t f σ e fin → Runs ⟪ Cnd (Test (Logic LAnd a b)) t f , σ ⟫ e fin
  and2 _  tCut      = rCut
  and2 {a} {b} {σ = σ} ha (tT hb r) = rStep (sTestT (trans (Logic1.and-eq (mach F σ) a b) (Logic1.andG-TT (mach F σ) ha hb))) r
  and2 {a} {b} {σ = σ} ha (tF hb r) = rStep (sTestF (trans (Logic1.and-eq (mach F σ) a b) (Logic1.andG-TF (mach F σ) ha hb))) r

  and1 : ∀ {a b t f σ e fin} → TestRun a (Cnd (Test b) t f) f σ e fin → Runs ⟪ Cnd (Test (Logic LAnd a b)) t f , σ ⟫ e fin
  and1 tCut      = rCut
  and1 (tT ha r) = and2 ha (inv-test r)
  and1 {a} {b} {σ = σ} (tF ha r) = rStep (sTestF (trans (Logic1.and-eq (mach F σ) a b) (Logic1.andG-F (mach F σ) {mb = evalS σ b} ha))) r

  -- a || b, part by part
  or2 : ∀ {a b t f σ e fin} → evalS σ a ≡ just z → TestRun b t f σ e fin → Runs ⟪ Cnd (Test (Logic LOr a b)) t f , σ ⟫ e fin
  or2 _  tCut      = rCut
  or2 {a} {b} {σ = σ} ha (tT hb r) = rStep (sTestT (trans (Logic1.or-eq (mach F σ) a b) (Logic1.orG-FT (mach F σ) ha hb))) r
  or2 {a} {b} {σ = σ} ha (tF hb r) = rStep (sTestF (trans (Logic1.or-eq (mach F σ) a b) (Logic1.orG-FF (mach F σ) ha hb))) r

  or1 : ∀ {a b t f σ e fin} → TestRun a t (Cnd (Test b) t f) σ e fin → Runs ⟪ Cnd (Test (Logic LOr a b)) t f , σ ⟫ e fin
  or1 tCut      = rCut
  or1 {a} {b} {σ = σ} (tT ha r) = rStep (sTestT (trans (Logic1.or-eq (mach F σ) a b) (Logic1.orG-T (mach F σ) {mb = evalS σ b} ha))) r
  or1 (tF ha r) = or2 ha (inv-test r)

  -- !a, its outcomes swapped
  not1 : ∀ {a t f σ e fin} → TestRun a f t σ e fin → Runs ⟪ Cnd (Test (Not a)) t f , σ ⟫ e fin
  not1 tCut      = rCut
  not1 {a} {σ = σ} (tT ha r) = rStep (sTestF (trans (Logic1.not-eq (mach F σ) a) (Logic1.notG-T (mach F σ) ha))) r
  not1 {a} {σ = σ} (tF ha r) = rStep (sTestT (trans (Logic1.not-eq (mach F σ) a) (Logic1.notG-F (mach F σ) ha))) r

  -- The check's own steps (condNext): each keeps the runs.
  lift-cond : ∀ {p p2 σ e fin} → condNext p ≡ HP.Just p2 → Runs ⟪ p2 , σ ⟫ e fin → Runs ⟪ p , σ ⟫ e fin
  lift-cond {Cnd (Test (Logic LAnd a b)) t f} refl r = and1 (inv-test r)
  lift-cond {Cnd (Test (Logic LOr a b)) t f}  refl r = or1 (inv-test r)
  lift-cond {Cnd (Test (Not a)) t f}          refl r = not1 (inv-test r)
  lift-cond {At _ _} ()
  lift-cond {Cnd (After _ _) _ _} ()
  lift-cond {Cnd (Both _ _) _ _} ()
  lift-cond {Cnd (OneOf _ _) _ _} ()
  lift-cond {Cnd (Test (Const _ _)) _ _} ()
  lift-cond {Cnd (Test (RegE _)) _ _} ()
  lift-cond {Cnd (Test (MemE _ _)) _ _} ()
  lift-cond {Cnd (Test (Bin _ _ _)) _ _} ()
  lift-cond {Cnd (Test (Shift _ _ _)) _ _} ()
  lift-cond {Cnd (Test (Rel _ _ _)) _ _} ()
  lift-cond {Cnd (Test (Un _ _)) _ _} ()
  lift-cond {Cnd (Test (ZExt _ _)) _ _} ()
  lift-cond {Cnd (Test (SExt _ _)) _ _} ()
  lift-cond {Cnd (Test (Trunc _ _)) _ _} ()
  lift-cond {Cnd (Test (Sel _ _ _)) _ _} ()
  lift-cond {Cnd (Test (Unk _ _)) _ _} ()

  lift-nc : ∀ {p p2 σ e fin} (m : HP.Maybe Pos) → next body p ≡ m → maybe (condNext p) HP.Just m ≡ HP.Just p2
          → Runs ⟪ p2 , σ ⟫ e fin → Runs ⟪ p , σ ⟫ e fin
  lift-nc (HP.Just _) eq refl r = rStep (sNext eq) r
  lift-nc HP.Nothing  _  h    r = lift-cond h r

  lift-next : ∀ {p p2 σ e fin} → nextC body p ≡ HP.Just p2 → Runs ⟪ p2 , σ ⟫ e fin → Runs ⟪ p , σ ⟫ e fin
  lift-next {p} h r = lift-nc (next body p) refl h r

  -- Along the check's steps that read nothing.
  lift-sil : ∀ {p q σ e fin} → Sil body p q → Runs ⟪ q , σ ⟫ e fin → Runs ⟪ p , σ ⟫ e fin
  lift-sil sil0       r = r
  lift-sil (sil+ h s) r = lift-next h (lift-sil s r)
