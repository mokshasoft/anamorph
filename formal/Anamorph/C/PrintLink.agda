-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- How a function is printed (C.Printed's FunP), of the proved printer and
-- of what it leaves. A statement is one a proved printer printed
-- (C.PrintS.Run's `Printed`), which runs as C.Exec says, or one of `TS`,
-- whose text is trusted: what that text does is `TX`, and that it is what
-- the IR's statement does is a premise (`txs`). So of values: printed and
-- typed, or of `TE`. Today `TS` is the calls, the comments, the intrinsics
-- and the statements with an operation no printer is proved of; a printer
-- proved of one takes it out of `TS`, and its premise goes.
-- (flat, syms, ixs, fltsAll: C.PrintS.Run's, asked there.)
module Anamorph.C.PrintLink where

open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.Maybe.Base using (just)
open import Data.Nat.Base as ℕ using (ℕ; suc; _<_; _≤_)
open import Data.Product.Base using (Σ; _,_) renaming (_×_ to _⊗_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Haskell.Prelude as HP
open import Data.Bool.Base using (Bool)
open import Haskell.Prelude using (String; List; []; Integer)
import Haskell.Prim.Maybe as HM

open import Anamorph.C.Exec using (CSt; module ExecC)
open import Anamorph.C.PrintE using (Flt; Ix; MkIx; IxB; P; prE)
open import Anamorph.C.PrintS.Assign using (module AssignOk)
open import Anamorph.C.PrintS.Run using (module RunOk)
open import Anamorph.C.Printed using (FunP)
open import Anamorph.C.Stmt using (CS)
open import Anamorph.C.Syntax using (CTy; AtS)
open import Anamorph.Flow.Target using (lcOverlaps; LiveCfg)
open import Anamorph.Flow.Sem using (Floats; St; RegFile; World; module RunCore; Event)
open import Anamorph.IR.Expr using (Expr; W)
open import Anamorph.IR.Stmt using (Stmt)
open import Anamorph.IR.Typing using (_∶_)

module PrintLink (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd : World) (j : ℕ)
           (vty : String → CTy) (adr : String → ℕ)
           (sg : String → Bool) (sy : ℤ → ℤ → HM.Maybe String) (isPtr : String → Bool)
           (sa : String → ℤ → ℤ → HM.Maybe AtS) (sas : String → ℤ → ℤ → Bool)
           (si : ℤ → ℤ → ℤ → HM.Maybe Ix) (sis : ℤ → ℤ → ℤ → Bool)
           (same : String → String → Bool) (elm : String → HM.Maybe ℤ) (pty : String → String)
           (vw : String → ℤ)
           (j6 : 6 ≤ j) (j31 : j < 32)
           (syms : ∀ k n nm → sy (+ k) n ≡ HM.Just nm → adr nm ≡ k)
           (ixs : ∀ k sc n nm o s → si k sc n ≡ HM.Just (MkIx nm o s) → + adr nm ℤ.+ o ≡ k)
           (fl : Expr → HM.Maybe Flt)
           (ixb : ℤ → ℤ → HM.Maybe IxB)
           (flat : ∀ n → lcOverlaps cfg n ≡ n HP.∷ []) where
  module RO = RunOk cfg F RF Wd j vty adr sg sy isPtr sa sas si sis same elm pty vw j6 j31 syms ixs fl ixb flat
  open AssignOk cfg F RF j vty adr sg sy isPtr sa sas si sis same elm pty vw j6 j31 syms ixs fl ixb public using (c; Holds; Flts)
  open RunCore cfg F RF Wd using (Exec1; Cut1; evalS)
  open ExecC (suc j) F vty adr using (ExecS)

  module Of
    -- the float printer's premise, at every state (trusted)
    (fltsAll : ∀ σ σc → Holds σ σc → Flts σ σc)
    -- the statements and the values of trusted text, and what it does
    (TS : Stmt → Set) (TE : Expr → Set)
    (TX : CSt → Stmt → CSt → List Event → Set) (TK : CSt → Stmt → List Event → Set) (TV : CSt → Expr → ℕ → Set)
    -- every statement and value is one or the other
    (stmts : ∀ x → Σ CS (RO.Printed x) ⊎ TS x)
    (values : ∀ x → Σ W (λ w → x ∶ w ⊗ Σ P (λ p → prE c x ≡ HM.Just p)) ⊎ TE x)
    -- the trusted text does what the IR's does
    (txs : ∀ {σ τ x σ′ e} → TS x → RO.R σ τ → Exec1 σ x σ′ e → Σ CSt (λ τ′ → TX τ x τ′ e ⊗ RO.R σ′ τ′))
    (tks : ∀ {σ τ x e} → RO.R σ τ → Cut1 σ x e → TK τ x e)
    (tvs : ∀ {σ τ x v} → TE x → RO.R σ τ → evalS σ x ≡ just v → TV τ x v) where

    data XP (τ : CSt) : Stmt → CSt → List Event → Set where
      xPr : ∀ {x cs τ′} → RO.Printed x cs → ExecS τ cs τ′ → XP τ x τ′ []
      xTr : ∀ {x τ′ e} → TS x → TX τ x τ′ e → XP τ x τ′ e

    data VP (τ : CSt) : Expr → ℕ → Set where
      vPr : ∀ {x w p v} → x ∶ w → prE c x ≡ HM.Just p → RO.valC x τ ≡ HM.Just (+ v) → VP τ x v
      vTr : ∀ {x v} → TE x → TV τ x v → VP τ x v

    module Fa = RO.Facts fltsAll

    xsP : ∀ {σ τ x σ′ e} → RO.R σ τ → Exec1 σ x σ′ e → Σ CSt (λ τ′ → XP τ x τ′ e ⊗ RO.R σ′ τ′)
    xsP {x = x} r h with stmts x
    ... | inj₂ t = let (τ′ , y , r′) = txs t r h in τ′ , xTr t y , r′
    ... | inj₁ (cs , pd) with Fa.stmtR r h pd
    ...   | τ′ , refl , ex , r′ = τ′ , xPr pd ex , r′

    vsP : ∀ {σ τ x v} → RO.R σ τ → evalS σ x ≡ just v → VP τ x v
    vsP {σ} {τ} {x} {v} r h with values x
    ... | inj₂ t = vTr t (tvs t r h)
    ... | inj₁ (w , ty , p , ep) = vPr ty ep (Fa.valB x σ τ (+ v) v w p r ty refl h ep)

    funP : FunP cfg F RF Wd
    funP = record { X = XP ; K = TK ; V = VP ; R = RO.R ; xs = xsP ; ks = tks ; vs = vsP }
