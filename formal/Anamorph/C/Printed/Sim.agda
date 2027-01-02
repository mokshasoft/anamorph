-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- `body-printed`: each run of a function as its structured C, its calls
-- nested at most n deep, is one as its printed C: the same events, the same
-- values returned, in related states.
-- Where a run goes on in another function (a tail call), that function's C
-- starts in a state related to where the machine's does: `tails`, asked of
-- the printing of calls, which is not proved yet.
module Anamorph.C.Printed.Sim where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Integer.Base using (+_)
open import Data.Maybe.Base using (just; nothing) renaming (Maybe to DMaybe; _>>=_ to _>>=ᵈ_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; _,_; _×_)

open import Anamorph.C.Exec using (CSt)
open import Anamorph.C.Printed
open import Anamorph.C.Prog using (module CProg)
open import Anamorph.C.Steps.Sim using (module Sim)
open import Anamorph.C.Tree using (CTree)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Target using (LiveCfg)
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt

module PrintedSim (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env cp) (prog : List Func)
  (treeOf : Func → List CTree)
  (fp : ∀ n tv → FunP cfg F (RFof tv) (CProg.callsC cfg F RFof P E prog treeOf n tv)) where
  open Prog cfg F RFof P E prog using (TailEnter; evalR)
  open CProg cfg F RFof P E prog treeOf using (callsC; module CBody)
  open PrintedProg cfg F RFof P E prog treeOf fp

  module Joined
    (tails : ∀ n tv a {σ1 σ1′ τ1} → Same n tv σ1 τ1 → TailEnter a σ1 σ1′ → Σ CSt (λ τ1′ → Same n a σ1′ τ1′)) where

    module S (n tv : ℕ) (f : Func) =
      Sim cfg F (RFof tv) (callsC n tv) (treeOf f) (FunP.X (fp n tv)) (FunP.K (fp n tv)) (FunP.V (fp n tv))
          (FunP.R (fp n tv)) (FunP.xs (fp n tv)) (FunP.ks (fp n tv)) (FunP.vs (fp n tv))

    -- (a return's values, one after another)
    rets : ∀ n tv {σ τ} → Same n tv σ τ → ∀ es {ws} → evalR σ es ≡ just ws → RetV n tv τ es ws
    retsB : ∀ n tv {σ τ} → Same n tv σ τ → ∀ e es {ws} (m : DMaybe ℕ) (m2 : DMaybe (List ℕ))
          → RunCore.evalS cfg F (RFof tv) (callsC n tv) σ e ≡ m → evalR σ es ≡ m2
          → (m >>=ᵈ λ v → m2 >>=ᵈ λ vs → just (v ∷ vs)) ≡ just ws → RetV n tv τ (e ∷ es) ws
    rets n tv r []       refl = vNil
    rets n tv {σ} r (e ∷ es) h = retsB n tv r e es (RunCore.evalS cfg F (RFof tv) (callsC n tv) σ e) (evalR σ es) refl refl h
    retsB n tv r e es (just v) (just vs) e1 e2 refl = vCons (FunP.vs (fp n tv) r e1) (rets n tv r es e2)
    retsB n tv r e es (just v) nothing   e1 e2 ()
    retsB n tv r e es nothing  m2        e1 e2 ()

    body-printed : ∀ n {tv σ τ e r} → Same n tv σ τ → CBody.Body (callsC n) tv σ e r
                 → Σ PEnd (λ r′ → PBody n tv τ e r′ × EndR n r r′)
    body-printed n {tv} r (CBody.bRet {f = f} {xs = xs} hf q ev) with S.runs-sim n tv f r q
    ... | _ , q′ , Sim.nRet r′ = _ , qRet hf q′ (rets n tv r′ (map argVal xs) ev) , rVals {n} {tv} {xs} r′
    body-printed n {tv} r (CBody.bCut {f = f} hf q) with S.runs-sim n tv f r q
    ... | _ , q′ , Sim.nCut = _ , qCut hf q′ , rCut
    body-printed n {tv} r (CBody.bEnd {f = f} hf q) with S.runs-sim n tv f r q
    ... | _ , q′ , Sim.nEnd r′ = _ , qEnd hf q′ , rCut
    body-printed n {tv} r (CBody.bTail {f = f} {a = a} hf q te b) with S.runs-sim n tv f r q
    ... | _ , q′ , Sim.nOut r1 with tails n tv a r1 te
    ... | τ1′ , r1′ with body-printed n r1′ b
    ... | r″ , b′ , en = r″ , qTail hf q′ r1 te r1′ b′ , en
    body-printed n r (CBody.bExt hf x) = _ , qExt hf r x , rOut
