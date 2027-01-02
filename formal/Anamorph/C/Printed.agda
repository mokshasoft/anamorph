-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The printed C of a whole program, joined with its structured C.
-- `FunP`: how one function is printed, over the C's states: what its
-- statements do there, how they are cut, what its expressions' values are,
-- the relation to the machine's states, and that each is matched from
-- related states (C.PrintLink gives it of the proved printer).
-- `PBody`: a function of the program run as its printed C.
-- `body-printed`: each run of a function as its structured C, its calls
-- nested at most n deep, is one as its printed C: the same events, the same
-- values returned, in related states.
-- Where a run goes on in another function (a tail call), that function's C
-- starts in a state related to where the machine's does: `tails`, asked of
-- the printing of calls, which is not proved yet.
module Anamorph.C.Printed where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import Data.Maybe.Base using (just; nothing) renaming (Maybe to DMaybe; _>>=_ to _>>=ᵈ_)
open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (+_)
import Haskell.Prim.Maybe as HM

open import Anamorph.C.Cont
open import Anamorph.C.Exec using (CSt)
open import Anamorph.C.Link using (module CProg)
open import Anamorph.C.Steps
open import Anamorph.C.Tree using (CTree)
open import Anamorph.Flow.Target using (LiveCfg)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Prog
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Word using (mod2)

-- How a function is printed, its calls as the world Wd gives them.
record FunP (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd : World) : Set₁ where
  field
    X  : CSt → Stmt → CSt → List Event → Set
    K  : CSt → Stmt → List Event → Set
    V  : CSt → Expr → ℕ → Set
    R  : St → CSt → Set
    xs : ∀ {σ τ s σ′ e} → R σ τ → RunCore.Exec1 cfg F RF Wd σ s σ′ e → Σ CSt (λ τ′ → X τ s τ′ e × R σ′ τ′)
    ks : ∀ {σ τ s e} → R σ τ → RunCore.Cut1 cfg F RF Wd σ s e → K τ s e
    vs : ∀ {σ τ x v} → R σ τ → RunCore.evalS cfg F RF Wd σ x ≡ just v → V τ x v

-- How a run of the program ends: returned, these values; returned by a
-- function outside the program it ended in; or cut.
data PEnd : Set where
  pVals : List ℕ → CSt → PEnd
  pOut  : St → PEnd
  pCut  : PEnd

module PrintedProg (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env cp) (prog : List Func)
  (treeOf : Func → List CTree)
  -- each function's printing, its calls nested at most n deep
  (fp : ∀ n tv → FunP cfg F (RFof tv) (CProg.callsC cfg F RFof P E prog treeOf n tv)) where
  open Prog cfg F RFof P E prog using (retSt; byEntry; spW; spOf; TailEnter; ExtLeave; evalR)
  open CProg cfg F RFof P E prog treeOf using (callsC; module CBody)

  Same : ℕ → ℕ → St → CSt → Set
  Same n tv = FunP.R (fp n tv)

  PRuns : ℕ → ℕ → Func → CSt → List Event → FinalS CSt → Set
  PRuns n tv f = Steps.Runs CSt (FunP.X (fp n tv)) (FunP.K (fp n tv)) (FunP.V (fp n tv)) (treeOf f) (At (treeOf f) Kstop)

  -- the values a return gives
  data RetV (n tv : ℕ) (τ : CSt) : List Expr → List ℕ → Set where
    vNil  : RetV n tv τ [] []
    vCons : ∀ {e es v ws} → FunP.V (fp n tv) τ e v → RetV n tv τ es ws → RetV n tv τ (e ∷ es) (v ∷ ws)

  data PBody (n : ℕ) : ℕ → CSt → List Event → PEnd → Set where
    qRet  : ∀ {tv f τ e xs τe ws} → lookupM (+ tv) byEntry ≡ HM.Just f
          → PRuns n tv f τ e (sRet xs τe) → RetV n tv τe (map argVal xs) ws → PBody n tv τ e (pVals ws τe)
    qCut  : ∀ {tv f τ e} → lookupM (+ tv) byEntry ≡ HM.Just f → PRuns n tv f τ e sCut → PBody n tv τ e pCut
    qEnd  : ∀ {tv f τ e τe} → lookupM (+ tv) byEntry ≡ HM.Just f → PRuns n tv f τ e (sEnd τe) → PBody n tv τ e pCut
    -- a jump out of it: the other function's C, from a state related to
    -- where the machine's run of it starts
    qTail : ∀ {tv f τ e a τ1 σ1 σ1′ τ1′ e′ r} → lookupM (+ tv) byEntry ≡ HM.Just f
          → PRuns n tv f τ e (sOut (+ a) τ1) → Same n tv σ1 τ1 → TailEnter a σ1 σ1′ → Same n a σ1′ τ1′
          → PBody n a τ1′ e′ r → PBody n tv τ (e ++ˡ e′) r
    qExt  : ∀ {tv τ σ σe} → lookupM (+ tv) byEntry ≡ HM.Nothing → Same n tv σ τ
          → ExtLeave tv (Std []) (ext E tv [] (mod2 spW (spOf σ)) (bytes σ)) (spOf σ) σ σe
          → PBody n tv τ (ECall tv [] ∷ []) (pOut σe)

  -- The two ends: the values returned and states related, or both cut.
  data EndR (n : ℕ) : HM.Maybe St → PEnd → Set where
    rVals : ∀ {tv xs σe ws τe} → Same n tv σe τe → EndR n (HM.Just (retSt tv (map argReg xs) ws σe)) (pVals ws τe)
    rOut  : ∀ {σe} → EndR n (HM.Just σe) (pOut σe)
    rCut  : EndR n HM.Nothing pCut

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
