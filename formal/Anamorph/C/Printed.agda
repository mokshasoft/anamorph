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
module Anamorph.C.Printed where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Product.Base using (Σ; _×_)
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import Data.Maybe.Base using (just)
open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (+_)
import Haskell.Prim.Maybe as HM

open import Anamorph.C.Cont
open import Anamorph.C.Exec using (CSt)
open import Anamorph.C.Prog using (module CProg)
open import Anamorph.C.Steps
open import Anamorph.C.Tree using (CTree)
open import Anamorph.Flow.Target using (LiveCfg)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Ends using (Back; SameEnd)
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
  open Prog cfg F RFof P E prog using (retSt; byEntry; spW; spOf; TailEnter; ExtLeave; Enter; Leave; callerBase)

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

  -- A call that returned, of the printed C: the function's run from a state
  -- related to where the call enters it, and after it memory as the
  -- caller finds it (σ′).
  record PDone (B : Back) (n k tv : ℕ) (args : List Reg) (avs : List ℕ) (c : Conv) (σ σ′ : St) (ev : List Event) : Set where
    constructor pdone
    field
      {fn}       : Func
      {σi σe ρ′} : St
      {τ}        : CSt
      {end}      : PEnd
      here   : lookupM (+ tv) byEntry ≡ HM.Just fn
      enter  : Enter tv σ args avs c σi
      start  : Same n tv σi τ
      run    : PBody n tv τ ev end
      ends   : EndR n (HM.Just σe) end
      leave  : Leave k c (fRets fn) (callerBase σ args avs) σ σe ρ′
      same   : SameEnd B c σ′ ρ′

  record PCut (n tv : ℕ) (args : List Reg) (avs : List ℕ) (c : Conv) (σ : St) (ev : List Event) : Set where
    constructor pcut
    field
      {σi}  : St
      {τ}   : CSt
      {end} : PEnd
      enter : Enter tv σ args avs c σi
      start : Same n tv σi τ
      run   : PBody n tv τ ev end
      ends  : EndR n HM.Nothing end
