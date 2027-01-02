-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- What a program does as its functions' structured C: Flow.Sem.Prog's calls,
-- each function run as its tree (C.Sem).
module Anamorph.C.Prog where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Empty using (⊥)
open import Data.Integer.Base using (+_)
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import Data.Maybe.Base using (just)
open import Data.Nat.Base using (ℕ; suc; zero)
open import Data.Product.Base using (Σ; _,_; _×_)
open import Data.Sum.Base using (_⊎_)
import Haskell.Prim.Maybe as HM

open import Anamorph.C.Sem using (module CSemCore)
open import Anamorph.C.Tree using (CTree)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Graph using (Final; fCut; fEnd; fOut; fRet)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Target using (LiveCfg)
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Word using (mod2)

module CProg (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env cp) (prog : List Func)
  -- each function's structured C
  (treeOf : Func → List CTree) where
  open Prog cfg F RFof P E prog using (retSt; byEntry; spW; spOf; TailEnter; ExtLeave; ExtDone; Enter; Leave; callerBase; evalR)

  module CBody (Cs : ℕ → World) where
    CRuns : ℕ → Func → St → List Event → Final → Set
    CRuns tv f = CSemCore.RunsF cfg F (RFof tv) (Cs tv) (treeOf f)

    -- Flow.Sem.Prog's Body, of the structured C.
    data Body : ℕ → St → List Event → HM.Maybe St → Set where
      bRet  : ∀ {tv f σ e xs σe vs} → lookupM (+ tv) byEntry ≡ HM.Just f
            → CRuns tv f σ e (fRet xs σe) → evalR σe (map argVal xs) ≡ just vs
            → Body tv σ e (HM.Just (retSt tv (map argReg xs) vs σe))
      bCut  : ∀ {tv f σ e} → lookupM (+ tv) byEntry ≡ HM.Just f → CRuns tv f σ e fCut → Body tv σ e HM.Nothing
      bEnd  : ∀ {tv f σ e σe} → lookupM (+ tv) byEntry ≡ HM.Just f → CRuns tv f σ e (fEnd σe) → Body tv σ e HM.Nothing
      bTail : ∀ {tv f σ e a σ1 σ1′ e′ r} → lookupM (+ tv) byEntry ≡ HM.Just f
            → CRuns tv f σ e (fOut (+ a) σ1) → TailEnter a σ1 σ1′ → Body a σ1′ e′ r → Body tv σ (e ++ˡ e′) r
      bExt  : ∀ {tv σ σe} → lookupM (+ tv) byEntry ≡ HM.Nothing
            → ExtLeave tv (Std []) (ext E tv [] (mod2 spW (spOf σ)) (bytes σ)) (spOf σ) σ σe
            → Body tv σ (ECall tv [] ∷ []) (HM.Just σe)

  -- The calls of the function at k, nested at most n deep.
  callsC : ℕ → ℕ → World
  callsC zero k = record { done = ExtDone k ; cut = λ _ _ _ _ _ _ → ⊥ }
  callsC (suc n) k = record
    { done = λ tv args avs c σ σ′ ev →
        ExtDone k tv args avs c σ σ′ ev
        ⊎ Σ Func (λ f → (lookupM (+ tv) byEntry ≡ HM.Just f)
            × Σ St (λ σi → Enter tv σ args avs c σi × Σ St (λ σe → CBody.Body (callsC n) tv σi ev (HM.Just σe) × Leave k c (fRets f) (callerBase σ args avs) σ σe σ′)))
    ; cut  = λ tv args avs c σ ev → Σ St (λ σi → Enter tv σ args avs c σi × CBody.Body (callsC n) tv σi ev HM.Nothing) }
