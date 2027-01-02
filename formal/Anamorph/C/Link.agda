-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The structured C of a whole program, and the check of each function's
-- joined with the passes.
-- `CProg`: a program each function of which runs as its structured C
-- (C.Sem's RunsF) and not as its blocks; a call, a return and a jump out of
-- a function are Flow.Sem.Prog's.
-- `calls-struct`: where each function's check passes (`AllChecked`), what a
-- call may do in the program of blocks it may do in the program of
-- structured C, from the same state to the same state. C.Check.Sound says
-- it of one function in any world; a run keeps when its world may do more
-- (`WorldMono`), so by the depth of the calls it holds of the program.
-- `joins-struct`: so the structured C may stand for the last version in any
-- theorem of the passes (Pipeline.Frame's Joins).
module Anamorph.C.Link where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥)
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import Data.Maybe.Base using (just)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Integer.Base using (+_)
import Haskell.Prim.Maybe as HM

open import Anamorph.C.Check using (Tab; checkStruct)
open import Anamorph.C.Check.Sound using (module Top)
open import Anamorph.C.Sem using (module CSemCore)
open import Anamorph.C.Tree using (CTree)
open import Anamorph.Flow.Live using (LiveCfg)
open import Anamorph.Flow.Pipeline.Frame using (Joins)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Compose using (Back; Good; Dones; Cuts)
open import Anamorph.Flow.Sem.Graph using (Final; fRet; fEnd; fOut; fCut; module Graph; module GraphCore)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.IR.Expr
open import Anamorph.IR.Simplify using (Fuel)
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Word using (mod2)

-- One world may do all another may.
record _⊑_ (W W′ : World) : Set where
  field
    m-done : ∀ tv gs vs c σ σ′ ev → done W tv gs vs c σ σ′ ev → done W′ tv gs vs c σ σ′ ev
    m-cut  : ∀ tv gs vs c σ ev → cut W tv gs vs c σ ev → cut W′ tv gs vs c σ ev
open _⊑_

-- What runs in a world runs in one that may do more.
module WorldMono (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) {W W′ : World} (le : W ⊑ W′) where
  module R  = RunCore cfg F RF W
  module R′ = RunCore cfg F RF W′
  module G  = GraphCore cfg F RF W
  module G′ = GraphCore cfg F RF W′

  exec1-m : ∀ {σ s σ′ e} → R.Exec1 σ s σ′ e → R′.Exec1 σ s σ′ e
  exec1-m (RunCore.xAssign ev f)       = RunCore.xAssign ev f
  exec1-m (RunCore.xStore ea ev)       = RunCore.xStore ea ev
  exec1-m (RunCore.xCall et ea d fits) = RunCore.xCall et ea (m-done le _ _ _ _ _ _ _ d) fits
  exec1-m RunCore.xComment             = RunCore.xComment
  exec1-m RunCore.xIntrinsic           = RunCore.xIntrinsic

  exec-m : ∀ {σ ss σ′ e} → R.Exec σ ss σ′ e → R′.Exec σ ss σ′ e
  exec-m RunCore.xNil         = RunCore.xNil
  exec-m (RunCore.xCons x xs) = RunCore.xCons (exec1-m x) (exec-m xs)

  cut1-m : ∀ {σ s e} → R.Cut1 σ s e → R′.Cut1 σ s e
  cut1-m (RunCore.xCallCut et ea k) = RunCore.xCallCut et ea (m-cut le _ _ _ _ _ _ k)

  execCut-m : ∀ {σ ss e} → R.ExecCut σ ss e → R′.ExecCut σ ss e
  execCut-m (RunCore.cHere k)     = RunCore.cHere (cut1-m k)
  execCut-m (RunCore.cThere x xs) = RunCore.cThere (exec1-m x) (execCut-m xs)

  go-m : ∀ {σ t nx} → G.Go σ t nx → G′.Go σ t nx
  go-m GraphCore.gRet        = GraphCore.gRet
  go-m GraphCore.gEnd        = GraphCore.gEnd
  go-m GraphCore.gFall       = GraphCore.gFall
  go-m GraphCore.gGoto       = GraphCore.gGoto
  go-m (GraphCore.gIfT ev)   = GraphCore.gIfT ev
  go-m (GraphCore.gIfF ev)   = GraphCore.gIfF ev
  go-m (GraphCore.gSw ev cf) = GraphCore.gSw ev cf

  mutual
    runs-m : ∀ {bs a σ e fin} → G.Runs bs a σ e fin → G′.Runs bs a σ e fin
    runs-m GraphCore.rCut              = GraphCore.rCut
    runs-m (GraphCore.rStop lk x)      = GraphCore.rStop lk (exec-m x)
    runs-m (GraphCore.rStopIn lk x)    = GraphCore.rStopIn lk (execCut-m x)
    runs-m (GraphCore.rOut lk)         = GraphCore.rOut lk
    runs-m (GraphCore.rBlock lk x g t) = GraphCore.rBlock lk (exec-m x) (go-m g) (then-m t)

    then-m : ∀ {bs nx σ e fin} → G.Then bs nx σ e fin → G′.Then bs nx σ e fin
    then-m (GraphCore.tTo r) = GraphCore.tTo (runs-m r)
    then-m GraphCore.tRet    = GraphCore.tRet
    then-m GraphCore.tEnd    = GraphCore.tEnd

-- A program as its functions' structured C.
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

-- Each function's check passes, of its tree and its table.
module StructLink (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env cp) (prog : List Func)
  (treeOf : Func → List CTree) (tabOf : Func → Tab) (nn : Fuel) where
  module PP = Prog cfg F RFof P E prog
  module CC = CProg cfg F RFof P E prog treeOf

  AllChecked : Set
  AllChecked = ∀ tv f → lookupM (+ tv) PP.byEntry ≡ HM.Just f → checkStruct nn (treeOf f) (fBlocks f) (fEntry f) (tabOf f) ≡ True

  module Checked (ok : AllChecked) where
    fun-c : ∀ {W W′ : World} → W ⊑ W′ → ∀ tv f → lookupM (+ tv) PP.byEntry ≡ HM.Just f
          → ∀ {σ e fin} → Graph.Runs cfg F (RFof tv) W (fBlocks f) (fEntry f) σ e fin → CSemCore.RunsF cfg F (RFof tv) W′ (treeOf f) σ e fin
    fun-c {W} {W′} le tv f hf r =
      Top.struct-sound cfg F (RFof tv) W′ (treeOf f) (fBlocks f) (tabOf f) nn (fEntry f) (ok tv f hf)
        (WorldMono.runs-m cfg F (RFof tv) le r)

    body-c : ∀ {Cs Cs′ : ℕ → World} → (∀ k → Cs k ⊑ Cs′ k)
           → ∀ {tv σ e r} → PP.Body.Body Cs tv σ e r → CC.CBody.Body Cs′ tv σ e r
    body-c le (PP.Body.bRet hf r ev)   = CC.CBody.bRet hf (fun-c (le _) _ _ hf r) ev
    body-c le (PP.Body.bCut hf r)      = CC.CBody.bCut hf (fun-c (le _) _ _ hf r)
    body-c le (PP.Body.bEnd hf r)      = CC.CBody.bEnd hf (fun-c (le _) _ _ hf r)
    body-c le (PP.Body.bTail hf r t b) = CC.CBody.bTail hf (fun-c (le _) _ _ hf r) t (body-c le b)
    body-c le (PP.Body.bExt hf x)      = CC.CBody.bExt hf x

    calls-struct : ∀ n k → PP.callsAt n k ⊑ CC.callsC n k
    calls-struct zero k = record { m-done = λ _ _ _ _ _ _ _ d → d ; m-cut = λ _ _ _ _ _ _ x → x }
    calls-struct (suc n) k = record
      { m-done = λ { _ _ _ _ _ _ _ (inj₁ x) → inj₁ x
                   ; _ _ _ _ _ _ _ (inj₂ (f , hf , σi , en , σe , b , l)) → inj₂ (f , hf , σi , en , σe , body-c (calls-struct n) b , l) }
      ; m-cut  = λ { _ _ _ _ _ _ (σi , en , b) → σi , en , body-c (calls-struct n) b } }

    Dc : Dones
    Dc n k = done (CC.callsC n k)

    Kc : Cuts
    Kc n k = cut (CC.callsC n k)

    -- The structured C in place of the last version's blocks.
    joins-struct : ∀ {G : Good} {B : Back} {Q : ℕ → ℕ → ℕ → List Reg → List ℕ → Conv → St → Set} {D : Dones} {K : Cuts}
                 → Joins G B Q D K (λ n k → done (PP.callsAt n k)) (λ n k → cut (PP.callsAt n k)) → Joins G B Q D K Dc Kc
    joins-struct j = record
      { j-done = λ n k {tv} {args} {avs} {c} {σ} {σ′} {ev} g q d →
          let (ρ , d′ , m) = Joins.j-done j n k {tv} {args} {avs} {c} {σ} {σ′} {ev} g q d
          in ρ , m-done (calls-struct n k) tv args avs c σ ρ ev d′ , m
      ; j-cut  = λ n k {tv} {args} {avs} {c} {σ} {ev} g q x →
          m-cut (calls-struct n k) tv args avs c σ ev (Joins.j-cut j n k {tv} {args} {avs} {c} {σ} {ev} g q x) }
