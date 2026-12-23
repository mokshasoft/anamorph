-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- foldTemps, for one function of the program (plan 0.16, section 3, the
-- whole program, item 3): its theorem as linking asks it (`FunSim`). The
-- input's run crosses to the output's calls (SameLink.Crossing), where
-- foldTemps's theorem holds with the world's premises proved of the
-- program's calls (Sem.Worlds); how it ends (`FMatch`) gives linking's
-- relation, given check (1) (`RetsKept`).
module Anamorph.Flow.Fold.Link where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (+_)
import Data.Bool.Base as DB
open import Relation.Binary.PropositionalEquality using (subst; sym; trans; cong)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Live using (LiveCfg; lcAll; lcCallRd; lcOverlaps)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Sem using (St; regs; bytes; Floats; RegFile; module RegFile; Name)
open import Anamorph.Flow.Sem.Graph using (Final; fRet; fEnd; fOut; fCut; module Graph)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.Same using (module SameW)
open import Anamorph.Flow.Sem.SameLink
open import Anamorph.Flow.Sem.Ret using (eval-world)
open import Anamorph.Flow.Sem.Worlds using (module ProgWorlds)
open import Anamorph.Flow.Fold using (FoldCfg; fcLive; foldTemps)
open import Anamorph.Flow.Fold.Graph using (module FoldGraph; module FoldTemps)
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Prim.Names.Laws using (_∈N_)

import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Anamorph.Prim.Names.Maps using (In)

module FoldLink (fc : FoldCfg) (F : Floats) (RF : RegFile (fcLive fc)) (P : Proto) (E : Env) (FO : FloatsOK (fcLive fc) F)
  (progP progQ : List Func)
  (okMix : ∀ (S : Name → Bool) ρ₁ ρ₂ → (∀ n m → m ∈N lcOverlaps (fcLive fc) n → S n ≡ S m)
         → RegFile.Ok RF ρ₁ → RegFile.Ok RF ρ₂ → RegFile.Ok RF (λ m → DB.if S m then ρ₁ m else ρ₂ m))
  (clobClosed : ∀ c n m → m ∈N lcOverlaps (fcLive fc) n
              → Prog.clobB (fcLive fc) F RF P E progQ c n ≡ Prog.clobB (fcLive fc) F RF P E progQ c m)
  (retsClosed : ∀ tv f c → lookupM (+ tv) (Prog.byEntry (fcLive fc) F RF P E progQ) ≡ HM.Just f → ∀ n m → m ∈N lcOverlaps (fcLive fc) n
              → (elem n (fRets f) || Prog.clobB (fcLive fc) F RF P E progQ c n) ≡ (elem m (fRets f) || Prog.clobB (fcLive fc) F RF P E progQ c m))
  (modesClob : ∀ c r v → In (r HT., v) (pModes P) → Prog.clobB (fcLive fc) F RF P E progQ c (regName r) ≡ True)
  (spRd  : ∀ t → regName (pSp P) ∈N lcCallRd (fcLive fc) t)
  (sp0Rd : ∀ t → sp0Name ∈N lcCallRd (fcLive fc) t)
  (spAll  : regName (pSp P) ∈N lcAll (fcLive fc)) (spNV : pVirtual P (regName (pSp P)) ≡ False)
  (sp0All : sp0Name ∈N lcAll (fcLive fc)) where
  private
    cfg : LiveCfg
    cfg = fcLive fc
  open RegFile RF
  open SameLink cfg F RF P E progP progQ spAll spNV
  open ProgRet cfg F RF using (evalR)

  module _ (n : ℕ) (cs : CallsSim n) (cc : CallsCut n) where
    open SameW cfg F RF (PP.callsAt n) (PQ.callsAt n) using (Sm; s-regs; s-mem; FinSm; fsRet; fsEnd; fsOut; fsCut; evs-same; same-ok; runs-world)
    open FoldGraph fc F RF (PQ.callsAt n) FO using (FMatch; fmRet; fmEnd; fmOut; fmCut; FDone; fdone; ProgOK; ResCfg; RetCfg)
    open FoldTemps fc F RF (PP.callsAt n) (PQ.callsAt n) FO using (FoldsTo; folds-to; module Sound)
    open ProgWorlds fc F RF FO P E progQ okMix clobClosed retsClosed modesClob spRd sp0Rd spAll sp0All n using (foldWorld; ownWorld)

    evR : ∀ {σ τ} → Sm σ τ → ∀ es → evalR σ es ≡ evalR τ es
    evR {σ} {τ} q es = trans (sym (eval-world cfg F RF (PP.callsAt n) σ es)) (trans (evs-same q es) (eval-world cfg F RF (PP.callsAt n) τ es))

    fin-f : ∀ f {fin mid fin′} → FinCov (fRets f) fin → FinSm fin mid → FMatch mid fin′ → FinR (fRets f) fin fin′
    fin-f f c (fsRet {xs} {σ} {τ} q) (fmRet {ys = ys} {τ = τ′} rr hl hm) =
      fr-ret (proj₁ rr
             , (λ vs h → trans (sym (eval-world cfg F RF (PQ.callsAt n) τ′ (map argVal ys)))
                              (proj₂ rr vs (trans (eval-world cfg F RF (PQ.callsAt n) τ (map argVal xs)) (trans (sym (evR q (map argVal xs))) h))))
             , (λ m h → inj₁ (c m h)) , (λ a → trans (s-mem q a) (hm a)))
    fin-f f c (fsEnd q) (fmEnd hr hm) = fr-end
    fin-f f c (fsOut q) (fmOut hr hm) = fr-out ((λ m h _ → trans (s-regs q m) (hr m h)) , (λ a → trans (s-mem q a) (hm a)))
    fin-f f c fsCut     fmCut         = fr-cut

    fold-fin : ∀ f {τ e fin} → FinCov (fRets f) fin → FoldsTo (foldTemps fc (fBlocks f)) (fEntry f) τ e fin
             → Σ Final (λ fin′ → Graph.Runs cfg F RF (PQ.callsAt n) (foldTemps fc (fBlocks f)) (fEntry f) τ e fin′ × FinR (fRets f) fin fin′)
    fold-fin f c (folds-to mid w (fdone fin′ r′ m)) = fin′ , r′ , fin-f f c w m

  -- foldTemps's theorem, of one function: given check (1) and the
  -- statements' premise and the configuration's (as foldTemps's theorem).
  fold-fun : ∀ f → RetsKept f
           → (∀ n → FoldGraph.ProgOK fc F RF (PQ.callsAt n) FO (fBlocks f))
           → (∀ n → FoldGraph.ResCfg fc F RF (PQ.callsAt n) FO) → (∀ n → FoldGraph.RetCfg fc F RF (PQ.callsAt n) FO)
           → FunSim f (MkFunc (fEntry f) (foldTemps fc (fBlocks f)) (fRets f))
  fold-fun f K PO RC RT n cs cc ((hr , hm) , o₁ , o₂ , _) r =
    fold-fin n cs cc f (kept-fin n f K r)
      (FoldTemps.Sound.fold-cont fc F RF (PP.callsAt n) (PQ.callsAt n) FO (Crossing.same-world n cs cc)
         (ProgWorlds.foldWorld fc F RF FO P E progQ okMix clobClosed retsClosed modesClob spRd sp0Rd spAll sp0All n)
         (ProgWorlds.ownWorld fc F RF FO P E progQ okMix clobClosed retsClosed modesClob spRd sp0Rd spAll sp0All n)
         (RC n) (RT n) (fBlocks f) (PO n) o₂
         (SameW.runs-world cfg F RF (PP.callsAt n) (PQ.callsAt n) (Crossing.same-world n cs cc) (fBlocks f) (SameW.same-ok hr hm o₁ o₂) r))

  -- Of every function: the whole program.
  foldF : Func → Func
  foldF f = MkFunc (fEntry f) (foldTemps fc (fBlocks f)) (fRets f)

  module Whole (pe : progQ ≡ map foldF progP) (ts : TailSub)
    (kept : ∀ tv f → lookupM (+ tv) PP.byEntry ≡ HM.Just f → RetsKept f)
    (progOK : ∀ tv f → lookupM (+ tv) PP.byEntry ≡ HM.Just f → ∀ n → FoldGraph.ProgOK fc F RF (PQ.callsAt n) FO (fBlocks f))
    (resCfg : ∀ n → FoldGraph.ResCfg fc F RF (PQ.callsAt n) FO) (retCfg : ∀ n → FoldGraph.RetCfg fc F RF (PQ.callsAt n) FO) where
    open MappedWhole foldF (λ _ → refl) (λ _ → refl) pe (λ {n} {tv} {f} {σ} {e} {a} {σ1} → ts {n} {tv} {f} {σ} {e} {a} {σ1}) public
    open Whole (λ tv f e → fold-fun f (kept tv f e) (progOK tv f e) resCfg retCfg) public
