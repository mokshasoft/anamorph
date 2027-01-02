-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The one theorem (C.Whole) of the passes that run: framePass, all its
-- steps, and the passes after it (Pipeline.FrameWhole's `whole-mid`), then
-- each function's structured C and its printing. So from a call into the
-- lifted program `prog0` to the printed C of the last version.
-- The telescope is FrameWhole's, whose comments say what each is.
open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (Bool)

module Anamorph.Whole (cp : ℕ) (dn : Bool) where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Nat.Base using (suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names using (AddrMap)
open import Anamorph.Prim.Names.Member using (_∈N_; In)
open import Anamorph.Flow.Target using (lcAll; lcMachine; lcOverlaps; lcSigs; LiveCfg; params)
open import Anamorph.Flow.Live.Back using (ResRegsOf)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Frame.Sp using (SpCfg; SpAt; scSp; scMachine; scOver)
open import Anamorph.Flow.Frame.Slots.Types using (Region; FrameIO)
open import Anamorph.Flow.Model.Cfg using (ModelCfg; FnCfg; liveCfgOf; modelNames)
open import Anamorph.Flow.Sem using (Floats; RegFile; sigAt; done; cut)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.Compose using (Chain; _++C_)
open import Anamorph.Flow.Sem.Ends using (backOf; Cuts; Dones; Good; Joins)
open import Anamorph.Flow.Pipeline.FrameMid using (MidIn; module MidInR; module FrameMid)
open import Anamorph.Flow.Pipeline.Frame using (module FrameSound; module Prem1R; join)
import Data.Integer.Base as ℤC
open import Anamorph.C.Check using (Tab)
open import Anamorph.C.Prog using (module CProg)
open import Anamorph.C.Printed using (FunP)
open import Anamorph.C.Tree using (CTree)
open import Anamorph.C.Whole using (module Whole)
open import Anamorph.Spec using (module Claim)
open import Anamorph.Flow.Pipeline.FrameWhole cp dn using (module FrameWhole)
open import Anamorph.Fuel using (Fuel)

module Lifted {F : Floats cp} {P : Proto} {E : Env cp}
  (cfg : LiveCfg) (RFof : ℕ → RegFile cfg) (FO : FloatsOK cfg F) (pd : pDown P ≡ dn)
  (spMach : regName (pSp P) ∈N lcAll cfg) (spNV : pVirtual P (regName (pSp P)) ≡ False)
  (ra : ResRegsOf cfg) (selfPart : SelfPart cfg)
  -- framePass's input, the lifted functions, and each function's results
  (prog0 : List Func) (rsOf : Func → List Reg)
  -- step 1's configuration and offsets
  (sc : SpCfg) (mi≡ : scMachine sc ≡ lcMachine cfg) (ov≡ : scOver sc ≡ lcOverlaps cfg (regName (scSp sc)))
  (sigPlain : ∀ tv ps p → sigAt (lcSigs cfg) tv ≡ HM.Just ps → In p (params ps)
            → not (elem (regName p) (scOver sc) || regName p == sp0Name) ≡ True)
  (offsOf : Func → AddrMap SpAt) (spEq : scSp sc ≡ pSp P)
  -- step 2's and step 3b's configurations, of each function (Frame.hs's cfgD, cfgS)
  (cfgDOf cfgSOf : Func → LiveCfg)
  -- step 3's choice (Program.hs's frames), the convention's pushes, the
  -- names no region has, and the register model's configuration
  (frOf : Func → HM.Maybe (List Region HT.× FrameIO)) (push : Conv → Integer) (ns : List String)
  (md : ModelCfg) (p : FnCfg) (e : cfg ≡ liveCfgOf md p) (extra : List String) (ens : ns ≡ modelNames md ++ extra) where
  module FW = FrameWhole {F} {P} {E} cfg RFof FO pd spMach spNV ra selfPart prog0 rsOf sc mi≡ ov≡ sigPlain offsOf spEq cfgDOf cfgSOf frOf push ns md p e extra ens

  module Passed (ok : FW.SC.okP ≡ True) (G : Good) (p1 : FW.FS.Prem1 G) (p3 : FW.WithOk.FSL.Prem3b ok)
    (mi : MidIn F P) (mp : FrameMid.MidPrem F P E cfg RFof FO spMach spNV ra selfPart mi (FW.WithOk.FSL.prog6 ok) G) where
    open MidInR mi using (cfgF; RFf)

    -- the last version
    prog : List Func
    prog = FrameMid.progLast F P E cfg RFof FO spMach spNV ra selfPart mi (FW.WithOk.FSL.prog6 ok)

    module Printing (treeOf : Func → List CTree) (tabOf : Func → Tab) (nn : Fuel)
      (fp : ∀ n tv → FunP cfgF F (RFf tv) (CProg.callsC cfgF F RFf P E prog treeOf n tv)) where
      module Wh = Whole cfgF F RFf P E prog treeOf tabOf nn fp

      module Of (checked : Wh.SL.AllChecked) enters tails where
        module W′ = Wh.Of checked enters tails (FW.WithOk.whole-mid ok G p1 p3 mi mp)

        -- what Anamorph.Spec claims, of the lifted program and this C
        right : Claim.Holds F P E cfg RFof prog0 cfgF RFf prog treeOf fp G (backOf cfg) (FW.WithOk.S3.Step3At ok)
        right = record
          { right-done = λ n k {tv} {args} {avs} {c} {σ} {σ′} {ev} → W′.printed-done n k {tv} {args} {avs} {c} {σ} {σ′} {ev}
          ; right-cut  = λ n k {tv} {args} {avs} {c} {σ} {ev} → W′.printed-cut n k {tv} {args} {avs} {c} {σ} {ev} }
