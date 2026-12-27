-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- framePass step 3, the whole program (plan 0.16 §3): TopComp's theorem
-- of the program progSlotsOk passes, its premises of names Names.agda's
-- theorems for the register model's configuration. What is left: the
-- trusted run premise (Top.RunC), the register file's widths and room for
-- the regions and slots (fitsV, roomS), the stack pointer's width and push
-- the convention's (scW, pushP, spW21), and the signatures' parameters,
-- the convention's registers and the functions' results among the names
-- (sigIn, protoIn, retIn).
-- (cp: the memory cell's bits less one, Flow.Sem's Floats' cellP)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕC
import Data.Integer.Base as ℤC
open import Data.Bool.Base using (Bool)

module Anamorph.Flow.Frame.Slots.Link.Final (cp : ℕ) (dn : Bool) where

open import Haskell.Prelude using (List; String; Maybe; Integer; _++_)
import Haskell.Prim.Tuple as HT
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Live using (LiveCfg)
open import Anamorph.Flow.Sem using (Floats; RegFile)
open import Anamorph.Flow.Sem.Prog hiding (depthOf)
open import Anamorph.Flow.Frame.Sp using (SpCfg)
open import Anamorph.Flow.Frame.Slots (ℤC.+_ (ℕC.suc cp)) dn
open import Anamorph.Flow.Model.Cfg using (ModelCfg; FnCfg; liveCfgOf; modelNames)
open import Anamorph.Flow.Frame.Slots.Link.Comp cp dn using (module SlotsComp)
open import Anamorph.Flow.Frame.Slots.Link.TopComp cp dn using (module SlotsTopComp)
open import Anamorph.Flow.Frame.Slots.Link.Names cp dn using (module SlotsNames)

module SlotsFinal (cfg : LiveCfg) (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (pd : pDown P ≡ dn) (E : Env cp) (progP : List Func) (sc : SpCfg)
  (frOf : Func → Maybe (List Region HT.× FrameIO)) (push : Conv → Integer) (ns : List String)
  (md : ModelCfg) (p : FnCfg) (e : cfg ≡ liveCfgOf md p) (extra : List String) (ens : ns ≡ modelNames md ++ extra)
  (ok : SlotsComp.okP cfg F RFof P pd E progP sc frOf push ns ≡ Haskell.Prelude.True) where

  module N = SlotsNames.OkN cfg F RFof P pd E progP sc frOf push ns md p e extra ens ok

  progSimFinal : _
  progSimFinal = λ fitsV scW pushP spW21 roomS sigIn protoIn retIn virtNS tails →
    SlotsTopComp.OkF.progSimOk cfg F RFof P pd E progP sc frOf push ns ok
      N.ovR N.ovV fitsV (N.Left.sigNV sigIn protoIn retIn) N.sigNS (N.Left.pfresh sigIn protoIn retIn)
      (N.Left.spNS sigIn protoIn retIn) (N.Left.lkNS sigIn protoIn retIn) (N.Left.mdNS sigIn protoIn retIn)
      (N.Left.retNV sigIn protoIn retIn) N.selfPart (N.Left.slotNC sigIn protoIn retIn) N.clobNV scW pushP spW21 N.slotSelf roomS virtNS tails

  outsideFinal : _
  outsideFinal = λ fitsV scW pushP spW21 roomS sigIn protoIn retIn virtNS tails →
    SlotsTopComp.OkF.outsideOk cfg F RFof P pd E progP sc frOf push ns ok
      N.ovR N.ovV fitsV (N.Left.sigNV sigIn protoIn retIn) N.sigNS (N.Left.pfresh sigIn protoIn retIn)
      (N.Left.spNS sigIn protoIn retIn) (N.Left.lkNS sigIn protoIn retIn) (N.Left.mdNS sigIn protoIn retIn)
      (N.Left.retNV sigIn protoIn retIn) N.selfPart (N.Left.slotNC sigIn protoIn retIn) N.clobNV scW pushP spW21 N.slotSelf roomS virtNS tails

  outsideCutFinal : _
  outsideCutFinal = λ fitsV scW pushP spW21 roomS sigIn protoIn retIn virtNS tails →
    SlotsTopComp.OkF.outsideCutOk cfg F RFof P pd E progP sc frOf push ns ok
      N.ovR N.ovV fitsV (N.Left.sigNV sigIn protoIn retIn) N.sigNS (N.Left.pfresh sigIn protoIn retIn)
      (N.Left.spNS sigIn protoIn retIn) (N.Left.lkNS sigIn protoIn retIn) (N.Left.mdNS sigIn protoIn retIn)
      (N.Left.retNV sigIn protoIn retIn) N.selfPart (N.Left.slotNC sigIn protoIn retIn) N.clobNV scW pushP spW21 N.slotSelf roomS virtNS tails

  outsideAllFinal : _
  outsideAllFinal = λ fitsV scW pushP spW21 roomS sigIn protoIn retIn virtNS tails →
    SlotsTopComp.OkF.outsideAllOk cfg F RFof P pd E progP sc frOf push ns ok
      N.ovR N.ovV fitsV (N.Left.sigNV sigIn protoIn retIn) N.sigNS (N.Left.pfresh sigIn protoIn retIn)
      (N.Left.spNS sigIn protoIn retIn) (N.Left.lkNS sigIn protoIn retIn) (N.Left.mdNS sigIn protoIn retIn)
      (N.Left.retNV sigIn protoIn retIn) N.selfPart (N.Left.slotNC sigIn protoIn retIn) N.clobNV scW pushP spW21 N.slotSelf roomS virtNS tails

  outsideCutAllFinal : _
  outsideCutAllFinal = λ fitsV scW pushP spW21 roomS sigIn protoIn retIn virtNS tails →
    SlotsTopComp.OkF.outsideCutAllOk cfg F RFof P pd E progP sc frOf push ns ok
      N.ovR N.ovV fitsV (N.Left.sigNV sigIn protoIn retIn) N.sigNS (N.Left.pfresh sigIn protoIn retIn)
      (N.Left.spNS sigIn protoIn retIn) (N.Left.lkNS sigIn protoIn retIn) (N.Left.mdNS sigIn protoIn retIn)
      (N.Left.retNV sigIn protoIn retIn) N.selfPart (N.Left.slotNC sigIn protoIn retIn) N.clobNV scW pushP spW21 N.slotSelf roomS virtNS tails
