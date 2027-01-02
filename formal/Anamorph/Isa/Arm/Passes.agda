-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads modules agda2hs compiles; formal/check.sh refuses
-- what --safe would.)
--
-- From ARM's instructions to the last version of the passes: what ARM does
-- in a call of one of a program's functions, the program does that the
-- passes leave, the last before the C (`arm-done`, `arm-cut`): the same
-- events, and the same memory after it. It is Anamorph.Isa.Arm.Prog's
-- theorem and the passes' (Anamorph.Flow.Pipeline.FrameWhole's whole-mid),
-- one after the other, and nothing is asked between them: the passes start
-- from the program the lifter's blocks make, in its world, with its register
-- files.
--
-- What the passes ask is asked here as their theorem has it: of the
-- configurations, of the program where a check lets a pass run, and of the
-- caller. What Anamorph.Isa.Arm.Prog asks (`Plain`, `listed`, `found`) is
-- shown of ARM's register model and of decoded words in
-- Anamorph.Isa.Arm.Whole (`plain`, `good`, `found`). Of any configuration
-- here: at ARM's own, Agda would compute it at each step.
open import Anamorph.Flow.Live using (LiveCfg)
open import Anamorph.Flow.Sem hiding (cut)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Isa.Part using (PartWrite)
open import Anamorph.Isa.Writes.Sound using (Temps)
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt using (Stmt; Conv)
open import Data.Integer.Base using (ℤ; +_)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Nat.Base as ℕ using (ℕ)
open import Haskell.Prelude using (String; Bool; True; False)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

module Anamorph.Isa.Arm.Passes (cfg : LiveCfg) (F : Floats 7) (RFof : ℕ → RegFile cfg) (PWof : ∀ k → PartWrite cfg (RFof k))
  (tmp : ℕ → W → Reg) (T : ∀ Wd k → Temps cfg F (RFof k) Wd tmp) (cv : ℤ → Conv) (Stack : ℕ → Bool) (virt : String → Bool) (E : Env 7) where

open import Data.Product.Base using (∃; _×_; _,_)
import Data.Bool.Base as DB
open import Haskell.Prelude using (Integer; elem; not; _||_; _==_)
import Haskell.Prim.List as HL
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

open import Anamorph.Flow.FixCall using (params)
open import Anamorph.Flow.Frame.Slots.Types using (Region; FrameIO)
open import Anamorph.Flow.Frame.Sp using (SpCfg; SpAt; scSp; scMachine; scOver)
open import Anamorph.Flow.Model.Cfg using (ModelCfg; FnCfg; liveCfgOf; modelNames)
open import Anamorph.Flow.Live using (lcAll; lcMachine; lcOverlaps; lcSigs)
open import Anamorph.Flow.Live.Back using (ResRegsOf)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Pipeline.Frame using (Joins; module Joins)
open import Anamorph.Flow.Pipeline.FrameMid using (MidIn; module FrameMid)
open import Anamorph.Flow.Pipeline.FrameWhole 7 DB.true using (module FrameWhole)
open import Anamorph.Flow.Sem.Compose using (Good; Dones; Cuts)
open import Anamorph.Isa.Arm.Machine using (Fn; Done; Cut; Listed; words; entry)
open import Anamorph.Isa.Arm.Spec using (State; mem)
open import Anamorph.Isa.Arm.Prog cfg F RFof PWof tmp T cv Stack virt E using (protoA; module Program)
open import Anamorph.Prim.Names using (AddrMap; lookupM)
open import Anamorph.Prim.Names.Laws using (_∈N_)
import Anamorph.Prim.Names.Maps as Ix

module Decompiled
  -- the program (Anamorph.Isa.Arm.Prog)
  (fs : List Fn) (hole : ℤ → List Stmt) (rets : Fn → List Name) (Pl : Program.Plain fs hole rets)
  (listed : ∀ f → Ix.In f fs → Listed (words f))
  (found : ∀ f → Ix.In f fs → lookupM (+ entry f) (Program.byEntry fs hole rets) ≡ HM.Just (Program.func fs hole rets f))
  -- and what the passes take (Anamorph.Flow.Pipeline.FrameWhole)
  (FO : FloatsOK cfg F) (spMach : regName (pSp protoA) ∈N lcAll cfg) (spNV : virt (regName (pSp protoA)) ≡ False)
  (ra : ResRegsOf cfg) (selfPart : SelfPart cfg) (rsOf : Func → List Reg)
  (sc : SpCfg) (mi≡ : scMachine sc ≡ lcMachine cfg) (ov≡ : scOver sc ≡ lcOverlaps cfg (regName (scSp sc)))
  (sigPlain : ∀ tv ps p → sigAt (lcSigs cfg) tv ≡ HM.Just ps → Ix.In p (params ps)
            → not (elem (regName p) (scOver sc) || regName p == sp0Name) ≡ True)
  (offsOf : Func → AddrMap SpAt) (spEq : scSp sc ≡ pSp protoA)
  (cfgDOf cfgSOf : Func → LiveCfg)
  (frOf : Func → HM.Maybe (List Region HT.× FrameIO)) (push : Conv → Integer) (ns : List String)
  (md : ModelCfg) (fc : FnCfg) (e : cfg ≡ liveCfgOf md fc) (extra : List String) (ens : ns ≡ modelNames md HL.++ extra) where

  open Program fs hole rets using (prog; callees; callsAt; module At; module Through)

  -- (the passes' names are given all their arguments, each where it is used:
  -- a copy of their module with these is more than Agda has room for)
  module _ (ok : FrameWhole.SC.okP {F} {protoA} {E} cfg RFof FO refl spMach spNV ra selfPart prog rsOf sc mi≡ ov≡ sigPlain offsOf spEq cfgDOf cfgSOf
            frOf push ns md fc e extra ens ≡ True)
    (G : Good)
    (p1 : FrameWhole.FS.Prem1 {F} {protoA} {E} cfg RFof FO refl spMach spNV ra selfPart prog rsOf sc mi≡ ov≡ sigPlain offsOf spEq cfgDOf cfgSOf
            frOf push ns md fc e extra ens G)
    (p3 : FrameWhole.WithOk.FSL.Prem3b {F} {protoA} {E} cfg RFof FO refl spMach spNV ra selfPart prog rsOf sc mi≡ ov≡ sigPlain offsOf spEq cfgDOf cfgSOf
            frOf push ns md fc e extra ens ok)
    (mid : MidIn F protoA) where

    -- | framePass's output, and the last version's calls.
    framed : List Func
    framed = FrameWhole.WithOk.FSL.prog6 {F} {protoA} {E} cfg RFof FO refl spMach spNV ra selfPart prog rsOf sc mi≡ ov≡ sigPlain offsOf spEq cfgDOf cfgSOf
            frOf push ns md fc e extra ens ok

    Step3 : ℕ → ℕ → ℕ → List Reg → List ℕ → Conv → St → Set
    Step3 = FrameWhole.WithOk.S3.Step3At {F} {protoA} {E} cfg RFof FO refl spMach spNV ra selfPart prog rsOf sc mi≡ ov≡ sigPlain offsOf spEq cfgDOf cfgSOf
            frOf push ns md fc e extra ens ok

    module _ (mp : FrameMid.MidPrem F protoA E cfg RFof FO spMach spNV ra selfPart mid framed G) where

      Dlast : Dones
      Dlast = FrameMid.Dlast F protoA E cfg RFof FO spMach spNV ra selfPart mid framed
      Klast : Cuts
      Klast = FrameMid.Klast F protoA E cfg RFof FO spMach spNV ra selfPart mid framed

      -- the passes' theorem, of this program
      passes : Joins G Step3 (λ n k → done (callsAt n k)) (λ n k → World.cut (callsAt n k)) Dlast Klast
      passes = FrameWhole.WithOk.whole-mid {F} {protoA} {E} cfg RFof FO refl spMach spNV ra selfPart prog rsOf sc mi≡ ov≡ sigPlain offsOf spEq cfgDOf cfgSOf
            frOf push ns md fc e extra ens ok G p1 p3 mid mp

      module Call (n k t : ℕ) {σ : St} {s : State} (ag : At.SW._≈_ (callsAt n k) k σ s) where
        private module Th = Through Pl listed found {G} {Step3} {Dlast} {Klast} (Joins.j-done passes) (Joins.j-cut passes) n k t ag
        open Th public using (gs; vs)

        -- | A call ARM makes and that returns, the last version makes, with
        -- the same events, and leaves ARM's memory.
        arm-done : G k σ gs vs → Step3 n k t gs vs (cv (+ t)) σ → ∀ {e s′} → Done (callees n) t s e s′
                 → ∃ λ ρ → Dlast n k t gs vs (cv (+ t)) σ ρ e × (∀ a → bytes ρ a ≡ + mem s′ a)
        arm-done = Th.through

        -- | And one ARM is stopped in, the last version is stopped in after
        -- the same events.
        arm-cut : G k σ gs vs → Step3 n k t gs vs (cv (+ t)) σ → ∀ {e} → Cut (callees n) t s e → Klast n k t gs vs (cv (+ t)) σ e
        arm-cut = Th.through-cut
