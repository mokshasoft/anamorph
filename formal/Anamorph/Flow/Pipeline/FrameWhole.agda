-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- framePass, the whole of it, of the whole program:
-- the returns given the results, step 1 and
-- step 2 (Pipeline/Frame.agda's Chain1), step 3 from outside, at a call
-- into the program by a caller of (2) such as the system's call of its
-- entry (Pipeline/FrameStep3.agda), and dse twice after it (Pipeline/
-- FrameSlots.agda's Chain3b). Where the program passes step 3's check
-- (`WithOk`), and step 3 holds at the call (`Step3At`: each run of the
-- call in the third version is one of the fourth's, the same events and
-- memory, and a run cut inside the call one of the fourth's; FrameStep3's
-- `step3At` gives it): from the same caller, framePass's output makes the
-- same events as the lifted program and ends the same, and a run
-- cut inside the call is one of the output's (`frame-whole`, a `Joins`);
-- `whole` the same with any chain after framePass, and `whole-mid` with
-- the passes after it (Pipeline/FrameMid.agda), so from the lifted program
-- to the last version.
-- `frame-eq`: the last version of framePass is the extracted code's
-- (Frame/Pass.agda's framePassA, which Frame.hs runs). Where the program fails
-- the check, step 3 takes no frame and dse's guard is off, so step 3 and
-- its dse are the identity and Chain1 is the whole (`frame-eq-none`).
-- Each step's premises are one value, stated where the step is (Prem1,
-- Prem3b, MidPrem).
-- (cp: the memory cell's bits less one; dn: the stack grows down)
open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (Bool)

module Anamorph.Flow.Pipeline.FrameWhole (cp : ℕ) (dn : Bool) where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Nat.Base using (suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names using (AddrMap)
open import Anamorph.Prim.Names.Laws using (_∈N_)
open import Anamorph.Prim.Names.Maps using (In)
open import Anamorph.Flow.Live using (LiveCfg; lcAll; lcMachine; lcOverlaps; lcSigs)
open import Anamorph.Flow.Live.Back using (ResRegsOf)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Frame.Sp using (SpCfg; SpAt; scSp; scMachine; scOver)
open import Anamorph.Flow.Frame.Slots.Types using (Region; FrameIO)
open import Anamorph.Flow.FixCall using (params)
open import Anamorph.Flow.Model.Cfg using (ModelCfg; FnCfg; liveCfgOf; modelNames)
open import Anamorph.Flow.Pipeline.FrameModel using (framePassA-model; framePre-model)
open import Anamorph.Flow.Sem using (Floats; RegFile; sigAt; done; cut)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.Compose using (Good; Dones; Cuts; Chain; backOf; _++C_)
open import Anamorph.Flow.Frame.Slots.Link.Comp cp dn using (module SlotsComp)
open import Anamorph.Flow.Pipeline.FrameStep3 cp dn using (module FrameStep3)
open import Anamorph.Flow.Pipeline.FrameMid using (MidIn; module FrameMid)
open import Anamorph.Flow.Pipeline.Frame using (module FrameSound; module Prem1R; Joins; join)
import Anamorph.Flow.Frame.Pass as FP
open import Anamorph.Flow.Frame.Rets using (retsAnn)
open import Relation.Binary.PropositionalEquality using (cong)
import Data.Integer.Base as ℤC
open import Anamorph.Flow.Pipeline.FrameSlots cp dn using (module FrameSlots)

-- framePassA's join of its steps: where framePre fails, so does step 3.
glue : ∀ (S : HM.Maybe (List Region HT.× FrameIO) → List Block → List Block) → (∀ b → S HM.Nothing b ≡ b)
     → ∀ R fr (m : HM.Maybe (List Block)) b3 → b3 ≡ HM.maybe R (λ x → x) m → (m ≡ HM.Nothing → fr ≡ HM.Nothing)
     → S fr b3 ≡ HM.maybe R (S fr) m
glue S sN R fr HM.Nothing   b3 e n = trans (cong (λ z → S z b3) (n refl)) (trans (sN b3) e)
glue S sN R fr (HM.Just b2) b3 e n = cong (S fr) e

module FrameWhole {F : Floats cp} {P : Proto} {E : Env cp}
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

  module FS = FrameSound F P E dn cfg RFof FO spMach spNV ra selfPart prog0 rsOf sc mi≡ ov≡ sigPlain offsOf spEq cfgDOf
                 using (prog3; Prem1; module Chain1; pre-eq; annF; dseF; okOf; sp-rets; tails3of)

  module SC = SlotsComp cfg F RFof P pd E FS.prog3 sc frOf push ns
                 using (okP; frC; pointedC; ownC; isC2C; module Ok; progId)

  -- Where the program fails step 3's check, framePassA takes no frame:
  -- the code's version is the third (Chain1's output, its theorem the
  -- whole).
  frame-eq-none : ∀ f → fBlocks (FS.dseF f)
                ≡ FP.framePassA (ℤC.+_ (suc cp)) dn cfg (cfgDOf f) (cfgSOf (FS.dseF f)) sc (fEntry f) (offsOf (FS.annF f)) (rsOf f) HM.Nothing (fBlocks f)
  frame-eq-none f =
    glue (FP.frameSlots (ℤC.+_ (suc cp)) dn (lcOverlaps cfg) (cfgSOf (FS.dseF f)) sc (map regName (rsOf f))) (λ b → refl)
         (retsAnn cfg (rsOf f) (fBlocks f)) HM.Nothing
         (FP.framePre (ℤC.+_ (suc cp)) dn cfg (cfgDOf f) sc (fEntry f) (offsOf (FS.annF f)) (rsOf f) (fBlocks f))
         (fBlocks (FS.dseF f)) (FS.pre-eq f) (λ _ → refl)

  -- Where the program passes step 3's check.
  module WithOk (ok : SC.okP ≡ True) where
    module FSL = FrameSlots cfg F RFof P pd E FO spMach spNV ra selfPart FS.prog3 sc SC.frC (SC.Ok.closedC ok) push SC.pointedC SC.ownC SC.isC2C
                   cfgSOf fRets using (Prem3b; module Chain3b; post-eq; memF; dse5F; dse6F; progM; prog4; prog5; prog6)

    -- Step 3 at a call (Pipeline/FrameStep3.agda, whose step3At gives it
    -- of Final's premises, for this program).
    module S3 = FrameStep3 cfg F RFof P pd E FS.prog3 sc frOf push ns md p e extra ens ok using (Step3At; step3At)

    -- The calls of a version of the program, done and cut, as the chains
    -- have them.
    Ds : List Func → Dones
    Ds pr n k = done (Prog.callsAt cfg F RFof P E pr n k)

    Ks : List Func → Cuts
    Ks pr n k = cut (Prog.callsAt cfg F RFof P E pr n k)

    -- framePass's steps 1 and 2, step 3 where it holds at the call, then
    -- any chain from step 3's output.
    joined : ∀ G → FS.Prem1 G → ∀ {D : Dones} {K : Cuts} → Chain G (backOf cfg) (Ds FSL.prog4) (Ks FSL.prog4) D K
           → Joins G (backOf cfg) S3.Step3At (Ds prog0) (Ks prog0) D K
    joined G p1 {D} {K} post =
      join {G} {backOf cfg} {Ds prog0} {Ds FS.prog3} {Ds FSL.prog4} {D} {Ks prog0} {Ks FS.prog3} {Ks FSL.prog4} {K} S3.Step3At (FS.Chain1.chain G p1)
        (λ n k {tv} {args} {avs} {c} {σ} {σ′} {ev} q d → proj₁ q {σ′} {ev} d)
        (λ n k {tv} {args} {avs} {c} {σ} {ev} q x → proj₂ q {ev} x)
        post

    -- dse twice after step 3 (its input's tail calls and results: the
    -- lifted program's, mapped)
    post3 : ∀ G → FS.Prem1 G → FSL.Prem3b → Chain G (backOf cfg) (Ds FSL.prog4) (Ks FSL.prog4) (Ds FSL.prog6) (Ks FSL.prog6)
    post3 G p1 p3 = FSL.Chain3b.chain3b G (FS.tails3of (Prem1R.tails0 p1)) (λ _ _ _ → refl) p3

    -- framePass, the whole of it: from the same caller, its output makes
    -- the same events as the lifted program and ends the same
    -- (j-done), and a run cut inside the call is one of the output's (j-cut).
    frame-whole : ∀ G → FS.Prem1 G → FSL.Prem3b → Joins G (backOf cfg) S3.Step3At (Ds prog0) (Ks prog0) (Ds FSL.prog6) (Ks FSL.prog6)
    frame-whole G p1 p3 = joined G p1 (post3 G p1 p3)

    -- framePass and any chain after it, from its output.
    whole : ∀ G → FS.Prem1 G → FSL.Prem3b → ∀ {D : Dones} {K : Cuts} → Chain G (backOf cfg) (Ds FSL.prog6) (Ks FSL.prog6) D K
          → Joins G (backOf cfg) S3.Step3At (Ds prog0) (Ks prog0) D K
    whole G p1 p3 {D} {K} mid = joined G p1 (post3 G p1 p3 ++C mid)

    -- framePass and the passes after it (Pipeline/FrameMid.agda, their
    -- input framePass's output, of the same configuration and register
    -- files): from the same caller, the last version makes the same events
    -- as the lifted program and ends the same (j-done); a run cut
    -- inside the call is one of the last's (j-cut).
    whole-mid : ∀ G → FS.Prem1 G → FSL.Prem3b
              → (mi : MidIn F P) → FrameMid.MidPrem F P E cfg RFof FO spMach spNV ra selfPart mi FSL.prog6 G
              → Joins G (backOf cfg) S3.Step3At (Ds prog0) (Ks prog0)
                      (FrameMid.Dlast F P E cfg RFof FO spMach spNV ra selfPart mi FSL.prog6) (FrameMid.Klast F P E cfg RFof FO spMach spNV ra selfPart mi FSL.prog6)
    whole-mid G p1 p3 mi mp = whole G p1 p3 (FrameMid.mid-chain F P E cfg RFof FO spMach spNV ra selfPart mi FSL.prog6 G mp)

    -- The last version of framePass is the code's (Frame/Pass.agda's
    -- framePassA, which Frame.hs runs), given the function's choice there
    -- step 3's and none where framePre fails, and its results the
    -- function's own.
    frame-eq : ∀ f fr → SC.frC (FS.dseF f) ≡ fr
             → (FP.framePre (ℤC.+_ (suc cp)) dn cfg (cfgDOf f) sc (fEntry f) (offsOf (FS.annF f)) (rsOf f) (fBlocks f) ≡ HM.Nothing → fr ≡ HM.Nothing)
             → map regName (rsOf f) ≡ fRets f
             → fBlocks (FSL.dse6F (FS.dseF f))
               ≡ FP.framePassA (ℤC.+_ (suc cp)) dn cfg (cfgDOf f) (cfgSOf (FS.dseF f)) sc (fEntry f) (offsOf (FS.annF f)) (rsOf f) fr (fBlocks f)
    frame-eq f fr e1 e2 er =
      trans (FSL.post-eq (FS.dseF f))
        (trans (cong (λ z → FP.frameSlots (ℤC.+_ (suc cp)) dn (lcOverlaps cfg) (cfgSOf (FS.dseF f)) sc z (SC.frC (FS.dseF f)) (fBlocks (FS.dseF f)))
                     (trans (FS.sp-rets (FS.annF f)) (sym er)))
          (trans (cong (λ z → FP.frameSlots (ℤC.+_ (suc cp)) dn (lcOverlaps cfg) (cfgSOf (FS.dseF f)) sc (map regName (rsOf f)) z (fBlocks (FS.dseF f))) e1)
            (glue (FP.frameSlots (ℤC.+_ (suc cp)) dn (lcOverlaps cfg) (cfgSOf (FS.dseF f)) sc (map regName (rsOf f))) (λ b → refl)
                  (retsAnn cfg (rsOf f) (fBlocks f)) fr
                  (FP.framePre (ℤC.+_ (suc cp)) dn cfg (cfgDOf f) sc (fEntry f) (offsOf (FS.annF f)) (rsOf f) (fBlocks f))
                  (fBlocks (FS.dseF f)) (FS.pre-eq f) e2)))

    -- the same of Frame.hs's configuration (liveCfgA: the model's, of no
    -- signatures and no names): framePass reads the model's fields alone
    frame-eqH : ∀ (q : FnCfg) f fr → SC.frC (FS.dseF f) ≡ fr
              → (FP.framePre (ℤC.+_ (suc cp)) dn (liveCfgOf md q) (cfgDOf f) sc (fEntry f) (offsOf (FS.annF f)) (rsOf f) (fBlocks f) ≡ HM.Nothing → fr ≡ HM.Nothing)
              → map regName (rsOf f) ≡ fRets f
              → fBlocks (FSL.dse6F (FS.dseF f))
                ≡ FP.framePassA (ℤC.+_ (suc cp)) dn (liveCfgOf md q) (cfgDOf f) (cfgSOf (FS.dseF f)) sc (fEntry f) (offsOf (FS.annF f)) (rsOf f) fr (fBlocks f)
    frame-eqH q f fr e1 e2 er =
      trans (frame-eq f fr e1
               (λ h → e2 (trans (sym (trans (cong (λ c → FP.framePre (ℤC.+_ (suc cp)) dn c (cfgDOf f) sc (fEntry f) (offsOf (FS.annF f)) (rsOf f) (fBlocks f)) e)
                                           (framePre-model (ℤC.+_ (suc cp)) dn md p q (cfgDOf f) sc (fEntry f) (offsOf (FS.annF f)) (rsOf f) (fBlocks f)))) h))
               er)
        (trans (cong (λ c → FP.framePassA (ℤC.+_ (suc cp)) dn c (cfgDOf f) (cfgSOf (FS.dseF f)) sc (fEntry f) (offsOf (FS.annF f)) (rsOf f) fr (fBlocks f)) e)
               (framePassA-model (ℤC.+_ (suc cp)) dn md p q (cfgDOf f) (cfgSOf (FS.dseF f)) sc (fEntry f) (offsOf (FS.annF f)) (rsOf f) fr (fBlocks f)))
