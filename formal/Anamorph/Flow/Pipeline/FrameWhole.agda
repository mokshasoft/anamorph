-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- framePass, the whole of it, of the whole program (plan 0.16, section 3,
-- "framePass into the chain"): the returns given the results, step 1 and
-- step 2 (Pipeline/Frame.agda's Chain1), step 3 from outside, at a call
-- into the program by a caller of (2) such as the system's call of its
-- entry (Slots/Link/Final.agda), and dse twice after it (Pipeline/
-- FrameSlots.agda's Chain3b). Where the program passes step 3's check
-- (`WithOk`): `Step3At`, step 3 at a call (each run of the call in the
-- third version is one of the fourth's, the same events and memory, and a
-- run cut inside the call one of the fourth's), holds from outside of
-- Final's premises (`step3At`), and `Joined` joins the chains by it: from
-- the same caller, framePass's output makes the same events as the lifted
-- program and leaves the same memory (`join-done`), and a run cut inside
-- the call is one of the output's (`join-cut`); `Whole` the same with
-- the passes after framePass (Pipeline/Sound.agda's MidSound) appended
-- (Compose's `_++C_`), so from the lifted program to the last version.
-- `frame-eq`: the last version of framePass is the extracted code's
-- (Frame/Pass.agda's framePassA, which Frame.hs runs). Where the program fails
-- the check, step 3 takes no frame and dse's guard is off, so step 3 and
-- its dse are the identity and Chain1 is the whole (`frame-eq-none`).
-- The premises' types are inferred from where they are
-- used: Final's (the trusted run premise for every run of the call, the
-- register file's widths and room, the convention's, the names'),
-- Chain1's and Chain3b's.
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
open import Anamorph.Flow.Sem using (Floats; RegFile; sigAt; Name; St; bytes; Event; done; cut)
open import Anamorph.Flow.Sem.Eval using (SameMem)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.Compose using (Good; _++C_)
open import Anamorph.Flow.Pipeline.Sound using (module MidSound)
open import Anamorph.Flow.Frame.Slots.Stale cp dn using (module StaleE)
open import Anamorph.Flow.Frame.Slots.Link.Comp cp dn using (module SlotsComp)
open import Anamorph.Flow.Frame.Slots.Link.Final cp dn using (module SlotsFinal)
open import Anamorph.Flow.Pipeline.Frame using (module FrameSound; module Join)
import Anamorph.Flow.Frame.Pass as FP
open import Anamorph.Flow.Frame.Rets using (retsAnn)
open import Relation.Binary.PropositionalEquality using (cong)
import Data.Integer.Base as ℤC
open import Anamorph.Flow.Pipeline.FrameSlots cp dn using (module FrameSlots)

-- A type in Set (pins a binder's sort where the rest is inferred).
OfSet : Set → Set
OfSet A = A

-- Alike but on no address: the same memory.
alike-mem : ∀ {F Ok σ τ} → StaleE.Alike F Ok (λ _ → False) σ τ → ∀ a → bytes σ a ≡ bytes τ a
alike-mem A a = sym (StaleE.a-mem A a refl)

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
                 using (prog3; module Chain1; pre-eq; annF; dseF; sp-rets; tails3of)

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
    module FN = SlotsFinal cfg F RFof P pd E FS.prog3 sc frOf push ns md p e extra ens ok using (outsideAllFinal; outsideCutAllFinal)

    module FSL = FrameSlots cfg F RFof P pd E FO spMach spNV ra selfPart FS.prog3 sc SC.frC (SC.Ok.closedC ok) push SC.pointedC SC.ownC SC.isC2C
                   cfgSOf fRets using (module Chain3b; post-eq; prog4; prog6; dse6F)

    -- From the same caller (one of (2), outside the program), framePass's
    -- output makes the same events and leaves the same memory. (Chain1's,
    -- Chain3b's and Final's premises, in that order; then the call: its
    -- depth and site, step 3's case, the index's kept set, floor and entry
    -- stack pointer, the call's data, Final's premises of the call, the
    -- trusted run premise, the caller's G, and the input's run.)
    -- Step 3 at a call: each run of the call in the third version is one
    -- of the fourth's, the same events and memory, and a run cut inside the
    -- call is one of the fourth's.
    Step3At : ℕ → ℕ → ℕ → List Reg → List ℕ → Conv → St → Set
    Step3At n k tv args avs c σ =
      (∀ {σ′ ev} → done (Prog.callsAt cfg F RFof P E FS.prog3 n k) tv args avs c σ σ′ ev
                 → Σ St (λ τ′ → done (Prog.callsAt cfg F RFof P E FSL.prog4 n k) tv args avs c σ τ′ ev × SameMem σ′ τ′))
      × (∀ {ev} → cut (Prog.callsAt cfg F RFof P E FS.prog3 n k) tv args avs c σ ev → cut (Prog.callsAt cfg F RFof P E FSL.prog4 n k) tv args avs c σ ev)

    -- Step3At from a theorem whose runs end related by A, a relation
    -- that gives the same memory.
    asStep3 : ∀ {n k tv args avs c σ} (A : St → St → Set) → (∀ {σ′ τ′} → A σ′ τ′ → SameMem σ′ τ′)
            → (∀ {σ′ ev} → done (Prog.callsAt cfg F RFof P E FS.prog3 n k) tv args avs c σ σ′ ev
                         → Σ St (λ τ′ → done (Prog.callsAt cfg F RFof P E FSL.prog4 n k) tv args avs c σ τ′ ev × A σ′ τ′))
            → (∀ {ev} → cut (Prog.callsAt cfg F RFof P E FS.prog3 n k) tv args avs c σ ev → cut (Prog.callsAt cfg F RFof P E FSL.prog4 n k) tv args avs c σ ev)
            → Step3At n k tv args avs c σ
    asStep3 A am sd sc′ = (λ d → proj₁ (sd d) , proj₁ (proj₂ (sd d)) , am (proj₂ (proj₂ (sd d)))) , sc′

    -- Step 3 holds at a call from outside, of Final's premises: theirs
    -- (the register file's widths and room, the convention's, the names'),
    -- then the call's (depth and site, step 3's case, the index's kept set,
    -- floor and entry stack pointer, the call's data, the state's bytes
    -- and laws, fresh arguments, a call of the program, the call's
    -- registers) and the trusted run premise, for every run done or cut.
    step3At : _
    step3At = λ fitsV scW pushP spW21 roomS sigIn protoIn retIn virtNS tails n k e1 (K : ℕ → Bool) (fl s0 : ℕ)
                tv args avs c σ t c′ xs hb okk af neg ga
                (rp : ∀ {σ′ : St} {ev : List Event} → OfSet _) (rc : ∀ {ev : List Event} → OfSet _) →
      asStep3 {suc n} {k} {tv} {args} {avs} {c} {σ} _ (λ al → alike-mem al)
        (λ {σ′} {ev} d → FN.outsideAllFinal fitsV scW pushP spW21 roomS sigIn protoIn retIn virtNS tails n k e1
                {K , ((λ _ → False) , (fl , s0))} {tv} {args} {avs} {c} {σ} {t} {c′} {xs} hb okk af neg ga (λ {σ″} {ev″} → rp {σ″} {ev″}) {σ′} {ev} d)
        (λ {ev} x → FN.outsideCutAllFinal fitsV scW pushP spW21 roomS sigIn protoIn retIn virtNS tails n k e1
                {K , ((λ _ → False) , (fl , s0))} {tv} {args} {avs} {c} {σ} {t} {c′} {xs} hb okk af neg ga (λ {ev″} → rc {ev″}) {ev} x)

    -- framePass, the whole of it, where step 3 holds at the call.
    -- (Join's join-done and join-cut, Q = Step3At.)
    module Joined (G : Good) gOk tails0 retsAt0 ovSelf spKept sp0Kept retsPlain sp0Virt spCanon B64 frameIn premD tails3 retsAt3 premD5 premD6 =
      Join {G = G} Step3At (FS.Chain1.chain G gOk tails0 retsAt0 ovSelf spKept sp0Kept retsPlain sp0Virt spCanon B64 frameIn premD)
        (λ n k {tv} {args} {avs} {c} {σ} {σ′} {ev} q d → proj₁ q {σ′} {ev} d)
        (λ n k {tv} {args} {avs} {c} {σ} {ev} q x → proj₂ q {ev} x)
        (FSL.Chain3b.chain3b G tails3 retsAt3 premD5 premD6)

    -- framePass and the passes after it (Pipeline/Sound.agda's MidSound,
    -- its input framePass's output, of the same configuration and
    -- register files): from the same caller, the last version makes the
    -- same events as the lifted program and leaves the same memory
    -- (join-done); a run cut inside the call is one of the last's
    -- (join-cut). (Chain1's and Chain3b's premises, Chain3b's tails Chain1's mapped;
    -- MidSound's, its Files'
    -- and its Run's, in their order.)
    module Whole (G : Good) gOk tails0 retsAt0 ovSelf spKept sp0Kept retsPlain sp0Virt spCanon B64 frameIn premD premD5 premD6
      ps eDse eSep eFold eConst eThread eConds eCases ePrune eWebs eBound cfgF RFf FOf mcAt (L : Integer → Set) lookAt pickAt wcAt bcAt kAt
      pc seedsOf sigs spMachF raF selfPartF
      okOF okMixF allSub clobOF listedF touchF clobFitF wFrameF listed8
      gOkF tailsLift pp fnsP gP sgO namesB factsB premR fnOK premD1 premD2 prem4 prem5 prem6 facts6 premD7 premD8 =
      Join {G = G} Step3At (FS.Chain1.chain G gOk tails0 retsAt0 ovSelf spKept sp0Kept retsPlain sp0Virt spCanon B64 frameIn premD)
        (λ n k {tv} {args} {avs} {c} {σ} {σ′} {ev} q d → proj₁ q {σ′} {ev} d)
        (λ n k {tv} {args} {avs} {c} {σ} {ev} q x → proj₂ q {ev} x)
        (FSL.Chain3b.chain3b G (FS.tails3of tails0) (λ _ _ _ → refl) premD5 premD6
          ++C MidSound.Files.Run.chain ps eDse eSep eFold eConst eThread eConds eCases ePrune eWebs eBound F P E cfg cfgF RFof RFf FO FOf
                mcAt L lookAt pickAt wcAt bcAt kAt FSL.prog6 pc seedsOf sigs spMach spMachF spNV ra raF selfPart selfPartF
                okOF okMixF allSub clobOF listedF touchF clobFitF wFrameF listed8
                G gOkF tailsLift pp fnsP gP sgO namesB factsB premR fnOK premD1 premD2 prem4 prem5 prem6 facts6 premD7 premD8)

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
