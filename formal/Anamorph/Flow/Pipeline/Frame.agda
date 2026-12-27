-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- framePass in the pipeline's chain (plan 0.16, section 3, "framePass
-- into the chain"): of the code that runs (Frame/Pass.agda's framePre,
-- which Frame.hs calls), the returns given the results (Rets/Link), the
-- stack pointer's rewrite (Sp/Link) and dse by its guard (Pipeline/Dse),
-- each a program map of the lifted functions and each a pass of
-- Sem.Compose: in sequence, from the same caller the third version makes
-- the same events as the lifted program and leaves the same memory.
-- Step 1 is taken where its check takes the function (`okOf`); dse only
-- there, as framePre runs it. The versions' tail calls return what their
-- callers return where the lifted program's do (Sem.Tails: no step
-- makes a target).
module Anamorph.Flow.Pipeline.Frame where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Haskell.Data.Maybe using (isJust)
open import Data.Product.Base using (Σ; _,_; _×_)
open import Data.Nat.Base using (ℕ; _≤_; _<_; _^_)
import Data.Nat.Base as ℕ
open import Data.Integer.Base using (ℤ; +_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
import Haskell.Prim.Maybe as HM

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names using (AddrMap; lookupM)
open import Anamorph.Prim.Names.Laws using (_∈N_; _∉N_)
open import Anamorph.Prim.Names.Maps using (In; keyed)
open import Anamorph.Flow.Live using (LiveCfg; lcAll; lcMachine; lcOverlaps; lcSigs; dse)
open import Anamorph.Flow.Live.Back using (ResRegsOf)
open import Anamorph.Flow.Live.Dse using (map-map)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Rets using (retsKept)
open import Anamorph.Flow.Pipeline using (kept)
open import Anamorph.Flow.Pipeline.Targets using (map-blk; kept-tgt; dse-tgt)
open import Anamorph.Word using (mod2)
open import Anamorph.Flow.Frame.Sp.Sound using (module SpRels)
open import Anamorph.Flow.Pipeline.Dse using (module DseStage)
open import Anamorph.Flow.Frame.Rets using (retsAnn; annWith; annOk; retBlock; retTerm)
open import Anamorph.Flow.Frame.Rets.Link using (module RetsLink)
import Anamorph.Flow.Frame.Pass as FP
open import Anamorph.Flow.Frame.Sp using (SpCfg; SpAt; scSp; scMachine; scOver; spRewrite; spOk; rewriteBlock; rewriteTerm; rewriteAt; rewriteStmts)
open import Anamorph.Flow.Frame.Sp.Link using (module SpLink)
open import Anamorph.Flow.Sem using (Floats; RegFile; St; regs; sigAt; Name)
open import Anamorph.Flow.FixCall using (params)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.Compose using (Good; Pass; Chain; only; _▸_; Dones; Cuts; chain-done; chain-mid; chain-fin; chain-cut)
open import Anamorph.Flow.Sem.Eval using (SameMem)
open import Anamorph.Flow.Sem.SameLink using (module SameLink)
open import Anamorph.Flow.Sem.Tails using (TargetsIn; tgt-refl; tgt-trans; module TailsOf)
open import Anamorph.Flow.Control.Targets using (SubT)

-- ---------------------------------------------------------------------------
-- No step makes a target.

ret-sub : ∀ rs t → SubT t (retTerm rs t)
ret-sub rs (TRet xs)      x ()
ret-sub rs (TFall n)      x j = j
ret-sub rs (TGoto g)      x j = j
ret-sub rs (TIf c g n)    x j = j
ret-sub rs (TSwitch e cs) x j = j
ret-sub rs TEnd           x ()

ann-tgtB : ∀ (c : Bool) rs entry bs → TargetsIn entry bs (annWith c rs bs)
ann-tgtB True  rs entry bs = map-blk entry bs (retBlock rs) (λ b → ret-sub rs (bTerm b))
ann-tgtB False rs entry bs = tgt-refl entry bs

ann-tgt : ∀ cfg rs entry bs → TargetsIn entry bs (retsAnn cfg rs bs)
ann-tgt cfg rs entry bs = ann-tgtB (annOk cfg rs bs) rs entry bs

sp-term-sub : ∀ sc st t → SubT t (rewriteTerm sc st t)
sp-term-sub sc st (TRet xs)      x ()
sp-term-sub sc st (TFall n)      x j = j
sp-term-sub sc st (TGoto g)      x j = j
sp-term-sub sc st (TIf c g n)    x j = j
sp-term-sub sc st (TSwitch e cs) x j = j
sp-term-sub sc st TEnd           x ()

sp-blk-at : ∀ cfg sc b (m : HM.Maybe SpAt) → SubT (bTerm b) (bTerm (HM.maybe b (λ st0 → rewriteAt cfg sc st0 b) m))
sp-blk-at cfg sc b HM.Nothing    x j = j
sp-blk-at cfg sc b (HM.Just st0) x j = sp-term-sub sc (snd (rewriteStmts cfg sc st0 (bStmts b))) (bTerm b) x j

sp-blk : ∀ cfg sc offs b → SubT (bTerm b) (bTerm (rewriteBlock cfg sc offs b))
sp-blk cfg sc offs b = sp-blk-at cfg sc b (lookupM (bStart b) offs)

-- ---------------------------------------------------------------------------
-- Two chains joined by a step that keeps the events and the memory where
-- a premise of the call holds (step 3: from outside, at the program's
-- entry, its stale set empty).

module Join {G : Good} {D₁ D₂ D₃ D₄ : Dones} {K₁ K₂ K₃ K₄ : Cuts}
  (Q : ℕ → ℕ → ℕ → List Reg → List ℕ → Conv → St → Set)
  (c1 : Chain G D₁ K₁ D₂ K₂)
  (s3 : ∀ n k {tv args avs c σ σ′ ev} → Q n k tv args avs c σ → D₂ n k tv args avs c σ σ′ ev
      → Σ St (λ τ′ → D₃ n k tv args avs c σ τ′ ev × SameMem σ′ τ′))
  (s3cut : ∀ n k {tv args avs c σ ev} → Q n k tv args avs c σ → K₂ n k tv args avs c σ ev → K₃ n k tv args avs c σ ev)
  (c2 : Chain G D₃ K₃ D₄ K₄) where

  join-mid : ∀ n k {tv args avs c σ σ′ ev} → G k σ args avs → Q n k tv args avs c σ
           → Σ St (λ τ′ → D₂ n k tv args avs c σ τ′ ev × SameMem σ′ τ′)
           → Σ St (λ ρ′ → D₄ n k tv args avs c σ ρ′ ev × SameMem σ′ ρ′)
  join-mid n k {tv} {args} {avs} {c} {σ} {σ′} {ev} g q (τ′ , d , m) =
    chain-mid c2 n k {tv} {args} {avs} {c} {σ} {σ′} {ev} g
      (chain-fin {D₃} {n} {k} {tv} {args} {avs} {c} {σ} {σ′} {τ′} {ev} m (s3 n k {tv} {args} {avs} {c} {σ} {τ′} {ev} q d))

  -- from the same caller, the last version makes the same events as the
  -- first and leaves the same memory
  join-done : ∀ n k {tv args avs c σ σ′ ev} → G k σ args avs → Q n k tv args avs c σ → D₁ n k tv args avs c σ σ′ ev
            → Σ St (λ ρ′ → D₄ n k tv args avs c σ ρ′ ev × SameMem σ′ ρ′)
  join-done n k {tv} {args} {avs} {c} {σ} {σ′} {ev} g q d =
    join-mid n k {tv} {args} {avs} {c} {σ} {σ′} {ev} g q (chain-done c1 n k {tv} {args} {avs} {c} {σ} {σ′} {ev} g d)

  join-cut : ∀ n k {tv args avs c σ ev} → G k σ args avs → Q n k tv args avs c σ → K₁ n k tv args avs c σ ev → K₄ n k tv args avs c σ ev
  join-cut n k g q x = chain-cut c2 n k g (s3cut n k q (chain-cut c1 n k g x))

-- ---------------------------------------------------------------------------
-- framePass's steps 1 and 2, of the whole program.

module FrameSound {cp : ℕ} (F : Floats cp) (P : Proto) (E : Env cp) (dn : Bool)
  (cfg : LiveCfg) (RFof : ℕ → RegFile cfg) (FO : FloatsOK cfg F)
  (spMach : regName (pSp P) ∈N lcAll cfg) (spNV : pVirtual P (regName (pSp P)) ≡ False)
  (ra : ResRegsOf cfg) (selfPart : SelfPart cfg)
  -- framePass's input, the lifted functions, and each function's results
  (prog0 : List Func) (rsOf : Func → List Reg)
  -- step 1's configuration and each function's offsets (Frame.hs's)
  (sc : SpCfg) (mi≡ : scMachine sc ≡ lcMachine cfg) (ov≡ : scOver sc ≡ lcOverlaps cfg (regName (scSp sc)))
  (sigPlain : ∀ tv ps p → sigAt (lcSigs cfg) tv ≡ HM.Just ps → In p (params ps)
            → not (elem (regName p) (scOver sc) || regName p == sp0Name) ≡ True)
  (offsOf : Func → AddrMap SpAt) (spEq : scSp sc ≡ pSp P)
  -- step 2's configuration, of each function (Frame.hs's cfgD)
  (cfgDOf : Func → LiveCfg) where

  -- the returns given the results
  annF : Func → Func
  annF f = MkFunc (fEntry f) (retsAnn cfg (rsOf f) (fBlocks f)) (fRets f)

  prog1 : List Func
  prog1 = map annF prog0

  -- step 1, where its check takes the function
  spF : Func → Func
  spF f = HM.maybe f (λ us → MkFunc (fEntry f) us (fRets f)) (spRewrite cfg sc (fEntry f) (offsOf f) (fBlocks f))

  prog2 : List Func
  prog2 = map spF prog1

  -- the first two, of a lifted function
  g2 : Func → Func
  g2 f = spF (annF f)

  okOf : Func → Bool
  okOf f = isJust (spRewrite cfg sc (fEntry (annF f)) (offsOf (annF f)) (fBlocks (annF f)))

  retsOf : Func → List Name
  retsOf f = map regName (rsOf f)

  -- step 2 by its guard, where step 1 ran (framePre's fmap)
  dseF : Func → Func
  dseF f = MkFunc (fEntry (g2 f)) (kept (okOf f) (cfgDOf f) (retsOf f) (dse (cfgDOf f)) (fBlocks (g2 f))) (fRets (g2 f))

  prog3 : List Func
  prog3 = map dseF prog0

  -- Each keeps the function's entry, results and targets.
  sp-at : ∀ f (m : HM.Maybe (List Block)) → spRewrite cfg sc (fEntry f) (offsOf f) (fBlocks f) ≡ m
        → (fEntry (HM.maybe f (λ us → MkFunc (fEntry f) us (fRets f)) m) ≡ fEntry f)
        × (fRets (HM.maybe f (λ us → MkFunc (fEntry f) us (fRets f)) m) ≡ fRets f)
  sp-at f HM.Nothing  e = refl , refl
  sp-at f (HM.Just _) e = refl , refl

  sp-entry : ∀ f → fEntry (spF f) ≡ fEntry f
  sp-entry f = Data.Product.Base.proj₁ (sp-at f (spRewrite cfg sc (fEntry f) (offsOf f) (fBlocks f)) refl)

  sp-rets : ∀ f → fRets (spF f) ≡ fRets f
  sp-rets f = Data.Product.Base.proj₂ (sp-at f (spRewrite cfg sc (fEntry f) (offsOf f) (fBlocks f)) refl)

  sp-tgtC : ∀ f (c : Bool) → TargetsIn (fEntry f) (fBlocks f)
                                (fBlocks (HM.maybe f (λ us → MkFunc (fEntry f) us (fRets f)) (if c then HM.Just (map (rewriteBlock cfg sc (offsOf f)) (fBlocks f)) else HM.Nothing)))
  sp-tgtC f True  = map-blk (fEntry f) (fBlocks f) (rewriteBlock cfg sc (offsOf f)) (sp-blk cfg sc (offsOf f))
  sp-tgtC f False = tgt-refl (fEntry f) (fBlocks f)

  sp-tgt : ∀ f → TargetsIn (fEntry f) (fBlocks f) (fBlocks (spF f))
  sp-tgt f = sp-tgtC f (spOk cfg sc (fEntry f) (offsOf f) (fBlocks f))

  g2-entry : ∀ f → fEntry (g2 f) ≡ fEntry f
  g2-entry f = sp-entry (annF f)

  -- The third version is the code's (Frame/Pass.agda's framePre, which
  -- Frame.hs calls, the returns given the results where step 1's check
  -- fails).
  pre-at : ∀ f (m : HM.Maybe (List Block))
         → kept (isJust m) (cfgDOf f) (retsOf f) (dse (cfgDOf f)) (fBlocks (HM.maybe (annF f) (λ us → MkFunc (fEntry f) us (fRets f)) m))
           ≡ HM.maybe (retsAnn cfg (rsOf f) (fBlocks f)) (λ x → x) (fmap (kept True (cfgDOf f) (map regName (rsOf f)) (dse (cfgDOf f))) m)
  pre-at f HM.Nothing   = refl
  pre-at f (HM.Just us) = refl

  pre-eq : ∀ f → fBlocks (dseF f)
               ≡ HM.maybe (retsAnn cfg (rsOf f) (fBlocks f)) (λ x → x)
                   (FP.framePre (+ ℕ.suc cp) dn cfg (cfgDOf f) sc (fEntry f) (offsOf (annF f)) (rsOf f) (fBlocks f))
  pre-eq f = pre-at f (spRewrite cfg sc (fEntry f) (offsOf (annF f)) (fBlocks (annF f)))

  -- ---------------------------------------------------------------------------
  -- The chain.

  module SPL = SpLink cfg F RFof P E FO prog1 prog2 sc mi≡ ov≡ sigPlain offsOf spEq spMach spNV
  open SpRels cfg (RFof 0) sc using (B; spN; plainN; InFrame; spPoints)

  -- The third version's targets are the lifted function's, so its tail
  -- calls return what their callers return (step 3's input, Final's and
  -- Chain3b's tails).
  dseF-tgt : ∀ f → TargetsIn (fEntry f) (fBlocks f) (fBlocks (dseF f))
  dseF-tgt f = tgt-trans (tgt-trans (ann-tgt cfg (rsOf f) (fEntry f) (fBlocks f)) (sp-tgt (annF f)))
                 (kept-tgt (fEntry f) (okOf f) (cfgDOf f) (retsOf f) (dse (cfgDOf f)) (fBlocks (g2 f)) (dse-tgt (fEntry f) (cfgDOf f) (fBlocks (g2 f))))

  tails3of : TailsOf.Of.TailsOK cfg F RFof P E prog0 → TailsOf.Of.TailsOK cfg F RFof P E prog3
  tails3of = TailsOf.Mapped.tails-map cfg F RFof P E prog0 dseF g2-entry (λ f → sp-rets (annF f)) dseF-tgt

  module Chain1 (G : Good) (gOk : ∀ k σ (args : List Reg) (avs : List ℕ) → G k σ args avs → SPL.PP.OkAt k (regs σ))
    -- the lifted program's tail calls return what their callers return
    (tails0 : TailsOf.Of.TailsOK cfg F RFof P E prog0)
    -- each function's results, Frame.hs's, its own
    (retsAt0 : ∀ tv f → lookupM (+ tv) (keyed fEntry (λ f → f) prog0) ≡ HM.Just f → map regName (rsOf f) ≡ fRets f)
    -- step 1's (Sp/Link's Linked)
    (ovSelf : ∀ n → n ∈N lcOverlaps cfg n)
    (spKept : ∀ c → SPL.PP.touchB c spN ≡ False) (sp0Kept : ∀ c → SPL.PP.touchB c sp0Name ≡ False)
    (retsPlain : ∀ tv f → lookupM (+ tv) SPL.PP.byEntry ≡ HM.Just f → ∀ n → elem n (fRets f) ≡ True → plainN n ≡ True)
    (sp0Virt : pVirtual P sp0Name ≡ True)
    (spCanon : ∀ k ρ ρ′ → SPL.PP.OkAt k ρ → SPL.PP.OkAt k ρ′ → mod2 B (ρ spN) ≡ mod2 B (ρ′ spN) → (∀ n → plainN n ≡ True → ρ n ≡ ρ′ n)
             → ∀ n → elem n (scOver sc) ≡ True → ρ n ≡ ρ′ n)
    (B64 : B ≤ 64)
    (frameIn : ∀ tv f → lookupM (+ tv) SPL.PP.byEntry ≡ HM.Just f → ∀ s0 → s0 < 2 ^ B → pStack P s0 ≡ True
             → ∀ x → In x (spPoints (offsOf f) (fBlocks f)) → InFrame s0 x)
    -- step 2's, where its guard lets it run (Pipeline/Dse)
    (premD : ∀ tv f → lookupM (+ tv) (keyed fEntry (λ f → f) prog0) ≡ HM.Just f
           → (okOf f && retsKept (cfgDOf f) (retsOf f) (fBlocks (g2 f))) ≡ True
           → DseStage.DsePrem cfg F RFof P E FO prog2 prog3 spMach spNV ra selfPart tv (g2 f) (cfgDOf f)) where

    tails1 : TailsOf.Of.TailsOK cfg F RFof P E prog1
    tails1 = TailsOf.Mapped.tails-map cfg F RFof P E prog0 annF (λ _ → refl) (λ _ → refl) (λ f → ann-tgt cfg (rsOf f) (fEntry f) (fBlocks f)) tails0

    tails2 : TailsOf.Of.TailsOK cfg F RFof P E prog2
    tails2 = TailsOf.Mapped.tails-map cfg F RFof P E prog1 spF sp-entry sp-rets sp-tgt tails1

    tsR : SameLink.TailSub cfg F RFof P E prog0 prog1 spMach spNV
    tsR {n} {tv} {f} {σ} {e} {a} {σ1} = TailsOf.Of.tail-sub cfg F RFof P E prog0 tails0 {n} {tv} {f} {σ} {e} {a} {σ1}

    tsS : SameLink.TailSub cfg F RFof P E prog1 prog2 spMach spNV
    tsS {n} {tv} {f} {σ} {e} {a} {σ1} = TailsOf.Of.tail-sub cfg F RFof P E prog1 tails1 {n} {tv} {f} {σ} {e} {a} {σ1}

    tsD : SameLink.TailSub cfg F RFof P E prog2 prog3 spMach spNV
    tsD {n} {tv} {f} {σ} {e} {a} {σ1} = TailsOf.Of.tail-sub cfg F RFof P E prog2 tails2 {n} {tv} {f} {σ} {e} {a} {σ1}

    pR : Pass G _ _ _ _
    pR = RetsLink.RetsWhole.asPass cfg F RFof P E prog0 prog1 spMach spNV rsOf refl
           (λ {n} {tv} {f} {σ} {e} {a} {σ1} → tsR {n} {tv} {f} {σ} {e} {a} {σ1}) G

    pS : Pass G _ _ _ _
    pS = SPL.Linked.Whole.asPass selfPart ovSelf spKept sp0Kept retsPlain sp0Virt spCanon B64 frameIn refl
           (λ {n} {tv} {f} {σ} {e} {a} {σ1} → tsS {n} {tv} {f} {σ} {e} {a} {σ1}) G gOk

    pD : Pass G _ _ _ _
    pD = DseStage.DsePass.dsePass cfg F RFof P E FO prog2 prog3 spMach spNV ra selfPart dse refl
           prog0 g2 g2-entry okOf cfgDOf retsOf (map-map spF annF prog0) refl
           (λ {n} {tv} {f} {σ} {e} {a} {σ1} → tsD {n} {tv} {f} {σ} {e} {a} {σ1})
           (λ tv f e → trans (retsAt0 tv f e) (sym (sp-rets (annF f)))) premD G

    -- framePass's steps 1 and 2, of the whole program: from the same
    -- caller, the same events and memory
    chain : Chain G _ _ _ _
    chain = pR ▸ (pS ▸ only pD)
