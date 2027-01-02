-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- casesFromTests's driver, of one function and of the whole program:
-- each step it takes (casesStep, then the
-- blocks no longer reached dropped) keeps what a run from the entry does,
-- seen alike (Cases.Sound, Control.Sim), in one world; the steps in
-- sequence do, and so the driver, whatever the analysis picks. The first
-- step taken was on the function as given, so its guard is check (1) of
-- it. The configuration is the function's own, naming the registers as
-- the program's (Sem.CfgTr).
module Anamorph.Flow.Pipeline.Cases where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Empty using (⊥)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (subst; sym; trans; cong)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Cases using (casesStep)
open import Anamorph.Flow.Cases.Sound using (module CasesSound)
open import Anamorph.Flow.Control using (pruneUnreachable)
open import Anamorph.Flow.Control.Sim using (module Sim)
open import Anamorph.Flow.Target using (lcAll; LiveCfg)
open import Anamorph.Flow.Live.Back using (ResRegsOf)
open import Anamorph.Flow.Live.Dse using (module Dse; Match; mRet; mEnd; mOut; mCut; match-refl)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Live.Step using (module Steps)
open import Anamorph.Flow.Pipeline using (knownT; Passes; psCases; psPrune; guardM; pruneM; stepAt; casesLoop; casesNext; casesFrom)
open import Anamorph.Flow.Pipeline.Dse using (and-r)
open import Anamorph.Flow.Rets using (retsKept)
open import Anamorph.Flow.Rets.Sound using (module RetsSound)
open import Anamorph.Flow.Sem using (Floats; RegFile; Name; regs)
open import Anamorph.Flow.Sem.CallSpecs using (module CallSpecOf)
open import Anamorph.Flow.Sem.CfgTr using (Names; module CfgTr)
open import Anamorph.Flow.Sem.Compose using (Pass)
open import Anamorph.Flow.Sem.Ends using (Back; Good)
open import Anamorph.Flow.Sem.Graph using (Final; module Graph)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Sem.SameLink
open import Anamorph.Prim.Names.Member using (_∈N_; In)

match-trans : ∀ {c f₁ f₂ f₃} → Match c f₁ f₂ → Match c f₂ f₃ → Match c f₁ f₃
match-trans (mRet s₁ m₁) (mRet s₂ m₂) = mRet (λ n u → trans (s₁ n u) (s₂ n u)) (λ a → trans (m₁ a) (m₂ a))
match-trans (mEnd s₁ m₁) (mEnd s₂ m₂) = mEnd (λ n u → trans (s₁ n u) (s₂ n u)) (λ a → trans (m₁ a) (m₂ a))
match-trans (mOut s₁ m₁) (mOut s₂ m₂) = mOut (λ n u → trans (s₁ n u) (s₂ n u)) (λ a → trans (m₁ a) (m₂ a))
match-trans mCut mCut = mCut

and-l : ∀ (a : Bool) {b : Bool} → (a && b) ≡ True → a ≡ True
and-l True h = refl

just-inj : ∀ {A : Set} {x y : A} → HM.Just x ≡ HM.Just y → x ≡ y
just-inj refl = refl

guard-inv : ∀ b (m : HM.Maybe (List Block)) bs′ → guardM b m ≡ HM.Just bs′ → (b ≡ True) × (m ≡ HM.Just bs′)
guard-inv True  m bs′ h = refl , h

record Pruned (ps : Passes) (e : Integer) (m : HM.Maybe (List Block)) (bs′ : List Block) : Set where
  constructor pruned
  field
    pr-us : List Block
    pr-m  : m ≡ HM.Just pr-us
    pr-eq : psPrune ps e pr-us ≡ bs′

prune-inv : ∀ ps e (m : HM.Maybe (List Block)) bs′ → pruneM ps e m ≡ HM.Just bs′ → Pruned ps e m bs′
prune-inv ps e (HM.Just us) bs′ h = pruned us refl (just-inj h)

-- The blocks the driver may reach from a function's: by steps (the step
-- and the pruning parameters, which the positivity check would unfold).
data ReachFrom (step : List Block → Integer → Expr → Cases → HM.Maybe (List Block)) (prune : List Block → List Block) (bs0 : List Block)
     : List Block → Set where
  r0 : ∀ {bs} → bs ≡ bs0 → ReachFrom step prune bs0 bs
  rs : ∀ {bs us bs′} a x cs → ReachFrom step prune bs0 bs → step bs a x cs ≡ HM.Just us → prune us ≡ bs′ → ReachFrom step prune bs0 bs′

module CasesStage (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env cp) (FO : FloatsOK cfg F)
                  (progP progQ : List Func)
                  (spMach : regName (pSp P) ∈N lcAll cfg) (spNV : pVirtual P (regName (pSp P)) ≡ False)
                  (selfPart : SelfPart cfg) where
  open SameLink cfg F RFof P E progP progQ spMach spNV
  open RetsSound cfg F RFof P E progP progQ spMach spNV using (module ByParts)

  rfOf : ∀ (cfgA : LiveCfg) → Names cfg cfgA → ℕ → RegFile cfgA
  rfOf cfgA N tv = CfgTr.rfA cfg cfgA F (RFof tv) (Names.ovA N) (Names.partsA N) (Names.splitA N) (Names.regAtA N) (Names.miA N)

  -- What the driver's theorem asks of the function's configuration.
  record CasesPrem (tv : ℕ) (f : Func) (cfgA : LiveCfg) : Set where
    field
      cp-names : Names cfg cfgA
      cp-ra    : ResRegsOf cfgA
      cp-RN    : RetNamesOf cfgA
  open CasesPrem public

  module Fn (tv : ℕ) (f : Func) (cfgA : LiveCfg) (D : CasesPrem tv f cfgA) where
    private
      N   = cp-names D
      rfA = rfOf cfgA N tv
    open CfgTr cfg cfgA F (RFof tv) (Names.ovA N) (Names.partsA N) (Names.splitA N) (Names.regAtA N) (Names.miA N) using (module T; foA)

    -- the facts liveness's premise of each call needs, of a statement
    Facts : ℕ → Stmt → Set
    Facts n s = CallSpecOf.CallFacts cfg F RFof P E progQ selfPart cfgA tv rfA (λ _ o → o) (λ _ o → o) (Names.clobA N) (Names.partsA N) n s

    -- What a run from the entry does, the other blocks do, seen alike, in
    -- each world.
    Sim1 : List Block → List Block → Set
    Sim1 bs bs′ = ∀ n {σ e fin} → RegFile.Ok (RFof tv) (regs σ) → Graph.Runs cfg F (RFof tv) (PQ.callsAt n tv) bs (fEntry f) σ e fin
                → Σ Final (λ fin′ → Graph.Runs cfg F (RFof tv) (PQ.callsAt n tv) bs′ (fEntry f) σ e fin′ × Match cfgA fin fin′)

    st-fin : ∀ {bs″ n σ e fin mid} → Match cfgA fin mid
           → Σ Final (λ fin′ → Graph.Runs cfg F (RFof tv) (PQ.callsAt n tv) bs″ (fEntry f) σ e fin′ × Match cfgA mid fin′)
           → Σ Final (λ fin′ → Graph.Runs cfg F (RFof tv) (PQ.callsAt n tv) bs″ (fEntry f) σ e fin′ × Match cfgA fin fin′)
    st-fin m₁ (fin′ , r , m₂) = fin′ , r , match-trans m₁ m₂

    st-mid : ∀ {bs′ bs″} → Sim1 bs′ bs″ → ∀ n {σ e fin} → RegFile.Ok (RFof tv) (regs σ)
           → Σ Final (λ mid → Graph.Runs cfg F (RFof tv) (PQ.callsAt n tv) bs′ (fEntry f) σ e mid × Match cfgA fin mid)
           → Σ Final (λ fin′ → Graph.Runs cfg F (RFof tv) (PQ.callsAt n tv) bs″ (fEntry f) σ e fin′ × Match cfgA fin fin′)
    st-mid S₂ n o (mid , r , m₁) = st-fin {n = n} m₁ (S₂ n o r)

    sim-trans : ∀ {bs bs′ bs″} → Sim1 bs bs′ → Sim1 bs′ bs″ → Sim1 bs bs″
    sim-trans S₁ S₂ n o r = st-mid S₂ n o (S₁ n o r)

    -- one step
    step-done : ∀ n {us σ e fin} → Dse.Done cfgA F rfA (PQ.callsAt n tv) (PQ.callsAt n tv) (foA FO) us (fEntry f) σ e fin
              → Σ Final (λ fin′ → Graph.Runs cfg F (RFof tv) (PQ.callsAt n tv) (pruneUnreachable (fEntry f) us) (fEntry f) σ e fin′ × Match cfgA fin fin′)
    step-done n (Dse.done fin′ r m) = fin′ , T.From.runs (PQ.callsAt n tv) (Names.sigsA N) (Sim.prune-sim cfgA F rfA (PQ.callsAt n tv) (foA FO) r) , m

    calls-of : ∀ n bs → (∀ b → In b bs → ∀ s → In s (bStmts b) → Facts n s)
             → ∀ b → In b bs → Steps.AllCalls cfgA F rfA (PQ.callsAt n tv) (PQ.callsAt n tv) (bStmts b)
    calls-of n bs fs b i = CallSpecOf.all-calls cfg F RFof P E progQ selfPart cfgA tv rfA (λ _ o → o) (λ _ o → o) (Names.clobA N) (Names.partsA N)
                             n (bStmts b) (λ s j → fs b i s j)

    case-run : ∀ n bs a x cs us → casesStep cfgA bs a x cs ≡ HM.Just us → (∀ b → In b bs → ∀ s → In s (bStmts b) → Facts n s)
             → ∀ {σ e fin} → RegFile.Ok (RFof tv) (regs σ) → Graph.Runs cfgA F rfA (PQ.callsAt n tv) bs (fEntry f) σ e fin
             → Dse.Done cfgA F rfA (PQ.callsAt n tv) (PQ.callsAt n tv) (foA FO) us (fEntry f) σ e fin
    case-run n bs a x cs us h fs {σ} {e} {fin} o r =
      CasesSound.cases-ok cfgA F rfA (PQ.callsAt n tv) (foA FO) (cp-ra D) bs a x cs us h (calls-of n bs fs) {fEntry f} {σ} {e} {fin} o r

    step-sim : ∀ bs a x cs us → casesStep cfgA bs a x cs ≡ HM.Just us → (∀ n b → In b bs → ∀ s → In s (bStmts b) → Facts n s)
             → Sim1 bs (pruneUnreachable (fEntry f) us)
    step-sim bs a x cs us h fs n {σ} {e} {fin} o r =
      step-done n {us} {σ} {e} {fin} (case-run n bs a x cs us h (fs n) {σ} {e} {fin} o (T.To.runs (PQ.callsAt n tv) (Names.sigsA N) {bs} {fEntry f} {σ} {e} {fin} r))

    Reach : List Block → Set
    Reach = ReachFrom (casesStep cfgA) (pruneUnreachable (fEntry f)) (fBlocks f)

    -- The function's blocks as they were, or, check (1) of them, blocks
    -- that do what they do.
    RelB : List Block → Set
    RelB bs = (bs ≡ fBlocks f) ⊎ (RetsKept f × Sim1 (fBlocks f) bs)


    module Loop (ps : Passes) (eC : psCases ps ≡ casesStep) (eP : psPrune ps ≡ pruneUnreachable)
                (ok : Bool) (rets : List Name) (rEq : rets ≡ fRets f)
                (facts : ∀ bs → Reach bs → ∀ n b → In b bs → ∀ s → In s (bStmts b) → Facts n s) where

      cases-eq : ∀ bs a x cs us → psCases ps cfgA bs a x cs ≡ HM.Just us → casesStep cfgA bs a x cs ≡ HM.Just us
      cases-eq bs a x cs us h = trans (cong (λ C → C cfgA bs a x cs) (sym eC)) h

      prune-eq : ∀ us bs′ → psPrune ps (fEntry f) us ≡ bs′ → pruneUnreachable (fEntry f) us ≡ bs′
      prune-eq us bs′ h = trans (cong (λ Q → Q (fEntry f) us) (sym eP)) h

      kept-f : ∀ bs → bs ≡ fBlocks f → retsKept cfgA rets bs ≡ True → RetsKept f
      kept-f .(fBlocks f) refl h = ByParts.rets-keptA cfgA (Names.partsA (cp-names D)) f (subst (λ r → retsKept cfgA r (fBlocks f) ≡ True) rEq h)

      -- after a step: related, and reached
      rel-step : ∀ bs us bs′ a x cs → Reach bs → RelB bs → retsKept cfgA rets bs ≡ True → casesStep cfgA bs a x cs ≡ HM.Just us
               → pruneUnreachable (fEntry f) us ≡ bs′ → Reach bs′ × RelB bs′
      rel-step bs us .(pruneUnreachable (fEntry f) us) a x cs R (inj₁ eq) g h refl =
        rs a x cs R h refl , inj₂ (kept-f bs eq g , subst (λ b → Sim1 b (pruneUnreachable (fEntry f) us)) eq (step-sim bs a x cs us h (facts bs R)))
      rel-step bs us .(pruneUnreachable (fEntry f) us) a x cs R (inj₂ (K , S)) g h refl =
        rs a x cs R h refl , inj₂ (K , sim-trans S (step-sim bs a x cs us h (facts bs R)))

      rel-pr : ∀ bs bs′ a x cs → Reach bs → RelB bs → retsKept cfgA rets bs ≡ True
             → Pruned ps (fEntry f) (psCases ps cfgA bs a x cs) bs′ → Reach bs′ × RelB bs′
      rel-pr bs bs′ a x cs R Rl g (pruned us m e) = rel-step bs us bs′ a x cs R Rl g (cases-eq bs a x cs us m) (prune-eq us bs′ e)

      rel-guard : ∀ bs bs′ a x cs → Reach bs → RelB bs
                → (ok && retsKept cfgA rets bs && knownT (fEntry f) bs cs) ≡ True × (pruneM ps (fEntry f) (psCases ps cfgA bs a x cs) ≡ HM.Just bs′) → Reach bs′ × RelB bs′
      rel-guard bs bs′ a x cs R Rl (g , h) =
        rel-pr bs bs′ a x cs R Rl (and-l (retsKept cfgA rets bs) (and-r ok _ g)) (prune-inv ps (fEntry f) (psCases ps cfgA bs a x cs) bs′ h)

      rel-at : ∀ bs bs′ a (m : HM.Maybe (Expr HT.× Cases)) → Reach bs → RelB bs → stepAt ps ok cfgA rets (fEntry f) a m bs ≡ HM.Just bs′ → Reach bs′ × RelB bs′
      rel-at bs bs′ a (HM.Just (x HT., cs)) R Rl h =
        rel-guard bs bs′ a x cs R Rl (guard-inv (ok && retsKept cfgA rets bs && knownT (fEntry f) bs cs) (pruneM ps (fEntry f) (psCases ps cfgA bs a x cs)) bs′ h)

      mutual
        loop : ∀ {l : Set} (look : List Block → l) (pick : l → Integer → HM.Maybe (Expr HT.× Cases)) as bs st → Reach bs → RelB bs
             → RelB (casesLoop ps look pick ok cfgA rets (fEntry f) as bs st)
        loop look pick []       bs st R Rl = Rl
        loop look pick (a ∷ as) bs st R Rl =
          next look pick a as bs st (stepAt ps ok cfgA rets (fEntry f) a (pick st a) bs) refl R Rl

        next : ∀ {l : Set} (look : List Block → l) (pick : l → Integer → HM.Maybe (Expr HT.× Cases)) a as bs st m
             → stepAt ps ok cfgA rets (fEntry f) a (pick st a) bs ≡ m → Reach bs → RelB bs
             → RelB (casesNext ps look pick ok cfgA rets (fEntry f) as bs st m)
        next look pick a as bs st HM.Nothing     e R Rl = loop look pick as bs st R Rl
        next look pick a as bs st (HM.Just bs′) e R Rl =
          loop-p look pick as bs′ (look bs′) (rel-at bs bs′ a (pick st a) R Rl e)

        loop-p : ∀ {l : Set} (look : List Block → l) (pick : l → Integer → HM.Maybe (Expr HT.× Cases)) as bs st → Reach bs × RelB bs
               → RelB (casesLoop ps look pick ok cfgA rets (fEntry f) as bs st)
        loop-p look pick as bs st (R , Rl) = loop look pick as bs st R Rl

      -- The function's theorem: the driver keeps it.
      fun-rel : ∀ bs → RelB bs → FunSim tv f (MkFunc (fEntry f) bs (fRets f))
      fun-rel .(fBlocks f) (inj₁ refl) = one-world tv f (fBlocks f) (λ n o r → r)
      fun-rel bs (inj₂ (K , S)) = match-worldOf tv f bs cfgA K (cp-RN D) (Names.allA (cp-names D)) (λ n o r → S n o r)

      driver-fun : ∀ {l : Set} (look : List Block → l) (pick : l → Integer → HM.Maybe (Expr HT.× Cases))
                 → FunSim tv f (MkFunc (fEntry f) (casesFrom ps look pick ok cfgA rets (fEntry f) (fBlocks f)) (fRets f))
      driver-fun look pick =
        fun-rel (casesFrom ps look pick ok cfgA rets (fEntry f) (fBlocks f)) (loop look pick (map bStart (fBlocks f)) (fBlocks f) (look (fBlocks f)) (r0 refl) (inj₁ refl))

  -- at the entry it is given, its own
  driver-at : ∀ tv f cfgA (D : CasesPrem tv f cfgA) ps → psCases ps ≡ casesStep → psPrune ps ≡ pruneUnreachable
            → ∀ ok rets → rets ≡ fRets f → (∀ bs → Fn.Reach tv f cfgA D bs → ∀ n b → In b bs → ∀ s → In s (bStmts b) → Fn.Facts tv f cfgA D n s)
            → ∀ {l : Set} (look : List Block → l) pick entry → entry ≡ fEntry f
            → FunSim tv f (MkFunc (fEntry f) (casesFrom ps look pick ok cfgA rets entry (fBlocks f)) (fRets f))
  driver-at tv f cfgA D ps eC eP ok rets rE fs look pick .(fEntry f) refl = Fn.Loop.driver-fun tv f cfgA D ps eC eP ok rets rE fs look pick

  -- -------------------------------------------------------------------------
  -- The step, of the whole program: the input's function `g f`, the
  -- output's the driver of it (Sem.Compose's Pass), each with its own
  -- analysis (`look`, `pick`, of a state of its own kind).
  casesH : Passes → (L : Func → Set) → (∀ f → List Block → L f) → (∀ f → L f → Integer → HM.Maybe (Expr HT.× Cases))
         → (Func → Func) → (Func → Bool) → (Func → LiveCfg) → (Func → List Name) → (Func → Integer) → Func → Func
  casesH ps L lookOf pickOf g okOf cfgOf retsOf entOf f =
    MkFunc (fEntry (g f)) (casesFrom ps (lookOf f) (pickOf f) (okOf f) (cfgOf f) (retsOf f) (entOf f) (fBlocks (g f))) (fRets (g f))

  module CasesPass (ps : Passes) (eC : psCases ps ≡ casesStep) (eP : psPrune ps ≡ pruneUnreachable)
                   (L : Func → Set) (lookOf : ∀ f → List Block → L f) (pickOf : ∀ f → L f → Integer → HM.Maybe (Expr HT.× Cases))
                   (base : List Func) (g : Func → Func) (g-entry : ∀ f → fEntry (g f) ≡ fEntry f)
                   (okOf : Func → Bool) (cfgOf : Func → LiveCfg) (retsOf : Func → List Name) (entOf : Func → Integer)
                   (pe : progP ≡ map g base) (qe : progQ ≡ map (casesH ps L lookOf pickOf g okOf cfgOf retsOf entOf) base) (ts : TailSub) where
    open ZippedWhole base g (casesH ps L lookOf pickOf g okOf cfgOf retsOf entOf) g-entry g-entry (λ _ → refl) pe qe
      (λ {n} {tv} {f} {σ} {e} {a} {σ1} → ts {n} {tv} {f} {σ} {e} {a} {σ1}) using (BaseAt; module Whole)

    module _ (retsAt : ∀ tv f → BaseAt (+ tv) ≡ HM.Just f → retsOf f ≡ fRets (g f))
             (entAt  : ∀ tv f → BaseAt (+ tv) ≡ HM.Just f → entOf f ≡ fEntry (g f))
             (prem   : ∀ tv f → BaseAt (+ tv) ≡ HM.Just f → CasesPrem tv (g f) (cfgOf f))
             (facts  : ∀ tv f (e : BaseAt (+ tv) ≡ HM.Just f) → ∀ bs → Fn.Reach tv (g f) (cfgOf f) (prem tv f e) bs
                     → ∀ n b → In b bs → ∀ s → In s (bStmts b) → Fn.Facts tv (g f) (cfgOf f) (prem tv f e) n s) where
      sim : ∀ tv f → BaseAt (+ tv) ≡ HM.Just f → FunSim tv (g f) (casesH ps L lookOf pickOf g okOf cfgOf retsOf entOf f)
      sim tv f e = driver-at tv (g f) (cfgOf f) (prem tv f e) ps eC eP (okOf f) (retsOf f) (retsAt tv f e) (facts tv f e)
                     (lookOf f) (pickOf f) (entOf f) (entAt tv f e)

      casesPass : ∀ (G : Good) (B : Back) → Pass G B PP.callsAt PQ.callsAt
      casesPass G B = Whole.asPass sim G B
