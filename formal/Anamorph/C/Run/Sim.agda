-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- Two runs of one tree (plan 0.16, section 4, C6c, step 4: "C5's run with
-- related statements and values ends as the IR run does"): Anamorph.C.Run
-- is generic in how a statement runs (exe) and a test or a switch is
-- valued (val), its control the same for both. Where the two exe agree up
-- to a relation R of their states (what the first makes, the second makes
-- too, with the same events, in related states) and the two val agree
-- exactly (a printed test's value is the IR's, Anamorph.C.PrintE.Sound),
-- each step's outcomes are related, so each run's end: the second run ends
-- as the first does, with the same events, in related states. Where the
-- first has no meaning or runs out of fuel, nothing is said.
module Anamorph.C.Run.Sim where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _,_; _×_; _,_,_)
import Haskell.Prelude as HP
open import Data.Product.Base using (Σ; _,_) renaming (_×_ to _⊗_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Simplify using (Fuel; Done; More)
open import Anamorph.C.Tree
open import Anamorph.C.Cont
open import Anamorph.C.Run

module Sim {s1 s2 v : Set} (R : s1 → s2 → Set) where

  -- Two steps' outcomes, related: the same, in related states; or the
  -- first has no meaning.
  data OutR : Out s1 v → Out s2 v → Set where
    rGo  : ∀ {p σ σc es} → R σ σc → OutR (OGo p σ es) (OGo p σc es)
    rRet : ∀ {xs σ σc es} → R σ σc → OutR (ORet xs σ es) (ORet xs σc es)
    rEnd : ∀ {σ σc} → R σ σc → OutR (OEnd σ) (OEnd σc)
    rOut : ∀ {l σ σc} → R σ σc → OutR (OOut l σ) (OOut l σc)
    rBad : ∀ {w o} → OutR (OBad w) o

  -- Two runs' ends, so.
  data EndsR : Ends s1 v → Ends s2 v → Set where
    eRet  : ∀ {xs σ σc es} → R σ σc → EndsR (ERet xs σ es) (ERet xs σc es)
    eEnd  : ∀ {σ σc es} → R σ σc → EndsR (EEnd σ es) (EEnd σc es)
    eOut  : ∀ {l σ σc es} → R σ σc → EndsR (EOut l σ es) (EOut l σc es)
    eBad  : ∀ {w e} → EndsR (EBad w) e
    eFuel : ∀ {e} → EndsR EFuel e

  ExeSim : (Stmt → s1 → Either String (s1 HP.× List v)) → (Stmt → s2 → Either String (s2 HP.× List v)) → Set
  ExeSim e1 e2 = ∀ x σ σc σ′ es → R σ σc → e1 x σ ≡ Right (σ′ HP., es) → Σ s2 (λ σc′ → e2 x σc ≡ Right (σc′ HP., es) ⊗ R σ′ σc′)

  ValSim : (Expr → s1 → Maybe Integer) → (Expr → s2 → Maybe Integer) → Set
  ValSim v1 v2 = ∀ x σ σc i → R σ σc → v1 x σ ≡ Just i → v2 x σc ≡ Just i

  -- (what reads no state: related in related states)
  gotoS : ∀ {σ σc} l m → R σ σc → OutR (gotoX l m σ) (gotoX l m σc)
  gotoS l Nothing r = rOut r
  gotoS l (Just (ss HP., k)) r = rGo r

  caseS : ∀ {σ σc} body m → R σ σc → OutR (caseX body σ m) (caseX body σc m)
  caseS body Nothing r = rBad
  caseS body (Just a) r = gotoS a (findLabel a body Kstop) r

  armS : ∀ {σ σc} ss k m → R σ σc → OutR (armX ss k σ m) (armX ss k σc m)
  armS ss k Nothing r = rGo r
  armS ss k (Just (b HP., later)) r = rGo r

  ifGo : ∀ {σ σc} t f (b : Bool) → R σ σc → OutR (if b then OGo f σ [] else OGo t σ []) (if b then OGo f σc [] else OGo t σc [])
  ifGo t f True  r = rGo r
  ifGo t f False r = rGo r

  beforeS : ∀ es {e1 e2} → EndsR e1 e2 → EndsR (before es e1) (before es e2)
  beforeS es (eRet r) = eRet r
  beforeS es (eEnd r) = eEnd r
  beforeS es (eOut r) = eOut r
  beforeS es eBad = eBad
  beforeS es eFuel = eFuel

  module Step (e1 : Stmt → s1 → Either String (s1 HP.× List v)) (e2 : Stmt → s2 → Either String (s2 HP.× List v))
              (v1 : Expr → s1 → Maybe Integer) (v2 : Expr → s2 → Maybe Integer)
              (xs : ExeSim e1 e2) (vs : ValSim v1 v2) where

    -- (a statement run, then on)
    afterB : ∀ x σ σc (k1 : s1 → List v → Out s1 v) (k2 : s2 → List v → Out s2 v) → R σ σc
           → (∀ σ′ σc′ evs → R σ′ σc′ → OutR (k1 σ′ evs) (k2 σc′ evs))
           → ∀ r1 → e1 x σ ≡ r1 → OutR (afterX k1 r1) (afterX k2 (e2 x σc))
    afterB x σ σc k1 k2 r hk (Left w) eq = rBad
    afterB x σ σc k1 k2 r hk (Right (σ′ HP., evs)) eq =
      let (σc′ , e , rr) = xs x σ σc σ′ evs r eq
      in subst (λ z → OutR (k1 σ′ evs) (afterX k2 z)) (sym e) (hk σ′ σc′ evs rr)

    afterS : ∀ x σ σc (k1 : s1 → List v → Out s1 v) (k2 : s2 → List v → Out s2 v) → R σ σc
           → (∀ σ′ σc′ evs → R σ′ σc′ → OutR (k1 σ′ evs) (k2 σc′ evs))
           → OutR (afterX k1 (e1 x σ)) (afterX k2 (e2 x σc))
    afterS x σ σc k1 k2 r hk = afterB x σ σc k1 k2 r hk (e1 x σ) refl

    -- (a value read: the same)
    valB : ∀ x σ σc (F1 : Maybe Integer → Out s1 v) (F2 : Maybe Integer → Out s2 v) → R σ σc
         → (∀ i → OutR (F1 (Just i)) (F2 (Just i))) → (∀ m → OutR (F1 Nothing) (F2 m))
         → ∀ m1 → v1 x σ ≡ m1 → OutR (F1 m1) (F2 (v2 x σc))
    valB x σ σc F1 F2 r hj hn (Just i) eq = subst (λ z → OutR (F1 (Just i)) (F2 z)) (sym (vs x σ σc i r eq)) (hj i)
    valB x σ σc F1 F2 r hj hn Nothing eq = hn (v2 x σc)

    valS : ∀ x σ σc (F1 : Maybe Integer → Out s1 v) (F2 : Maybe Integer → Out s2 v) → R σ σc
         → (∀ i → OutR (F1 (Just i)) (F2 (Just i))) → (∀ m → OutR (F1 Nothing) (F2 m))
         → OutR (F1 (v1 x σ)) (F2 (v2 x σc))
    valS x σ σc F1 F2 r hj hn = valB x σ σc F1 F2 r hj hn (v1 x σ) refl

    -- (`return f(…)`)
    retB : ∀ x σ σc → R σ σc → ∀ r1 → e1 x σ ≡ r1 → OutR (retCallX x r1) (retCallX x (e2 x σc))
    retB (Call t c a rs) σ σc r (Left w) eq = rBad
    retB (Call t c a rs) σ σc r (Right (σ′ HP., evs)) eq =
      let (σc′ , e , rr) = xs (Call t c a rs) σ σc σ′ evs r eq
      in subst (λ z → OutR (ORet (retArgs rs) σ′ evs) (retCallX (Call t c a rs) z)) (sym e) (rRet rr)
    retB (Assign _ _) σ σc r r1 eq = rBad
    retB (Store _ _) σ σc r r1 eq = rBad
    retB Ret σ σc r r1 eq = rBad
    retB (Goto _) σ σc r r1 eq = rBad
    retB (IfGoto _ _) σ σc r r1 eq = rBad
    retB (Switch _ _) σ σc r r1 eq = rBad
    retB (Intrinsic _) σ σc r r1 eq = rBad
    retB (Comment _) σ σc r r1 eq = rBad
    retB (Todo _ _) σ σc r r1 eq = rBad

    -- Each step: related.
    stepS : ∀ body p σ σc → R σ σc → OutR (stepAt body e1 v1 p σ) (stepAt body e2 v2 p σc)
    stepS _    (At [] Kstop)                       σ σc r = rEnd r
    stepS _    (At [] (Kseq _ _))                  σ σc r = rBad
    stepS _    (At [] (Kswitch _))                 σ σc r = rBad
    stepS _    (At [] (Kloop (DoWhile _) _ _))     σ σc r = rBad
    stepS _    (At [] (Kloop Forever _ _))         σ σc r = rBad
    stepS _    (At [] (Kloop (While _) _ _))       σ σc r = rBad
    stepS _    (At [] (Kloop (For i c u) b k))     σ σc r =
      afterS u σ σc (λ σ2 es → OGo (Cnd c (At b (Kloop (For i c u) b k)) (At [] k)) σ2 es)
                    (λ σ2 es → OGo (Cnd c (At b (Kloop (For i c u) b k)) (At [] k)) σ2 es) r (λ _ _ _ rr → rGo rr)
    stepS _    (At (CStmt x ∷ ss) k)               σ σc r =
      afterS x σ σc (λ σ2 es → OGo (At ss k) σ2 es) (λ σ2 es → OGo (At ss k) σ2 es) r (λ _ _ _ rr → rGo rr)
    stepS _    (At (CIf _ _ _ ∷ _) _)              σ σc r = rBad
    stepS _    (At (CLoop (DoWhile _) _ ∷ _) _)    σ σc r = rBad
    stepS _    (At (CLoop Forever _ ∷ _) _)        σ σc r = rBad
    stepS _    (At (CLoop (While _) _ ∷ _) _)      σ σc r = rBad
    stepS _    (At (CLoop (For i c u) b ∷ ss) k)   σ σc r =
      afterS i σ σc (λ σ2 es → OGo (Cnd c (At b (Kloop (For i c u) b (Kseq ss k))) (At [] (Kseq ss k))) σ2 es)
                    (λ σ2 es → OGo (Cnd c (At b (Kloop (For i c u) b (Kseq ss k))) (At [] (Kseq ss k))) σ2 es) r (λ _ _ _ rr → rGo rr)
    stepS body (At (CGoto l ∷ _) _)                σ σc r = gotoS l (findLabel l body Kstop) r
    stepS _    (At (CIfGoto _ _ ∷ _) _)            σ σc r = rBad
    stepS _    (At (CBreak ∷ _) _)                 σ σc r = rBad
    stepS _    (At (CIfBreak _ ∷ _) _)             σ σc r = rBad
    stepS _    (At (CContinue ∷ _) _)              σ σc r = rBad
    stepS _    (At (CLabel _ ∷ _) _)               σ σc r = rBad
    stepS _    (At (CRet xs′ ∷ _) _)               σ σc r = rRet r
    stepS body (At (CSwitch x cs ∷ _) _)           σ σc r =
      valS x σ σc (switchX body σ cs) (switchX body σc cs) r (λ i → caseS body (caseFor cs i) r) (λ _ → rBad)
    stepS _    (At (CRetCall x ∷ _) _)             σ σc r = retB x σ σc r (e1 x σ) refl
    stepS _    (At (CSwitchS x arms ∷ ss) k)       σ σc r =
      valS x σ σc (switchSX ss k σ arms) (switchSX ss k σc arms) r (λ i → armS ss k (pickArm i arms) r) (λ _ → rBad)
    stepS _    (Cnd (Test x) t f)                  σ σc r =
      valS x σ σc (testX t f σ) (testX t f σc) r (λ i → ifGo t f (i == 0) r) (λ _ → rBad)
    stepS _    (Cnd (After x d) t f)               σ σc r =
      afterS x σ σc (λ σ2 es → OGo (Cnd d t f) σ2 es) (λ σ2 es → OGo (Cnd d t f) σ2 es) r (λ _ _ _ rr → rGo rr)
    stepS _    (Cnd (Both _ _) _ _)                σ σc r = rBad
    stepS _    (Cnd (OneOf _ _) _ _)               σ σc r = rBad

    -- (a step, also one that reads nothing)
    orS : ∀ body p σ σc m → R σ σc → OutR (stepOr body e1 v1 p σ m) (stepOr body e2 v2 p σc m)
    orS body p σ σc (Just p2) r = rGo r
    orS body p σ σc Nothing r = stepS body p σ σc r

    stepKS : ∀ body p σ σc → R σ σc → OutR (stepK body e1 v1 p σ) (stepK body e2 v2 p σc)
    stepKS body p σ σc r = orS body p σ σc (next body p) r

    -- So the runs: the second ends as the first.
    runS : ∀ n body p σ σc → R σ σc → EndsR (runK n body e1 v1 p σ) (runK n body e2 v2 p σc)
    outS : ∀ n body {o1 o2} → OutR o1 o2 → EndsR (runOut n body e1 v1 o1) (runOut n body e2 v2 o2)
    runS Done     body p σ σc r = eFuel
    runS (More n) body p σ σc r = outS n body (stepKS body p σ σc r)
    outS n body (rGo {p} {σ} {σc} {es} rr) = beforeS es (runS n body p σ σc rr)
    outS n body (rRet rr) = eRet rr
    outS n body (rEnd rr) = eEnd rr
    outS n body (rOut rr) = eOut rr
    outS n body rBad = eBad
