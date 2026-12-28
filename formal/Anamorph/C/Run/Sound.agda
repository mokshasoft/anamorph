-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The interpreter of the structured C (Anamorph.C.Run, RunC.hs's) takes
-- C2's steps (plan 0.16, section 4, C5): where the caller's statements and
-- values are Flow.Sem's (each statement it makes, Exec1's; each value,
-- evalS's), each step it takes is a Step of Anamorph.C.Sem and each end a
-- Stop, so a run it finishes, its events and end, is a run of C2's.
module Anamorph.C.Run.Sound where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; ⊤; tt)
import Haskell.Prelude as HP
open import Data.Maybe.Base using (just)
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import Data.Nat.Base using (ℕ) renaming (zero to z; suc to 1+)
open import Data.Integer.Base using (+_)
open import Data.Product.Base using (Σ) renaming (_×_ to _⊗_; _,_ to _⸴_)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (subst; sym; cong)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Simplify using (Fuel; Done; More)
open import Anamorph.Flow.Live using (LiveCfg)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Graph using (Final; fRet; fEnd; fOut; fCut)
open import Anamorph.C.Tree
open import Anamorph.C.Cont
open import Anamorph.C.Sem
open import Anamorph.C.Run

-- (Haskell's append is the library's)
++-same : ∀ {A : Set} (xs ys : List A) → (xs HP.++ ys) ≡ (xs ++ˡ ys)
++-same []       ys = refl
++-same (x ∷ xs) ys = cong (x ∷_) (++-same xs ys)

module RunSound (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd : World)
  (body : List CTree)
  (exe : Stmt → St → Either String (St × List Event)) (val : Expr → St → HP.Maybe Integer)
  -- the caller's statements are Flow.Sem's, and its values evalS's
  (exe-ok : ∀ x σ σ2 es → exe x σ ≡ Right (σ2 , es) → RunCore.Exec1 cfg F RF Wd σ x σ2 es)
  (val-ok : ∀ x σ i → val x σ ≡ HP.Just i → Σ ℕ (λ v → i ≡ + v ⊗ RunCore.evalS cfg F RF Wd σ x ≡ just v)) where
  open Run cfg F RF Wd
  module C = CSemCore cfg F RF Wd body

  -- What an outcome of a step must be: a step of C2's, or an end of it
  -- (a step with no meaning claims nothing).
  OutOk : CState → Out St Event → Set
  OutOk s (OGo p σ es)   = C.Step s es ⟪ p , σ ⟫
  OutOk s (ORet xs σ es) = C.Stop s es (fRet xs σ)
  OutOk s (OEnd σ)       = C.Stop s [] (fEnd σ)
  OutOk s (OOut l σ)     = C.Stop s [] (fOut l σ)
  OutOk s (OBad _)       = ⊤

  -- (a statement made)
  after-ok : ∀ {s} (r : Either String (St × List Event)) (q : Pos)
           → (∀ σ2 es → r ≡ Right (σ2 , es) → C.Step s es ⟪ q , σ2 ⟫) → OutOk s (afterX (λ σ2 es → OGo q σ2 es) r)
  after-ok (Left _)          q f = tt
  after-ok (Right (σ2 , es)) q f = f σ2 es refl

  -- (a test)
  test-v : ∀ x t f σ v → evalS σ x ≡ just v → OutOk ⟪ Cnd (Test x) t f , σ ⟫ (testX t f σ (HP.Just (+ v)))
  test-v x t f σ z      ev = C.sTestF ev
  test-v x t f σ (1+ w) ev = C.sTestT ev

  test-i : ∀ x t f σ i → Σ ℕ (λ v → i ≡ + v ⊗ evalS σ x ≡ just v) → OutOk ⟪ Cnd (Test x) t f , σ ⟫ (testX t f σ (HP.Just i))
  test-i x t f σ .(+ v) (v ⸴ (refl ⸴ ev)) = test-v x t f σ v ev

  test-ok : ∀ x t f σ (m : HP.Maybe Integer) → val x σ ≡ m → OutOk ⟪ Cnd (Test x) t f , σ ⟫ (testX t f σ m)
  test-ok x t f σ HP.Nothing  _ = tt
  test-ok x t f σ (HP.Just i) e = test-i x t f σ i (val-ok x σ i e)

  -- (a goto)
  goto-next : ∀ l rest k {ss2 k2} → findLabel l body Kstop ≡ HP.Just (ss2 , k2) → next body (At (CGoto l ∷ rest) k) ≡ HP.Just (At ss2 k2)
  goto-next l rest k e = cong (fmap (λ p → At (fst p) (snd p))) e

  goto-ok : ∀ l rest k σ (m : HP.Maybe (List CTree × Cont)) → findLabel l body Kstop ≡ m
          → OutOk ⟪ At (CGoto l ∷ rest) k , σ ⟫ (gotoX l m σ)
  goto-ok l rest k σ HP.Nothing           e = C.eOut e
  goto-ok l rest k σ (HP.Just (ss2 , k2)) e = C.sNext (goto-next l rest k e)

  -- (a switch to labels)
  case-ok : ∀ x cs rest k σ v → evalS σ x ≡ just v → (m : HP.Maybe Integer) → caseFor cs (+ v) ≡ m
          → OutOk ⟪ At (CSwitch x cs ∷ rest) k , σ ⟫ (caseX body σ m)
  case-a : ∀ x cs rest k σ v a → evalS σ x ≡ just v → caseFor cs (+ v) ≡ HP.Just a → (m : HP.Maybe (List CTree × Cont)) → findLabel a body Kstop ≡ m
         → OutOk ⟪ At (CSwitch x cs ∷ rest) k , σ ⟫ (gotoX a m σ)
  case-a x cs rest k σ v a ev cf HP.Nothing           fl = C.eOutSw ev cf fl
  case-a x cs rest k σ v a ev cf (HP.Just (ss2 , k2)) fl = C.sSwitch ev cf fl
  case-ok x cs rest k σ v ev HP.Nothing  _  = tt
  case-ok x cs rest k σ v ev (HP.Just a) cf = case-a x cs rest k σ v a ev cf (findLabel a body Kstop) refl

  switch-i : ∀ x cs rest k σ i → Σ ℕ (λ v → i ≡ + v ⊗ evalS σ x ≡ just v)
           → OutOk ⟪ At (CSwitch x cs ∷ rest) k , σ ⟫ (switchX body σ cs (HP.Just i))
  switch-i x cs rest k σ .(+ v) (v ⸴ (refl ⸴ ev)) = case-ok x cs rest k σ v ev (caseFor cs (+ v)) refl

  switch-ok : ∀ x cs rest k σ (m : HP.Maybe Integer) → val x σ ≡ m → OutOk ⟪ At (CSwitch x cs ∷ rest) k , σ ⟫ (switchX body σ cs m)
  switch-ok x cs rest k σ HP.Nothing  _ = tt
  switch-ok x cs rest k σ (HP.Just i) e = switch-i x cs rest k σ i (val-ok x σ i e)

  -- (a structured switch)
  arm-ok : ∀ x arms ss k σ v → evalS σ x ≡ just v → (m : HP.Maybe (List CTree × List (List Label × List CTree))) → pickArm (+ v) arms ≡ m
         → OutOk ⟪ At (CSwitchS x arms ∷ ss) k , σ ⟫ (armX ss k σ m)
  arm-ok x arms ss k σ v ev HP.Nothing              pk = C.sSwitchSN ev pk
  arm-ok x arms ss k σ v ev (HP.Just (b , later)) pk = C.sSwitchS ev pk

  switchS-i : ∀ x arms ss k σ i → Σ ℕ (λ v → i ≡ + v ⊗ evalS σ x ≡ just v)
            → OutOk ⟪ At (CSwitchS x arms ∷ ss) k , σ ⟫ (switchSX ss k σ arms (HP.Just i))
  switchS-i x arms ss k σ .(+ v) (v ⸴ (refl ⸴ ev)) = arm-ok x arms ss k σ v ev (pickArm (+ v) arms) refl

  switchS-ok : ∀ x arms ss k σ (m : HP.Maybe Integer) → val x σ ≡ m → OutOk ⟪ At (CSwitchS x arms ∷ ss) k , σ ⟫ (switchSX ss k σ arms m)
  switchS-ok x arms ss k σ HP.Nothing  _ = tt
  switchS-ok x arms ss k σ (HP.Just i) e = switchS-i x arms ss k σ i (val-ok x σ i e)

  -- (`return f(…)`)
  retCall-ok : ∀ x rest k σ (r : Either String (St × List Event)) → exe x σ ≡ r → OutOk ⟪ At (CRetCall x ∷ rest) k , σ ⟫ (retCallX x r)
  retCall-ok (Call t c args rs) rest k σ (Right (σ2 , es)) e = C.eRetCall (exe-ok (Call t c args rs) σ σ2 es e)
  retCall-ok (Call _ _ _ _)     rest k σ (Left _)          _ = tt
  retCall-ok (Assign _ _)       rest k σ _ _ = tt
  retCall-ok (Store _ _)        rest k σ _ _ = tt
  retCall-ok Ret                rest k σ _ _ = tt
  retCall-ok (Goto _)           rest k σ _ _ = tt
  retCall-ok (IfGoto _ _)       rest k σ _ _ = tt
  retCall-ok (Switch _ _)       rest k σ _ _ = tt
  retCall-ok (Intrinsic _)      rest k σ _ _ = tt
  retCall-ok (Comment _)        rest k σ _ _ = tt
  retCall-ok (Todo _ _)         rest k σ _ _ = tt

  -- The steps that read the state.
  step-at : ∀ p σ → OutOk ⟪ p , σ ⟫ (stepAt body exe val p σ)
  step-at (At [] Kstop)                     σ = C.eEnd
  step-at (At [] (Kseq _ _))                σ = tt
  step-at (At [] (Kswitch _))               σ = tt
  step-at (At [] (Kloop (DoWhile _) _ _))   σ = tt
  step-at (At [] (Kloop Forever _ _))       σ = tt
  step-at (At [] (Kloop (While _) _ _))     σ = tt
  step-at (At [] (Kloop (For i c u) b k))   σ =
    after-ok (exe u σ) (Cnd c (At b (Kloop (For i c u) b k)) (At [] k)) (λ σ2 es e → C.sForR (exe-ok u σ σ2 es e))
  step-at (At (CStmt x ∷ ss) k)             σ = after-ok (exe x σ) (At ss k) (λ σ2 es e → C.sStmt (exe-ok x σ σ2 es e))
  step-at (At (CIf _ _ _ ∷ _) _)            σ = tt
  step-at (At (CLoop (DoWhile _) _ ∷ _) _)  σ = tt
  step-at (At (CLoop Forever _ ∷ _) _)      σ = tt
  step-at (At (CLoop (While _) _ ∷ _) _)    σ = tt
  step-at (At (CLoop (For i c u) b ∷ ss) k) σ =
    after-ok (exe i σ) (Cnd c (At b (Kloop (For i c u) b (Kseq ss k))) (At [] (Kseq ss k))) (λ σ2 es e → C.sForE (exe-ok i σ σ2 es e))
  step-at (At (CGoto l ∷ rest) k)           σ = goto-ok l rest k σ (findLabel l body Kstop) refl
  step-at (At (CIfGoto _ _ ∷ _) _)          σ = tt
  step-at (At (CBreak ∷ _) _)               σ = tt
  step-at (At (CIfBreak _ ∷ _) _)           σ = tt
  step-at (At (CContinue ∷ _) _)            σ = tt
  step-at (At (CLabel _ ∷ _) _)             σ = tt
  step-at (At (CRet xs ∷ _) _)              σ = C.eRet
  step-at (At (CSwitch x cs ∷ rest) k)      σ = switch-ok x cs rest k σ (val x σ) refl
  step-at (At (CRetCall x ∷ rest) k)        σ = retCall-ok x rest k σ (exe x σ) refl
  step-at (At (CSwitchS x arms ∷ ss) k)     σ = switchS-ok x arms ss k σ (val x σ) refl
  step-at (Cnd (Test x) t f)                σ = test-ok x t f σ (val x σ) refl
  step-at (Cnd (After x d) t f)             σ = after-ok (exe x σ) (Cnd d t f) (λ σ2 es e → C.sAfter (exe-ok x σ σ2 es e))
  step-at (Cnd (Both _ _) _ _)              σ = tt
  step-at (Cnd (OneOf _ _) _ _)             σ = tt

  step-or : ∀ p σ (m : HP.Maybe Pos) → next body p ≡ m → OutOk ⟪ p , σ ⟫ (stepOr body exe val p σ m)
  step-or p σ (HP.Just p2) e = C.sNext e
  step-or p σ HP.Nothing   _ = step-at p σ

  -- Each step the interpreter takes is C2's.
  step-ok : ∀ p σ → OutOk ⟪ p , σ ⟫ (stepK body exe val p σ)
  step-ok p σ = step-or p σ (next body p) refl

  -- What a run's end must be: a run of C2's (out of fuel, or no meaning,
  -- claims nothing).
  EndsOk : CState → Ends St Event → Set
  EndsOk s (ERet xs σ evs) = C.Runs s evs (fRet xs σ)
  EndsOk s (EEnd σ evs)    = C.Runs s evs (fEnd σ)
  EndsOk s (EOut l σ evs)  = C.Runs s evs (fOut l σ)
  EndsOk s (EBad _)        = ⊤
  EndsOk s EFuel           = ⊤

  -- (a step, then the rest)
  runs-step : ∀ {s s2 es evs fin} → C.Step s es s2 → C.Runs s2 evs fin → C.Runs s (es HP.++ evs) fin
  runs-step {s} {es = es} {evs} {fin} sp r = subst (λ e → C.Runs s e fin) (sym (++-same es evs)) (C.rStep sp r)

  before-ok : ∀ {s s2 es} → C.Step s es s2 → (r : Ends St Event) → EndsOk s2 r → EndsOk s (before es r)
  before-ok sp (ERet xs σ evs) h = runs-step sp h
  before-ok sp (EEnd σ evs)    h = runs-step sp h
  before-ok sp (EOut l σ evs)  h = runs-step sp h
  before-ok sp (EBad _)        _ = tt
  before-ok sp EFuel           _ = tt

  -- Each run the interpreter finishes is C2's.
  mutual
    run-ok : ∀ n p σ → EndsOk ⟪ p , σ ⟫ (runK n body exe val p σ)
    run-ok Done     p σ = tt
    run-ok (More n) p σ = runOut-ok n p σ (stepK body exe val p σ) (step-ok p σ)

    runOut-ok : ∀ n p σ (o : Out St Event) → OutOk ⟪ p , σ ⟫ o → EndsOk ⟪ p , σ ⟫ (runOut n body exe val o)
    runOut-ok n p σ (OGo p2 σ2 es)  sp = before-ok sp (runK n body exe val p2 σ2) (run-ok n p2 σ2)
    runOut-ok n p σ (ORet xs σ2 es) h  = C.rStop h
    runOut-ok n p σ (OEnd σ2)       h  = C.rStop h
    runOut-ok n p σ (OOut l σ2)     h  = C.rStop h
    runOut-ok n p σ (OBad _)        _  = tt

  -- The function's run, from its body's start.
  runF-ok : ∀ n σ → EndsOk ⟪ At body Kstop , σ ⟫ (runK n body exe val (At body Kstop) σ)
  runF-ok n σ = run-ok n (At body Kstop) σ
