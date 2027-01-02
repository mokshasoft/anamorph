-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Live, which agda2hs compiles.)
--
-- backBlock, sound: from two states that agree on
-- what it says is live at a block's start, the block's statements run in
-- the first and what it keeps of them run in the second make the same calls
-- and end in states that agree on what was live at the end.
module Anamorph.Flow.Live.Back where

open import Data.Nat.Base using (ℕ)
open import Data.Empty using () renaming (⊥ to Empty; ⊥-elim to emptyE)
open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_)
open import Haskell.Prim using (magic)
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import Data.List.Properties using (++-identityʳ; ++-assoc)
open import Relation.Binary.PropositionalEquality using (sym; cong; cong₂; trans; subst)

open import Anamorph.IR.Expr
open import Anamorph.Fuel using (Done; Fuel; More)
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Live
open import Anamorph.Flow.Target
open import Anamorph.Flow.Live.Sets
open import Anamorph.Flow.Live.Agree
open import Anamorph.Flow.Live.Step
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Ends using (SameMem)
open import Anamorph.Flow.Sem.Eval
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws
open import Anamorph.Prim.Names.Member using (In)
import Haskell.Prim.Maybe as HM
open import Anamorph.IR.Typing using (_∶_)
open import Anamorph.IR.Eval using (Machine)
open import Anamorph.IR.EvalI.Closed using (ClosedAgree)
open import Anamorph.IR.Simplify.Typing using (simplifyT-t)
open import Anamorph.Flow.Live.PartOf using (partOf-t; used-of; UsedFacts)
open UsedFacts

-- (M₀, C₀: an evaluator's agreement on closed expressions, for the typing of
-- what the simplifier gives; any machine will do.)
-- A call's results, by the convention: the machine's registers.
ResRegsOf : LiveCfg → Set
ResRegsOf cfg = ∀ t L r → In r (lcResults cfg t L) → lcRegAt cfg (regName r) ≡ HM.Just r

module Back (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd Wd′ : World)
            (M₀ : Machine) (C₀ : ClosedAgree M₀ (lcMachine cfg)) where
  open RegFile RF
  open Run cfg F RF Wd
  open Steps cfg F RF Wd Wd′

  -- Two runs one after the other.
  exec-++ : ∀ {W σ σ′ σ″ a b e e′} → Run.Exec cfg F RF W σ a σ′ e → Run.Exec cfg F RF W σ′ b σ″ e′ → Run.Exec cfg F RF W σ (a ++ˡ b) σ″ (e ++ˡ e′)
  exec-++ {e′ = e′} xNil y = y
  exec-++ {W} {σ″ = σ″} {e′ = e′} (xCons {s = s} {ss = ss} {e = e₁} {e′ = e₂} x xs) y =
    subst (Run.Exec cfg F RF W _ (s ∷ (ss ++ˡ _)) σ″) (sym (++-assoc e₁ e₂ e′)) (xCons x (exec-++ xs y))

  -- A run cut inside a statement, or inside statements, is matched by one
  -- of what was kept, cut, seen alike.
  CutSim : List Stmt → Stmt → NameSet → Set
  CutSim out s L′ = ∀ {σ₁ σ₂ e} → Agree cfg RF L′ σ₁ σ₂ → Cut1 σ₁ s e → O.ExecCut σ₂ out e

  CutSimS : List Stmt → List Stmt → NameSet → Set
  CutSimS out ss L′ = ∀ {σ₁ σ₂ e} → Agree cfg RF L′ σ₁ σ₂ → ExecCut σ₁ ss e → O.ExecCut σ₂ out e

  -- No statement but a call is cut inside.
  no-cut : ∀ {s σ e} → (∀ t c args rs → s ≡ Call t c args rs → Empty) → Cut1 σ s e → Empty
  no-cut n (xCallCut _ _ _) = n _ _ _ _ refl

  -- A cut run after a run, and a cut run with more after it.
  cut-++ʳ : ∀ {W σ a b e} → Run.ExecCut cfg F RF W σ a e → Run.ExecCut cfg F RF W σ (a ++ˡ b) e
  cut-++ʳ (cHere k) = cHere k
  cut-++ʳ (cThere x xs) = cThere x (cut-++ʳ xs)

  exec-cut-++ : ∀ {W σ σ′ a b e e′} → Run.Exec cfg F RF W σ a σ′ e → Run.ExecCut cfg F RF W σ′ b e′ → Run.ExecCut cfg F RF W σ (a ++ˡ b) (e ++ˡ e′)
  exec-cut-++ xNil y = y
  exec-cut-++ {W} {e′ = e′} (xCons {s = s} {ss = ss} {e = e₁} {e′ = e₂} x xs) y =
    subst (Run.ExecCut cfg F RF W _ (s ∷ (ss ++ˡ _))) (sym (++-assoc e₁ e₂ e′)) (cThere x (exec-cut-++ xs y))

  -- What backBlock gives of a statement, before what it gave of those after.
  record ResOK (s : Stmt) (acc : List Stmt) (L : NameSet) (res : List Stmt × NameSet) : Set where
    constructor res-ok
    field
      out   : List Stmt
      shape : fst res ≡ out ++ˡ acc
      sim   : Sim out s (snd res) L
      cut1  : CutSim out s (snd res)
  open ResOK

  SimS : List Stmt → List Stmt → NameSet → NameSet → Set
  SimS out ss L′ L = ∀ {σ₁ σ₂ σ₁′ e} → Agree cfg RF L′ σ₁ σ₂ → Exec σ₁ ss σ₁′ e → Out σ₂ out e L σ₁′

  record ResOKs (ss : List Stmt) (acc : List Stmt) (L : NameSet) (res : List Stmt × NameSet) : Set where
    constructor ress-ok
    field
      outs   : List Stmt
      shapes : fst res ≡ outs ++ˡ acc
      sims   : SimS outs ss (snd res) L
      cuts   : CutSimS outs ss (snd res)
  open ResOKs

  -- Of a statement not a call.
  nc : ∀ {s out L′} → (∀ t c args rs → s ≡ Call t c args rs → Empty) → CutSim out s L′
  nc n a k = emptyE (no-cut n k)

  -- The parts are register writes: no calls among them.
  -- The parts are register writes, well typed: no calls among them.
  parts-calls : ∀ e (qs : List (Integer × Reg)) → bitwise e ≡ True → ∀ {W} → e ∶ W
              → AllCalls (map (partStmt cfg e) qs)
  parts-calls e []       bw te = calls-[]
  parts-calls e (q ∷ qs) bw te =
    calls-∷ (simplifyT-t M₀ (lcMachine cfg) C₀ (partOf cfg (regW (snd q)) (fst q) e) (partOf-t cfg e (regW (snd q)) (fst q) bw te))
            (parts-calls e qs bw te)

  used-calls : ∀ r e L ss → e ∶ regW r → usedParts cfg r e L ≡ Just ss → AllCalls ss
  used-calls r e L ss te u =
    subst AllCalls (sym (u-ss (used-of cfg r e L ss u))) (parts-calls e (neededParts cfg r L) (u-bw (used-of cfg r e L ss u)) te)

  kept-ok : ∀ r e acc L → ResOK (Assign r e) acc L (stepKept cfg r e (acc , L))
  kept-ok r e acc L = res-ok (Assign r e ∷ []) refl (kept-sim r e L) (nc (λ _ _ _ _ ()))

  -- The parts of a register written whole: what they give is what the whole
  -- gives (PartsEquiv), and what backBlock keeps of them gives that.
  parts-fin : ∀ {σ₁ σ₂ σ″ out} r v L → Ok (regs σ₁) → Out σ₂ out [] L σ″
            → SameOn L (setReg r v σ₁) σ″ → SameMem (setReg r v σ₁) σ″ → Out σ₂ out [] L (setReg r v σ₁)
  parts-fin {σ₁} r v L o (out-ok σ₂′ run agr) ps pm =
    out-ok σ₂′ run (agree (λ n t → trans (ps n t) (same agr n t)) (λ x → trans (pm x) (mem agr x))
                          (write-ok r v (regs σ₁) o) (ok₂ agr))

  parts-out : ∀ {σ₁ σ₂ acc res} r e L ss v → PartsRun r e L ss σ₁ v → (so : ResOKs ss acc L res)
            → Agree cfg RF (snd res) σ₁ σ₂ → Out σ₂ (outs so) [] L (setReg r v σ₁)
  parts-out r e L ss v (parts-run σ″ prun psame pmem pok) so a = parts-fin r v L (ok₁ a) (sims so a prun) psame pmem

  parts-sim : PartsEquiv → ∀ r e L ss → e ∶ regW r → usedParts cfg r e L ≡ Just ss
            → ∀ {acc res} (so : ResOKs ss acc L res) → Sim (outs so) (Assign r e) (snd res) L
  parts-sim pe r e L ss te u so {σ₁} {σ₂} a (xAssign {v = v} ev _) = parts-out r e L ss v (pe r e L ss σ₁ v te u (ok₁ a) ev) so a

  -- -------------------------------------------------------------------------
  -- Each statement, and the statements after it

  nil-out : ∀ {L σ₁ σ₂ σ₁′ e} → Agree cfg RF L σ₁ σ₂ → Exec σ₁ [] σ₁′ e → Out σ₂ [] e L σ₁′
  nil-out a xNil = out-ok _ xNil a

  comp′ : ∀ {σ₂ σ₂′ σ₁″ o₁ o₂ e e′ L} → O.Exec σ₂ o₁ σ₂′ e → Out σ₂′ o₂ e′ L σ₁″ → Out σ₂ (o₁ ++ˡ o₂) (e ++ˡ e′) L σ₁″
  comp′ r₁ (out-ok σ₂″ r₂ a₂) = out-ok σ₂″ (exec-++ r₁ r₂) a₂

  comp : ∀ {σ₂ σ₁′ σ₁″ o₁ o₂ e e′ ss L₁ L} → Out σ₂ o₁ e L₁ σ₁′ → SimS o₂ ss L₁ L → Exec σ₁′ ss σ₁″ e′
       → Out σ₂ (o₁ ++ˡ o₂) (e ++ˡ e′) L σ₁″
  comp (out-ok σ₂′ r₁ a₁) sm₂ xs = comp′ r₁ (sm₂ a₁ xs)

  steps-x : ∀ {s ss o₁ o₂ L₀ L₁ L σ₁ σ₂ σ₁″ e} → Sim o₁ s L₀ L₁ → SimS o₂ ss L₁ L
          → Agree cfg RF L₀ σ₁ σ₂ → Exec σ₁ (s ∷ ss) σ₁″ e → Out σ₂ (o₁ ++ˡ o₂) e L σ₁″
  steps-x sm₁ sm₂ a (xCons x xs) = comp (sm₁ a x) sm₂ xs

  cut-comp : ∀ {σ₂ σ₁′ o₁ o₂ e e′ ss L₁} → Out σ₂ o₁ e L₁ σ₁′ → CutSimS o₂ ss L₁ → ExecCut σ₁′ ss e′
           → O.ExecCut σ₂ (o₁ ++ˡ o₂) (e ++ˡ e′)
  cut-comp (out-ok σ₂′ r₁ a₁) c₂ xs = exec-cut-++ r₁ (c₂ a₁ xs)

  cuts-x : ∀ {s ss o₁ o₂ L₀ L₁ σ₁ σ₂ e} → Sim o₁ s L₀ L₁ → CutSim o₁ s L₀ → CutSimS o₂ ss L₁
         → Agree cfg RF L₀ σ₁ σ₂ → ExecCut σ₁ (s ∷ ss) e → O.ExecCut σ₂ (o₁ ++ˡ o₂) e
  cuts-x sm₁ c₁ c₂ a (cHere k) = cut-++ʳ (c₁ a k)
  cuts-x sm₁ c₁ c₂ a (cThere x xs) = cut-comp (sm₁ a x) c₂ xs

  steps-∷ : ∀ {s ss acc L res res′} → ResOK s (fst res) (snd res) res′ → ResOKs ss acc L res → ResOKs (s ∷ ss) acc L res′
  steps-∷ {acc = acc} (res-ok o₁ sh₁ sm₁ c₁) (ress-ok o₂ sh₂ sm₂ c₂) =
    ress-ok (o₁ ++ˡ o₂) (trans sh₁ (trans (cong (o₁ ++ˡ_) sh₂) (sym (++-assoc o₁ o₂ acc))))
      (λ a x → steps-x sm₁ sm₂ a x) (λ a x → cuts-x sm₁ c₁ c₂ a x)

  usedIf-b : ∀ (b : Bool) {u : Maybe (List Stmt)} {ss} → (if b then u else Nothing) ≡ Just ss → u ≡ Just ss
  usedIf-b True  h = h
  usedIf-b False ()

  -- (a call's results kept by the convention: the machine's registers)
  ResRegs : Set
  ResRegs = ResRegsOf cfg

  module _ (pe : PartsEquiv) (ra : ResRegs) where
    mutual
      step-ok : ∀ n s acc L → CallsOK s → ResOK s acc L (step cfg n s (acc , L))
      step-ok n (Assign r e) acc L cs = assign-by n r e acc L cs (deadSet cfg L r e) refl
      step-ok n (Call t (Std ks) args was) acc L cs =
        res-ok _ refl (std-call-sim t ks args was L cs (λ r i → fits-reg r (ra t L r i))) (λ a k → cHere (std-call-cut t ks args was L cs a k))
      step-ok n (Call t (Own ks) args was) acc L cs =
        res-ok _ refl (own-call-sim t ks args was L cs (λ r i → fits-reg r (ra t L r i))) (λ a k → cHere (own-call-cut t ks args was L cs a k))
      step-ok n (Todo x (ReadsRegs rs)) acc L cs = res-ok _ refl (todo-sim x (ReadsRegs rs) _ _ L) (nc (λ _ _ _ _ ()))
      step-ok n (Todo x ReadsAny) acc L cs = res-ok _ refl (todo-sim x ReadsAny _ _ L) (nc (λ _ _ _ _ ()))
      step-ok n (Store a e) acc L cs = res-ok _ refl (store-sim a e L) (nc (λ _ _ _ _ ()))
      step-ok n Ret acc L cs = res-ok _ refl (ret-sim _ _ L) (nc (λ _ _ _ _ ()))
      step-ok n (Goto g) acc L cs = res-ok _ refl (goto-sim g _ _ L) (nc (λ _ _ _ _ ()))
      step-ok n (IfGoto c g) acc L cs = res-ok _ refl (ifgoto-sim c g _ _ L) (nc (λ _ _ _ _ ()))
      step-ok n (Switch e ts) acc L cs = res-ok _ refl (switch-sim e ts _ _ L) (nc (λ _ _ _ _ ()))
      step-ok n (Intrinsic x) acc L cs = res-ok _ refl (intrinsic-sim x L) (nc (λ _ _ _ _ ()))
      step-ok n (Comment x) acc L cs = res-ok _ refl (comment-sim x L) (nc (λ _ _ _ _ ()))

      assign-by : ∀ n r e acc L → e ∶ regW r → (b : Bool) → deadSet cfg L r e ≡ b
                → ResOK (Assign r e) acc L (if b then (acc , L) else stepParts cfg n r e (acc , L))
      assign-by n r e acc L te True  d = res-ok [] refl (dead-sim r e L d) (nc (λ _ _ _ _ ()))
      assign-by n r e acc L te False d = parts-ok n r e acc L te

      parts-ok : ∀ n r e acc L → e ∶ regW r → ResOK (Assign r e) acc L (stepParts cfg n r e (acc , L))
      parts-ok Done     r e acc L te = kept-ok r e acc L
      parts-ok (More n) r e acc L te = used-by n r e acc L te (usedIf cfg r e L) refl

      used-by : ∀ n r e acc L → e ∶ regW r → ∀ m → usedIf cfg r e L ≡ m → ResOK (Assign r e) acc L (stepUsed cfg n r e m (acc , L))
      used-by n r e acc L te Nothing   u = kept-ok r e acc L
      used-by n r e acc L te (Just ss) u = used-just n r e acc L te ss (usedIf-b (lcDrop cfg r e) u)

      used-just : ∀ n r e acc L → e ∶ regW r → ∀ ss → usedParts cfg r e L ≡ Just ss
                → ResOK (Assign r e) acc L (stepAll cfg n ss (acc , L))
      used-just n r e acc L te ss u =
        res-ok (outs (steps-ok n ss acc L (used-calls r e L ss te u)))
               (shapes (steps-ok n ss acc L (used-calls r e L ss te u)))
               (parts-sim pe r e L ss te u (steps-ok n ss acc L (used-calls r e L ss te u)))
               (nc (λ _ _ _ _ ()))

      steps-ok : ∀ n ss acc L → AllCalls ss → ResOKs ss acc L (stepAll cfg n ss (acc , L))
      steps-ok n []       acc L calls-[] = ress-ok [] refl (λ a x → nil-out a x) (λ a ())
      steps-ok n (s ∷ ss) acc L (calls-∷ cs css) =
        steps-∷ (step-ok n s (fst (stepAll cfg n ss (acc , L))) (snd (stepAll cfg n ss (acc , L))) cs)
                (steps-ok n ss acc L css)


    -- backBlock: what it keeps of a block, run from a state that agrees on
    -- what it says is live at the start, is seen as the block is, and ends
    -- agreeing on what is live at the end.
    backBlock-ok : ∀ E ss → AllCalls ss → ∀ {σ₁ σ₂ σ₁′ e}
                 → Agree cfg RF (snd (backBlock cfg E ss)) σ₁ σ₂ → Exec σ₁ ss σ₁′ e
                 → Out σ₂ (fst (backBlock cfg E ss)) e (expandLive cfg E) σ₁′
    backBlock-ok E ss cs a x =
      subst (λ o → Out _ o _ (expandLive cfg E) _)
            (sym (trans (shapes (steps-ok (depth cfg) ss [] (expandLive cfg E) cs)) (++-identityʳ _)))
            (sims (steps-ok (depth cfg) ss [] (expandLive cfg E) cs) a x)

    -- And cut inside.
    backBlock-cut : ∀ E ss → AllCalls ss → ∀ {σ₁ σ₂ e}
                  → Agree cfg RF (snd (backBlock cfg E ss)) σ₁ σ₂ → ExecCut σ₁ ss e
                  → O.ExecCut σ₂ (fst (backBlock cfg E ss)) e
    backBlock-cut E ss cs a x =
      subst (λ o → O.ExecCut _ o _)
            (sym (trans (shapes (steps-ok (depth cfg) ss [] (expandLive cfg E) cs)) (++-identityʳ _)))
            (cuts (steps-ok (depth cfg) ss [] (expandLive cfg E) cs) a x)
