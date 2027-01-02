-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Cases, which agda2hs compiles.)
--
-- casesFromTests, sound: where Anamorph.Flow.Cases's
-- casesStep gives blocks, what a function's blocks do, run from a state,
-- those blocks do from the same state: the same calls in the same order,
-- and it ends the same way, in a state that agrees on what is seen there
-- (Anamorph.Flow.Live.Dse's Done).
--
-- The root's end, the switch, goes where the region's tests went: the
-- region's tree goes where the cases send every value of x (Conds's
-- agree-top), and it is what the region does (the walk below: its tests,
-- by the bindings, Env and XSem). What the region set is dead where it
-- leaves (innerDead), and dse's blocks run as Dse says.
--
-- The premises are Dse's: of each statement, what a call reads and changes
-- and a register write well typed (AllCalls); the float operations of the
-- evaluator the simplifier uses, the model's (FloatsOK).
module Anamorph.Flow.Cases.Sound where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; Maybe; Just; Nothing; _,_; _×_; _,_,_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import Data.List.Properties using (++-identityʳ)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Haskell.Prim using (magic)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕ
open import Relation.Binary.PropositionalEquality using (sym; cong; cong₂; trans; subst)
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Haskell.Law.Eq.Def using (equality; equality')
open import Haskell.Law.Eq.Instances using (iLawfulEqInteger; iLawfulEqList; iLawfulEqChar)
open import Data.Integer.Base using (+_)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Eval
open import Anamorph.IR.Typing using (bits; _∶_)
open import Anamorph.IR.Range using (range)
open import Anamorph.IR.EvalI using (nonzeroI)
open import Anamorph.IR.Cases using (case-in)
open import Anamorph.IR.Simplify using (total; simplifyT)
open import Anamorph.Fuel using (Fuel; More) renaming (Done to FDone)
open import Anamorph.IR.Simplify.Typing using (self)
import Anamorph.IR.Simplify.Value.Logic as VL
open import Anamorph.Flow.Live
open import Anamorph.Flow.Target
open import Anamorph.Flow.Live.Agree
open import Anamorph.Flow.Live.Step
open import Anamorph.Flow.Live.Back
open import Anamorph.Flow.Live.Parts using (FloatsOK; fl; module PartsOK)
open import Anamorph.Flow.Live.Dse
open import Anamorph.Flow.Sem hiding (done)
open import Anamorph.Flow.Sem.Eval
open import Anamorph.Flow.Sem.Graph
open import Anamorph.Flow.Sem.Same using (module SameW)
open import Anamorph.Flow.Prop using (Env; hasMem)
open import Anamorph.Flow.Control using (fuelL)
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws using (not-T; T≢F; if-T; if-F; bool)
open import Anamorph.Prim.Names.Member using (_∈N_; _∉N_; In; in-here; in-there)
open import Anamorph.Prim.Names.Maps
open import Anamorph.Flow.Cases
open import Anamorph.Flow.Cases.Points using (WF)
open import Anamorph.Flow.Cases.Conds using (TWF; AWF; WFC; agree-top; eqMM-ok)
open import Anamorph.Flow.Cases.Typed using (typedE-ok)
import Anamorph.Flow.Cases.XSem as XS
open import Anamorph.Flow.Cases.Env using (module CEnv)
open import Anamorph.Flow.Cases.Sound.Base hiding (module CasesSound)
import Anamorph.Flow.Cases.Sound.Base as B

module CasesSound (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd : World) (FO : FloatsOK cfg F) (RA : ResRegsOf cfg) where
  open RegFile RF
  open Run cfg F RF Wd
  open Steps cfg F RF Wd Wd
  open Graph cfg F RF Wd
  open Dse cfg F RF Wd Wd FO
  open Back cfg F RF Wd Wd (mach F σ₀) (PartsOK.CA cfg F RF Wd Wd FO σ₀)
  open CEnv cfg F RF Wd FO

  module Inst (pe : PartsEquiv) (ra : ResRegs) (bs : List Block) (a0 : Integer) (x : Expr) (cs : Cases) (lv : AddrMap NameSet)
              (calls : ∀ b → In b bs → AllCalls (bStmts b)) (px : pureX x ≡ True) (T : Tree)
              (hT : treeOf cfg bs a0 x cs (lookupM a0 (byAddr bs)) ≡ HM.Just T)
              (agT : agreesAt x cs T (pointsT T ++ keyPoints cs) ≡ True)
              (deadT : all (innerDead cfg (byAddr bs) (byAddr (casesOut a0 x cs bs))
                                      (startsOf cfg lv (casesOut a0 x cs bs)) (caseTargets cs))
                           (innerKids T) ≡ True)
              (valid : validLive cfg (casesOut a0 x cs bs) lv ≡ True) where
    open B.CasesSound.Inst cfg F RF Wd FO pe ra bs a0 x cs lv calls px T hT agT deadT valid

    -- -----------------------------------------------------------------------
    -- The runs

    c-out : ∀ {a σ₁ σ₂} → lookupM a (byAddr us) ≡ HM.Nothing → Agree cfg RF (lcAll cfg) σ₁ σ₂ → Done us a σ₂ [] (fOut a σ₁)
    c-out hu ag = done _ (rOut hu) (mOut (same ag) (mem ag))

    c-stop : ∀ {σ₂ σ₁′ e} a b → lookupM a byO ≡ HM.Just b → Out σ₂ (bStmts (dseWith cfg lv b)) e (expandLive cfg (endO b)) σ₁′
           → Done us a σ₂ e fCut
    c-stop a b ho (out-ok σ₂′ run agr) = done fCut (rStop (foundU a b ho) run) mCut

    c-cut : ∀ {σ₂ e} a b → lookupM a byO ≡ HM.Just b → ExecCut σ₂ (bStmts (dseWith cfg lv b)) e → Done us a σ₂ e fCut
    c-cut a b ho c = done fCut (rStopIn (foundU a b ho) c) mCut

    c-then-at : ∀ {σ₂ σ₂′ e e′ nx fin} a b → lookupM a byO ≡ HM.Just b → Exec σ₂ (bStmts (dseWith cfg lv b)) σ₂′ e
              → Go σ₂′ (bTerm b) nx → DoneT us nx σ₂′ e′ fin → Done us a σ₂ (e ++ˡ e′) fin
    c-then-at a b ho run go₂ (doneT finT thenT matchT) = done finT (rBlock (foundU a b ho) run go₂ thenT) matchT

    c-then-to : ∀ {a σ₂ e fin} → Done us a σ₂ e fin → DoneT us (goTo a) σ₂ e fin
    c-then-to (done fin′ run′ match) = doneT fin′ (tTo run′) match

    c-root-w : ∀ {σ₂ σt e e′ fin E} a b → lookupM a byO ≡ HM.Just (rootB b) → Exec σ₂ (bStmts (dseWith cfg lv (rootB b))) σt e
             → Go σt tsw (goTo E) → (fin ≡ fCut × e′ ≡ []) ⊎ Done us E σt e′ fin → Done us a σ₂ (e ++ˡ e′) fin
    c-root-w {e = e} a b ho run go (inj₁ (refl , refl)) =
      done fCut (subst (λ z → Runs us a _ z fCut) (sym (++-identityʳ e)) (rStop (foundU a (rootB b) ho) run)) mCut
    c-root-w a b ho run go (inj₂ (done fin′ run′ m)) = done fin′ (rBlock (foundU a (rootB b) ho) run go (tTo run′)) m

    -- the root's tree, at the root's block
    tree-at : ∀ a b → lookupM a byB ≡ HM.Just b → (bStart b == a0) ≡ True
            → rootTree rg fu (knownAll cfg emptyNM (bStmts b)) (bTerm b) ≡ HM.Just T
    tree-at a b h t =
      subst (λ m → treeOf cfg bs a0 x cs m ≡ HM.Just T)
            (subst (λ k → lookupM k byB ≡ HM.Just b) (trans (sym (lookup-key a bs b h)) (equality (bStart b) a0 t)) h) hT

    total-x : total x ≡ True
    total-x = b-&&-l (total x) _ px

    typed-x : typedE x ≡ True
    typed-x = b-&&-r (not (hasMem x)) _ (b-&&-r (total x) _ px)

    mutual
      c-runs : ∀ {a σ₁ σ₂ e fin} → Agree cfg RF (L a) σ₁ σ₂ → Runs bs a σ₁ e fin → Done us a σ₂ e fin
      c-runs ag rCut = done fCut rCut mCut
      c-runs {a} ag (rOut h) = c-out (missU a (o-miss a h)) (subst (λ M → Agree cfg RF M _ _) (outAt a (o-miss a h)) ag)
      c-runs {a} ag (rStop {b = b} h xr) =
        c-stop a (setTermAt a0 tsw b) (o-at a b h)
          (backBlock-ok pe ra (endO (setTermAt a0 tsw b)) (bStmts (setTermAt a0 tsw b))
                        (subst AllCalls (sym (set-stmts a0 tsw b)) (calls-at a b h))
                        (subst (λ M → Agree cfg RF M _ _) (startO a (setTermAt a0 tsw b) (o-at a b h)) ag)
                        (subst (λ ss → Exec _ ss _ _) (sym (set-stmts a0 tsw b)) xr))
      c-runs {a} ag (rStopIn {b = b} h c) =
        c-cut a (setTermAt a0 tsw b) (o-at a b h)
          (backBlock-cut pe ra (endO (setTermAt a0 tsw b)) (bStmts (setTermAt a0 tsw b))
                        (subst AllCalls (sym (set-stmts a0 tsw b)) (calls-at a b h))
                        (subst (λ M → Agree cfg RF M _ _) (startO a (setTermAt a0 tsw b) (o-at a b h)) ag)
                        (subst (λ ss → ExecCut _ ss _) (sym (set-stmts a0 tsw b)) c))
      c-runs {a} ag (rBlock {b = b} h xr g th) = c-block a b h xr g th ag (bool (bStart b == a0))

      c-block : ∀ {σ₁ σ₂ σ₁′ e e′ nx fin} a b → lookupM a byB ≡ HM.Just b → Exec σ₁ (bStmts b) σ₁′ e → Go σ₁′ (bTerm b) nx
              → Then bs nx σ₁′ e′ fin → Agree cfg RF (L a) σ₁ σ₂
              → (bStart b == a0) ≡ True ⊎ (bStart b == a0) ≡ False → Done us a σ₂ (e ++ˡ e′) fin
      c-block a b h xr g th ag (inj₂ f) = c-gen a b h (gen-at a b h f) xr g th ag
      c-block a b h xr g th ag (inj₁ t) =
        c-root a b h t xr g th ag
          (backBlock-ok pe ra (endO (rootB b)) (bStmts b) (calls-at a b h)
                        (subst (λ M → Agree cfg RF M _ _) (startO a (rootB b) (root-at a b h t)) ag) xr)

      -- A block of the others: as dse.
      c-gen : ∀ {σ₁ σ₂ σ₁′ e e′ nx fin} a b → lookupM a byB ≡ HM.Just b → lookupM a byO ≡ HM.Just b → Exec σ₁ (bStmts b) σ₁′ e
            → Go σ₁′ (bTerm b) nx → Then bs nx σ₁′ e′ fin → Agree cfg RF (L a) σ₁ σ₂ → Done us a σ₂ (e ++ˡ e′) fin
      c-gen a b h ho xr g th ag =
        c-gen-out a b ho (backBlock-ok pe ra (endO b) (bStmts b) (calls-at a b h) (subst (λ M → Agree cfg RF M _ _) (startO a b ho) ag) xr) g th

      c-gen-out : ∀ {σ₂ σ₁′ e e′ nx fin} a b → lookupM a byO ≡ HM.Just b → Out σ₂ (bStmts (dseWith cfg lv b)) e (expandLive cfg (endO b)) σ₁′
                → Go σ₁′ (bTerm b) nx → Then bs nx σ₁′ e′ fin → Done us a σ₂ (e ++ˡ e′) fin
      c-gen-out a b ho (out-ok σ₂′ run agr) g th = c-gen-go a b ho run (go-same byO stO (bTerm b) _ (atEnd a b ho agr) g) th

      c-gen-go : ∀ {σ₂ σ₁′ σ₂′ e e′ nx fin} a b → lookupM a byO ≡ HM.Just b → Exec σ₂ (bStmts (dseWith cfg lv b)) σ₂′ e
               → GoOK byO stO (bTerm b) nx σ₁′ σ₂′ → Then bs nx σ₁′ e′ fin → Done us a σ₂ (e ++ˡ e′) fin
      c-gen-go a b ho run (go-ok go₂ nag) th = c-then-at a b ho run go₂ (c-then nag th)

      c-then : ∀ {nx σ₁ σ₂ e fin} → NextAgree byO stO nx σ₁ σ₂ → Then bs nx σ₁ e fin → DoneT us nx σ₂ e fin
      c-then ag (tTo r) = c-then-to (c-runs ag r)
      c-then ag tRet    = doneT _ tRet (mRet (same ag) (mem ag))
      c-then ag tEnd    = doneT _ tEnd (mEnd (same ag) (mem ag))

      -- The root: its statements as dse, then the switch, where the region
      -- went.
      c-root : ∀ {σ₁ σ₂ σr e e′ nx fin} a b → lookupM a byB ≡ HM.Just b → (bStart b == a0) ≡ True → Exec σ₁ (bStmts b) σr e
             → Go σr (bTerm b) nx → Then bs nx σr e′ fin → Agree cfg RF (L a) σ₁ σ₂
             → Out σ₂ (bStmts (dseWith cfg lv (rootB b))) e (expandLive cfg (endO (rootB b))) σr → Done us a σ₂ (e ++ˡ e′) fin
      c-root {σr = σr} a b h t xr g th ag (out-ok σt run agr) =
        c-root-v a b h t xr g th ag σt run (atEnd a (rootB b) (root-at a b h t) agr) (VL.total-ok (mach F σr) (fl FO σr) x total-x)

      c-root-v : ∀ {σ₁ σ₂ σr e e′ nx fin} a b → lookupM a byB ≡ HM.Just b → (bStart b == a0) ≡ True → Exec σ₁ (bStmts b) σr e
               → Go σr (bTerm b) nx → Then bs nx σr e′ fin → Agree cfg RF (L a) σ₁ σ₂
               → ∀ σt → Exec σ₂ (bStmts (dseWith cfg lv (rootB b))) σt e → Agree cfg RF (outRaw cfg byO stO tsw) σr σt
               → VL.Has (mach F σr) (fl FO σr) (evalS σr x) → Done us a σ₂ (e ++ˡ e′) fin
      c-root-v {σr = σr} a b h t xr g th ag σt run agT2 (VL.has v ex) =
        c-root-E a b h t xr g th ag σt run agT2 v ex (range (mach F σr) (typedE-ok x typed-x) ex)
          (eqMM-ok (caseFor cs (+ v)) (runTree T (+ v))
                   (agree-top x cs T agT (twf-root (knownAll cfg emptyNM (bStmts b)) (bTerm b) (tree-at a b h t)) v
                              (range (mach F σr) (typedE-ok x typed-x) ex)))

      c-root-E : ∀ {σ₁ σ₂ σr e e′ nx fin} a b → lookupM a byB ≡ HM.Just b → (bStart b == a0) ≡ True → Exec σ₁ (bStmts b) σr e
               → Go σr (bTerm b) nx → Then bs nx σr e′ fin → Agree cfg RF (L a) σ₁ σ₂
               → ∀ σt → Exec σ₂ (bStmts (dseWith cfg lv (rootB b))) σt e → Agree cfg RF (outRaw cfg byO stO tsw) σr σt
               → ∀ v → evalS σr x ≡ just v → v ℕ.< 2 ℕ.^ bits wx
               → Σ Integer (λ E → (caseFor cs (+ v) ≡ HM.Just E) × (runTree T (+ v) ≡ HM.Just E)) → Done us a σ₂ (e ++ˡ e′) fin
      c-root-E {σ₁} {σr = σr} a b h t xr g th ag σt run agT2 v ex lt (E , cE , tE) =
        c-root-w a b (root-at a b h t) run (gSw (trans (sym (cond-same byO stO x tsw (one-names x) agT2)) ex) cE)
          (root-term (ctx σr σt v E ex lt (to-succ byO stO tsw E (case-in cs (+ v) E cE) agT2))
                     (knownAll cfg emptyNM (bStmts b)) (bTerm b) (tree-at a b h t) g th tE
                     (dead-T E (case-in cs (+ v) E cE))
                     (ws (proj₁ (knownAll-ok emptyNM (bStmts b) (ok₁ ag) (calls-at a b h) (empty-ok σ₁ σ₁) xr))
                         (clean-refl σr) (λ _ → refl)
                         (proj₂ (knownAll-ok emptyNM (bStmts b) (ok₁ ag) (calls-at a b h) (empty-ok σ₁ σ₁) xr))
                         (λ _ _ → refl)))

      -- The root's test, in the tree's terms: on to the child taken.
      root-term : ∀ C env tm {nx e′ fin} → rootTree rg fu env tm ≡ HM.Just T → Go (σr C) tm nx → Then bs nx (σr C) e′ fin
                → runTree T (+ v C) ≡ HM.Just (E C) → (∀ z → In z (innerKids T) → ∀ b → lookupM z byB ≡ HM.Just b → NoLive (L (E C)) (bStmts b))
                → WS C env [] (σr C) → WalkR C e′ fin
      root-term C env (TIf c y m)     hr g th tE D W = root-if C env c y m (condIn rg env [] c) refl hr g th tE D W
      root-term C env (TSwitch e cs0) hr g th tE D W = root-tab C env e cs0 (xeIn rg env [] e) refl hr g th tE D W
      root-term C env (TRet _)  () g th tE D W
      root-term C env (TFall _) () g th tE D W
      root-term C env (TGoto _) () g th tE D W
      root-term C env TEnd      () g th tE D W

      root-if : ∀ C env c y m (mq : HM.Maybe XC) {nx e′ fin} → condIn rg env [] c ≡ mq → rootIf rg fu env y m mq ≡ HM.Just T
              → Go (σr C) (TIf c y m) nx → Then bs nx (σr C) e′ fin → runTree T (+ v C) ≡ HM.Just (E C)
              → (∀ z → In z (innerKids T) → ∀ b → lookupM z byB ≡ HM.Just b → NoLive (L (E C)) (bStmts b))
              → WS C env [] (σr C) → WalkR C e′ fin
      root-if C env c y m HM.Nothing  e () g th tE D W
      root-if C env c y m (HM.Just q) e hr g th tE D W =
        root-if2 C env c y m q e g th
          (subst (λ t → runTree t (+ v C) ≡ HM.Just (E C)) (sym (hj-inj hr)) tE)
          (subst (λ t → ∀ z → In z (innerKids t) → ∀ b → lookupM z byB ≡ HM.Just b → NoLive (L (E C)) (bStmts b)) (sym (hj-inj hr)) D) W

      root-if2 : ∀ C env c y m q {nx e′ fin} → condIn rg env [] c ≡ HM.Just q → Go (σr C) (TIf c y m) nx → Then bs nx (σr C) e′ fin
               → runTree (IfX a0 q (treeAt rg fu (a0 ∷ []) env [] y) (treeAt rg fu (a0 ∷ []) env [] m)) (+ v C) ≡ HM.Just (E C)
               → (∀ z → In z (innerKids (IfX a0 q (treeAt rg fu (a0 ∷ []) env [] y) (treeAt rg fu (a0 ∷ []) env [] m)))
                    → ∀ b → lookupM z byB ≡ HM.Just b → NoLive (L (E C)) (bStmts b))
               → WS C env [] (σr C) → WalkR C e′ fin
      root-if2 C env c y m q e (gIfT ec) (tTo r) tE D W =
        walk C fu (a0 ∷ []) env [] y W r
          (trans (sym (cong (λ z → if nonzeroI z then runTree (treeAt rg fu (a0 ∷ []) env [] y) (+ v C)
                                                  else runTree (treeAt rg fu (a0 ∷ []) env [] m) (+ v C))
                            (cond-val C env [] c W e ec)))
                 tE)
          (λ z i → D z (in-++l (innerT (treeAt rg fu (a0 ∷ []) env [] y)) _ i))
      root-if2 C env c y m q e (gIfF ec) (tTo r) tE D W =
        walk C fu (a0 ∷ []) env [] m W r
          (trans (sym (cong (λ z → if nonzeroI z then runTree (treeAt rg fu (a0 ∷ []) env [] y) (+ v C)
                                                  else runTree (treeAt rg fu (a0 ∷ []) env [] m) (+ v C))
                            (cond-val C env [] c W e ec)))
                 tE)
          (λ z i → D z (in-++r (innerT (treeAt rg fu (a0 ∷ []) env [] y)) _ i))

      root-tab : ∀ C env e cs0 (mq : HM.Maybe XE) {nx e′ fin} → xeIn rg env [] e ≡ mq → rootTab rg fu env cs0 mq ≡ HM.Just T
               → Go (σr C) (TSwitch e cs0) nx → Then bs nx (σr C) e′ fin → runTree T (+ v C) ≡ HM.Just (E C)
               → (∀ z → In z (innerKids T) → ∀ b → lookupM z byB ≡ HM.Just b → NoLive (L (E C)) (bStmts b))
               → WS C env [] (σr C) → WalkR C e′ fin
      root-tab C env e cs0 HM.Nothing  h () g th tE D W
      root-tab C env e cs0 (HM.Just q) h hr g th tE D W =
        root-tab2 C env e cs0 q h g th
          (subst (λ t → runTree t (+ v C) ≡ HM.Just (E C)) (sym (hj-inj hr)) tE)
          (subst (λ t → ∀ z → In z (innerKids t) → ∀ b → lookupM z byB ≡ HM.Just b → NoLive (L (E C)) (bStmts b)) (sym (hj-inj hr)) D) W

      root-tab2 : ∀ C env e cs0 q {nx e′ fin} → xeIn rg env [] e ≡ HM.Just q → Go (σr C) (TSwitch e cs0) nx → Then bs nx (σr C) e′ fin
                → runTree (TabX a0 q cs0 (treeArms rg fu (a0 ∷ []) env [] (caseTargets cs0))) (+ v C) ≡ HM.Just (E C)
                → (∀ z → In z (innerKids (TabX a0 q cs0 (treeArms rg fu (a0 ∷ []) env [] (caseTargets cs0))))
                     → ∀ b → lookupM z byB ≡ HM.Just b → NoLive (L (E C)) (bStmts b))
                → WS C env [] (σr C) → WalkR C e′ fin
      root-tab2 C env e cs0 q h (gSw {a = a2} ew cw) (tTo r) tE D W =
        walk C fu (a0 ∷ []) env [] a2 W r (tab-go C fu (a0 ∷ []) env [] e cs0 q W h ew cw tE)
          (λ z i → D z (arm-inner fu (a0 ∷ []) env [] (caseTargets cs0) a2 z (case-in cs0 (+ _) a2 cw) i))

      -- The region, from a block on: cut there, or to where the switch goes.
      walk : ∀ C n p env d a {σ e fin} → WS C env d σ → Runs bs a σ e fin
           → runTree (treeAt rg n p env d a) (+ v C) ≡ HM.Just (E C) → DeadT C (treeAt rg n p env d a) → WalkR C e fin
      walk C FDone    p env d a W r hE D = w-exit C a W r hE
      walk C (More n) p env d a W r hE D = walk-if C n p env d a W r (a == a0 || elem a p || elem a (caseTargets cs)) hE D

      w-exit : ∀ C a {env d σ e fin} → WS C env d σ → Runs bs a σ e fin → HM.Just a ≡ HM.Just (E C) → WalkR C e fin
      w-exit C a W r refl = inj₂ (c-runs (exit-agree C W) r)

      walk-if : ∀ C n p env d a {σ e fin} → WS C env d σ → Runs bs a σ e fin → (c : Bool)
              → runTree (if c then Exit a else treeBlock rg n p a (lookupM a byB) env d) (+ v C) ≡ HM.Just (E C)
              → DeadT C (if c then Exit a else treeBlock rg n p a (lookupM a byB) env d) → WalkR C e fin
      walk-if C n p env d a W r True  hE D = w-exit C a W r hE
      walk-if C n p env d a W r False hE D = walk-blk C n p env d a W r (lookupM a byB) refl hE D

      walk-blk : ∀ C n p env d a {σ e fin} → WS C env d σ → Runs bs a σ e fin → (m : HM.Maybe Block) → lookupM a byB ≡ m
               → runTree (treeBlock rg n p a m env d) (+ v C) ≡ HM.Just (E C) → DeadT C (treeBlock rg n p a m env d) → WalkR C e fin
      walk-blk C n p env d a W r HM.Nothing  hb hE D = w-exit C a W r hE
      walk-blk C n p env d a W r (HM.Just b) hb hE D = walk-sets C n p env d a b W r hb (setsR cfg env d (bStmts b)) refl hE D

      walk-sets : ∀ C n p env d a b {σ e fin} → WS C env d σ → Runs bs a σ e fin → lookupM a byB ≡ HM.Just b
                → (ms : HM.Maybe (Env HT.× List String)) → setsR cfg env d (bStmts b) ≡ ms
                → runTree (treeSets rg n p a (bTerm b) ms) (+ v C) ≡ HM.Just (E C) → DeadT C (treeSets rg n p a (bTerm b) ms) → WalkR C e fin
      walk-sets C n p env d a b W r hb HM.Nothing hs hE D = w-exit C a W r hE
      walk-sets C n p env d a b W rCut hb (HM.Just (env′ HT., d′)) hs hE D = inj₁ (refl , refl)
      walk-sets C n p env d a b W (rOut h) hb (HM.Just (env′ HT., d′)) hs hE D = magic (hj-no (trans (sym h) hb))
      walk-sets C n p env d a b W (rStop h xr) hb (HM.Just (env′ HT., d′)) hs hE D =
        inj₁ (refl , r-quiet (setsR-ok [] env d (bStmts b) hs (calls-at a b hb) (w-ok W) (w-env W) (w-clean W) (w-mem W)
                                       (λ _ _ _ ()) (exec-at h hb xr)))
      walk-sets C n p env d a b W (rStopIn h c) hb (HM.Just (env′ HT., d′)) hs hE D =
        sets-nocut env d (bStmts b) hs (subst (λ z → ExecCut _ (bStmts z) _) (hj-inj (trans (sym h) hb)) c)
      walk-sets C n p env d a b W r@(rBlock h xr g th) hb (HM.Just (env′ HT., d′)) hs hE D =
        walk-blk2 C n p env d a b env′ d′ W r (hj-inj (trans (sym h) hb)) hb hs xr g th hE D

      walk-blk2 : ∀ C n p env d a b env′ d′ {σ σ1 e1 e2 nx fin b′} → WS C env d σ → Runs bs a σ (e1 ++ˡ e2) fin → b′ ≡ b
                → lookupM a byB ≡ HM.Just b → setsR cfg env d (bStmts b) ≡ HM.Just (env′ HT., d′)
                → Exec σ (bStmts b′) σ1 e1 → Go σ1 (bTerm b′) nx → Then bs nx σ1 e2 fin
                → runTree (treeTerm rg n p a env′ d′ (bTerm b)) (+ v C) ≡ HM.Just (E C) → DeadT C (treeTerm rg n p a env′ d′ (bTerm b))
                → WalkR C (e1 ++ˡ e2) fin
      walk-blk2 C n p env d a b env′ d′ W r refl hb hs xr g th hE D = walk-term C n p a b env d env′ d′ (bTerm b) W r hb hs xr g th hE D

      walk-term : ∀ C n p a b env d env′ d′ tm {σ σ1 e1 e2 nx fin} → WS C env d σ → Runs bs a σ (e1 ++ˡ e2) fin
                → lookupM a byB ≡ HM.Just b → setsR cfg env d (bStmts b) ≡ HM.Just (env′ HT., d′)
                → Exec σ (bStmts b) σ1 e1 → Go σ1 tm nx → Then bs nx σ1 e2 fin
                → runTree (treeTerm rg n p a env′ d′ tm) (+ v C) ≡ HM.Just (E C) → DeadT C (treeTerm rg n p a env′ d′ tm)
                → WalkR C (e1 ++ˡ e2) fin
      walk-term C n p a b env d env′ d′ (TIf c y m) W r hb hs xr g th hE D =
        walk-ifx C n p a b env d env′ d′ c y m (condIn rg env′ d′ c) refl W r hb hs xr g th hE D
      walk-term C n p a b env d env′ d′ (TFall m) W r hb hs xr gFall (tTo r′) hE D =
        walk-pass C n p a b env d env′ d′ m W
          (setsR-ok (L (E C)) env d (bStmts b) hs (calls-at a b hb) (w-ok W) (w-env W) (w-clean W) (w-mem W) (D a in-here b hb) xr) r′ hE D
      walk-term C n p a b env d env′ d′ (TGoto m) W r hb hs xr gGoto (tTo r′) hE D =
        walk-pass C n p a b env d env′ d′ m W
          (setsR-ok (L (E C)) env d (bStmts b) hs (calls-at a b hb) (w-ok W) (w-env W) (w-clean W) (w-mem W) (D a in-here b hb) xr) r′ hE D
      walk-term C n p a b env d env′ d′ (TRet _) W r hb hs xr g th hE D = w-exit C a W r hE
      walk-term C n p a b env d env′ d′ TEnd     W r hb hs xr g th hE D = w-exit C a W r hE
      walk-term C n p a b env d env′ d′ (TSwitch e cs′) W r hb hs xr g th hE D =
        walk-tabx C n p a b env d env′ d′ e cs′ (xeIn rg env′ d′ e) refl W r hb hs xr g th hE D

      walk-pass : ∀ C n p a b env d env′ d′ m {σ σ1 e1 e2 fin} → WS C env d σ → RegRes (L (E C)) (σr C) σ env′ d′ σ1 e1
                → Runs bs m σ1 e2 fin
                → runTree (Pass a (treeAt rg n (a ∷ p) env′ d′ m)) (+ v C) ≡ HM.Just (E C) → DeadT C (Pass a (treeAt rg n (a ∷ p) env′ d′ m))
                → WalkR C (e1 ++ˡ e2) fin
      walk-pass C n p a b env d env′ d′ m W R r′ hE D =
        quiet-w C (r-quiet R) (walk C n (a ∷ p) env′ d′ m (ws-step C W R) r′ hE (λ z i → D z (in-there i)))

      walk-ifx : ∀ C n p a b env d env′ d′ c y m (mq : HM.Maybe XC) {σ σ1 e1 e2 nx fin} → condIn rg env′ d′ c ≡ mq
               → WS C env d σ → Runs bs a σ (e1 ++ˡ e2) fin
               → lookupM a byB ≡ HM.Just b → setsR cfg env d (bStmts b) ≡ HM.Just (env′ HT., d′)
               → Exec σ (bStmts b) σ1 e1 → Go σ1 (TIf c y m) nx → Then bs nx σ1 e2 fin
               → runTree (treeIf rg n p a env′ d′ y m mq) (+ v C) ≡ HM.Just (E C) → DeadT C (treeIf rg n p a env′ d′ y m mq)
               → WalkR C (e1 ++ˡ e2) fin
      walk-ifx C n p a b env d env′ d′ c y m HM.Nothing  e W r hb hs xr g th hE D = w-exit C a W r hE
      walk-ifx C n p a b env d env′ d′ c y m (HM.Just q) e W r hb hs xr g th hE D =
        walk-ifx2 C n p a b env′ d′ c y m q e W
          (setsR-ok (L (E C)) env d (bStmts b) hs (calls-at a b hb) (w-ok W) (w-env W) (w-clean W) (w-mem W) (D a in-here b hb) xr) g th hE D

      walk-ifx2 : ∀ C n p a b env′ d′ c y m q {env d σ σ1 e1 e2 nx fin} → condIn rg env′ d′ c ≡ HM.Just q
                → WS C env d σ → RegRes (L (E C)) (σr C) σ env′ d′ σ1 e1 → Go σ1 (TIf c y m) nx → Then bs nx σ1 e2 fin
                → runTree (IfX a q (treeAt rg n (a ∷ p) env′ d′ y) (treeAt rg n (a ∷ p) env′ d′ m)) (+ v C) ≡ HM.Just (E C)
                → DeadT C (IfX a q (treeAt rg n (a ∷ p) env′ d′ y) (treeAt rg n (a ∷ p) env′ d′ m))
                → WalkR C (e1 ++ˡ e2) fin
      walk-ifx2 C n p a b env′ d′ c y m q e W R (gIfT ec) (tTo r′) hE D =
        quiet-w C (r-quiet R)
          (walk C n (a ∷ p) env′ d′ y (ws-step C W R) r′
            (trans (sym (cong (λ z → if nonzeroI z then runTree (treeAt rg n (a ∷ p) env′ d′ y) (+ v C)
                                                    else runTree (treeAt rg n (a ∷ p) env′ d′ m) (+ v C))
                              (cond-val C env′ d′ c (ws-step C W R) e ec)))
                   hE)
            (λ z i → D z (in-there (in-++l (innerT (treeAt rg n (a ∷ p) env′ d′ y)) _ i))))
      walk-ifx2 C n p a b env′ d′ c y m q e W R (gIfF ec) (tTo r′) hE D =
        quiet-w C (r-quiet R)
          (walk C n (a ∷ p) env′ d′ m (ws-step C W R) r′
            (trans (sym (cong (λ z → if nonzeroI z then runTree (treeAt rg n (a ∷ p) env′ d′ y) (+ v C)
                                                    else runTree (treeAt rg n (a ∷ p) env′ d′ m) (+ v C))
                              (cond-val C env′ d′ c (ws-step C W R) e ec)))
                   hE)
            (λ z i → D z (in-there (in-++r (innerT (treeAt rg n (a ∷ p) env′ d′ y)) _ i))))

      walk-tabx : ∀ C n p a b env d env′ d′ e cs′ (mq : HM.Maybe XE) {σ σ1 e1 e2 nx fin} → xeIn rg env′ d′ e ≡ mq
                → WS C env d σ → Runs bs a σ (e1 ++ˡ e2) fin
                → lookupM a byB ≡ HM.Just b → setsR cfg env d (bStmts b) ≡ HM.Just (env′ HT., d′)
                → Exec σ (bStmts b) σ1 e1 → Go σ1 (TSwitch e cs′) nx → Then bs nx σ1 e2 fin
                → runTree (treeTab rg n p a env′ d′ cs′ mq) (+ v C) ≡ HM.Just (E C) → DeadT C (treeTab rg n p a env′ d′ cs′ mq)
                → WalkR C (e1 ++ˡ e2) fin
      walk-tabx C n p a b env d env′ d′ e cs′ HM.Nothing  h W r hb hs xr g th hE D = w-exit C a W r hE
      walk-tabx C n p a b env d env′ d′ e cs′ (HM.Just q) h W r hb hs xr g th hE D =
        walk-tabx2 C n p a env′ d′ e cs′ q h W
          (setsR-ok (L (E C)) env d (bStmts b) hs (calls-at a b hb) (w-ok W) (w-env W) (w-clean W) (w-mem W) (D a in-here b hb) xr) g th hE D

      walk-tabx2 : ∀ C n p a env′ d′ e cs′ q {env d σ σ1 e1 e2 nx fin} → xeIn rg env′ d′ e ≡ HM.Just q
                 → WS C env d σ → RegRes (L (E C)) (σr C) σ env′ d′ σ1 e1 → Go σ1 (TSwitch e cs′) nx → Then bs nx σ1 e2 fin
                 → runTree (TabX a q cs′ (treeArms rg n (a ∷ p) env′ d′ (caseTargets cs′))) (+ v C) ≡ HM.Just (E C)
                 → DeadT C (TabX a q cs′ (treeArms rg n (a ∷ p) env′ d′ (caseTargets cs′)))
                 → WalkR C (e1 ++ˡ e2) fin
      walk-tabx2 C n p a env′ d′ e cs′ q h W R (gSw {a = a2} ew cw) (tTo r′) hE D =
        quiet-w C (r-quiet R)
          (walk C n (a ∷ p) env′ d′ a2 (ws-step C W R) r′ (tab-go C n (a ∷ p) env′ d′ e cs′ q (ws-step C W R) h ew cw hE)
            (λ z i → D z (in-there (arm-inner n (a ∷ p) env′ d′ (caseTargets cs′) a2 z (case-in cs′ (+ _) a2 cw) i))))

    -- What the blocks do from a state, those made do from it.
    cases-run : ∀ {a σ e fin} → Ok (regs σ) → Runs bs a σ e fin → Done us a σ e fin
    cases-run {a} {σ} o r = c-runs (agree-refl (L a) σ o) r

  -- -------------------------------------------------------------------------
  -- casesStep

  PE : PartsEquiv
  PE = PartsOK.partsEquiv cfg F RF Wd Wd FO

  check-by : ∀ bs a0 x cs lv → (∀ b → In b bs → AllCalls (bStmts b)) → pureX x ≡ True
           → (mt : HM.Maybe Tree) → treeOf cfg bs a0 x cs (lookupM a0 (byAddr bs)) ≡ mt
           → checkTree cfg bs (casesOut a0 x cs bs) lv x cs mt ≡ True
           → ∀ {a σ e fin} → Ok (regs σ) → Runs bs a σ e fin
           → Done (map (dseWith cfg lv) (casesOut a0 x cs bs)) a σ e fin
  check-by bs a0 x cs lv calls px HM.Nothing  ht ()
  check-by bs a0 x cs lv calls px (HM.Just T) ht hc o r =
    Inst.cases-run PE RA bs a0 x cs lv calls px T ht
      (b-&&-l (agreesAt x cs T (pointsT T ++ keyPoints cs)) _ hc)
      (b-&&-l _ _ (b-&&-r (agreesAt x cs T (pointsT T ++ keyPoints cs)) _ hc))
      (b-&&-r _ _ (b-&&-r (agreesAt x cs T (pointsT T ++ keyPoints cs)) _ hc))
      o r

  step-by : ∀ bs a0 x cs us → (∀ b → In b bs → AllCalls (bStmts b)) → (c : Bool)
          → (pureX x && checkTree cfg bs (casesOut a0 x cs bs) (liveness cfg (casesOut a0 x cs bs)) x cs
                                  (treeOf cfg bs a0 x cs (lookupM a0 (byAddr bs)))) ≡ c
          → (if c then HM.Just (map (dseWith cfg (liveness cfg (casesOut a0 x cs bs))) (casesOut a0 x cs bs)) else HM.Nothing) ≡ HM.Just us
          → ∀ {a σ e fin} → Ok (regs σ) → Runs bs a σ e fin → Done us a σ e fin
  step-by bs a0 x cs us calls False hc () o r
  step-by bs a0 x cs us calls True  hc hu o r =
    subst (λ u → Done u _ _ _ _) (hj-inj hu)
      (check-by bs a0 x cs (liveness cfg (casesOut a0 x cs bs)) calls (b-&&-l (pureX x) _ hc) (treeOf cfg bs a0 x cs (lookupM a0 (byAddr bs))) refl
                (b-&&-r (pureX x) _ hc) o r)

  -- casesFromTests's step is sound: where casesStep gives blocks, what the
  -- blocks do from a state, those do from it, seen alike.
  cases-ok : ∀ bs a0 x cs us → casesStep cfg bs a0 x cs ≡ HM.Just us → (∀ b → In b bs → AllCalls (bStmts b))
           → ∀ {a σ e fin} → Ok (regs σ) → Runs bs a σ e fin → Done us a σ e fin
  cases-ok bs a0 x cs us h calls o r = step-by bs a0 x cs us calls _ refl h o r

-- ---------------------------------------------------------------------------
-- From the input's world to the output's

-- The blocks run in the input's world are run in the output's from the same
-- state (SameWorld); there casesStep is sound (the output's world respects
-- the convention: AllCalls, of it).
module CasesEntry (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd Wd′ : World) (FO : FloatsOK cfg F) (RA : ResRegsOf cfg) where
  open RegFile RF
  open SameW cfg F RF Wd Wd′ using (Sm; same-ok; FinSm; SameWorld; runs-world; module SG)
  open Dse cfg F RF Wd′ Wd′ FO using (Done)
  open Steps cfg F RF Wd′ Wd′ using (AllCalls)
  open CasesSound cfg F RF Wd′ FO RA using (cases-ok)

  record CasesTo (us : List Block) (a : Integer) (σ : St) (e : List Event) (fin : Final) : Set where
    constructor cases-to
    field
      mid  : Final
      same : FinSm fin mid
      run  : Done us a σ e mid

  module _ (X : SameWorld) where
    cases-cont : ∀ bs a0 x cs us → casesStep cfg bs a0 x cs ≡ HM.Just us → (∀ b → In b bs → AllCalls (bStmts b))
               → ∀ {a σ e fin} → Ok (regs σ) → Σ Final (λ f → Graph.Runs cfg F RF Wd′ bs a σ e f × FinSm fin f) → CasesTo us a σ e fin
    cases-cont bs a0 x cs us h calls o (f , r , q) = cases-to f q (cases-ok bs a0 x cs us h calls o r)

    -- casesFromTests's step is sound, from the input's world to the output's.
    cases-sound : ∀ bs a0 x cs us → casesStep cfg bs a0 x cs ≡ HM.Just us → (∀ b → In b bs → AllCalls (bStmts b))
                → ∀ {a σ e fin} → Ok (regs σ) → SG.Runs bs a σ e fin → CasesTo us a σ e fin
    cases-sound bs a0 x cs us h calls o r = cases-cont bs a0 x cs us h calls o (runs-world X bs (same-ok (λ _ → refl) (λ _ → refl) o o) r)
