-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The structured C run, step by step on C2's positions (plan 0.16,
-- section 4, C5): RunC.hs's interpreter. A statement runs as the caller
-- says (`exe`), an expression is valued as it says (`val`); the rest, the
-- control (gotos to labels in nested statements, loops, switches, breaks),
-- is C2's, proved so in Anamorph.C.Run.Sound: each step this takes is a
-- step of Anamorph.C.Sem where the statements and values are Flow.Sem's.
-- (Every constructor named: a proof reduces each case.)
module Anamorph.C.Run where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Simplify using (Fuel; Done; More)
open import Anamorph.C.Tree
open import Anamorph.C.Cont

-- What a step gives: the next position, the state there and what the step
-- made seen; or the run's end (a return of these values, read in that
-- state; falling off the body's end; a goto to no label of the body); or
-- no meaning (a statement or value the caller has none for, a break out of
-- no loop, a switch's value no case lists).
data Out (s v : Set) : Set where
  OGo  : Pos → s → List v → Out s v
  ORet : List Arg → s → List v → Out s v
  OEnd : s → Out s v
  OOut : Integer → s → Out s v
  OBad : String → Out s v
{-# COMPILE AGDA2HS Out #-}

-- (a statement made, then on)
afterX : {s v : Set} → (s → List v → Out s v) → Either String (s × List v) → Out s v
afterX _ (Left w)          = OBad w
afterX k (Right (σ , es)) = k σ es
{-# COMPILE AGDA2HS afterX #-}

-- (a test: not 0 the first way, 0 the other)
testX : {s v : Set} → Pos → Pos → s → Maybe Integer → Out s v
testX _ _ _ Nothing  = OBad "condition"
testX t f σ (Just i) = if i == 0 then OGo f σ [] else OGo t σ []
{-# COMPILE AGDA2HS testX #-}

-- (a goto: to its label, or out of the function)
gotoX : {s v : Set} → Integer → Maybe (List CTree × Cont) → s → Out s v
gotoX l Nothing          σ = OOut l σ
gotoX _ (Just (ss , k)) σ = OGo (At ss k) σ []
{-# COMPILE AGDA2HS gotoX #-}

-- (a switch to labels: the case's target)
caseX : {s v : Set} → List CTree → s → Maybe Integer → Out s v
caseX _    _ Nothing  = OBad "switch index"
caseX body σ (Just a) = gotoX a (findLabel a body Kstop) σ
{-# COMPILE AGDA2HS caseX #-}

switchX : {s v : Set} → List CTree → s → Cases → Maybe Integer → Out s v
switchX _    _ _  Nothing  = OBad "switch index"
switchX body σ cs (Just i) = caseX body σ (caseFor cs i)
{-# COMPILE AGDA2HS switchX #-}

-- (a structured switch: the arm picked and those after it, else past it)
armX : {s v : Set} → List CTree → Cont → s → Maybe (List CTree × List (List Label × List CTree)) → Out s v
armX ss k σ Nothing             = OGo (At ss k) σ []
armX ss k σ (Just (b , later)) = OGo (At b (armsK later (Kswitch (Kseq ss k)))) σ []
{-# COMPILE AGDA2HS armX #-}

switchSX : {s v : Set} → List CTree → Cont → s → List (List Label × List CTree) → Maybe Integer → Out s v
switchSX _  _ _ _    Nothing  = OBad "switch index"
switchSX ss k σ arms (Just i) = armX ss k σ (pickArm i arms)
{-# COMPILE AGDA2HS switchSX #-}

-- (`return f(…)`: the call, then its results returned)
retCallX : {s v : Set} → Stmt → Either String (s × List v) → Out s v
retCallX (Call _ _ _ rs) (Right (σ , es)) = ORet (retArgs rs) σ es
retCallX (Call _ _ _ _)  (Left w)          = OBad w
retCallX (Assign _ _)    _ = OBad "return of a non-call"
retCallX (Store _ _)     _ = OBad "return of a non-call"
retCallX Ret             _ = OBad "return of a non-call"
retCallX (Goto _)        _ = OBad "return of a non-call"
retCallX (IfGoto _ _)    _ = OBad "return of a non-call"
retCallX (Switch _ _)    _ = OBad "return of a non-call"
retCallX (Intrinsic _)   _ = OBad "return of a non-call"
retCallX (Comment _)     _ = OBad "return of a non-call"
retCallX (Todo _ _)      _ = OBad "return of a non-call"
{-# COMPILE AGDA2HS retCallX #-}

-- The steps that read the state (where `next` has none).
stepAt : {s v : Set} → List CTree → (Stmt → s → Either String (s × List v)) → (Expr → s → Maybe Integer) → Pos → s → Out s v
stepAt _    _   _   (At [] Kstop)                       σ = OEnd σ
stepAt _    _   _   (At [] (Kseq _ _))                  _ = OBad "stuck"
stepAt _    _   _   (At [] (Kswitch _))                 _ = OBad "stuck"
stepAt _    _   _   (At [] (Kloop (DoWhile _) _ _))     _ = OBad "stuck"
stepAt _    _   _   (At [] (Kloop Forever _ _))         _ = OBad "stuck"
stepAt _    _   _   (At [] (Kloop (While _) _ _))       _ = OBad "stuck"
stepAt _    exe _   (At [] (Kloop (For i c u) b k))     σ =
  afterX (λ σ2 es → OGo (Cnd c (At b (Kloop (For i c u) b k)) (At [] k)) σ2 es) (exe u σ)
stepAt _    exe _   (At (CStmt x ∷ ss) k)               σ = afterX (λ σ2 es → OGo (At ss k) σ2 es) (exe x σ)
stepAt _    _   _   (At (CIf _ _ _ ∷ _) _)              _ = OBad "stuck"
stepAt _    _   _   (At (CLoop (DoWhile _) _ ∷ _) _)    _ = OBad "stuck"
stepAt _    _   _   (At (CLoop Forever _ ∷ _) _)        _ = OBad "stuck"
stepAt _    _   _   (At (CLoop (While _) _ ∷ _) _)      _ = OBad "stuck"
stepAt _    exe _   (At (CLoop (For i c u) b ∷ ss) k)   σ =
  afterX (λ σ2 es → OGo (Cnd c (At b (Kloop (For i c u) b (Kseq ss k))) (At [] (Kseq ss k))) σ2 es) (exe i σ)
stepAt body _   _   (At (CGoto l ∷ _) _)                σ = gotoX l (findLabel l body Kstop) σ
stepAt _    _   _   (At (CIfGoto _ _ ∷ _) _)            _ = OBad "stuck"
stepAt _    _   _   (At (CBreak ∷ _) _)                 _ = OBad "break outside a loop"
stepAt _    _   _   (At (CIfBreak _ ∷ _) _)             _ = OBad "stuck"
stepAt _    _   _   (At (CContinue ∷ _) _)              _ = OBad "continue outside a loop"
stepAt _    _   _   (At (CLabel _ ∷ _) _)               _ = OBad "stuck"
stepAt _    _   _   (At (CRet xs ∷ _) _)                σ = ORet xs σ []
stepAt body _   val (At (CSwitch x cs ∷ _) _)           σ = switchX body σ cs (val x σ)
stepAt _    exe _   (At (CRetCall x ∷ _) _)             σ = retCallX x (exe x σ)
stepAt _    _   val (At (CSwitchS x arms ∷ ss) k)       σ = switchSX ss k σ arms (val x σ)
stepAt _    _   val (Cnd (Test x) t f)                  σ = testX t f σ (val x σ)
stepAt _    exe _   (Cnd (After x d) t f)               σ = afterX (λ σ2 es → OGo (Cnd d t f) σ2 es) (exe x σ)
stepAt _    _   _   (Cnd (Both _ _) _ _)                _ = OBad "stuck"
stepAt _    _   _   (Cnd (OneOf _ _) _ _)               _ = OBad "stuck"
{-# COMPILE AGDA2HS stepAt #-}

-- (what reads nothing first)
stepOr : {s v : Set} → List CTree → (Stmt → s → Either String (s × List v)) → (Expr → s → Maybe Integer) → Pos → s → Maybe Pos → Out s v
stepOr _    _   _   _ σ (Just p2) = OGo p2 σ []
stepOr body exe val p σ Nothing   = stepAt body exe val p σ
{-# COMPILE AGDA2HS stepOr #-}

-- One step from a position.
stepK : {s v : Set} → List CTree → (Stmt → s → Either String (s × List v)) → (Expr → s → Maybe Integer) → Pos → s → Out s v
stepK body exe val p σ = stepOr body exe val p σ (next body p)
{-# COMPILE AGDA2HS stepK #-}

-- How a run ends: as Out's ends (the events all of the run's), or out of
-- fuel.
data Ends (s v : Set) : Set where
  ERet  : List Arg → s → List v → Ends s v
  EEnd  : s → List v → Ends s v
  EOut  : Integer → s → List v → Ends s v
  EBad  : String → Ends s v
  EFuel : Ends s v
{-# COMPILE AGDA2HS Ends #-}

-- (the events of a step before the rest's)
before : {s v : Set} → List v → Ends s v → Ends s v
before es (ERet xs σ evs) = ERet xs σ (es ++ evs)
before es (EEnd σ evs)    = EEnd σ (es ++ evs)
before es (EOut l σ evs)  = EOut l σ (es ++ evs)
before _  (EBad w)        = EBad w
before _  EFuel           = EFuel
{-# COMPILE AGDA2HS before #-}

-- The run from a position, a step for each fuel.
mutual
  runK : {s v : Set} → Fuel → List CTree → (Stmt → s → Either String (s × List v)) → (Expr → s → Maybe Integer) → Pos → s → Ends s v
  runK Done     _    _   _   _ _ = EFuel
  runK (More n) body exe val p σ = runOut n body exe val (stepK body exe val p σ)

  runOut : {s v : Set} → Fuel → List CTree → (Stmt → s → Either String (s × List v)) → (Expr → s → Maybe Integer) → Out s v → Ends s v
  runOut n body exe val (OGo p2 σ2 es) = before es (runK n body exe val p2 σ2)
  runOut _ _    _   _   (ORet xs σ es) = ERet xs σ es
  runOut _ _    _   _   (OEnd σ)       = EEnd σ []
  runOut _ _    _   _   (OOut l σ)     = EOut l σ []
  runOut _ _    _   _   (OBad w)       = EBad w
{-# COMPILE AGDA2HS runK #-}
{-# COMPILE AGDA2HS runOut #-}
