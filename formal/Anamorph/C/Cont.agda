-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: COMPILE pragmas; formal/check.sh refuses what --safe would.)
--
-- The continuations of the structured C's meaning (plan 0.16, section 4,
-- C2: Anamorph.C.Sem), and what a step computes of them: where a label
-- is (Clight's find_label), where a break and a continue go, the arm a
-- switch picks, the steps that read nothing of the machine's state
-- (next). Compiled, for the structurer's check (C4) and the tree's
-- interpreter (C5).
module Anamorph.C.Cont where

open import Haskell.Prelude hiding (Eq)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.C.Tree

-- What follows the statements left.
data Cont : Set where
  Kstop   : Cont
  -- the rest of a list
  Kseq    : List CTree → Cont → Cont
  -- a loop's body done: the loop's next round (its test, a for's update)
  Kloop   : LoopKind → List CTree → Cont → Cont
  -- a switch's body done: after the switch
  Kswitch : Cont → Cont
{-# COMPILE AGDA2HS Cont #-}

-- (the first that is there)
firstJ : {a : Set} → Maybe a → Maybe a → Maybe a
firstJ (Just x) _ = Just x
firstJ Nothing  m = m
{-# COMPILE AGDA2HS firstJ #-}

-- (each arm's body, one after another: a switch's arms fall through;
-- each its own link, so that falling into an arm and a goto to a label in
-- it find the same continuation)
armsK : List (List Label × List CTree) → Cont → Cont
armsK []               k = k
armsK ((_ , b) ∷ arms) k = Kseq b (armsK arms k)
{-# COMPILE AGDA2HS armsK #-}

-- Where a label is: the statements after it and their continuation, of
-- the list ss whose continuation is k. (Every statement named, none by a
-- catch-all: a proof reduces each case.)
mutual
  findLabel : Integer → List CTree → Cont → Maybe (List CTree × Cont)
  findLabel _ []                      _ = Nothing
  findLabel l (CLabel m ∷ ss)         k = if m == l then Just (ss , k) else findLabel l ss k
  findLabel l (CIf _ a b ∷ ss)        k = firstJ (findLabel l a (Kseq ss k)) (firstJ (findLabel l b (Kseq ss k)) (findLabel l ss k))
  findLabel l (CLoop lk body ∷ ss)    k = firstJ (findLabel l body (Kloop lk body (Kseq ss k))) (findLabel l ss k)
  findLabel l (CSwitchS _ arms ∷ ss)  k = firstJ (findArms l arms (Kswitch (Kseq ss k))) (findLabel l ss k)
  findLabel l (CStmt _ ∷ ss)          k = findLabel l ss k
  findLabel l (CGoto _ ∷ ss)          k = findLabel l ss k
  findLabel l (CIfGoto _ _ ∷ ss)      k = findLabel l ss k
  findLabel l (CBreak ∷ ss)           k = findLabel l ss k
  findLabel l (CIfBreak _ ∷ ss)       k = findLabel l ss k
  findLabel l (CContinue ∷ ss)        k = findLabel l ss k
  findLabel l (CRet _ ∷ ss)           k = findLabel l ss k
  findLabel l (CSwitch _ _ ∷ ss)      k = findLabel l ss k
  findLabel l (CRetCall _ ∷ ss)       k = findLabel l ss k

  -- in a switch's arms, each arm's body followed by the later arms'
  findArms : Integer → List (List Label × List CTree) → Cont → Maybe (List CTree × Cont)
  findArms _ []                _ = Nothing
  findArms l ((_ , b) ∷ arms) k = firstJ (findLabel l b (armsK arms k)) (findArms l arms k)
{-# COMPILE AGDA2HS findLabel #-}
{-# COMPILE AGDA2HS findArms #-}

-- Where a break goes: after the innermost loop or switch.
breakK : Cont → Maybe Cont
breakK Kstop         = Nothing
breakK (Kseq _ k)    = breakK k
breakK (Kloop _ _ k) = Just k
breakK (Kswitch k)   = Just k
{-# COMPILE AGDA2HS breakK #-}

-- Where a continue goes: the innermost loop's next round.
contK : Cont → Maybe Cont
contK Kstop            = Nothing
contK (Kseq _ k)       = contK k
contK (Kloop lk b k)   = Just (Kloop lk b k)
contK (Kswitch k)      = contK k
{-# COMPILE AGDA2HS contK #-}

-- (a label of a value: it, or default)
isLabel : Integer → Label → Bool
isLabel v (Is w)  = w == v
isLabel _ Default = False
{-# COMPILE AGDA2HS isLabel #-}

isDefault : Label → Bool
isDefault (Is _)  = False
isDefault Default = True
{-# COMPILE AGDA2HS isDefault #-}

-- The arm a switch's value picks (the first with the value, else the
-- first with default): its body and the later arms.
pickBy : (List Label → Bool) → List (List Label × List CTree) → Maybe (List CTree × List (List Label × List CTree))
pickBy _ []                = Nothing
pickBy p ((ls , b) ∷ arms) = if p ls then Just (b , arms) else pickBy p arms
{-# COMPILE AGDA2HS pickBy #-}

pickArm : Integer → List (List Label × List CTree) → Maybe (List CTree × List (List Label × List CTree))
pickArm v arms = firstJ (pickBy (any (isLabel v)) arms) (pickBy (any isDefault) arms)
{-# COMPILE AGDA2HS pickArm #-}

-- What `return f(…);` returns: each result's variable, as the callee's
-- register (Structure.hs makes it of a call and a return of these).
retArgs : List Res → List Arg
retArgs rs = map (λ r → MkArg (resReg r) (RegE (resVar r))) rs
{-# COMPILE AGDA2HS retArgs #-}


-- A position in the function's run (C2's states but the machine's): the
-- statements left and their continuation, or a condition being decided
-- with where each outcome goes (CompCert's Clight decides a condition in
-- one step; here part by part, so a block of the IR that begins inside a
-- condition the structurer made of several is at a position too).
data Pos : Set where
  At  : List CTree → Cont → Pos
  Cnd : Cond → Pos → Pos → Pos
{-# COMPILE AGDA2HS Pos #-}

-- The step from a position that reads nothing of the machine's state and
-- makes nothing seen (a label, a goto, a break, a continue, entering an
-- if or a loop, a condition's `&&` and `||`), of the function's body (a
-- goto's label); Nothing where the step reads the state, ends the run, or
-- there is none. (Every constructor named: a proof reduces each case.)
next : List CTree → Pos → Maybe Pos
next _    (At [] Kstop)                         = Nothing
next _    (At [] (Kseq ss k))                   = Just (At ss k)
next _    (At [] (Kswitch k))                   = Just (At [] k)
next _    (At [] (Kloop (DoWhile c) b k))       = Just (Cnd c (At b (Kloop (DoWhile c) b k)) (At [] k))
next _    (At [] (Kloop Forever b k))           = Just (At b (Kloop Forever b k))
next _    (At [] (Kloop (While c) b k))         = Just (Cnd c (At b (Kloop (While c) b k)) (At [] k))
next _    (At [] (Kloop (For _ _ _) _ _))       = Nothing
next _    (At (CStmt _ ∷ _) _)                  = Nothing
next _    (At (CIf c a b ∷ ss) k)               = Just (Cnd c (At a (Kseq ss k)) (At b (Kseq ss k)))
next _    (At (CLoop (DoWhile c) b ∷ ss) k)     = Just (At b (Kloop (DoWhile c) b (Kseq ss k)))
next _    (At (CLoop Forever b ∷ ss) k)         = Just (At b (Kloop Forever b (Kseq ss k)))
next _    (At (CLoop (While c) b ∷ ss) k)       = Just (Cnd c (At b (Kloop (While c) b (Kseq ss k))) (At [] (Kseq ss k)))
next _    (At (CLoop (For _ _ _) _ ∷ _) _)      = Nothing
next body (At (CGoto l ∷ _) _)                  = fmap (λ p → At (fst p) (snd p)) (findLabel l body Kstop)
next _    (At (CIfGoto c l ∷ ss) k)             = Just (Cnd c (At (CGoto l ∷ []) k) (At ss k))
next _    (At (CBreak ∷ _) k)                   = fmap (At []) (breakK k)
next _    (At (CIfBreak c ∷ ss) k)              = Just (Cnd c (At (CBreak ∷ []) k) (At ss k))
next _    (At (CContinue ∷ _) k)                = fmap (At []) (contK k)
next _    (At (CLabel _ ∷ ss) k)                = Just (At ss k)
next _    (At (CRet _ ∷ _) _)                   = Nothing
next _    (At (CSwitch _ _ ∷ _) _)              = Nothing
next _    (At (CRetCall _ ∷ _) _)               = Nothing
next _    (At (CSwitchS _ _ ∷ _) _)             = Nothing
next _    (Cnd (Test _) _ _)                    = Nothing
next _    (Cnd (After _ _) _ _)                 = Nothing
next _    (Cnd (Both a d) t f)                  = Just (Cnd a (Cnd d t f) f)
next _    (Cnd (OneOf a d) t f)                 = Just (Cnd a t (Cnd d t f))
{-# COMPILE AGDA2HS next #-}
