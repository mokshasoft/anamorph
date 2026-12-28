-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: COMPILE pragmas; formal/check.sh refuses what --safe would.)
--
-- Equality of the structured C's parts (plan 0.16, section 4, C3): the
-- same tree, over Anamorph.IR.Equal's eqE. Written out per type, so that
-- Anamorph.C.Equal.Sound proves each equal only when equal (its proofs
-- match on the views scripts/views.py writes, Anamorph.C.Equal.Views).
module Anamorph.C.Equal where

open import Haskell.Prelude hiding (Eq)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Equal using (eqE)
open import Anamorph.C.Tree
open import Anamorph.C.Cont

eqReg : Reg → Reg → Bool
eqReg (MkReg n w) (MkReg m v) = n == m && eqW w v
{-# COMPILE AGDA2HS eqReg #-}

eqRegs : List Reg → List Reg → Bool
eqRegs []       []       = True
eqRegs (r ∷ rs) (s ∷ ss) = eqReg r s && eqRegs rs ss
eqRegs _        _        = False
{-# COMPILE AGDA2HS eqRegs #-}

eqConv : Conv → Conv → Bool
eqConv (Std rs) (Std ss) = eqRegs rs ss
eqConv (Own rs) (Own ss) = eqRegs rs ss
eqConv _        _        = False
{-# COMPILE AGDA2HS eqConv #-}

eqReads : Reads → Reads → Bool
eqReads (ReadsRegs rs) (ReadsRegs ss) = eqRegs rs ss
eqReads ReadsAny       ReadsAny       = True
eqReads _              _              = False
{-# COMPILE AGDA2HS eqReads #-}

eqArg : Arg → Arg → Bool
eqArg (MkArg r e) (MkArg s f) = eqReg r s && eqE e f
{-# COMPILE AGDA2HS eqArg #-}

eqArgs : List Arg → List Arg → Bool
eqArgs []       []       = True
eqArgs (a ∷ us) (b ∷ bs) = eqArg a b && eqArgs us bs
eqArgs _        _        = False
{-# COMPILE AGDA2HS eqArgs #-}

eqRes : Res → Res → Bool
eqRes (MkRes r v) (MkRes s u) = eqReg r s && eqReg v u
{-# COMPILE AGDA2HS eqRes #-}

eqRess : List Res → List Res → Bool
eqRess []       []       = True
eqRess (a ∷ us) (b ∷ bs) = eqRes a b && eqRess us bs
eqRess _        _        = False
{-# COMPILE AGDA2HS eqRess #-}

eqStmt : Stmt → Stmt → Bool
eqStmt (Assign r e)      (Assign s f)      = eqReg r s && eqE e f
eqStmt (Store a e)       (Store b f)       = eqE a b && eqE e f
eqStmt Ret               Ret               = True
eqStmt (Call t c us rs)  (Call u d bs ss)  = eqE t u && eqConv c d && eqArgs us bs && eqRess rs ss
eqStmt (Goto a)          (Goto b)          = a == b
eqStmt (IfGoto e a)      (IfGoto f b)      = eqE e f && a == b
eqStmt (Switch e ts)     (Switch f us)     = eqE e f && ts == us
eqStmt (Intrinsic x)     (Intrinsic y)     = x == y
eqStmt (Comment x)       (Comment y)       = x == y
eqStmt (Todo x r)        (Todo y s)        = x == y && eqReads r s
eqStmt _                 _                 = False
{-# COMPILE AGDA2HS eqStmt #-}

eqCases : Cases → Cases → Bool
eqCases (MkCases us o) (MkCases bs p) = us == bs && o == p
{-# COMPILE AGDA2HS eqCases #-}

eqCond : Cond → Cond → Bool
eqCond (Test e)    (Test f)    = eqE e f
eqCond (After s c) (After t d) = eqStmt s t && eqCond c d
eqCond (Both a b)  (Both c d)  = eqCond a c && eqCond b d
eqCond (OneOf a b) (OneOf c d) = eqCond a c && eqCond b d
eqCond _           _           = False
{-# COMPILE AGDA2HS eqCond #-}

eqLoopKind : LoopKind → LoopKind → Bool
eqLoopKind (DoWhile c)   (DoWhile d)   = eqCond c d
eqLoopKind Forever       Forever       = True
eqLoopKind (While c)     (While d)     = eqCond c d
eqLoopKind (For i c u)   (For j d v)   = eqStmt i j && eqCond c d && eqStmt u v
eqLoopKind _             _             = False
{-# COMPILE AGDA2HS eqLoopKind #-}

eqLabel : Label → Label → Bool
eqLabel (Is v)  (Is w)  = v == w
eqLabel Default Default = True
eqLabel _       _       = False
{-# COMPILE AGDA2HS eqLabel #-}

eqLabels : List Label → List Label → Bool
eqLabels []       []       = True
eqLabels (a ∷ us) (b ∷ bs) = eqLabel a b && eqLabels us bs
eqLabels _        _        = False
{-# COMPILE AGDA2HS eqLabels #-}

mutual
  eqTree : CTree → CTree → Bool
  eqTree (CStmt s)       (CStmt t)       = eqStmt s t
  eqTree (CIf c a b)     (CIf d x y)     = eqCond c d && eqTrees a x && eqTrees b y
  eqTree (CLoop k b)     (CLoop l c)     = eqLoopKind k l && eqTrees b c
  eqTree (CGoto a)       (CGoto b)       = a == b
  eqTree (CIfGoto c a)   (CIfGoto d b)   = eqCond c d && a == b
  eqTree CBreak          CBreak          = True
  eqTree (CIfBreak c)    (CIfBreak d)    = eqCond c d
  eqTree CContinue       CContinue       = True
  eqTree (CLabel a)      (CLabel b)      = a == b
  eqTree (CRet us)       (CRet bs)       = eqArgs us bs
  eqTree (CSwitch e cs)  (CSwitch f ds)  = eqE e f && eqCases cs ds
  eqTree (CRetCall s)    (CRetCall t)    = eqStmt s t
  eqTree (CSwitchS e us) (CSwitchS f bs) = eqE e f && eqArms us bs
  eqTree _               _               = False

  eqTrees : List CTree → List CTree → Bool
  eqTrees []       []       = True
  eqTrees (a ∷ us) (b ∷ bs) = eqTree a b && eqTrees us bs
  eqTrees _        _        = False

  eqArms : List (List Label × List CTree) → List (List Label × List CTree) → Bool
  eqArms []               []               = True
  eqArms ((l , b) ∷ us)   ((m , c) ∷ bs)   = eqLabels l m && eqTrees b c && eqArms us bs
  eqArms _                _                = False
{-# COMPILE AGDA2HS eqTree #-}
{-# COMPILE AGDA2HS eqTrees #-}
{-# COMPILE AGDA2HS eqArms #-}

eqCont : Cont → Cont → Bool
eqCont Kstop          Kstop          = True
eqCont (Kseq a k)     (Kseq b l)     = eqTrees a b && eqCont k l
eqCont (Kloop x a k)  (Kloop y b l)  = eqLoopKind x y && eqTrees a b && eqCont k l
eqCont (Kswitch k)    (Kswitch l)    = eqCont k l
eqCont _              _              = False
{-# COMPILE AGDA2HS eqCont #-}

eqPos : Pos → Pos → Bool
eqPos (At a k)    (At b l)    = eqTrees a b && eqCont k l
eqPos (Cnd c t f) (Cnd d u g) = eqCond c d && eqPos t u && eqPos f g
eqPos _           _           = False
{-# COMPILE AGDA2HS eqPos #-}
