-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: COMPILE pragmas; formal/check.sh refuses what --safe would.)
--
-- An ARM instruction as pieces of a function (Anamorph.Isa.Cut): its
-- statements, which go on to the next one; a jump, an end; a return, and a
-- load or a store under a condition, an end that goes round it, and what it
-- does, at an address of its own where no instruction is (one past its own).
module Anamorph.Isa.Arm.Pieces where

open import Haskell.Prelude hiding (Eq)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Isa.Arm.Insn
open import Anamorph.Isa.Arm.Lift
open import Anamorph.Isa.Cut using (Piece; MkPiece)
open import Anamorph.Isa.Writes using (Write; together)
open import Anamorph.Prim using (addI; modI; pow2)

-- | To t where the condition holds, else to n.
branch : Cond → Integer → Integer → Term
branch CAl t _ = TGoto t
branch c   t n = TIf (condE c) t n
{-# COMPILE AGDA2HS branch #-}

-- | A return's end; the others go on.
atEnd : Insn → Maybe Term
atEnd Back = Just (TRet [])
atEnd _    = Nothing
{-# COMPILE AGDA2HS atEnd #-}

run : (String → List String) → (Nat → W → Reg) → List Write → List Stmt
run ov tmp = together ov tmp
{-# COMPILE AGDA2HS run #-}

around : (String → List String) → (Nat → W → Reg) → Integer → Integer → Integer → Cond → Insn → List Piece
around _  _   a pc nx c (Jump o) = MkPiece a nx [] (Just (branch c (modI (addI pc o) (pow2 32)) nx)) ∷ []
around ov tmp a pc nx c i =
  MkPiece a nx [] (Just (branch c (addI a 1) nx)) ∷ MkPiece (addI a 1) nx (run ov tmp (writes pc i)) (atEnd i) ∷ []
{-# COMPILE AGDA2HS around #-}

plain : (String → List String) → (Nat → W → Reg) → Integer → Integer → Maybe (List Write) → List Piece → List Piece
plain ov tmp a nx (Just ws) _  = MkPiece a nx (run ov tmp ws) Nothing ∷ []
plain _  _   _ _  Nothing   ps = ps
{-# COMPILE AGDA2HS plain #-}

-- | The instruction at a, which reads the pc as pc and has the next at nx;
-- ov and tmp as Anamorph.Isa.Writes's `together` has them.
pieces : (String → List String) → (Nat → W → Reg) → Integer → Integer → Integer → Cond → Insn → List Piece
pieces ov tmp a pc nx c i = plain ov tmp a nx (lift pc c i) (around ov tmp a pc nx c i)
{-# COMPILE AGDA2HS pieces #-}
