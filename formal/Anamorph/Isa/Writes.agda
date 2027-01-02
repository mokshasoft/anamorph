-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: COMPILE pragmas; formal/check.sh refuses what --safe would.)
--
-- What an instruction writes, as the manuals say it: a list of registers
-- and memory cells, each with the value it gets, all of them read from the
-- state before the instruction (or the packet). As statements, which run one
-- after another, a later value may read what an earlier write has changed;
-- then it is saved first, in a temporary. No lifter has to find the order:
-- any is right, and one that needs no temporary gives none. (Proved in
-- Anamorph.Isa.Writes.Sound.)
module Anamorph.Isa.Writes where

open import Haskell.Prelude hiding (Eq)

open import Anamorph.Flow.Prop using (hasMem)
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt

-- | To a register, or to memory: the address, and the value, as wide as it
-- is.
data Write : Set where
  ToReg : Reg → Expr → Write
  ToMem : Expr → Expr → Write
{-# COMPILE AGDA2HS Write #-}

-- | The statement of one.
stmtOf : Write → Stmt
stmtOf (ToReg r e) = Assign r e
stmtOf (ToMem a e) = Store a e
{-# COMPILE AGDA2HS stmtOf #-}

-- | Whether a write changes what an expression reads. (ov: the names a
-- register's write may change, lcOverlaps.)
clobbers : (String → List String) → Write → Expr → Bool
clobbers ov (ToReg r _) e = any (λ n → elem n (ov (regName r))) (namesE e)
clobbers _  (ToMem _ _) e = hasMem e
{-# COMPILE AGDA2HS clobbers #-}

-- ---------------------------------------------------------------------------
-- Values saved from a write w: each one it clobbers goes to the next
-- temporary (the k-th, of the value's width) and is read from there.

-- (ov as above; tmp k w: the k-th temporary, of width w.)

saveE : (String → List String) → (Nat → W → Reg) → Write → Nat → Expr → List Stmt
saveE ov tmp w k e = if clobbers ov w e then Assign (tmp k (widthOf e)) e ∷ [] else []
{-# COMPILE AGDA2HS saveE #-}

readE : (String → List String) → (Nat → W → Reg) → Write → Nat → Expr → Expr
readE ov tmp w k e = if clobbers ov w e then RegE (tmp k (widthOf e)) else e
{-# COMPILE AGDA2HS readE #-}

nextE : (String → List String) → (Nat → W → Reg) → Write → Nat → Expr → Nat
nextE ov _ w k e = if clobbers ov w e then 1 + k else k
{-# COMPILE AGDA2HS nextE #-}

-- | Of each write after w: what is saved, the writes as they are then, and
-- the next temporary.
saves : (String → List String) → (Nat → W → Reg) → Write → Nat → List Write → List Stmt
saves _  _   _ _ []               = []
saves ov tmp w k (ToReg _ e ∷ ws) = saveE ov tmp w k e ++ saves ov tmp w (nextE ov tmp w k e) ws
saves ov tmp w k (ToMem a e ∷ ws) =
  saveE ov tmp w k a ++ saveE ov tmp w (nextE ov tmp w k a) e ++ saves ov tmp w (nextE ov tmp w (nextE ov tmp w k a) e) ws
{-# COMPILE AGDA2HS saves #-}

rest : (String → List String) → (Nat → W → Reg) → Write → Nat → List Write → List Write
rest _  _   _ _ []               = []
rest ov tmp w k (ToReg r e ∷ ws) = ToReg r (readE ov tmp w k e) ∷ rest ov tmp w (nextE ov tmp w k e) ws
rest ov tmp w k (ToMem a e ∷ ws) =
  ToMem (readE ov tmp w k a) (readE ov tmp w (nextE ov tmp w k a) e) ∷ rest ov tmp w (nextE ov tmp w (nextE ov tmp w k a) e) ws
{-# COMPILE AGDA2HS rest #-}

next : (String → List String) → (Nat → W → Reg) → Write → Nat → List Write → Nat
next _  _   _ k []               = k
next ov tmp w k (ToReg _ e ∷ ws) = next ov tmp w (nextE ov tmp w k e) ws
next ov tmp w k (ToMem a e ∷ ws) = next ov tmp w (nextE ov tmp w (nextE ov tmp w k a) e) ws
{-# COMPILE AGDA2HS next #-}

-- | The writes in turn, each after the saves it makes necessary. (The
-- first list only shows Agda that it stops: it is as long as the other.)
inTurn : (String → List String) → (Nat → W → Reg) → List Write → Nat → List Write → List Stmt
inTurn _  _   []       _ _        = []
inTurn _  _   (_ ∷ _)  _ []       = []
inTurn ov tmp (_ ∷ sh) k (w ∷ ws) = saves ov tmp w k ws ++ stmtOf w ∷ inTurn ov tmp sh (next ov tmp w k ws) (rest ov tmp w k ws)
{-# COMPILE AGDA2HS inTurn #-}

-- | All at once.
together : (String → List String) → (Nat → W → Reg) → List Write → List Stmt
together ov tmp ws = inTurn ov tmp ws 0 ws
{-# COMPILE AGDA2HS together #-}
