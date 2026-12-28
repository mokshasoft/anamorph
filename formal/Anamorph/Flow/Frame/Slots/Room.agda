-- Room for the slots a call passes, in its targets' files (plan 0.16,
-- step 3's link: roomS, of each call statement of a function of (1)).
--
-- A function's file gives a name the width its versions give it (Model's
-- widthsOf). Program.hs gives each function a table of the slots it may
-- name, with their widths (its frame's versions', frameTab, and its own
-- and its callees' signatures'); the table is data, not trusted. Two
-- checks:
--   slotsAt: each slot the function's file's table names is at its table's
--     width (Decompile.hs, with the widths' one width per name);
--   progRoomOk: each slot a call of a function of (1) passes has room in
--     the table of each of the call's targets and of each function not of
--     (1) (Program.hs's program check).
-- Together, each slot has room in the file of any target the link may
-- meet: a function of (1) is one of the call's targets (TgtIn), a
-- function no table lists names no slot.

open import Haskell.Prelude

-- (Only what reads the call's targets takes Slots's parameters, the
-- memory cell's u and the stack's direction.)
module Anamorph.Flow.Frame.Slots.Room where

open import Haskell.Data.Maybe using (isJust)
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.EvalI using (bitsI)
open import Anamorph.Flow.Model using (entriesOf)
open import Anamorph.Prim using (eqI; leI)
open import Anamorph.Flow.FixCall using (isSlot)
open import Anamorph.Flow.Frame.Slots.Types using (ProgFn; FrameIO; fiStk)
import Anamorph.Flow.Frame.Slots as S

-- (a table: each function's slots and their widths in bits)
lookupS : String → List (String × Integer) → Maybe Integer
lookupS _ []             = Nothing
lookupS n ((m , w) ∷ ts) = if m == n then Just w else lookupS n ts
{-# COMPILE AGDA2HS lookupS #-}

tabOf : List (Integer × List (String × Integer)) → Integer → List (String × Integer)
tabOf []             _ = []
tabOf ((h , t) ∷ ts) g = if h == g then t else tabOf ts g
{-# COMPILE AGDA2HS tabOf #-}

-- a register of the versions: no slot, or a slot at the table's width
slotOk : List (String × Integer) → Reg → Bool
slotOk tab r = not (isSlot (regName r)) || maybe False (λ x → eqI x (bitsI (regW r))) (lookupS (regName r) tab)
{-# COMPILE AGDA2HS slotOk #-}

-- (every entry of the file's table: the versions' registers and the
-- names made of them, Model's entriesOf)
-- A table of a function's frame (untrusted data, Program.hs's): each
-- slot its versions name, at its width (a call through a pointer passes
-- slots no signature gives).
frameTab : List Reg → List (List Block) → List (String × Integer)
frameTab machs vs = map (λ r → (regName r , bitsI (regW r))) (filter (λ r → isSlot (regName r)) (entriesOf machs vs))
{-# COMPILE AGDA2HS frameTab #-}

slotsAt : List (String × Integer) → List Reg → List (List Block) → Bool
slotsAt tab machs vs = all (slotOk tab) (entriesOf machs vs)
{-# COMPILE AGDA2HS slotsAt #-}

-- no machine register a slot
machsNS : List Reg → Bool
machsNS machs = all (λ r → not (isSlot (regName r))) machs
{-# COMPILE AGDA2HS machsNS #-}

isC1Of : Integer → Bool → List ProgFn → Integer → Bool
isC1Of u down fs g = maybe False (λ p → isJust (snd p)) (S.lookupFn u down g fs)
{-# COMPILE AGDA2HS isC1Of #-}

roomIn : List (String × Integer) → Reg → Bool
roomIn tab r = maybe True (λ x → leI (bitsI (regW r)) x) (lookupS (regName r) tab)
{-# COMPILE AGDA2HS roomIn #-}

-- a table's function: one of (1) not among the call's targets, or room
-- in it for every slot
tabRoom : Integer → Bool → List ProgFn → Expr → List (Integer × Reg) → Integer × List (String × Integer) → Bool
tabRoom u down fs t crs gt = (isC1Of u down fs (fst gt) && not (elem (fst gt) (S.callTargets u down (S.progKeys u down fs) t))) || all (λ cr → roomIn (snd gt) (snd cr)) crs
{-# COMPILE AGDA2HS tabRoom #-}

stmtRoom : Integer → Bool → List (Integer × List (String × Integer)) → List ProgFn → FrameIO → Stmt → Bool
stmtRoom u down ts fs so (Call t c xs _) = maybe True (λ kd → all (λ cr → isSlot (regName (snd cr))) (fiStk so t c kd) && all (tabRoom u down fs t (fiStk so t c kd)) ts) (S.depthOf u down xs)
stmtRoom _ _ _  _  _  (Assign _ _)    = True
stmtRoom _ _ _  _  _  (Store _ _)     = True
stmtRoom _ _ _  _  _  (IfGoto _ _)    = True
stmtRoom _ _ _  _  _  (Switch _ _)    = True
stmtRoom _ _ _  _  _  Ret             = True
stmtRoom _ _ _  _  _  (Goto _)        = True
stmtRoom _ _ _  _  _  (Intrinsic _)   = True
stmtRoom _ _ _  _  _  (Comment _)     = True
stmtRoom _ _ _  _  _  (Todo _ _)      = True
{-# COMPILE AGDA2HS stmtRoom #-}

fnRoom : Integer → Bool → List (Integer × List (String × Integer)) → List ProgFn → ProgFn → Bool
fnRoom u down ts fs f = maybe True (λ gso → all (λ b → all (stmtRoom u down ts fs (snd gso)) (bStmts b)) (fst (snd f))) (snd (snd f))
{-# COMPILE AGDA2HS fnRoom #-}

progRoomOk : Integer → Bool → List (Integer × List (String × Integer)) → List ProgFn → Bool
progRoomOk u down ts fs = all (fnRoom u down ts fs) fs
{-# COMPILE AGDA2HS progRoomOk #-}
