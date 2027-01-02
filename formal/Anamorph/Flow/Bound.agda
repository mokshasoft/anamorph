-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The check of the cases boundSwitches drops (core/Disasm/Decompile/Tables.hs
-- finds them). Of a jump table with no
-- default, Tables.hs gives the keys it keeps; this drops a key it does not
-- keep only where the index can never have it there:
--
--  * the index has fewer bits than the key needs (it is typed), or
--  * the block is not the function's entry, and every block that may go to
--    it ends in a test that, with what that block and this one set
--    substituted, the index a register r there (or r widened) and r the
--    key, is a constant that goes elsewhere.
--
-- Run from the entry, the blocks with those keys dropped do what the input
-- does (Anamorph.Flow.Bound.Sound).
module Anamorph.Flow.Bound where

open import Haskell.Prelude hiding (Eq)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.EvalI using (MachineI; bitsI; mod2I; nonzeroI)
open import Anamorph.IR.Simplify using (simplifyT)
open import Anamorph.Prim.Names
open import Anamorph.Flow.Live
open import Anamorph.Flow.Target
open import Anamorph.Flow.Prop using (Env; substWith)
open import Anamorph.Flow.Cases using (typedE; substR; knownAll; setsR; inRange)

-- ---------------------------------------------------------------------------
-- The index's register

regOf : Expr → Maybe Reg
regOf (RegE r)      = Just r
regOf (Const _ _)   = Nothing
regOf (MemE _ _)    = Nothing
regOf (Bin _ _ _)   = Nothing
regOf (Shift _ _ _) = Nothing
regOf (Rel _ _ _)   = Nothing
regOf (Logic _ _ _) = Nothing
regOf (Not _)       = Nothing
regOf (Un _ _)      = Nothing
regOf (ZExt _ _)    = Nothing
regOf (SExt _ _)    = Nothing
regOf (Trunc _ _)   = Nothing
regOf (Sel _ _ _)   = Nothing
regOf (Unk _ _)     = Nothing
{-# COMPILE AGDA2HS regOf #-}

-- The register an index is, itself or zero-extended.
baseOf : Expr → Maybe Reg
baseOf (RegE r)      = Just r
baseOf (ZExt _ a)    = regOf a
baseOf (Const _ _)   = Nothing
baseOf (MemE _ _)    = Nothing
baseOf (Bin _ _ _)   = Nothing
baseOf (Shift _ _ _) = Nothing
baseOf (Rel _ _ _)   = Nothing
baseOf (Logic _ _ _) = Nothing
baseOf (Not _)       = Nothing
baseOf (Un _ _)      = Nothing
baseOf (SExt _ _)    = Nothing
baseOf (Trunc _ _)   = Nothing
baseOf (Sel _ _ _)   = Nothing
baseOf (Unk _ _)     = Nothing
{-# COMPILE AGDA2HS baseOf #-}

-- A constant's value.
litOf : Expr → Maybe Integer
litOf (Const w k)   = Just (mod2I (bitsI w) k)
litOf (RegE _)      = Nothing
litOf (MemE _ _)    = Nothing
litOf (Bin _ _ _)   = Nothing
litOf (Shift _ _ _) = Nothing
litOf (Rel _ _ _)   = Nothing
litOf (Logic _ _ _) = Nothing
litOf (Not _)       = Nothing
litOf (Un _ _)      = Nothing
litOf (ZExt _ _)    = Nothing
litOf (SExt _ _)    = Nothing
litOf (Trunc _ _)   = Nothing
litOf (Sel _ _ _)   = Nothing
litOf (Unk _ _)     = Nothing
{-# COMPILE AGDA2HS litOf #-}

-- r, at its width, as the constant k.
isReg : Reg → Reg → Bool
isReg r q = regName q == regName r && eqW (regW q) (regW r)
{-# COMPILE AGDA2HS isReg #-}

atKey : Reg → Integer → Reg → Maybe Expr
atKey r k q = if isReg r q then Just (Const (regW r) k) else Nothing
{-# COMPILE AGDA2HS atKey #-}

-- ---------------------------------------------------------------------------
-- A way into s, for the key k

-- The test, decided: it does not go to s.
awayVal : Integer → Integer → Integer → Maybe Integer → Bool
awayVal _ _ _ Nothing  = False
awayVal s t n (Just b) = if nonzeroI b then not (t == s) else not (n == s)
{-# COMPILE AGDA2HS awayVal #-}

-- The test c2 with the index's register the key.
awayReg : MachineI → Integer → Integer → Integer → Integer → Maybe Expr → Maybe Reg → Bool
awayReg _  _ _ _ _ Nothing   _        = False
awayReg _  _ _ _ _ (Just _)  Nothing  = False
awayReg mi s k t n (Just c2) (Just r) =
  typedE (substWith (atKey r k) c2) && awayVal s t n (litOf (simplifyT mi (substWith (atKey r k) c2)))
{-# COMPILE AGDA2HS awayReg #-}

-- The index, in what the registers hold at the end of the block before.
awayIdx : MachineI → Integer → Integer → Expr → Integer → Integer → Env → Maybe Expr → Bool
awayIdx _  _ _ _ _ _ _   Nothing   = False
awayIdx mi s k c t n env (Just x2) = awayReg mi s k t n (substR mi env [] c) (baseOf x2)
{-# COMPILE AGDA2HS awayIdx #-}

awaySets : LiveCfg → Integer → Integer → Expr → Expr → Integer → Integer → Env → Maybe (Env × List String) → Bool
awaySets _   _ _ _ _ _ _ _   Nothing           = False
awaySets cfg s k e c t n env (Just (env2 , d2)) = awayIdx (lcMachine cfg) s k c t n env (substR (lcMachine cfg) env2 d2 e)
{-# COMPILE AGDA2HS awaySets #-}

-- The block before (its statements, its end), then s's statements, then
-- the index e: the key k does not come this way.
awayTerm : LiveCfg → Integer → Integer → Expr → List Stmt → List Stmt → Term → Bool
awayTerm cfg s k e ss ssp (TIf c t n)    =
  awaySets cfg s k e c t n (knownAll cfg emptyNM ssp) (setsR cfg (knownAll cfg emptyNM ssp) [] ss)
awayTerm _   _ _ _ _  _   (TRet _)       = False
awayTerm _   _ _ _ _  _   (TFall _)      = False
awayTerm _   _ _ _ _  _   (TGoto _)      = False
awayTerm _   _ _ _ _  _   (TSwitch _ _)  = False
awayTerm _   _ _ _ _  _   TEnd           = False
{-# COMPILE AGDA2HS awayTerm #-}

-- Of every block: it does not go to s, or not with the key.
noWay : LiveCfg → Integer → Integer → Expr → List Stmt → Block → Bool
noWay cfg s k e ss bp = not (elem s (succsOf (bTerm bp))) || awayTerm cfg s k e ss (bStmts bp) (bTerm bp)
{-# COMPILE AGDA2HS noWay #-}

-- The index never has the key: too wide for it, or no way in brings it.
outRange : Expr → Integer → Bool
outRange e k = typedE e && not (inRange e k)
{-# COMPILE AGDA2HS outRange #-}

never : LiveCfg → List Block → Integer → Integer → Expr → List Stmt → Integer → Bool
never cfg bs entry s e ss k = outRange e k || (not (s == entry) && all (noWay cfg s k e ss) bs)
{-# COMPILE AGDA2HS never #-}

-- Dropped: Tables.hs does not keep it, and it is never there.
dropK : LiveCfg → List Block → Integer → Maybe (List Integer) → Integer → Expr → List Stmt → Integer → Bool
dropK _   _  _     Nothing   _ _ _  _ = False
dropK cfg bs entry (Just ks) s e ss k = not (elem k ks) && never cfg bs entry s e ss k
{-# COMPILE AGDA2HS dropK #-}

-- ---------------------------------------------------------------------------
-- The cases, trimmed

keepArm : List Integer → Integer → List (List Integer × Integer) → List (List Integer × Integer)
keepArm []       _ rest = rest
keepArm (k ∷ ks) t rest = (k ∷ ks , t) ∷ rest
{-# COMPILE AGDA2HS keepArm #-}

trimArms : (Integer → Bool) → List (List Integer × Integer) → List (List Integer × Integer)
trimArms _  []              = []
trimArms dr ((ks , t) ∷ arms) = keepArm (filter (λ k → not (dr k)) ks) t (trimArms dr arms)
{-# COMPILE AGDA2HS trimArms #-}

trimCases : (Integer → Bool) → Cases → Cases
trimCases dr (MkCases arms Nothing)  = MkCases (trimArms dr arms) Nothing
trimCases _  (MkCases arms (Just d)) = MkCases arms (Just d)
{-# COMPILE AGDA2HS trimCases #-}

trimTerm : LiveCfg → List Block → Integer → Maybe (List Integer) → Integer → List Stmt → Term → Term
trimTerm cfg bs entry kept s ss (TSwitch e cs) = TSwitch e (trimCases (dropK cfg bs entry kept s e ss) cs)
trimTerm _   _  _     _    _ _  (TRet rs)      = TRet rs
trimTerm _   _  _     _    _ _  (TFall m)      = TFall m
trimTerm _   _  _     _    _ _  (TGoto m)      = TGoto m
trimTerm _   _  _     _    _ _  (TIf c t n)    = TIf c t n
trimTerm _   _  _     _    _ _  TEnd           = TEnd
{-# COMPILE AGDA2HS trimTerm #-}

trimBlock : LiveCfg → List Block → Integer → AddrMap (List Integer) → Block → Block
trimBlock cfg bs entry kept b =
  MkBlock (bStart b) (bStmts b) (trimTerm cfg bs entry (lookupM (bStart b) kept) (bStart b) (bStmts b) (bTerm b))
{-# COMPILE AGDA2HS trimBlock #-}

-- The blocks, each jump table without the keys dropped. kept: of the
-- switches Tables.hs trimmed, the keys it keeps.
boundStep : LiveCfg → Integer → AddrMap (List Integer) → List Block → List Block
boundStep cfg entry kept bs = map (trimBlock cfg bs entry kept) bs
{-# COMPILE AGDA2HS boundStep #-}
