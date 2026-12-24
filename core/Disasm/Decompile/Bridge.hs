-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE GADTs #-}
-- | The boundary of the passes compiled from Agda (formal/Anamorph/Flow,
-- plan 0.16, section 3): the typed IR's statements and blocks, whose width
-- is a type, to those of "Anamorph.IR.Stmt", whose width is a value, and
-- back, where GHC's types check the widths again. Nothing is decided here:
-- each constructor goes to the one of the same meaning.
module Disasm.Decompile.Bridge
  ( regU
  , someRegU
  , regB
  , exprB
  , argU
  , argB
  , convU
  , convB
  , stmtU
  , stmtB
  , blockU
  , blocksBack
  , blocksFrom
  , blockB
  , controlBack
  , casesU
  ) where

import qualified Anamorph.IR.Expr as U
import qualified Anamorph.IR.Stmt as U
import qualified Data.Map.Strict as M
import           Disasm.Decompile.CFG
  ( BlockOf(Block, bStart, bStmts, bTerm)
  , Cases(Cases)
  , TBlock
  , TTerm(TTEnd, TTFall, TTGoto, TTIf, TTRet, TTSwitch)
  , byTarget
  )
import           Disasm.IR.Typed
  ( Arg(Arg)
  , Conv(Own, Std)
  , Expr
  , Reads(ReadsAny, ReadsRegs)
  , Reg(Reg, regName, regW)
  , Res(Res)
  , SomeExpr(SomeExpr)
  , SomeReg(SomeReg)
  , Stmt(Call, Comment, Goto, IfGoto, Intrinsic, Ret, Set, Store, Switch, Todo)
  , SW(SW1)
  )
import           Disasm.IR.Typed.Simplify (Sized(Sized), SomeSW(SomeSW), at, some, toU, wB, wU)

regU :: Reg w -> U.Reg
regU r = U.MkReg (regName r) (wU (regW r))

regB :: U.Reg -> SomeReg
regB (U.MkReg n v) = case wB v of SomeSW w -> SomeReg (Reg n w)

-- | An expression at its own width. (Every expression the Agda gives has
-- one: the widths of what it is made of agree, as Anamorph.IR.Typing says.)
exprB :: U.Expr -> SomeExpr
exprB u = case some u of
  Just (Sized _ e) -> SomeExpr e
  Nothing          -> error ("Bridge: an expression of no width, " ++ show (U.widthOf u))

-- | An expression at a given width.
exprAt :: SW w -> U.Expr -> Expr w
exprAt w u = case at w u of
  Just e  -> e
  Nothing -> error ("Bridge: an expression of another width, " ++ show (U.widthOf u))

argU :: Arg -> U.Arg
argU (Arg r e) = U.MkArg (regU r) (toU e)

argB :: U.Arg -> Arg
argB (U.MkArg r e) = case wB (U.regW r) of SomeSW w -> Arg (Reg (U.regName r) w) (exprAt w e)

resU :: Res -> U.Res
resU (Res r v) = U.MkRes (regU r) (regU v)

resB :: U.Res -> Res
resB (U.MkRes r v)
  | U.regW r == U.regW v = case wB (U.regW r) of SomeSW w -> Res (Reg (U.regName r) w) (Reg (U.regName v) w)
  | otherwise            = error "Bridge: a result of another width than its variable"

someRegU :: SomeReg -> U.Reg
someRegU (SomeReg r) = regU r

convU :: Conv -> U.Conv
convU c = case c of
  Std ks -> U.Std (map someRegU ks)
  Own ks -> U.Own (map someRegU ks)

convB :: U.Conv -> Conv
convB c = case c of
  U.Std ks -> Std (map regB ks)
  U.Own ks -> Own (map regB ks)

readsU :: Reads -> U.Reads
readsU r = case r of
  ReadsRegs rs -> U.ReadsRegs (map someRegU rs)
  ReadsAny     -> U.ReadsAny

readsB :: U.Reads -> Reads
readsB r = case r of
  U.ReadsRegs rs -> ReadsRegs (map regB rs)
  U.ReadsAny     -> ReadsAny

stmtU :: Stmt -> U.Stmt
stmtU s = case s of
  Set r e        -> U.Assign (regU r) (toU e)
  Store a e      -> U.Store (toU a) (toU e)
  Ret            -> U.Ret
  Call t c as rs -> U.Call (toU t) (convU c) (map argU as) (map resU rs)
  Goto g         -> U.Goto (toInteger g)
  IfGoto c g     -> U.IfGoto (toU c) (toInteger g)
  Switch e ts    -> U.Switch (toU e) (map toInteger ts)
  Intrinsic t    -> U.Intrinsic t
  Comment t      -> U.Comment t
  Todo t r       -> U.Todo t (readsU r)

stmtB :: U.Stmt -> Stmt
stmtB s = case s of
  U.Assign r e -> case wB (U.regW r) of SomeSW w -> Set (Reg (U.regName r) w) (exprAt w e)
  U.Store a e -> case (exprB a, exprB e) of (SomeExpr a', SomeExpr e') -> Store a' e'
  U.Ret -> Ret
  U.Call t c as rs -> case exprB t of SomeExpr t' -> Call t' (convB c) (map argB as) (map resB rs)
  U.Goto g -> Goto (fromInteger g)
  U.IfGoto c g -> IfGoto (exprAt SW1 c) (fromInteger g)
  U.Switch e ts -> case exprB e of SomeExpr e' -> Switch e' (map fromInteger ts)
  U.Intrinsic t -> Intrinsic t
  U.Comment t -> Comment t
  U.Todo t r -> Todo t (readsB r)

termU :: TTerm -> U.Term
termU t = case t of
  TTRet as      -> U.TRet (map argU as)
  TTFall n      -> U.TFall (toInteger n)
  TTGoto g      -> U.TGoto (toInteger g)
  TTIf c g n    -> U.TIf (toU c) (toInteger g) (toInteger n)
  TTSwitch e cs -> U.TSwitch (toU e) (casesU cs)
  TTEnd         -> U.TEnd

blockU :: TBlock -> U.Block
blockU b = U.MkBlock (toInteger (bStart b)) (map stmtU (bStmts b)) (termU (bTerm b))

-- | The blocks a pass gave, by the blocks it was given (in the same order):
-- each block's statements, its address and terminator as they were (no
-- pass here changes them).
blocksBack :: [TBlock] -> [U.Block] -> [TBlock]
blocksBack = zipWith (\b u -> Block (bStart b) (map stmtB (U.bStmts u)) (bTerm b))

-- | A switch's cases, both ways. Back, the arms of one target are made one
-- again (CFG.hs's byTarget), as the printer lists them: where each value
-- goes is kept, as no value is listed twice.
casesU :: Cases -> U.Cases
casesU (Cases arms other) = U.MkCases [ (ks, toInteger t) | (ks, t) <- arms ] (toInteger <$> other)

casesB :: U.Cases -> Cases
casesB (U.MkCases arms other) = byTarget [ (ks, fromInteger t) | (ks, t) <- arms ] (fromInteger <$> other)

-- | A terminator a pass gave.
termBack :: TTerm -> U.Term -> TTerm
termBack _ u = case u of
  U.TRet as     -> TTRet (map argB as)
  U.TFall n     -> TTFall (fromInteger n)
  U.TGoto g     -> TTGoto (fromInteger g)
  U.TIf c g n   -> TTIf (exprAt SW1 c) (fromInteger g) (fromInteger n)
  U.TSwitch e cs -> case exprB e of SomeExpr e' -> TTSwitch e' (casesB cs)
  U.TEnd        -> TTEnd

-- | A block a pass gave, of itself: no pass here keeps anything of the
-- typed blocks but what the untyped one says ('termBack' reads only it).
blockB :: U.Block -> TBlock
blockB u = Block (fromInteger (U.bStart u)) (map stmtB (U.bStmts u)) (termBack TTEnd (U.bTerm u))

-- | The blocks a pass gave, by the blocks it was given (in the same order):
-- their statements and terminators as it gave them.
blocksFrom :: [TBlock] -> [U.Block] -> [TBlock]
blocksFrom = zipWith (\b u -> Block (bStart b) (map stmtB (U.bStmts u)) (termBack (bTerm b) (U.bTerm u)))

-- | The blocks a pass on the control flow gave
-- (formal/Anamorph/Flow/Control.agda), by the blocks it was given: each by
-- its start (such a pass drops blocks), its statements as they were (no
-- such pass changes them), its end as the pass gave it.
controlBack :: [TBlock] -> [U.Block] -> [TBlock]
controlBack bs us = [ b { bTerm = termBack (bTerm b) (U.bTerm u) } | u <- us, Just b <- [M.lookup (fromInteger (U.bStart u)) byA] ]
  where
    byA = M.fromList [ (bStart b, b) | b <- bs ]
