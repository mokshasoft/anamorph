module Anamorph.Flow.Frame.Rets where

import           Anamorph.Flow.FixCall (sameReg)
import           Anamorph.Flow.Live (LiveCfg(lcOverlaps, lcRegAt))
import           Anamorph.IR.Expr (Expr(RegE), Reg(regName))
import           Anamorph.IR.Stmt
  ( Arg(MkArg, argReg)
  , Block(MkBlock, bStart, bStmts, bTerm)
  , Term(TEnd, TFall, TGoto, TIf, TRet, TSwitch)
  )

selfArg :: Reg -> Arg
selfArg r = MkArg r (RegE r)

retTerm :: [Reg] -> Term -> Term
retTerm rs (TRet xs) = TRet (map selfArg rs ++ xs)
retTerm _ (TFall n) = TFall n
retTerm _ (TGoto g) = TGoto g
retTerm _ (TIf c g n) = TIf c g n
retTerm _ (TSwitch e cs) = TSwitch e cs
retTerm _ TEnd = TEnd

retBlock :: [Reg] -> Block -> Block
retBlock rs b
  = MkBlock (bStart b) (bStmts b) (retTerm rs (bTerm b))

ownReg :: LiveCfg -> Reg -> Bool
ownReg cfg r = maybe False (sameReg r) (lcRegAt cfg (regName r))

apartFrom :: LiveCfg -> [Reg] -> Reg -> Bool
apartFrom cfg rs g
  = all (\ r -> not (elem (regName r) (lcOverlaps cfg (regName g))))
      rs

termApart :: LiveCfg -> [Reg] -> Term -> Bool
termApart cfg rs (TRet xs)
  = all (apartFrom cfg rs) (map (\ r -> argReg r) xs)
termApart _ _ (TFall _) = True
termApart _ _ (TGoto _) = True
termApart _ _ (TIf _ _ _) = True
termApart _ _ (TSwitch _ _) = True
termApart _ _ TEnd = True

annOk :: LiveCfg -> [Reg] -> [Block] -> Bool
annOk cfg rs bs
  = all (ownReg cfg) rs && all (\ b -> termApart cfg rs (bTerm b)) bs

annWith :: Bool -> [Reg] -> [Block] -> [Block]
annWith True rs bs = map (retBlock rs) bs
annWith False _ bs = bs

retsAnn :: LiveCfg -> [Reg] -> [Block] -> [Block]
retsAnn cfg rs bs = annWith (annOk cfg rs bs) rs bs

