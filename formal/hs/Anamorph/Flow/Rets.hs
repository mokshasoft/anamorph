module Anamorph.Flow.Rets where

import           Anamorph.Flow.Target (LiveCfg(lcParts))
import           Anamorph.IR.Expr (Reg(regName))
import           Anamorph.IR.Stmt
  ( Arg(argReg)
  , Block(bTerm)
  , Term(TEnd, TFall, TGoto, TIf, TRet, TSwitch)
  )

coversRet :: LiveCfg -> [Reg] -> String -> Bool
coversRet _ [] _ = False
coversRet cfg (r : rs) n
  = elem n (lcParts cfg (regName r)) || coversRet cfg rs n

termRets :: LiveCfg -> [String] -> Term -> Bool
termRets cfg rs (TRet xs)
  = all (coversRet cfg (map (\ r -> argReg r) xs)) rs
termRets _ _ (TFall _) = True
termRets _ _ (TGoto _) = True
termRets _ _ (TIf _ _ _) = True
termRets _ _ (TSwitch _ _) = True
termRets _ _ TEnd = True

retsKept :: LiveCfg -> [String] -> [Block] -> Bool
retsKept cfg rs bs = all (\ b -> termRets cfg rs (bTerm b)) bs

