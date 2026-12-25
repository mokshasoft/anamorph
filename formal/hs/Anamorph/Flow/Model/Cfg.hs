module Anamorph.Flow.Model.Cfg where

import           Anamorph.Flow.FixCall (Sigs)
import           Anamorph.Flow.Live (LiveCfg(MkLiveCfg))
import           Anamorph.Flow.Model
  ( Rows
  , clobbersOf
  , convKeeps
  , convOwn
  , overlapsOf
  , partsOf
  , splitOf
  )
import           Anamorph.IR.EvalI (MachineI)
import           Anamorph.IR.Expr (Expr, Reg(regName))
import           Anamorph.IR.Stmt (Arg)
import           Anamorph.Prim.Containers (NameSet)

data ModelCfg = MkModelCfg{mdRows :: Rows, mdMach :: Rows,
                           mdRegAt :: String -> Maybe Reg, mdIO :: String -> Bool,
                           mdIoRead :: Expr -> Bool, mdKept :: [String], mdSave :: [String],
                           mdRegs :: [String], mdMachine :: MachineI}

data FnCfg = MkFnCfg{fnAll :: NameSet, fnAtRet :: [Arg] -> NameSet,
                     fnCallRd :: Expr -> NameSet, fnSigs :: Sigs,
                     fnResults :: Expr -> NameSet -> [Reg]}

pickR :: Bool -> Reg -> Maybe Reg
pickR True q = Just q
pickR False _ = Nothing

machRes :: Reg -> Maybe Reg -> Maybe Reg
machRes _ Nothing = Nothing
machRes r (Just q) = pickR ((Prelude.==) (regName q) (regName r)) q

consM :: Maybe Reg -> [Reg] -> [Reg]
consM Nothing ys = ys
consM (Just q) ys = q : ys

machResults :: (String -> Maybe Reg) -> [Reg] -> [Reg]
machResults _ [] = []
machResults at (r : rs)
  = consM (machRes r (at (regName r))) (machResults at rs)

liveCfgOf :: ModelCfg -> FnCfg -> LiveCfg
liveCfgOf m p
  = MkLiveCfg (overlapsOf (mdRows m)) (partsOf (mdRows m))
      (splitOf (mdRows m) (mdRegAt m))
      (map (\ r -> fst r) (mdRows m))
      (mdRegAt m)
      (mdIO m)
      (mdIoRead m)
      (\ _ _ -> True)
      (\ c ->
         clobbersOf (mdMach m) (mdKept m) (mdSave m) (mdRegs m) (convOwn c)
           (convKeeps c))
      (fnAll p)
      (fnAtRet p)
      (fnCallRd p)
      (fnSigs p)
      (\ t live -> machResults (mdRegAt m) (fnResults p t live))
      (mdMachine m)

