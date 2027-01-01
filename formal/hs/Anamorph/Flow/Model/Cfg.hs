module Anamorph.Flow.Model.Cfg where

import           Anamorph.Flow.FixCall (Sigs)
import           Anamorph.Flow.Fold (FoldCfg(MkFoldCfg))
import           Anamorph.Flow.Live (LiveCfg(MkLiveCfg))
import           Anamorph.Flow.Model
  ( Rows
  , clobbersOf
  , convKeeps
  , convOwn
  , overlapsOf
  , partsOf
  , rowNames
  , rowsOk
  , splitOf
  )
import           Anamorph.Flow.Pipeline (MidCfg(MkMidCfg))
import           Anamorph.Flow.Sep (SepCfg)
import           Anamorph.IR.EvalI (MachineI)
import           Anamorph.IR.Expr (Expr, Reg(regName))
import           Anamorph.IR.Stmt (Arg, Block)
import           Anamorph.Prim.Containers (NameSet, tabulate, unionN)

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

modelNames :: ModelCfg -> [String]
modelNames m = rowNames (mdRows m) ++ mdSave m ++ mdRegs m

tableNames :: ModelCfg -> [String]
tableNames m = rowNames (mdRows m) ++ mdRegs m

liveCfgOf :: ModelCfg -> FnCfg -> LiveCfg
liveCfgOf m p
  = MkLiveCfg (tabulate (tableNames m) (overlapsOf (mdRows m)))
      (tabulate (tableNames m) (partsOf (mdRows m)))
      (tabulate (tableNames m) (splitOf (mdRows m) (mdRegAt m)))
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

flatOf :: ModelCfg -> ModelCfg
flatOf m
  = MkModelCfg [] (mdMach m) (mdRegAt m) (mdIO m) (mdIoRead m)
      (mdKept m)
      (mdSave m)
      (mdRegs m)
      (mdMachine m)

progFn :: NameSet -> Sigs -> FnCfg -> FnCfg
progFn base sg p
  = MkFnCfg (unionN base (fnAll p)) (fnAtRet p) (fnCallRd p) sg
      (fnResults p)

midCfgOf ::
         ModelCfg ->
           NameSet ->
             Sigs ->
               FnCfg ->
                 SepCfg ->
                   ([Block] -> FnCfg) ->
                     (String -> Bool) -> (Expr -> [[Expr]] -> Bool) -> MidCfg
midCfgOf md base sg pR sep pF virt inOrd
  = MkMidCfg (rowsOk (mdRegAt md) (mdRows md))
      (rowsOk (mdRegAt md) [])
      (liveCfgOf md (progFn base sg pR))
      sep
      (\ bs -> liveCfgOf (flatOf md) (progFn base sg (pF bs)))
      (\ bs ->
         MkFoldCfg (liveCfgOf (flatOf md) (progFn base sg (pF bs))) virt
           inOrd)

