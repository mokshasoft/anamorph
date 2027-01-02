module Anamorph.Flow.Pipeline where

import           Anamorph.Flow.Bits.Live (trimBits)
import           Anamorph.Flow.Bound (boundStep)
import           Anamorph.Flow.Cases (casesStep)
import           Anamorph.Flow.Control (constBranches, foldConds, pruneUnreachable, threadJumps)
import           Anamorph.Flow.Fold (FoldCfg, foldTemps)
import           Anamorph.Flow.Live (dse)
import           Anamorph.Flow.Rets (retsKept)
import           Anamorph.Flow.Sep (SepCfg, separate)
import           Anamorph.Flow.Target (LiveCfg)
import           Anamorph.Flow.Webs (WebCfg, webs)
import           Anamorph.IR.Expr (Expr)
import           Anamorph.IR.Stmt (Block(bStart, bTerm), Cases, caseTargets, succsOf)
import           Anamorph.Prim.Containers (AddrMap)

choose :: Bool -> ([Block] -> [Block]) -> [Block] -> [Block]
choose True pass bs = pass bs
choose False _ bs = bs

kept ::
     Bool ->
       LiveCfg -> [String] -> ([Block] -> [Block]) -> [Block] -> [Block]
kept rowsOk cfg rets pass bs
  = choose (rowsOk && retsKept cfg rets bs) pass bs

data MidCfg = MkMidCfg{mcRowsOkR :: Bool, mcRowsOkF :: Bool,
                       mcLiveR :: LiveCfg, mcSep :: SepCfg, mcLiveF :: [Block] -> LiveCfg,
                       mcFold :: [Block] -> FoldCfg}

data Passes = MkPasses{psDse :: LiveCfg -> [Block] -> [Block],
                       psSep :: SepCfg -> [Block] -> [Block],
                       psFold :: FoldCfg -> [Block] -> [Block],
                       psConst :: Integer -> [Block] -> [Block],
                       psThread :: Integer -> [Block] -> [Block],
                       psConds :: Integer -> [Block] -> [Block],
                       psCases ::
                       LiveCfg -> [Block] -> Integer -> Expr -> Cases -> Maybe [Block],
                       psPrune :: Integer -> [Block] -> [Block],
                       psWebs :: WebCfg -> [Block] -> Maybe [Block],
                       psBound ::
                       LiveCfg -> Integer -> AddrMap [Integer] -> [Block] -> [Block],
                       psTrim :: LiveCfg -> [Block] -> [Block]}

realPasses :: Passes
realPasses
  = MkPasses dse separate foldTemps constBranches threadJumps
      foldConds
      casesStep
      pruneUnreachable
      webs
      boundStep
      trimBits

fromD4 :: Passes -> Integer -> [Block] -> [[Block]]
fromD4 ps entry bsD4 = [bsD4, psConds ps entry bsD4]

fromD3 :: Passes -> Integer -> [Block] -> [[Block]]
fromD3 ps entry bsD3
  = bsD3 : fromD4 ps entry (psThread ps entry bsD3)

fromD2 :: Passes -> Integer -> [Block] -> [[Block]]
fromD2 ps entry bsD2
  = bsD2 : fromD3 ps entry (psConst ps entry bsD2)

fromD1 ::
       Passes ->
         MidCfg ->
           [String] -> Integer -> [Block] -> LiveCfg -> [Block] -> [[Block]]
fromD1 ps m rets entry bsC lf bsD1
  = bsD1 :
      fromD2 ps entry
        (kept (mcRowsOkF m) lf rets (psFold ps (mcFold m bsC)) bsD1)

fromT ::
      Passes ->
        MidCfg ->
          [String] -> Integer -> [Block] -> LiveCfg -> [Block] -> [[Block]]
fromT ps m rets entry bsC lf bsT
  = bsT :
      fromD1 ps m rets entry bsC lf
        (kept (mcRowsOkF m) lf rets (psDse ps lf) bsT)

fromLf ::
       Passes ->
         MidCfg -> [String] -> Integer -> [Block] -> LiveCfg -> [[Block]]
fromLf ps m rets entry bsC lf
  = fromT ps m rets entry bsC lf
      (kept (mcRowsOkF m) lf rets (psTrim ps lf) bsC)

fromC ::
      Passes -> MidCfg -> [String] -> Integer -> [Block] -> [[Block]]
fromC ps m rets entry bsC
  = bsC : fromLf ps m rets entry bsC (mcLiveF m bsC)

midFromWith ::
            Passes -> MidCfg -> [String] -> Integer -> [Block] -> [[Block]]
midFromWith ps m rets entry bsR
  = bsR : fromC ps m rets entry (psSep ps (mcSep m) bsR)

midVersionsWith ::
                Passes -> MidCfg -> [String] -> Integer -> [Block] -> [[Block]]
midVersionsWith ps m rets entry bs2
  = midFromWith ps m rets entry
      (kept (mcRowsOkR m) (mcLiveR m) rets (psDse ps (mcLiveR m)) bs2)

midVersions ::
            MidCfg -> [String] -> Integer -> [Block] -> [[Block]]
midVersions = midVersionsWith realPasses

guardM :: Bool -> Maybe [Block] -> Maybe [Block]
guardM True m = m
guardM False _ = Nothing

pruneM :: Passes -> Integer -> Maybe [Block] -> Maybe [Block]
pruneM _ _ Nothing = Nothing
pruneM ps entry (Just us) = Just (psPrune ps entry us)

anyB :: (a -> Bool) -> [a] -> Bool
anyB _ [] = False
anyB p (x : xs) = p x || anyB p xs

allB :: (a -> Bool) -> [a] -> Bool
allB _ [] = True
allB p (x : xs) = p x && allB p xs

knownT :: Integer -> [Block] -> Cases -> Bool
knownT entry bs cs
  = allB
      (\ t ->
         (==) t entry || anyB (\ b -> anyB ((==) t) (succsOf (bTerm b))) bs)
      (caseTargets cs)

stepAt ::
       Passes ->
         Bool ->
           LiveCfg ->
             [String] ->
               Integer ->
                 Integer -> Maybe (Expr, Cases) -> [Block] -> Maybe [Block]
stepAt _ _ _ _ _ _ Nothing _ = Nothing
stepAt ps ok cfg rets entry a (Just (x, cs)) bs
  = guardM (ok && retsKept cfg rets bs && knownT entry bs cs)
      (pruneM ps entry (psCases ps cfg bs a x cs))

casesLoop ::
          Passes ->
            ([Block] -> l) ->
              (l -> Integer -> Maybe (Expr, Cases)) ->
                Bool ->
                  LiveCfg ->
                    [String] -> Integer -> [Integer] -> [Block] -> l -> [Block]
casesLoop _ _ _ _ _ _ _ [] bs _ = bs
casesLoop ps look pick ok cfg rets entry (a : rest) bs st
  = casesNext ps look pick ok cfg rets entry rest bs st
      (stepAt ps ok cfg rets entry a (pick st a) bs)

casesNext ::
          Passes ->
            ([Block] -> l) ->
              (l -> Integer -> Maybe (Expr, Cases)) ->
                Bool ->
                  LiveCfg ->
                    [String] ->
                      Integer -> [Integer] -> [Block] -> l -> Maybe [Block] -> [Block]
casesNext ps look pick ok cfg rets entry rest bs st Nothing
  = casesLoop ps look pick ok cfg rets entry rest bs st
casesNext ps look pick ok cfg rets entry rest _ _ (Just bs')
  = casesLoop ps look pick ok cfg rets entry rest bs' (look bs')

casesFrom ::
          Passes ->
            ([Block] -> l) ->
              (l -> Integer -> Maybe (Expr, Cases)) ->
                Bool -> LiveCfg -> [String] -> Integer -> [Block] -> [Block]
casesFrom ps look pick ok cfg rets entry bs
  = casesLoop ps look pick ok cfg rets entry
      (map (\ r -> bStart r) bs)
      bs
      (look bs)

fromD6 ::
       Passes -> Bool -> LiveCfg -> [String] -> [Block] -> [[Block]]
fromD6 ps ok lf rets bsD6
  = [bsD6, kept ok lf rets (psDse ps lf) bsD6]

tailVersionsWith ::
                 Passes ->
                   ([Block] -> l) ->
                     (l -> Integer -> Maybe (Expr, Cases)) ->
                       Bool -> LiveCfg -> [String] -> Integer -> [Block] -> [[Block]]
tailVersionsWith ps look pick ok lf rets entry bsD5
  = fromD6 ps ok lf rets
      (casesFrom ps look pick ok lf rets entry bsD5)

tailVersions ::
             ([Block] -> l) ->
               (l -> Integer -> Maybe (Expr, Cases)) ->
                 Bool -> LiveCfg -> [String] -> Integer -> [Block] -> [[Block]]
tailVersions = tailVersionsWith realPasses

websTryWith ::
            Passes ->
              Bool -> LiveCfg -> [String] -> WebCfg -> [Block] -> Maybe [Block]
websTryWith ps ok lf rets wc bs
  = guardM (ok && retsKept lf rets bs) (psWebs ps wc bs)

websTry ::
        Bool -> LiveCfg -> [String] -> WebCfg -> [Block] -> Maybe [Block]
websTry = websTryWith realPasses

orKeep :: [Block] -> Maybe [Block] -> [Block]
orKeep bs Nothing = bs
orKeep _ (Just us) = us

preWith ::
        Passes ->
          LiveCfg -> Integer -> AddrMap [Integer] -> [Block] -> [Block]
preWith ps lf entry keep bs
  = psPrune ps entry (psBound ps lf entry keep bs)

preVersion ::
           LiveCfg -> Integer -> AddrMap [Integer] -> [Block] -> [Block]
preVersion = preWith realPasses

