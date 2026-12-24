module Anamorph.Flow.Pipeline where

import           Anamorph.Flow.Control (constBranches, foldConds, threadJumps)
import           Anamorph.Flow.Fold (FoldCfg, foldTemps)
import           Anamorph.Flow.Live (LiveCfg, dse)
import           Anamorph.Flow.Rets (retsKept)
import           Anamorph.Flow.Sep (SepCfg, separate)
import           Anamorph.IR.Stmt (Block)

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
                       mcFold :: [Block] -> FoldCfg, mcRets :: [String],
                       mcEntry :: Integer}

data Passes = MkPasses{psDse :: LiveCfg -> [Block] -> [Block],
                       psSep :: SepCfg -> [Block] -> [Block],
                       psFold :: FoldCfg -> [Block] -> [Block],
                       psConst :: Integer -> [Block] -> [Block],
                       psThread :: Integer -> [Block] -> [Block],
                       psConds :: Integer -> [Block] -> [Block]}

realPasses :: Passes
realPasses
  = MkPasses dse separate foldTemps constBranches threadJumps
      foldConds

midFromWith :: Passes -> MidCfg -> [Block] -> [[Block]]
midFromWith ps m bsR
  = [bsR, psSep ps (mcSep m) bsR,
     kept (mcRowsOkF m) (mcLiveF m (psSep ps (mcSep m) bsR)) (mcRets m)
       (psDse ps (mcLiveF m (psSep ps (mcSep m) bsR)))
       (psSep ps (mcSep m) bsR),
     kept (mcRowsOkF m) (mcLiveF m (psSep ps (mcSep m) bsR)) (mcRets m)
       (psFold ps (mcFold m (psSep ps (mcSep m) bsR)))
       (kept (mcRowsOkF m) (mcLiveF m (psSep ps (mcSep m) bsR)) (mcRets m)
          (psDse ps (mcLiveF m (psSep ps (mcSep m) bsR)))
          (psSep ps (mcSep m) bsR)),
     psConst ps (mcEntry m)
       (kept (mcRowsOkF m) (mcLiveF m (psSep ps (mcSep m) bsR)) (mcRets m)
          (psFold ps (mcFold m (psSep ps (mcSep m) bsR)))
          (kept (mcRowsOkF m) (mcLiveF m (psSep ps (mcSep m) bsR)) (mcRets m)
             (psDse ps (mcLiveF m (psSep ps (mcSep m) bsR)))
             (psSep ps (mcSep m) bsR))),
     psThread ps (mcEntry m)
       (psConst ps (mcEntry m)
          (kept (mcRowsOkF m) (mcLiveF m (psSep ps (mcSep m) bsR)) (mcRets m)
             (psFold ps (mcFold m (psSep ps (mcSep m) bsR)))
             (kept (mcRowsOkF m) (mcLiveF m (psSep ps (mcSep m) bsR)) (mcRets m)
                (psDse ps (mcLiveF m (psSep ps (mcSep m) bsR)))
                (psSep ps (mcSep m) bsR)))),
     psConds ps (mcEntry m)
       (psThread ps (mcEntry m)
          (psConst ps (mcEntry m)
             (kept (mcRowsOkF m) (mcLiveF m (psSep ps (mcSep m) bsR)) (mcRets m)
                (psFold ps (mcFold m (psSep ps (mcSep m) bsR)))
                (kept (mcRowsOkF m) (mcLiveF m (psSep ps (mcSep m) bsR)) (mcRets m)
                   (psDse ps (mcLiveF m (psSep ps (mcSep m) bsR)))
                   (psSep ps (mcSep m) bsR)))))]

midVersionsWith :: Passes -> MidCfg -> [Block] -> [[Block]]
midVersionsWith ps m bs2
  = midFromWith ps m
      (kept (mcRowsOkR m) (mcLiveR m) (mcRets m) (psDse ps (mcLiveR m))
         bs2)

midVersions :: MidCfg -> [Block] -> [[Block]]
midVersions = midVersionsWith realPasses

