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

midFrom :: MidCfg -> [Block] -> [[Block]]
midFrom m bsR
  = [bsR, separate (mcSep m) bsR,
     kept (mcRowsOkF m) (mcLiveF m (separate (mcSep m) bsR)) (mcRets m)
       (dse (mcLiveF m (separate (mcSep m) bsR)))
       (separate (mcSep m) bsR),
     kept (mcRowsOkF m) (mcLiveF m (separate (mcSep m) bsR)) (mcRets m)
       (foldTemps (mcFold m (separate (mcSep m) bsR)))
       (kept (mcRowsOkF m) (mcLiveF m (separate (mcSep m) bsR)) (mcRets m)
          (dse (mcLiveF m (separate (mcSep m) bsR)))
          (separate (mcSep m) bsR)),
     constBranches (mcEntry m)
       (kept (mcRowsOkF m) (mcLiveF m (separate (mcSep m) bsR)) (mcRets m)
          (foldTemps (mcFold m (separate (mcSep m) bsR)))
          (kept (mcRowsOkF m) (mcLiveF m (separate (mcSep m) bsR)) (mcRets m)
             (dse (mcLiveF m (separate (mcSep m) bsR)))
             (separate (mcSep m) bsR))),
     threadJumps (mcEntry m)
       (constBranches (mcEntry m)
          (kept (mcRowsOkF m) (mcLiveF m (separate (mcSep m) bsR)) (mcRets m)
             (foldTemps (mcFold m (separate (mcSep m) bsR)))
             (kept (mcRowsOkF m) (mcLiveF m (separate (mcSep m) bsR)) (mcRets m)
                (dse (mcLiveF m (separate (mcSep m) bsR)))
                (separate (mcSep m) bsR)))),
     foldConds (mcEntry m)
       (threadJumps (mcEntry m)
          (constBranches (mcEntry m)
             (kept (mcRowsOkF m) (mcLiveF m (separate (mcSep m) bsR)) (mcRets m)
                (foldTemps (mcFold m (separate (mcSep m) bsR)))
                (kept (mcRowsOkF m) (mcLiveF m (separate (mcSep m) bsR)) (mcRets m)
                   (dse (mcLiveF m (separate (mcSep m) bsR)))
                   (separate (mcSep m) bsR)))))]

midVersions :: MidCfg -> [Block] -> [[Block]]
midVersions m bs2
  = midFrom m
      (kept (mcRowsOkR m) (mcLiveR m) (mcRets m) (dse (mcLiveR m)) bs2)

