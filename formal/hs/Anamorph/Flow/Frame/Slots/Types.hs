module Anamorph.Flow.Frame.Slots.Types where

import           Anamorph.IR.Expr (Expr, Reg(MkReg), W)
import           Anamorph.IR.Stmt (Block, Conv)

data Region = MkRegion{rgOff :: Integer, rgW :: W,
                       rgName :: String}

rgVar :: Region -> Reg
rgVar g = MkReg (rgName g) (rgW g)

type StkOf = Expr -> Conv -> Integer -> [(Integer, Reg)]

data FrameIO = MkFrameIO{fiStk :: StkOf, fiGot :: StkOf,
                         fiLeaves :: [(Integer, Reg)], fiDead :: [(Integer, [String])],
                         fiOwn :: [(Integer, W)]}

type ProgFn = (Integer, ([Block], Maybe ([Region], FrameIO)))

