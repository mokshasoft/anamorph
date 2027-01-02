{-# OPTIONS_GHC -Wno-unused-matches #-}

module Anamorph.Flow.Frame.Pass where

import           Anamorph.Flow.Frame.MemDse (memDseB)
import           Anamorph.Flow.Frame.Rets (retsAnn)
import qualified Anamorph.Flow.Frame.Slots as AS (slotsRewrite)
import           Anamorph.Flow.Frame.Slots.Types (FrameIO, Region)
import           Anamorph.Flow.Frame.Sp (SpAt, SpCfg, spRewrite)
import           Anamorph.Flow.Live (dse)
import           Anamorph.Flow.Pipeline (kept)
import           Anamorph.Flow.Target (LiveCfg(lcOverlaps))
import           Anamorph.IR.Expr (Reg(regName))
import           Anamorph.IR.Stmt (Block)
import           Anamorph.Prim.Containers (AddrMap)

framePre ::
         Integer ->
           Bool ->
             LiveCfg ->
               LiveCfg ->
                 SpCfg ->
                   Integer -> AddrMap SpAt -> [Reg] -> [Block] -> Maybe [Block]
framePre u dn cfgA cfgD sc entry offs rs bs
  = fmap (kept True cfgD (map (\ r -> regName r) rs) (dse cfgD))
      (spRewrite cfgA sc entry offs (retsAnn cfgA rs bs))

frameSlots ::
           Integer ->
             Bool ->
               (String -> [String]) ->
                 LiveCfg ->
                   SpCfg ->
                     [String] -> Maybe ([Region], FrameIO) -> [Block] -> [Block]
frameSlots u dn ov cfgS sc rets fr b2
  = maybe b2
      (\ gso ->
         maybe b2
           (\ b3 ->
              kept True cfgS rets (dse cfgS)
                (kept True cfgS rets (dse cfgS) (memDseB ov b3)))
           (AS.slotsRewrite u dn sc (fst gso) (snd gso) b2))
      fr

framePassA ::
           Integer ->
             Bool ->
               LiveCfg ->
                 LiveCfg ->
                   LiveCfg ->
                     SpCfg ->
                       Integer ->
                         AddrMap SpAt ->
                           [Reg] -> Maybe ([Region], FrameIO) -> [Block] -> [Block]
framePassA u dn cfgA cfgD cfgS sc entry offs rs fr bs
  = maybe (retsAnn cfgA rs bs)
      (frameSlots u dn (lcOverlaps cfgA) cfgS sc
         (map (\ r -> regName r) rs)
         fr)
      (framePre u dn cfgA cfgD sc entry offs rs bs)

