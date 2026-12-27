{-# OPTIONS_GHC -Wno-unused-matches #-}

module Anamorph.Flow.Frame.Pass where

import qualified Anamorph.Flow.Frame.Slots (slotsRewrite)
import           Anamorph.Flow.Frame.Slots.Types (FrameIO, Region)
import           Anamorph.Flow.Frame.Sp (SpAt, SpCfg, spRewrite)
import           Anamorph.Flow.Live (LiveCfg, dse)
import           Anamorph.Flow.Pipeline (kept)
import           Anamorph.IR.Expr (Expr(RegE), Reg(regName))
import           Anamorph.IR.Stmt (Arg(MkArg), Block(MkBlock, bStart, bStmts, bTerm), Term(TRet))
import           Anamorph.Prim.Containers (AddrMap)

retTerm :: Integer -> Bool -> [Reg] -> Term -> Term
retTerm u dn rs (TRet xs)
  = TRet (map (\ r -> MkArg r (RegE r)) rs ++ xs)
retTerm u dn _ t = t

retsAnn :: Integer -> Bool -> [Reg] -> [Block] -> [Block]
retsAnn u dn rs bs
  = map
      (\ b -> MkBlock (bStart b) (bStmts b) (retTerm u dn rs (bTerm b)))
      bs

framePre ::
         Integer ->
           Bool ->
             LiveCfg ->
               LiveCfg ->
                 SpCfg ->
                   Integer -> AddrMap SpAt -> [Reg] -> [Block] -> Maybe [Block]
framePre u dn cfgA cfgD sc entry offs rs bs
  = fmap (kept True cfgD (map (\ r -> regName r) rs) (dse cfgD))
      (spRewrite cfgA sc entry offs (retsAnn u dn rs bs))

frameSlots ::
           Integer ->
             Bool ->
               LiveCfg ->
                 SpCfg ->
                   [String] -> Maybe ([Region], FrameIO) -> [Block] -> [Block]
frameSlots u dn cfgS sc rets fr b2
  = maybe b2
      (\ gso ->
         maybe b2
           (\ b3 ->
              kept True cfgS rets (dse cfgS) (kept True cfgS rets (dse cfgS) b3))
           (Anamorph.Flow.Frame.Slots.slotsRewrite u dn sc (fst gso) (snd gso)
              b2))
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
  = maybe (retsAnn u dn rs bs)
      (frameSlots u dn cfgS sc (map (\ r -> regName r) rs) fr)
      (framePre u dn cfgA cfgD sc entry offs rs bs)

