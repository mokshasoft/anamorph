module Anamorph.C.PrintS where

import           Anamorph.C.PrintE (P(pe), PCfg(pib), exactP, prE, wB)
import           Anamorph.C.Stmt (CS(SSet))
import           Anamorph.C.Syntax (CE)
import           Anamorph.IR.Expr (Expr)

setVal :: Integer -> Integer -> Integer -> P -> Maybe CE
setVal ib vw w p
  = if (==) w vw then Just (pe p) else
      if (<) w vw then Just (pe (exactP ib w p)) else Nothing

prSet :: PCfg -> Integer -> String -> Expr -> Maybe CS
prSet c vw r e
  = do p <- prE c e
       ce <- setVal (pib c) vw (wB e) p
       Just (SSet r ce)

