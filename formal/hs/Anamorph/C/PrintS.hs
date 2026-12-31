module Anamorph.C.PrintS where

import           Anamorph.C.PrintE (P(pe), PCfg(pib), exactP, prE, prP, wB, wBits)
import           Anamorph.C.Stmt (CS(SSet, SSetP, SSetter, SStore))
import           Anamorph.C.Syntax
  ( CE(EBin, ECast, EGlob, EIx, ELit, ELoad, EPAt, EPIx, EPVar, ESel, EUn, EUnk, EVar)
  )
import           Anamorph.IR.Expr (Expr(MemE), W)

setVal :: Integer -> Integer -> Integer -> P -> Maybe CE
setVal ib vw w p
  = if (==) w vw then Just (pe p) else
      if (<) w vw then Just (pe (exactP ib w p)) else Nothing

prSet :: PCfg -> Integer -> String -> Expr -> Maybe CS
prSet c vw r e
  = do p <- prE c e
       ce <- setVal (pib c) vw (wB e) p
       Just (SSet r ce)

prSetP :: PCfg -> String -> Expr -> Maybe CS
prSetP c r e
  = do p <- prP c r e
       Just (SSetP r p)

prSetter :: PCfg -> Integer -> String -> String -> Expr -> Maybe CS
prSetter c vw r f e
  = do p <- prE c e
       ce <- setVal (pib c) vw (wB e) p
       Just (SSetter r f ce)

isPlace :: CE -> Bool
isPlace (ELoad _ _) = True
isPlace (EGlob _ _) = True
isPlace (EPAt _ _ _ _ _) = True
isPlace (EIx _ _ _ _ _ _ _) = True
isPlace (EPIx _ _ _ _ _) = True
isPlace (ELit _ _) = False
isPlace (EVar _ _) = False
isPlace (EPVar _ _) = False
isPlace (EUnk _ _) = False
isPlace (ECast _ _) = False
isPlace (EBin _ _ _) = False
isPlace (EUn _ _) = False
isPlace (ESel _ _ _) = False

prStore :: PCfg -> W -> Expr -> Expr -> Maybe CS
prStore c w a e
  = do pl <- prE c (MemE w a)
       if isPlace (pe pl) then
         do p <- prE c e
            ce <- setVal (pib c) (wBits w) (wB e) p
            Just (SStore (pe pl) ce)
         else Nothing

