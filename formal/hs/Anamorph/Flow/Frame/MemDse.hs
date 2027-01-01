{-# OPTIONS_GHC -Wno-unused-matches #-}

module Anamorph.Flow.Frame.MemDse where

import           Anamorph.Flow.Frame.Sp (sp0Name)
import           Anamorph.Flow.Prop (hasMem)
import           Anamorph.IR.Equal (eqE)
import           Anamorph.IR.Expr (Expr, Reg(regName), W, eqW, widthOf)
import           Anamorph.IR.Stmt
  ( Block(MkBlock, bStart, bStmts, bTerm)
  , Stmt(Assign, Call, Comment, Goto, IfGoto, Intrinsic, Ret, Store, Switch, Todo)
  , namesE
  )

hitsAny :: [String] -> [String] -> Bool
hitsAny ov [] = False
hitsAny ov (n : ns) = elem n ov || hitsAny ov ns

stepF ::
      (String -> [String]) ->
        [String] -> Expr -> W -> Stmt -> Bool -> Maybe Bool
stepF ov ns a w (Assign r e) f
  = if not (hasMem e) && not (hitsAny (ov (regName r)) ns) then
      Just False else Nothing
stepF ov ns a w (Store a2 e2) f
  = if not (hasMem a2) && not (hasMem e2) then
      if eqE a2 a && eqW (widthOf e2) w then Just True else
        if f then Nothing else Just False
      else Nothing
stepF ov ns a w Ret f = Nothing
stepF ov ns a w (Call _ _ _ _) f = Nothing
stepF ov ns a w (Goto _) f = Nothing
stepF ov ns a w (IfGoto _ _) f = Nothing
stepF ov ns a w (Switch _ _) f = Nothing
stepF ov ns a w (Intrinsic _) f = Nothing
stepF ov ns a w (Comment _) f = Just False
stepF ov ns a w (Todo _ _) f = Nothing

overF ::
      (String -> [String]) ->
        [String] -> Expr -> W -> [Stmt] -> [Bool] -> Bool
overF ov ns a w [] fs = False
overF ov ns a w (s : ss) [] = False
overF ov ns a w (s : ss) (f : fs)
  = maybe False (\ b -> b || overF ov ns a w ss fs)
      (stepF ov ns a w s f)

deadF :: (String -> [String]) -> Stmt -> [Stmt] -> [Bool] -> Bool
deadF ov (Store a e) ss fs
  = elem sp0Name (namesE a) &&
      not (hasMem a) && overF ov (namesE a) a (widthOf e) ss fs
deadF ov (Assign r e) ss fs = False
deadF ov Ret ss fs = False
deadF ov (Call t c xs rs) ss fs = False
deadF ov (Goto g) ss fs = False
deadF ov (IfGoto c g) ss fs = False
deadF ov (Switch e gs) ss fs = False
deadF ov (Intrinsic t) ss fs = False
deadF ov (Comment t) ss fs = False
deadF ov (Todo t r) ss fs = False

consF :: (String -> [String]) -> Stmt -> [Stmt] -> [Bool] -> [Bool]
consF ov s ss fs = deadF ov s ss fs : fs

flagsOf :: (String -> [String]) -> [Stmt] -> [Bool]
flagsOf ov [] = []
flagsOf ov (s : ss) = consF ov s ss (flagsOf ov ss)

keepF :: [Stmt] -> [Bool] -> [Stmt]
keepF [] fs = []
keepF (s : ss) [] = s : ss
keepF (s : ss) (f : fs)
  = if f then keepF ss fs else s : keepF ss fs

memFast :: (String -> [String]) -> [Stmt] -> [Stmt]
memFast ov ss = keepF ss (flagsOf ov ss)

memBlock :: (String -> [String]) -> Block -> Block
memBlock ov b
  = MkBlock (bStart b) (memFast ov (bStmts b)) (bTerm b)

memDseB :: (String -> [String]) -> [Block] -> [Block]
memDseB ov bs = map (memBlock ov) bs

