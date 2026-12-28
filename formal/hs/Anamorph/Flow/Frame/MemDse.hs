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

stepOver ::
         (String -> [String]) ->
           [String] -> Expr -> W -> Stmt -> [Stmt] -> Maybe Bool
stepOver ov ns a w (Assign r e) ss
  = if not (hasMem e) && not (hitsAny (ov (regName r)) ns) then
      Just False else Nothing
stepOver ov ns a w (Store a2 e2) ss
  = if not (hasMem a2) && not (hasMem e2) then
      if eqE a2 a && eqW (widthOf e2) w then Just True else
        if deadStore ov a2 e2 ss then Nothing else Just False
      else Nothing
stepOver ov ns a w Ret ss = Nothing
stepOver ov ns a w (Call _ _ _ _) ss = Nothing
stepOver ov ns a w (Goto _) ss = Nothing
stepOver ov ns a w (IfGoto _ _) ss = Nothing
stepOver ov ns a w (Switch _ _) ss = Nothing
stepOver ov ns a w (Intrinsic _) ss = Nothing
stepOver ov ns a w (Comment _) ss = Just False
stepOver ov ns a w (Todo _ _) ss = Nothing

overwritten ::
            (String -> [String]) -> [String] -> Expr -> W -> [Stmt] -> Bool
overwritten ov ns a w [] = False
overwritten ov ns a w (s : ss)
  = maybe False (\ b -> b || overwritten ov ns a w ss)
      (stepOver ov ns a w s ss)

deadStore :: (String -> [String]) -> Expr -> Expr -> [Stmt] -> Bool
deadStore ov a e ss
  = elem sp0Name (namesE a) &&
      not (hasMem a) && overwritten ov (namesE a) a (widthOf e) ss

dropOr ::
       (String -> [String]) -> Stmt -> [Stmt] -> [Stmt] -> [Stmt]
dropOr ov (Store a e) ss rest
  = if deadStore ov a e ss then rest else Store a e : rest
dropOr ov (Assign r e) ss rest = Assign r e : rest
dropOr ov Ret ss rest = Ret : rest
dropOr ov (Call t c xs rs) ss rest = Call t c xs rs : rest
dropOr ov (Goto g) ss rest = Goto g : rest
dropOr ov (IfGoto c g) ss rest = IfGoto c g : rest
dropOr ov (Switch e gs) ss rest = Switch e gs : rest
dropOr ov (Intrinsic t) ss rest = Intrinsic t : rest
dropOr ov (Comment t) ss rest = Comment t : rest
dropOr ov (Todo t r) ss rest = Todo t r : rest

memDse :: (String -> [String]) -> [Stmt] -> [Stmt]
memDse ov [] = []
memDse ov (s : ss) = dropOr ov s ss (memDse ov ss)

memBlock :: (String -> [String]) -> Block -> Block
memBlock ov b = MkBlock (bStart b) (memDse ov (bStmts b)) (bTerm b)

memDseB :: (String -> [String]) -> [Block] -> [Block]
memDseB ov bs = map (memBlock ov) bs

