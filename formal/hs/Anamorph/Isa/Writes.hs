module Anamorph.Isa.Writes where

import           Anamorph.Flow.Prop (hasMem)
import           Anamorph.IR.Expr (Expr(RegE), Reg(regName), W, widthOf)
import           Anamorph.IR.Stmt (Stmt(Assign, Store), namesE)
import           Numeric.Natural (Natural)

data Write = ToReg Reg Expr
           | ToMem Expr Expr

stmtOf :: Write -> Stmt
stmtOf (ToReg r e) = Assign r e
stmtOf (ToMem a e) = Store a e

clobbers :: (String -> [String]) -> Write -> Expr -> Bool
clobbers ov (ToReg r _) e
  = any (\ n -> elem n (ov (regName r))) (namesE e)
clobbers _ (ToMem _ _) e = hasMem e

saveE ::
      (String -> [String]) ->
        (Natural -> W -> Reg) -> Write -> Natural -> Expr -> [Stmt]
saveE ov tmp w k e
  = if clobbers ov w e then [Assign (tmp k (widthOf e)) e] else []

readE ::
      (String -> [String]) ->
        (Natural -> W -> Reg) -> Write -> Natural -> Expr -> Expr
readE ov tmp w k e
  = if clobbers ov w e then RegE (tmp k (widthOf e)) else e

nextE ::
      (String -> [String]) ->
        (Natural -> W -> Reg) -> Write -> Natural -> Expr -> Natural
nextE ov _ w k e = if clobbers ov w e then 1 + k else k

saves ::
      (String -> [String]) ->
        (Natural -> W -> Reg) -> Write -> Natural -> [Write] -> [Stmt]
saves _ _ _ _ [] = []
saves ov tmp w k (ToReg _ e : ws)
  = saveE ov tmp w k e ++ saves ov tmp w (nextE ov tmp w k e) ws
saves ov tmp w k (ToMem a e : ws)
  = saveE ov tmp w k a ++
      saveE ov tmp w (nextE ov tmp w k a) e ++
        saves ov tmp w (nextE ov tmp w (nextE ov tmp w k a) e) ws

rest ::
     (String -> [String]) ->
       (Natural -> W -> Reg) -> Write -> Natural -> [Write] -> [Write]
rest _ _ _ _ [] = []
rest ov tmp w k (ToReg r e : ws)
  = ToReg r (readE ov tmp w k e) :
      rest ov tmp w (nextE ov tmp w k e) ws
rest ov tmp w k (ToMem a e : ws)
  = ToMem (readE ov tmp w k a)
      (readE ov tmp w (nextE ov tmp w k a) e)
      : rest ov tmp w (nextE ov tmp w (nextE ov tmp w k a) e) ws

next ::
     (String -> [String]) ->
       (Natural -> W -> Reg) -> Write -> Natural -> [Write] -> Natural
next _ _ _ k [] = k
next ov tmp w k (ToReg _ e : ws)
  = next ov tmp w (nextE ov tmp w k e) ws
next ov tmp w k (ToMem a e : ws)
  = next ov tmp w (nextE ov tmp w (nextE ov tmp w k a) e) ws

inTurn ::
       (String -> [String]) ->
         (Natural -> W -> Reg) -> [Write] -> Natural -> [Write] -> [Stmt]
inTurn _ _ [] _ _ = []
inTurn _ _ (_ : _) _ [] = []
inTurn ov tmp (_ : sh) k (w : ws)
  = saves ov tmp w k ws ++
      (stmtOf w :
         inTurn ov tmp sh (next ov tmp w k ws) (rest ov tmp w k ws))

together ::
         (String -> [String]) -> (Natural -> W -> Reg) -> [Write] -> [Stmt]
together ov tmp ws = inTurn ov tmp ws 0 ws

