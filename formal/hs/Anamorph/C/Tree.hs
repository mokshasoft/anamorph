module Anamorph.C.Tree where

import           Anamorph.IR.Expr (Expr)
import           Anamorph.IR.Stmt (Arg, Cases, Stmt)

data Cond = Test Expr
          | After Stmt Cond
          | Both Cond Cond
          | OneOf Cond Cond

data LoopKind = DoWhile Cond
              | Forever
              | While Cond
              | For Stmt Cond Stmt

data Label = Is Integer
           | Default

data CTree = CStmt Stmt
           | CIf Cond [CTree] [CTree]
           | CLoop LoopKind [CTree]
           | CGoto Integer
           | CIfGoto Cond Integer
           | CBreak
           | CIfBreak Cond
           | CContinue
           | CLabel Integer
           | CRet [Arg]
           | CSwitch Expr Cases
           | CRetOf Stmt [Arg]
           | CSwitchS Expr [([Label], [CTree])]

