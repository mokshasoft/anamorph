module Anamorph.C.Equal where

import           Anamorph.C.Cont (Cont(Kloop, Kseq, Kstop, Kswitch), Pos(At, Cnd))
import           Anamorph.C.Tree
  ( Cond(After, Both, OneOf, Test)
  , CTree
        ( CBreak, CContinue, CGoto, CIf, CIfBreak, CIfGoto, CLabel, CLoop, CRet, CRetOf, CStmt,
          CSwitch, CSwitchS )
  , Label(Default, Is)
  , LoopKind(DoWhile, For, Forever, While)
  )
import           Anamorph.IR.Equal (eqE)
import           Anamorph.IR.Expr (Reg(MkReg), eqW)
import           Anamorph.IR.Stmt
  ( Arg(MkArg)
  , Cases(MkCases)
  , Conv(Own, Std)
  , Reads(ReadsAny, ReadsRegs)
  , Res(MkRes)
  , Stmt(Assign, Call, Comment, Goto, IfGoto, Intrinsic, Ret, Store, Switch, Todo)
  )

eqReg :: Reg -> Reg -> Bool
eqReg (MkReg n w) (MkReg m v) = (Prelude.==) n m && eqW w v

eqRegs :: [Reg] -> [Reg] -> Bool
eqRegs [] [] = True
eqRegs (r : rs) (s : ss) = eqReg r s && eqRegs rs ss
eqRegs _ _ = False

eqConv :: Conv -> Conv -> Bool
eqConv (Std rs) (Std ss) = eqRegs rs ss
eqConv (Own rs) (Own ss) = eqRegs rs ss
eqConv _ _ = False

eqReads :: Reads -> Reads -> Bool
eqReads (ReadsRegs rs) (ReadsRegs ss) = eqRegs rs ss
eqReads ReadsAny ReadsAny = True
eqReads _ _ = False

eqArg :: Arg -> Arg -> Bool
eqArg (MkArg r e) (MkArg s f) = eqReg r s && eqE e f

eqArgs :: [Arg] -> [Arg] -> Bool
eqArgs [] [] = True
eqArgs (a : us) (b : bs) = eqArg a b && eqArgs us bs
eqArgs _ _ = False

eqRes :: Res -> Res -> Bool
eqRes (MkRes r v) (MkRes s u) = eqReg r s && eqReg v u

eqRess :: [Res] -> [Res] -> Bool
eqRess [] [] = True
eqRess (a : us) (b : bs) = eqRes a b && eqRess us bs
eqRess _ _ = False

eqStmt :: Stmt -> Stmt -> Bool
eqStmt (Assign r e) (Assign s f) = eqReg r s && eqE e f
eqStmt (Store a e) (Store b f) = eqE a b && eqE e f
eqStmt Ret Ret = True
eqStmt (Call t c us rs) (Call u d bs ss)
  = eqE t u && eqConv c d && eqArgs us bs && eqRess rs ss
eqStmt (Goto a) (Goto b) = (Prelude.==) a b
eqStmt (IfGoto e a) (IfGoto f b) = eqE e f && (Prelude.==) a b
eqStmt (Switch e ts) (Switch f us) = eqE e f && (Prelude.==) ts us
eqStmt (Intrinsic x) (Intrinsic y) = (Prelude.==) x y
eqStmt (Comment x) (Comment y) = (Prelude.==) x y
eqStmt (Todo x r) (Todo y s) = (Prelude.==) x y && eqReads r s
eqStmt _ _ = False

eqCases :: Cases -> Cases -> Bool
eqCases (MkCases us o) (MkCases bs p)
  = (Prelude.==) us bs && (Prelude.==) o p

eqCond :: Cond -> Cond -> Bool
eqCond (Test e) (Test f) = eqE e f
eqCond (After s c) (After t d) = eqStmt s t && eqCond c d
eqCond (Both a b) (Both c d) = eqCond a c && eqCond b d
eqCond (OneOf a b) (OneOf c d) = eqCond a c && eqCond b d
eqCond _ _ = False

eqLoopKind :: LoopKind -> LoopKind -> Bool
eqLoopKind (DoWhile c) (DoWhile d) = eqCond c d
eqLoopKind Forever Forever = True
eqLoopKind (While c) (While d) = eqCond c d
eqLoopKind (For i c u) (For j d v)
  = eqStmt i j && eqCond c d && eqStmt u v
eqLoopKind _ _ = False

eqLabel :: Label -> Label -> Bool
eqLabel (Is v) (Is w) = (Prelude.==) v w
eqLabel Default Default = True
eqLabel _ _ = False

eqLabels :: [Label] -> [Label] -> Bool
eqLabels [] [] = True
eqLabels (a : us) (b : bs) = eqLabel a b && eqLabels us bs
eqLabels _ _ = False

eqTree :: CTree -> CTree -> Bool
eqTree (CStmt s) (CStmt t) = eqStmt s t
eqTree (CIf c a b) (CIf d x y)
  = eqCond c d && eqTrees a x && eqTrees b y
eqTree (CLoop k b) (CLoop l c) = eqLoopKind k l && eqTrees b c
eqTree (CGoto a) (CGoto b) = (Prelude.==) a b
eqTree (CIfGoto c a) (CIfGoto d b) = eqCond c d && (Prelude.==) a b
eqTree CBreak CBreak = True
eqTree (CIfBreak c) (CIfBreak d) = eqCond c d
eqTree CContinue CContinue = True
eqTree (CLabel a) (CLabel b) = (Prelude.==) a b
eqTree (CRet us) (CRet bs) = eqArgs us bs
eqTree (CSwitch e cs) (CSwitch f ds) = eqE e f && eqCases cs ds
eqTree (CRetOf s xs) (CRetOf t ys) = eqStmt s t && eqArgs xs ys
eqTree (CSwitchS e us) (CSwitchS f bs) = eqE e f && eqArms us bs
eqTree _ _ = False

eqTrees :: [CTree] -> [CTree] -> Bool
eqTrees [] [] = True
eqTrees (a : us) (b : bs) = eqTree a b && eqTrees us bs
eqTrees _ _ = False

eqArms :: [([Label], [CTree])] -> [([Label], [CTree])] -> Bool
eqArms [] [] = True
eqArms ((l, b) : us) ((m, c) : bs)
  = eqLabels l m && eqTrees b c && eqArms us bs
eqArms _ _ = False

eqCont :: Cont -> Cont -> Bool
eqCont Kstop Kstop = True
eqCont (Kseq a k) (Kseq b l) = eqTrees a b && eqCont k l
eqCont (Kloop x a k) (Kloop y b l)
  = eqLoopKind x y && eqTrees a b && eqCont k l
eqCont (Kswitch k) (Kswitch l) = eqCont k l
eqCont _ _ = False

eqPos :: Pos -> Pos -> Bool
eqPos (At a k) (At b l) = eqTrees a b && eqCont k l
eqPos (Cnd c t f) (Cnd d u g)
  = eqCond c d && eqPos t u && eqPos f g
eqPos _ _ = False

