module Anamorph.Flow.Fold where

import           Anamorph.Flow.Control (fuelL)
import           Anamorph.Flow.Live
  ( anyLive
  , callExtra
  , dseWith
  , liveness
  , startsOf
  , succNeeds
  , validLive
  )
import           Anamorph.Flow.Prop (hasMem, lengthI, mapStmtE, mapTerm, regsOf, substWith)
import           Anamorph.Flow.Target
  ( LiveCfg(lcAll, lcAtRet, lcClobbers, lcMachine, lcOverlaps, lcParts, lcSplit)
  , byAddr
  )
import           Anamorph.Fuel (Fuel(Done, More))
import           Anamorph.IR.Equal (eqE)
import           Anamorph.IR.Expr
  ( BinOp(Add, And, Fp, Mul, Or, SDiv, SMod, SMulHi, Sub, UDiv, UMod, UMulHi, Xor)
  , Expr(Bin, Const, Logic, MemE, Not, RegE, Rel, Sel, SExt, Shift, Trunc, Un, Unk, ZExt)
  , Reg(regName, regW)
  , eqW
  , widthOf
  )
import           Anamorph.IR.Simplify (simplifyT)
import           Anamorph.IR.Stmt
  ( Block(MkBlock, bStart, bStmts, bTerm)
  , Conv(Own, Std)
  , Stmt(Assign, Call, Comment, Goto, IfGoto, Intrinsic, Ret, Store, Switch, Todo)
  , Term(TEnd, TFall, TGoto, TIf, TRet, TSwitch)
  , namesE
  , stmtExprs
  , stmtNames
  , succsOf
  , termExprs
  , termNames
  )
import           Anamorph.Prim.Containers (AddrMap, NameSet, unionsN)

data FoldCfg = MkFoldCfg{fcLive :: LiveCfg,
                         fcVirtual :: String -> Bool, fcInOrder :: Expr -> [[Expr]] -> Bool}

ovs :: FoldCfg -> String -> [String]
ovs fc n = lcOverlaps (fcLive fc) n

hitsOv :: FoldCfg -> String -> [String] -> Bool
hitsOv fc rn ns = any (\ n -> elem n (ovs fc rn)) ns

readsR :: FoldCfg -> String -> Stmt -> Bool
readsR fc rn s = hitsOv fc rn (stmtNames s)

onlyR :: FoldCfg -> String -> [String] -> Bool
onlyR fc rn ns
  = all (\ n -> not (elem n (ovs fc rn)) || (Prelude.==) n rn) ns

widthsAt :: Reg -> [Expr] -> Bool
widthsAt r xs
  = all
      (\ q ->
         not ((Prelude.==) (regName q) (regName r)) ||
           eqW (regW q) (regW r))
      (concatMap regsOf xs)

substReg :: Reg -> Expr -> Expr -> Expr
substReg r e
  = substWith
      (\ x ->
         if (Prelude.==) (regName x) (regName r) && eqW (regW x) (regW r)
           then Just e else Nothing)

loadsOf :: Expr -> [Expr]
loadsOf (Const _ _) = []
loadsOf (RegE _) = []
loadsOf (MemE _ a) = a : loadsOf a
loadsOf (Bin _ a b) = loadsOf a ++ loadsOf b
loadsOf (Shift _ a b) = loadsOf a ++ loadsOf b
loadsOf (Rel _ a b) = loadsOf a ++ loadsOf b
loadsOf (Logic _ a b) = loadsOf a ++ loadsOf b
loadsOf (Not a) = loadsOf a
loadsOf (Un _ a) = loadsOf a
loadsOf (ZExt _ a) = loadsOf a
loadsOf (SExt _ a) = loadsOf a
loadsOf (Trunc _ a) = loadsOf a
loadsOf (Sel c a b) = loadsOf c ++ loadsOf a ++ loadsOf b
loadsOf (Unk _ _) = []

sharesLoad :: Expr -> Expr -> Bool
sharesLoad e x = any (\ a -> any (eqE a) (loadsOf x)) (loadsOf e)

commOp :: BinOp -> Bool
commOp Add = True
commOp Sub = False
commOp Mul = True
commOp And = True
commOp Or = True
commOp Xor = True
commOp UDiv = False
commOp UMod = False
commOp SDiv = False
commOp SMod = False
commOp UMulHi = False
commOp SMulHi = False
commOp (Fp _) = False

swapB :: Expr -> BinOp -> Expr -> Expr -> Expr
swapB e o a b
  = if
      commOp o &&
        hasMem a &&
          not (sharesLoad e a) &&
            sharesLoad e b && eqW (widthOf a) (widthOf b)
      then Bin o b a else Bin o a b

firstRead :: Expr -> Expr -> Expr
firstRead _ (Const w k) = Const w k
firstRead _ (RegE r) = RegE r
firstRead e (MemE w a) = MemE w (firstRead e a)
firstRead e (Bin o a b) = swapB e o (firstRead e a) (firstRead e b)
firstRead e (Shift o a b) = Shift o (firstRead e a) (firstRead e b)
firstRead e (Rel o a b) = Rel o (firstRead e a) (firstRead e b)
firstRead e (Logic o a b) = Logic o (firstRead e a) (firstRead e b)
firstRead e (Not a) = Not (firstRead e a)
firstRead e (Un o a) = Un o (firstRead e a)
firstRead e (ZExt w a) = ZExt w (firstRead e a)
firstRead e (SExt w a) = SExt w (firstRead e a)
firstRead e (Trunc w a) = Trunc w (firstRead e a)
firstRead e (Sel c a b)
  = Sel (firstRead e c) (firstRead e a) (firstRead e b)
firstRead _ (Unk w t) = Unk w t

subF :: FoldCfg -> Reg -> Expr -> Expr -> Expr
subF fc r e x
  = if hasMem e then
      firstRead e (simplifyT (lcMachine (fcLive fc)) (substReg r e x))
      else simplifyT (lcMachine (fcLive fc)) (substReg r e x)

okMid :: FoldCfg -> Reg -> Expr -> Stmt -> Bool
okMid fc r e (Assign w e2)
  = not
      (any (\ n -> elem n (ovs fc (regName w))) (regName r : namesE e))
      &&
      not
        (any (\ n -> elem n (ovs fc (regName w)))
           (concatMap (ovs fc) (namesE e)))
        && not (hasMem e && hasMem e2)
okMid _ _ e (Store _ _) = not (hasMem e)
okMid _ _ _ (Comment _) = True
okMid _ _ _ Ret = False
okMid _ _ _ (Call _ _ _ _) = False
okMid _ _ _ (Goto _) = False
okMid _ _ _ (IfGoto _ _) = False
okMid _ _ _ (Switch _ _) = False
okMid _ _ _ (Intrinsic _) = False
okMid _ _ _ (Todo _ _) = False

splitBack :: FoldCfg -> String -> Reg -> String -> Bool
splitBack fc rn w n
  = not (null (lcSplit (fcLive fc) n)) &&
      all
        (\ p ->
           elem p (lcParts (fcLive fc) (regName w)) ||
             not (elem p (ovs fc rn)))
        (lcSplit (fcLive fc) n)

fullW :: FoldCfg -> String -> Reg -> Bool
fullW fc rn w
  = elem rn (lcParts (fcLive fc) (regName w)) &&
      all
        (\ n ->
           elem n (lcParts (fcLive fc) (regName w)) || splitBack fc rn w n)
        (ovs fc rn)

killsAll :: FoldCfg -> String -> Conv -> Bool
killsAll fc rn c
  = elem rn (lcClobbers (fcLive fc) c) &&
      all
        (\ n ->
           any (\ k -> elem n (lcParts (fcLive fc) k))
             (lcClobbers (fcLive fc) c))
        (ovs fc rn)

walkDead :: FoldCfg -> NameSet -> String -> [Stmt] -> Term -> Bool
walkDead fc out rn [] t
  = not (hitsOv fc rn (termNames t)) && not (anyLive out (ovs fc rn))
walkDead fc out rn (s : more) t = stepDead fc out rn s more t

stepDead ::
         FoldCfg -> NameSet -> String -> Stmt -> [Stmt] -> Term -> Bool
stepDead fc out rn (Assign w e) more t
  = if hitsOv fc rn (namesE e) then False else
      if fullW fc rn w then True else walkDead fc out rn more t
stepDead fc out rn (Call g (Std ks) args was) more t
  = if
      readsR fc rn (Call g (Std ks) args was) ||
        anyLive (callExtra (fcLive fc) g args) (ovs fc rn)
      then False else
      if killsAll fc rn (Std ks) then True else walkDead fc out rn more t
stepDead _ _ _ (Call _ (Own _) _ _) _ _ = False
stepDead _ _ _ (Todo _ _) _ _ = False
stepDead fc out rn (Store a e) more t
  = if readsR fc rn (Store a e) then False else
      walkDead fc out rn more t
stepDead fc out rn (Comment _) more t = walkDead fc out rn more t
stepDead fc out rn (Intrinsic _) more t = walkDead fc out rn more t
stepDead fc out rn Ret more t = walkDead fc out rn more t
stepDead fc out rn (Goto _) more t = walkDead fc out rn more t
stepDead fc out rn (IfGoto c g) more t
  = if readsR fc rn (IfGoto c g) then False else
      walkDead fc out rn more t
stepDead fc out rn (Switch e ts) more t
  = if readsR fc rn (Switch e ts) then False else
      walkDead fc out rn more t

deadAfter ::
          FoldCfg -> NameSet -> String -> Stmt -> [Stmt] -> Term -> Bool
deadAfter fc out rn (Assign w _) more t
  = if fullW fc rn w then True else walkDead fc out rn more t
deadAfter fc out rn (Store _ _) more t = walkDead fc out rn more t
deadAfter fc out rn (Call _ _ _ _) more t
  = walkDead fc out rn more t
deadAfter _ _ _ Ret _ _ = False
deadAfter _ _ _ (Goto _) _ _ = False
deadAfter _ _ _ (IfGoto _ _) _ _ = False
deadAfter _ _ _ (Switch _ _) _ _ = False
deadAfter _ _ _ (Intrinsic _) _ _ = False
deadAfter _ _ _ (Comment _) _ _ = False
deadAfter _ _ _ (Todo _ _) _ _ = False

readOnce :: FoldCfg -> Reg -> [String] -> Bool
readOnce fc r ns
  = (Prelude.==)
      (lengthI (filter (\ n -> elem n (ovs fc (regName r))) ns))
      1
      &&
      elem (regName r) ns &&
        elem (regName r) (ovs fc (regName r)) && onlyR fc (regName r) ns

callUse :: FoldCfg -> Reg -> Expr -> Stmt -> Bool
callUse fc r e (Call g (Std _) args _)
  = not
      (anyLive (callExtra (fcLive fc) (subF fc r e g) args)
         (ovs fc (regName r)))
callUse _ _ _ (Call _ (Own _) _ _) = False
callUse _ _ _ (Assign _ _) = True
callUse _ _ _ (Store _ _) = True
callUse _ _ _ Ret = True
callUse _ _ _ (Goto _) = True
callUse _ _ _ (IfGoto _ _) = True
callUse _ _ _ (Switch _ _) = True
callUse _ _ _ (Intrinsic _) = True
callUse _ _ _ (Comment _) = True
callUse _ _ _ (Todo _ _) = True

useOK :: FoldCfg -> Reg -> Expr -> Stmt -> Bool
useOK fc r e u
  = readOnce fc r (stmtNames u) &&
      widthsAt r (stmtExprs u) && callUse fc r e u

termOK :: FoldCfg -> Reg -> Term -> Bool
termOK fc r t
  = (Prelude.==)
      (lengthI
         (filter (\ n -> (Prelude.==) n (regName r)) (termNames t)))
      1
      &&
      not
        (any
           (\ x ->
              not ((Prelude.==) x (regName r)) && elem x (ovs fc (regName r)))
           (termNames t))
        &&
        elem (regName r) (ovs fc (regName r)) &&
          onlyR fc (regName r) (termNames t) && widthsAt r (termExprs t)

single :: Expr -> [Expr]
single x = [x]

afterFold ::
          FoldCfg ->
            NameSet ->
              Reg -> Expr -> [Stmt] -> [Stmt] -> Term -> Maybe ([Stmt], Term)
afterFold fc out r e between (u : rest) t
  = if
      useOK fc r e u &&
        deadAfter fc out (regName r) u rest t &&
          fcInOrder fc e (map single (stmtExprs (mapStmtE (subF fc r e) u)))
      then Just (between ++ (mapStmtE (subF fc r e) u : rest), t) else
      Nothing
afterFold fc out r e between [] t
  = if
      termOK fc r t &&
        not (anyLive out (ovs fc (regName r))) &&
          fcInOrder fc e (map single (termExprs (mapTerm (subF fc r e) t)))
      then Just (between, mapTerm (subF fc r e) t) else Nothing

consFst :: Stmt -> ([Stmt], [Stmt]) -> ([Stmt], [Stmt])
consFst x (xs, ys) = (x : xs, ys)

cutAt :: (Stmt -> Bool) -> [Stmt] -> ([Stmt], [Stmt])
cutAt _ [] = ([], [])
cutAt p (s : ss)
  = if p s then ([], s : ss) else consFst s (cutAt p ss)

foldCut ::
        FoldCfg ->
          NameSet ->
            Reg -> Expr -> ([Stmt], [Stmt]) -> Term -> Maybe ([Stmt], Term)
foldCut fc out r e (between, after) t
  = if all (okMid fc r e) between then
      afterFold fc out r e between after t else Nothing

tryFold ::
        FoldCfg ->
          NameSet -> Reg -> Expr -> [Stmt] -> Term -> Maybe ([Stmt], Term)
tryFold fc out r e rest t
  = foldCut fc out r e (cutAt (readsR fc (regName r)) rest) t

consS :: Stmt -> ([Stmt], Term) -> ([Stmt], Term)
consS s (ss, t) = (s : ss, t)

goF ::
    FoldCfg -> NameSet -> Fuel -> [Stmt] -> Term -> ([Stmt], Term)
goF _ _ Done ss t = (ss, t)
goF _ _ (More _) [] t = ([], t)
goF fc out (More n) (s : rest) t = goS fc out n s rest t

goS ::
    FoldCfg ->
      NameSet -> Fuel -> Stmt -> [Stmt] -> Term -> ([Stmt], Term)
goS fc out n (Assign r e) rest t
  = if fcVirtual fc (regName r) then
      consS (Assign r e) (goF fc out n rest t) else
      goTry fc out n (Assign r e) rest t (tryFold fc out r e rest t)
goS fc out n (Store a e) rest t
  = consS (Store a e) (goF fc out n rest t)
goS fc out n Ret rest t = consS Ret (goF fc out n rest t)
goS fc out n (Call g c args was) rest t
  = consS (Call g c args was) (goF fc out n rest t)
goS fc out n (Goto g) rest t = consS (Goto g) (goF fc out n rest t)
goS fc out n (IfGoto c g) rest t
  = consS (IfGoto c g) (goF fc out n rest t)
goS fc out n (Switch e ts) rest t
  = consS (Switch e ts) (goF fc out n rest t)
goS fc out n (Intrinsic x) rest t
  = consS (Intrinsic x) (goF fc out n rest t)
goS fc out n (Comment x) rest t
  = consS (Comment x) (goF fc out n rest t)
goS fc out n (Todo x rd) rest t
  = consS (Todo x rd) (goF fc out n rest t)

goTry ::
      FoldCfg ->
        NameSet ->
          Fuel ->
            Stmt -> [Stmt] -> Term -> Maybe ([Stmt], Term) -> ([Stmt], Term)
goTry fc out n s rest t Nothing = consS s (goF fc out n rest t)
goTry fc out n _ _ _ (Just (ss, t2)) = goF fc out n ss t2

outFor ::
       LiveCfg -> AddrMap Block -> AddrMap NameSet -> Term -> NameSet
outFor cfg _ _ (TRet _) = lcAtRet cfg []
outFor cfg _ _ TEnd = lcAll cfg
outFor cfg byA starts (TFall n)
  = unionsN (map (succNeeds cfg byA starts) (succsOf (TFall n)))
outFor cfg byA starts (TGoto g)
  = unionsN (map (succNeeds cfg byA starts) (succsOf (TGoto g)))
outFor cfg byA starts (TIf c g n)
  = unionsN (map (succNeeds cfg byA starts) (succsOf (TIf c g n)))
outFor cfg byA starts (TSwitch e ts)
  = unionsN (map (succNeeds cfg byA starts) (succsOf (TSwitch e ts)))

mkBlock :: Integer -> ([Stmt], Term) -> Block
mkBlock a (ss, t) = MkBlock a ss t

foldBlock ::
          FoldCfg ->
            AddrMap Block ->
              AddrMap NameSet -> AddrMap NameSet -> Block -> Block
foldBlock fc byA starts lv b
  = mkBlock (bStart b)
      (goF fc (outFor (fcLive fc) byA starts (bTerm b))
         (fuelL (bStmts (dseWith (fcLive fc) lv b)) (More Done))
         (bStmts (dseWith (fcLive fc) lv b))
         (bTerm b))

foldWith :: FoldCfg -> [Block] -> AddrMap NameSet -> [Block]
foldWith fc bs lv
  = if validLive (fcLive fc) bs lv then
      map (foldBlock fc (byAddr bs) (startsOf (fcLive fc) lv bs) lv) bs
      else bs

foldOnce :: FoldCfg -> [Block] -> [Block]
foldOnce fc bs = foldWith fc bs (liveness (fcLive fc) bs)

countS :: [Block] -> Integer
countS bs = sum (map (\ b -> lengthI (bStmts b)) bs)

foldIter :: FoldCfg -> Fuel -> [Block] -> [Block]
foldIter _ Done bs = bs
foldIter fc (More n) bs = foldNext fc n bs (foldOnce fc bs)

foldNext :: FoldCfg -> Fuel -> [Block] -> [Block] -> [Block]
foldNext fc n bs next
  = if countS next < countS bs then foldIter fc n next else next

foldTemps :: FoldCfg -> [Block] -> [Block]
foldTemps fc bs
  = foldIter fc (fuelL (concatMap (\ r -> bStmts r) bs) (More Done))
      bs

