module Anamorph.Flow.Frame.Sp where

import           Anamorph.Flow.Cases (typedE)
import           Anamorph.Flow.Prop (mapStmtE, regsOf, substWith)
import           Anamorph.Flow.Target (LiveCfg(lcClobbers, lcOverlaps), byAddr)
import           Anamorph.IR.EvalI (MachineI, bitsI, mod2I, signedI)
import           Anamorph.IR.Expr
  ( BinOp(Add, And, Fp, Mul, Or, SDiv, SMod, SMulHi, Sub, UDiv, UMod, UMulHi, Xor)
  , Expr(Bin, Const, Logic, MemE, Not, RegE, Rel, Sel, SExt, Shift, Trunc, Un, Unk, ZExt)
  , Reg(MkReg, regName, regW)
  , W(W64)
  , eqW
  , ltW
  , widthOf
  )
import           Anamorph.IR.Simplify (simplifyT)
import           Anamorph.IR.Stmt
  ( Arg(MkArg, argReg, argVal)
  , Block(MkBlock, bStart, bStmts, bTerm)
  , Conv
  , Res(resReg, resVar)
  , Stmt(Assign, Call, Comment, Goto, IfGoto, Intrinsic, Ret, Store, Switch, Todo)
  , Term(TEnd, TFall, TGoto, TIf, TRet, TSwitch)
  , succsOf
  , termExprs
  )
import           Anamorph.Prim.Containers
  ( AddrMap
  , NameMap
  , deleteNM
  , emptyNM
  , fromListNM
  , insertNM
  , lookupM
  , lookupNM
  , toListNM
  )
import           Data.Maybe (fromMaybe, isJust)

type SpAt = (Integer, NameMap Integer)

data SpCfg = MkSpCfg{scMachine :: MachineI, scSp :: Reg,
                     scOver :: [String], scShared :: Bool}

sp0Name :: String
sp0Name = "sp0"

sp0Of :: SpCfg -> Reg
sp0Of sc = MkReg sp0Name (regW (scSp sc))

constOf :: Expr -> Maybe (W, Integer)
constOf (Const w k) = Just (w, k)
constOf (RegE _) = Nothing
constOf (MemE _ _) = Nothing
constOf (Bin _ _ _) = Nothing
constOf (Shift _ _ _) = Nothing
constOf (Rel _ _ _) = Nothing
constOf (Logic _ _ _) = Nothing
constOf (Not _) = Nothing
constOf (Un _ _) = Nothing
constOf (ZExt _ _) = Nothing
constOf (SExt _ _) = Nothing
constOf (Trunc _ _) = Nothing
constOf (Sel _ _ _) = Nothing
constOf (Unk _ _) = Nothing

addConst :: BinOp -> Integer -> Integer -> Maybe Integer
addConst Add c k = Just ((+) c k)
addConst Sub c k = Just ((-) c k)
addConst Mul _ _ = Nothing
addConst And _ _ = Nothing
addConst Or _ _ = Nothing
addConst Xor _ _ = Nothing
addConst UDiv _ _ = Nothing
addConst UMod _ _ = Nothing
addConst SDiv _ _ = Nothing
addConst SMod _ _ = Nothing
addConst UMulHi _ _ = Nothing
addConst SMulHi _ _ = Nothing
addConst (Fp _) _ _ = Nothing

addK ::
     BinOp -> Maybe Integer -> Maybe (W, Integer) -> Maybe Integer
addK o (Just c) (Just wk)
  = addConst o c (signedI (bitsI (fst wk)) (snd wk))
addK _ (Just _) Nothing = Nothing
addK _ Nothing _ = Nothing

isSp0 :: SpCfg -> Reg -> Bool
isSp0 sc r
  = (Prelude.==) (regName r) sp0Name && eqW (regW r) (regW (scSp sc))

slotOff :: SpCfg -> Expr -> Maybe Integer
slotOff sc (RegE r) = if isSp0 sc r then Just 0 else Nothing
slotOff sc (Bin o a b) = addK o (slotOff sc a) (constOf b)
slotOff sc (ZExt _ a) = slotOff sc a
slotOff _ (Const _ _) = Nothing
slotOff _ (MemE _ _) = Nothing
slotOff _ (Shift _ _ _) = Nothing
slotOff _ (Rel _ _ _) = Nothing
slotOff _ (Logic _ _ _) = Nothing
slotOff _ (Not _) = Nothing
slotOff _ (Un _ _) = Nothing
slotOff _ (SExt _ _) = Nothing
slotOff _ (Trunc _ _) = Nothing
slotOff _ (Sel _ _ _) = Nothing
slotOff _ (Unk _ _) = Nothing

atSp :: SpCfg -> Integer -> Expr
atSp sc k
  = simplifyT (scMachine sc)
      (Bin Add (RegE (sp0Of sc))
         (Const (regW (scSp sc)) (mod2I (bitsI (regW (scSp sc))) k)))

atWide :: SpCfg -> W -> Integer -> Expr
atWide sc v k
  = simplifyT (scMachine sc)
      (Bin Add (ZExt v (RegE (sp0Of sc))) (Const v (mod2I (bitsI v) k)))

atW :: SpCfg -> W -> Integer -> Maybe Expr
atW sc v k
  = if eqW v (regW (scSp sc)) then Just (atSp sc k) else
      if ltW (regW (scSp sc)) v then Just (atWide sc v k) else Nothing

isSpR :: SpCfg -> Reg -> Bool
isSpR sc r = (Prelude.==) (regName r) (regName (scSp sc))

held :: SpCfg -> SpAt -> Reg -> Maybe Expr
held sc st r
  = if isSpR sc r then atW sc (regW r) (fst st) else
      maybe Nothing (atW sc (regW r)) (lookupNM (regName r) (snd st))

canonAt :: SpCfg -> Expr -> Expr
canonAt sc e
  = maybe e (\ c -> fromMaybe e (atW sc (widthOf e) c))
      (slotOff sc e)

canon :: SpCfg -> Expr -> Expr
canon _ (RegE r) = RegE r
canon sc (Const w k) = canonAt sc (Const w k)
canon sc (MemE w a) = canonAt sc (MemE w a)
canon sc (Bin o a b) = canonAt sc (Bin o a b)
canon sc (Shift o a b) = canonAt sc (Shift o a b)
canon sc (Rel o a b) = canonAt sc (Rel o a b)
canon sc (Logic o a b) = canonAt sc (Logic o a b)
canon sc (Not a) = canonAt sc (Not a)
canon sc (Un o a) = canonAt sc (Un o a)
canon sc (ZExt w a) = canonAt sc (ZExt w a)
canon sc (SExt w a) = canonAt sc (SExt w a)
canon sc (Trunc w a) = canonAt sc (Trunc w a)
canon sc (Sel c a b) = canonAt sc (Sel c a b)
canon sc (Unk w t) = canonAt sc (Unk w t)

mapE :: (Expr -> Expr) -> Expr -> Expr
mapE f (Const w k) = f (Const w k)
mapE f (RegE r) = f (RegE r)
mapE f (MemE w a) = f (MemE w (mapE f a))
mapE f (Bin o a b) = f (Bin o (mapE f a) (mapE f b))
mapE f (Shift o a b) = f (Shift o (mapE f a) (mapE f b))
mapE f (Rel o a b) = f (Rel o (mapE f a) (mapE f b))
mapE f (Logic o a b) = f (Logic o (mapE f a) (mapE f b))
mapE f (Not a) = f (Not (mapE f a))
mapE f (Un o a) = f (Un o (mapE f a))
mapE f (ZExt w a) = f (ZExt w (mapE f a))
mapE f (SExt w a) = f (SExt w (mapE f a))
mapE f (Trunc w a) = f (Trunc w (mapE f a))
mapE f (Sel c a b) = f (Sel (mapE f c) (mapE f a) (mapE f b))
mapE f (Unk w t) = f (Unk w t)

spSubst :: SpCfg -> SpAt -> Expr -> Expr
spSubst sc st e
  = mapE (canon sc)
      (simplifyT (scMachine sc) (substWith (held sc st) e))

valAt :: SpCfg -> SpAt -> Expr -> Maybe Integer
valAt sc st e
  = slotOff sc (simplifyT (scMachine sc) (substWith (held sc st) e))

dropAll :: [String] -> NameMap Integer -> NameMap Integer
dropAll [] fr = fr
dropAll (n : ns) fr = deleteNM n (dropAll ns fr)

setFr ::
      String -> Maybe Integer -> NameMap Integer -> NameMap Integer
setFr _ Nothing fr = fr
setFr n (Just k) fr = insertNM n k fr

callGone :: LiveCfg -> Conv -> [Res] -> [String]
callGone cfg c rs
  = concatMap (lcOverlaps cfg)
      (lcClobbers cfg c ++ map (\ x -> regName (resVar x)) rs)

spStep :: LiveCfg -> SpCfg -> SpAt -> Stmt -> Maybe SpAt
spStep cfg sc st (Assign r e)
  = if isSpR sc r then fmap (\ o -> (o, snd st)) (valAt sc st e) else
      Just
        (fst st,
         setFr (regName r) (valAt sc st e)
           (dropAll (lcOverlaps cfg (regName r)) (snd st)))
spStep cfg _ st (Call _ c _ rs)
  = Just (fst st, dropAll (callGone cfg c rs) (snd st))
spStep _ _ st (Todo _ _) = Just (fst st, emptyNM)
spStep _ _ st (Store _ _) = Just st
spStep _ _ st Ret = Just st
spStep _ _ st (Goto _) = Just st
spStep _ _ st (IfGoto _ _) = Just st
spStep _ _ st (Switch _ _) = Just st
spStep _ _ st (Intrinsic _) = Just st
spStep _ _ st (Comment _) = Just st

atSpArg :: Integer -> Arg
atSpArg o = MkArg (MkReg "@sp" W64) (Const W64 (mod2I 64 o))

withDepth :: Integer -> Stmt -> Stmt
withDepth o (Call t c args rs) = Call t c (args ++ [atSpArg o]) rs
withDepth _ (Assign r e) = Assign r e
withDepth _ (Store a e) = Store a e
withDepth _ Ret = Ret
withDepth _ (Goto g) = Goto g
withDepth _ (IfGoto c g) = IfGoto c g
withDepth _ (Switch e ts) = Switch e ts
withDepth _ (Intrinsic t) = Intrinsic t
withDepth _ (Comment t) = Comment t
withDepth _ (Todo t rd) = Todo t rd

isSpSet :: SpCfg -> Stmt -> Bool
isSpSet sc (Assign r _) = isSpR sc r
isSpSet _ (Store _ _) = False
isSpSet _ (Call _ _ _ _) = False
isSpSet _ Ret = False
isSpSet _ (Goto _) = False
isSpSet _ (IfGoto _ _) = False
isSpSet _ (Switch _ _) = False
isSpSet _ (Intrinsic _) = False
isSpSet _ (Comment _) = False
isSpSet _ (Todo _ _) = False

consS :: Stmt -> ([Stmt], SpAt) -> ([Stmt], SpAt)
consS s p = (s : fst p, snd p)

rewriteStmts ::
             LiveCfg -> SpCfg -> SpAt -> [Stmt] -> ([Stmt], SpAt)
rewriteStmts _ _ st [] = ([], st)
rewriteStmts cfg sc st (s : ss)
  = if isSpSet sc s then
      rewriteStmts cfg sc (fromMaybe st (spStep cfg sc st s)) ss else
      consS (withDepth (fst st) (mapStmtE (spSubst sc st) s))
        (rewriteStmts cfg sc (fromMaybe st (spStep cfg sc st s)) ss)

rewriteTerm :: SpCfg -> SpAt -> Term -> Term
rewriteTerm _ _ (TRet xs) = TRet xs
rewriteTerm sc st (TIf c g n) = TIf (spSubst sc st c) g n
rewriteTerm sc st (TSwitch e cs) = TSwitch (spSubst sc st e) cs
rewriteTerm _ _ (TFall n) = TFall n
rewriteTerm _ _ (TGoto g) = TGoto g
rewriteTerm _ _ TEnd = TEnd

rewriteAt :: LiveCfg -> SpCfg -> SpAt -> Block -> Block
rewriteAt cfg sc st0 b
  = MkBlock (bStart b) (fst (rewriteStmts cfg sc st0 (bStmts b)))
      (rewriteTerm sc (snd (rewriteStmts cfg sc st0 (bStmts b)))
         (bTerm b))

rewriteBlock :: LiveCfg -> SpCfg -> AddrMap SpAt -> Block -> Block
rewriteBlock cfg sc offs b
  = maybe b (\ st0 -> rewriteAt cfg sc st0 b)
      (lookupM (bStart b) offs)

type Widths = NameMap W

plainR :: SpCfg -> Reg -> Bool
plainR sc r
  = not
      (elem (regName r) (scOver sc) || (Prelude.==) (regName r) sp0Name)

heldOk :: SpCfg -> Widths -> Reg -> Bool
heldOk sc ws r
  = if isSpR sc r then eqW (regW r) (regW (scSp sc)) else
      maybe False (eqW (regW r)) (lookupNM (regName r) ws)

regOk :: SpCfg -> Widths -> SpAt -> Reg -> Bool
regOk sc ws st r
  = maybe (plainR sc r) (\ _ -> heldOk sc ws r) (held sc st r)

exprOk :: SpCfg -> Widths -> SpAt -> Expr -> Bool
exprOk sc ws st e = typedE e && all (regOk sc ws st) (regsOf e)

plainOk :: SpCfg -> Expr -> Bool
plainOk sc e = typedE e && all (plainR sc) (regsOf e)

writeOk :: LiveCfg -> SpCfg -> Widths -> Reg -> Bool
writeOk cfg sc ws r
  = if isSpR sc r then eqW (regW r) (regW (scSp sc)) else
      not (elem (regName r) (scOver sc)) &&
        not (elem (regName (scSp sc)) (lcOverlaps cfg (regName r))) &&
          maybe False (eqW (regW r)) (lookupNM (regName r) ws)
      &&
      not ((Prelude.==) (regName r) sp0Name) &&
        not (elem sp0Name (lcOverlaps cfg (regName r)))

resOk :: LiveCfg -> SpCfg -> Res -> Bool
resOk cfg sc x
  = plainR sc (resReg x) &&
      not
        (elem (regName (scSp sc)) (lcOverlaps cfg (regName (resVar x))))
        && not (elem sp0Name (lcOverlaps cfg (regName (resVar x))))

stmtOk :: LiveCfg -> SpCfg -> Widths -> SpAt -> Stmt -> Bool
stmtOk cfg sc ws st (Assign r e)
  = writeOk cfg sc ws r &&
      exprOk sc ws st e && eqW (widthOf e) (regW r)
stmtOk _ sc ws st (Store a e)
  = exprOk sc ws st a && exprOk sc ws st e
stmtOk cfg sc ws st (Call t _ args rs)
  = (exprOk sc ws st t &&
       all (\ a -> exprOk sc ws st (argVal a)) args)
      && all (resOk cfg sc) rs
stmtOk _ _ _ _ Ret = True
stmtOk _ _ _ _ (Goto _) = True
stmtOk _ _ _ _ (IfGoto _ _) = True
stmtOk _ _ _ _ (Switch _ _) = True
stmtOk _ _ _ _ (Intrinsic _) = True
stmtOk _ _ _ _ (Comment _) = True
stmtOk _ _ _ _ (Todo _ _) = True

termOk :: SpCfg -> Widths -> SpAt -> Term -> Bool
termOk sc _ _ (TRet xs) = all (\ a -> plainOk sc (argVal a)) xs
termOk sc ws st (TIf c _ _) = exprOk sc ws st c
termOk sc ws st (TSwitch e _) = exprOk sc ws st e
termOk _ _ _ (TFall _) = True
termOk _ _ _ (TGoto _) = True
termOk _ _ _ TEnd = True

subFr :: NameMap Integer -> NameMap Integer -> Bool
subFr small big
  = all (\ p -> (Prelude.==) (lookupNM (fst p) big) (Just (snd p)))
      (toListNM small)

startsOk :: AddrMap SpAt -> SpAt -> Integer -> Bool
startsOk offs st x
  = maybe False
      (\ st2 ->
         (Prelude.==) (fst st2) (fst st) && subFr (snd st2) (snd st))
      (lookupM x offs)

stmtsOk ::
        LiveCfg ->
          SpCfg -> Widths -> AddrMap SpAt -> SpAt -> [Stmt] -> Term -> Bool
stmtsOk _ sc ws offs st [] t
  = termOk sc ws st t && all (startsOk offs st) (succsOf t)
stmtsOk cfg sc ws offs st (s : ss) t
  = stmtOk cfg sc ws st s &&
      maybe False (\ st2 -> stmtsOk cfg sc ws offs st2 ss t)
        (spStep cfg sc st s)

blockOk ::
        LiveCfg -> SpCfg -> Widths -> AddrMap SpAt -> Block -> Bool
blockOk cfg sc ws offs b
  = maybe True
      (\ st0 -> stmtsOk cfg sc ws offs st0 (bStmts b) (bTerm b))
      (lookupM (bStart b) offs)

stmtRegs :: Stmt -> [Reg]
stmtRegs (Assign r e) = r : regsOf e
stmtRegs (Store a e) = regsOf a ++ regsOf e
stmtRegs (Call t _ args _)
  = regsOf t ++ concatMap (\ a -> regsOf (argVal a)) args
stmtRegs Ret = []
stmtRegs (Goto _) = []
stmtRegs (IfGoto c _) = regsOf c
stmtRegs (Switch e _) = regsOf e
stmtRegs (Intrinsic _) = []
stmtRegs (Comment _) = []
stmtRegs (Todo _ _) = []

regsIn :: Block -> [Reg]
regsIn b
  = concatMap stmtRegs (bStmts b) ++
      concatMap regsOf (termExprs (bTerm b))

widthsOf :: [Reg] -> NameMap W
widthsOf rs = fromListNM (map (\ r -> (regName r, regW r)) rs)

entryOk :: AddrMap SpAt -> Integer -> Bool
entryOk offs entry
  = maybe False
      (\ st -> (Prelude.==) (fst st) 0 && null (toListNM (snd st)))
      (lookupM entry offs)

outAt :: AddrMap SpAt -> [Block] -> Integer -> Bool
outAt offs bs x
  = isJust (lookupM x (byAddr bs)) ||
      maybe False (\ st -> (Prelude.==) (fst st) 0) (lookupM x offs)

outsOk :: AddrMap SpAt -> [Block] -> Bool
outsOk offs bs
  = all (\ b -> all (outAt offs bs) (succsOf (bTerm b))) bs

noSpArgs :: Stmt -> Bool
noSpArgs (Call _ _ args _)
  = all (\ g -> not ((Prelude.==) (regName g) "@sp"))
      (map (\ r -> argReg r) args)
noSpArgs (Assign _ _) = True
noSpArgs (Store _ _) = True
noSpArgs Ret = True
noSpArgs (Goto _) = True
noSpArgs (IfGoto _ _) = True
noSpArgs (Switch _ _) = True
noSpArgs (Intrinsic _) = True
noSpArgs (Comment _) = True
noSpArgs (Todo _ _) = True

argsOk :: [Block] -> Bool
argsOk bs = all (\ b -> all noSpArgs (bStmts b)) bs

spOk ::
     LiveCfg -> SpCfg -> Integer -> AddrMap SpAt -> [Block] -> Bool
spOk cfg sc entry offs bs
  = entryOk offs entry &&
      all (blockOk cfg sc (widthsOf (concatMap regsIn bs)) offs) bs &&
        outsOk offs bs && argsOk bs

spRewrite ::
          LiveCfg ->
            SpCfg -> Integer -> AddrMap SpAt -> [Block] -> Maybe [Block]
spRewrite cfg sc entry offs bs
  = if spOk cfg sc entry offs bs then
      Just (map (rewriteBlock cfg sc offs) bs) else Nothing

