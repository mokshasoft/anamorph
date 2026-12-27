{-# OPTIONS_GHC -Wno-unused-matches #-}

module Anamorph.Flow.Frame.Slots where

import           Anamorph.Flow.Cases (typedE)
import           Anamorph.Flow.FixCall (isSlot, nameOff)
import           Anamorph.Flow.Frame.Slots.Types
  ( FrameIO(fiDead, fiGot, fiLeaves, fiOwn, fiStk)
  , ProgFn
  , Region(rgName, rgOff, rgW)
  , rgVar
  )
import           Anamorph.Flow.Frame.Sp
  ( SpCfg(scSp)
  , constOf
  , mapE
  , regsIn
  , slotOff
  , sp0Name
  , sp0Of
  )
import           Anamorph.Flow.Live (byAddr)
import           Anamorph.Flow.Prop (mapTerm)
import           Anamorph.Flow.Sep (keepOf)
import           Anamorph.IR.EvalI (bitsI, mod2I, signedI)
import           Anamorph.IR.Expr
  ( BinOp(Add, And, Or)
  , Expr(Bin, Const, Logic, MemE, Not, RegE, Rel, Sel, SExt, Shift, Trunc, Un, Unk, ZExt)
  , Reg(MkReg, regName, regW)
  , ShOp(Shl, Shr)
  , W(W64, W8)
  , eqW
  , widthOf
  )
import           Anamorph.IR.Stmt
  ( Arg(MkArg, argReg, argVal)
  , Block(MkBlock, bStart, bStmts, bTerm)
  , Cases(MkCases)
  , Conv
  , Res(MkRes, resReg, resVar)
  , Stmt(Assign, Call, Comment, Goto, IfGoto, Intrinsic, Ret, Store, Switch, Todo)
  , Term(TEnd, TFall, TGoto, TIf, TRet, TSwitch)
  , succsOf
  , termExprs
  )
import           Anamorph.Prim.Containers (memberM)
import           Anamorph.Prim.GHC (divI, modI, pow2)
import           Data.Maybe (isJust)

bytesOf :: Integer -> W -> Integer
bytesOf u w
  = if (==) (modI (bitsI w) u) 0 then divI (bitsI w) u else 0

rgEnd :: Integer -> Region -> Integer
rgEnd u g = (+) (rgOff g) (bytesOf u (rgW g))

inside :: Integer -> Integer -> Integer -> Region -> Bool
inside u c n g = (<=) (rgOff g) c && (<=) ((+) c n) (rgEnd u g)

apart :: Integer -> Integer -> Integer -> Region -> Bool
apart u c n g = (<=) ((+) c n) (rgOff g) || (<=) (rgEnd u g) c

regionAt ::
         Integer -> [Region] -> Integer -> Integer -> Maybe Region
regionAt u [] _ _ = Nothing
regionAt u (g : gs) c n
  = if inside u c n g then Just g else regionAt u gs c n

shiftBy :: Integer -> Integer -> Expr -> Expr
shiftBy u sh x = if (==) sh 0 then x else Shift Shr x (Const W8 sh)

fitTo :: Integer -> W -> W -> Expr -> Expr
fitTo u w v x = if eqW w v then x else Trunc w x

loadOf :: Integer -> Region -> W -> Integer -> Expr
loadOf u g w c
  = fitTo u w (rgW g)
      (shiftBy u ((*) ((-) c (rgOff g)) u) (RegE (rgVar g)))

loadAt :: Integer -> SpCfg -> [Region] -> W -> Expr -> Maybe Expr
loadAt u sc gs w a
  = maybe Nothing
      (\ c ->
         maybe Nothing (\ g -> Just (loadOf u g w c))
           (regionAt u gs c (bytesOf u w)))
      (slotOff sc a)

loadNode :: Integer -> SpCfg -> [Region] -> Expr -> Expr
loadNode u sc gs (MemE w a)
  = maybe (MemE w a) id (loadAt u sc gs w a)
loadNode u _ _ (Const w k) = Const w k
loadNode u _ _ (RegE r) = RegE r
loadNode u _ _ (Bin o a b) = Bin o a b
loadNode u _ _ (Shift o a b) = Shift o a b
loadNode u _ _ (Rel o a b) = Rel o a b
loadNode u _ _ (Logic o a b) = Logic o a b
loadNode u _ _ (Not a) = Not a
loadNode u _ _ (Un o a) = Un o a
loadNode u _ _ (ZExt w a) = ZExt w a
loadNode u _ _ (SExt w a) = SExt w a
loadNode u _ _ (Trunc w a) = Trunc w a
loadNode u _ _ (Sel c a b) = Sel c a b
loadNode u _ _ (Unk w t) = Unk w t

loads :: Integer -> SpCfg -> [Region] -> Expr -> Expr
loads u sc gs e = mapE (loadNode u sc gs) e

shiftUp :: Integer -> Integer -> Expr -> Expr
shiftUp u sh x = if (==) sh 0 then x else Shift Shl x (Const W8 sh)

merged :: Integer -> Region -> Integer -> Expr -> Expr
merged u g sh e
  = if eqW (widthOf e) (rgW g) then e else
      Bin Or
        (Bin And (RegE (rgVar g))
           (Const (rgW g)
              (keepOf ((-) (pow2 (bitsI (rgW g))) 1)
                 [(sh, MkReg "" (widthOf e))])))
        (shiftUp u sh (ZExt (rgW g) e))

storeOf :: Integer -> Region -> Integer -> Expr -> Stmt
storeOf u g c e
  = Assign (rgVar g) (merged u g ((*) ((-) c (rgOff g)) u) e)

storeAtR ::
         Integer -> SpCfg -> [Region] -> Expr -> Expr -> Maybe Stmt
storeAtR u sc gs a e
  = maybe Nothing
      (\ c ->
         maybe Nothing (\ g -> Just (storeOf u g c e))
           (regionAt u gs c (bytesOf u (widthOf e))))
      (slotOff sc a)

depthW :: Integer -> W -> Integer -> Maybe Integer
depthW u w k
  = if eqW w W64 then Just (signedI (bitsI w) k) else Nothing

depthOf :: Integer -> [Arg] -> Maybe Integer
depthOf u [] = Nothing
depthOf u (x : xs)
  = if (Prelude.==) (regName (argReg x)) "@sp" then
      maybe Nothing (\ wk -> depthW u (fst wk) (snd wk))
        (constOf (argVal x))
      else depthOf u xs

spPlus :: Integer -> SpCfg -> Integer -> Expr
spPlus u sc m
  = Bin Add (RegE (sp0Of sc))
      (Const (regW (scSp sc)) (mod2I (bitsI (regW (scSp sc))) m))

stkArgs ::
        Integer -> SpCfg -> FrameIO -> Expr -> Conv -> [Arg] -> [Arg]
stkArgs u sc so t c xs
  = maybe []
      (\ k ->
         map
           (\ cr ->
              MkArg (snd cr) (MemE (regW (snd cr)) (spPlus u sc (fst cr))))
           (fiStk so t c k))
      (depthOf u xs)

slotArg :: Integer -> SpCfg -> [Region] -> Arg -> Arg
slotArg u sc gs a = MkArg (argReg a) (loads u sc gs (argVal a))

pick :: Integer -> Bool -> Region -> Maybe Region -> Maybe Region
pick u True g _ = Just g
pick u False _ r = r

regionIs :: Integer -> [Region] -> Integer -> W -> Maybe Region
regionIs u [] _ _ = Nothing
regionIs u (g : gs) c w
  = pick u ((==) (rgOff g) c && eqW (rgW g) w) g (regionIs u gs c w)

gotOne :: Integer -> [Region] -> (Integer, Reg) -> [Res]
gotOne u gs cr
  = maybe [] (\ g -> [MkRes (snd cr) (rgVar g)])
      (regionIs u gs (fst cr) (regW (snd cr)))

gotAll :: Integer -> [Region] -> [(Integer, Reg)] -> [Res]
gotAll u _ [] = []
gotAll u gs (cr : crs) = gotOne u gs cr ++ gotAll u gs crs

gotRes ::
       Integer -> [Region] -> FrameIO -> Expr -> Conv -> [Arg] -> [Res]
gotRes u gs so t c xs
  = maybe [] (\ k -> gotAll u gs (fiGot so t c k)) (depthOf u xs)

gotOk ::
      Integer -> [Region] -> FrameIO -> Expr -> Conv -> [Arg] -> Bool
gotOk u gs so t c xs
  = maybe True
      (\ k ->
         all (\ cr -> isJust (regionIs u gs (fst cr) (regW (snd cr))))
           (fiGot so t c k))
      (depthOf u xs)

leafArgs :: Integer -> SpCfg -> [(Integer, Reg)] -> [Arg]
leafArgs u sc ls
  = map
      (\ l -> MkArg (snd l) (MemE (regW (snd l)) (spPlus u sc (fst l))))
      ls

leafT :: Integer -> SpCfg -> [(Integer, Reg)] -> Term -> Term
leafT u sc ls (TRet xs) = TRet (xs ++ leafArgs u sc ls)
leafT u _ _ (TFall a) = TFall a
leafT u _ _ (TGoto a) = TGoto a
leafT u _ _ (TIf c a b) = TIf c a b
leafT u _ _ (TSwitch e k) = TSwitch e k
leafT u _ _ TEnd = TEnd

slotStmt :: Integer -> SpCfg -> [Region] -> FrameIO -> Stmt -> Stmt
slotStmt u sc gs _ (Store a e)
  = maybe (Store (loads u sc gs a) (loads u sc gs e)) id
      (storeAtR u sc gs a (loads u sc gs e))
slotStmt u sc gs _ (Assign r e) = Assign r (loads u sc gs e)
slotStmt u sc gs so (Call t c xs rs)
  = Call (loads u sc gs t) c
      (map (slotArg u sc gs) (xs ++ stkArgs u sc so t c xs))
      (rs ++ gotRes u gs so t c xs)
slotStmt u sc gs _ (IfGoto c g) = IfGoto (loads u sc gs c) g
slotStmt u sc gs _ (Switch e ts) = Switch (loads u sc gs e) ts
slotStmt u _ _ _ Ret = Ret
slotStmt u _ _ _ (Goto g) = Goto g
slotStmt u _ _ _ (Intrinsic t) = Intrinsic t
slotStmt u _ _ _ (Comment t) = Comment t
slotStmt u _ _ _ (Todo t rd) = Todo t rd

slotBlock ::
          Integer -> SpCfg -> [Region] -> FrameIO -> Block -> Block
slotBlock u sc gs so b
  = MkBlock (bStart b) (map (slotStmt u sc gs so) (bStmts b))
      (mapTerm (loads u sc gs) (leafT u sc (fiLeaves so) (bTerm b)))

isSp0N :: Integer -> Reg -> Bool
isSp0N u r = (Prelude.==) (regName r) sp0Name

codeReg :: Integer -> [Region] -> Reg -> Bool
codeReg u gs r
  = not (isSp0N u r) &&
      all (\ g -> not ((Prelude.==) (regName r) (rgName g))) gs

plainReg :: Integer -> [Region] -> Reg -> Bool
plainReg u gs r = codeReg u gs r && not (isSlot (regName r))

accessOk :: Integer -> [Region] -> Integer -> Integer -> Bool
accessOk u gs c n = (<) 0 n && isJust (regionAt u gs c n)

exprOkS :: Integer -> SpCfg -> [Region] -> Expr -> Bool
exprOkS u sc gs (MemE w a)
  = maybe (exprOkS u sc gs a)
      (\ c -> typedE a && accessOk u gs c (bytesOf u w))
      (slotOff sc a)
exprOkS u _ gs (RegE r) = plainReg u gs r
exprOkS u _ _ (Const _ _) = True
exprOkS u sc gs (Bin _ a b)
  = exprOkS u sc gs a && exprOkS u sc gs b
exprOkS u sc gs (Shift _ a b)
  = exprOkS u sc gs a && exprOkS u sc gs b
exprOkS u sc gs (Rel _ a b)
  = exprOkS u sc gs a && exprOkS u sc gs b
exprOkS u sc gs (Logic _ a b)
  = exprOkS u sc gs a && exprOkS u sc gs b
exprOkS u sc gs (Not a) = exprOkS u sc gs a
exprOkS u sc gs (Un _ a) = exprOkS u sc gs a
exprOkS u sc gs (ZExt _ a) = exprOkS u sc gs a
exprOkS u sc gs (SExt _ a) = exprOkS u sc gs a
exprOkS u sc gs (Trunc _ a) = exprOkS u sc gs a
exprOkS u sc gs (Sel c a b)
  = exprOkS u sc gs c && exprOkS u sc gs a && exprOkS u sc gs b
exprOkS u _ _ (Unk _ _) = True

addrOkS :: Integer -> SpCfg -> [Region] -> Expr -> Expr -> Bool
addrOkS u sc gs a e
  = maybe (exprOkS u sc gs a)
      (\ c -> typedE a && accessOk u gs c (bytesOf u (widthOf e)))
      (slotOff sc a)

depthAt :: Integer -> [Region] -> Expr -> Bool
depthAt u _ (Const _ _) = True
depthAt u _ (RegE _) = False
depthAt u _ (MemE _ _) = False
depthAt u _ (Bin _ _ _) = False
depthAt u _ (Shift _ _ _) = False
depthAt u _ (Rel _ _ _) = False
depthAt u _ (Logic _ _ _) = False
depthAt u _ (Not _) = False
depthAt u _ (Un _ _) = False
depthAt u _ (ZExt _ _) = False
depthAt u _ (SExt _ _) = False
depthAt u _ (Trunc _ _) = False
depthAt u _ (Sel _ _ _) = False
depthAt u _ (Unk _ _) = False

depthOk :: Integer -> [Region] -> Arg -> Bool
depthOk u gs x
  = if (Prelude.==) (regName (argReg x)) "@sp" then
      depthAt u gs (argVal x) else True

argOkS :: Integer -> SpCfg -> [Region] -> Arg -> Bool
argOkS u sc gs x
  = depthOk u gs x &&
      ((Prelude.==) (regName (argReg x)) "@sp" ||
         exprOkS u sc gs (argVal x))

argCode :: Integer -> [Region] -> Arg -> Bool
argCode u gs x = codeReg u gs (argReg x)

resCode :: Integer -> [Region] -> Res -> Bool
resCode u gs r
  = plainReg u gs (resVar r) && plainReg u gs (resReg r)

stkAt :: Integer -> SpCfg -> Integer -> Bool
stkAt u sc m
  = maybe False (\ c -> (==) c m) (slotOff sc (spPlus u sc m))

stkOk ::
      Integer -> SpCfg -> FrameIO -> Expr -> Conv -> [Arg] -> Bool
stkOk u sc so t c xs
  = maybe True
      (\ k -> all (\ cr -> stkAt u sc (fst cr)) (fiStk so t c k))
      (depthOf u xs)

stmtOkS :: Integer -> SpCfg -> [Region] -> FrameIO -> Stmt -> Bool
stmtOkS u sc gs _ (Store a e)
  = addrOkS u sc gs a e && typedE e && exprOkS u sc gs e
stmtOkS u sc gs _ (Assign r e)
  = plainReg u gs r && exprOkS u sc gs e
stmtOkS u sc gs so (Call t c xs rs)
  = exprOkS u sc gs t &&
      all (argOkS u sc gs) (xs ++ stkArgs u sc so t c xs) &&
        all (resCode u gs) rs &&
          stkOk u sc so t c xs && gotOk u gs so t c xs
stmtOkS u sc gs _ (IfGoto c _) = exprOkS u sc gs c
stmtOkS u sc gs _ (Switch e _) = exprOkS u sc gs e
stmtOkS u _ _ _ Ret = True
stmtOkS u _ _ _ (Goto _) = True
stmtOkS u _ _ _ (Intrinsic _) = True
stmtOkS u _ _ _ (Comment _) = True
stmtOkS u _ _ _ (Todo _ _) = True

blockOkS ::
         Integer -> SpCfg -> [Region] -> FrameIO -> Block -> Bool
blockOkS u sc gs so b
  = all (stmtOkS u sc gs so) (bStmts b) &&
      all (exprOkS u sc gs)
        (termExprs (leafT u sc (fiLeaves so) (bTerm b)))

regionsApart :: Integer -> [Region] -> Bool
regionsApart u [] = True
regionsApart u (g : gs)
  = all
      (\ h ->
         apart u (rgOff h) (bytesOf u (rgW h)) g &&
           not ((Prelude.==) (rgName h) (rgName g)))
      gs
      && regionsApart u gs

regionsOk :: Integer -> [Block] -> [Region] -> Bool
regionsOk u bs gs
  = regionsApart u gs &&
      all
        (\ g ->
           (<) 0 (bytesOf u (rgW g)) &&
             not ((Prelude.==) (rgName g) sp0Name) &&
               not
                 (elem (rgName g) (map (\ r -> regName r) (concatMap regsIn bs))))
        gs

deadAt :: Integer -> FrameIO -> Integer -> [String]
deadAt u so a = maybe [] id (lookup a (fiDead so))

liveAt ::
       Integer -> [Region] -> [String] -> Integer -> Integer -> Bool
liveAt u gs ds c n
  = maybe True (\ g -> not (elem (rgName g) ds)) (regionAt u gs c n)

readsLive ::
          Integer -> SpCfg -> [Region] -> [String] -> Expr -> Bool
readsLive u sc gs ds (MemE w a)
  = maybe (readsLive u sc gs ds a)
      (\ c -> liveAt u gs ds c (bytesOf u w))
      (slotOff sc a)
readsLive u _ _ _ (RegE _) = True
readsLive u _ _ _ (Const _ _) = True
readsLive u sc gs ds (Bin _ a b)
  = readsLive u sc gs ds a && readsLive u sc gs ds b
readsLive u sc gs ds (Shift _ a b)
  = readsLive u sc gs ds a && readsLive u sc gs ds b
readsLive u sc gs ds (Rel _ a b)
  = readsLive u sc gs ds a && readsLive u sc gs ds b
readsLive u sc gs ds (Logic _ a b)
  = readsLive u sc gs ds a && readsLive u sc gs ds b
readsLive u sc gs ds (Not a) = readsLive u sc gs ds a
readsLive u sc gs ds (Un _ a) = readsLive u sc gs ds a
readsLive u sc gs ds (ZExt _ a) = readsLive u sc gs ds a
readsLive u sc gs ds (SExt _ a) = readsLive u sc gs ds a
readsLive u sc gs ds (Trunc _ a) = readsLive u sc gs ds a
readsLive u sc gs ds (Sel c a b)
  = readsLive u sc gs ds c &&
      readsLive u sc gs ds a && readsLive u sc gs ds b
readsLive u _ _ _ (Unk _ _) = True

storeLive ::
          Integer -> SpCfg -> [Region] -> [String] -> Expr -> Expr -> Bool
storeLive u sc gs ds a e
  = maybe (readsLive u sc gs ds a)
      (\ c ->
         maybe True
           (\ g -> eqW (widthOf e) (rgW g) || not (elem (rgName g) ds))
           (regionAt u gs c (bytesOf u (widthOf e))))
      (slotOff sc a)
      && readsLive u sc gs ds e

slotRegions ::
            Integer -> [Region] -> FrameIO -> Expr -> Conv -> [Arg] -> [String]
slotRegions u gs so t c xs
  = maybe []
      (\ k ->
         map (\ r -> rgName r)
           (filter
              (\ g ->
                 any (\ cr -> not (apart u (fst cr) (bytesOf u (regW (snd cr))) g))
                   (fiStk so t c k)
                   || (<) (rgOff g) k)
              gs))
      (depthOf u xs)

dropName :: Integer -> String -> [String] -> [String]
dropName u n ds = filter (\ m -> not ((Prelude.==) m n)) ds

dropAll :: Integer -> [String] -> [String] -> [String]
dropAll u [] ds = ds
dropAll u (n : ns) ds = dropAll u ns (dropName u n ds)

deadStore ::
          Integer ->
            SpCfg -> [Region] -> [String] -> Expr -> Expr -> [String]
deadStore u sc gs ds a e
  = maybe ds
      (\ c ->
         maybe ds
           (\ g ->
              if eqW (widthOf e) (rgW g) then dropName u (rgName g) ds else ds)
           (regionAt u gs c (bytesOf u (widthOf e))))
      (slotOff sc a)

slotDead ::
         Integer ->
           SpCfg -> [Region] -> FrameIO -> [String] -> Stmt -> [String]
slotDead u sc gs _ ds (Store a e) = deadStore u sc gs ds a e
slotDead u _ gs so ds (Call t c xs _)
  = dropAll u
      (map (\ x -> regName (resVar x)) (gotRes u gs so t c xs))
      (ds ++ slotRegions u gs so t c xs)
slotDead u _ _ _ ds (Assign _ _) = ds
slotDead u _ _ _ ds (IfGoto _ _) = ds
slotDead u _ _ _ ds (Switch _ _) = ds
slotDead u _ _ _ ds Ret = ds
slotDead u _ _ _ ds (Goto _) = ds
slotDead u _ _ _ ds (Intrinsic _) = ds
slotDead u _ _ _ ds (Comment _) = ds
slotDead u _ _ _ ds (Todo _ _) = ds

stmtLive ::
         Integer -> SpCfg -> [Region] -> FrameIO -> [String] -> Stmt -> Bool
stmtLive u sc gs _ ds (Store a e) = storeLive u sc gs ds a e
stmtLive u sc gs _ ds (Assign _ e) = readsLive u sc gs ds e
stmtLive u sc gs so ds (Call t c xs _)
  = readsLive u sc gs ds t &&
      all (\ x -> readsLive u sc gs ds (argVal x))
        (xs ++ stkArgs u sc so t c xs)
stmtLive u sc gs _ ds (IfGoto c _) = readsLive u sc gs ds c
stmtLive u sc gs _ ds (Switch e _) = readsLive u sc gs ds e
stmtLive u _ _ _ _ Ret = True
stmtLive u _ _ _ _ (Goto _) = True
stmtLive u _ _ _ _ (Intrinsic _) = True
stmtLive u _ _ _ _ (Comment _) = True
stmtLive u _ _ _ _ (Todo _ _) = True

subsetS :: Integer -> [String] -> [String] -> Bool
subsetS u ds es = all (\ n -> elem n es) ds

liveRun ::
        Integer ->
          SpCfg -> [Region] -> FrameIO -> [String] -> [Stmt] -> Term -> Bool
liveRun u sc gs so ds [] t
  = all (readsLive u sc gs ds)
      (termExprs (leafT u sc (fiLeaves so) t))
      && all (\ a -> subsetS u ds (deadAt u so a)) (succsOf t)
liveRun u sc gs so ds (s : ss) t
  = stmtLive u sc gs so ds s &&
      liveRun u sc gs so (slotDead u sc gs so ds s) ss t

blockLive ::
          Integer -> SpCfg -> [Region] -> FrameIO -> Block -> Bool
blockLive u sc gs so b
  = liveRun u sc gs so (deadAt u so (bStart b)) (bStmts b) (bTerm b)

ownAt ::
      Integer -> FrameIO -> [Region] -> Integer -> Integer -> Bool
ownAt u so gs c n
  = (<=) ((+) c n) 0 ||
      maybe False
        (\ g ->
           any (\ cw -> (==) (fst cw) (rgOff g) && eqW (snd cw) (rgW g))
             (fiOwn so))
        (regionAt u gs c n)

ownE :: Integer -> SpCfg -> [Region] -> FrameIO -> Expr -> Bool
ownE u sc gs so (MemE w a)
  = maybe (ownE u sc gs so a) (\ c -> ownAt u so gs c (bytesOf u w))
      (slotOff sc a)
ownE u _ _ _ (RegE _) = True
ownE u _ _ _ (Const _ _) = True
ownE u sc gs so (Bin _ a b)
  = ownE u sc gs so a && ownE u sc gs so b
ownE u sc gs so (Shift _ a b)
  = ownE u sc gs so a && ownE u sc gs so b
ownE u sc gs so (Rel _ a b)
  = ownE u sc gs so a && ownE u sc gs so b
ownE u sc gs so (Logic _ a b)
  = ownE u sc gs so a && ownE u sc gs so b
ownE u sc gs so (Not a) = ownE u sc gs so a
ownE u sc gs so (Un _ a) = ownE u sc gs so a
ownE u sc gs so (ZExt _ a) = ownE u sc gs so a
ownE u sc gs so (SExt _ a) = ownE u sc gs so a
ownE u sc gs so (Trunc _ a) = ownE u sc gs so a
ownE u sc gs so (Sel c a b)
  = ownE u sc gs so c && ownE u sc gs so a && ownE u sc gs so b
ownE u _ _ _ (Unk _ _) = True

stmtOwn :: Integer -> SpCfg -> [Region] -> FrameIO -> Stmt -> Bool
stmtOwn u sc gs so (Store a e)
  = maybe (ownE u sc gs so a)
      (\ c -> ownAt u so gs c (bytesOf u (widthOf e)))
      (slotOff sc a)
      && ownE u sc gs so e
stmtOwn u sc gs so (Assign _ e) = ownE u sc gs so e
stmtOwn u sc gs so (Call t c xs _)
  = ownE u sc gs so t &&
      all (\ x -> ownE u sc gs so (argVal x))
        (xs ++ stkArgs u sc so t c xs)
stmtOwn u sc gs so (IfGoto c _) = ownE u sc gs so c
stmtOwn u sc gs so (Switch e _) = ownE u sc gs so e
stmtOwn u _ _ _ Ret = True
stmtOwn u _ _ _ (Goto _) = True
stmtOwn u _ _ _ (Intrinsic _) = True
stmtOwn u _ _ _ (Comment _) = True
stmtOwn u _ _ _ (Todo _ _) = True

blockOwn ::
         Integer -> SpCfg -> [Region] -> FrameIO -> Block -> Bool
blockOwn u sc gs so b
  = all (stmtOwn u sc gs so) (bStmts b) &&
      all (ownE u sc gs so)
        (termExprs (leafT u sc (fiLeaves so) (bTerm b)))

leavesOk :: Integer -> FrameIO -> Bool
leavesOk u so = all (\ l -> isSlot (regName (snd l))) (fiLeaves so)

ownRegs :: Integer -> FrameIO -> [Region] -> Bool
ownRegs u so gs
  = all
      (\ g ->
         (<=) (rgEnd u g) 0 ||
           any (\ cw -> (==) (fst cw) (rgOff g) && eqW (snd cw) (rgW g))
             (fiOwn so))
      gs

regionsLinked :: Integer -> FrameIO -> [Region] -> Bool
regionsLinked u so gs
  = all
      (\ g ->
         maybe True (\ o -> (==) o (rgOff g)) (nameOff (rgName g)) &&
           ownAt u so gs (rgOff g) (bytesOf u (rgW g)))
      gs

slotsOk ::
        Integer -> SpCfg -> [Region] -> FrameIO -> [Block] -> Bool
slotsOk u sc gs so bs
  = regionsOk u bs gs &&
      all (blockOkS u sc gs so) bs &&
        all (blockLive u sc gs so) bs &&
          all (blockOwn u sc gs so) bs &&
            leavesOk u so && ownRegs u so gs && regionsLinked u so gs

slotsRewrite ::
             Integer -> SpCfg -> [Region] -> FrameIO -> [Block] -> Maybe [Block]
slotsRewrite u sc gs so bs
  = if slotsOk u sc gs so bs then
      Just (map (slotBlock u sc gs so) bs) else Nothing

reachedOk ::
          Integer ->
            [(Integer, [Integer])] ->
              [Integer] -> [Integer] -> [Integer] -> Bool
reachedOk u calls indirect pointed reached
  = all
      (\ fc ->
         elem (fst fc) reached ||
           not (any (\ g -> elem g reached) (snd fc)))
      calls
      &&
      (not (any (\ g -> elem g reached) pointed) ||
         all (\ f -> elem f reached) indirect)

slotName1 ::
          Integer ->
            (Conv -> Integer) ->
              Bool -> Integer -> Conv -> (Integer, Reg) -> Bool
slotName1 u push down k c oc
  = maybe False
      (\ n ->
         (==) n
           ((-) (fst oc) (if down then (-) k (push c) else (+) k (push c))))
      (nameOff (regName (snd oc)))

coversOwn :: Integer -> [(Integer, Reg)] -> (Integer, W) -> Bool
coversOwn u ps cw
  = any
      (\ oc ->
         (Prelude.==) (nameOff (regName (snd oc))) (Just (fst cw)) &&
           eqW (regW (snd oc)) (snd cw))
      ps

callTargets :: Integer -> [Integer] -> Expr -> [Integer]
callTargets u _ (Const _ v) = [v]
callTargets u pointed _ = pointed

offsetsUniq :: Integer -> [(Integer, Reg)] -> Bool
offsetsUniq u [] = True
offsetsUniq u (cr : crs)
  = not (any (\ x -> (==) (fst x) (fst cr)) crs) && offsetsUniq u crs

ptrOk :: Integer -> [Integer] -> (Integer -> Bool) -> Expr -> Bool
ptrOk u _ _ (Const _ _) = True
ptrOk u pointed isC2 _ = not (any isC2 pointed)

slotFits ::
         Integer ->
           (Conv -> Integer) -> Integer -> Conv -> (Integer, Reg) -> Bool
slotFits u push k c cr
  = (<) 0 (bytesOf u (regW (snd cr))) &&
      (<=) 0 (push c) && (<) ((+) ((-) (fst cr) k) (push c)) 1048576

noOwnCall ::
          Integer -> [Integer] -> (Integer -> [(Integer, W)]) -> Expr -> Bool
noOwnCall u pointed own t
  = all (\ e -> null (own e)) (callTargets u pointed t)

callSlotsOk ::
            Integer ->
              (Conv -> Integer) ->
                Bool ->
                  [Integer] ->
                    (Integer -> [(Integer, W)]) ->
                      (Integer -> Bool) -> FrameIO -> Expr -> Conv -> Integer -> Bool
callSlotsOk u push down pointed own isC2 so t c k
  = all (slotName1 u push down k c)
      (fiStk so t c k ++ fiGot so t c k)
      &&
      null (fiGot so t c k) &&
        all (\ cr -> (<=) k (fst cr)) (fiStk so t c k) &&
          all (slotFits u push k c) (fiStk so t c k) &&
            offsetsUniq u (fiStk so t c k) &&
              (null (fiStk so t c k) || ptrOk u pointed isC2 t) &&
                all
                  (\ e ->
                     all (coversOwn u (fiStk so t c k ++ fiGot so t c k)) (own e))
                  (callTargets u pointed t)

noStkArgs :: Integer -> [Arg] -> Bool
noStkArgs u xs
  = all (\ x -> not (isJust (nameOff (regName (argReg x))))) xs

stmtSlotsOk ::
            Integer ->
              (Conv -> Integer) ->
                Bool ->
                  [Integer] ->
                    (Integer -> [(Integer, W)]) ->
                      (Integer -> Bool) -> FrameIO -> Stmt -> Bool
stmtSlotsOk u push down pointed own isC2 so (Call t c xs _)
  = noStkArgs u xs &&
      maybe (noOwnCall u pointed own t)
        (callSlotsOk u push down pointed own isC2 so t c)
        (depthOf u xs)
stmtSlotsOk u _ _ _ _ _ _ (Assign _ _) = True
stmtSlotsOk u _ _ _ _ _ _ (Store _ _) = True
stmtSlotsOk u _ _ _ _ _ _ (IfGoto _ _) = True
stmtSlotsOk u _ _ _ _ _ _ (Switch _ _) = True
stmtSlotsOk u _ _ _ _ _ _ Ret = True
stmtSlotsOk u _ _ _ _ _ _ (Goto _) = True
stmtSlotsOk u _ _ _ _ _ _ (Intrinsic _) = True
stmtSlotsOk u _ _ _ _ _ _ (Comment _) = True
stmtSlotsOk u _ _ _ _ _ _ (Todo _ _) = True

callerSlotsOk ::
              Integer ->
                (Conv -> Integer) ->
                  Bool ->
                    [Integer] ->
                      (Integer -> [(Integer, W)]) ->
                        (Integer -> Bool) -> FrameIO -> [Block] -> Bool
callerSlotsOk u push down pointed own isC2 so bs
  = all
      (\ b ->
         all (stmtSlotsOk u push down pointed own isC2 so) (bStmts b))
      bs

linkOk ::
       Integer ->
         (Conv -> Integer) ->
           Bool ->
             [Integer] ->
               (Integer -> [(Integer, W)]) ->
                 (Integer -> Bool) -> [Region] -> FrameIO -> [Block] -> Bool
linkOk u push down pointed own isC2 gs so bs
  = callerSlotsOk u push down pointed own isC2 so bs &&
      regionsLinked u so gs

blockAt :: Integer -> [Block] -> Integer -> Bool
blockAt u bs a = memberM a (byAddr bs)

termIn :: Integer -> [Block] -> Term -> Bool
termIn u bs (TFall n) = blockAt u bs n
termIn u bs (TGoto g) = blockAt u bs g
termIn u bs (TIf _ g n) = blockAt u bs g && blockAt u bs n
termIn u bs (TSwitch _ (MkCases arms other))
  = all (\ a -> blockAt u bs (snd a)) arms &&
      maybe True (blockAt u bs) other
termIn u _ (TRet _) = True
termIn u _ TEnd = True

closedOk :: Integer -> Integer -> [Block] -> Bool
closedOk u entry bs
  = blockAt u bs entry && all (\ b -> termIn u bs (bTerm b)) bs

termTo :: Integer -> (Integer -> Bool) -> [Block] -> Term -> Bool
termTo u ok bs (TFall n) = blockAt u bs n || ok n
termTo u ok bs (TGoto g) = blockAt u bs g || ok g
termTo u ok bs (TIf _ g n)
  = (blockAt u bs g || ok g) && (blockAt u bs n || ok n)
termTo u ok bs (TSwitch _ (MkCases arms other))
  = all (\ a -> blockAt u bs (snd a) || ok (snd a)) arms &&
      maybe True (\ o -> blockAt u bs o || ok o) other
termTo u _ _ (TRet _) = True
termTo u _ _ TEnd = True

closedTo ::
         Integer -> (Integer -> Bool) -> Integer -> [Block] -> Bool
closedTo u ok entry bs
  = blockAt u bs entry && all (\ b -> termTo u ok bs (bTerm b)) bs

termTargets :: Integer -> Term -> [Integer]
termTargets u (TFall n) = [n]
termTargets u (TGoto g) = [g]
termTargets u (TIf _ g n) = [g, n]
termTargets u (TSwitch _ (MkCases arms other))
  = map (\ r -> snd r) arms ++ maybe [] (\ o -> [o]) other
termTargets u (TRet _) = []
termTargets u TEnd = []

outTargets :: Integer -> Integer -> [Block] -> [Integer]
outTargets u entry bs
  = filter (\ a -> not (blockAt u bs a))
      (entry : concatMap (\ b -> termTargets u (bTerm b)) bs)

progKeys :: Integer -> [ProgFn] -> [Integer]
progKeys u fs = map (\ r -> fst r) fs

lookupFn ::
         Integer ->
           Integer -> [ProgFn] -> Maybe ([Block], Maybe ([Region], FrameIO))
lookupFn u _ [] = Nothing
lookupFn u e (f : fs)
  = if (Prelude.==) (fst f) e then Just (snd f) else lookupFn u e fs

ownOf :: Integer -> [ProgFn] -> Integer -> [(Integer, W)]
ownOf u fs e
  = maybe [] (\ p -> maybe [] (\ gso -> fiOwn (snd gso)) (snd p))
      (lookupFn u e fs)

isC2Of :: Integer -> [ProgFn] -> Integer -> Bool
isC2Of u fs e
  = maybe False (\ p -> not (isJust (snd p))) (lookupFn u e fs)

outOk :: Integer -> [ProgFn] -> ProgFn -> Integer -> Bool
outOk u fs f a = not (isJust (snd (snd f))) && isC2Of u fs a

targetOk :: Integer -> Expr -> Bool
targetOk u (Const w v) = (Prelude.==) (mod2I (bitsI w) v) v
targetOk u _ = True

stmtTargetOk :: Integer -> Stmt -> Bool
stmtTargetOk u (Call t _ _ _) = targetOk u t
stmtTargetOk u _ = True

stmtNoOwn ::
          Integer -> [Integer] -> (Integer -> [(Integer, W)]) -> Stmt -> Bool
stmtNoOwn u pointed own (Call t _ _ _) = noOwnCall u pointed own t
stmtNoOwn u _ _ _ = True

regionNames :: Integer -> [ProgFn] -> [String]
regionNames u fs
  = concatMap
      (\ f ->
         maybe [] (\ gso -> map (\ r -> rgName r) (fst gso)) (snd (snd f)))
      fs

stmtArgsFresh :: Integer -> [String] -> Stmt -> Bool
stmtArgsFresh u ns (Call _ _ xs _)
  = all (\ a -> not (elem (regName (argReg a)) ns)) xs
stmtArgsFresh u _ _ = True

fnSlotsOk ::
          Integer -> (Conv -> Integer) -> [ProgFn] -> ProgFn -> Bool
fnSlotsOk u push fs f
  = closedTo u (outOk u fs f) (fst f) (fst (snd f)) &&
      all (\ b -> all (stmtArgsFresh u (regionNames u fs)) (bStmts b))
        (fst (snd f))
        &&
        all (\ b -> all (stmtTargetOk u) (bStmts b)) (fst (snd f)) &&
          maybe
            (all
               (\ b -> all (stmtNoOwn u (progKeys u fs) (ownOf u fs)) (bStmts b))
               (fst (snd f)))
            (\ gso ->
               linkOk u push True (progKeys u fs) (ownOf u fs) (isC2Of u fs)
                 (fst gso)
                 (snd gso)
                 (fst (snd f)))
            (snd (snd f))

distinctI :: Integer -> [Integer] -> Bool
distinctI u [] = True
distinctI u (x : xs) = not (elem x xs) && distinctI u xs

namesClean :: Integer -> [String] -> Bool
namesClean u ns = all (\ n -> not (isSlot n)) ns

regionsFresh :: Integer -> [String] -> [Region] -> Bool
regionsFresh u ns gs = all (\ g -> not (elem (rgName g) ns)) gs

fnNamesOk :: Integer -> [String] -> ProgFn -> Bool
fnNamesOk u ns f
  = maybe True (\ gso -> regionsFresh u ns (fst gso)) (snd (snd f))

progSlotsOk ::
            Integer -> (Conv -> Integer) -> [String] -> [ProgFn] -> Bool
progSlotsOk u push ns fs
  = distinctI u (progKeys u fs) &&
      all (fnSlotsOk u push fs) fs &&
        namesClean u ns && all (fnNamesOk u ns) fs

