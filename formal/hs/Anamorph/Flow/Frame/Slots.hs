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
  ( SpCfg(scShared, scSp)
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

bytesOf :: Integer -> Bool -> W -> Integer
bytesOf u down w
  = if (==) (modI (bitsI w) u) 0 then divI (bitsI w) u else 0

rgEnd :: Integer -> Bool -> Region -> Integer
rgEnd u down g = (+) (rgOff g) (bytesOf u down (rgW g))

inside :: Integer -> Bool -> Integer -> Integer -> Region -> Bool
inside u down c n g
  = (<=) (rgOff g) c && (<=) ((+) c n) (rgEnd u down g)

apart :: Integer -> Bool -> Integer -> Integer -> Region -> Bool
apart u down c n g
  = (<=) ((+) c n) (rgOff g) || (<=) (rgEnd u down g) c

regionAt ::
         Integer -> Bool -> [Region] -> Integer -> Integer -> Maybe Region
regionAt u down [] _ _ = Nothing
regionAt u down (g : gs) c n
  = if inside u down c n g then Just g else regionAt u down gs c n

shiftBy :: Integer -> Bool -> Integer -> Expr -> Expr
shiftBy u down sh x
  = if (==) sh 0 then x else Shift Shr x (Const W8 sh)

fitTo :: Integer -> Bool -> W -> W -> Expr -> Expr
fitTo u down w v x = if eqW w v then x else Trunc w x

loadOf :: Integer -> Bool -> Region -> W -> Integer -> Expr
loadOf u down g w c
  = fitTo u down w (rgW g)
      (shiftBy u down ((*) ((-) c (rgOff g)) u) (RegE (rgVar g)))

loadAt ::
       Integer -> Bool -> SpCfg -> [Region] -> W -> Expr -> Maybe Expr
loadAt u down sc gs w a
  = maybe Nothing
      (\ c ->
         maybe Nothing (\ g -> Just (loadOf u down g w c))
           (regionAt u down gs c (bytesOf u down w)))
      (slotOff sc a)

loadNode :: Integer -> Bool -> SpCfg -> [Region] -> Expr -> Expr
loadNode u down sc gs (MemE w a)
  = maybe (MemE w a) id (loadAt u down sc gs w a)
loadNode u down _ _ (Const w k) = Const w k
loadNode u down _ _ (RegE r) = RegE r
loadNode u down _ _ (Bin o a b) = Bin o a b
loadNode u down _ _ (Shift o a b) = Shift o a b
loadNode u down _ _ (Rel o a b) = Rel o a b
loadNode u down _ _ (Logic o a b) = Logic o a b
loadNode u down _ _ (Not a) = Not a
loadNode u down _ _ (Un o a) = Un o a
loadNode u down _ _ (ZExt w a) = ZExt w a
loadNode u down _ _ (SExt w a) = SExt w a
loadNode u down _ _ (Trunc w a) = Trunc w a
loadNode u down _ _ (Sel c a b) = Sel c a b
loadNode u down _ _ (Unk w t) = Unk w t

loads :: Integer -> Bool -> SpCfg -> [Region] -> Expr -> Expr
loads u down sc gs e = mapE (loadNode u down sc gs) e

shiftUp :: Integer -> Bool -> Integer -> Expr -> Expr
shiftUp u down sh x
  = if (==) sh 0 then x else Shift Shl x (Const W8 sh)

merged :: Integer -> Bool -> Region -> Integer -> Expr -> Expr
merged u down g sh e
  = if eqW (widthOf e) (rgW g) then e else
      Bin Or
        (Bin And (RegE (rgVar g))
           (Const (rgW g)
              (keepOf ((-) (pow2 (bitsI (rgW g))) 1)
                 [(sh, MkReg "" (widthOf e))])))
        (shiftUp u down sh (ZExt (rgW g) e))

storeOf :: Integer -> Bool -> Region -> Integer -> Expr -> Stmt
storeOf u down g c e
  = Assign (rgVar g) (merged u down g ((*) ((-) c (rgOff g)) u) e)

storeAtR ::
         Integer -> Bool -> SpCfg -> [Region] -> Expr -> Expr -> Maybe Stmt
storeAtR u down sc gs a e
  = maybe Nothing
      (\ c ->
         maybe Nothing (\ g -> Just (storeOf u down g c e))
           (regionAt u down gs c (bytesOf u down (widthOf e))))
      (slotOff sc a)

depthW :: Integer -> Bool -> W -> Integer -> Maybe Integer
depthW u down w k
  = if eqW w W64 then Just (signedI (bitsI w) k) else Nothing

depthOf :: Integer -> Bool -> [Arg] -> Maybe Integer
depthOf u down [] = Nothing
depthOf u down (x : xs)
  = if (Prelude.==) (regName (argReg x)) "@sp" then
      maybe Nothing (\ wk -> depthW u down (fst wk) (snd wk))
        (constOf (argVal x))
      else depthOf u down xs

spPlus :: Integer -> Bool -> SpCfg -> Integer -> Expr
spPlus u down sc m
  = Bin Add (RegE (sp0Of sc))
      (Const (regW (scSp sc)) (mod2I (bitsI (regW (scSp sc))) m))

stkArgs ::
        Integer ->
          Bool -> SpCfg -> FrameIO -> Expr -> Conv -> [Arg] -> [Arg]
stkArgs u down sc so t c xs
  = maybe []
      (\ k ->
         map
           (\ cr ->
              MkArg (snd cr) (MemE (regW (snd cr)) (spPlus u down sc (fst cr))))
           (fiStk so t c k))
      (depthOf u down xs)

slotArg :: Integer -> Bool -> SpCfg -> [Region] -> Arg -> Arg
slotArg u down sc gs a
  = MkArg (argReg a) (loads u down sc gs (argVal a))

pick ::
     Integer -> Bool -> Bool -> Region -> Maybe Region -> Maybe Region
pick u down True g _ = Just g
pick u down False _ r = r

regionIs ::
         Integer -> Bool -> [Region] -> Integer -> W -> Maybe Region
regionIs u down [] _ _ = Nothing
regionIs u down (g : gs) c w
  = pick u down ((==) (rgOff g) c && eqW (rgW g) w) g
      (regionIs u down gs c w)

gotOne :: Integer -> Bool -> [Region] -> (Integer, Reg) -> [Res]
gotOne u down gs cr
  = maybe [] (\ g -> [MkRes (snd cr) (rgVar g)])
      (regionIs u down gs (fst cr) (regW (snd cr)))

gotAll :: Integer -> Bool -> [Region] -> [(Integer, Reg)] -> [Res]
gotAll u down _ [] = []
gotAll u down gs (cr : crs)
  = gotOne u down gs cr ++ gotAll u down gs crs

gotRes ::
       Integer ->
         Bool -> [Region] -> FrameIO -> Expr -> Conv -> [Arg] -> [Res]
gotRes u down gs so t c xs
  = maybe [] (\ k -> gotAll u down gs (fiGot so t c k))
      (depthOf u down xs)

gotOk ::
      Integer ->
        Bool -> [Region] -> FrameIO -> Expr -> Conv -> [Arg] -> Bool
gotOk u down gs so t c xs
  = maybe True
      (\ k ->
         all (\ cr -> isJust (regionIs u down gs (fst cr) (regW (snd cr))))
           (fiGot so t c k))
      (depthOf u down xs)

leafArgs :: Integer -> Bool -> SpCfg -> [(Integer, Reg)] -> [Arg]
leafArgs u down sc ls
  = map
      (\ l ->
         MkArg (snd l) (MemE (regW (snd l)) (spPlus u down sc (fst l))))
      ls

leafT ::
      Integer -> Bool -> SpCfg -> [(Integer, Reg)] -> Term -> Term
leafT u down sc ls (TRet xs) = TRet (xs ++ leafArgs u down sc ls)
leafT u down _ _ (TFall a) = TFall a
leafT u down _ _ (TGoto a) = TGoto a
leafT u down _ _ (TIf c a b) = TIf c a b
leafT u down _ _ (TSwitch e k) = TSwitch e k
leafT u down _ _ TEnd = TEnd

slotStmt ::
         Integer -> Bool -> SpCfg -> [Region] -> FrameIO -> Stmt -> Stmt
slotStmt u down sc gs _ (Store a e)
  = maybe (Store (loads u down sc gs a) (loads u down sc gs e)) id
      (storeAtR u down sc gs a (loads u down sc gs e))
slotStmt u down sc gs _ (Assign r e)
  = Assign r (loads u down sc gs e)
slotStmt u down sc gs so (Call t c xs rs)
  = Call (loads u down sc gs t) c
      (map (slotArg u down sc gs) (xs ++ stkArgs u down sc so t c xs))
      (rs ++ gotRes u down gs so t c xs)
slotStmt u down sc gs _ (IfGoto c g)
  = IfGoto (loads u down sc gs c) g
slotStmt u down sc gs _ (Switch e ts)
  = Switch (loads u down sc gs e) ts
slotStmt u down _ _ _ Ret = Ret
slotStmt u down _ _ _ (Goto g) = Goto g
slotStmt u down _ _ _ (Intrinsic t) = Intrinsic t
slotStmt u down _ _ _ (Comment t) = Comment t
slotStmt u down _ _ _ (Todo t rd) = Todo t rd

slotBlock ::
          Integer -> Bool -> SpCfg -> [Region] -> FrameIO -> Block -> Block
slotBlock u down sc gs so b
  = MkBlock (bStart b) (map (slotStmt u down sc gs so) (bStmts b))
      (mapTerm (loads u down sc gs)
         (leafT u down sc (fiLeaves so) (bTerm b)))

isSp0N :: Integer -> Bool -> Reg -> Bool
isSp0N u down r = (Prelude.==) (regName r) sp0Name

codeReg :: Integer -> Bool -> [Region] -> Reg -> Bool
codeReg u down gs r
  = not (isSp0N u down r) &&
      all (\ g -> not ((Prelude.==) (regName r) (rgName g))) gs

plainReg :: Integer -> Bool -> [Region] -> Reg -> Bool
plainReg u down gs r
  = codeReg u down gs r && not (isSlot (regName r))

accessOk ::
         Integer -> Bool -> [Region] -> Integer -> Integer -> Bool
accessOk u down gs c n = (<) 0 n && isJust (regionAt u down gs c n)

ownSide :: Integer -> Bool -> Integer -> Integer -> Bool
ownSide u down c n = if down then (<=) ((+) c n) 0 else (<=) 0 c

sideOk :: Integer -> Bool -> SpCfg -> Integer -> Integer -> Bool
sideOk u down sc c n = scShared sc || ownSide u down c n

memOk ::
      Integer -> Bool -> SpCfg -> [Region] -> Integer -> Integer -> Bool
memOk u down sc gs c n
  = accessOk u down gs c n ||
      (<) 0 n && sideOk u down sc c n && all (apart u down c n) gs

readReg :: Integer -> Bool -> [Region] -> Reg -> Bool
readReg u down gs r = isSp0N u down r || plainReg u down gs r

exprOkS :: Integer -> Bool -> SpCfg -> [Region] -> Expr -> Bool
exprOkS u down sc gs (MemE w a)
  = maybe (exprOkS u down sc gs a)
      (\ c -> typedE a && memOk u down sc gs c (bytesOf u down w))
      (slotOff sc a)
exprOkS u down _ gs (RegE r) = readReg u down gs r
exprOkS u down _ _ (Const _ _) = True
exprOkS u down sc gs (Bin _ a b)
  = exprOkS u down sc gs a && exprOkS u down sc gs b
exprOkS u down sc gs (Shift _ a b)
  = exprOkS u down sc gs a && exprOkS u down sc gs b
exprOkS u down sc gs (Rel _ a b)
  = exprOkS u down sc gs a && exprOkS u down sc gs b
exprOkS u down sc gs (Logic _ a b)
  = exprOkS u down sc gs a && exprOkS u down sc gs b
exprOkS u down sc gs (Not a) = exprOkS u down sc gs a
exprOkS u down sc gs (Un _ a) = exprOkS u down sc gs a
exprOkS u down sc gs (ZExt _ a) = exprOkS u down sc gs a
exprOkS u down sc gs (SExt _ a) = exprOkS u down sc gs a
exprOkS u down sc gs (Trunc _ a) = exprOkS u down sc gs a
exprOkS u down sc gs (Sel c a b)
  = exprOkS u down sc gs c &&
      exprOkS u down sc gs a && exprOkS u down sc gs b
exprOkS u down _ _ (Unk _ _) = True

addrOkS ::
        Integer -> Bool -> SpCfg -> [Region] -> Expr -> Expr -> Bool
addrOkS u down sc gs a e
  = maybe (exprOkS u down sc gs a)
      (\ c ->
         typedE a && memOk u down sc gs c (bytesOf u down (widthOf e)))
      (slotOff sc a)

depthAt :: Integer -> Bool -> [Region] -> Expr -> Bool
depthAt u down _ (Const _ _) = True
depthAt u down _ (RegE _) = False
depthAt u down _ (MemE _ _) = False
depthAt u down _ (Bin _ _ _) = False
depthAt u down _ (Shift _ _ _) = False
depthAt u down _ (Rel _ _ _) = False
depthAt u down _ (Logic _ _ _) = False
depthAt u down _ (Not _) = False
depthAt u down _ (Un _ _) = False
depthAt u down _ (ZExt _ _) = False
depthAt u down _ (SExt _ _) = False
depthAt u down _ (Trunc _ _) = False
depthAt u down _ (Sel _ _ _) = False
depthAt u down _ (Unk _ _) = False

depthOk :: Integer -> Bool -> [Region] -> Arg -> Bool
depthOk u down gs x
  = if (Prelude.==) (regName (argReg x)) "@sp" then
      depthAt u down gs (argVal x) else True

argOkS :: Integer -> Bool -> SpCfg -> [Region] -> Arg -> Bool
argOkS u down sc gs x
  = depthOk u down gs x &&
      ((Prelude.==) (regName (argReg x)) "@sp" ||
         exprOkS u down sc gs (argVal x))

argCode :: Integer -> Bool -> [Region] -> Arg -> Bool
argCode u down gs x = codeReg u down gs (argReg x)

resCode :: Integer -> Bool -> [Region] -> Res -> Bool
resCode u down gs r
  = plainReg u down gs (resVar r) && plainReg u down gs (resReg r)

stkAt :: Integer -> Bool -> SpCfg -> Integer -> Bool
stkAt u down sc m
  = maybe False (\ c -> (==) c m) (slotOff sc (spPlus u down sc m))

stkOk ::
      Integer ->
        Bool ->
          SpCfg -> [Region] -> FrameIO -> Expr -> Conv -> [Arg] -> Bool
stkOk u down sc gs so t c xs
  = maybe True
      (\ k ->
         all
           (\ cr ->
              stkAt u down sc (fst cr) &&
                accessOk u down gs (fst cr) (bytesOf u down (regW (snd cr))))
           (fiStk so t c k))
      (depthOf u down xs)

stmtOkS ::
        Integer -> Bool -> SpCfg -> [Region] -> FrameIO -> Stmt -> Bool
stmtOkS u down sc gs _ (Store a e)
  = addrOkS u down sc gs a e && typedE e && exprOkS u down sc gs e
stmtOkS u down sc gs _ (Assign r e)
  = plainReg u down gs r && exprOkS u down sc gs e
stmtOkS u down sc gs so (Call t c xs rs)
  = exprOkS u down sc gs t &&
      all (argOkS u down sc gs) (xs ++ stkArgs u down sc so t c xs) &&
        all (resCode u down gs) rs &&
          stkOk u down sc gs so t c xs && gotOk u down gs so t c xs
stmtOkS u down sc gs _ (IfGoto c _) = exprOkS u down sc gs c
stmtOkS u down sc gs _ (Switch e _) = exprOkS u down sc gs e
stmtOkS u down _ _ _ Ret = True
stmtOkS u down _ _ _ (Goto _) = True
stmtOkS u down _ _ _ (Intrinsic _) = True
stmtOkS u down _ _ _ (Comment _) = True
stmtOkS u down _ _ _ (Todo _ _) = True

blockOkS ::
         Integer -> Bool -> SpCfg -> [Region] -> FrameIO -> Block -> Bool
blockOkS u down sc gs so b
  = all (stmtOkS u down sc gs so) (bStmts b) &&
      all (exprOkS u down sc gs)
        (termExprs (leafT u down sc (fiLeaves so) (bTerm b)))

regionsApart :: Integer -> Bool -> [Region] -> Bool
regionsApart u down [] = True
regionsApart u down (g : gs)
  = all
      (\ h ->
         apart u down (rgOff h) (bytesOf u down (rgW h)) g &&
           not ((Prelude.==) (rgName h) (rgName g)))
      gs
      && regionsApart u down gs

regionsOk :: Integer -> Bool -> [Block] -> [Region] -> Bool
regionsOk u down bs gs
  = regionsApart u down gs &&
      all
        (\ g ->
           (<) 0 (bytesOf u down (rgW g)) &&
             not ((Prelude.==) (rgName g) sp0Name) &&
               not
                 (elem (rgName g) (map (\ r -> regName r) (concatMap regsIn bs))))
        gs

deadAt :: Integer -> Bool -> FrameIO -> Integer -> [String]
deadAt u down so a = maybe [] id (lookup a (fiDead so))

liveAt ::
       Integer ->
         Bool -> [Region] -> [String] -> Integer -> Integer -> Bool
liveAt u down gs ds c n
  = maybe True (\ g -> not (elem (rgName g) ds))
      (regionAt u down gs c n)

readsLive ::
          Integer -> Bool -> SpCfg -> [Region] -> [String] -> Expr -> Bool
readsLive u down sc gs ds (MemE w a)
  = maybe (readsLive u down sc gs ds a)
      (\ c -> liveAt u down gs ds c (bytesOf u down w))
      (slotOff sc a)
readsLive u down _ _ _ (RegE _) = True
readsLive u down _ _ _ (Const _ _) = True
readsLive u down sc gs ds (Bin _ a b)
  = readsLive u down sc gs ds a && readsLive u down sc gs ds b
readsLive u down sc gs ds (Shift _ a b)
  = readsLive u down sc gs ds a && readsLive u down sc gs ds b
readsLive u down sc gs ds (Rel _ a b)
  = readsLive u down sc gs ds a && readsLive u down sc gs ds b
readsLive u down sc gs ds (Logic _ a b)
  = readsLive u down sc gs ds a && readsLive u down sc gs ds b
readsLive u down sc gs ds (Not a) = readsLive u down sc gs ds a
readsLive u down sc gs ds (Un _ a) = readsLive u down sc gs ds a
readsLive u down sc gs ds (ZExt _ a) = readsLive u down sc gs ds a
readsLive u down sc gs ds (SExt _ a) = readsLive u down sc gs ds a
readsLive u down sc gs ds (Trunc _ a) = readsLive u down sc gs ds a
readsLive u down sc gs ds (Sel c a b)
  = readsLive u down sc gs ds c &&
      readsLive u down sc gs ds a && readsLive u down sc gs ds b
readsLive u down _ _ _ (Unk _ _) = True

storeLive ::
          Integer ->
            Bool -> SpCfg -> [Region] -> [String] -> Expr -> Expr -> Bool
storeLive u down sc gs ds a e
  = maybe (readsLive u down sc gs ds a)
      (\ c ->
         maybe True
           (\ g -> eqW (widthOf e) (rgW g) || not (elem (rgName g) ds))
           (regionAt u down gs c (bytesOf u down (widthOf e))))
      (slotOff sc a)
      && readsLive u down sc gs ds e

calleeSide :: Integer -> Bool -> Integer -> Region -> Bool
calleeSide u down k g
  = if down then (<) (rgOff g) k else (<) k (rgEnd u down g)

slotRegions ::
            Integer ->
              Bool -> [Region] -> FrameIO -> Expr -> Conv -> [Arg] -> [String]
slotRegions u down gs so t c xs
  = maybe []
      (\ k ->
         map (\ r -> rgName r)
           (filter
              (\ g ->
                 any
                   (\ cr ->
                      not (apart u down (fst cr) (bytesOf u down (regW (snd cr))) g))
                   (fiStk so t c k)
                   || calleeSide u down k g)
              gs))
      (depthOf u down xs)

dropName :: Integer -> Bool -> String -> [String] -> [String]
dropName u down n ds = filter (\ m -> not ((Prelude.==) m n)) ds

dropAll :: Integer -> Bool -> [String] -> [String] -> [String]
dropAll u down [] ds = ds
dropAll u down (n : ns) ds
  = dropAll u down ns (dropName u down n ds)

deadStore ::
          Integer ->
            Bool -> SpCfg -> [Region] -> [String] -> Expr -> Expr -> [String]
deadStore u down sc gs ds a e
  = maybe ds
      (\ c ->
         maybe ds
           (\ g ->
              if eqW (widthOf e) (rgW g) then dropName u down (rgName g) ds else
                ds)
           (regionAt u down gs c (bytesOf u down (widthOf e))))
      (slotOff sc a)

slotDead ::
         Integer ->
           Bool ->
             SpCfg -> [Region] -> FrameIO -> [String] -> Stmt -> [String]
slotDead u down sc gs _ ds (Store a e)
  = deadStore u down sc gs ds a e
slotDead u down _ gs so ds (Call t c xs _)
  = dropAll u down
      (map (\ x -> regName (resVar x)) (gotRes u down gs so t c xs))
      (ds ++ slotRegions u down gs so t c xs)
slotDead u down _ _ _ ds (Assign _ _) = ds
slotDead u down _ _ _ ds (IfGoto _ _) = ds
slotDead u down _ _ _ ds (Switch _ _) = ds
slotDead u down _ _ _ ds Ret = ds
slotDead u down _ _ _ ds (Goto _) = ds
slotDead u down _ _ _ ds (Intrinsic _) = ds
slotDead u down _ _ _ ds (Comment _) = ds
slotDead u down _ _ _ ds (Todo _ _) = ds

stmtLive ::
         Integer ->
           Bool -> SpCfg -> [Region] -> FrameIO -> [String] -> Stmt -> Bool
stmtLive u down sc gs _ ds (Store a e)
  = storeLive u down sc gs ds a e
stmtLive u down sc gs _ ds (Assign _ e)
  = readsLive u down sc gs ds e
stmtLive u down sc gs so ds (Call t c xs _)
  = readsLive u down sc gs ds t &&
      all (\ x -> readsLive u down sc gs ds (argVal x))
        (xs ++ stkArgs u down sc so t c xs)
stmtLive u down sc gs _ ds (IfGoto c _)
  = readsLive u down sc gs ds c
stmtLive u down sc gs _ ds (Switch e _)
  = readsLive u down sc gs ds e
stmtLive u down _ _ _ _ Ret = True
stmtLive u down _ _ _ _ (Goto _) = True
stmtLive u down _ _ _ _ (Intrinsic _) = True
stmtLive u down _ _ _ _ (Comment _) = True
stmtLive u down _ _ _ _ (Todo _ _) = True

subsetS :: Integer -> Bool -> [String] -> [String] -> Bool
subsetS u down ds es = all (\ n -> elem n es) ds

liveRun ::
        Integer ->
          Bool ->
            SpCfg -> [Region] -> FrameIO -> [String] -> [Stmt] -> Term -> Bool
liveRun u down sc gs so ds [] t
  = all (readsLive u down sc gs ds)
      (termExprs (leafT u down sc (fiLeaves so) t))
      && all (\ a -> subsetS u down ds (deadAt u down so a)) (succsOf t)
liveRun u down sc gs so ds (s : ss) t
  = stmtLive u down sc gs so ds s &&
      liveRun u down sc gs so (slotDead u down sc gs so ds s) ss t

blockLive ::
          Integer -> Bool -> SpCfg -> [Region] -> FrameIO -> Block -> Bool
blockLive u down sc gs so b
  = liveRun u down sc gs so (deadAt u down so (bStart b)) (bStmts b)
      (bTerm b)

localAt :: Integer -> Bool -> Integer -> Integer -> Bool
localAt u down c n = if down then (<=) ((+) c n) 0 else (<=) 0 c

ownAt ::
      Integer ->
        Bool -> FrameIO -> [Region] -> Integer -> Integer -> Bool
ownAt u down so gs c n
  = localAt u down c n ||
      maybe False
        (\ g ->
           any (\ cw -> (==) (fst cw) (rgOff g) && eqW (snd cw) (rgW g))
             (fiOwn so))
        (regionAt u down gs c n)

ownAcc ::
       Integer ->
         Bool -> SpCfg -> FrameIO -> [Region] -> Integer -> Integer -> Bool
ownAcc u down sc so gs c n
  = ownAt u down so gs c n ||
      scShared sc && maybe True (\ _ -> False) (regionAt u down gs c n)

ownE ::
     Integer -> Bool -> SpCfg -> [Region] -> FrameIO -> Expr -> Bool
ownE u down sc gs so (MemE w a)
  = maybe (ownE u down sc gs so a)
      (\ c -> ownAcc u down sc so gs c (bytesOf u down w))
      (slotOff sc a)
ownE u down _ _ _ (RegE _) = True
ownE u down _ _ _ (Const _ _) = True
ownE u down sc gs so (Bin _ a b)
  = ownE u down sc gs so a && ownE u down sc gs so b
ownE u down sc gs so (Shift _ a b)
  = ownE u down sc gs so a && ownE u down sc gs so b
ownE u down sc gs so (Rel _ a b)
  = ownE u down sc gs so a && ownE u down sc gs so b
ownE u down sc gs so (Logic _ a b)
  = ownE u down sc gs so a && ownE u down sc gs so b
ownE u down sc gs so (Not a) = ownE u down sc gs so a
ownE u down sc gs so (Un _ a) = ownE u down sc gs so a
ownE u down sc gs so (ZExt _ a) = ownE u down sc gs so a
ownE u down sc gs so (SExt _ a) = ownE u down sc gs so a
ownE u down sc gs so (Trunc _ a) = ownE u down sc gs so a
ownE u down sc gs so (Sel c a b)
  = ownE u down sc gs so c &&
      ownE u down sc gs so a && ownE u down sc gs so b
ownE u down _ _ _ (Unk _ _) = True

stmtOwn ::
        Integer -> Bool -> SpCfg -> [Region] -> FrameIO -> Stmt -> Bool
stmtOwn u down sc gs so (Store a e)
  = maybe (ownE u down sc gs so a)
      (\ c -> ownAcc u down sc so gs c (bytesOf u down (widthOf e)))
      (slotOff sc a)
      && ownE u down sc gs so e
stmtOwn u down sc gs so (Assign _ e) = ownE u down sc gs so e
stmtOwn u down sc gs so (Call t c xs _)
  = ownE u down sc gs so t &&
      all (\ x -> ownE u down sc gs so (argVal x))
        (xs ++ stkArgs u down sc so t c xs)
stmtOwn u down sc gs so (IfGoto c _) = ownE u down sc gs so c
stmtOwn u down sc gs so (Switch e _) = ownE u down sc gs so e
stmtOwn u down _ _ _ Ret = True
stmtOwn u down _ _ _ (Goto _) = True
stmtOwn u down _ _ _ (Intrinsic _) = True
stmtOwn u down _ _ _ (Comment _) = True
stmtOwn u down _ _ _ (Todo _ _) = True

blockOwn ::
         Integer -> Bool -> SpCfg -> [Region] -> FrameIO -> Block -> Bool
blockOwn u down sc gs so b
  = all (stmtOwn u down sc gs so) (bStmts b) &&
      all (ownE u down sc gs so)
        (termExprs (leafT u down sc (fiLeaves so) (bTerm b)))

leavesOk :: Integer -> Bool -> FrameIO -> Bool
leavesOk u down so
  = all (\ l -> isSlot (regName (snd l))) (fiLeaves so)

ownRegs :: Integer -> Bool -> FrameIO -> [Region] -> Bool
ownRegs u down so gs
  = all
      (\ g ->
         localAt u down (rgOff g) (bytesOf u down (rgW g)) ||
           any (\ cw -> (==) (fst cw) (rgOff g) && eqW (snd cw) (rgW g))
             (fiOwn so))
      gs

regionsLinked :: Integer -> Bool -> FrameIO -> [Region] -> Bool
regionsLinked u down so gs
  = all
      (\ g ->
         maybe True (\ o -> (==) o (rgOff g)) (nameOff (rgName g)) &&
           ownAt u down so gs (rgOff g) (bytesOf u down (rgW g)))
      gs

slotsOk ::
        Integer -> Bool -> SpCfg -> [Region] -> FrameIO -> [Block] -> Bool
slotsOk u down sc gs so bs
  = regionsOk u down bs gs &&
      all (blockOkS u down sc gs so) bs &&
        all (blockLive u down sc gs so) bs &&
          all (blockOwn u down sc gs so) bs &&
            leavesOk u down so &&
              ownRegs u down so gs && regionsLinked u down so gs

slotsRewrite ::
             Integer ->
               Bool -> SpCfg -> [Region] -> FrameIO -> [Block] -> Maybe [Block]
slotsRewrite u down sc gs so bs
  = if slotsOk u down sc gs so bs then
      Just (map (slotBlock u down sc gs so) bs) else Nothing

reachedOk ::
          Integer ->
            Bool ->
              [(Integer, [Integer])] ->
                [Integer] -> [Integer] -> [Integer] -> Bool
reachedOk u down calls indirect pointed reached
  = all
      (\ fc ->
         elem (fst fc) reached ||
           not (any (\ g -> elem g reached) (snd fc)))
      calls
      &&
      (not (any (\ g -> elem g reached) pointed) ||
         all (\ f -> elem f reached) indirect)

calleeBase ::
           Integer -> Bool -> (Conv -> Integer) -> Integer -> Conv -> Integer
calleeBase u down push k c
  = if down then (-) k (push c) else (+) k (push c)

slotName1 ::
          Integer ->
            Bool ->
              (Conv -> Integer) -> Integer -> Conv -> (Integer, Reg) -> Bool
slotName1 u down push k c oc
  = maybe False
      (\ n -> (==) n ((-) (fst oc) (calleeBase u down push k c)))
      (nameOff (regName (snd oc)))

coversOwn ::
          Integer -> Bool -> [(Integer, Reg)] -> (Integer, W) -> Bool
coversOwn u down ps cw
  = any
      (\ oc ->
         (Prelude.==) (nameOff (regName (snd oc))) (Just (fst cw)) &&
           eqW (regW (snd oc)) (snd cw))
      ps

callTargets :: Integer -> Bool -> [Integer] -> Expr -> [Integer]
callTargets u down _ (Const _ v) = [v]
callTargets u down pointed _ = pointed

offsetsUniq :: Integer -> Bool -> [(Integer, Reg)] -> Bool
offsetsUniq u down [] = True
offsetsUniq u down (cr : crs)
  = not (any (\ x -> (==) (fst x) (fst cr)) crs) &&
      offsetsUniq u down crs

ptrOk ::
      Integer -> Bool -> [Integer] -> (Integer -> Bool) -> Expr -> Bool
ptrOk u down _ _ (Const _ _) = True
ptrOk u down pointed isC2 _ = not (any isC2 pointed)

slotFits ::
         Integer ->
           Bool ->
             (Conv -> Integer) -> Integer -> Conv -> (Integer, Reg) -> Bool
slotFits u down push k c cr
  = (<) 0 (bytesOf u down (regW (snd cr))) &&
      (<=) 0 (push c) &&
        if down then (<) ((+) ((-) (fst cr) k) (push c)) 1048576 else
          (<=) ((-) ((+) k (push c)) (fst cr)) 1048576

noOwnCall ::
          Integer ->
            Bool -> [Integer] -> (Integer -> [(Integer, W)]) -> Expr -> Bool
noOwnCall u down pointed own t
  = all (\ e -> null (own e)) (callTargets u down pointed t)

slotSide :: Integer -> Bool -> Integer -> (Integer, Reg) -> Bool
slotSide u down k cr
  = if down then (<=) k (fst cr) else
      (<=) ((+) (fst cr) (bytesOf u down (regW (snd cr)))) k

callSlotsOk ::
            Integer ->
              Bool ->
                (Conv -> Integer) ->
                  [Integer] ->
                    (Integer -> [(Integer, W)]) ->
                      (Integer -> Bool) -> FrameIO -> Expr -> Conv -> Integer -> Bool
callSlotsOk u down push pointed own isC2 so t c k
  = all (slotName1 u down push k c)
      (fiStk so t c k ++ fiGot so t c k)
      &&
      null (fiGot so t c k) &&
        all (slotSide u down k) (fiStk so t c k) &&
          all (slotFits u down push k c) (fiStk so t c k) &&
            offsetsUniq u down (fiStk so t c k) &&
              (null (fiStk so t c k) || ptrOk u down pointed isC2 t) &&
                all
                  (\ e ->
                     all (coversOwn u down (fiStk so t c k ++ fiGot so t c k)) (own e))
                  (callTargets u down pointed t)

noStkArgs :: Integer -> Bool -> [Arg] -> Bool
noStkArgs u down xs
  = all (\ x -> not (isJust (nameOff (regName (argReg x))))) xs

stmtSlotsOk ::
            Integer ->
              Bool ->
                (Conv -> Integer) ->
                  [Integer] ->
                    (Integer -> [(Integer, W)]) ->
                      (Integer -> Bool) -> FrameIO -> Stmt -> Bool
stmtSlotsOk u down push pointed own isC2 so (Call t c xs _)
  = noStkArgs u down xs &&
      maybe (noOwnCall u down pointed own t)
        (callSlotsOk u down push pointed own isC2 so t c)
        (depthOf u down xs)
stmtSlotsOk u down _ _ _ _ _ (Assign _ _) = True
stmtSlotsOk u down _ _ _ _ _ (Store _ _) = True
stmtSlotsOk u down _ _ _ _ _ (IfGoto _ _) = True
stmtSlotsOk u down _ _ _ _ _ (Switch _ _) = True
stmtSlotsOk u down _ _ _ _ _ Ret = True
stmtSlotsOk u down _ _ _ _ _ (Goto _) = True
stmtSlotsOk u down _ _ _ _ _ (Intrinsic _) = True
stmtSlotsOk u down _ _ _ _ _ (Comment _) = True
stmtSlotsOk u down _ _ _ _ _ (Todo _ _) = True

callerSlotsOk ::
              Integer ->
                Bool ->
                  (Conv -> Integer) ->
                    [Integer] ->
                      (Integer -> [(Integer, W)]) ->
                        (Integer -> Bool) -> FrameIO -> [Block] -> Bool
callerSlotsOk u down push pointed own isC2 so bs
  = all
      (\ b ->
         all (stmtSlotsOk u down push pointed own isC2 so) (bStmts b))
      bs

linkOk ::
       Integer ->
         Bool ->
           (Conv -> Integer) ->
             [Integer] ->
               (Integer -> [(Integer, W)]) ->
                 (Integer -> Bool) -> [Region] -> FrameIO -> [Block] -> Bool
linkOk u down push pointed own isC2 gs so bs
  = callerSlotsOk u down push pointed own isC2 so bs &&
      regionsLinked u down so gs

blockAt :: Integer -> Bool -> [Block] -> Integer -> Bool
blockAt u down bs a = memberM a (byAddr bs)

termIn :: Integer -> Bool -> [Block] -> Term -> Bool
termIn u down bs (TFall n) = blockAt u down bs n
termIn u down bs (TGoto g) = blockAt u down bs g
termIn u down bs (TIf _ g n)
  = blockAt u down bs g && blockAt u down bs n
termIn u down bs (TSwitch _ (MkCases arms other))
  = all (\ a -> blockAt u down bs (snd a)) arms &&
      maybe True (blockAt u down bs) other
termIn u down _ (TRet _) = True
termIn u down _ TEnd = True

closedOk :: Integer -> Bool -> Integer -> [Block] -> Bool
closedOk u down entry bs
  = blockAt u down bs entry &&
      all (\ b -> termIn u down bs (bTerm b)) bs

termTo ::
       Integer -> Bool -> (Integer -> Bool) -> [Block] -> Term -> Bool
termTo u down ok bs (TFall n) = blockAt u down bs n || ok n
termTo u down ok bs (TGoto g) = blockAt u down bs g || ok g
termTo u down ok bs (TIf _ g n)
  = (blockAt u down bs g || ok g) && (blockAt u down bs n || ok n)
termTo u down ok bs (TSwitch _ (MkCases arms other))
  = all (\ a -> blockAt u down bs (snd a) || ok (snd a)) arms &&
      maybe True (\ o -> blockAt u down bs o || ok o) other
termTo u down _ _ (TRet _) = True
termTo u down _ _ TEnd = True

closedTo ::
         Integer -> Bool -> (Integer -> Bool) -> Integer -> [Block] -> Bool
closedTo u down ok entry bs
  = blockAt u down bs entry &&
      all (\ b -> termTo u down ok bs (bTerm b)) bs

termTargets :: Integer -> Bool -> Term -> [Integer]
termTargets u down (TFall n) = [n]
termTargets u down (TGoto g) = [g]
termTargets u down (TIf _ g n) = [g, n]
termTargets u down (TSwitch _ (MkCases arms other))
  = map (\ r -> snd r) arms ++ maybe [] (\ o -> [o]) other
termTargets u down (TRet _) = []
termTargets u down TEnd = []

outTargets :: Integer -> Bool -> Integer -> [Block] -> [Integer]
outTargets u down entry bs
  = filter (\ a -> not (blockAt u down bs a))
      (entry : concatMap (\ b -> termTargets u down (bTerm b)) bs)

progKeys :: Integer -> Bool -> [ProgFn] -> [Integer]
progKeys u down fs = map (\ r -> fst r) fs

lookupFn ::
         Integer ->
           Bool ->
             Integer -> [ProgFn] -> Maybe ([Block], Maybe ([Region], FrameIO))
lookupFn u down _ [] = Nothing
lookupFn u down e (f : fs)
  = if (Prelude.==) (fst f) e then Just (snd f) else
      lookupFn u down e fs

ownOf :: Integer -> Bool -> [ProgFn] -> Integer -> [(Integer, W)]
ownOf u down fs e
  = maybe [] (\ p -> maybe [] (\ gso -> fiOwn (snd gso)) (snd p))
      (lookupFn u down e fs)

isC2Of :: Integer -> Bool -> [ProgFn] -> Integer -> Bool
isC2Of u down fs e
  = maybe False (\ p -> not (isJust (snd p))) (lookupFn u down e fs)

outOk :: Integer -> Bool -> [ProgFn] -> ProgFn -> Integer -> Bool
outOk u down fs f a
  = not (isJust (snd (snd f))) && isC2Of u down fs a

targetOk :: Integer -> Bool -> Expr -> Bool
targetOk u down (Const w v) = (Prelude.==) (mod2I (bitsI w) v) v
targetOk u down _ = True

stmtTargetOk :: Integer -> Bool -> Stmt -> Bool
stmtTargetOk u down (Call t _ _ _) = targetOk u down t
stmtTargetOk u down _ = True

stmtNoOwn ::
          Integer ->
            Bool -> [Integer] -> (Integer -> [(Integer, W)]) -> Stmt -> Bool
stmtNoOwn u down pointed own (Call t _ _ _)
  = noOwnCall u down pointed own t
stmtNoOwn u down _ _ _ = True

regionNames :: Integer -> Bool -> [ProgFn] -> [String]
regionNames u down fs
  = concatMap
      (\ f ->
         maybe [] (\ gso -> map (\ r -> rgName r) (fst gso)) (snd (snd f)))
      fs

stmtArgsFresh :: Integer -> Bool -> [String] -> Stmt -> Bool
stmtArgsFresh u down ns (Call _ _ xs _)
  = all (\ a -> not (elem (regName (argReg a)) ns)) xs
stmtArgsFresh u down _ _ = True

fnSlotsOk ::
          Integer -> Bool -> (Conv -> Integer) -> [ProgFn] -> ProgFn -> Bool
fnSlotsOk u down push fs f
  = closedTo u down (outOk u down fs f) (fst f) (fst (snd f)) &&
      all
        (\ b ->
           all (stmtArgsFresh u down (regionNames u down fs)) (bStmts b))
        (fst (snd f))
        &&
        all (\ b -> all (stmtTargetOk u down) (bStmts b)) (fst (snd f)) &&
          maybe
            (all
               (\ b ->
                  all (stmtNoOwn u down (progKeys u down fs) (ownOf u down fs))
                    (bStmts b))
               (fst (snd f)))
            (\ gso ->
               linkOk u down push (progKeys u down fs) (ownOf u down fs)
                 (isC2Of u down fs)
                 (fst gso)
                 (snd gso)
                 (fst (snd f)))
            (snd (snd f))

distinctI :: Integer -> Bool -> [Integer] -> Bool
distinctI u down [] = True
distinctI u down (x : xs) = not (elem x xs) && distinctI u down xs

namesClean :: Integer -> Bool -> [String] -> Bool
namesClean u down ns = all (\ n -> not (isSlot n)) ns

regionsFresh :: Integer -> Bool -> [String] -> [Region] -> Bool
regionsFresh u down ns gs
  = all (\ g -> not (elem (rgName g) ns)) gs

fnNamesOk :: Integer -> Bool -> [String] -> ProgFn -> Bool
fnNamesOk u down ns f
  = maybe True (\ gso -> regionsFresh u down ns (fst gso))
      (snd (snd f))

progSlotsOk ::
            Integer ->
              Bool -> (Conv -> Integer) -> [String] -> [ProgFn] -> Bool
progSlotsOk u down push ns fs
  = distinctI u down (progKeys u down fs) &&
      all (fnSlotsOk u down push fs) fs &&
        namesClean u down ns && all (fnNamesOk u down ns) fs

escs :: Integer -> Bool -> SpCfg -> Expr -> [Maybe Integer]
escs u down sc e
  = maybe (escSub u down sc e) (\ c -> [Just c]) (slotOff sc e)

escSub :: Integer -> Bool -> SpCfg -> Expr -> [Maybe Integer]
escSub u down sc (MemE _ a)
  = maybe (escs u down sc a) (\ _ -> []) (slotOff sc a)
escSub u down _ (RegE r)
  = if isSp0N u down r then [Nothing] else []
escSub u down _ (Const _ _) = []
escSub u down sc (Bin _ a b) = escs u down sc a ++ escs u down sc b
escSub u down sc (Shift _ a b)
  = escs u down sc a ++ escs u down sc b
escSub u down sc (Rel _ a b) = escs u down sc a ++ escs u down sc b
escSub u down sc (Logic _ a b)
  = escs u down sc a ++ escs u down sc b
escSub u down sc (Not a) = escs u down sc a
escSub u down sc (Un _ a) = escs u down sc a
escSub u down sc (ZExt _ a) = escs u down sc a
escSub u down sc (SExt _ a) = escs u down sc a
escSub u down sc (Trunc _ a) = escs u down sc a
escSub u down sc (Sel c a b)
  = escs u down sc c ++ escs u down sc a ++ escs u down sc b
escSub u down _ (Unk _ _) = []

argEscs :: Integer -> Bool -> SpCfg -> Arg -> [Maybe Integer]
argEscs u down sc x
  = if (Prelude.==) (regName (argReg x)) "@sp" then [] else
      escs u down sc (argVal x)

stmtEscs :: Integer -> Bool -> SpCfg -> Stmt -> [Maybe Integer]
stmtEscs u down sc (Store a e)
  = maybe (escs u down sc a) (\ _ -> []) (slotOff sc a) ++
      escs u down sc e
stmtEscs u down sc (Assign _ e) = escs u down sc e
stmtEscs u down sc (Call t _ xs _)
  = escs u down sc t ++ concatMap (argEscs u down sc) xs
stmtEscs u down sc (IfGoto c _) = escs u down sc c
stmtEscs u down sc (Switch e _) = escs u down sc e
stmtEscs u down _ _ = []

blockEscs :: Integer -> Bool -> SpCfg -> Block -> [Maybe Integer]
blockEscs u down sc b
  = concatMap (stmtEscs u down sc) (bStmts b) ++
      concatMap (escs u down sc) (termExprs (bTerm b))

saveSlots ::
          Integer ->
            Bool ->
              SpCfg ->
                (String -> [String]) ->
                  [String] -> [String] -> [Stmt] -> [(Integer, W)]
saveSlots u down sc ov saved done (Store a (RegE r) : ss)
  = if
      elem (regName r) saved &&
        not (any (\ n -> elem n done) (regName r : ov (regName r)))
      then maybe [] (\ c -> [(c, regW r)]) (slotOff sc a) else []
      ++ saveSlots u down sc ov saved done ss
saveSlots u down sc ov saved done (Assign r _ : ss)
  = saveSlots u down sc ov saved (regName r : done) ss
saveSlots u down sc ov saved done (Call _ _ _ rs : ss)
  = saveSlots u down sc ov saved
      (map (\ x -> regName (resReg x)) rs ++
         map (\ x -> regName (resVar x)) rs ++ done)
      ss
saveSlots u down sc ov saved done (_ : ss)
  = saveSlots u down sc ov saved done ss
saveSlots u down _ _ _ _ [] = []

nextEdge ::
         Integer -> Bool -> [(Integer, W)] -> Integer -> Maybe Integer
nextEdge u down [] h = Nothing
nextEdge u down (cw : hs) h
  = if
      if down then (==) ((+) (fst cw) (bytesOf u down (snd cw))) h else
        (==) (fst cw) h
      then
      Just
        (if down then fst cw else (+) (fst cw) (bytesOf u down (snd cw)))
      else nextEdge u down hs h

growEdge ::
         Integer ->
           Bool -> [(Integer, W)] -> [(Integer, W)] -> Integer -> Integer
growEdge u down hs [] h = h
growEdge u down hs (_ : fs) h
  = maybe h (growEdge u down hs fs) (nextEdge u down hs h)

homeSlots ::
          Integer ->
            Bool ->
              SpCfg ->
                (String -> [String]) ->
                  [String] -> Integer -> [Block] -> [(Integer, W)]
homeSlots u down sc ov args ent bs
  = concatMap
      (\ b ->
         if (==) (bStart b) ent then
           saveSlots u down sc ov args [] (bStmts b) else [])
      bs

homeEdge ::
         Integer ->
           Bool ->
             SpCfg ->
               (String -> [String]) -> [String] -> Integer -> [Block] -> Integer
homeEdge u down sc ov args ent bs
  = growEdge u down (homeSlots u down sc ov args ent bs)
      (homeSlots u down sc ov args ent bs)
      0

escOwnH :: Integer -> Bool -> Integer -> Maybe Integer -> Bool
escOwnH u down h m
  = maybe False (\ c -> if down then (<=) ((+) c 1) h else (<=) h c)
      m

escAbove ::
         Integer ->
           Bool ->
             SpCfg ->
               (String -> [String]) -> [String] -> Integer -> [Block] -> Bool
escAbove u down sc ov args ent bs
  = not
      (all (escOwnH u down (homeEdge u down sc ov args ent bs))
         (concatMap (blockEscs u down sc) bs))

regOf :: Integer -> Bool -> Expr -> Maybe Reg
regOf u down (RegE r) = Just r
regOf u down _ = Nothing

storeSave ::
          Integer ->
            Bool ->
              SpCfg -> [String] -> Integer -> Region -> Integer -> Stmt -> Bool
storeSave u down sc saved ent g at (Store a e)
  = maybe True
      (\ c ->
         apart u down c (bytesOf u down (widthOf e)) g ||
           (==) at ent &&
             (==) c (rgOff g) &&
               eqW (widthOf e) (rgW g) &&
                 maybe False (\ r -> elem (regName r) saved) (regOf u down e))
      (slotOff sc a)
storeSave u down sc _ _ g _ (Call t c xs _) = True
storeSave u down _ _ _ _ _ _ = True

callApart :: Integer -> Bool -> FrameIO -> Region -> Stmt -> Bool
callApart u down so g (Call t c xs _)
  = maybe True
      (\ k ->
         all
           (\ cr -> apart u down (fst cr) (bytesOf u down (regW (snd cr))) g)
           (fiStk so t c k ++ fiGot so t c k))
      (depthOf u down xs)
callApart u down _ _ _ = True

saveRg ::
       Integer ->
         Bool ->
           SpCfg ->
             (String -> [String]) ->
               [String] -> FrameIO -> Integer -> [Block] -> Region -> Bool
saveRg u down sc ov saved so ent bs g
  = ownSide u down (rgOff g) (bytesOf u down (rgW g)) &&
      any (\ cw -> (==) (fst cw) (rgOff g) && eqW (snd cw) (rgW g))
        (concatMap
           (\ b ->
              if (==) (bStart b) ent then
                saveSlots u down sc ov saved [] (bStmts b) else [])
           bs)
        &&
        all
          (\ b ->
             all
               (\ s ->
                  storeSave u down sc saved ent g (bStart b) s &&
                    callApart u down so g s)
               (bStmts b))
          bs

callerSide :: Integer -> Bool -> Region -> Bool
callerSide u down g
  = if down then (<=) 0 (rgOff g) else (<=) (rgEnd u down g) 0

escOkOf ::
        Integer ->
          Bool ->
            SpCfg ->
              (String -> [String]) ->
                [String] ->
                  [String] ->
                    FrameIO ->
                      Integer -> [Block] -> [Region] -> [Maybe Integer] -> Bool
escOkOf u down sc ov saved args so ent bs gs es
  = null es ||
      all
        (maybe (all (saveRg u down sc ov saved so ent bs) gs)
           (\ c -> all (apart u down c 1) gs))
        es
        &&
        all
          (\ g ->
             saveRg u down sc ov saved so ent bs g ||
               callerSide u down g &&
                 all (escOwnH u down (homeEdge u down sc ov args ent bs)) es)
          gs

escOk ::
      Integer ->
        Bool ->
          SpCfg ->
            (String -> [String]) ->
              [String] ->
                [String] -> FrameIO -> Integer -> [Block] -> [Region] -> Bool
escOk u down sc ov saved args so ent bs gs
  = escOkOf u down sc ov saved args so ent bs gs
      (concatMap (blockEscs u down sc) bs)

