module Anamorph.Flow.Frame.Slots where

import           Anamorph.Flow.Cases (typedE)
import           Anamorph.Flow.FixCall (isSlot, nameOff)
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
  , W(W1, W64, W8)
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
import           Anamorph.Prim.GHC (divI, pow2)
import           Data.Maybe (isJust)

data Region = MkRegion{rgOff :: Integer, rgW :: W,
                       rgName :: String}

rgVar :: Region -> Reg
rgVar g = MkReg (rgName g) (rgW g)

bytesOf :: W -> Integer
bytesOf W1 = 0
bytesOf w = divI (bitsI w) 8

rgEnd :: Region -> Integer
rgEnd g = (+) (rgOff g) (bytesOf (rgW g))

inside :: Integer -> Integer -> Region -> Bool
inside c n g = (<=) (rgOff g) c && (<=) ((+) c n) (rgEnd g)

apart :: Integer -> Integer -> Region -> Bool
apart c n g = (<=) ((+) c n) (rgOff g) || (<=) (rgEnd g) c

regionAt :: [Region] -> Integer -> Integer -> Maybe Region
regionAt [] _ _ = Nothing
regionAt (g : gs) c n
  = if inside c n g then Just g else regionAt gs c n

shiftBy :: Integer -> Expr -> Expr
shiftBy sh x = if (==) sh 0 then x else Shift Shr x (Const W8 sh)

fitTo :: W -> W -> Expr -> Expr
fitTo w v x = if eqW w v then x else Trunc w x

loadOf :: Region -> W -> Integer -> Expr
loadOf g w c
  = fitTo w (rgW g)
      (shiftBy ((*) ((-) c (rgOff g)) 8) (RegE (rgVar g)))

loadAt :: SpCfg -> [Region] -> W -> Expr -> Maybe Expr
loadAt sc gs w a
  = maybe Nothing
      (\ c ->
         maybe Nothing (\ g -> Just (loadOf g w c))
           (regionAt gs c (bytesOf w)))
      (slotOff sc a)

loadNode :: SpCfg -> [Region] -> Expr -> Expr
loadNode sc gs (MemE w a) = maybe (MemE w a) id (loadAt sc gs w a)
loadNode _ _ (Const w k) = Const w k
loadNode _ _ (RegE r) = RegE r
loadNode _ _ (Bin o a b) = Bin o a b
loadNode _ _ (Shift o a b) = Shift o a b
loadNode _ _ (Rel o a b) = Rel o a b
loadNode _ _ (Logic o a b) = Logic o a b
loadNode _ _ (Not a) = Not a
loadNode _ _ (Un o a) = Un o a
loadNode _ _ (ZExt w a) = ZExt w a
loadNode _ _ (SExt w a) = SExt w a
loadNode _ _ (Trunc w a) = Trunc w a
loadNode _ _ (Sel c a b) = Sel c a b
loadNode _ _ (Unk w t) = Unk w t

loads :: SpCfg -> [Region] -> Expr -> Expr
loads sc gs e = mapE (loadNode sc gs) e

shiftUp :: Integer -> Expr -> Expr
shiftUp sh x = if (==) sh 0 then x else Shift Shl x (Const W8 sh)

merged :: Region -> Integer -> Expr -> Expr
merged g sh e
  = if eqW (widthOf e) (rgW g) then e else
      Bin Or
        (Bin And (RegE (rgVar g))
           (Const (rgW g)
              (keepOf ((-) (pow2 (bitsI (rgW g))) 1)
                 [(sh, MkReg "" (widthOf e))])))
        (shiftUp sh (ZExt (rgW g) e))

storeOf :: Region -> Integer -> Expr -> Stmt
storeOf g c e
  = Assign (rgVar g) (merged g ((*) ((-) c (rgOff g)) 8) e)

storeAtR :: SpCfg -> [Region] -> Expr -> Expr -> Maybe Stmt
storeAtR sc gs a e
  = maybe Nothing
      (\ c ->
         maybe Nothing (\ g -> Just (storeOf g c e))
           (regionAt gs c (bytesOf (widthOf e))))
      (slotOff sc a)

type StkOf = Expr -> Conv -> Integer -> [(Integer, Reg)]

data FrameIO = MkFrameIO{fiStk :: StkOf, fiGot :: StkOf,
                         fiLeaves :: [(Integer, Reg)], fiDead :: [(Integer, [String])],
                         fiOwn :: [(Integer, W)]}

depthW :: W -> Integer -> Maybe Integer
depthW w k
  = if eqW w W64 then Just (signedI (bitsI w) k) else Nothing

depthOf :: [Arg] -> Maybe Integer
depthOf [] = Nothing
depthOf (x : xs)
  = if (Prelude.==) (regName (argReg x)) "@sp" then
      maybe Nothing (\ wk -> depthW (fst wk) (snd wk))
        (constOf (argVal x))
      else depthOf xs

spPlus :: SpCfg -> Integer -> Expr
spPlus sc m
  = Bin Add (RegE (sp0Of sc))
      (Const (regW (scSp sc)) (mod2I (bitsI (regW (scSp sc))) m))

stkArgs :: SpCfg -> FrameIO -> Expr -> Conv -> [Arg] -> [Arg]
stkArgs sc so t c xs
  = maybe []
      (\ k ->
         map
           (\ cr ->
              MkArg (snd cr) (MemE (regW (snd cr)) (spPlus sc (fst cr))))
           (fiStk so t c k))
      (depthOf xs)

slotArg :: SpCfg -> [Region] -> Arg -> Arg
slotArg sc gs a = MkArg (argReg a) (loads sc gs (argVal a))

pick :: Bool -> Region -> Maybe Region -> Maybe Region
pick True g _ = Just g
pick False _ r = r

regionIs :: [Region] -> Integer -> W -> Maybe Region
regionIs [] _ _ = Nothing
regionIs (g : gs) c w
  = pick ((==) (rgOff g) c && eqW (rgW g) w) g (regionIs gs c w)

gotOne :: [Region] -> (Integer, Reg) -> [Res]
gotOne gs cr
  = maybe [] (\ g -> [MkRes (snd cr) (rgVar g)])
      (regionIs gs (fst cr) (regW (snd cr)))

gotAll :: [Region] -> [(Integer, Reg)] -> [Res]
gotAll _ [] = []
gotAll gs (cr : crs) = gotOne gs cr ++ gotAll gs crs

gotRes :: [Region] -> FrameIO -> Expr -> Conv -> [Arg] -> [Res]
gotRes gs so t c xs
  = maybe [] (\ k -> gotAll gs (fiGot so t c k)) (depthOf xs)

gotOk :: [Region] -> FrameIO -> Expr -> Conv -> [Arg] -> Bool
gotOk gs so t c xs
  = maybe True
      (\ k ->
         all (\ cr -> isJust (regionIs gs (fst cr) (regW (snd cr))))
           (fiGot so t c k))
      (depthOf xs)

leafArgs :: SpCfg -> [(Integer, Reg)] -> [Arg]
leafArgs sc ls
  = map
      (\ l -> MkArg (snd l) (MemE (regW (snd l)) (spPlus sc (fst l))))
      ls

leafT :: SpCfg -> [(Integer, Reg)] -> Term -> Term
leafT sc ls (TRet xs) = TRet (xs ++ leafArgs sc ls)
leafT _ _ (TFall a) = TFall a
leafT _ _ (TGoto a) = TGoto a
leafT _ _ (TIf c a b) = TIf c a b
leafT _ _ (TSwitch e k) = TSwitch e k
leafT _ _ TEnd = TEnd

slotStmt :: SpCfg -> [Region] -> FrameIO -> Stmt -> Stmt
slotStmt sc gs _ (Store a e)
  = maybe (Store (loads sc gs a) (loads sc gs e)) id
      (storeAtR sc gs a (loads sc gs e))
slotStmt sc gs _ (Assign r e) = Assign r (loads sc gs e)
slotStmt sc gs so (Call t c xs rs)
  = Call (loads sc gs t) c
      (map (slotArg sc gs) (xs ++ stkArgs sc so t c xs))
      (rs ++ gotRes gs so t c xs)
slotStmt sc gs _ (IfGoto c g) = IfGoto (loads sc gs c) g
slotStmt sc gs _ (Switch e ts) = Switch (loads sc gs e) ts
slotStmt _ _ _ Ret = Ret
slotStmt _ _ _ (Goto g) = Goto g
slotStmt _ _ _ (Intrinsic t) = Intrinsic t
slotStmt _ _ _ (Comment t) = Comment t
slotStmt _ _ _ (Todo t rd) = Todo t rd

slotBlock :: SpCfg -> [Region] -> FrameIO -> Block -> Block
slotBlock sc gs so b
  = MkBlock (bStart b) (map (slotStmt sc gs so) (bStmts b))
      (mapTerm (loads sc gs) (leafT sc (fiLeaves so) (bTerm b)))

isSp0N :: Reg -> Bool
isSp0N r = (Prelude.==) (regName r) sp0Name

codeReg :: [Region] -> Reg -> Bool
codeReg gs r
  = not (isSp0N r) &&
      all (\ g -> not ((Prelude.==) (regName r) (rgName g))) gs

plainReg :: [Region] -> Reg -> Bool
plainReg gs r = codeReg gs r && not (isSlot (regName r))

accessOk :: [Region] -> Integer -> Integer -> Bool
accessOk gs c n = (<) 0 n && isJust (regionAt gs c n)

exprOkS :: SpCfg -> [Region] -> Expr -> Bool
exprOkS sc gs (MemE w a)
  = maybe (exprOkS sc gs a)
      (\ c -> typedE a && accessOk gs c (bytesOf w))
      (slotOff sc a)
exprOkS _ gs (RegE r) = plainReg gs r
exprOkS _ _ (Const _ _) = True
exprOkS sc gs (Bin _ a b) = exprOkS sc gs a && exprOkS sc gs b
exprOkS sc gs (Shift _ a b) = exprOkS sc gs a && exprOkS sc gs b
exprOkS sc gs (Rel _ a b) = exprOkS sc gs a && exprOkS sc gs b
exprOkS sc gs (Logic _ a b) = exprOkS sc gs a && exprOkS sc gs b
exprOkS sc gs (Not a) = exprOkS sc gs a
exprOkS sc gs (Un _ a) = exprOkS sc gs a
exprOkS sc gs (ZExt _ a) = exprOkS sc gs a
exprOkS sc gs (SExt _ a) = exprOkS sc gs a
exprOkS sc gs (Trunc _ a) = exprOkS sc gs a
exprOkS sc gs (Sel c a b)
  = exprOkS sc gs c && exprOkS sc gs a && exprOkS sc gs b
exprOkS _ _ (Unk _ _) = True

addrOkS :: SpCfg -> [Region] -> Expr -> Expr -> Bool
addrOkS sc gs a e
  = maybe (exprOkS sc gs a)
      (\ c -> typedE a && accessOk gs c (bytesOf (widthOf e)))
      (slotOff sc a)

depthAt :: [Region] -> Expr -> Bool
depthAt _ (Const _ _) = True
depthAt _ (RegE _) = False
depthAt _ (MemE _ _) = False
depthAt _ (Bin _ _ _) = False
depthAt _ (Shift _ _ _) = False
depthAt _ (Rel _ _ _) = False
depthAt _ (Logic _ _ _) = False
depthAt _ (Not _) = False
depthAt _ (Un _ _) = False
depthAt _ (ZExt _ _) = False
depthAt _ (SExt _ _) = False
depthAt _ (Trunc _ _) = False
depthAt _ (Sel _ _ _) = False
depthAt _ (Unk _ _) = False

depthOk :: [Region] -> Arg -> Bool
depthOk gs x
  = if (Prelude.==) (regName (argReg x)) "@sp" then
      depthAt gs (argVal x) else True

argOkS :: SpCfg -> [Region] -> Arg -> Bool
argOkS sc gs x
  = depthOk gs x &&
      ((Prelude.==) (regName (argReg x)) "@sp" ||
         exprOkS sc gs (argVal x))

argCode :: [Region] -> Arg -> Bool
argCode gs x = codeReg gs (argReg x)

resCode :: [Region] -> Res -> Bool
resCode gs r = plainReg gs (resVar r) && plainReg gs (resReg r)

stkAt :: SpCfg -> Integer -> Bool
stkAt sc m
  = maybe False (\ c -> (==) c m) (slotOff sc (spPlus sc m))

stkOk :: SpCfg -> FrameIO -> Expr -> Conv -> [Arg] -> Bool
stkOk sc so t c xs
  = maybe True
      (\ k -> all (\ cr -> stkAt sc (fst cr)) (fiStk so t c k))
      (depthOf xs)

stmtOkS :: SpCfg -> [Region] -> FrameIO -> Stmt -> Bool
stmtOkS sc gs _ (Store a e)
  = addrOkS sc gs a e && typedE e && exprOkS sc gs e
stmtOkS sc gs _ (Assign r e) = plainReg gs r && exprOkS sc gs e
stmtOkS sc gs so (Call t c xs rs)
  = exprOkS sc gs t &&
      all (argOkS sc gs) (xs ++ stkArgs sc so t c xs) &&
        all (resCode gs) rs && stkOk sc so t c xs && gotOk gs so t c xs
stmtOkS sc gs _ (IfGoto c _) = exprOkS sc gs c
stmtOkS sc gs _ (Switch e _) = exprOkS sc gs e
stmtOkS _ _ _ Ret = True
stmtOkS _ _ _ (Goto _) = True
stmtOkS _ _ _ (Intrinsic _) = True
stmtOkS _ _ _ (Comment _) = True
stmtOkS _ _ _ (Todo _ _) = True

blockOkS :: SpCfg -> [Region] -> FrameIO -> Block -> Bool
blockOkS sc gs so b
  = all (stmtOkS sc gs so) (bStmts b) &&
      all (exprOkS sc gs) (termExprs (leafT sc (fiLeaves so) (bTerm b)))

regionsApart :: [Region] -> Bool
regionsApart [] = True
regionsApart (g : gs)
  = all
      (\ h ->
         apart (rgOff h) (bytesOf (rgW h)) g &&
           not ((Prelude.==) (rgName h) (rgName g)))
      gs
      && regionsApart gs

regionsOk :: [Block] -> [Region] -> Bool
regionsOk bs gs
  = regionsApart gs &&
      all
        (\ g ->
           (<) 0 (bytesOf (rgW g)) &&
             not ((Prelude.==) (rgName g) sp0Name) &&
               not
                 (elem (rgName g) (map (\ r -> regName r) (concatMap regsIn bs))))
        gs

deadAt :: FrameIO -> Integer -> [String]
deadAt so a = maybe [] id (lookup a (fiDead so))

liveAt :: [Region] -> [String] -> Integer -> Integer -> Bool
liveAt gs ds c n
  = maybe True (\ g -> not (elem (rgName g) ds)) (regionAt gs c n)

readsLive :: SpCfg -> [Region] -> [String] -> Expr -> Bool
readsLive sc gs ds (MemE w a)
  = maybe (readsLive sc gs ds a) (\ c -> liveAt gs ds c (bytesOf w))
      (slotOff sc a)
readsLive _ _ _ (RegE _) = True
readsLive _ _ _ (Const _ _) = True
readsLive sc gs ds (Bin _ a b)
  = readsLive sc gs ds a && readsLive sc gs ds b
readsLive sc gs ds (Shift _ a b)
  = readsLive sc gs ds a && readsLive sc gs ds b
readsLive sc gs ds (Rel _ a b)
  = readsLive sc gs ds a && readsLive sc gs ds b
readsLive sc gs ds (Logic _ a b)
  = readsLive sc gs ds a && readsLive sc gs ds b
readsLive sc gs ds (Not a) = readsLive sc gs ds a
readsLive sc gs ds (Un _ a) = readsLive sc gs ds a
readsLive sc gs ds (ZExt _ a) = readsLive sc gs ds a
readsLive sc gs ds (SExt _ a) = readsLive sc gs ds a
readsLive sc gs ds (Trunc _ a) = readsLive sc gs ds a
readsLive sc gs ds (Sel c a b)
  = readsLive sc gs ds c &&
      readsLive sc gs ds a && readsLive sc gs ds b
readsLive _ _ _ (Unk _ _) = True

storeLive :: SpCfg -> [Region] -> [String] -> Expr -> Expr -> Bool
storeLive sc gs ds a e
  = maybe (readsLive sc gs ds a)
      (\ c ->
         maybe True
           (\ g -> eqW (widthOf e) (rgW g) || not (elem (rgName g) ds))
           (regionAt gs c (bytesOf (widthOf e))))
      (slotOff sc a)
      && readsLive sc gs ds e

slotRegions ::
            [Region] -> FrameIO -> Expr -> Conv -> [Arg] -> [String]
slotRegions gs so t c xs
  = maybe []
      (\ k ->
         map (\ r -> rgName r)
           (filter
              (\ g ->
                 any (\ cr -> not (apart (fst cr) (bytesOf (regW (snd cr))) g))
                   (fiStk so t c k)
                   || (<) (rgOff g) k)
              gs))
      (depthOf xs)

dropName :: String -> [String] -> [String]
dropName n ds = filter (\ m -> not ((Prelude.==) m n)) ds

dropAll :: [String] -> [String] -> [String]
dropAll [] ds = ds
dropAll (n : ns) ds = dropAll ns (dropName n ds)

deadStore ::
          SpCfg -> [Region] -> [String] -> Expr -> Expr -> [String]
deadStore sc gs ds a e
  = maybe ds
      (\ c ->
         maybe ds
           (\ g ->
              if eqW (widthOf e) (rgW g) then dropName (rgName g) ds else ds)
           (regionAt gs c (bytesOf (widthOf e))))
      (slotOff sc a)

slotDead ::
         SpCfg -> [Region] -> FrameIO -> [String] -> Stmt -> [String]
slotDead sc gs _ ds (Store a e) = deadStore sc gs ds a e
slotDead _ gs so ds (Call t c xs _)
  = dropAll (map (\ x -> regName (resVar x)) (gotRes gs so t c xs))
      (ds ++ slotRegions gs so t c xs)
slotDead _ _ _ ds (Assign _ _) = ds
slotDead _ _ _ ds (IfGoto _ _) = ds
slotDead _ _ _ ds (Switch _ _) = ds
slotDead _ _ _ ds Ret = ds
slotDead _ _ _ ds (Goto _) = ds
slotDead _ _ _ ds (Intrinsic _) = ds
slotDead _ _ _ ds (Comment _) = ds
slotDead _ _ _ ds (Todo _ _) = ds

stmtLive ::
         SpCfg -> [Region] -> FrameIO -> [String] -> Stmt -> Bool
stmtLive sc gs _ ds (Store a e) = storeLive sc gs ds a e
stmtLive sc gs _ ds (Assign _ e) = readsLive sc gs ds e
stmtLive sc gs so ds (Call t c xs _)
  = readsLive sc gs ds t &&
      all (\ x -> readsLive sc gs ds (argVal x))
        (xs ++ stkArgs sc so t c xs)
stmtLive sc gs _ ds (IfGoto c _) = readsLive sc gs ds c
stmtLive sc gs _ ds (Switch e _) = readsLive sc gs ds e
stmtLive _ _ _ _ Ret = True
stmtLive _ _ _ _ (Goto _) = True
stmtLive _ _ _ _ (Intrinsic _) = True
stmtLive _ _ _ _ (Comment _) = True
stmtLive _ _ _ _ (Todo _ _) = True

subsetS :: [String] -> [String] -> Bool
subsetS ds es = all (\ n -> elem n es) ds

liveRun ::
        SpCfg -> [Region] -> FrameIO -> [String] -> [Stmt] -> Term -> Bool
liveRun sc gs so ds [] t
  = all (readsLive sc gs ds) (termExprs (leafT sc (fiLeaves so) t))
      && all (\ a -> subsetS ds (deadAt so a)) (succsOf t)
liveRun sc gs so ds (s : ss) t
  = stmtLive sc gs so ds s &&
      liveRun sc gs so (slotDead sc gs so ds s) ss t

blockLive :: SpCfg -> [Region] -> FrameIO -> Block -> Bool
blockLive sc gs so b
  = liveRun sc gs so (deadAt so (bStart b)) (bStmts b) (bTerm b)

ownAt :: FrameIO -> [Region] -> Integer -> Integer -> Bool
ownAt so gs c n
  = (<=) ((+) c n) 0 ||
      maybe False
        (\ g ->
           any (\ cw -> (==) (fst cw) (rgOff g) && eqW (snd cw) (rgW g))
             (fiOwn so))
        (regionAt gs c n)

ownE :: SpCfg -> [Region] -> FrameIO -> Expr -> Bool
ownE sc gs so (MemE w a)
  = maybe (ownE sc gs so a) (\ c -> ownAt so gs c (bytesOf w))
      (slotOff sc a)
ownE _ _ _ (RegE _) = True
ownE _ _ _ (Const _ _) = True
ownE sc gs so (Bin _ a b) = ownE sc gs so a && ownE sc gs so b
ownE sc gs so (Shift _ a b) = ownE sc gs so a && ownE sc gs so b
ownE sc gs so (Rel _ a b) = ownE sc gs so a && ownE sc gs so b
ownE sc gs so (Logic _ a b) = ownE sc gs so a && ownE sc gs so b
ownE sc gs so (Not a) = ownE sc gs so a
ownE sc gs so (Un _ a) = ownE sc gs so a
ownE sc gs so (ZExt _ a) = ownE sc gs so a
ownE sc gs so (SExt _ a) = ownE sc gs so a
ownE sc gs so (Trunc _ a) = ownE sc gs so a
ownE sc gs so (Sel c a b)
  = ownE sc gs so c && ownE sc gs so a && ownE sc gs so b
ownE _ _ _ (Unk _ _) = True

stmtOwn :: SpCfg -> [Region] -> FrameIO -> Stmt -> Bool
stmtOwn sc gs so (Store a e)
  = maybe (ownE sc gs so a)
      (\ c -> ownAt so gs c (bytesOf (widthOf e)))
      (slotOff sc a)
      && ownE sc gs so e
stmtOwn sc gs so (Assign _ e) = ownE sc gs so e
stmtOwn sc gs so (Call t c xs _)
  = ownE sc gs so t &&
      all (\ x -> ownE sc gs so (argVal x)) (xs ++ stkArgs sc so t c xs)
stmtOwn sc gs so (IfGoto c _) = ownE sc gs so c
stmtOwn sc gs so (Switch e _) = ownE sc gs so e
stmtOwn _ _ _ Ret = True
stmtOwn _ _ _ (Goto _) = True
stmtOwn _ _ _ (Intrinsic _) = True
stmtOwn _ _ _ (Comment _) = True
stmtOwn _ _ _ (Todo _ _) = True

blockOwn :: SpCfg -> [Region] -> FrameIO -> Block -> Bool
blockOwn sc gs so b
  = all (stmtOwn sc gs so) (bStmts b) &&
      all (ownE sc gs so) (termExprs (leafT sc (fiLeaves so) (bTerm b)))

leavesOk :: FrameIO -> Bool
leavesOk so = all (\ l -> isSlot (regName (snd l))) (fiLeaves so)

ownRegs :: FrameIO -> [Region] -> Bool
ownRegs so gs
  = all
      (\ g ->
         (<=) (rgEnd g) 0 ||
           any (\ cw -> (==) (fst cw) (rgOff g) && eqW (snd cw) (rgW g))
             (fiOwn so))
      gs

regionsLinked :: FrameIO -> [Region] -> Bool
regionsLinked so gs
  = all
      (\ g ->
         maybe True (\ o -> (==) o (rgOff g)) (nameOff (rgName g)) &&
           ownAt so gs (rgOff g) (bytesOf (rgW g)))
      gs

slotsOk :: SpCfg -> [Region] -> FrameIO -> [Block] -> Bool
slotsOk sc gs so bs
  = regionsOk bs gs &&
      all (blockOkS sc gs so) bs &&
        all (blockLive sc gs so) bs &&
          all (blockOwn sc gs so) bs &&
            leavesOk so && ownRegs so gs && regionsLinked so gs

slotsRewrite ::
             SpCfg -> [Region] -> FrameIO -> [Block] -> Maybe [Block]
slotsRewrite sc gs so bs
  = if slotsOk sc gs so bs then Just (map (slotBlock sc gs so) bs)
      else Nothing

reachedOk ::
          [(Integer, [Integer])] ->
            [Integer] -> [Integer] -> [Integer] -> Bool
reachedOk calls indirect pointed reached
  = all
      (\ fc ->
         elem (fst fc) reached ||
           not (any (\ g -> elem g reached) (snd fc)))
      calls
      &&
      (not (any (\ g -> elem g reached) pointed) ||
         all (\ f -> elem f reached) indirect)

slotName1 ::
          (Conv -> Integer) ->
            Bool -> Integer -> Conv -> (Integer, Reg) -> Bool
slotName1 push down k c oc
  = maybe False
      (\ n ->
         (==) n
           ((-) (fst oc) (if down then (-) k (push c) else (+) k (push c))))
      (nameOff (regName (snd oc)))

coversOwn :: [(Integer, Reg)] -> (Integer, W) -> Bool
coversOwn ps cw
  = any
      (\ oc ->
         (Prelude.==) (nameOff (regName (snd oc))) (Just (fst cw)) &&
           eqW (regW (snd oc)) (snd cw))
      ps

callTargets :: [Integer] -> Expr -> [Integer]
callTargets _ (Const _ v) = [v]
callTargets pointed _ = pointed

offsetsUniq :: [(Integer, Reg)] -> Bool
offsetsUniq [] = True
offsetsUniq (cr : crs)
  = not (any (\ x -> (==) (fst x) (fst cr)) crs) && offsetsUniq crs

ptrOk :: [Integer] -> (Integer -> Bool) -> Expr -> Bool
ptrOk _ _ (Const _ _) = True
ptrOk pointed isC2 _ = not (any isC2 pointed)

slotFits ::
         (Conv -> Integer) -> Integer -> Conv -> (Integer, Reg) -> Bool
slotFits push k c cr
  = not (eqW (regW (snd cr)) W1) &&
      (<=) 0 (push c) && (<) ((+) ((-) (fst cr) k) (push c)) 1048576

noOwnCall ::
          [Integer] -> (Integer -> [(Integer, W)]) -> Expr -> Bool
noOwnCall pointed own t
  = all (\ e -> null (own e)) (callTargets pointed t)

callSlotsOk ::
            (Conv -> Integer) ->
              Bool ->
                [Integer] ->
                  (Integer -> [(Integer, W)]) ->
                    (Integer -> Bool) -> FrameIO -> Expr -> Conv -> Integer -> Bool
callSlotsOk push down pointed own isC2 so t c k
  = all (slotName1 push down k c) (fiStk so t c k ++ fiGot so t c k)
      &&
      null (fiGot so t c k) &&
        all (\ cr -> (<=) k (fst cr)) (fiStk so t c k) &&
          all (slotFits push k c) (fiStk so t c k) &&
            offsetsUniq (fiStk so t c k) &&
              (null (fiStk so t c k) || ptrOk pointed isC2 t) &&
                all
                  (\ e -> all (coversOwn (fiStk so t c k ++ fiGot so t c k)) (own e))
                  (callTargets pointed t)

noStkArgs :: [Arg] -> Bool
noStkArgs xs
  = all (\ x -> not (isJust (nameOff (regName (argReg x))))) xs

stmtSlotsOk ::
            (Conv -> Integer) ->
              Bool ->
                [Integer] ->
                  (Integer -> [(Integer, W)]) ->
                    (Integer -> Bool) -> FrameIO -> Stmt -> Bool
stmtSlotsOk push down pointed own isC2 so (Call t c xs _)
  = noStkArgs xs &&
      maybe (noOwnCall pointed own t)
        (callSlotsOk push down pointed own isC2 so t c)
        (depthOf xs)
stmtSlotsOk _ _ _ _ _ _ (Assign _ _) = True
stmtSlotsOk _ _ _ _ _ _ (Store _ _) = True
stmtSlotsOk _ _ _ _ _ _ (IfGoto _ _) = True
stmtSlotsOk _ _ _ _ _ _ (Switch _ _) = True
stmtSlotsOk _ _ _ _ _ _ Ret = True
stmtSlotsOk _ _ _ _ _ _ (Goto _) = True
stmtSlotsOk _ _ _ _ _ _ (Intrinsic _) = True
stmtSlotsOk _ _ _ _ _ _ (Comment _) = True
stmtSlotsOk _ _ _ _ _ _ (Todo _ _) = True

callerSlotsOk ::
              (Conv -> Integer) ->
                Bool ->
                  [Integer] ->
                    (Integer -> [(Integer, W)]) ->
                      (Integer -> Bool) -> FrameIO -> [Block] -> Bool
callerSlotsOk push down pointed own isC2 so bs
  = all
      (\ b -> all (stmtSlotsOk push down pointed own isC2 so) (bStmts b))
      bs

linkOk ::
       (Conv -> Integer) ->
         Bool ->
           [Integer] ->
             (Integer -> [(Integer, W)]) ->
               (Integer -> Bool) -> [Region] -> FrameIO -> [Block] -> Bool
linkOk push down pointed own isC2 gs so bs
  = callerSlotsOk push down pointed own isC2 so bs &&
      regionsLinked so gs

blockAt :: [Block] -> Integer -> Bool
blockAt bs a = memberM a (byAddr bs)

termIn :: [Block] -> Term -> Bool
termIn bs (TFall n) = blockAt bs n
termIn bs (TGoto g) = blockAt bs g
termIn bs (TIf _ g n) = blockAt bs g && blockAt bs n
termIn bs (TSwitch _ (MkCases arms other))
  = all (\ a -> blockAt bs (snd a)) arms &&
      maybe True (blockAt bs) other
termIn _ (TRet _) = True
termIn _ TEnd = True

closedOk :: Integer -> [Block] -> Bool
closedOk entry bs
  = blockAt bs entry && all (\ b -> termIn bs (bTerm b)) bs

termTo :: (Integer -> Bool) -> [Block] -> Term -> Bool
termTo ok bs (TFall n) = blockAt bs n || ok n
termTo ok bs (TGoto g) = blockAt bs g || ok g
termTo ok bs (TIf _ g n)
  = (blockAt bs g || ok g) && (blockAt bs n || ok n)
termTo ok bs (TSwitch _ (MkCases arms other))
  = all (\ a -> blockAt bs (snd a) || ok (snd a)) arms &&
      maybe True (\ o -> blockAt bs o || ok o) other
termTo _ _ (TRet _) = True
termTo _ _ TEnd = True

closedTo :: (Integer -> Bool) -> Integer -> [Block] -> Bool
closedTo ok entry bs
  = blockAt bs entry && all (\ b -> termTo ok bs (bTerm b)) bs

termTargets :: Term -> [Integer]
termTargets (TFall n) = [n]
termTargets (TGoto g) = [g]
termTargets (TIf _ g n) = [g, n]
termTargets (TSwitch _ (MkCases arms other))
  = map (\ r -> snd r) arms ++ maybe [] (\ o -> [o]) other
termTargets (TRet _) = []
termTargets TEnd = []

outTargets :: Integer -> [Block] -> [Integer]
outTargets entry bs
  = filter (\ a -> not (blockAt bs a))
      (entry : concatMap (\ b -> termTargets (bTerm b)) bs)

type ProgFn = (Integer, ([Block], Maybe ([Region], FrameIO)))

progKeys :: [ProgFn] -> [Integer]
progKeys fs = map (\ r -> fst r) fs

lookupFn ::
         Integer -> [ProgFn] -> Maybe ([Block], Maybe ([Region], FrameIO))
lookupFn _ [] = Nothing
lookupFn e (f : fs)
  = if (Prelude.==) (fst f) e then Just (snd f) else lookupFn e fs

ownOf :: [ProgFn] -> Integer -> [(Integer, W)]
ownOf fs e
  = maybe [] (\ p -> maybe [] (\ gso -> fiOwn (snd gso)) (snd p))
      (lookupFn e fs)

isC2Of :: [ProgFn] -> Integer -> Bool
isC2Of fs e
  = maybe False (\ p -> not (isJust (snd p))) (lookupFn e fs)

outOk :: [ProgFn] -> ProgFn -> Integer -> Bool
outOk fs f a = not (isJust (snd (snd f))) && isC2Of fs a

targetOk :: Expr -> Bool
targetOk (Const w v) = (Prelude.==) (mod2I (bitsI w) v) v
targetOk _ = True

stmtTargetOk :: Stmt -> Bool
stmtTargetOk (Call t _ _ _) = targetOk t
stmtTargetOk _ = True

stmtNoOwn ::
          [Integer] -> (Integer -> [(Integer, W)]) -> Stmt -> Bool
stmtNoOwn pointed own (Call t _ _ _) = noOwnCall pointed own t
stmtNoOwn _ _ _ = True

regionNames :: [ProgFn] -> [String]
regionNames fs
  = concatMap
      (\ f ->
         maybe [] (\ gso -> map (\ r -> rgName r) (fst gso)) (snd (snd f)))
      fs

stmtArgsFresh :: [String] -> Stmt -> Bool
stmtArgsFresh ns (Call _ _ xs _)
  = all (\ a -> not (elem (regName (argReg a)) ns)) xs
stmtArgsFresh _ _ = True

fnSlotsOk :: (Conv -> Integer) -> [ProgFn] -> ProgFn -> Bool
fnSlotsOk push fs f
  = closedTo (outOk fs f) (fst f) (fst (snd f)) &&
      all (\ b -> all (stmtArgsFresh (regionNames fs)) (bStmts b))
        (fst (snd f))
        &&
        all (\ b -> all stmtTargetOk (bStmts b)) (fst (snd f)) &&
          maybe
            (all (\ b -> all (stmtNoOwn (progKeys fs) (ownOf fs)) (bStmts b))
               (fst (snd f)))
            (\ gso ->
               linkOk push True (progKeys fs) (ownOf fs) (isC2Of fs) (fst gso)
                 (snd gso)
                 (fst (snd f)))
            (snd (snd f))

distinctI :: [Integer] -> Bool
distinctI [] = True
distinctI (x : xs) = not (elem x xs) && distinctI xs

namesClean :: [String] -> Bool
namesClean ns = all (\ n -> not (isSlot n)) ns

regionsFresh :: [String] -> [Region] -> Bool
regionsFresh ns gs = all (\ g -> not (elem (rgName g) ns)) gs

fnNamesOk :: [String] -> ProgFn -> Bool
fnNamesOk ns f
  = maybe True (\ gso -> regionsFresh ns (fst gso)) (snd (snd f))

progSlotsOk :: (Conv -> Integer) -> [String] -> [ProgFn] -> Bool
progSlotsOk push ns fs
  = distinctI (progKeys fs) &&
      all (fnSlotsOk push fs) fs &&
        namesClean ns && all (fnNamesOk ns) fs

