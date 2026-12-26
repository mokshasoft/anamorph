module Anamorph.Flow.Frame.Slots where

import           Anamorph.Flow.Cases (typedE)
import           Anamorph.Flow.Frame.Sp
  ( SpCfg(scSp)
  , constOf
  , mapE
  , regsIn
  , slotOff
  , sp0Name
  , sp0Of
  )
import           Anamorph.Flow.Prop (mapTerm)
import           Anamorph.Flow.Sep (keepOf)
import           Anamorph.IR.EvalI (bitsI, mod2I, signedI)
import           Anamorph.IR.Expr
  ( BinOp(Add, And, Or)
  , Expr(Bin, Const, Logic, MemE, Not, RegE, Rel, Sel, SExt, Shift, Trunc, Un, Unk, ZExt)
  , Reg(MkReg, regName, regW)
  , ShOp(Shl, Shr)
  , W(W1, W8)
  , eqW
  , widthOf
  )
import           Anamorph.IR.Stmt
  ( Arg(MkArg, argReg, argVal)
  , Block(MkBlock, bStart, bStmts, bTerm)
  , Conv
  , Res(MkRes, resReg, resVar)
  , Stmt(Assign, Call, Comment, Goto, IfGoto, Intrinsic, Ret, Store, Switch, Todo)
  , Term(TEnd, TFall, TGoto, TIf, TRet, TSwitch)
  , termExprs
  )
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
                         fiLeaves :: [(Integer, Reg)]}

depthOf :: [Arg] -> Maybe Integer
depthOf [] = Nothing
depthOf (x : xs)
  = if (Prelude.==) (regName (argReg x)) "@sp" then
      maybe Nothing (\ wk -> Just (signedI (bitsI (fst wk)) (snd wk)))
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

accessOk :: [Region] -> Integer -> Integer -> Bool
accessOk gs c n
  = (<) 0 n && (isJust (regionAt gs c n) || all (apart c n) gs)

exprOkS :: SpCfg -> [Region] -> Expr -> Bool
exprOkS sc gs (MemE w a)
  = maybe (exprOkS sc gs a)
      (\ c -> typedE a && accessOk gs c (bytesOf w))
      (slotOff sc a)
exprOkS _ gs (RegE r) = codeReg gs r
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
depthAt gs (Const w k)
  = all (\ g -> (<=) (signedI (bitsI w) k) (rgOff g)) gs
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
resCode gs r = codeReg gs (resVar r) && codeReg gs (resReg r)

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
stmtOkS sc gs _ (Assign r e) = codeReg gs r && exprOkS sc gs e
stmtOkS sc gs so (Call t c xs rs)
  = exprOkS sc gs t &&
      all (argOkS sc gs) (xs ++ stkArgs sc so t c xs) &&
        all (argCode gs) (xs ++ stkArgs sc so t c xs) &&
          all (resCode gs) rs && stkOk sc so t c xs && gotOk gs so t c xs
stmtOkS sc gs _ (IfGoto c _) = exprOkS sc gs c
stmtOkS sc gs _ (Switch e _) = exprOkS sc gs e
stmtOkS _ _ _ Ret = True
stmtOkS _ _ _ (Goto _) = True
stmtOkS _ _ _ (Intrinsic _) = True
stmtOkS _ _ _ (Comment _) = True
stmtOkS _ _ _ (Todo _ _) = False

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

slotsOk :: SpCfg -> [Region] -> FrameIO -> [Block] -> Bool
slotsOk sc gs so bs = regionsOk bs gs && all (blockOkS sc gs so) bs

slotsRewrite ::
             SpCfg -> [Region] -> FrameIO -> [Block] -> Maybe [Block]
slotsRewrite sc gs so bs
  = if slotsOk sc gs so bs then Just (map (slotBlock sc gs so) bs)
      else Nothing

