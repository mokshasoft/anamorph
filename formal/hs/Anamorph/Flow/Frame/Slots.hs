module Anamorph.Flow.Frame.Slots where

import           Anamorph.Flow.Cases (typedE)
import           Anamorph.Flow.Frame.Sp (SpCfg, mapE, regsIn, slotOff, sp0Name)
import           Anamorph.Flow.Prop (mapStmtE, mapTerm)
import           Anamorph.Flow.Sep (keepOf)
import           Anamorph.IR.EvalI (bitsI, signedI)
import           Anamorph.IR.Expr
  ( BinOp(And, Or)
  , Expr(Bin, Const, Logic, MemE, Not, RegE, Rel, Sel, SExt, Shift, Trunc, Un, Unk, ZExt)
  , Reg(MkReg, regName)
  , ShOp(Shl, Shr)
  , W(W1, W8)
  , eqW
  , widthOf
  )
import           Anamorph.IR.Stmt
  ( Arg(argReg, argVal)
  , Block(MkBlock, bStart, bStmts, bTerm)
  , Res(resReg, resVar)
  , Stmt(Assign, Call, Comment, Goto, IfGoto, Intrinsic, Ret, Store, Switch, Todo)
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

slotStmt :: SpCfg -> [Region] -> Stmt -> Stmt
slotStmt sc gs (Store a e)
  = maybe (Store (loads sc gs a) (loads sc gs e)) id
      (storeAtR sc gs a (loads sc gs e))
slotStmt sc gs (Assign r e) = Assign r (loads sc gs e)
slotStmt sc gs (Call t c xs rs)
  = mapStmtE (loads sc gs) (Call t c xs rs)
slotStmt sc gs (IfGoto c g) = IfGoto (loads sc gs c) g
slotStmt sc gs (Switch e ts) = Switch (loads sc gs e) ts
slotStmt _ _ Ret = Ret
slotStmt _ _ (Goto g) = Goto g
slotStmt _ _ (Intrinsic t) = Intrinsic t
slotStmt _ _ (Comment t) = Comment t
slotStmt _ _ (Todo t rd) = Todo t rd

slotBlock :: SpCfg -> [Region] -> Block -> Block
slotBlock sc gs b
  = MkBlock (bStart b) (map (slotStmt sc gs) (bStmts b))
      (mapTerm (loads sc gs) (bTerm b))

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

stmtOkS :: SpCfg -> [Region] -> Stmt -> Bool
stmtOkS sc gs (Store a e)
  = addrOkS sc gs a e && typedE e && exprOkS sc gs e
stmtOkS sc gs (Assign r e) = codeReg gs r && exprOkS sc gs e
stmtOkS sc gs (Call t _ xs rs)
  = exprOkS sc gs t &&
      all (argOkS sc gs) xs && all (argCode gs) xs && all (resCode gs) rs
stmtOkS sc gs (IfGoto c _) = exprOkS sc gs c
stmtOkS sc gs (Switch e _) = exprOkS sc gs e
stmtOkS _ _ Ret = True
stmtOkS _ _ (Goto _) = True
stmtOkS _ _ (Intrinsic _) = True
stmtOkS _ _ (Comment _) = True
stmtOkS _ _ (Todo _ _) = False

blockOkS :: SpCfg -> [Region] -> Block -> Bool
blockOkS sc gs b
  = all (stmtOkS sc gs) (bStmts b) &&
      all (exprOkS sc gs) (termExprs (bTerm b))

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

slotsOk :: SpCfg -> [Region] -> [Block] -> Bool
slotsOk sc gs bs = regionsOk bs gs && all (blockOkS sc gs) bs

slotsRewrite :: SpCfg -> [Region] -> [Block] -> Maybe [Block]
slotsRewrite sc gs bs
  = if slotsOk sc gs bs then Just (map (slotBlock sc gs) bs) else
      Nothing

