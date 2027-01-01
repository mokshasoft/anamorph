module Anamorph.Flow.Webs where

import           Anamorph.Flow.Control (fuelL)
import           Anamorph.Flow.FixCall (Sigs, paramRegsRd)
import           Anamorph.Flow.Live (byAddr)
import           Anamorph.IR.Expr
  ( Expr(Bin, Const, Logic, MemE, Not, RegE, Rel, Sel, SExt, Shift, Trunc, Un, Unk, ZExt)
  , Reg(MkReg, regName, regW)
  , W
  , eqW
  )
import           Anamorph.IR.Simplify (Fuel(Done, More))
import           Anamorph.IR.Stmt
  ( Arg(MkArg, argReg, argVal)
  , Block(MkBlock, bStart, bStmts, bTerm)
  , Conv(Own, Std)
  , Res(MkRes, resReg, resVar)
  , Stmt(Assign, Call, Comment, Goto, IfGoto, Intrinsic, Ret, Store, Switch, Todo)
  , Term(TEnd, TFall, TGoto, TIf, TRet, TSwitch)
  , succsOf
  )
import           Anamorph.Prim.Containers
  ( NameMap
  , emptyNM
  , fromListNM
  , insertNM
  , keysNM
  , lookupM
  , lookupNM
  , memberNM
  )
import           Data.Maybe (fromMaybe)

data WebCfg = MkWebCfg{wcDef ::
                       Integer -> Integer -> String -> String,
                       wcClob :: Conv -> [String], wcRegs :: [Reg],
                       wcCallRd :: Expr -> [Reg], wcEntry :: Integer, wcSigs :: Sigs}

data Fact = Full String
          | Part String W
          | Gone

type Facts = NameMap Fact

factOf :: Facts -> String -> Fact
factOf m x = fromMaybe (Full x) (lookupNM x m)

targets :: String -> Fact -> Bool
targets n (Full k) = (Prelude.==) k n
targets n (Part k _) = (Prelude.==) k n
targets _ Gone = False

killStep :: String -> String -> Facts -> String -> Facts -> Facts
killStep x n m k acc
  = if not ((Prelude.==) k x) && targets n (factOf m k) then
      insertNM k Gone acc else acc

killKeys :: String -> String -> Facts -> [String] -> Facts -> Facts
killKeys _ _ _ [] acc = acc
killKeys x n m (k : ks) acc
  = killStep x n m k (killKeys x n m ks acc)

killAt :: String -> String -> Facts -> Facts
killAt x n m
  = killKeys x n m (keysNM m)
      (if (Prelude.==) x n || memberNM n m then m else insertNM n Gone m)

assignF :: String -> String -> W -> Facts -> Facts
assignF x n w m = insertNM x (Part n w) (killAt x n m)

downW :: W -> Fact -> Fact
downW w (Full n) = Part n w
downW w (Part n v) = if eqW v w then Part n w else Gone
downW _ Gone = Gone

anyTargets :: [String] -> Fact -> Bool
anyTargets [] _ = False
anyTargets (k : ks) f = targets k f || anyTargets ks f

clobKeys :: [String] -> Facts -> [String] -> Facts -> Facts
clobKeys _ _ [] acc = acc
clobKeys ks m (k : l) acc
  = if not (elem k ks) && anyTargets ks (factOf m k) then
      insertNM k Gone (clobKeys ks m l acc) else clobKeys ks m l acc

setFull :: [String] -> Facts -> Facts
setFull [] m = m
setFull (k : ks) m = insertNM k (Full k) (setFull ks m)

clobFacts :: [String] -> Facts -> Facts
clobFacts ks m = setFull ks (clobKeys ks m (keysNM m) m)

okFact :: W -> Fact -> Bool
okFact _ (Full _) = True
okFact w (Part _ v) = eqW v w
okFact _ Gone = False

nameFact :: String -> Fact -> String
nameFact _ (Full n) = n
nameFact _ (Part n _) = n
nameFact x Gone = x

renR :: Facts -> Reg -> Reg
renR m r
  = MkReg (nameFact (regName r) (factOf m (regName r))) (regW r)

renE :: Facts -> Expr -> Expr
renE _ (Const w k) = Const w k
renE m (RegE r) = RegE (renR m r)
renE m (MemE w a) = MemE w (renE m a)
renE m (Bin o a b) = Bin o (renE m a) (renE m b)
renE m (Shift o a b) = Shift o (renE m a) (renE m b)
renE m (Rel o a b) = Rel o (renE m a) (renE m b)
renE m (Logic o a b) = Logic o (renE m a) (renE m b)
renE m (Not a) = Not (renE m a)
renE m (Un o a) = Un o (renE m a)
renE m (ZExt w a) = ZExt w (renE m a)
renE m (SExt w a) = SExt w (renE m a)
renE m (Trunc w a) = Trunc w (renE m a)
renE m (Sel c a b) = Sel (renE m c) (renE m a) (renE m b)
renE _ (Unk w s) = Unk w s

okE :: Facts -> Expr -> Bool
okE _ (Const _ _) = True
okE m (RegE r) = okFact (regW r) (factOf m (regName r))
okE m (MemE _ a) = okE m a
okE m (Bin _ a b) = okE m a && okE m b
okE m (Shift _ a b) = okE m a && okE m b
okE m (Rel _ a b) = okE m a && okE m b
okE m (Logic _ a b) = okE m a && okE m b
okE m (Not a) = okE m a
okE m (Un _ a) = okE m a
okE m (ZExt _ a) = okE m a
okE m (SExt _ a) = okE m a
okE m (Trunc _ a) = okE m a
okE m (Sel c a b) = okE m c && okE m a && okE m b
okE _ (Unk _ _) = True

sameAt :: String -> W -> Fact -> Bool
sameAt x _ (Full n) = (Prelude.==) n x
sameAt x w (Part n v) = (Prelude.==) n x && eqW v w
sameAt _ _ Gone = False

sees :: Facts -> [Reg] -> Bool
sees _ [] = True
sees m (r : rs)
  = sameAt (regName r) (regW r) (factOf m (regName r)) && sees m rs

renArg :: Facts -> Arg -> Arg
renArg m a = MkArg (argReg a) (renE m (argVal a))

okArgs :: Facts -> [Arg] -> Bool
okArgs _ [] = True
okArgs m (a : xs) = okE m (argVal a) && okArgs m xs

okRes :: Facts -> [Res] -> Bool
okRes _ [] = True
okRes m (r : rs)
  = sameAt (regName (resReg r)) (regW (resReg r))
      (factOf m (regName (resReg r)))
      && okRes m rs

isSelfE :: Reg -> Expr -> Bool
isSelfE r (RegE x) = (Prelude.==) (regName r) (regName x)
isSelfE _ (Const _ _) = False
isSelfE _ (MemE _ _) = False
isSelfE _ (Bin _ _ _) = False
isSelfE _ (Shift _ _ _) = False
isSelfE _ (Rel _ _ _) = False
isSelfE _ (Logic _ _ _) = False
isSelfE _ (Not _) = False
isSelfE _ (Un _ _) = False
isSelfE _ (ZExt _ _) = False
isSelfE _ (SExt _ _) = False
isSelfE _ (Trunc _ _) = False
isSelfE _ (Sel _ _ _) = False
isSelfE _ (Unk _ _) = False

isSelf :: Stmt -> Bool
isSelf (Assign r e) = isSelfE r e
isSelf (Store _ _) = False
isSelf Ret = False
isSelf (Call _ _ _ _) = False
isSelf (Goto _) = False
isSelf (IfGoto _ _) = False
isSelf (Switch _ _) = False
isSelf (Intrinsic _) = False
isSelf (Comment _) = False
isSelf (Todo _ _) = False

selfE :: Reg -> Expr -> Facts -> Facts
selfE r (RegE x) m
  = insertNM (regName r)
      (if eqW (regW r) (regW x) then
         downW (regW r) (factOf m (regName r)) else Gone)
      m
selfE _ (Const _ _) m = m
selfE _ (MemE _ _) m = m
selfE _ (Bin _ _ _) m = m
selfE _ (Shift _ _ _) m = m
selfE _ (Rel _ _ _) m = m
selfE _ (Logic _ _ _) m = m
selfE _ (Not _) m = m
selfE _ (Un _ _) m = m
selfE _ (ZExt _ _) m = m
selfE _ (SExt _ _) m = m
selfE _ (Trunc _ _) m = m
selfE _ (Sel _ _ _) m = m
selfE _ (Unk _ _) m = m

resFacts :: WebCfg -> Integer -> Integer -> [Res] -> Facts -> Facts
resFacts _ _ _ [] m = m
resFacts cfg a i (r : rs) m
  = resFacts cfg a i rs
      (assignF (regName (resVar r)) (wcDef cfg a i (regName (resVar r)))
         (regW (resVar r))
         m)

factsS :: WebCfg -> Integer -> Integer -> Facts -> Stmt -> Facts
factsS cfg a i m (Assign r e)
  = if isSelfE r e then selfE r e m else
      assignF (regName r) (wcDef cfg a i (regName r)) (regW r) m
factsS cfg a i m (Call _ c _ rs)
  = resFacts cfg a i rs (clobFacts (wcClob cfg c) m)
factsS _ _ _ m (Store _ _) = m
factsS _ _ _ m Ret = m
factsS _ _ _ m (Goto _) = m
factsS _ _ _ m (IfGoto _ _) = m
factsS _ _ _ m (Switch _ _) = m
factsS _ _ _ m (Intrinsic _) = m
factsS _ _ _ m (Comment _) = m
factsS _ _ _ m (Todo _ _) = m

renRes :: WebCfg -> Integer -> Integer -> Res -> Res
renRes cfg a i r
  = MkRes (resReg r)
      (MkReg (wcDef cfg a i (regName (resVar r))) (regW (resVar r)))

renS :: WebCfg -> Integer -> Integer -> Facts -> Stmt -> [Stmt]
renS cfg a i m (Assign r e)
  = if isSelfE r e then [] else
      [Assign (MkReg (wcDef cfg a i (regName r)) (regW r)) (renE m e)]
renS _ _ _ m (Store x e) = [Store (renE m x) (renE m e)]
renS cfg a i m (Call t c args rs)
  = [Call (renE m t) c (map (renArg m) args)
       (map (renRes cfg a i) rs)]
renS _ _ _ _ Ret = [Ret]
renS _ _ _ _ (Goto g) = [Goto g]
renS _ _ _ m (IfGoto c g) = [IfGoto (renE m c) g]
renS _ _ _ m (Switch e ts) = [Switch (renE m e) ts]
renS _ _ _ _ (Intrinsic s) = [Intrinsic s]
renS _ _ _ _ (Comment s) = [Comment s]
renS _ _ _ _ (Todo s r) = [Todo s r]

callSees :: WebCfg -> Facts -> Expr -> [Arg] -> Conv -> Bool
callSees cfg m t args (Std _)
  = sees m (wcCallRd cfg t ++ paramRegsRd (wcSigs cfg) t args)
callSees cfg m t args (Own _)
  = sees m (wcCallRd cfg t ++ paramRegsRd (wcSigs cfg) t args) &&
      sees m (wcRegs cfg)

okS :: WebCfg -> Facts -> Stmt -> Bool
okS _ m (Assign r e) = isSelfE r e || okE m e
okS _ m (Store x e) = okE m x && okE m e
okS cfg m (Call t c args rs)
  = okE m t &&
      okArgs m args &&
        callSees cfg m t args c && okRes (clobFacts (wcClob cfg c) m) rs
okS _ _ Ret = True
okS _ _ (Goto _) = True
okS _ _ (IfGoto _ _) = True
okS _ _ (Switch _ _) = True
okS _ _ (Intrinsic _) = True
okS _ _ (Comment _) = True
okS _ _ (Todo _ _) = True

nextI :: Integer -> Stmt -> Integer
nextI i s = if isSelf s then i else (+) i 1

walkF :: WebCfg -> Integer -> Integer -> Facts -> [Stmt] -> Facts
walkF _ _ _ m [] = m
walkF cfg a i m (s : ss)
  = walkF cfg a (nextI i s) (factsS cfg a i m s) ss

walkR :: WebCfg -> Integer -> Integer -> Facts -> [Stmt] -> [Stmt]
walkR _ _ _ _ [] = []
walkR cfg a i m (s : ss)
  = renS cfg a i m s ++
      walkR cfg a (nextI i s) (factsS cfg a i m s) ss

walkOk :: WebCfg -> Integer -> Integer -> Facts -> [Stmt] -> Bool
walkOk _ _ _ _ [] = True
walkOk cfg a i m (s : ss)
  = okS cfg m s && walkOk cfg a (nextI i s) (factsS cfg a i m s) ss

renT :: Facts -> Term -> Term
renT m (TRet xs) = TRet (map (renArg m) xs)
renT _ (TFall n) = TFall n
renT _ (TGoto g) = TGoto g
renT m (TIf c g n) = TIf (renE m c) g n
renT m (TSwitch e ts) = TSwitch (renE m e) ts
renT _ TEnd = TEnd

okT :: WebCfg -> Facts -> Term -> Bool
okT _ m (TRet xs) = okArgs m xs
okT _ _ (TFall _) = True
okT _ _ (TGoto _) = True
okT _ m (TIf c _ _) = okE m c
okT _ m (TSwitch e _) = okE m e
okT cfg m TEnd = sees m (wcRegs cfg)

endFacts :: WebCfg -> Facts -> Block -> Facts
endFacts cfg m b = walkF cfg (bStart b) 0 m (bStmts b)

meetF :: Fact -> Fact -> Fact
meetF (Full n) (Full k) = if (Prelude.==) n k then Full n else Gone
meetF (Full n) (Part k w)
  = if (Prelude.==) n k then Part k w else Gone
meetF (Full _) Gone = Gone
meetF (Part n w) (Full k)
  = if (Prelude.==) n k then Part n w else Gone
meetF (Part n w) (Part k v)
  = if (Prelude.==) n k && eqW w v then Part n w else Gone
meetF (Part _ _) Gone = Gone
meetF Gone _ = Gone

meetM :: Facts -> Facts -> Facts
meetM m1 m2
  = fromListNM
      (map (\ x -> (x, meetF (factOf m1 x) (factOf m2 x)))
         (keysNM m1 ++ keysNM m2))

meetAll :: Maybe Facts -> [Facts] -> Maybe Facts
meetAll acc [] = acc
meetAll Nothing (m : ms) = meetAll (Just m) ms
meetAll (Just a) (m : ms) = meetAll (Just (meetM a m)) ms

eqF :: Fact -> Fact -> Bool
eqF (Full n) (Full k) = (Prelude.==) n k
eqF (Full _) (Part _ _) = False
eqF (Full _) Gone = False
eqF (Part _ _) (Full _) = False
eqF (Part n w) (Part k v) = (Prelude.==) n k && eqW w v
eqF (Part _ _) Gone = False
eqF Gone (Full _) = False
eqF Gone (Part _ _) = False
eqF Gone Gone = True

eqM :: Facts -> Facts -> Bool
eqM m1 m2
  = all (\ x -> eqF (factOf m1 x) (factOf m2 x))
      (keysNM m1 ++ keysNM m2)

eqMb :: Maybe Facts -> Maybe Facts -> Bool
eqMb Nothing Nothing = True
eqMb Nothing (Just _) = False
eqMb (Just _) Nothing = False
eqMb (Just a) (Just b) = eqM a b

type Table = [(Integer, Maybe Facts)]

lookupT :: Table -> Integer -> Maybe Facts
lookupT [] _ = Nothing
lookupT (kv : t) a
  = if (==) (fst kv) a then snd kv else lookupT t a

outsAt :: WebCfg -> Block -> Maybe Facts -> [(Integer, Facts)]
outsAt _ _ Nothing = []
outsAt cfg b (Just m)
  = map (\ s -> (s, endFacts cfg m b)) (succsOf (bTerm b))

allOuts :: WebCfg -> [Block] -> Table -> [(Integer, Facts)]
allOuts cfg bs t
  = (wcEntry cfg, emptyNM) :
      concatMap (\ b -> outsAt cfg b (lookupT t (bStart b))) bs

into :: Integer -> [(Integer, Facts)] -> [Facts]
into a os = map (\ r -> snd r) (filter (\ o -> (==) (fst o) a) os)

stepWith :: [Block] -> Table -> [(Integer, Facts)] -> Table
stepWith bs t os
  = map
      (\ b ->
         (bStart b, meetAll (lookupT t (bStart b)) (into (bStart b) os)))
      bs

eqT :: Table -> Table -> Bool
eqT [] [] = True
eqT [] (_ : _) = False
eqT (_ : _) [] = False
eqT (x : xs) (y : ys)
  = (==) (fst x) (fst y) && eqMb (snd x) (snd y) && eqT xs ys

settle :: WebCfg -> [Block] -> Fuel -> Table -> Table
settle _ _ Done t = t
settle cfg bs (More n) t
  = settleBy cfg bs n t (stepWith bs t (allOuts cfg bs t))

settleBy :: WebCfg -> [Block] -> Fuel -> Table -> Table -> Table
settleBy cfg bs n t t2 = if eqT t2 t then t else settle cfg bs n t2

tableOf :: WebCfg -> [Block] -> Table
tableOf cfg bs
  = settle cfg bs
      (fuelL
         (concatMap (\ b -> b : (b : (b : map (\ _ -> b) (bStmts b)))) bs)
         (More (More Done)))
      (map (\ b -> (bStart b, Nothing)) bs)

impF :: Fact -> Fact -> Bool
impF _ Gone = True
impF (Full n) (Full k) = (Prelude.==) n k
impF (Full n) (Part k _) = (Prelude.==) n k
impF (Part _ _) (Full _) = False
impF (Part n w) (Part k v) = (Prelude.==) n k && eqW w v
impF Gone (Full _) = False
impF Gone (Part _ _) = False

impM :: Facts -> Facts -> Bool
impM m1 m2
  = all (\ x -> impF (factOf m1 x) (factOf m2 x))
      (keysNM m1 ++ keysNM m2)

succIn :: Facts -> Maybe Facts -> Bool
succIn _ Nothing = False
succIn m (Just ms) = impM m ms

succAt ::
       WebCfg -> Table -> Facts -> Integer -> Maybe Block -> Bool
succAt cfg _ m _ Nothing = sees m (wcRegs cfg)
succAt _ t m s (Just _) = succIn m (lookupT t s)

succsOK :: WebCfg -> [Block] -> Table -> Facts -> [Integer] -> Bool
succsOK _ _ _ _ [] = True
succsOK cfg bs t m (s : ss)
  = succAt cfg t m s (lookupM s (byAddr bs)) && succsOK cfg bs t m ss

blockAt ::
        WebCfg -> [Block] -> Table -> Block -> Maybe Facts -> Bool
blockAt _ _ _ _ Nothing = True
blockAt cfg bs t b (Just m)
  = walkOk cfg (bStart b) 0 m (bStmts b) &&
      okT cfg (endFacts cfg m b) (bTerm b) &&
        succsOK cfg bs t (endFacts cfg m b) (succsOf (bTerm b))

blocksOK :: WebCfg -> [Block] -> Table -> [Block] -> Bool
blocksOK _ _ _ [] = True
blocksOK cfg bs t (b : xs)
  = blockAt cfg bs t b (lookupT t (bStart b)) && blocksOK cfg bs t xs

entryAt :: Table -> Integer -> Maybe Block -> Bool
entryAt _ _ Nothing = True
entryAt t a (Just _) = succIn emptyNM (lookupT t a)

checked :: WebCfg -> [Block] -> Table -> Bool
checked cfg bs t
  = entryAt t (wcEntry cfg) (lookupM (wcEntry cfg) (byAddr bs)) &&
      blocksOK cfg bs t bs

renB :: WebCfg -> Table -> Block -> Block
renB cfg t b
  = MkBlock (bStart b)
      (walkR cfg (bStart b) 0 (fromMaybe emptyNM (lookupT t (bStart b)))
         (bStmts b))
      (renT (endFacts cfg (fromMaybe emptyNM (lookupT t (bStart b))) b)
         (bTerm b))

websWith :: WebCfg -> [Block] -> Table -> Maybe [Block]
websWith cfg bs t
  = if checked cfg bs t then Just (map (renB cfg t) bs) else Nothing

webs :: WebCfg -> [Block] -> Maybe [Block]
webs cfg bs = websWith cfg bs (tableOf cfg bs)

