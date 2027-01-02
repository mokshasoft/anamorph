module Anamorph.Flow.Control where

import           Anamorph.C.Check (negT)
import           Anamorph.Flow.Live (byAddr, predMap)
import           Anamorph.IR.EvalI (bitsI, mod2I)
import           Anamorph.IR.Expr
  ( Expr(Bin, Const, Logic, MemE, Not, RegE, Rel, Sel, SExt, Shift, Trunc, Un, Unk, ZExt)
  , LogOp(LAnd, LOr)
  , Reg(regName, regW)
  , W(W1)
  , eqW
  )
import           Anamorph.IR.Simplify (Fuel(Done, More), deep, logicE, notE)
import           Anamorph.IR.Stmt
  ( Block(MkBlock, bStart, bStmts, bTerm)
  , Stmt(Assign)
  , Term(TEnd, TFall, TGoto, TIf, TRet, TSwitch)
  , mapCases
  , succsOf
  )
import           Anamorph.Prim.Containers (AddrMap, emptyM, insertM, lookupM, memberM)

fuelL :: [a] -> Fuel -> Fuel
fuelL [] f = f
fuelL (_ : xs) f = More (fuelL xs f)

reachFrom ::
          Fuel -> AddrMap Block -> AddrMap Bool -> [Integer] -> AddrMap Bool
reachFrom Done _ acc _ = acc
reachFrom (More _) _ acc [] = acc
reachFrom (More f) byA acc (a : w)
  = if memberM a acc then reachFrom f byA acc w else
      reachAt f byA acc a w (lookupM a byA)

reachAt ::
        Fuel ->
          AddrMap Block ->
            AddrMap Bool -> Integer -> [Integer] -> Maybe Block -> AddrMap Bool
reachAt f byA acc _ w Nothing = reachFrom f byA acc w
reachAt f byA acc a w (Just b)
  = reachFrom f byA (insertM a True acc) (succsOf (bTerm b) ++ w)

reachFuel :: [Block] -> Fuel
reachFuel bs
  = More
      (More (fuelL (concatMap (\ b -> succsOf (bTerm b)) bs) Done))

reached :: Integer -> [Block] -> AddrMap Bool
reached entry bs
  = reachFrom (reachFuel bs) (byAddr bs) emptyM [entry]

keptOrOut :: AddrMap Block -> AddrMap Bool -> Integer -> Bool
keptOrOut byA seen a = memberM a seen || not (memberM a byA)

closedUnder :: Integer -> [Block] -> AddrMap Bool -> Bool
closedUnder entry bs seen
  = keptOrOut (byAddr bs) seen entry &&
      all
        (\ b ->
           not (memberM (bStart b) seen) ||
             all (keptOrOut (byAddr bs) seen) (succsOf (bTerm b)))
        bs

keptBy :: AddrMap Bool -> [Block] -> [Block]
keptBy seen bs = filter (\ b -> memberM (bStart b) seen) bs

prunedBy :: Integer -> [Block] -> AddrMap Bool -> [Block]
prunedBy entry bs seen
  = if closedUnder entry bs seen then keptBy seen bs else bs

pruneUnreachable :: Integer -> [Block] -> [Block]
pruneUnreachable entry bs = prunedBy entry bs (reached entry bs)

constCond :: Expr -> Maybe Bool
constCond (Const w k) = Just ((==) (mod2I (bitsI w) k) 0)
constCond (RegE _) = Nothing
constCond (MemE _ _) = Nothing
constCond (Bin _ _ _) = Nothing
constCond (Shift _ _ _) = Nothing
constCond (Rel _ _ _) = Nothing
constCond (Logic _ _ _) = Nothing
constCond (Not _) = Nothing
constCond (Un _ _) = Nothing
constCond (ZExt _ _) = Nothing
constCond (SExt _ _) = Nothing
constCond (Trunc _ _) = Nothing
constCond (Sel _ _ _) = Nothing
constCond (Unk _ _) = Nothing

fixedIf :: Maybe Bool -> Expr -> Integer -> Integer -> Term
fixedIf Nothing c g n = TIf c g n
fixedIf (Just True) _ _ n = TFall n
fixedIf (Just False) _ g _ = TGoto g

fixedT :: Term -> Term
fixedT (TIf c g n) = fixedIf (constCond c) c g n
fixedT (TRet xs) = TRet xs
fixedT (TFall n) = TFall n
fixedT (TGoto g) = TGoto g
fixedT (TSwitch e ts) = TSwitch e ts
fixedT TEnd = TEnd

withTerm :: (Term -> Term) -> Block -> Block
withTerm h b = MkBlock (bStart b) (bStmts b) (h (bTerm b))

constBranches :: Integer -> [Block] -> [Block]
constBranches entry bs
  = pruneUnreachable entry (map (withTerm fixedT) bs)

hopT :: Bool -> Term -> Maybe Integer
hopT c (TGoto t) = if c then Just t else Nothing
hopT _ (TRet _) = Nothing
hopT _ (TFall _) = Nothing
hopT _ (TIf _ _ _) = Nothing
hopT _ (TSwitch _ _) = Nothing
hopT _ TEnd = Nothing

hopTo :: Block -> Maybe Integer
hopTo b = hopT (null (bStmts b)) (bTerm b)

follow ::
       Fuel -> AddrMap Bool -> AddrMap Block -> Integer -> Integer
follow Done _ _ a = a
follow (More f) seen byA a = followB f seen byA a (lookupM a byA)

followB ::
        Fuel ->
          AddrMap Bool -> AddrMap Block -> Integer -> Maybe Block -> Integer
followB _ _ _ a Nothing = a
followB f seen byA a (Just b) = followH f seen byA a (hopTo b)

followH ::
        Fuel ->
          AddrMap Bool ->
            AddrMap Block -> Integer -> Maybe Integer -> Integer
followH _ _ _ a Nothing = a
followH f seen byA a (Just t)
  = if memberM a seen then a else
      follow f (insertM a True seen) byA t

mapTargets :: (Integer -> Integer) -> Term -> Term
mapTargets h (TFall n) = TFall (h n)
mapTargets h (TGoto g) = TGoto (h g)
mapTargets h (TIf c g n) = TIf c (h g) (h n)
mapTargets h (TSwitch e cs) = TSwitch e (mapCases h cs)
mapTargets _ (TRet xs) = TRet xs
mapTargets _ TEnd = TEnd

followAll :: [Block] -> Integer -> Integer
followAll bs = follow (More (fuelL bs Done)) emptyM (byAddr bs)

onwardT :: Maybe Integer -> Term -> Term
onwardT next (TFall n)
  = if next /= Just n then TGoto n else TFall n
onwardT next (TIf c t n)
  = if next /= Just n && (Prelude.==) next (Just t) then
      TIf (notE deep c) n t else TIf c t n
onwardT _ (TGoto g) = TGoto g
onwardT _ (TSwitch e ts) = TSwitch e ts
onwardT _ (TRet xs) = TRet xs
onwardT _ TEnd = TEnd

onward :: [Block] -> [Block]
onward [] = []
onward [b] = [withTerm (onwardT Nothing) b]
onward (b : (c : bs))
  = withTerm (onwardT (Just (bStart c))) b : onward (c : bs)

threadJumps :: Integer -> [Block] -> [Block]
threadJumps entry bs
  = onward
      (pruneUnreachable entry
         (map (withTerm (mapTargets (followAll bs))) bs))

combine ::
        Expr -> Integer -> Expr -> Integer -> Integer -> Maybe Term
combine c1 t1 c2 t2 n2
  = if (Prelude.==) t2 t1 then
      Just (TIf (logicE deep LOr c1 c2) t1 n2) else
      if (Prelude.==) n2 t1 then
        Just (TIf (logicE deep LAnd (notE deep c1) c2) t2 n2) else Nothing

mergeB ::
       Integer ->
         AddrMap [Integer] ->
           Block -> Expr -> Integer -> Block -> Term -> Maybe Term
mergeB entry preds a c1 t1 b (TIf c2 t2 n2)
  = if
      null (bStmts b) &&
        bStart b /= entry &&
          (Prelude.==) (lookupM (bStart b) preds) (Just [bStart a])
      then combine c1 t1 c2 t2 n2 else Nothing
mergeB _ _ _ _ _ _ (TRet _) = Nothing
mergeB _ _ _ _ _ _ (TFall _) = Nothing
mergeB _ _ _ _ _ _ (TGoto _) = Nothing
mergeB _ _ _ _ _ _ (TSwitch _ _) = Nothing
mergeB _ _ _ _ _ _ TEnd = Nothing

mergeA ::
       Integer ->
         AddrMap [Integer] -> Block -> Block -> Term -> Maybe Term
mergeA entry preds a b (TIf c1 t1 n1)
  = if (Prelude.==) n1 (bStart b) && t1 /= n1 then
      mergeB entry preds a c1 t1 b (bTerm b) else Nothing
mergeA _ _ _ _ (TRet _) = Nothing
mergeA _ _ _ _ (TFall _) = Nothing
mergeA _ _ _ _ (TGoto _) = Nothing
mergeA _ _ _ _ (TSwitch _ _) = Nothing
mergeA _ _ _ _ TEnd = Nothing

mergeAt ::
        Integer -> AddrMap [Integer] -> Block -> [Block] -> Maybe [Block]
mergeAt _ _ _ [] = Nothing
mergeAt entry preds a (b : bs)
  = mergeHere entry preds a b bs (mergeA entry preds a b (bTerm a))

mergeHere ::
          Integer ->
            AddrMap [Integer] ->
              Block -> Block -> [Block] -> Maybe Term -> Maybe [Block]
mergeHere _ _ a _ bs (Just t)
  = Just (MkBlock (bStart a) (bStmts a) t : bs)
mergeHere entry preds a b bs Nothing
  = fmap (a :) (mergeAt entry preds b bs)

mergeIn :: Integer -> AddrMap [Integer] -> [Block] -> Maybe [Block]
mergeIn _ _ [] = Nothing
mergeIn entry preds (a : bs) = mergeAt entry preds a bs

foldGo :: Fuel -> Integer -> [Block] -> [Block]
foldGo Done _ bs = bs
foldGo (More f) entry bs
  = foldNext f entry bs (mergeIn entry (predMap bs) bs)

foldNext :: Fuel -> Integer -> [Block] -> Maybe [Block] -> [Block]
foldNext _ _ bs Nothing = bs
foldNext f entry _ (Just bs2) = foldGo f entry bs2

joinConds :: Integer -> [Block] -> [Block]
joinConds entry bs = foldGo (More (fuelL bs Done)) entry bs

data Arm = MkArm{armReg :: Reg, armBit :: Bool, armTo :: Integer}

bitOf :: Expr -> Maybe Bool
bitOf (Const _ k)
  = if (==) k 1 then Just True else
      if (==) k 0 then Just False else Nothing
bitOf _ = Nothing

toOf :: Term -> Maybe Integer
toOf (TFall n) = Just n
toOf (TGoto n) = Just n
toOf _ = Nothing

armWith :: Reg -> Maybe Bool -> Maybe Integer -> Maybe Arm
armWith r (Just v) (Just j) = Just (MkArm r v j)
armWith _ _ _ = Nothing

armS :: [Stmt] -> Term -> Maybe Arm
armS [Assign r e] t = armWith r (bitOf e) (toOf t)
armS _ _ = Nothing

armOf :: Maybe Block -> Maybe Arm
armOf Nothing = Nothing
armOf (Just b) = armS (bStmts b) (bTerm b)

widen :: W -> Expr -> Expr
widen w c = if eqW w W1 then c else ZExt w c

valueE :: Expr -> Maybe Arm -> Maybe Arm -> Maybe Expr
valueE c (Just (MkArm r v j)) (Just (MkArm q u k))
  = if
      (Prelude.==) (regName r) (regName q) &&
        eqW (regW r) (regW q) && (==) j k && not ((Prelude.==) v u)
      then Just (widen (regW r) (if v then c else negT c)) else Nothing
valueE _ _ _ = Nothing

siteT ::
      Integer ->
        AddrMap Block ->
          AddrMap [Integer] -> Integer -> Term -> Maybe (Integer, Expr)
siteT entry bm preds a (TIf c g n)
  = if
      g /= entry && g /= n && (Prelude.==) (lookupM g preds) (Just [a])
      then
      fmap (\ e -> (g, e))
        (valueE c (armOf (lookupM g bm)) (armOf (lookupM n bm)))
      else Nothing
siteT _ _ _ _ _ = Nothing

siteAt ::
       Integer ->
         AddrMap Block ->
           AddrMap [Integer] -> Maybe Block -> Maybe (Integer, Expr)
siteAt _ _ _ Nothing = Nothing
siteAt entry bm preds (Just a)
  = siteT entry bm preds (bStart a) (bTerm a)

endV :: Term -> Maybe (Integer, Expr) -> Term
endV t Nothing = t
endV _ (Just (g, _)) = TGoto g

setV :: Expr -> [Stmt] -> [Stmt]
setV e (Assign r _ : ss) = Assign r e : ss
setV _ ss = ss

stmtsV :: Integer -> [Stmt] -> Maybe (Integer, Expr) -> [Stmt]
stmtsV _ ss Nothing = ss
stmtsV b ss (Just (g, e)) = if (==) g b then setV e ss else ss

onlyPred :: Maybe [Integer] -> Maybe Integer
onlyPred (Just [a]) = Just a
onlyPred _ = Nothing

predBlock :: AddrMap Block -> Maybe Integer -> Maybe Block
predBlock _ Nothing = Nothing
predBlock bm (Just a) = lookupM a bm

valueB ::
       Integer -> AddrMap Block -> AddrMap [Integer] -> Block -> Block
valueB entry bm preds b
  = MkBlock (bStart b)
      (stmtsV (bStart b) (bStmts b)
         (siteAt entry bm preds
            (predBlock bm (onlyPred (lookupM (bStart b) preds)))))
      (endV (bTerm b) (siteT entry bm preds (bStart b) (bTerm b)))

values :: Integer -> [Block] -> [Block]
values entry bs = map (valueB entry (byAddr bs) (predMap bs)) bs

valued :: Integer -> [Block] -> [Block]
valued _ [] = []
valued entry (b : bs)
  = pruneUnreachable entry (values entry (b : bs))

foldConds :: Integer -> [Block] -> [Block]
foldConds entry bs = valued entry (joinConds entry bs)

