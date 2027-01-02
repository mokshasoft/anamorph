module Anamorph.Flow.Control where

import           Anamorph.Flow.Live (predMap)
import           Anamorph.Flow.Target (byAddr)
import           Anamorph.Fuel (Fuel(Done, More))
import           Anamorph.IR.EvalI (bitsI, mod2I)
import           Anamorph.IR.Expr
  ( Expr(Bin, Const, Logic, MemE, Not, RegE, Rel, Sel, SExt, Shift, Trunc, Un, Unk, ZExt)
  , LogOp(LAnd, LOr)
  )
import           Anamorph.IR.Simplify (deep, logicE, notE)
import           Anamorph.IR.Stmt
  ( Block(MkBlock, bStart, bStmts, bTerm)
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

foldConds :: Integer -> [Block] -> [Block]
foldConds entry bs = foldGo (More (fuelL bs Done)) entry bs

