module Anamorph.Flow.Sep where

import           Anamorph.Flow.Control (fuelL)
import           Anamorph.Flow.FixCall (paramRegsRd)
import           Anamorph.Flow.Live (partRest)
import           Anamorph.Flow.Prop (mapStmtE, mapTerm, nubI, regsOf, substWith)
import           Anamorph.Flow.Target (Sigs)
import           Anamorph.Fuel (Fuel(Done, More))
import           Anamorph.IR.EvalI (MachineI, bitsI)
import           Anamorph.IR.Expr
  ( BinOp(And, Or)
  , Expr(Bin, Const, RegE, Shift)
  , Reg(regName, regW)
  , ShOp(Shl)
  , W(W8)
  )
import           Anamorph.IR.Simplify (cnst, resize, simplifyT)
import           Anamorph.IR.Stmt
  ( Block(MkBlock, bStart, bStmts, bTerm)
  , Conv(Own, Std)
  , Res(resVar)
  , Stmt(Assign, Call, Comment, Goto, IfGoto, Intrinsic, Ret, Store, Switch, Todo)
  , Term
  , stmtExprs
  , succsOf
  , termExprs
  )
import           Anamorph.Prim.Containers
  ( NameMap
  , deleteNM
  , emptyNM
  , findWithDefaultNM
  , insertNM
  , lookupNM
  , toListNM
  , unionNM
  )
import           Anamorph.Prim.GHC (pow2)
import           Data.Bits ((.&.), xor)
import           Data.Maybe (fromMaybe, isJust)

data Holder = InPart
            | InWhole
            | InBoth
                deriving (Eq, Show)

isPart :: Holder -> Bool
isPart InPart = True
isPart InWhole = False
isPart InBoth = False

isWhole :: Holder -> Bool
isWhole InPart = False
isWhole InWhole = True
isWhole InBoth = False

minH :: Holder -> Holder -> Holder
minH InPart _ = InPart
minH InWhole InPart = InPart
minH InWhole InWhole = InWhole
minH InWhole InBoth = InWhole
minH InBoth y = y

eqH :: Holder -> Holder -> Bool
eqH InPart InPart = True
eqH InPart InWhole = False
eqH InPart InBoth = False
eqH InWhole InPart = False
eqH InWhole InWhole = True
eqH InWhole InBoth = False
eqH InBoth InPart = False
eqH InBoth InWhole = False
eqH InBoth InBoth = True

type Held = NameMap Holder

heldAt :: Held -> String -> Holder
heldAt h p = findWithDefaultNM InBoth p h

insertWithNM ::
             (Holder -> Holder -> Holder) -> String -> Holder -> Held -> Held
insertWithNM f k v m = insertNM k (maybe v (f v) (lookupNM k m)) m

meetH :: Held -> Held -> Held
meetH l r
  = foldr (\ kv -> insertWithNM minH (fst kv) (snd kv)) r
      (toListNM l)

eqHL :: [(String, Holder)] -> [(String, Holder)] -> Bool
eqHL [] [] = True
eqHL [] (_ : _) = False
eqHL (_ : _) [] = False
eqHL ((k, x) : xs) ((j, y) : ys)
  = (Prelude.==) k j && eqH x y && eqHL xs ys

eqHeld :: Held -> Held -> Bool
eqHeld x y = eqHL (toListNM x) (toListNM y)

data SepCfg = MkSepCfg{scRows :: [String],
                       scParts :: String -> [String], scRegAt :: String -> Maybe Reg,
                       scClobbers :: Conv -> [String], scParams :: [String],
                       scEntry :: Integer, scMachine :: MachineI, scSigs :: Sigs}

data View = MkView{vWhole :: Reg, vParts :: [(Integer, Reg)]}

offsetsOf :: [Reg] -> [Integer]
offsetsOf ps = scanl (+) 0 (map (\ p -> bitsI (regW p)) ps)

regsAll :: SepCfg -> [String] -> Maybe [Reg]
regsAll _ [] = Just []
regsAll sc (n : ns)
  = maybe Nothing (\ r -> fmap (r :) (regsAll sc ns)) (scRegAt sc n)

viewOf :: Maybe Reg -> Maybe [Reg] -> [View]
viewOf (Just w) (Just ps) = [MkView w (zip (offsetsOf ps) ps)]
viewOf (Just _) Nothing = []
viewOf Nothing (Just _) = []
viewOf Nothing Nothing = []

viewsOf :: SepCfg -> [View]
viewsOf sc
  = concatMap
      (\ n -> viewOf (scRegAt sc n) (regsAll sc (drop 1 (scParts sc n))))
      (scRows sc)

partNames :: View -> [String]
partNames v = map (\ op -> regName (snd op)) (vParts v)

lookupWhole :: [View] -> String -> Maybe View
lookupWhole [] _ = Nothing
lookupWhole (v : vs) r
  = if (Prelude.==) (regName (vWhole v)) r then Just v else
      lookupWhole vs r

lookupOffIn :: [(Integer, Reg)] -> String -> Maybe (Integer, Reg)
lookupOffIn [] _ = Nothing
lookupOffIn (op : os) r
  = if (Prelude.==) (regName (snd op)) r then Just op else
      lookupOffIn os r

partIn ::
       View ->
         Maybe (Integer, Reg) ->
           [View] -> String -> Maybe (View, (Integer, Reg))
partIn v (Just op) _ _ = Just (v, op)
partIn _ Nothing vs r = lookupPart vs r

lookupPart :: [View] -> String -> Maybe (View, (Integer, Reg))
lookupPart [] _ = Nothing
lookupPart (v : vs) r = partIn v (lookupOffIn (vParts v) r) vs r

setAll :: Holder -> [String] -> Held -> Held
setAll x ps h = foldr (\ p -> insertNM p x) h ps

wroteBy ::
        Maybe View ->
          Maybe (View, (Integer, Reg)) -> String -> Held -> Held
wroteBy (Just v) _ _ h = setAll InWhole (partNames v) h
wroteBy Nothing (Just _) r h = insertNM r InPart h
wroteBy Nothing Nothing _ h = h

wrote :: [View] -> Held -> String -> Held
wrote vs h r = wroteBy (lookupWhole vs r) (lookupPart vs r) r h

ownParts :: Held -> View -> [(Integer, Reg)]
ownParts h v
  = filter (\ op -> not (isWhole (heldAt h (regName (snd op)))))
      (vParts v)

rangeOf :: (Integer, Reg) -> Integer
rangeOf op
  = (*) ((-) (pow2 (bitsI (regW (snd op)))) 1) (pow2 (fst op))

keepOf :: Integer -> [(Integer, Reg)] -> Integer
keepOf full os
  = foldr (\ op acc -> (.&.) acc (xor full (rangeOf op))) full os

shl :: Integer -> Expr -> Expr
shl sh e = if (==) sh 0 then e else Shift Shl e (cnst W8 sh)

placed :: Reg -> (Integer, Reg) -> Expr
placed w op = shl (fst op) (resize (regW w) (RegE (snd op)))

orAll :: [Expr] -> Expr
orAll [] = Const W8 0
orAll [x] = x
orAll (x : (y : xs)) = Bin Or x (orAll (y : xs))

restOf :: Reg -> Integer -> [Expr]
restOf w keep
  = if (==) keep 0 then [] else
      [Bin And (RegE w) (cnst (regW w) keep)]

joined :: MachineI -> Held -> View -> Expr
joined mi h v
  = simplifyT mi
      (orAll
         (restOf (vWhole v)
            (keepOf ((-) (pow2 (bitsI (regW (vWhole v)))) 1) (ownParts h v))
            ++ map (placed (vWhole v)) (reverse (ownParts h v))))

narrow :: MachineI -> View -> Integer -> Reg -> Expr
narrow mi v sh p
  = simplifyT mi (partRest (regW p) sh (RegE (vWhole v)))

viewBy ::
       MachineI ->
         Maybe (View, (Integer, Reg)) -> Bool -> Reg -> Maybe Expr
viewBy mi (Just vo) True r
  = Just (narrow mi (fst vo) (fst (snd vo)) r)
viewBy _ (Just _) False _ = Nothing
viewBy _ Nothing _ _ = Nothing

viewFor :: MachineI -> [View] -> Held -> Reg -> Maybe Expr
viewFor mi vs h r
  = viewBy mi (lookupPart vs (regName r))
      (isWhole (heldAt h (regName r)))
      r

stale :: [View] -> Held -> String -> Bool
stale vs h r = isJust (lookupPart vs r) && isWhole (heldAt h r)

readsIn :: MachineI -> [View] -> Held -> Expr -> Expr
readsIn mi vs h e
  = if any (\ q -> stale vs h (regName q)) (regsOf e) then
      simplifyT mi (substWith (viewFor mi vs h) e) else e

merge :: MachineI -> ([Stmt], Held) -> View -> ([Stmt], Held)
merge mi acc v
  = (fst acc ++ [Assign (vWhole v) (joined mi (snd acc) v)],
     setAll InWhole (partNames v) (snd acc))

needMerge :: Held -> Maybe View -> [View]
needMerge h (Just v)
  = if any (\ p -> isPart (heldAt h p)) (partNames v) then [v] else
      []
needMerge _ Nothing = []

nubS :: [String] -> [String] -> [String]
nubS _ [] = []
nubS seen (x : xs)
  = if elem x seen then nubS seen xs else x : nubS (x : seen) xs

syncFor :: MachineI -> [View] -> Held -> [Expr] -> ([Stmt], Held)
syncFor mi vs h es
  = foldl (merge mi) ([], h)
      (concatMap (\ r -> needMerge h (lookupWhole vs r))
         (nubS []
            (concatMap (\ e -> map (\ r -> regName r) (regsOf e)) es)))

copiesOf :: MachineI -> [View] -> Held -> [Stmt]
copiesOf mi vs h
  = concatMap
      (\ v ->
         map (\ op -> Assign (snd op) (narrow mi v (fst op) (snd op)))
           (filter (\ op -> isWhole (heldAt h (regName (snd op))))
              (vParts v)))
      vs

syncAllWith ::
            MachineI -> [View] -> ([Stmt], Held) -> ([Stmt], Held)
syncAllWith mi vs p
  = (fst p ++ copiesOf mi vs (snd p),
     foldr deleteNM (snd p) (concatMap partNames vs))

syncAll :: MachineI -> [View] -> Held -> ([Stmt], Held)
syncAll mi vs h
  = syncAllWith mi vs
      (foldl (merge mi) ([], h)
         (filter (\ v -> any (\ p -> isPart (heldAt h p)) (partNames v))
            vs))

clobPart :: Bool -> Bool -> String -> Held -> Held
clobPart True True p h = deleteNM p h
clobPart True False p h = insertNM p InWhole h
clobPart False True p h = insertNM p InPart h
clobPart False False _ h = h

clobbered :: [View] -> [String] -> Held -> Held
clobbered vs ks h
  = foldr
      (\ v k ->
         foldr
           (\ op ->
              clobPart (elem (regName (vWhole v)) ks)
                (elem (regName (snd op)) ks)
                (regName (snd op)))
           k
           (vParts v))
      h
      vs

afterStmt :: SepCfg -> [View] -> Held -> Stmt -> Held
afterStmt _ vs h (Assign r _) = wrote vs h (regName r)
afterStmt sc vs h (Call _ c _ rs)
  = foldl (wrote vs) (clobbered vs (scClobbers sc c) h)
      (map (\ x -> regName (resVar x)) rs)
afterStmt _ _ h (Store _ _) = h
afterStmt _ _ h Ret = h
afterStmt _ _ h (Goto _) = h
afterStmt _ _ h (IfGoto _ _) = h
afterStmt _ _ h (Switch _ _) = h
afterStmt _ _ h (Intrinsic _) = h
afterStmt _ _ h (Comment _) = h
afterStmt _ _ h (Todo _ _) = h

isOwn :: Stmt -> Bool
isOwn (Call _ (Own _) _ _) = True
isOwn (Call _ (Std _) _ _) = False
isOwn (Assign _ _) = False
isOwn (Store _ _) = False
isOwn Ret = False
isOwn (Goto _) = False
isOwn (IfGoto _ _) = False
isOwn (Switch _ _) = False
isOwn (Intrinsic _) = False
isOwn (Comment _) = False
isOwn (Todo _ _) = False

moreReads :: Sigs -> Stmt -> [Expr]
moreReads sigs (Call t _ args _)
  = map RegE (paramRegsRd sigs t args)
moreReads _ _ = []

staleRead :: [View] -> Held -> [Expr] -> Bool
staleRead vs h es
  = any (\ e -> any (\ q -> stale vs h (regName q)) (regsOf e)) es

syncsWith ::
          MachineI ->
            Sigs -> [View] -> Held -> Stmt -> ([Stmt], Held) -> ([Stmt], Held)
syncsWith mi sigs vs h s p
  = if staleRead vs (snd p) (moreReads sigs s) then syncAll mi vs h
      else p

syncsOf ::
        MachineI -> Sigs -> [View] -> Held -> Stmt -> ([Stmt], Held)
syncsOf mi sigs vs h s
  = if isOwn s then syncAll mi vs h else
      syncsWith mi sigs vs h s
        (syncFor mi vs h (stmtExprs s ++ moreReads sigs s))

stmtWith ::
         SepCfg -> [View] -> Stmt -> ([Stmt], Held) -> ([Stmt], Held)
stmtWith sc vs s p
  = (fst p ++ [mapStmtE (readsIn (scMachine sc) vs (snd p)) s],
     afterStmt sc vs (snd p) s)

stmtS :: SepCfg -> [View] -> Held -> Stmt -> ([Stmt], Held)
stmtS sc vs h s
  = stmtWith sc vs s (syncsOf (scMachine sc) (scSigs sc) vs h s)

prependS :: [Stmt] -> ([Stmt], Held) -> ([Stmt], Held)
prependS xs q = (xs ++ fst q, snd q)

bodyS :: SepCfg -> [View] -> Held -> [Stmt] -> ([Stmt], Held)
bodyS _ _ h [] = ([], h)
bodyS sc vs h (s : ss) = bodyCons sc vs ss (stmtS sc vs h s)

bodyCons ::
         SepCfg -> [View] -> [Stmt] -> ([Stmt], Held) -> ([Stmt], Held)
bodyCons sc vs ss p = prependS (fst p) (bodyS sc vs (snd p) ss)

appendSync :: [Stmt] -> ([Stmt], Held) -> ([Stmt], Held)
appendSync out q = (out ++ fst q, snd q)

termSync ::
         MachineI -> [View] -> Term -> ([Stmt], Held) -> ([Stmt], Held)
termSync mi vs t p
  = appendSync (fst p) (syncFor mi vs (snd p) (termExprs t))

body ::
     SepCfg -> [View] -> Held -> [Stmt] -> Term -> ([Stmt], Held)
body sc vs h ss t = termSync (scMachine sc) vs t (bodyS sc vs h ss)

atEntry :: SepCfg -> [View] -> Held
atEntry sc vs = foldl (wrote vs) emptyNM (scParams sc)

start :: SepCfg -> [View] -> Integer -> Held -> Held
start sc vs a h
  = if (==) a (scEntry sc) then unionNM (atEntry sc vs) h else h

type Ins = [(Integer, Maybe Held)]

insAt :: Ins -> Integer -> Maybe Held
insAt [] _ = Nothing
insAt (kv : m) a = if (==) (fst kv) a then snd kv else insAt m a

outsTo :: [Integer] -> Held -> [(Integer, Held)]
outsTo ss h = map (\ s -> (s, h)) ss

outsOf ::
       SepCfg -> [View] -> Block -> Maybe Held -> [(Integer, Held)]
outsOf sc vs b (Just h0)
  = outsTo (succsOf (bTerm b))
      (snd (body sc vs h0 (bStmts b) (bTerm b)))
outsOf _ _ _ Nothing = []

meetAll :: Maybe Held -> [Held] -> Maybe Held
meetAll m [] = m
meetAll Nothing (h : hs) = meetAll (Just h) hs
meetAll (Just g) (h : hs) = meetAll (Just (meetH g h)) hs

into :: Integer -> [(Integer, Held)] -> [Held]
into a os = map (\ r -> snd r) (filter (\ o -> (==) (fst o) a) os)

stepWith ::
         SepCfg -> [View] -> [Block] -> Ins -> [(Integer, Held)] -> Ins
stepWith sc vs bs m os
  = map
      (\ b ->
         (bStart b,
          fmap (start sc vs (bStart b))
            (meetAll (insAt m (bStart b)) (into (bStart b) os))))
      bs

stepIns :: SepCfg -> [View] -> [Block] -> Ins -> Ins
stepIns sc vs bs m
  = stepWith sc vs bs m
      (concatMap (\ b -> outsOf sc vs b (insAt m (bStart b))) bs)

eqMH :: Maybe Held -> Maybe Held -> Bool
eqMH Nothing Nothing = True
eqMH Nothing (Just _) = False
eqMH (Just _) Nothing = False
eqMH (Just x) (Just y) = eqHeld x y

eqIns :: Ins -> Ins -> Bool
eqIns [] [] = True
eqIns [] (_ : _) = False
eqIns (_ : _) [] = False
eqIns (x : xs) (y : ys)
  = (==) (fst x) (fst y) && eqMH (snd x) (snd y) && eqIns xs ys

settle :: SepCfg -> [View] -> [Block] -> Fuel -> Ins -> Ins
settle _ _ _ Done m = m
settle sc vs bs (More n) m
  = settleBy sc vs bs n m (stepIns sc vs bs m)

settleBy ::
         SepCfg -> [View] -> [Block] -> Fuel -> Ins -> Ins -> Ins
settleBy sc vs bs n m m2
  = if eqIns m2 m then m else settle sc vs bs n m2

insOf :: SepCfg -> [View] -> [Block] -> Ins
insOf sc vs bs
  = settle sc vs bs
      (fuelL
         (concatMap
            (\ b ->
               b : concatMap (\ v -> b : (b : map (\ _ -> b) (vParts v))) vs)
            bs)
         (More Done))
      (map
         (\ b ->
            (bStart b,
             if (==) (bStart b) (scEntry sc) then
               Just (start sc vs (bStart b) emptyNM) else Nothing))
         bs)

liftFor :: [Held] -> Held -> View -> Bool
liftFor nexts h v
  = any
      (\ hs ->
         any (\ p -> not (isPart (heldAt hs p)) && isPart (heldAt h p))
           (partNames v))
      nexts

copiesFor :: MachineI -> [View] -> [Held] -> Held -> [Stmt]
copiesFor mi vs nexts h
  = concatMap
      (\ v ->
         map (\ op -> Assign (snd op) (narrow mi v (fst op) (snd op)))
           (filter
              (\ op ->
                 isWhole (heldAt h (regName (snd op))) &&
                   any (\ hs -> not (isWhole (heldAt hs (regName (snd op))))) nexts)
              (vParts v)))
      vs

endSync :: MachineI -> [View] -> [Held] -> ([Stmt], Held) -> [Stmt]
endSync mi vs nexts p = fst p ++ copiesFor mi vs nexts (snd p)

nextsOf :: Ins -> Term -> [Held]
nextsOf ins t
  = map (\ s -> fromMaybe emptyNM (insAt ins s))
      (nubI [] (succsOf t))

rewriteWith ::
            MachineI -> [View] -> Ins -> Block -> ([Stmt], Held) -> Block
rewriteWith mi vs ins b p
  = MkBlock (bStart b)
      (fst p ++
         endSync mi vs (nextsOf ins (bTerm b))
           (foldl (merge mi) ([], snd p)
              (filter (liftFor (nextsOf ins (bTerm b)) (snd p)) vs)))
      (mapTerm (readsIn mi vs (snd p)) (bTerm b))

rewriteB :: SepCfg -> [View] -> Ins -> Block -> Block
rewriteB sc vs ins b
  = rewriteWith (scMachine sc) vs ins b
      (body sc vs
         (fromMaybe (start sc vs (bStart b) emptyNM) (insAt ins (bStart b)))
         (bStmts b)
         (bTerm b))

separate :: SepCfg -> [Block] -> [Block]
separate sc bs
  = if null (viewsOf sc) then bs else
      map (rewriteB sc (viewsOf sc) (insOf sc (viewsOf sc) bs)) bs

