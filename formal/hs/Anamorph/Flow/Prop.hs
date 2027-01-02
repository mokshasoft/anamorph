module Anamorph.Flow.Prop where

import           Anamorph.Flow.Live (countF, predMap, visits)
import           Anamorph.Flow.Target (byAddr)
import           Anamorph.Fuel (Fuel(Done, More))
import           Anamorph.IR.Equal (eqE)
import           Anamorph.IR.EvalI (MachineI, bitsI)
import           Anamorph.IR.Expr
  ( Expr(Bin, Const, Logic, MemE, Not, RegE, Rel, Sel, SExt, Shift, Trunc, Un, Unk, ZExt)
  , Reg(MkReg, regName, regW)
  , RelOp(Eq)
  , eqW
  )
import           Anamorph.IR.Simplify (cnst, simplifyT)
import           Anamorph.IR.Stmt
  ( Arg(MkArg, argReg, argVal)
  , Block(MkBlock, bStart, bStmts, bTerm)
  , Conv
  , Res(resVar)
  , Stmt(Assign, Call, Comment, Goto, IfGoto, Intrinsic, Ret, Store, Switch, Todo)
  , Term(TEnd, TFall, TGoto, TIf, TRet, TSwitch)
  , stmtExprs
  , succsOf
  , termExprs
  )
import           Anamorph.Prim.Containers
  ( AddrMap
  , NameMap
  , emptyM
  , emptyNM
  , filterNM
  , filterWithKeyNM
  , findWithDefaultM
  , fromListNM
  , insertM
  , insertNM
  , intersectionWithNM
  , keysNM
  , lookupM
  , lookupNM
  , mapMaybeNM
  , memberM
  , memberNM
  , sizeNM
  , toListNM
  , unionNM
  )
import           Anamorph.Prim.GHC (divI, modI, pow2)
import           Data.Maybe (fromMaybe)

data PropCfg = MkPropCfg{pcIO :: String -> Bool,
                         pcVirtual :: String -> Bool, pcModes :: [String],
                         pcModesAtCalls :: [(String, Integer)],
                         pcOverlaps :: String -> [String], pcParts :: String -> [String],
                         pcSplit :: String -> [String], pcClobbers :: Conv -> [String],
                         pcRegAt :: String -> Maybe Reg, pcMachine :: MachineI}

callChanges :: PropCfg -> Conv -> [Res] -> [String]
callChanges cfg c res
  = pcClobbers cfg c ++ map (\ x -> regName (resVar x)) res

substWith :: (Reg -> Maybe Expr) -> Expr -> Expr
substWith _ (Const w k) = Const w k
substWith f (RegE r) = fromMaybe (RegE r) (f r)
substWith f (MemE w a) = MemE w (substWith f a)
substWith f (Bin o a b) = Bin o (substWith f a) (substWith f b)
substWith f (Shift o a b) = Shift o (substWith f a) (substWith f b)
substWith f (Rel o a b) = Rel o (substWith f a) (substWith f b)
substWith f (Logic o a b) = Logic o (substWith f a) (substWith f b)
substWith f (Not a) = Not (substWith f a)
substWith f (Un o a) = Un o (substWith f a)
substWith f (ZExt w a) = ZExt w (substWith f a)
substWith f (SExt w a) = SExt w (substWith f a)
substWith f (Trunc w a) = Trunc w (substWith f a)
substWith f (Sel c a b)
  = Sel (substWith f c) (substWith f a) (substWith f b)
substWith _ (Unk w t) = Unk w t

regsOf :: Expr -> [Reg]
regsOf (Const _ _) = []
regsOf (RegE r) = [r]
regsOf (MemE _ a) = regsOf a
regsOf (Bin _ a b) = regsOf a ++ regsOf b
regsOf (Shift _ a b) = regsOf a ++ regsOf b
regsOf (Rel _ a b) = regsOf a ++ regsOf b
regsOf (Logic _ a b) = regsOf a ++ regsOf b
regsOf (Not a) = regsOf a
regsOf (Un _ a) = regsOf a
regsOf (ZExt _ a) = regsOf a
regsOf (SExt _ a) = regsOf a
regsOf (Trunc _ a) = regsOf a
regsOf (Sel c a b) = regsOf c ++ regsOf a ++ regsOf b
regsOf (Unk _ _) = []

hasMem :: Expr -> Bool
hasMem (Const _ _) = False
hasMem (RegE _) = False
hasMem (MemE _ _) = True
hasMem (Bin _ a b) = hasMem a || hasMem b
hasMem (Shift _ a b) = hasMem a || hasMem b
hasMem (Rel _ a b) = hasMem a || hasMem b
hasMem (Logic _ a b) = hasMem a || hasMem b
hasMem (Not a) = hasMem a
hasMem (Un _ a) = hasMem a
hasMem (ZExt _ a) = hasMem a
hasMem (SExt _ a) = hasMem a
hasMem (Trunc _ a) = hasMem a
hasMem (Sel c a b) = hasMem c || hasMem a || hasMem b
hasMem (Unk _ _) = False

hasUnk :: Expr -> Bool
hasUnk (Const _ _) = False
hasUnk (RegE _) = False
hasUnk (MemE _ a) = hasUnk a
hasUnk (Bin _ a b) = hasUnk a || hasUnk b
hasUnk (Shift _ a b) = hasUnk a || hasUnk b
hasUnk (Rel _ a b) = hasUnk a || hasUnk b
hasUnk (Logic _ a b) = hasUnk a || hasUnk b
hasUnk (Not a) = hasUnk a
hasUnk (Un _ a) = hasUnk a
hasUnk (ZExt _ a) = hasUnk a
hasUnk (SExt _ a) = hasUnk a
hasUnk (Trunc _ a) = hasUnk a
hasUnk (Sel c a b) = hasUnk c || hasUnk a || hasUnk b
hasUnk (Unk _ _) = True

alwaysUnk :: Expr -> Bool
alwaysUnk (Const _ _) = False
alwaysUnk (RegE _) = False
alwaysUnk (MemE _ a) = alwaysUnk a
alwaysUnk (Bin _ a b) = alwaysUnk a || alwaysUnk b
alwaysUnk (Shift _ a b) = alwaysUnk a || alwaysUnk b
alwaysUnk (Rel _ a b) = alwaysUnk a || alwaysUnk b
alwaysUnk (Logic _ a _) = alwaysUnk a
alwaysUnk (Not a) = alwaysUnk a
alwaysUnk (Un _ a) = alwaysUnk a
alwaysUnk (ZExt _ a) = alwaysUnk a
alwaysUnk (SExt _ a) = alwaysUnk a
alwaysUnk (Trunc _ a) = alwaysUnk a
alwaysUnk (Sel c a b) = alwaysUnk c || alwaysUnk a && alwaysUnk b
alwaysUnk (Unk _ _) = True

sizeE :: Integer -> Expr -> Integer -> Integer
sizeE lim e n = if (<) lim n then n else sizeGo lim e n ((+) n 1)

sizeGo :: Integer -> Expr -> Integer -> Integer -> Integer
sizeGo _ (Const _ _) _ m = m
sizeGo _ (RegE _) _ m = m
sizeGo lim (MemE _ a) _ m = sizeE lim a m
sizeGo lim (Bin _ a b) _ m = sizeE lim a (sizeE lim b m)
sizeGo lim (Shift _ a b) _ m = sizeE lim a (sizeE lim b m)
sizeGo lim (Rel _ a b) _ m = sizeE lim a (sizeE lim b m)
sizeGo lim (Logic _ a b) _ m = sizeE lim a (sizeE lim b m)
sizeGo lim (Not a) _ m = sizeE lim a m
sizeGo lim (Un _ a) _ m = sizeE lim a m
sizeGo lim (ZExt _ a) n _ = sizeE lim a n
sizeGo lim (SExt _ a) n _ = sizeE lim a n
sizeGo lim (Trunc _ a) n _ = sizeE lim a n
sizeGo lim (Sel c a b) _ m
  = sizeE lim c (sizeE lim a (sizeE lim b m))
sizeGo _ (Unk _ _) _ m = m

exprSize :: Integer -> Expr -> Integer
exprSize lim e = sizeE lim e 0

maxInline :: Integer
maxInline = 60

lengthI :: [a] -> Integer
lengthI xs = foldr (\ _ n -> (+) n 1) 0 xs

takeI :: Integer -> [a] -> [a]
takeI _ [] = []
takeI n (x : xs) = if (<=) n 0 then [] else x : takeI ((-) n 1) xs

nubI :: [Integer] -> [Integer] -> [Integer]
nubI _ [] = []
nubI seen (x : xs)
  = if elem x seen then nubI seen xs else x : nubI (x : seen) xs

nubName :: [String] -> [Reg] -> [Reg]
nubName _ [] = []
nubName seen (r : rs)
  = if elem (regName r) seen then nubName seen rs else
      r : nubName (regName r : seen) rs

allJust :: [Maybe a] -> Maybe [a]
allJust [] = Just []
allJust (Nothing : _) = Nothing
allJust (Just x : xs) = fmap (x :) (allJust xs)

data Bind = MkBind{bReg :: Reg, bVal :: Expr}

eqBind :: Bind -> Bind -> Bool
eqBind b c
  = (Prelude.==) (regName (bReg b)) (regName (bReg c)) &&
      eqW (regW (bReg b)) (regW (bReg c)) && eqE (bVal b) (bVal c)

eqMB :: Maybe Bind -> Bind -> Bool
eqMB Nothing _ = False
eqMB (Just b) c = eqBind b c

type Env = NameMap Bind

lookupAt :: Reg -> Maybe Bind -> Maybe Expr
lookupAt _ Nothing = Nothing
lookupAt r (Just b)
  = if eqW (regW r) (regW (bReg b)) then Just (bVal b) else Nothing

lookupE :: Reg -> Env -> Maybe Expr
lookupE r env = lookupAt r (lookupNM (regName r) env)

bind :: Reg -> Expr -> Env -> Env
bind r e env = insertNM (regName r) (MkBind r e) env

subst :: PropCfg -> Env -> Expr -> Expr
subst cfg env e
  = simplifyT (pcMachine cfg) (substWith (\ r -> lookupE r env) e)

mentions :: String -> Expr -> Bool
mentions n e = elem n (map (\ r -> regName r) (regsOf e))

bindMentions :: String -> Bind -> Bool
bindMentions n b = mentions n (bVal b)

regNamed :: Expr -> Maybe Reg
regNamed (RegE r) = Just r
regNamed _ = Nothing

isConstE :: Expr -> Bool
isConstE (Const _ _) = True
isConstE _ = False

flagVar :: String -> String
flagVar r
  = map (\ c -> if (Prelude.==) c '.' then '_' else c) r ++ "_"

endsWith :: String -> String -> Bool
endsWith s [] = (Prelude.==) s []
endsWith s (c : cs) = (Prelude.==) s (c : cs) || endsWith s cs

freshShaped :: String -> Bool
freshShaped n
  = endsWith "_" n || endsWith "_was" n || endsWith "_ret" n

flagReg :: Reg -> Reg
flagReg r = MkReg (flagVar (regName r)) (regW r)

isFlagCopyM :: String -> Maybe Reg -> Bool
isFlagCopyM _ Nothing = False
isFlagCopyM k (Just v) = (Prelude.==) (regName v) (flagVar k)

isFlagCopy :: String -> Bind -> Bool
isFlagCopy k b = isFlagCopyM k (regNamed (bVal b))

keptFlag :: PropCfg -> String -> Bool
keptFlag cfg r = pcVirtual cfg r && notElem r (pcModes cfg)

touched :: PropCfg -> String -> [String]
touched cfg r
  = pcOverlaps cfg r ++ concatMap (pcOverlaps cfg) (pcParts cfg r)

invalidate :: PropCfg -> String -> Env -> Env
invalidate cfg r env
  = filterWithKeyNM
      (\ k v ->
         notElem k (touched cfg r) &&
           not (any (\ o -> bindMentions o v) (touched cfg r)))
      env

regBind :: String -> Integer -> Reg -> [(String, Bind)]
regBind n v r = [(n, MkBind r (cnst (regW r) v))]

constB :: PropCfg -> String -> Integer -> [(String, Bind)]
constB cfg n v = maybe [] (regBind n v) (pcRegAt cfg n)

modesAtCalls :: PropCfg -> Env
modesAtCalls cfg
  = fromListNM
      (concatMap
         (\ nv ->
            maybe [] (\ r -> [(regName r, MkBind r (cnst (regW r) (snd nv)))])
              (pcRegAt cfg (fst nv)))
         (pcModesAtCalls cfg))

modesAfter :: PropCfg -> Conv -> Env
modesAfter cfg c
  = filterWithKeyNM (\ k _ -> elem k (pcClobbers cfg c))
      (modesAtCalls cfg)

bitsOf :: PropCfg -> String -> Integer
bitsOf cfg n = maybe 0 (\ r -> bitsI (regW r)) (pcRegAt cfg n)

constVal :: String -> Expr -> [(String, Integer)]
constVal k (Const _ v) = [(k, v)]
constVal _ _ = []

modelW :: PropCfg -> String -> Bind -> Bool
modelW cfg k b
  = maybe False (\ q -> eqW (regW (bReg b)) (regW q)) (pcRegAt cfg k)

constAt :: PropCfg -> String -> Bind -> [(String, Integer)]
constAt cfg k b
  = if modelW cfg k b then constVal k (bVal b) else []

consts :: PropCfg -> Env -> [(String, Integer)]
consts cfg env
  = concatMap (\ kb -> constAt cfg (fst kb) (snd kb)) (toListNM env)

wholeStep ::
          PropCfg ->
            String -> Maybe Integer -> Maybe Integer -> Maybe Integer
wholeStep cfg h (Just v) (Just rest)
  = Just
      ((+) (modI v (pow2 (bitsOf cfg h)))
         ((*) (pow2 (bitsOf cfg h)) rest))
wholeStep _ _ (Just _) Nothing = Nothing
wholeStep _ _ Nothing _ = Nothing

wholeVal ::
         PropCfg -> [(String, Integer)] -> [String] -> Maybe Integer
wholeVal _ _ [] = Just 0
wholeVal cfg cs (h : hs)
  = wholeStep cfg h (lookup h cs) (wholeVal cfg cs hs)

lows :: PropCfg -> Env -> [(String, Bind)]
lows cfg env
  = concatMap
      (\ wv ->
         if null (pcSplit cfg (fst wv)) then
           concatMap
             (\ p ->
                if not ((Prelude.==) p (fst wv)) && not (memberNM p env) then
                  constB cfg p (modI (snd wv) (pow2 (bitsOf cfg p))) else [])
             (pcParts cfg (fst wv))
           else [])
      (consts cfg env)

wholeOf :: PropCfg -> Env -> String -> [(String, Bind)]
wholeOf cfg env w
  = if not (null (pcSplit cfg w)) && not (memberNM w env) then
      maybe [] (constB cfg w)
        (wholeVal cfg (consts cfg env) (pcSplit cfg w))
      else []

wholes :: PropCfg -> Env -> [(String, Bind)]
wholes cfg env
  = concatMap
      (\ h ->
         concatMap
           (\ w -> if not ((Prelude.==) w h) then wholeOf cfg env w else [])
           (pcOverlaps cfg h))
      (keysNM env)

halfOf :: PropCfg -> Env -> Integer -> String -> [(String, Bind)]
halfOf cfg env v h
  = if not (memberNM h env) then
      constB cfg h (modI v (pow2 (bitsOf cfg h))) else []

halvesFrom ::
           PropCfg -> Env -> Integer -> [String] -> [(String, Bind)]
halvesFrom _ _ _ [] = []
halvesFrom cfg env v (h : hs)
  = halfOf cfg env v h ++
      halvesFrom cfg env (divI v (pow2 (bitsOf cfg h))) hs

halves :: PropCfg -> Env -> [(String, Bind)]
halves cfg env
  = concatMap
      (\ wv -> halvesFrom cfg env (snd wv) (pcSplit cfg (fst wv)))
      (consts cfg env)

withSplits :: PropCfg -> Env -> Env
withSplits cfg env
  = unionNM env
      (fromListNM (wholes cfg env ++ halves cfg env ++ lows cfg env))

type State = ([Stmt], Env)

dropped :: PropCfg -> String -> String -> Env -> [Stmt]
dropped cfg x except env
  = map (\ kv -> Assign (bReg (snd kv)) (bVal (snd kv)))
      (filter
         (\ kv ->
            not ((Prelude.==) (fst kv) except) &&
              pcVirtual cfg (fst kv) && bindMentions x (snd kv))
         (toListNM env))

writeVar :: PropCfg -> Reg -> Reg -> Expr -> State -> State
writeVar cfg x r e st
  = (dropped cfg (regName x) (regName r) (snd st) ++
       (Assign x e : fst st),
     bind r (RegE x)
       (filterNM (\ w -> not (bindMentions (regName x) w)) (snd st)))

wasReg :: Reg -> Reg
wasReg r = MkReg (flagVar (regName r) ++ "_was") (regW r)

saves :: Bind -> Bool
saves b
  = not (alwaysUnk (bVal b)) && not (isFlagCopy (regName (bReg b)) b)

saveAt :: PropCfg -> State -> Maybe Bind -> State
saveAt _ st Nothing = st
saveAt cfg st (Just b)
  = if saves b then
      writeVar cfg (wasReg (bReg b)) (bReg b) (bVal b) st else st

save :: PropCfg -> State -> String -> State
save cfg st j = saveAt cfg st (lookupNM j (snd st))

depsOf :: String -> Reg -> Env -> [String]
depsOf k var env
  = map (\ r -> fst r)
      (filter
         (\ jw ->
            not ((Prelude.==) (fst jw) k) &&
              bindMentions (regName var) (snd jw))
         (toListNM env))

copyDone :: PropCfg -> Reg -> Bind -> State -> State
copyDone cfg var b st
  = writeVar cfg var (bReg b)
      (fromMaybe (RegE (bReg b)) (lookupE (bReg b) (snd st)))
      st

copyFlagIn ::
           PropCfg -> Fuel -> [String] -> State -> String -> State
copyFlagIn cfg Done _ st k = save cfg st k
copyFlagIn cfg (More f) busy st k
  = copyFound cfg f busy st k (lookupNM k (snd st))

copyFound ::
          PropCfg ->
            Fuel -> [String] -> State -> String -> Maybe Bind -> State
copyFound _ _ _ st _ Nothing = st
copyFound cfg f busy st k (Just b)
  = if not (isFlagCopy k b) && not (alwaysUnk (bVal b)) then
      copyDone cfg (flagReg (bReg b)) b
        (foldl (before cfg f busy k) st
           (depsOf k (flagReg (bReg b)) (snd st)))
      else st

before ::
       PropCfg -> Fuel -> [String] -> String -> State -> String -> State
before cfg f busy k st j
  = if elem j busy then save cfg st j else
      copyFlagIn cfg f (k : busy) st j

copyFuel :: Env -> Fuel
copyFuel env = More (countF (keysNM env))

copyFlag :: PropCfg -> State -> String -> State
copyFlag cfg st k = copyFlagIn cfg (copyFuel (snd st)) [] st k

keepBut :: PropCfg -> String -> [Stmt] -> Env -> Env -> State
keepBut cfg rn out env0 after
  = foldl (copyFlag cfg) (out, env0)
      (map (\ r -> fst r)
         (filter
            (\ kv ->
               not ((Prelude.==) (fst kv) rn) &&
                 keptFlag cfg (fst kv) &&
                   not (isFlagCopy (fst kv) (snd kv)) &&
                     not (eqMB (lookupNM (fst kv) after) (snd kv)))
            (toListNM env0)))

keep :: PropCfg -> [Stmt] -> Env -> Env -> State
keep cfg out env0 after = keepBut cfg "" out env0 after

keepAll :: PropCfg -> [Stmt] -> Env -> State
keepAll cfg out env0
  = foldl (copyFlag cfg) (out, env0)
      (map (\ r -> fst r)
         (filter
            (\ kv ->
               keptFlag cfg (fst kv) && not (isFlagCopy (fst kv) (snd kv)))
            (toListNM env0)))

small :: Expr -> Bool
small x = (<=) (exprSize maxInline x) maxInline

selfSet :: PropCfg -> Reg -> Maybe Reg -> Bool
selfSet _ _ Nothing = False
selfSet cfg r (Just r2)
  = (Prelude.==) (regName r2) (regName r) &&
      not (pcIO cfg (regName r)) && not (pcVirtual cfg (regName r))

okBind :: PropCfg -> Reg -> Expr -> Bool
okBind cfg r e
  = not (pcIO cfg (regName r)) &&
      not (any (\ o -> mentions o e) (pcOverlaps cfg (regName r))) &&
        (pcVirtual cfg (regName r) ||
           not (hasMem e) && not (hasUnk e) && small e)

outSet :: PropCfg -> Reg -> Expr -> [Stmt] -> [Stmt]
outSet cfg r e out0
  = if pcVirtual cfg (regName r) && okBind cfg r e then out0 else
      Assign r e : out0

envSet :: PropCfg -> Reg -> Expr -> Env -> Env
envSet cfg r e env1
  = if okBind cfg r e then bind r e env1 else env1

setWith :: PropCfg -> Reg -> Expr -> [Stmt] -> Env -> State
setWith cfg r e out0 env1
  = if keptFlag cfg (regName r) && (not (small e) || hasMem e) then
      copyFlag cfg (outSet cfg r e out0, envSet cfg r e env1) (regName r)
      else (outSet cfg r e out0, envSet cfg r e env1)

setAfter :: PropCfg -> Reg -> Expr -> State -> State
setAfter cfg r e st0
  = setWith cfg r (subst cfg (withSplits cfg (snd st0)) e) (fst st0)
      (invalidate cfg (regName r) (snd st0))

stepSet :: PropCfg -> State -> Reg -> Expr -> State
stepSet cfg st r e
  = if
      selfSet cfg r (regNamed (subst cfg (withSplits cfg (snd st)) e))
      then st else
      setAfter cfg r e
        (keepBut cfg (regName r) (fst st) (snd st)
           (invalidate cfg (regName r) (snd st)))

noMem :: Env -> Env
noMem env = filterNM (\ b -> not (hasMem (bVal b))) env

storeAfter :: PropCfg -> Expr -> Expr -> State -> State
storeAfter cfg a e st1
  = (Store (subst cfg (withSplits cfg (snd st1)) a)
       (subst cfg (withSplits cfg (snd st1)) e)
       : fst st1,
     noMem (snd st1))

stepStore :: PropCfg -> State -> Expr -> Expr -> State
stepStore cfg st a e
  = storeAfter cfg a e (keep cfg (fst st) (snd st) (noMem (snd st)))

changedOf :: PropCfg -> Conv -> [Res] -> [String]
changedOf cfg c res
  = concatMap (pcOverlaps cfg) (callChanges cfg c res)

survive :: [String] -> String -> Bind -> Bool
survive ch k b
  = not (elem k ch) &&
      not (hasMem (bVal b)) &&
        not (any (\ r -> elem (regName r) ch) (regsOf (bVal b)))

substArg :: PropCfg -> Env -> Arg -> Arg
substArg cfg env a = MkArg (argReg a) (subst cfg env (argVal a))

retName :: String -> String
retName k = flagVar k ++ "_ret"

retReg :: Reg -> Reg
retReg r = MkReg (retName (regName r)) (regW r)

retFlags :: PropCfg -> [String] -> [Reg]
retFlags cfg ch
  = nubName []
      (concatMap (\ k -> maybe [] (\ r -> [r]) (pcRegAt cfg k))
         (filter (keptFlag cfg) ch))

retCopies :: PropCfg -> [String] -> State -> State
retCopies cfg ch st
  = foldl (\ s r -> writeVar cfg (retReg r) r (RegE r) s) st
      (retFlags cfg ch)

callAfter ::
          PropCfg ->
            [String] -> Expr -> Conv -> [Arg] -> [Res] -> State -> State
callAfter cfg ch t c args res st1
  = retCopies cfg ch
      (Call (subst cfg (withSplits cfg (snd st1)) t) c
         (map (substArg cfg (withSplits cfg (snd st1))) args)
         res
         : fst st1,
       unionNM (modesAfter cfg c)
         (filterWithKeyNM (survive ch) (snd st1)))

stepCallCh ::
           PropCfg ->
             [String] -> State -> Expr -> Conv -> [Arg] -> [Res] -> State
stepCallCh cfg ch st t c args res
  = callAfter cfg ch t c args res
      (keep cfg (fst st) (snd st)
         (filterWithKeyNM (survive ch) (snd st)))

step :: PropCfg -> State -> Stmt -> State
step cfg st (Assign r e) = stepSet cfg st r e
step cfg st (Store a e) = stepStore cfg st a e
step cfg st (Call t c xs rs)
  = stepCallCh cfg (changedOf cfg c rs) st t c xs rs
step cfg st (Todo t rd)
  = (Todo t rd : fst (keepAll cfg (fst st) (snd st)), emptyNM)
step _ st Ret = (Ret : fst st, snd st)
step _ st (Goto g) = (Goto g : fst st, snd st)
step _ st (IfGoto c g) = (IfGoto c g : fst st, snd st)
step _ st (Switch e ts) = (Switch e ts : fst st, snd st)
step _ st (Intrinsic t) = (Intrinsic t : fst st, snd st)
step _ st (Comment t) = (Comment t : fst st, snd st)

setRegs :: Stmt -> [Reg]
setRegs (Assign r _) = [r]
setRegs _ = []

setNames :: Stmt -> [String]
setNames s = map (\ r -> regName r) (setRegs s)

blockFlags :: PropCfg -> Block -> [Reg]
blockFlags cfg b
  = nubName []
      (filter (\ r -> keptFlag cfg (regName r))
         (concatMap (\ s -> concatMap regsOf (stmtExprs s)) (bStmts b) ++
            concatMap regsOf (termExprs (bTerm b)) ++
              concatMap setRegs (bStmts b)))

mapTerm :: (Expr -> Expr) -> Term -> Term
mapTerm f (TRet xs)
  = TRet (map (\ a -> MkArg (argReg a) (f (argVal a))) xs)
mapTerm f (TIf c g n) = TIf (f c) g n
mapTerm f (TSwitch e ts) = TSwitch (f e) ts
mapTerm _ (TFall n) = TFall n
mapTerm _ (TGoto g) = TGoto g
mapTerm _ TEnd = TEnd

endOut :: State -> State -> Env
endOut st stEnd
  = unionNM
      (filterNM
         (\ v ->
            not
              (any (\ c -> bindMentions c v)
                 (concatMap setNames
                    (takeI ((-) (lengthI (fst stEnd)) (lengthI (fst st)))
                       (fst stEnd)))))
         (snd st))
      (snd stEnd)

blockWith :: PropCfg -> Block -> Env -> [Stmt] -> (Block, Env)
blockWith cfg b envOut outEnd
  = (MkBlock (bStart b) (reverse outEnd)
       (mapTerm (subst cfg (withSplits cfg envOut)) (bTerm b)),
     envOut)

blockEnd :: PropCfg -> Block -> State -> State -> (Block, Env)
blockEnd cfg b st stEnd
  = blockWith cfg b (endOut st stEnd) (fst stEnd)

blockFrom :: PropCfg -> Block -> State -> (Block, Env)
blockFrom cfg b st
  = blockEnd cfg b st (keepAll cfg (fst st) (snd st))

propagateBlock :: PropCfg -> Env -> Block -> (Block, Env)
propagateBlock cfg seed0 b
  = blockFrom cfg b
      (foldl (step cfg)
         ([],
          unionNM seed0
            (fromListNM
               (map (\ k -> (regName k, MkBind k (RegE (flagReg k))))
                  (blockFlags cfg b))))
         (bStmts b))

agreeE :: Env -> Env -> Env
agreeE x y
  = mapMaybeNM id
      (intersectionWithNM
         (\ u v -> if eqBind u v then Just u else Nothing)
         x
         y)

agreeAll :: Env -> [Env] -> Env
agreeAll e [] = e
agreeAll e (x : xs) = agreeE e (agreeAll x xs)

agreeOf :: Env -> Maybe [Env] -> Env
agreeOf modes (Just (e : es)) = unionNM modes (agreeAll e es)
agreeOf modes _ = modes

seedOf ::
       Integer ->
         AddrMap Env -> AddrMap Env -> Integer -> [Integer] -> Env
seedOf _ seeds _ a [] = findWithDefaultM emptyNM a seeds
seedOf entry seeds ends a (p : ps)
  = if not ((Prelude.==) a entry) && all (\ q -> (<) q a) (p : ps)
      then
      agreeOf (findWithDefaultM emptyNM a seeds)
        (allJust (map (\ q -> lookupM q ends) (p : ps)))
      else findWithDefaultM emptyNM a seeds

propGo ::
       PropCfg ->
         Integer ->
           AddrMap Env ->
             AddrMap [Integer] -> AddrMap Env -> [Block] -> [Block]
propGo _ _ _ _ _ [] = []
propGo cfg entry seeds preds ends (b : rest)
  = propNext cfg entry seeds preds ends rest b
      (propagateBlock cfg
         (seedOf entry seeds ends (bStart b)
            (nubI [] (findWithDefaultM [] (bStart b) preds)))
         b)

propNext ::
         PropCfg ->
           Integer ->
             AddrMap Env ->
               AddrMap [Integer] ->
                 AddrMap Env -> [Block] -> Block -> (Block, Env) -> [Block]
propNext cfg entry seeds preds ends rest b r
  = fst r :
      propGo cfg entry seeds preds (insertM (bStart b) (snd r) ends) rest

propagateAll ::
             PropCfg -> Integer -> AddrMap Env -> [Block] -> [Block]
propagateAll cfg entry seeds bs
  = propGo cfg entry seeds (predMap bs) emptyM bs

isConstB :: Bind -> Bool
isConstB b = isConstE (bVal b)

pushAt ::
       Env ->
         AddrMap Env ->
           [Integer] -> Integer -> Maybe Env -> (AddrMap Env, [Integer])
pushAt out ins ch s Nothing = (insertM s out ins, s : ch)
pushAt out ins ch s (Just old)
  = if
      not
        ((Prelude.==)
           (sizeNM (filterWithKeyNM (\ k -> eqMB (lookupNM k out)) old))
           (sizeNM old))
      then
      (insertM s (filterWithKeyNM (\ k -> eqMB (lookupNM k out)) old)
         ins,
       s : ch)
      else (ins, ch)

push ::
     Env ->
       (AddrMap Env, [Integer]) -> Integer -> (AddrMap Env, [Integer])
push out st s = pushAt out (fst st) (snd st) s (lookupM s (fst st))

modeOut :: PropCfg -> AddrMap Env -> Integer -> Block -> Env
modeOut cfg ins a b
  = filterWithKeyNM (\ k v -> elem k (pcModes cfg) && isConstB v)
      (snd (propagateBlock cfg (findWithDefaultM emptyNM a ins) b))

modeGo ::
       PropCfg ->
         AddrMap Block -> Fuel -> AddrMap Env -> [Integer] -> AddrMap Env
modeGo _ _ Done ins _ = ins
modeGo _ _ (More _) ins [] = ins
modeGo cfg byA (More f) ins (a : work)
  = modeAt cfg byA f ins work a (lookupM a byA)

modeAt ::
       PropCfg ->
         AddrMap Block ->
           Fuel ->
             AddrMap Env -> [Integer] -> Integer -> Maybe Block -> AddrMap Env
modeAt cfg byA f ins work _ Nothing = modeGo cfg byA f ins work
modeAt cfg byA f ins work a (Just b)
  = modeAfter cfg byA f work
      (foldl (push (modeOut cfg ins a b)) (ins, []) (succsOf (bTerm b)))

modeAfter ::
          PropCfg ->
            AddrMap Block ->
              Fuel -> [Integer] -> (AddrMap Env, [Integer]) -> AddrMap Env
modeAfter cfg byA f work st
  = modeGo cfg byA f (fst st) (work ++ snd st)

modeDataflow :: PropCfg -> Integer -> [Block] -> AddrMap Env
modeDataflow cfg entry bs
  = modeGo cfg (byAddr bs) visits
      (insertM entry (modesAtCalls cfg) emptyM)
      [entry]

selHereR :: PropCfg -> Expr -> Expr -> Bool
selHereR cfg (RegE m) (Const _ _) = elem (regName m) (pcModes cfg)
selHereR _ _ _ = False

selHere :: PropCfg -> Expr -> Bool
selHere cfg (Sel (Rel Eq a k) (RegE _) _) = selHereR cfg a k
selHere _ _ = False

selects :: PropCfg -> Expr -> Bool
selects cfg (Const w k) = selHere cfg (Const w k)
selects cfg (RegE r) = selHere cfg (RegE r)
selects cfg (MemE _ a) = selects cfg a
selects cfg (Bin _ a b) = selects cfg a || selects cfg b
selects cfg (Shift _ a b) = selects cfg a || selects cfg b
selects cfg (Rel _ a b) = selects cfg a || selects cfg b
selects cfg (Logic _ a b) = selects cfg a || selects cfg b
selects cfg (Not a) = selects cfg a
selects cfg (Un _ a) = selects cfg a
selects cfg (ZExt _ a) = selects cfg a
selects cfg (SExt _ a) = selects cfg a
selects cfg (Trunc _ a) = selects cfg a
selects cfg (Sel c a b)
  = selHere cfg (Sel c a b) ||
      selects cfg c || selects cfg a || selects cfg b
selects _ (Unk _ _) = False

mapStmtE :: (Expr -> Expr) -> Stmt -> Stmt
mapStmtE f (Assign r e) = Assign r (f e)
mapStmtE f (Store a e) = Store (f a) (f e)
mapStmtE f (Call t c xs rs)
  = Call (f t) c (map (\ a -> MkArg (argReg a) (f (argVal a))) xs) rs
mapStmtE f (IfGoto c g) = IfGoto (f c) g
mapStmtE f (Switch e ts) = Switch (f e) ts
mapStmtE _ Ret = Ret
mapStmtE _ (Goto g) = Goto g
mapStmtE _ (Intrinsic t) = Intrinsic t
mapStmtE _ (Comment t) = Comment t
mapStmtE _ (Todo t rd) = Todo t rd

forget :: [String] -> Env -> Env
forget ns env = filterWithKeyNM (\ k _ -> not (elem k ns)) env

selMode :: PropCfg -> State -> Reg -> Expr -> State
selMode cfg st r e
  = (Assign r e : fst st,
     if elem (regName r) (pcModes cfg) && isConstE e then
       bind r e (forget (regName r : pcOverlaps cfg (regName r)) (snd st))
       else forget (regName r : pcOverlaps cfg (regName r)) (snd st))

selAssign :: PropCfg -> State -> Reg -> Expr -> Maybe Reg -> State
selAssign cfg st r e Nothing = selMode cfg st r e
selAssign cfg st r e (Just r2)
  = if
      (Prelude.==) (regName r) (regName r2) && not (pcIO cfg (regName r))
      then st else selMode cfg st r e

selWith :: PropCfg -> State -> Stmt -> State
selWith cfg st (Assign r e) = selAssign cfg st r e (regNamed e)
selWith cfg st (Call t c xs rs)
  = (Call t c xs rs : fst st,
     unionNM (modesAfter cfg c) (forget (changedOf cfg c rs) (snd st)))
selWith _ st (Todo t rd) = (Todo t rd : fst st, emptyNM)
selWith _ st (Store a e) = (Store a e : fst st, snd st)
selWith _ st Ret = (Ret : fst st, snd st)
selWith _ st (Goto g) = (Goto g : fst st, snd st)
selWith _ st (IfGoto c g) = (IfGoto c g : fst st, snd st)
selWith _ st (Switch e ts) = (Switch e ts : fst st, snd st)
selWith _ st (Intrinsic t) = (Intrinsic t : fst st, snd st)
selWith _ st (Comment t) = (Comment t : fst st, snd st)

selStep :: PropCfg -> State -> Stmt -> State
selStep cfg st s = selWith cfg st (mapStmtE (subst cfg (snd st)) s)

selDone :: PropCfg -> Block -> State -> Block
selDone cfg b st
  = MkBlock (bStart b) (reverse (fst st))
      (mapTerm (subst cfg (snd st)) (bTerm b))

selectBlock :: PropCfg -> AddrMap Env -> Block -> Block
selectBlock cfg ins b
  = selDone cfg b
      (foldl (selStep cfg)
         ([], filterNM isConstB (findWithDefaultM emptyNM (bStart b) ins))
         (bStmts b))

blockExprs :: Block -> [Expr]
blockExprs b
  = concatMap stmtExprs (bStmts b) ++ termExprs (bTerm b)

selectRegisters :: PropCfg -> Integer -> [Block] -> [Block]
selectRegisters cfg entry bs
  = if not (any (selects cfg) (concatMap blockExprs bs)) then bs else
      map (selectBlock cfg (modeDataflow cfg entry bs)) bs

blockRegs :: Block -> [Reg]
blockRegs b
  = concatMap regsOf (blockExprs b) ++ concatMap setRegs (bStmts b)

oneWidth :: PropCfg -> Reg -> Bool
oneWidth cfg r
  = not (keptFlag cfg (regName r)) ||
      maybe False (\ r2 -> eqW (regW r) (regW r2))
        (pcRegAt cfg (regName r))

widthsOK :: PropCfg -> [Block] -> Bool
widthsOK cfg bs = all (\ b -> all (oneWidth cfg) (blockRegs b)) bs

once :: [String] -> [String] -> [String]
once _ [] = []
once seen (x : xs)
  = if elem x seen then once seen xs else x : once (x : seen) xs

assigned :: PropCfg -> [Block] -> [String]
assigned cfg bs
  = once []
      (filter (pcVirtual cfg)
         (concatMap (\ b -> concatMap setNames (bStmts b)) bs))

isRetE :: Reg -> Expr -> Bool
isRetE _ (Const _ _) = False
isRetE x (RegE k) = (Prelude.==) (regName x) (retName (regName k))
isRetE _ (MemE _ _) = False
isRetE _ (Bin _ _ _) = False
isRetE _ (Shift _ _ _) = False
isRetE _ (Rel _ _ _) = False
isRetE _ (Logic _ _ _) = False
isRetE _ (Not _) = False
isRetE _ (Un _ _) = False
isRetE _ (ZExt _ _) = False
isRetE _ (SExt _ _) = False
isRetE _ (Trunc _ _) = False
isRetE _ (Sel _ _ _) = False
isRetE _ (Unk _ _) = False

isRetCopy :: Stmt -> Bool
isRetCopy (Assign x e) = isRetE x e
isRetCopy (Store _ _) = False
isRetCopy (Call _ _ _ _) = False
isRetCopy (Todo _ _) = False
isRetCopy Ret = False
isRetCopy (Goto _) = False
isRetCopy (IfGoto _ _) = False
isRetCopy (Switch _ _) = False
isRetCopy (Intrinsic _) = False
isRetCopy (Comment _) = False

cleanE :: [String] -> Expr -> Bool
cleanE asg e = all (\ r -> notElem (regName r) asg) (regsOf e)

cleanStmt :: PropCfg -> [String] -> Stmt -> Bool
cleanStmt cfg asg s
  = isRetCopy s ||
      all (cleanE asg) (stmtExprs s) &&
        all (\ r -> not (pcVirtual cfg (regName r))) (setRegs s)

cleanOut :: PropCfg -> [String] -> Block -> Bool
cleanOut cfg asg b
  = all (cleanStmt cfg asg) (bStmts b) &&
      all (cleanE asg) (termExprs (bTerm b))

subEnv :: Env -> Env -> Bool
subEnv x y
  = all (\ kv -> eqMB (lookupNM (fst kv) y) (snd kv)) (toListNM x)

succOK :: [Block] -> AddrMap Env -> Env -> Integer -> Bool
succOK bs ins out s
  = not (memberM s (byAddr bs)) ||
      maybe True (\ es -> subEnv es out) (lookupM s ins)

modeBlockOK ::
            PropCfg ->
              [String] -> [Block] -> AddrMap Env -> Block -> Env -> Bool
modeBlockOK cfg asg bs ins b e
  = all (succOK bs ins (modeOut cfg ins (bStart b) b))
      (succsOf (bTerm b))
      && cleanOut cfg asg (fst (propagateBlock cfg e b))

modeAtOK ::
         PropCfg ->
           [String] -> [Block] -> AddrMap Env -> Maybe Block -> Bool
modeAtOK _ _ _ _ Nothing = True
modeAtOK cfg asg bs ins (Just b)
  = modeBlockOK cfg asg bs ins b
      (findWithDefaultM emptyNM (bStart b) ins)

modesOK ::
        PropCfg -> [String] -> Integer -> [Block] -> AddrMap Env -> Bool
modesOK cfg asg entry bs ins
  = maybe True (\ e -> subEnv e (modesAtCalls cfg))
      (lookupM entry ins)
      &&
      all
        (\ b -> modeAtOK cfg asg bs ins (lookupM (bStart b) (byAddr bs)))
        bs

propagateChecked ::
                 PropCfg -> Integer -> AddrMap Env -> [Block] -> [Block]
propagateChecked cfg entry seeds bs
  = if
      widthsOK cfg bs &&
        modesOK cfg (assigned cfg bs) entry bs seeds &&
          all (cleanOut cfg (assigned cfg bs))
            (propagateAll cfg entry seeds bs)
      then propagateAll cfg entry seeds bs else bs

modesReal :: PropCfg -> PropCfg
modesReal cfg
  = MkPropCfg (pcIO cfg)
      (\ n -> pcVirtual cfg n && not (elem n (pcModes cfg)))
      (pcModes cfg)
      (pcModesAtCalls cfg)
      (pcOverlaps cfg)
      (pcParts cfg)
      (pcSplit cfg)
      (pcClobbers cfg)
      (pcRegAt cfg)
      (pcMachine cfg)

propagateModes ::
               PropCfg -> Integer -> AddrMap Env -> [Block] -> [Block]
propagateModes cfg entry seeds bs
  = if
      widthsOK cfg bs &&
        modesOK cfg (assigned cfg bs) entry bs seeds &&
          all (cleanOut cfg (assigned cfg bs))
            (propagateAll cfg entry seeds bs)
      then propagateAll cfg entry seeds bs else
      propagateChecked (modesReal cfg) entry seeds bs

selectChecked :: PropCfg -> Integer -> [Block] -> [Block]
selectChecked cfg entry bs
  = if
      widthsOK cfg bs &&
        modesOK cfg (assigned cfg bs) entry bs (modeDataflow cfg entry bs)
      then selectRegisters cfg entry bs else bs

