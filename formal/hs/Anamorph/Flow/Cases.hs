module Anamorph.Flow.Cases where

import           Anamorph.Flow.Control (fuelL)
import           Anamorph.Flow.Live (anyLive, dseWith, liveness, startsOf, succNeeds, validLive)
import           Anamorph.Flow.Prop
  ( Bind(MkBind, bVal)
  , Env
  , exprSize
  , hasMem
  , hasUnk
  , lookupE
  , regsOf
  , substWith
  )
import           Anamorph.Flow.Target (LiveCfg(lcMachine, lcOverlaps), byAddr)
import           Anamorph.Fuel (Fuel(Done, More))
import           Anamorph.IR.Equal (eqE)
import           Anamorph.IR.EvalI (MachineI, bitsI, boolI, mod2I, nonzeroI, signedI)
import           Anamorph.IR.Expr
  ( BinOp(Add, And, Fp, Mul, Or, SDiv, SMod, SMulHi, Sub, UDiv, UMod, UMulHi, Xor)
  , Expr(Bin, Const, Logic, MemE, Not, RegE, Rel, Sel, SExt, Shift, Trunc, Un, Unk, ZExt)
  , LogOp(LAnd, LOr)
  , Reg(regName, regW)
  , RelOp(Eq, FpIs, Ge, Gt, Le, Lt, Ne, UGe, UGt, ULe, ULt)
  , W(W1)
  , eqW
  , ltW
  , widthOf
  )
import           Anamorph.IR.Simplify (simplifyT, total)
import           Anamorph.IR.Stmt
  ( Block(MkBlock, bStart, bStmts, bTerm)
  , Cases(MkCases)
  , Stmt(Assign, Call, Comment, Goto, IfGoto, Intrinsic, Ret, Store, Switch, Todo)
  , Term(TEnd, TFall, TGoto, TIf, TRet, TSwitch)
  , caseFor
  , caseTargets
  )
import           Anamorph.Prim.Containers
  ( AddrMap
  , NameSet
  , emptyNM
  , filterWithKeyNM
  , insertNM
  , lookupM
  )
import           Anamorph.Prim.GHC (divI, pow2)
import           Data.Maybe (isJust)

data XE = XV W
        | XAdd XE W Integer
        | XZ W XE
        | XS W XE

widthX :: XE -> W
widthX (XV w) = w
widthX (XAdd _ w _) = w
widthX (XZ w _) = w
widthX (XS w _) = w

evalXI :: XE -> Integer -> Integer
evalXI (XV _) v = v
evalXI (XAdd q w k) v
  = mod2I (bitsI w) ((+) (evalXI q v) (mod2I (bitsI w) k))
evalXI (XZ _ q) v = evalXI q v
evalXI (XS w q) v
  = mod2I (bitsI w) (signedI (bitsI (widthX q)) (evalXI q v))

data XC = XK Integer
        | XNot XC
        | XAnd XC XC
        | XOr XC XC
        | XRel RelOp XE Integer
        | XRelF RelOp Integer XE

relX :: RelOp -> Integer -> Integer -> Integer -> Bool
relX Eq _ x y = (==) x y
relX Ne _ x y = not ((==) x y)
relX Lt n x y = (<) (signedI n x) (signedI n y)
relX Gt n x y = (<) (signedI n y) (signedI n x)
relX Le n x y = (<=) (signedI n x) (signedI n y)
relX Ge n x y = (<=) (signedI n y) (signedI n x)
relX ULt _ x y = (<) x y
relX UGt _ x y = (<) y x
relX ULe _ x y = (<=) x y
relX UGe _ x y = (<=) y x
relX (FpIs _) _ _ _ = False

intRel :: RelOp -> Bool
intRel (FpIs _) = False
intRel Eq = True
intRel Ne = True
intRel Lt = True
intRel Gt = True
intRel Le = True
intRel Ge = True
intRel ULt = True
intRel UGt = True
intRel ULe = True
intRel UGe = True

condXI :: XC -> Integer -> Integer
condXI (XK k) _ = k
condXI (XNot a) v = boolI ((==) (condXI a v) 0)
condXI (XAnd a b) v
  = if nonzeroI (condXI a v) then boolI (nonzeroI (condXI b v)) else
      0
condXI (XOr a b) v
  = if nonzeroI (condXI a v) then 1 else
      boolI (nonzeroI (condXI b v))
condXI (XRel o q k) v
  = boolI
      (relX o (bitsI (widthX q)) (evalXI q v)
         (mod2I (bitsI (widthX q)) k))
condXI (XRelF o k q) v
  = boolI
      (relX o (bitsI (widthX q)) (mod2I (bitsI (widthX q)) k)
         (evalXI q v))

constOf :: Expr -> Maybe (W, Integer)
constOf (Const w k) = Just (w, k)
constOf (RegE _) = Nothing
constOf (MemE _ _) = Nothing
constOf (Bin _ _ _) = Nothing
constOf (Shift _ _ _) = Nothing
constOf (Rel _ _ _) = Nothing
constOf (Logic _ _ _) = Nothing
constOf (Not _) = Nothing
constOf (Un _ _) = Nothing
constOf (ZExt _ _) = Nothing
constOf (SExt _ _) = Nothing
constOf (Trunc _ _) = Nothing
constOf (Sel _ _ _) = Nothing
constOf (Unk _ _) = Nothing

orElseM :: Maybe a -> Maybe a -> Maybe a
orElseM (Just y) _ = Just y
orElseM Nothing o = o

addOf :: W -> Maybe XE -> Maybe (W, Integer) -> Bool -> Maybe XE
addOf _ _ Nothing _ = Nothing
addOf _ Nothing (Just _) _ = Nothing
addOf wa (Just q) (Just (w, k)) s
  = if eqW wa w then Just (XAdd q w (if s then k else (-) 0 k)) else
      Nothing

extOf :: (W -> XE -> XE) -> W -> W -> Maybe XE -> Maybe XE
extOf _ _ _ Nothing = Nothing
extOf f w wa (Just q)
  = if (<=) (bitsI wa) (bitsI w) then Just (f w q) else Nothing

toXE :: Expr -> Expr -> Maybe XE
toXE x e = if eqE x e then Just (XV (widthOf x)) else toXE2 x e

toXE2 :: Expr -> Expr -> Maybe XE
toXE2 x (Bin o a b) = binX x o a b
toXE2 x (ZExt w a) = extOf XZ w (widthOf a) (toXE x a)
toXE2 x (SExt w a) = extOf XS w (widthOf a) (toXE x a)
toXE2 _ (Const _ _) = Nothing
toXE2 _ (RegE _) = Nothing
toXE2 _ (MemE _ _) = Nothing
toXE2 _ (Shift _ _ _) = Nothing
toXE2 _ (Rel _ _ _) = Nothing
toXE2 _ (Logic _ _ _) = Nothing
toXE2 _ (Not _) = Nothing
toXE2 _ (Un _ _) = Nothing
toXE2 _ (Trunc _ _) = Nothing
toXE2 _ (Sel _ _ _) = Nothing
toXE2 _ (Unk _ _) = Nothing

binX :: Expr -> BinOp -> Expr -> Expr -> Maybe XE
binX x Add a b
  = orElseM (addOf (widthOf a) (toXE x a) (constOf b) True)
      (addOf (widthOf b) (toXE x b) (constOf a) True)
binX x Sub a b = addOf (widthOf a) (toXE x a) (constOf b) False
binX _ Mul _ _ = Nothing
binX _ And _ _ = Nothing
binX _ Or _ _ = Nothing
binX _ Xor _ _ = Nothing
binX _ UDiv _ _ = Nothing
binX _ UMod _ _ = Nothing
binX _ SDiv _ _ = Nothing
binX _ SMod _ _ = Nothing
binX _ UMulHi _ _ = Nothing
binX _ SMulHi _ _ = Nothing
binX _ (Fp _) _ _ = Nothing

relOf :: RelOp -> Maybe XE -> Maybe (W, Integer) -> W -> Maybe XC
relOf _ _ Nothing _ = Nothing
relOf _ Nothing (Just _) _ = Nothing
relOf o (Just q) (Just (w, k)) wq
  = if eqW wq w then Just (XRel o q k) else Nothing

relOfF :: RelOp -> Maybe XE -> Maybe (W, Integer) -> W -> Maybe XC
relOfF _ _ Nothing _ = Nothing
relOfF _ Nothing (Just _) _ = Nothing
relOfF o (Just q) (Just (w, k)) wq
  = if eqW wq w then Just (XRelF o k q) else Nothing

both :: (XC -> XC -> XC) -> Maybe XC -> Maybe XC -> Maybe XC
both _ Nothing _ = Nothing
both _ (Just _) Nothing = Nothing
both f (Just a) (Just b) = Just (f a b)

toXC :: Expr -> Expr -> Maybe XC
toXC _ (Const w k) = Just (XK (mod2I (bitsI w) k))
toXC x (Not a) = fmap XNot (toXC x a)
toXC x (Logic LAnd a b) = both XAnd (toXC x a) (toXC x b)
toXC x (Logic LOr a b) = both XOr (toXC x a) (toXC x b)
toXC x (Rel o a b)
  = if intRel o then
      orElseM (relOf o (toXE x a) (constOf b) (widthOf a))
        (relOfF o (toXE x b) (constOf a) (widthOf b))
      else Nothing
toXC _ (RegE _) = Nothing
toXC _ (MemE _ _) = Nothing
toXC _ (Bin _ _ _) = Nothing
toXC _ (Shift _ _ _) = Nothing
toXC _ (Un _ _) = Nothing
toXC _ (ZExt _ _) = Nothing
toXC _ (SExt _ _) = Nothing
toXC _ (Trunc _ _) = Nothing
toXC _ (Sel _ _ _) = Nothing
toXC _ (Unk _ _) = Nothing

backS :: Integer -> Integer -> Integer -> Integer -> Maybe Integer
backS s h size p
  = if (<) p h then Just p else
      if (<=) ((-) size h) p then Just ((+) ((-) p size) s) else Nothing

backsS :: Integer -> Integer -> Integer -> [Integer] -> [Integer]
backsS _ _ _ [] = []
backsS s h size (p : ps)
  = maybe (backsS s h size ps) (\ q -> q : backsS s h size ps)
      (backS s h size p)

pullX :: XE -> [Integer] -> [Integer]
pullX (XV _) ps = 0 : ps
pullX (XAdd q w k) ps
  = pullX q (map (\ p -> mod2I (bitsI w) ((-) p k)) (0 : ps))
pullX (XZ _ q) ps
  = pullX q
      (filter (\ p -> (<) p (pow2 (bitsI (widthX q)))) (0 : ps))
pullX (XS w q) ps
  = pullX q
      (divI (pow2 (bitsI (widthX q))) 2 :
         backsS (pow2 (bitsI (widthX q))) (divI (pow2 (bitsI (widthX q))) 2)
           (pow2 (bitsI w))
           (0 : ps))

cmpPoints :: XE -> Integer -> [Integer]
cmpPoints q k
  = pullX q
      [mod2I (bitsI (widthX q)) k,
       mod2I (bitsI (widthX q)) ((+) (mod2I (bitsI (widthX q)) k) 1),
       pow2 ((-) (bitsI (widthX q)) 1)]

pointsX :: XC -> [Integer]
pointsX (XK _) = []
pointsX (XNot a) = pointsX a
pointsX (XAnd a b) = pointsX a ++ pointsX b
pointsX (XOr a b) = pointsX a ++ pointsX b
pointsX (XRel _ q k) = cmpPoints q k
pointsX (XRelF _ k q) = cmpPoints q k

keysNext :: [Integer] -> [Integer]
keysNext [] = []
keysNext (k : ks) = k : ((+) k 1 : keysNext ks)

armsPoints :: [([Integer], Integer)] -> [Integer]
armsPoints [] = []
armsPoints ((ks, _) : arms) = keysNext ks ++ armsPoints arms

keyPoints :: Cases -> [Integer]
keyPoints (MkCases arms _) = armsPoints arms

data Tree = Exit Integer
          | Pass Integer Tree
          | IfX Integer XC Tree Tree
          | TabX Integer XE Cases [(Integer, Tree)]

runTree :: Tree -> Integer -> Maybe Integer
runTree (Exit a) _ = Just a
runTree (Pass _ t) v = runTree t v
runTree (IfX _ c t f) v
  = if nonzeroI (condXI c v) then runTree t v else runTree f v
runTree (TabX _ q cs arms) v
  = runArm arms (caseFor cs (evalXI q v)) v

runArm ::
       [(Integer, Tree)] -> Maybe Integer -> Integer -> Maybe Integer
runArm _ Nothing _ = Nothing
runArm arms (Just t) v = runPick arms t v

runPick :: [(Integer, Tree)] -> Integer -> Integer -> Maybe Integer
runPick [] _ _ = Nothing
runPick ((s, st) : arms) t v
  = if (Prelude.==) s t then runTree st v else runPick arms t v

pointsT :: Tree -> [Integer]
pointsT (Exit _) = []
pointsT (Pass _ t) = pointsT t
pointsT (IfX _ c t f) = pointsX c ++ pointsT t ++ pointsT f
pointsT (TabX _ q cs arms)
  = pullX q (keyPoints cs) ++ pointsArms arms

pointsArms :: [(Integer, Tree)] -> [Integer]
pointsArms [] = []
pointsArms ((_, t) : arms) = pointsT t ++ pointsArms arms

innerT :: Tree -> [Integer]
innerT (Exit _) = []
innerT (Pass a t) = a : innerT t
innerT (IfX a _ t f) = a : (innerT t ++ innerT f)
innerT (TabX a _ _ arms) = a : innerArms arms

innerArms :: [(Integer, Tree)] -> [Integer]
innerArms [] = []
innerArms ((_, t) : arms) = innerT t ++ innerArms arms

innerKids :: Tree -> [Integer]
innerKids (Exit _) = []
innerKids (Pass _ t) = innerT t
innerKids (IfX _ _ t f) = innerT t ++ innerT f
innerKids (TabX _ _ _ arms) = innerArms arms

typedE :: Expr -> Bool
typedE (Const w k) = (<=) 0 k && (<) k (pow2 (bitsI w))
typedE (RegE _) = True
typedE (MemE _ a) = typedE a
typedE (Bin _ a b)
  = typedE a && typedE b && eqW (widthOf a) (widthOf b)
typedE (Shift _ a c) = typedE a && typedE c
typedE (Rel _ a b)
  = typedE a && typedE b && eqW (widthOf a) (widthOf b)
typedE (Logic _ a b)
  = typedE a && typedE b && eqW (widthOf a) W1 && eqW (widthOf b) W1
typedE (Not a) = typedE a && eqW (widthOf a) W1
typedE (Un _ a) = typedE a
typedE (ZExt w a) = typedE a && ltW (widthOf a) w
typedE (SExt w a) = typedE a && ltW (widthOf a) w
typedE (Trunc w a) = typedE a && ltW w (widthOf a)
typedE (Sel c a b)
  = typedE c &&
      typedE a &&
        typedE b && eqW (widthOf c) W1 && eqW (widthOf a) (widthOf b)
typedE (Unk _ _) = True

readsOk :: Env -> [String] -> Expr -> Bool
readsOk env d e
  = all (\ r -> isJust (lookupE r env) || not (elem (regName r) d))
      (regsOf e)

substR :: MachineI -> Env -> [String] -> Expr -> Maybe Expr
substR mi env d e
  = if readsOk env d e && typedE (substWith (\ r -> lookupE r env) e)
      then Just (simplifyT mi (substWith (\ r -> lookupE r env) e)) else
      Nothing

small :: Expr -> Bool
small e = (<=) (exprSize 200 e) 200

pureV :: Expr -> Bool
pureV e = not (hasMem e) && not (hasUnk e)

anyIn :: [String] -> [String] -> Bool
anyIn ns ov = any (\ n -> elem n ov) ns

forgetK :: [String] -> Env -> Env
forgetK ov env
  = filterWithKeyNM
      (\ k b ->
         not (elem k ov) &&
           not (anyIn (map (\ r -> regName r) (regsOf (bVal b))) ov))
      env

knownSet :: Reg -> [String] -> Env -> Maybe Expr -> Env
knownSet _ _ env Nothing = env
knownSet q ov env (Just e)
  = if
      small e &&
        eqW (widthOf e) (regW q) &&
          not (anyIn (map (\ r -> regName r) (regsOf e)) ov)
      then insertNM (regName q) (MkBind q e) env else env

knownS :: LiveCfg -> Env -> Stmt -> Env
knownS cfg env (Assign r e)
  = knownSet r (lcOverlaps cfg (regName r))
      (forgetK (lcOverlaps cfg (regName r)) env)
      (if pureV e then substR (lcMachine cfg) env [] e else Nothing)
knownS _ _ (Store _ _) = emptyNM
knownS _ _ Ret = emptyNM
knownS _ _ (Call _ _ _ _) = emptyNM
knownS _ _ (Goto _) = emptyNM
knownS _ _ (IfGoto _ _) = emptyNM
knownS _ _ (Switch _ _) = emptyNM
knownS _ _ (Intrinsic _) = emptyNM
knownS _ _ (Comment _) = emptyNM
knownS _ _ (Todo _ _) = emptyNM

knownAll :: LiveCfg -> Env -> [Stmt] -> Env
knownAll _ env [] = env
knownAll cfg env (s : ss) = knownAll cfg (knownS cfg env s) ss

dropK :: [String] -> Env -> Env
dropK ov env = filterWithKeyNM (\ k _ -> not (elem k ov)) env

setsR ::
      LiveCfg -> Env -> [String] -> [Stmt] -> Maybe (Env, [String])
setsR _ env d [] = Just (env, d)
setsR cfg env d (Assign r e : ss)
  = setR cfg env d r ss
      (if pureV e then substR (lcMachine cfg) env d e else Nothing)
setsR _ _ _ (Store _ _ : _) = Nothing
setsR _ _ _ (Ret : _) = Nothing
setsR _ _ _ (Call _ _ _ _ : _) = Nothing
setsR _ _ _ (Goto _ : _) = Nothing
setsR _ _ _ (IfGoto _ _ : _) = Nothing
setsR _ _ _ (Switch _ _ : _) = Nothing
setsR _ _ _ (Intrinsic _ : _) = Nothing
setsR _ _ _ (Comment _ : _) = Nothing
setsR _ _ _ (Todo _ _ : _) = Nothing

setR ::
     LiveCfg ->
       Env ->
         [String] -> Reg -> [Stmt] -> Maybe Expr -> Maybe (Env, [String])
setR _ _ _ _ _ Nothing = Nothing
setR cfg env d r ss (Just e)
  = if small e && eqW (widthOf e) (regW r) then
      setsR cfg
        (insertNM (regName r) (MkBind r e)
           (dropK (lcOverlaps cfg (regName r)) env))
        (lcOverlaps cfg (regName r) ++ d)
        ss
      else Nothing

data Region = MkRegion{rgCfg :: LiveCfg, rgByA :: AddrMap Block,
                       rgRoot :: Integer, rgTargets :: [Integer], rgX :: Expr}

treeAt ::
       Region -> Fuel -> [Integer] -> Env -> [String] -> Integer -> Tree
treeAt _ Done _ _ _ a = Exit a
treeAt rg (More n) path env d a
  = if
      (Prelude.==) a (rgRoot rg) || elem a path || elem a (rgTargets rg)
      then Exit a else treeBlock rg n path a (lookupM a (rgByA rg)) env d

treeBlock ::
          Region ->
            Fuel ->
              [Integer] -> Integer -> Maybe Block -> Env -> [String] -> Tree
treeBlock _ _ _ a Nothing _ _ = Exit a
treeBlock rg n path a (Just b) env d
  = treeSets rg n path a (bTerm b)
      (setsR (rgCfg rg) env d (bStmts b))

treeSets ::
         Region ->
           Fuel ->
             [Integer] -> Integer -> Term -> Maybe (Env, [String]) -> Tree
treeSets _ _ _ a _ Nothing = Exit a
treeSets rg n path a t (Just (env, d))
  = treeTerm rg n path a env d t

treeTerm ::
         Region ->
           Fuel -> [Integer] -> Integer -> Env -> [String] -> Term -> Tree
treeTerm rg n path a env d (TIf c y m)
  = treeIf rg n path a env d y m (condIn rg env d c)
treeTerm rg n path a env d (TFall m)
  = Pass a (treeAt rg n (a : path) env d m)
treeTerm rg n path a env d (TGoto m)
  = Pass a (treeAt rg n (a : path) env d m)
treeTerm _ _ _ a _ _ (TRet _) = Exit a
treeTerm rg n path a env d (TSwitch e cs)
  = treeTab rg n path a env d cs (xeIn rg env d e)
treeTerm _ _ _ a _ _ TEnd = Exit a

treeIf ::
       Region ->
         Fuel ->
           [Integer] ->
             Integer ->
               Env -> [String] -> Integer -> Integer -> Maybe XC -> Tree
treeIf _ _ _ a _ _ _ _ Nothing = Exit a
treeIf rg n path a env d y m (Just q)
  = IfX a q (treeAt rg n (a : path) env d y)
      (treeAt rg n (a : path) env d m)

treeTab ::
        Region ->
          Fuel ->
            [Integer] ->
              Integer -> Env -> [String] -> Cases -> Maybe XE -> Tree
treeTab _ _ _ a _ _ _ Nothing = Exit a
treeTab rg n path a env d cs (Just q)
  = TabX a q cs (treeArms rg n (a : path) env d (caseTargets cs))

treeArms ::
         Region ->
           Fuel ->
             [Integer] -> Env -> [String] -> [Integer] -> [(Integer, Tree)]
treeArms _ _ _ _ _ [] = []
treeArms rg n path env d (t : ts)
  = (t, treeAt rg n path env d t) : treeArms rg n path env d ts

xeIn :: Region -> Env -> [String] -> Expr -> Maybe XE
xeIn rg env d e
  = xeOf (rgX rg) (substR (lcMachine (rgCfg rg)) env d e)

xeOf :: Expr -> Maybe Expr -> Maybe XE
xeOf _ Nothing = Nothing
xeOf x (Just e) = toXE x e

condIn :: Region -> Env -> [String] -> Expr -> Maybe XC
condIn rg env d c
  = condOf (rgX rg) (substR (lcMachine (rgCfg rg)) env d c)

condOf :: Expr -> Maybe Expr -> Maybe XC
condOf _ Nothing = Nothing
condOf x (Just c) = toXC x c

rootIf ::
       Region ->
         Fuel -> Env -> Integer -> Integer -> Maybe XC -> Maybe Tree
rootIf _ _ _ _ _ Nothing = Nothing
rootIf rg n env y m (Just q)
  = Just
      (IfX (rgRoot rg) q (treeAt rg n [rgRoot rg] env [] y)
         (treeAt rg n [rgRoot rg] env [] m))

rootTab :: Region -> Fuel -> Env -> Cases -> Maybe XE -> Maybe Tree
rootTab _ _ _ _ Nothing = Nothing
rootTab rg n env cs (Just q)
  = Just
      (TabX (rgRoot rg) q cs
         (treeArms rg n [rgRoot rg] env [] (caseTargets cs)))

rootTree :: Region -> Fuel -> Env -> Term -> Maybe Tree
rootTree rg n env (TIf c y m)
  = rootIf rg n env y m (condIn rg env [] c)
rootTree _ _ _ (TRet _) = Nothing
rootTree _ _ _ (TFall _) = Nothing
rootTree _ _ _ (TGoto _) = Nothing
rootTree rg n env (TSwitch e cs)
  = rootTab rg n env cs (xeIn rg env [] e)
rootTree _ _ _ TEnd = Nothing

eqMM :: Maybe Integer -> Maybe Integer -> Bool
eqMM (Just b) (Just a) = (==) b a
eqMM (Just _) Nothing = False
eqMM Nothing _ = False

inRange :: Expr -> Integer -> Bool
inRange x p = (<=) 0 p && (<) p (pow2 (bitsI (widthOf x)))

agreesAt :: Expr -> Cases -> Tree -> [Integer] -> Bool
agreesAt x cs t ps
  = all
      (\ p -> not (inRange x p) || eqMM (caseFor cs p) (runTree t p))
      (0 : ps)

assignsOf :: [Stmt] -> [Reg]
assignsOf [] = []
assignsOf (Assign r _ : ss) = r : assignsOf ss
assignsOf (Store _ _ : ss) = assignsOf ss
assignsOf (Ret : ss) = assignsOf ss
assignsOf (Call _ _ _ _ : ss) = assignsOf ss
assignsOf (Goto _ : ss) = assignsOf ss
assignsOf (IfGoto _ _ : ss) = assignsOf ss
assignsOf (Switch _ _ : ss) = assignsOf ss
assignsOf (Intrinsic _ : ss) = assignsOf ss
assignsOf (Comment _ : ss) = assignsOf ss
assignsOf (Todo _ _ : ss) = assignsOf ss

deadAt ::
       LiveCfg ->
         AddrMap Block -> AddrMap NameSet -> [Integer] -> Reg -> Bool
deadAt cfg byA starts ts r
  = all
      (\ t ->
         not
           (anyLive (succNeeds cfg byA starts t)
              (lcOverlaps cfg (regName r))))
      ts

innerDead ::
          LiveCfg ->
            AddrMap Block ->
              AddrMap Block -> AddrMap NameSet -> [Integer] -> Integer -> Bool
innerDead cfg byIn byOut starts ts a
  = maybe True
      (\ b -> all (deadAt cfg byOut starts ts) (assignsOf (bStmts b)))
      (lookupM a byIn)

setTermAt :: Integer -> Term -> Block -> Block
setTermAt a t b
  = if (Prelude.==) (bStart b) a then MkBlock (bStart b) (bStmts b) t
      else b

pureX :: Expr -> Bool
pureX x = total x && not (hasMem x) && typedE x

checkTree ::
          LiveCfg ->
            [Block] ->
              [Block] -> AddrMap NameSet -> Expr -> Cases -> Maybe Tree -> Bool
checkTree _ _ _ _ _ _ Nothing = False
checkTree cfg bs out lv x cs (Just t)
  = agreesAt x cs t (pointsT t ++ keyPoints cs) &&
      all
        (innerDead cfg (byAddr bs) (byAddr out) (startsOf cfg lv out)
           (caseTargets cs))
        (innerKids t)
        && validLive cfg out lv

regionOf ::
         LiveCfg -> [Block] -> Integer -> Expr -> Cases -> Region
regionOf cfg bs a0 x cs
  = MkRegion cfg (byAddr bs) a0 (caseTargets cs) x

treeOf ::
       LiveCfg ->
         [Block] -> Integer -> Expr -> Cases -> Maybe Block -> Maybe Tree
treeOf _ _ _ _ _ Nothing = Nothing
treeOf cfg bs a0 x cs (Just b0)
  = rootTree (regionOf cfg bs a0 x cs) (fuelL bs (More Done))
      (knownAll cfg emptyNM (bStmts b0))
      (bTerm b0)

casesOut :: Integer -> Expr -> Cases -> [Block] -> [Block]
casesOut a0 x cs bs = map (setTermAt a0 (TSwitch x cs)) bs

casesStep ::
          LiveCfg -> [Block] -> Integer -> Expr -> Cases -> Maybe [Block]
casesStep cfg bs a0 x cs
  = if
      pureX x &&
        checkTree cfg bs (casesOut a0 x cs bs)
          (liveness cfg (casesOut a0 x cs bs))
          x
          cs
          (treeOf cfg bs a0 x cs (lookupM a0 (byAddr bs)))
      then
      Just
        (map (dseWith cfg (liveness cfg (casesOut a0 x cs bs)))
           (casesOut a0 x cs bs))
      else Nothing

