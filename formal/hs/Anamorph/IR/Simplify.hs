module Anamorph.IR.Simplify where

import           Anamorph.IR.Equal (eqE)
import           Anamorph.IR.EvalI (MachineI, bitsI, evalI, mod2I)
import           Anamorph.IR.Expr
  ( BinOp(Add, And, Fp, Mul, Or, SDiv, SMod, Sub, UDiv, UMod, Xor)
  , Expr(Bin, Const, Logic, MemE, Not, RegE, Rel, Sel, SExt, Shift, Trunc, Un, Unk, ZExt)
  , FpRel(FEq)
  , LogOp(LAnd, LOr)
  , RelOp(Eq, FpIs, Ge, Gt, Le, Lt, Ne, UGe, UGt, ULe, ULt)
  , ShOp(Shl, Shr)
  , UnOp(FpTo, Inv)
  , W(W1, W32, W64, W8)
  , eqW
  , ltW
  , widthOf
  )
import           Anamorph.Prim.GHC (bitLenI, divI, pow2)
import           Data.Bits ((.&.), (.|.))

data Fuel = Done
          | More Fuel

dbl :: Fuel -> Fuel
dbl Done = Done
dbl (More f) = More (More (dbl f))

deep :: Fuel
deep
  = dbl
      (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (More Done))))))))))

orElseM :: Maybe Expr -> Expr -> Expr
orElseM (Just e) _ = e
orElseM Nothing d = d

cnst :: W -> Integer -> Expr
cnst w k = Const w (mod2I (bitsI w) k)

kOf :: Expr -> Integer -> Expr
kOf e k = cnst (widthOf e) k

onesW :: W -> Integer
onesW w = (-) (pow2 (bitsI w)) 1

ones :: Expr -> Integer
ones e = onesW (widthOf e)

isK :: Integer -> Expr -> Bool
isK k (Const _ v) = (==) v k
isK _ _ = False

isConst :: Expr -> Bool
isConst (Const _ _) = True
isConst _ = False

closed :: Expr -> Bool
closed (Const _ _) = True
closed (RegE _) = False
closed (MemE _ _) = False
closed (Unk _ _) = False
closed (Bin _ a b) = closed a && closed b
closed (Shift _ a c) = closed a && closed c
closed (Rel _ a b) = closed a && closed b
closed (Logic _ a b) = closed a && closed b
closed (Not a) = closed a
closed (Un _ a) = closed a
closed (ZExt _ a) = closed a
closed (SExt _ a) = closed a
closed (Trunc _ a) = closed a
closed (Sel c a b) = closed c && closed a && closed b

stable :: Expr -> Bool
stable (Const _ _) = True
stable (RegE _) = True
stable (MemE _ _) = False
stable (Unk _ _) = False
stable (Bin _ a b) = stable a && stable b
stable (Shift _ a c) = stable a && stable c
stable (Rel _ a b) = stable a && stable b
stable (Logic _ a b) = stable a && stable b
stable (Not a) = stable a
stable (Un _ a) = stable a
stable (ZExt _ a) = stable a
stable (SExt _ a) = stable a
stable (Trunc _ a) = stable a
stable (Sel c a b) = stable c && stable a && stable b

foldWith :: Expr -> Maybe Integer -> Expr
foldWith e (Just v) = Const (widthOf e) v
foldWith e Nothing = e

fold :: MachineI -> Expr -> Expr
fold m e
  = if closed e && not (isConst e) then foldWith e (evalI m e) else e

zextTo :: W -> Expr -> Maybe Expr
zextTo v e
  = if eqW (widthOf e) v then Just e else
      if ltW (widthOf e) v then Just (ZExt v e) else Nothing

sextTo :: W -> Expr -> Maybe Expr
sextTo v e
  = if eqW (widthOf e) v then Just e else
      if ltW (widthOf e) v then Just (SExt v e) else Nothing

truncTo :: W -> Expr -> Maybe Expr
truncTo v e
  = if eqW (widthOf e) v then Just e else
      if ltW v (widthOf e) then Just (Trunc v e) else Nothing

resize :: W -> Expr -> Expr
resize v e = orElseM (zextTo v e) (orElseM (truncTo v e) e)

sresize :: W -> Expr -> Expr
sresize v e = orElseM (sextTo v e) (orElseM (truncTo v e) e)

bbShr :: Integer -> Integer -> Integer
bbShr b k = max 0 ((-) b (min 64 k))

bbShl :: W -> Integer -> Integer -> Integer
bbShl w b k = min (bitsI w) ((+) b (min 64 k))

bitsBound :: Expr -> Integer
bitsBound (Const _ k) = bitLenI k
bitsBound (ZExt _ a) = bitsBound a
bitsBound (Bin And a b) = min (bitsBound a) (bitsBound b)
bitsBound (Bin Or a b) = max (bitsBound a) (bitsBound b)
bitsBound (Bin Xor a b) = max (bitsBound a) (bitsBound b)
bitsBound (Bin UDiv a _) = bitsBound a
bitsBound (Bin UMod a b) = min (bitsBound a) (bitsBound b)
bitsBound (Shift Shr a (Const _ k)) = bbShr (bitsBound a) k
bitsBound (Shift Shl a (Const _ k))
  = bbShl (widthOf a) (bitsBound a) k
bitsBound e = bitsI (widthOf e)

mayBits :: Expr -> Integer
mayBits (Const _ k) = k
mayBits (ZExt _ a) = mayBits a
mayBits (Bin And a b) = (.&.) (mayBits a) (mayBits b)
mayBits (Bin Or a b) = (.|.) (mayBits a) (mayBits b)
mayBits (Bin Xor a b) = (.|.) (mayBits a) (mayBits b)
mayBits (Shift Shr a (Const _ k))
  = if (<) k 64 then divI (mayBits a) (pow2 k) else
      (-) (pow2 (bbShr (bitsBound a) k)) 1
mayBits (Shift Shl a (Const _ k))
  = if (<) k 64 then (.&.) ((*) (mayBits a) (pow2 k)) (ones a) else
      (-) (pow2 (bbShl (widthOf a) (bitsBound a) k)) 1
mayBits e = (-) (pow2 (bitsBound e)) 1

multiple :: Expr -> Maybe (Expr, Integer)
multiple (Bin Mul x (Const _ c)) = Just (x, c)
multiple (Shift Shl x (Const _ k))
  = if (<) k 16 then Just (x, pow2 k) else Nothing
multiple _ = Nothing

isMask :: Expr -> Bool
isMask (Const w k) = (==) k 0 || (==) k (onesW w)
isMask _ = False

opposite :: RelOp -> Maybe RelOp
opposite Eq = Just Ne
opposite Ne = Just Eq
opposite Lt = Just Ge
opposite Ge = Just Lt
opposite Gt = Just Le
opposite Le = Just Gt
opposite ULt = Just UGe
opposite UGe = Just ULt
opposite UGt = Just ULe
opposite ULe = Just UGt
opposite _ = Nothing

float :: Expr -> Bool
float (Rel (FpIs _) _ _) = True
float (Not x) = float x
float (Logic _ x y) = float x && float y
float _ = False

isRel :: Expr -> Bool
isRel (Rel _ _ _) = True
isRel (Not (Rel _ _ _)) = True
isRel (Logic _ x y) = (float x || float y) && isRel x && isRel y
isRel _ = False

only :: (Expr -> Bool) -> Expr -> Bool
only operand (Rel (FpIs FEq) x x') = eqE x x' && operand x
only operand (Logic LAnd a b) = only operand a && only operand b
only _ _ = False

floatW :: W -> Bool
floatW W32 = True
floatW W64 = True
floatW _ = False

totalOp :: BinOp -> W -> Bool
totalOp UDiv _ = False
totalOp UMod _ = False
totalOp SDiv _ = False
totalOp SMod _ = False
totalOp (Fp _) _ = False
totalOp _ _ = True

totalRel :: RelOp -> W -> Bool
totalRel (FpIs _) w = floatW w
totalRel _ _ = True

totalUn :: UnOp -> W -> Bool
totalUn (FpTo _) _ = False
totalUn _ _ = True

total :: Expr -> Bool
total (Const _ _) = True
total (RegE _) = True
total (MemE _ a) = total a
total (Unk _ _) = False
total (Bin o a b) = totalOp o (widthOf a) && total a && total b
total (Shift _ a c) = total a && total c
total (Rel o a b) = totalRel o (widthOf a) && total a && total b
total (Logic _ a b) = total a && total b
total (Not a) = total a
total (Un o a) = totalUn o (widthOf a) && total a
total (ZExt _ a) = total a
total (SExt _ a) = total a
total (Trunc _ a) = total a
total (Sel c a b) = total c && total a && total b

numbers :: Expr -> Expr -> Bool
numbers p (Rel (FpIs _) u v)
  = stable u &&
      stable v &&
        total u && total v && only (\ x -> eqE x u || eqE x v) p
numbers _ _ = False

mapRel :: Maybe RelOp -> Expr -> Expr -> Maybe Expr
mapRel (Just o) x y = Just (Rel o x y)
mapRel Nothing _ _ = Nothing

rZeroR :: Expr -> Expr -> Expr -> Expr
rZeroR x b next = if isK 0 b then x else next

rZeroL :: Expr -> Expr -> Expr -> Expr
rZeroL a y next = if isK 0 a then y else next

rOneR :: Expr -> Expr -> Expr -> Expr
rOneR x b next = if isK 1 b then x else next

rOneL :: Expr -> Expr -> Expr -> Expr
rOneL a y next = if isK 1 a then y else next

rMulZeroR :: Expr -> Expr -> Expr -> Expr
rMulZeroR x b next = if isK 0 b && stable x then kOf x 0 else next

rMulZeroL :: Expr -> Expr -> Expr -> Expr
rMulZeroL a y next = if isK 0 a && stable y then kOf y 0 else next

rMulMulR :: Expr -> Expr -> Expr -> Expr
rMulMulR (Bin Mul x (Const _ c)) (Const _ k) _
  = Bin Mul x (kOf x ((*) c k))
rMulMulR _ _ next = next

rMulMulL :: Expr -> Expr -> Expr -> Expr
rMulMulL (Const _ k) (Bin Mul x (Const _ c)) _
  = Bin Mul x (kOf x ((*) c k))
rMulMulL _ _ next = next

rAllOnes :: Expr -> Expr -> Expr -> Expr
rAllOnes x (Const _ q) next = if (==) q (ones x) then x else next
rAllOnes _ _ next = next

rMask :: Expr -> Expr -> Expr -> Expr
rMask x (Const _ q) next
  = if (==) ((.&.) (mayBits x) q) (mayBits x) then x else
      if (==) ((.&.) (mayBits x) q) 0 && stable x then kOf x 0 else next
rMask _ _ next = next

rSubSelf :: Expr -> Expr -> Expr -> Expr
rSubSelf x y next = if eqE x y && stable x then kOf x 0 else next

rSelf :: Expr -> Expr -> Expr -> Expr
rSelf x y next = if eqE x y && stable x then x else next

rXorSelf :: Expr -> Expr -> Expr -> Expr
rXorSelf x y next = if eqE x y && stable x then kOf x 0 else next

rUModL :: Expr -> Expr -> Expr -> Expr
rUModL x (Bin Mul (Const _ k) (Bin UDiv x' (Const _ k'))) next
  = if eqE x x' && (==) k k' then Bin UMod x (kOf x k) else next
rUModL _ _ next = next

rUModR :: Expr -> Expr -> Expr -> Expr
rUModR x (Bin Mul (Bin UDiv x' (Const _ k')) (Const _ k)) next
  = if eqE x x' && (==) k k' then Bin UMod x (kOf x k) else next
rUModR _ _ next = next

rSModL :: Expr -> Expr -> Expr -> Expr
rSModL x (Bin Mul (Const _ k) (Bin SDiv x' (Const _ k'))) next
  = if eqE x x' && (==) k k' then Bin SMod x (kOf x k) else next
rSModL _ _ next = next

rSModR :: Expr -> Expr -> Expr -> Expr
rSModR x (Bin Mul (Bin SDiv x' (Const _ k')) (Const _ k)) next
  = if eqE x x' && (==) k k' then Bin SMod x (kOf x k) else next
rSModR _ _ next = next

lAndK0 :: Expr -> Expr -> Expr -> Expr
lAndK0 a _ next = if isK 0 a then cnst W1 0 else next

lAndK :: Expr -> Expr -> Expr -> Expr
lAndK a y next = if isConst a then y else next

lAndK1 :: Expr -> Expr -> Expr -> Expr
lAndK1 x b next = if isK 1 b then x else next

lOrK0 :: Expr -> Expr -> Expr -> Expr
lOrK0 a y next = if isK 0 a then y else next

lOrK :: Expr -> Expr -> Expr -> Expr
lOrK a _ next = if isConst a then cnst W1 1 else next

lOrK0R :: Expr -> Expr -> Expr -> Expr
lOrK0R x b next = if isK 0 b then x else next

lAndNums :: Expr -> Expr -> Expr -> Expr
lAndNums p q next
  = if numbers p q then q else if numbers q p then p else next

lOrRel :: Expr -> Expr -> Expr -> Expr
lOrRel (Rel ULt x y) (Rel Eq x' y') next
  = if
      eqE x x' &&
        eqE y y' &&
          eqW (widthOf x) (widthOf x') && eqW (widthOf y) (widthOf y')
      then Rel ULe x y else next
lOrRel _ _ next = next

lAndRel :: Expr -> Expr -> Expr -> Expr
lAndRel (Rel UGe x y) (Rel Ne x' y') next
  = if
      eqE x x' &&
        eqE y y' &&
          eqW (widthOf x) (widthOf x') && eqW (widthOf y) (widthOf y')
      then Rel UGt x y else next
lAndRel _ _ next = next

bin :: Fuel -> BinOp -> Expr -> Expr -> Expr
bin Done o a b = Bin o a b
bin (More f) Add a b = binAdd f a b
bin (More f) Sub a b = binSub f a b
bin (More f) Mul a b = binMul f a b
bin (More f) And a b = binAnd f a b
bin (More f) Or a b = binOr f a b
bin (More f) Xor a b = binXor f a b
bin (More _) o a b = Bin o a b

binAdd :: Fuel -> Expr -> Expr -> Expr
binAdd f a b
  = rZeroR a b
      (rZeroL a b
         (rAddConst f a b
            (rAddAdd f a b
               (rAddSub f a b (rAddShl f a b (rAddMul f a b (Bin Add a b)))))))

binSub :: Fuel -> Expr -> Expr -> Expr
binSub f a b
  = rZeroR a b
      (rSubAdd f a b
         (rSubSub f a b
            (rSubSelf a b
               (rUModL a b
                  (rUModR a b
                     (rSModL a b (rSModR a b (rSubShl f a b (Bin Sub a b)))))))))

binMul :: Fuel -> Expr -> Expr -> Expr
binMul _ a b
  = rOneR a b
      (rOneL a b
         (rMulZeroR a b
            (rMulZeroL a b (rMulMulR a b (rMulMulL a b (Bin Mul a b))))))

binAnd :: Fuel -> Expr -> Expr -> Expr
binAnd f a b
  = rAllOnes a b
      (rAndAnd f a b
         (rMask a b
            (rAndOr f a b
               (rAndOrK f a b
                  (rAndAssocL f a b
                     (rAndAssocR f a b
                        (rAndSelL f a b (rAndSelR f a b (rSelf a b (Bin And a b))))))))))

binOr :: Fuel -> Expr -> Expr -> Expr
binOr f a b
  = rZeroR a b
      (rZeroL a b
         (rOrAnds f a b
            (rOrOrK f a b
               (rOrAssocL f a b
                  (rOrAssocR f a b
                     (rOrSels f a b (rOrSelsR f a b (rSelf a b (Bin Or a b)))))))))

binXor :: Fuel -> Expr -> Expr -> Expr
binXor _ a b = rZeroR a b (rZeroL a b (rXorSelf a b (Bin Xor a b)))

rAddConst :: Fuel -> Expr -> Expr -> Expr -> Expr
rAddConst f (Const _ p) y next
  = if not (closed y) then bin f Add y (kOf y p) else next
rAddConst _ _ _ next = next

rAddAdd :: Fuel -> Expr -> Expr -> Expr -> Expr
rAddAdd f (Bin Add x (Const _ p)) (Const _ q) _
  = bin f Add x (kOf x ((+) p q))
rAddAdd _ _ _ next = next

rAddSub :: Fuel -> Expr -> Expr -> Expr -> Expr
rAddSub f (Bin Sub x (Const _ p)) (Const _ q) _
  = bin f Add x (kOf x ((-) q p))
rAddSub _ _ _ next = next

rSubAdd :: Fuel -> Expr -> Expr -> Expr -> Expr
rSubAdd f (Bin Add x (Const _ p)) (Const _ q) _
  = bin f Add x (kOf x ((-) p q))
rSubAdd _ _ _ next = next

rSubSub :: Fuel -> Expr -> Expr -> Expr -> Expr
rSubSub f (Bin Sub x (Const _ p)) (Const _ q) _
  = bin f Sub x (kOf x ((+) p q))
rSubSub _ _ _ next = next

rAddShl :: Fuel -> Expr -> Expr -> Expr -> Expr
rAddShl f x (Shift Shl x' (Const _ k)) next
  = if eqE x x' && (<) 0 k && (<) k 16 then
      bin f Mul x (kOf x ((+) (pow2 k) 1)) else next
rAddShl _ _ _ next = next

rAddMul :: Fuel -> Expr -> Expr -> Expr -> Expr
rAddMul f a b next = rAddMulOf f (multiple a) (multiple b) next

rAddMulOf ::
          Fuel ->
            Maybe (Expr, Integer) -> Maybe (Expr, Integer) -> Expr -> Expr
rAddMulOf f (Just (x, c)) (Just (x', c')) next
  = if eqE x x' then bin f Mul x (kOf x ((+) c c')) else next
rAddMulOf _ _ _ next = next

rSubShl :: Fuel -> Expr -> Expr -> Expr -> Expr
rSubShl f (Shift Shl x (Const _ k)) x' next
  = if eqE x x' && (<) 0 k && (<) k 16 then
      bin f Mul x (kOf x ((-) (pow2 k) 1)) else next
rSubShl _ _ _ next = next

rAndAnd :: Fuel -> Expr -> Expr -> Expr -> Expr
rAndAnd f (Bin And x (Const _ p)) (Const _ q) _
  = bin f And x (kOf x ((.&.) p q))
rAndAnd _ _ _ next = next

rAndOr :: Fuel -> Expr -> Expr -> Expr -> Expr
rAndOr f (Bin Or x y) (Const _ q) next
  = if (==) ((.&.) (mayBits x) q) 0 && stable x then
      bin f And y (kOf y q) else
      if (==) ((.&.) (mayBits y) q) 0 && stable y then
        bin f And x (kOf x q) else next
rAndOr _ _ _ next = next

rAndOrK :: Fuel -> Expr -> Expr -> Expr -> Expr
rAndOrK f (Bin Or x (Const _ p)) (Const _ q) _
  = bin f Or (bin f And x (kOf x q)) (kOf x ((.&.) p q))
rAndOrK _ _ _ next = next

rOrAnds :: Fuel -> Expr -> Expr -> Expr -> Expr
rOrAnds f (Bin And x (Const _ p)) (Bin And x' (Const _ q)) next
  = if eqE x x' && stable x then bin f And x (kOf x ((.|.) p q)) else
      next
rOrAnds _ _ _ next = next

rOrOrK :: Fuel -> Expr -> Expr -> Expr -> Expr
rOrOrK f (Bin Or x (Const _ p)) (Const _ q) _
  = bin f Or x (kOf x ((.|.) p q))
rOrOrK _ _ _ next = next

rOrAssocL :: Fuel -> Expr -> Expr -> Expr -> Expr
rOrAssocL f (Bin Or x (Const _ p)) y _
  = bin f Or (bin f Or x y) (kOf x p)
rOrAssocL _ _ _ next = next

rOrAssocR :: Fuel -> Expr -> Expr -> Expr -> Expr
rOrAssocR f x (Bin Or y (Const _ p)) _
  = bin f Or (bin f Or x y) (kOf x p)
rOrAssocR _ _ _ next = next

rAndAssocL :: Fuel -> Expr -> Expr -> Expr -> Expr
rAndAssocL f (Bin And x (Const _ p)) y _
  = bin f And (bin f And x y) (kOf x p)
rAndAssocL _ _ _ next = next

rAndAssocR :: Fuel -> Expr -> Expr -> Expr -> Expr
rAndAssocR f x (Bin And y (Const _ p)) _
  = bin f And (bin f And x y) (kOf x p)
rAndAssocR _ _ _ next = next

rAndSelL :: Fuel -> Expr -> Expr -> Expr -> Expr
rAndSelL f (Sel c p q) x next
  = if isMask p && isMask q && stable x then
      sel f c (bin f And x p) (bin f And x q) else next
rAndSelL _ _ _ next = next

rAndSelR :: Fuel -> Expr -> Expr -> Expr -> Expr
rAndSelR f x (Sel c p q) next
  = if isMask p && isMask q && stable x then
      sel f c (bin f And x p) (bin f And x q) else next
rAndSelR _ _ _ next = next

rOrSels :: Fuel -> Expr -> Expr -> Expr -> Expr
rOrSels f (Sel c x z) (Sel c' z' y) next
  = if isK 0 z && isK 0 z' && eqE c c' && stable c then sel f c x y
      else next
rOrSels _ _ _ next = next

rOrSelsR :: Fuel -> Expr -> Expr -> Expr -> Expr
rOrSelsR f (Sel c z y) (Sel c' x z') next
  = if isK 0 z && isK 0 z' && eqE c c' && stable c then sel f c x y
      else next
rOrSelsR _ _ _ next = next

sel :: Fuel -> Expr -> Expr -> Expr -> Expr
sel _ (Const _ k) a b = if (==) k 0 then b else a
sel f c a b
  = if eqE a b then a else
      if eqW (widthOf a) W1 && isK 1 a && isK 0 b then c else
        if eqW (widthOf a) W1 && isK 0 a && isK 1 b then notE f c else
          Sel c a b

notE :: Fuel -> Expr -> Expr
notE _ (Rel o x y)
  = orElseM (mapRel (opposite o) x y) (Not (Rel o x y))
notE _ (Not x) = x
notE f (Logic o x y)
  = if isRel x && isRel y then notLogic f o x y else
      Not (Logic o x y)
notE _ a = Not a

notLogic :: Fuel -> LogOp -> Expr -> Expr -> Expr
notLogic Done o x y = Not (Logic o x y)
notLogic (More f) LAnd x y = logicE f LOr (notE f x) (notE f y)
notLogic (More f) LOr x y = logicE f LAnd (notE f x) (notE f y)

logicE :: Fuel -> LogOp -> Expr -> Expr -> Expr
logicE f LAnd a b
  = lAndK0 a b
      (lAndK a b
         (lAndK1 a b
            (lAndAbsR f a b
               (lAndAbsL f a b (lAndNums a b (lAndRel a b (Logic LAnd a b)))))))
logicE f LOr a b
  = lOrK0 a b
      (lOrK a b
         (lOrK0R a b
            (lOrAbsR f a b
               (lOrAbsL f a b
                  (lOrNotR f a b (lOrNotL f a b (lOrRel a b (Logic LOr a b))))))))

lOrAbsR :: Fuel -> Expr -> Expr -> Expr -> Expr
lOrAbsR f p (Logic LAnd q r) next
  = if stable p && eqE r (notE f p) then logicE f LOr p q else
      if stable p && eqE q (notE f p) then logicE f LOr p r else next
lOrAbsR _ _ _ next = next

lOrAbsL :: Fuel -> Expr -> Expr -> Expr -> Expr
lOrAbsL f (Logic LAnd q r) p next
  = if stable p && eqE r (notE f p) then logicE f LOr q p else
      if stable p && total p && eqE q (notE f p) then logicE f LOr p r
        else next
lOrAbsL _ _ _ next = next

lAndAbsR :: Fuel -> Expr -> Expr -> Expr -> Expr
lAndAbsR f p (Logic LOr q r) next
  = if stable p && eqE r (notE f p) then logicE f LAnd p q else
      if stable p && eqE q (notE f p) then logicE f LAnd p r else next
lAndAbsR _ _ _ next = next

lAndAbsL :: Fuel -> Expr -> Expr -> Expr -> Expr
lAndAbsL f (Logic LOr q r) p next
  = if stable p && eqE r (notE f p) then logicE f LAnd q p else
      if stable p && total p && eqE q (notE f p) then logicE f LAnd p r
        else next
lAndAbsL _ _ _ next = next

lOrNotR :: Fuel -> Expr -> Expr -> Expr -> Expr
lOrNotR f p (Not q) next
  = if numbers (notE f p) q then Not q else next
lOrNotR _ _ _ next = next

lOrNotL :: Fuel -> Expr -> Expr -> Expr -> Expr
lOrNotL f (Not p) q next
  = if numbers (notE f q) p then Not p else next
lOrNotL _ _ _ next = next

count :: Integer -> Expr
count = cnst W8

sZero :: Expr -> Expr -> Expr -> Expr
sZero x c next = if isK 0 c then x else next

sShlMul :: Expr -> Integer -> Expr -> Expr
sShlMul (Bin Mul x (Const _ k)) n next
  = if (<) n 16 then Bin Mul x (kOf x ((*) k (pow2 n))) else next
sShlMul _ _ next = next

lowBits :: Expr -> Integer -> Expr
lowBits x n = kOf x ((-) (pow2 ((-) (bitsI (widthOf x)) n)) 1)

sShlShl :: Expr -> Integer -> Expr -> Expr
sShlShl (Shift Shl x (Const _ k)) n next
  = if (<) ((+) k n) (bitsI (widthOf x)) then
      Shift Shl x (count ((+) k n)) else next
sShlShl _ _ next = next

sShrShr :: Expr -> Integer -> Expr -> Expr
sShrShr (Shift Shr x (Const _ k)) n next
  = if (<) ((+) k n) (bitsI (widthOf x)) then
      Shift Shr x (count ((+) k n)) else next
sShrShr _ _ next = next

shift :: Fuel -> ShOp -> Expr -> Expr -> Expr
shift f o a c = sZero a c (sShl f o a c c)

sShl :: Fuel -> ShOp -> Expr -> Expr -> Expr -> Expr
sShl f Shl a c (Const _ n) = shlRules f a c n
sShl f Shr a c (Const _ n) = shrRules f a c n
sShl _ o a c _ = Shift o a c

shlRules :: Fuel -> Expr -> Expr -> Integer -> Expr
shlRules f a c n
  = sShlMul a n
      (sShlShr f a n
         (sShlAndShr f a c n
            (sShlOr f a c n (sShlShl a n (Shift Shl a c)))))

shrRules :: Fuel -> Expr -> Expr -> Integer -> Expr
shrRules f a c n = sShrShr a n (sShrShl f a n (Shift Shr a c))

sShlShr :: Fuel -> Expr -> Integer -> Expr -> Expr
sShlShr f (Shift Shr x (Const _ k)) n next
  = if (==) k n && (<) n 64 then
      bin f And x (kOf x ((.&.) (ones x) ((*) (ones x) (pow2 n)))) else
      next
sShlShr _ _ _ next = next

sShlAndShr :: Fuel -> Expr -> Expr -> Integer -> Expr -> Expr
sShlAndShr f (Bin And x (Const _ p)) c n next
  = sShlAndShrOf f x x p c n next
sShlAndShr _ _ _ _ next = next

sShlAndShrOf ::
             Fuel -> Expr -> Expr -> Integer -> Expr -> Integer -> Expr -> Expr
sShlAndShrOf f x (Shift Shr _ (Const _ k)) p c n next
  = if (==) k n && (<) n 64 then
      bin f And (shift f Shl x c)
        (kOf x ((.&.) ((*) p (pow2 n)) (ones x)))
      else next
sShlAndShrOf _ _ _ _ _ _ next = next

sShlOr :: Fuel -> Expr -> Expr -> Integer -> Expr -> Expr
sShlOr f (Bin Or x (Const _ p)) c n next
  = if (<) n 64 then
      bin f Or (shift f Shl x c)
        (kOf x ((.&.) ((*) p (pow2 n)) (ones x)))
      else next
sShlOr _ _ _ _ next = next

sShrShl :: Fuel -> Expr -> Integer -> Expr -> Expr
sShrShl f (Shift Shl x (Const _ k)) n next
  = if
      (<) k 64 &&
        (<) n 64 && (<=) ((+) (bitsBound x) k) (bitsI (widthOf x))
      then
      if (<=) n k then shift f Shl x (count ((-) k n)) else
        shift f Shr x (count ((-) n k))
      else sShrShlMask f x k n next
sShrShl _ _ _ next = next

sShrShlMask :: Fuel -> Expr -> Integer -> Integer -> Expr -> Expr
sShrShlMask f x k n next
  = if (<) k (bitsI (widthOf x)) && (<) n (bitsI (widthOf x)) then
      if (<=) n k then
        bin f And (shift f Shl x (count ((-) k n))) (lowBits x n) else
        bin f And (shift f Shr x (count ((-) n k))) (lowBits x n)
      else next

rel :: RelOp -> Expr -> Expr -> Expr
rel Eq a b = if eqE a b && stable a then cnst W1 1 else Rel Eq a b
rel Ne a b = if eqE a b && stable a then cnst W1 0 else Rel Ne a b
rel UGe a b
  = if isK 0 b && stable a then cnst W1 1 else Rel UGe a b
rel ULt a b
  = if isK 0 b && stable a then cnst W1 0 else Rel ULt a b
rel o a b = Rel o a b

mapE :: (Expr -> Expr) -> Maybe Expr -> Maybe Expr
mapE f (Just e) = Just (f e)
mapE _ Nothing = Nothing

unnarrowed :: W -> Expr -> Maybe Expr
unnarrowed w (Trunc v x)
  = if eqW w (widthOf x) then
      Just (bin deep And x (cnst w (onesW v))) else Nothing
unnarrowed w (Bin And a (Const _ k))
  = mapE (\ a' -> bin deep And a' (cnst w k)) (unnarrowed w a)
unnarrowed w (Bin Or a (Const _ k))
  = mapE (\ a' -> bin deep Or a' (cnst w k)) (unnarrowed w a)
unnarrowed _ _ = Nothing

zextOf :: W -> Expr -> Expr -> Expr
zextOf w a' (ZExt _ x) = orElseM (zextTo w x) (ZExt w a')
zextOf w a' (Bin _ _ _) = orElseM (unnarrowed w a') (ZExt w a')
zextOf w a' _ = ZExt w a'

sextOf :: W -> Expr -> Expr -> Expr
sextOf w a' (SExt _ x) = orElseM (sextTo w x) (SExt w a')
sextOf w a' (ZExt _ x) = orElseM (zextTo w x) (SExt w a')
sextOf w a' _ = SExt w a'

sameLow :: Maybe Expr -> Maybe Expr -> Maybe Expr
sameLow (Just x) (Just y) = if eqE x y then Just x else Nothing
sameLow _ _ = Nothing

truncLow :: W -> Expr -> Maybe Expr
truncLow w (ZExt _ x)
  = if eqW (widthOf x) w then Just x else Nothing
truncLow w (SExt _ x)
  = if eqW (widthOf x) w then Just x else Nothing
truncLow w (Sel _ x y) = sameLow (truncLow w x) (truncLow w y)
truncLow _ _ = Nothing

shlLow :: W -> Expr -> W -> Integer -> Maybe Expr -> Expr
shlLow w a' v k (Just y)
  = if (<=) 0 k && (<) k (bitsI w) then Shift Shl y (Const v k) else
      Trunc w a'
shlLow w a' _ _ Nothing = Trunc w a'

truncSelOf ::
           MachineI -> W -> Expr -> Expr -> Maybe Expr -> Maybe Expr -> Expr
truncSelOf m _ _ c (Just x') (Just y')
  = sel deep c (fold m x') (fold m y')
truncSelOf _ w a' _ _ _ = Trunc w a'

truncSel ::
         MachineI -> W -> Expr -> Expr -> Expr -> Expr -> Bool -> Expr
truncSel m w a' c x y True
  = truncSelOf m w a' c (truncTo w x) (truncTo w y)
truncSel _ w a' _ _ _ False = orElseM (truncLow w a') (Trunc w a')

truncOf :: MachineI -> W -> Expr -> Expr -> Expr
truncOf _ w _ (ZExt _ x) = resize w x
truncOf _ w _ (SExt _ x) = sresize w x
truncOf _ w a' (Trunc _ x) = orElseM (truncTo w x) (Trunc w a')
truncOf m w a' (Sel c x y)
  = truncSel m w a' c x y (isConst x && isConst y)
truncOf _ w a' (Shift Shl x (Const v k))
  = shlLow w a' v k (truncLow w x)
truncOf _ w a' _ = Trunc w a'

unOf :: UnOp -> Expr -> Expr
unOf Inv (Sel c (Const w p) (Const _ q))
  = Sel c (cnst w ((-) (negate 1) p)) (cnst w ((-) (negate 1) q))
unOf o a' = Un o a'

twice :: (Expr -> Expr -> Expr) -> Expr -> Expr
twice f a = f a a

simplifyT :: MachineI -> Expr -> Expr
simplifyT m e = fold m (simplifyNode m e)

simplifyNode :: MachineI -> Expr -> Expr
simplifyNode m (Bin o a b)
  = bin deep o (simplifyT m a) (simplifyT m b)
simplifyNode m (Shift o a c)
  = shift deep o (simplifyT m a) (simplifyT m c)
simplifyNode m (Rel o a b) = rel o (simplifyT m a) (simplifyT m b)
simplifyNode m (Logic o a b)
  = logicE deep o (simplifyT m a) (simplifyT m b)
simplifyNode m (Not a) = notE deep (simplifyT m a)
simplifyNode m (Un o a) = unOf o (simplifyT m a)
simplifyNode m (ZExt w a) = twice (zextOf w) (simplifyT m a)
simplifyNode m (SExt w a) = twice (sextOf w) (simplifyT m a)
simplifyNode m (Trunc w a) = twice (truncOf m w) (simplifyT m a)
simplifyNode m (Sel c a b)
  = sel deep (simplifyT m c) (simplifyT m a) (simplifyT m b)
simplifyNode m (MemE w a) = MemE w (simplifyT m a)
simplifyNode _ e = e

