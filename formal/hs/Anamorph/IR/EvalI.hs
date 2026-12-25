module Anamorph.IR.EvalI where

import           Anamorph.IR.Expr
  ( BinOp(Add, And, Fp, Mul, Or, SDiv, SMod, SMulHi, Sub, UDiv, UMod, UMulHi, Xor)
  , Expr(Bin, Const, Logic, MemE, Not, RegE, Rel, Sel, SExt, Shift, Trunc, Un, Unk, ZExt)
  , FpFun
  , FpOp
  , FpRel
  , LogOp(LAnd, LOr)
  , Reg(regName, regW)
  , RelOp(Eq, FpIs, Ge, Gt, Le, Lt, Ne, UGe, UGt, ULe, ULt)
  , ShOp(Sar, Shl, Shr)
  , UnOp(Clz, Ctz, FpTo, Inv, Neg, Popcnt, Sat32)
  , W(W1, W16, W32, W64, W8)
  , widthOf
  )
import           Anamorph.Prim.GHC (clzI, ctzI, divI, modI, popcntI, pow2, quotI, remI)
import           Data.Bits ((.&.), (.|.), xor)

data MachineI = MachineI{regI :: String -> Integer,
                         byteI :: Integer -> Integer,
                         fpArithI :: FpOp -> Integer -> Integer -> Integer -> Maybe Integer,
                         fpRelI :: FpRel -> Integer -> Integer -> Integer -> Maybe Bool,
                         fpFunI :: FpFun -> Integer -> Maybe Integer}

mapJ :: (a -> b) -> Maybe a -> Maybe b
mapJ _ Nothing = Nothing
mapJ f (Just x) = Just (f x)

bindJ :: Maybe a -> (a -> Maybe b) -> Maybe b
bindJ Nothing _ = Nothing
bindJ (Just x) k = k x

bitsI :: W -> Integer
bitsI W1 = 1
bitsI W8 = 8
bitsI W16 = 16
bitsI W32 = 32
bitsI W64 = 64

mod2I :: Integer -> Integer -> Integer
mod2I n x = modI x (pow2 n)

atWidth :: Integer -> Maybe Integer -> Maybe Integer
atWidth _ Nothing = Nothing
atWidth w (Just z) = Just (mod2I w z)

guardI :: MachineI -> MachineI
guardI m
  = MachineI (regI m) (byteI m)
      (\ o w x y -> atWidth w (fpArithI m o w x y))
      (fpRelI m)
      (\ o x -> atWidth 64 (fpFunI m o x))

signedOf :: Integer -> Integer -> Integer
signedOf m v = if (<=) (divI m 2) v then (-) v m else v

signedI :: Integer -> Integer -> Integer
signedI n x = signedOf (pow2 n) (mod2I n x)

boolI :: Bool -> Integer
boolI True = 1
boolI False = 0

nonzeroI :: Integer -> Bool
nonzeroI x = not ((==) x 0)

byteIdx :: W -> [Integer]
byteIdx W1 = [0]
byteIdx W8 = [0]
byteIdx W16 = [0, 1]
byteIdx W32 = [0, 1, 2, 3]
byteIdx W64 = [0, 1, 2, 3, 4, 5, 6, 7]

loadFrom :: MachineI -> Integer -> [Integer] -> Integer
loadFrom _ _ [] = 0
loadFrom m x (i : is)
  = (+) ((*) (byteI m (mod2I 64 ((+) x i))) (pow2 ((*) 8 i)))
      (loadFrom m x is)

loadI :: MachineI -> W -> Integer -> Integer
loadI m w x = loadFrom m x (byteIdx w)

okI :: Integer -> Integer -> Maybe Integer
okI w x = Just (mod2I w x)

sdivOfI ::
        (Integer -> Integer -> Integer) ->
          Integer -> Integer -> Integer -> Maybe Integer
sdivOfI f w p q
  = if
      (==) q 0 || (==) q (negate 1) && (==) p (negate (pow2 ((-) w 1)))
      then Nothing else Just (mod2I w (f p q))

udivI ::
      (Integer -> Integer -> Integer) ->
        Integer -> Integer -> Integer -> Maybe Integer
udivI f w x y = if (==) y 0 then Nothing else okI w (f x y)

binOpI ::
       MachineI -> BinOp -> Integer -> Integer -> Integer -> Maybe Integer
binOpI _ Add w x y = okI w ((+) x y)
binOpI _ Sub w x y = okI w ((-) x y)
binOpI _ Mul w x y = okI w ((*) x y)
binOpI _ And w x y = okI w ((.&.) x y)
binOpI _ Or w x y = okI w ((.|.) x y)
binOpI _ Xor w x y = okI w (xor x y)
binOpI _ UDiv w x y = udivI quotI w x y
binOpI _ UMod w x y = udivI remI w x y
binOpI _ SDiv w x y = sdivOfI quotI w (signedI w x) (signedI w y)
binOpI _ SMod w x y = sdivOfI remI w (signedI w x) (signedI w y)
binOpI _ UMulHi w x y = okI w (divI ((*) x y) (pow2 w))
binOpI _ SMulHi w x y
  = okI w (divI ((*) (signedI w x) (signedI w y)) (pow2 w))
binOpI m (Fp o) w x y = fpArithI m o w x y

shOpI :: ShOp -> Integer -> Integer -> Integer -> Integer
shOpI Shl w x k = if (<=) w k then 0 else mod2I w ((*) x (pow2 k))
shOpI Shr w x k = if (<=) w k then 0 else divI x (pow2 k)
shOpI Sar w x k = mod2I w (divI (signedI w x) (pow2 (min k w)))

relOpI ::
       MachineI -> RelOp -> Integer -> Integer -> Integer -> Maybe Bool
relOpI _ Eq _ x y = Just ((==) x y)
relOpI _ Ne _ x y = Just (not ((==) x y))
relOpI _ Lt w x y = Just ((<) (signedI w x) (signedI w y))
relOpI _ Gt w x y = Just ((<) (signedI w y) (signedI w x))
relOpI _ Le w x y = Just ((<=) (signedI w x) (signedI w y))
relOpI _ Ge w x y = Just ((<=) (signedI w y) (signedI w x))
relOpI _ ULt _ x y = Just ((<) x y)
relOpI _ UGt _ x y = Just ((<) y x)
relOpI _ ULe _ x y = Just ((<=) x y)
relOpI _ UGe _ x y = Just ((<=) y x)
relOpI m (FpIs o) w x y = fpRelI m o w x y

unOpI :: MachineI -> UnOp -> Integer -> Integer -> Maybe Integer
unOpI _ Neg w x = Just (mod2I w (negate x))
unOpI _ Inv w x = Just (mod2I w ((-) (negate x) 1))
unOpI _ Popcnt w x = Just (popcntI w x)
unOpI _ Ctz w x = Just (ctzI w x)
unOpI _ Clz w x = Just (clzI w x)
unOpI _ Sat32 w x
  = Just
      (mod2I w (max (negate 2147483648) (min 2147483647 (signedI w x))))
unOpI m (FpTo o) w x = if (==) w 64 then fpFunI m o x else Nothing

andThen :: Integer -> Maybe Integer -> Maybe Integer
andThen x mb
  = if nonzeroI x then mapJ (\ y -> boolI (nonzeroI y)) mb else
      Just 0

orElse :: Integer -> Maybe Integer -> Maybe Integer
orElse x mb
  = if nonzeroI x then Just 1 else
      mapJ (\ y -> boolI (nonzeroI y)) mb

choose ::
       Integer -> Maybe Integer -> Maybe Integer -> Maybe Integer
choose v ma mb = if nonzeroI v then ma else mb

evalI :: MachineI -> Expr -> Maybe Integer
evalI _ (Const w k) = Just (mod2I (bitsI w) k)
evalI m (RegE r)
  = Just (mod2I (bitsI (regW r)) (regI m (regName r)))
evalI m (MemE w a)
  = mapJ (\ x -> mod2I (bitsI w) (loadI m w x)) (evalI m a)
evalI m (Bin o a b)
  = bindJ (evalI m a)
      (\ x -> bindJ (evalI m b) (binOpI m o (bitsI (widthOf a)) x))
evalI m (Shift o a c)
  = bindJ (evalI m a)
      (\ x -> mapJ (shOpI o (bitsI (widthOf a)) x) (evalI m c))
evalI m (Rel o a b)
  = bindJ (evalI m a)
      (\ x ->
         bindJ (evalI m b)
           (\ y -> mapJ boolI (relOpI m o (bitsI (widthOf a)) x y)))
evalI m (Logic LAnd a b)
  = bindJ (evalI m a) (\ x -> andThen x (evalI m b))
evalI m (Logic LOr a b)
  = bindJ (evalI m a) (\ x -> orElse x (evalI m b))
evalI m (Not a) = mapJ (\ x -> boolI ((==) x 0)) (evalI m a)
evalI m (Un o a)
  = bindJ (evalI m a) (unOpI m o (bitsI (widthOf a)))
evalI m (ZExt _ a) = evalI m a
evalI m (SExt w a)
  = mapJ (\ x -> mod2I (bitsI w) (signedI (bitsI (widthOf a)) x))
      (evalI m a)
evalI m (Trunc w a) = mapJ (mod2I (bitsI w)) (evalI m a)
evalI m (Sel c a b)
  = bindJ (evalI m c) (\ v -> choose v (evalI m a) (evalI m b))
evalI _ (Unk _ _) = Nothing

