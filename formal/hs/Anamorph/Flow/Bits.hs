module Anamorph.Flow.Bits where

import           Anamorph.IR.EvalI (bitsI, mod2I)
import           Anamorph.IR.Expr
  ( BinOp(Add, And, Fp, Mul, Or, SDiv, SMod, SMulHi, Sub, UDiv, UMod, UMulHi, Xor)
  , Expr(Bin, Const, Logic, MemE, Not, RegE, Rel, Sel, SExt, Shift, Trunc, Un, Unk, ZExt)
  , Reg(regName, regW)
  , ShOp(Sar, Shl, Shr)
  , UnOp(Clz, Ctz, FpTo, Inv, Neg, Popcnt, Sat32)
  , W
  , widthOf
  )
import           Anamorph.Prim.GHC (bitLenI, divI, pow2)
import           Data.Bits ((.&.), xor)

data Ask = Every
         | Only Integer

type Need = [(String, Integer)]

maskW :: W -> Integer
maskW w = (-) (pow2 (bitsI w)) 1

atW :: W -> Ask -> Integer
atW w Every = maskW w
atW _ (Only m) = m

belowI :: Integer -> Integer
belowI m = (-) (pow2 (bitLenI m)) 1

constAt :: Expr -> Maybe Integer
constAt (Const w k) = Just (mod2I (bitsI w) k)
constAt _ = Nothing

both :: (Ask -> Need) -> (Ask -> Need) -> Ask -> Need
both f g a = f a ++ g a

andNeed ::
        Maybe Integer -> (Ask -> Need) -> (Ask -> Need) -> Integer -> Need
andNeed (Just k) f _ m = f (Only ((.&.) m k))
andNeed Nothing f g m = both f g (Only m)

orNeed ::
       Maybe Integer -> (Ask -> Need) -> (Ask -> Need) -> Integer -> Need
orNeed (Just k) f _ m = f (Only (xor m ((.&.) m k)))
orNeed Nothing f g m = both f g (Only m)

binNeed ::
        BinOp ->
          W -> Maybe Integer -> (Ask -> Need) -> (Ask -> Need) -> Ask -> Need
binNeed And w k f g a = andNeed k f g (atW w a)
binNeed Or w k f g a = orNeed k f g (atW w a)
binNeed Xor w _ f g a = both f g (Only (atW w a))
binNeed Add w _ f g a = both f g (Only (belowI (atW w a)))
binNeed Sub w _ f g a = both f g (Only (belowI (atW w a)))
binNeed Mul w _ f g a = both f g (Only (belowI (atW w a)))
binNeed UDiv _ _ f g _ = both f g Every
binNeed UMod _ _ f g _ = both f g Every
binNeed SDiv _ _ f g _ = both f g Every
binNeed SMod _ _ f g _ = both f g Every
binNeed UMulHi _ _ f g _ = both f g Every
binNeed SMulHi _ _ f g _ = both f g Every
binNeed (Fp _) _ _ f g _ = both f g Every

shlNeed :: Bool -> Integer -> (Ask -> Need) -> Integer -> Need
shlNeed True k f m = f (Only (divI m (pow2 k)))
shlNeed False _ f _ = f Every

shrNeed :: Bool -> Integer -> (Ask -> Need) -> Ask -> Need
shrNeed True k f (Only m) = f (Only ((*) m (pow2 k)))
shrNeed True _ f Every = f Every
shrNeed False _ f _ = f Every

shNeed ::
       ShOp ->
         W -> Maybe Integer -> (Ask -> Need) -> (Ask -> Need) -> Ask -> Need
shNeed Shl w (Just k) f _ a
  = shlNeed ((<) k (bitsI w)) k f (atW w a)
shNeed Shr w (Just k) f _ a = shrNeed ((<) k (bitsI w)) k f a
shNeed Sar _ (Just _) f g _ = both f g Every
shNeed _ _ Nothing f g _ = both f g Every

unNeed :: UnOp -> W -> (Ask -> Need) -> Ask -> Need
unNeed Neg w f a = f (Only (belowI (atW w a)))
unNeed Inv w f a = f (Only (belowI (atW w a)))
unNeed Popcnt _ f _ = f Every
unNeed Ctz _ f _ = f Every
unNeed Clz _ f _ = f Every
unNeed Sat32 _ f _ = f Every
unNeed (FpTo _) _ f _ = f Every

needs :: Expr -> Ask -> Need
needs (Const _ _) _ = []
needs (RegE r) ask
  = [(regName r, (.&.) (atW (regW r) ask) (maskW (regW r)))]
needs (MemE _ a) _ = needs a Every
needs (Bin o a b) ask
  = binNeed o (widthOf a) (constAt b) (needs a) (needs b) ask
needs (Shift o a b) ask
  = shNeed o (widthOf a) (constAt b) (needs a) (needs b) ask
needs (Rel _ a b) _ = both (needs a) (needs b) Every
needs (Logic _ a b) _ = both (needs a) (needs b) Every
needs (Not a) _ = needs a Every
needs (Un o a) ask = unNeed o (widthOf a) (needs a) ask
needs (ZExt _ a) ask = needs a ask
needs (SExt _ a) _ = needs a Every
needs (Trunc w a) ask
  = needs a (Only ((.&.) (atW w ask) (maskW w)))
needs (Sel c a b) ask
  = needs c Every ++ both (needs a) (needs b) ask
needs (Unk _ _) _ = []

