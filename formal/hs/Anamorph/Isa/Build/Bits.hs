module Anamorph.Isa.Build.Bits where

import           Anamorph.IR.Expr
  ( BinOp(And, Or, Sub, Xor)
  , Expr(Bin, Rel, Sel, SExt, Shift, Trunc, ZExt)
  , RelOp(Gt, Lt)
  , ShOp(Sar, Shl, Shr)
  , W(W1)
  , widthOf
  )
import           Anamorph.IR.Simplify (cnst, kOf)
import           Anamorph.Prim.GHC (pow2)

bitB :: Expr -> Expr -> Expr
bitB a c = Trunc W1 (Shift Shr a c)

asBit :: Expr -> Expr -> Expr
asBit a c = Trunc W1 (Shift Sar a c)

rotB :: Expr -> Expr -> Expr -> Expr
rotB a c rest = Bin Or (Shift Shr a c) (Shift Shl a rest)

lowB :: Integer -> Expr -> Expr
lowB n a = Bin And a (kOf a ((-) (pow2 n) 1))

fieldB :: Integer -> Integer -> Expr -> Expr
fieldB o n a = lowB n (Shift Shr a (kOf a o))

signB :: Integer -> Expr -> Expr
signB n a
  = Bin Sub (Bin Xor (lowB n a) (kOf a (pow2 ((-) n 1))))
      (kOf a (pow2 ((-) n 1)))

signW :: W -> Expr -> Expr
signW v a = SExt (widthOf a) (Trunc v a)

insertB :: Integer -> Integer -> Expr -> Expr -> Expr
insertB o n v x
  = Bin Or
      (Bin And x
         (kOf x ((-) (negate ((*) ((-) (pow2 n) 1) (pow2 o))) 1)))
      (Shift Shl (lowB n v) (kOf v o))

joinB :: W -> Integer -> Expr -> Expr -> Expr
joinB w n hi lo
  = Bin Or (Shift Shl (ZExt w hi) (cnst w n)) (ZExt w lo)

clampB :: Integer -> Integer -> Expr -> Expr
clampB lo hi a
  = Sel (Rel Lt a (kOf a lo)) (kOf a lo)
      (Sel (Rel Gt a (kOf a hi)) (kOf a hi) a)

