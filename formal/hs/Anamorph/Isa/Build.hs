module Anamorph.Isa.Build where

import           Anamorph.IR.Expr
  ( BinOp(Add, And, Sub, Xor)
  , Expr(Bin, Rel, Sel, SExt, ZExt)
  , RelOp(Eq, Le, Lt, UGe, ULe, ULt)
  , W(W64)
  , widthOf
  )
import           Anamorph.IR.Simplify (kOf)

zeroB :: Expr -> Expr
zeroB a = Rel Eq a (kOf a 0)

negB :: Expr -> Expr
negB a = Rel Lt a (kOf a 0)

carryAdd :: Expr -> Expr -> Expr
carryAdd a b = Rel ULt (Bin Add a b) a

borrow :: Expr -> Expr -> Expr
borrow a b = Rel ULt a b

unborrowed :: Expr -> Expr -> Expr
unborrowed a b = Rel UGe a b

overAdd :: Expr -> Expr -> Expr -> Expr
overAdd a b r = negB (Bin And (Bin Xor a r) (Bin Xor b r))

overSub :: Expr -> Expr -> Expr -> Expr
overSub a b r = negB (Bin And (Bin Xor a b) (Bin Xor a r))

addC :: Expr -> Expr -> Expr -> Expr
addC a b c = Bin Add (Bin Add a b) (ZExt (widthOf a) c)

subC :: Expr -> Expr -> Expr -> Expr
subC a b c = Bin Sub (Bin Sub a b) (ZExt (widthOf a) c)

carryAddC :: Expr -> Expr -> Expr -> Expr
carryAddC a r c = Sel c (Rel ULe r a) (Rel ULt r a)

borrowC :: Expr -> Expr -> Expr -> Expr
borrowC a b c = Sel c (Rel ULe a b) (Rel ULt a b)

exactAddB :: Expr -> Expr -> Expr
exactAddB a b = Bin Add (SExt W64 a) (SExt W64 b)

exactSubB :: Expr -> Expr -> Expr
exactSubB a b = Bin Sub (SExt W64 a) (SExt W64 b)

exactAddCB :: Expr -> Expr -> Expr -> Expr
exactAddCB a b c = Bin Add (exactAddB a b) (ZExt W64 c)

exactSubCB :: Expr -> Expr -> Expr -> Expr
exactSubCB a b c = Bin Sub (exactSubB a b) (ZExt W64 c)

belowZero :: Expr -> Expr
belowZero e = Rel Lt e (kOf e 0)

notAboveZero :: Expr -> Expr
notAboveZero e = Rel Le e (kOf e 0)

