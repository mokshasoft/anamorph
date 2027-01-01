module Anamorph.IR.Expr where

data W = W1
       | W8
       | W16
       | W32
       | W64
           deriving (Eq, Ord, Show)

eqW :: W -> W -> Bool
eqW W1 W1 = True
eqW W8 W8 = True
eqW W16 W16 = True
eqW W32 W32 = True
eqW W64 W64 = True
eqW _ _ = False

ltW :: W -> W -> Bool
ltW W1 W8 = True
ltW W1 W16 = True
ltW W1 W32 = True
ltW W1 W64 = True
ltW W8 W16 = True
ltW W8 W32 = True
ltW W8 W64 = True
ltW W16 W32 = True
ltW W16 W64 = True
ltW W32 W64 = True
ltW _ _ = False

data Reg = MkReg{regName :: String, regW :: W}

data FpOp = FAdd
          | FSub
          | FMul
          | FDiv
              deriving (Eq, Show)

data FpRel = FEq
           | FLt
           | FLe
               deriving (Eq, Show)

data FpFun = F32ToF64
           | F64ToF32
           | S64ToF32
           | S64ToF64
           | F64ToS64
           | F64ToS32
           | F64SatS16
           | F64SatU16
           | F64SatS32
           | F64SatU32
           | F32Sqrt
           | F64Sqrt
               deriving (Eq, Show)

data BinOp = Add
           | Sub
           | Mul
           | And
           | Or
           | Xor
           | UDiv
           | UMod
           | SDiv
           | SMod
           | UMulHi
           | SMulHi
           | Fp FpOp
               deriving (Eq, Show)

data ShOp = Shl
          | Shr
          | Sar
              deriving (Eq, Show)

data RelOp = Eq
           | Ne
           | Lt
           | Gt
           | Le
           | Ge
           | ULt
           | UGt
           | ULe
           | UGe
           | FpIs FpRel
               deriving (Eq, Show)

data LogOp = LAnd
           | LOr
               deriving (Eq, Show)

data UnOp = Neg
          | Inv
          | Popcnt
          | Ctz
          | Clz
          | Sat32
          | FpTo FpFun
              deriving (Eq, Show)

data Expr = Const W Integer
          | RegE Reg
          | MemE W Expr
          | Bin BinOp Expr Expr
          | Shift ShOp Expr Expr
          | Rel RelOp Expr Expr
          | Logic LogOp Expr Expr
          | Not Expr
          | Un UnOp Expr
          | ZExt W Expr
          | SExt W Expr
          | Trunc W Expr
          | Sel Expr Expr Expr
          | Unk W String

widthOf :: Expr -> W
widthOf (Const w _) = w
widthOf (RegE r) = regW r
widthOf (MemE w _) = w
widthOf (Bin _ a _) = widthOf a
widthOf (Shift _ a _) = widthOf a
widthOf (Rel _ _ _) = W1
widthOf (Logic _ _ _) = W1
widthOf (Not _) = W1
widthOf (Un _ a) = widthOf a
widthOf (ZExt w _) = w
widthOf (SExt w _) = w
widthOf (Trunc w _) = w
widthOf (Sel _ a _) = widthOf a
widthOf (Unk w _) = w

