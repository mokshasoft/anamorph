-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds, GADTs, RankNTypes, ScopedTypeVariables, TypeOperators #-}
-- | Simplification of typed expressions: constant folding, algebra, and the
-- compiler idioms that read better as C.
--
-- The simplifier is formal/Anamorph/IR/Simplify.agda, compiled by agda2hs
-- ("Anamorph.IR.Simplify"), where its rules are proved (plan 0.16, section
-- 2). It works on expressions whose width is a value; this module is the
-- boundary: the GADT out ('toU'), simplified, and back ('at'), where the
-- widths are checked again by GHC's types.
--
-- No rule drops or duplicates a memory read: @x & 0@ stays when x loads.
module Disasm.IR.Typed.Simplify
  ( simplifyT
  , stable
  , bitsBound
  , notE
  , logicE
    -- * The boundary, for the other modules compiled from Agda
  , toU
  , at
  , some
  , Sized(Sized)
  , wU
  , wB
  , SomeSW(SomeSW)
  , machine
  ) where

import           Anamorph.IR.EvalI (MachineI(MachineI), guardI)
import qualified Anamorph.IR.Expr as U
import qualified Anamorph.IR.Simplify as S
import           Data.Type.Equality ((:~:)(Refl), testEquality)
import qualified Disasm.IR.Float as F
import           Disasm.IR.Typed
  ( BinOp(Add, And, Fp, Mul, Or, SDiv, SMod, SMulHi, Sub, UDiv, UMod, UMulHi, Xor)
  , Expr(Bin, Const, Logic, MemE, Not, RegE, Rel, Sel, SExt, Shift, Trunc, Un, Unk, ZExt)
  , KnownW
  , LogOp(LAnd, LOr)
  , Narrower(Narrower)
  , Reg(Reg)
  , RelOp(Eq, FpIs, Ge, Gt, Le, Lt, Ne, UGe, UGt, ULe, ULt)
  , ShOp(Sar, Shl, Shr)
  , SW(SW1, SW16, SW32, SW64, SW8)
  , UnOp(Clz, Ctz, FpTo, Inv, Neg, Popcnt, Sat32)
  , W(W1)
  , narrower
  , type(<:)
  , widthOf
  , withKnown
  )

-- | Simplify bottom-up: children first, then the node.
simplifyT :: Expr w -> Expr w
simplifyT e = back e (S.simplifyT machine (toU e))

-- | The opposite of a condition.
notE :: Expr 'W1 -> Expr 'W1
notE a = back a (S.notE S.deep (toU a))

-- | Two conditions joined, both simplified already.
logicE :: LogOp -> Expr 'W1 -> Expr 'W1 -> Expr 'W1
logicE o a b = back a (S.logicE S.deep (logOp o) (toU a) (toU b))

-- | Evaluates to the same value every time: no memory read, nothing unknown.
stable :: Expr w -> Bool
stable = S.stable . toU

-- | An upper bound on the number of significant bits: the value is below
-- 2^(bitsBound e).
bitsBound :: Expr w -> Int
bitsBound = fromInteger . S.bitsBound . toU

-- | The result at e's width. The simplifier keeps the width (to be proved
-- in Agda); until then a result of another width is a bug, said loudly.
back :: Expr w -> U.Expr -> Expr w
back e u = case at (widthOf e) u of
  Just e' -> e'
  Nothing -> error ("simplifyT: the width changed, " ++ show e)

-- | What evaluates closed expressions: no register or memory is read; the
-- float operations are "Disasm.IR.Float"'s, each result at its width
-- (formal/Anamorph/IR/EvalI.agda guardI, Flow/Floats.agda: so the semantics' floats are these).
machine :: MachineI
machine = guardI $ MachineI (const 0) (const 0)
  (\o n x y -> F.fpArith (fpOpB o) (fromInteger n) x y)
  (\o n x y -> F.fpRel (fpRelB o) (fromInteger n) x y)
  (\o x -> F.fpFun (fpFunB o) x)

-- ---------------------------------------------------------------------------
-- Out

toU :: Expr w -> U.Expr
toU e = case e of
  Const k -> U.Const (wU (widthOf e)) k
  RegE (Reg n w) -> U.RegE (U.MkReg n (wU w))
  MemE a -> U.MemE (wU (widthOf e)) (toU a)
  Bin o a b -> U.Bin (binOp o) (toU a) (toU b)
  Shift o a c -> U.Shift (shOp o) (toU a) (toU c)
  Rel o a b -> U.Rel (relOp o) (toU a) (toU b)
  Logic o a b -> U.Logic (logOp o) (toU a) (toU b)
  Not a -> U.Not (toU a)
  Un o a -> U.Un (unOp o) (toU a)
  ZExt a -> U.ZExt (wU (widthOf e)) (toU a)
  SExt a -> U.SExt (wU (widthOf e)) (toU a)
  Trunc a -> U.Trunc (wU (widthOf e)) (toU a)
  Sel c a b -> U.Sel (toU c) (toU a) (toU b)
  Unk s -> U.Unk (wU (widthOf e)) s

wU :: SW w -> U.W
wU w = case w of
  SW1 -> U.W1
  SW8 -> U.W8
  SW16 -> U.W16
  SW32 -> U.W32
  SW64 -> U.W64

-- ---------------------------------------------------------------------------
-- Back

data SomeSW = forall w. SomeSW (SW w)

wB :: U.W -> SomeSW
wB w = case w of
  U.W1 -> SomeSW SW1
  U.W8 -> SomeSW SW8
  U.W16 -> SomeSW SW16
  U.W32 -> SomeSW SW32
  U.W64 -> SomeSW SW64

-- | An expression with its width, known without walking it ('widthOf'
-- goes down the left of a tree: at each node, that is quadratic).
data Sized = forall w. Sized (SW w) (Expr w)

-- | The expression at width w, if it has that width.
at :: SW w -> U.Expr -> Maybe (Expr w)
at w u = do
  Sized v e <- some u
  Refl <- testEquality v w
  pure e

some :: U.Expr -> Maybe Sized
some u = case u of
  U.Const v k -> case wB v of SomeSW w -> Just (Sized w (withKnown w (constAt w k)))
  U.RegE (U.MkReg n v) -> case wB v of SomeSW w -> Just (Sized w (RegE (Reg n w)))
  U.MemE v a -> do
    Sized _ a' <- some a
    case wB v of SomeSW w -> Just (Sized w (withKnown w (memAt w a')))
  U.Bin o a b -> do
    Sized w a' <- some a
    b' <- at w b
    Just (Sized w (Bin (binOpB o) a' b'))
  U.Shift o a c -> do
    Sized w a' <- some a
    Sized _ c' <- some c
    Just (Sized w (Shift (shOpB o) a' c'))
  U.Rel o a b -> do
    Sized w a' <- some a
    b' <- at w b
    Just (Sized SW1 (Rel (relOpB o) a' b'))
  U.Logic o a b -> do
    a' <- at SW1 a
    b' <- at SW1 b
    Just (Sized SW1 (Logic (logOpB o) a' b'))
  U.Not a -> Sized SW1 . Not <$> at SW1 a
  U.Un o a -> do
    Sized w a' <- some a
    Just (Sized w (Un (unOpB o) a'))
  U.ZExt v a -> do
    Sized x a' <- some a
    case wB v of
      SomeSW w -> do
        Narrower <- narrower x w
        Just (Sized w (withKnown w (zextAt w a')))
  U.SExt v a -> do
    Sized x a' <- some a
    case wB v of
      SomeSW w -> do
        Narrower <- narrower x w
        Just (Sized w (withKnown w (sextAt w a')))
  U.Trunc v a -> do
    Sized x a' <- some a
    case wB v of
      SomeSW w -> do
        Narrower <- narrower w x
        Just (Sized w (withKnown w (truncAt w a')))
  U.Sel c a b -> do
    c' <- at SW1 c
    Sized w a' <- some a
    b' <- at w b
    Just (Sized w (Sel c' a' b'))
  U.Unk v s -> case wB v of SomeSW w -> Just (Sized w (withKnown w (unkAt w s)))

-- (The width named, for the constructors that take it from the type.)
constAt :: KnownW w => SW w -> Integer -> Expr w
constAt _ = Const

memAt :: KnownW w => SW w -> Expr a -> Expr w
memAt _ = MemE

unkAt :: KnownW w => SW w -> String -> Expr w
unkAt _ = Unk

zextAt :: (KnownW w, v <: w) => SW w -> Expr v -> Expr w
zextAt _ = ZExt

sextAt :: (KnownW w, v <: w) => SW w -> Expr v -> Expr w
sextAt _ = SExt

truncAt :: (KnownW w, w <: v) => SW w -> Expr v -> Expr w
truncAt _ = Trunc

-- ---------------------------------------------------------------------------
-- The operators, one to one

binOp :: BinOp -> U.BinOp
binOp o = case o of
  Add -> U.Add; Sub -> U.Sub; Mul -> U.Mul; And -> U.And; Or -> U.Or; Xor -> U.Xor
  UDiv -> U.UDiv; UMod -> U.UMod; SDiv -> U.SDiv; SMod -> U.SMod
  UMulHi -> U.UMulHi; SMulHi -> U.SMulHi; Fp f -> U.Fp (fpOp f)

binOpB :: U.BinOp -> BinOp
binOpB o = case o of
  U.Add -> Add; U.Sub -> Sub; U.Mul -> Mul; U.And -> And; U.Or -> Or; U.Xor -> Xor
  U.UDiv -> UDiv; U.UMod -> UMod; U.SDiv -> SDiv; U.SMod -> SMod
  U.UMulHi -> UMulHi; U.SMulHi -> SMulHi; U.Fp f -> Fp (fpOpB f)

shOp :: ShOp -> U.ShOp
shOp o = case o of Shl -> U.Shl; Shr -> U.Shr; Sar -> U.Sar

shOpB :: U.ShOp -> ShOp
shOpB o = case o of U.Shl -> Shl; U.Shr -> Shr; U.Sar -> Sar

relOp :: RelOp -> U.RelOp
relOp o = case o of
  Eq -> U.Eq; Ne -> U.Ne; Lt -> U.Lt; Gt -> U.Gt; Le -> U.Le; Ge -> U.Ge
  ULt -> U.ULt; UGt -> U.UGt; ULe -> U.ULe; UGe -> U.UGe; FpIs f -> U.FpIs (fpRel f)

relOpB :: U.RelOp -> RelOp
relOpB o = case o of
  U.Eq -> Eq; U.Ne -> Ne; U.Lt -> Lt; U.Gt -> Gt; U.Le -> Le; U.Ge -> Ge
  U.ULt -> ULt; U.UGt -> UGt; U.ULe -> ULe; U.UGe -> UGe; U.FpIs f -> FpIs (fpRelB f)

logOp :: LogOp -> U.LogOp
logOp o = case o of LAnd -> U.LAnd; LOr -> U.LOr

logOpB :: U.LogOp -> LogOp
logOpB o = case o of U.LAnd -> LAnd; U.LOr -> LOr

unOp :: UnOp -> U.UnOp
unOp o = case o of
  Neg -> U.Neg; Inv -> U.Inv; Popcnt -> U.Popcnt; Ctz -> U.Ctz; Clz -> U.Clz
  Sat32 -> U.Sat32; FpTo f -> U.FpTo (fpFun f)

unOpB :: U.UnOp -> UnOp
unOpB o = case o of
  U.Neg -> Neg; U.Inv -> Inv; U.Popcnt -> Popcnt; U.Ctz -> Ctz; U.Clz -> Clz
  U.Sat32 -> Sat32; U.FpTo f -> FpTo (fpFunB f)

fpOp :: F.FpOp -> U.FpOp
fpOp o = case o of F.FAdd -> U.FAdd; F.FSub -> U.FSub; F.FMul -> U.FMul; F.FDiv -> U.FDiv

fpOpB :: U.FpOp -> F.FpOp
fpOpB o = case o of U.FAdd -> F.FAdd; U.FSub -> F.FSub; U.FMul -> F.FMul; U.FDiv -> F.FDiv

fpRel :: F.FpRel -> U.FpRel
fpRel o = case o of F.FEq -> U.FEq; F.FLt -> U.FLt; F.FLe -> U.FLe

fpRelB :: U.FpRel -> F.FpRel
fpRelB o = case o of U.FEq -> F.FEq; U.FLt -> F.FLt; U.FLe -> F.FLe

fpFun :: F.FpFun -> U.FpFun
fpFun o = case o of
  F.F32ToF64 -> U.F32ToF64; F.F64ToF32 -> U.F64ToF32
  F.S64ToF32 -> U.S64ToF32; F.S64ToF64 -> U.S64ToF64
  F.F64ToS64 -> U.F64ToS64; F.F64ToS32 -> U.F64ToS32
  F.F64SatS16 -> U.F64SatS16; F.F64SatU16 -> U.F64SatU16
  F.F64SatS32 -> U.F64SatS32; F.F64SatU32 -> U.F64SatU32
  F.F32Sqrt -> U.F32Sqrt; F.F64Sqrt -> U.F64Sqrt

fpFunB :: U.FpFun -> F.FpFun
fpFunB o = case o of
  U.F32ToF64 -> F.F32ToF64; U.F64ToF32 -> F.F64ToF32
  U.S64ToF32 -> F.S64ToF32; U.S64ToF64 -> F.S64ToF64
  U.F64ToS64 -> F.F64ToS64; U.F64ToS32 -> F.F64ToS32
  U.F64SatS16 -> F.F64SatS16; U.F64SatU16 -> F.F64SatU16
  U.F64SatS32 -> F.F64SatS32; U.F64SatU32 -> F.F64SatU32
  U.F32Sqrt -> F.F32Sqrt; U.F64Sqrt -> F.F64Sqrt
