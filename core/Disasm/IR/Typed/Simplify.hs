-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds, GADTs, ScopedTypeVariables #-}
-- | Simplification of typed expressions: constant
-- folding, algebra, and the compiler idioms that read better as C.
--
-- Every rule keeps the value exactly, at the expression's width (property
-- "simplifyT keeps the value", against "Disasm.IR.Typed.Eval"). Compared
-- with the 64-bit-pattern simplifier ('Disasm.IR.simplifyE'), most rules
-- lose their masks and sign-extension markers: a w-bit operation already
-- wraps at w bits.
--
-- No rule drops or duplicates a memory read: @x & 0@ stays when x loads.
module Disasm.IR.Typed.Simplify
  ( simplifyT
  , stable
  , bitsBound
  , notE
  ) where

import           Data.Bits ((.&.))
import           Data.Type.Equality ((:~:)(Refl), testEquality)
import qualified Disasm.IR.Eval as L
import           Disasm.IR.Typed
  ( BinOp(Add, And, Mul, Or, SDiv, SMod, Sub, UDiv, UMod, Xor)
  , Expr(Bin, Const, Logic, MemE, Not, RegE, Rel, Sel, SExt, Shift, Trunc, Un, Unk, ZExt)
  , LogOp(LAnd, LOr)
  , RelOp(Eq, Ge, Gt, Le, Lt, Ne, UGe, UGt, ULe, ULt)
  , ShOp(Shl, Shr)
  , W(W1)
  , bitsW
  , cnst
  , eqE
  , resize
  , sextTo
  , sresize
  , truncTo
  , widthOf
  , withKnown
  , zextTo
  )
import           Disasm.IR.Typed.Eval (evalT)

-- | Simplify bottom-up: children first, then the node.
simplifyT :: Expr w -> Expr w
simplifyT e = fold $ case e of
  Bin op a b -> bin op (simplifyT a) (simplifyT b)
  Shift op a c -> shift op (simplifyT a) (simplifyT c)
  Rel op a b -> rel op (simplifyT a) (simplifyT b)
  Logic op a b -> logic op (simplifyT a) (simplifyT b)
  Not a -> notE (simplifyT a)
  Un op a -> Un op (simplifyT a)
  -- (the width rules are here: rebuilding a ZExt/SExt/Trunc needs the
  -- constraint the original node's match brings into scope)
  ZExt a -> case simplifyT a of
    ZExt x | Just y <- zextTo w x -> y            -- twice is once
    a' -> ZExt a'
  SExt a -> case simplifyT a of
    SExt x | Just y <- sextTo w x -> y
    ZExt x | Just y <- zextTo w x -> y            -- its sign bit is 0
    a' -> SExt a'
  Trunc a -> case simplifyT a of
    ZExt x -> resize w x                          -- the low bits of x
    SExt x -> sresize w x
    Trunc x | Just y <- truncTo w x -> y
    a' -> Trunc a'
  Sel c a b -> sel (simplifyT c) (simplifyT a) (simplifyT b)
  MemE a -> MemE (simplifyT a)
  _ -> e
  where w = widthOf e

-- | A node whose operands are all constants becomes its value.
fold :: Expr w -> Expr w
fold e
  | closed e, not (isConst e), Just v <- evalT nothing e = withKnown (widthOf e) (Const v)
  | otherwise = e
  where
    nothing = L.initSt (const 0) (const 0)   -- never read: e is closed
    isConst (Const _) = True
    isConst _ = False

-- | No register, memory or unknown inside.
closed :: Expr w -> Bool
closed e = case e of
  Const _ -> True
  RegE _ -> False
  MemE _ -> False
  Unk _ -> False
  Bin _ a b -> closed a && closed b
  Shift _ a c -> closed a && closed c
  Rel _ a b -> closed a && closed b
  Logic _ a b -> closed a && closed b
  Not a -> closed a
  Un _ a -> closed a
  ZExt a -> closed a
  SExt a -> closed a
  Trunc a -> closed a
  Sel c a b -> closed c && closed a && closed b

-- | Evaluates to the same value every time: no memory read, nothing unknown.
stable :: Expr w -> Bool
stable e = case e of
  Const _ -> True
  RegE _ -> True
  MemE _ -> False
  Unk _ -> False
  Bin _ a b -> stable a && stable b
  Shift _ a c -> stable a && stable c
  Rel _ a b -> stable a && stable b
  Logic _ a b -> stable a && stable b
  Not a -> stable a
  Un _ a -> stable a
  ZExt a -> stable a
  SExt a -> stable a
  Trunc a -> stable a
  Sel c a b -> stable c && stable a && stable b

-- | An upper bound on the number of significant bits: the value is below
-- 2^(bitsBound e).
bitsBound :: Expr w -> Int
bitsBound e = case e of
  Const k -> length (takeWhile (> 0) (iterate (`div` 2) k))
  ZExt a -> bitsBound a
  Bin And a b -> min (bitsBound a) (bitsBound b)
  Bin Or a b -> max (bitsBound a) (bitsBound b)
  Bin Xor a b -> max (bitsBound a) (bitsBound b)
  Bin UDiv a _ -> bitsBound a
  Bin UMod a b -> min (bitsBound a) (bitsBound b)
  Shift Shr a (Const k) -> max 0 (bitsBound a - fromInteger (min 64 k))
  _ -> bitsW (widthOf e)

ones :: Expr w -> Integer
ones e = 2 ^ bitsW (widthOf e) - 1

isMask :: Integer -> Bool
isMask q = q >= 0 && (q + 1) .&. q == 0

-- | A constant at the width of an expression.
kOf :: Expr w -> Integer -> Expr w
kOf e k = withKnown (widthOf e) (cnst k)

-- | x * c, also written as a shift.
multiple :: Expr w -> Maybe (Expr w, Integer)
multiple e = case e of
  Bin Mul x (Const c) -> Just (x, c)
  Shift Shl x (Const k) | k < 16 -> Just (x, 2 ^ k)
  _ -> Nothing

bin :: BinOp -> Expr w -> Expr w -> Expr w
bin op a b = case (op, a, b) of
  -- identities
  (Add, x, Const 0) -> x
  (Sub, x, Const 0) -> x
  (Or, x, Const 0) -> x
  (Xor, x, Const 0) -> x
  (Add, Const 0, y) -> y
  (Or, Const 0, y) -> y
  (Xor, Const 0, y) -> y
  (Mul, x, Const 1) -> x
  (Mul, Const 1, y) -> y
  (And, x, Const q) | q == ones x -> x
  -- masks
  (And, Bin And x (Const p), Const q) -> bin And x (kOf x (p .&. q))
  (And, x, Const q) | isMask q, q + 1 >= 2 ^ bitsBound x -> x
  -- constant chains: the constant goes last, so that chains of them meet
  (Add, Const p, y) | not (closed y) -> bin Add y (kOf y p)
  (Add, Bin Add x (Const p), Const q) -> bin Add x (kOf x (p + q))
  (Add, Bin Sub x (Const p), Const q) -> bin Add x (kOf x (q - p))
  (Sub, Bin Add x (Const p), Const q) -> bin Add x (kOf x (p - q))
  (Sub, Bin Sub x (Const p), Const q) -> bin Sub x (kOf x (p + q))
  (Sub, x, y) | x == y, stable x -> kOf x 0
  (And, x, y) | x == y, stable x -> x          -- test al, al
  (Or, x, y) | x == y, stable x -> x
  (Xor, x, y) | x == y, stable x -> kOf x 0
  -- compiler idioms, exact at w bits: x - (x / k) * k  ==  x % k
  (Sub, x, Bin Mul (Const k) (Bin UDiv x' (Const k'))) | x == x', k == k' -> Bin UMod x (kOf x k)
  (Sub, x, Bin Mul (Bin UDiv x' (Const k')) (Const k)) | x == x', k == k' -> Bin UMod x (kOf x k)
  (Sub, x, Bin Mul (Const k) (Bin SDiv x' (Const k'))) | x == x', k == k' -> Bin SMod x (kOf x k)
  (Sub, x, Bin Mul (Bin SDiv x' (Const k')) (Const k)) | x == x', k == k' -> Bin SMod x (kOf x k)
  -- shift-and-add multiplication
  (Add, x, Shift Shl x' (Const k)) | x == x', k > 0, k < 16 -> bin Mul x (kOf x (2 ^ k + 1))
  (Add, _, _) | Just (x, c) <- multiple a, Just (x', c') <- multiple b, x == x' -> bin Mul x (kOf x (c + c'))
  (Sub, Shift Shl x (Const k), x') | x == x', k > 0, k < 16 -> bin Mul x (kOf x (2 ^ k - 1))
  (Mul, Bin Mul x (Const c), Const k) -> Bin Mul x (kOf x (c * k))
  (Mul, Const k, Bin Mul x (Const c)) -> Bin Mul x (kOf x (c * k))
  _ -> Bin op a b

shift :: ShOp -> Expr w -> Expr c -> Expr w
shift op a c = case (op, a, c) of
  (_, x, Const 0) -> x
  (Shl, Bin Mul x (Const k), Const n) | n < 16 -> Bin Mul x (kOf x (k * 2 ^ n))
  _ -> Shift op a c

rel :: RelOp -> Expr w -> Expr w -> Expr 'W1
rel op a b = case op of
  Eq | a == b, stable a -> cnst 1
  Ne | a == b, stable a -> cnst 0
  _ -> Rel op a b

logic :: LogOp -> Expr 'W1 -> Expr 'W1 -> Expr 'W1
logic op a b = case (op, a, b) of
  (LAnd, Const 0, _) -> cnst 0
  (LAnd, Const _, y) -> y
  (LAnd, x, Const 1) -> x
  (LOr, Const 0, y) -> y
  (LOr, Const _, _) -> cnst 1
  (LOr, x, Const 0) -> x
  -- x < y || x == y  is  x <= y; x >= y && x != y  is  x > y
  (LOr, Rel ULt x y, Rel Eq x' y') | eqE x x', eqE y y' -> sameW x x' (\x2 -> sameW y y' (\y2 -> Rel ULe x2 y2) (Logic op a b)) (Logic op a b)
  (LAnd, Rel UGe x y, Rel Ne x' y') | eqE x x', eqE y y' -> sameW x x' (\x2 -> sameW y y' (\y2 -> Rel UGt x2 y2) (Logic op a b)) (Logic op a b)
  _ -> Logic op a b

-- | Two operands of possibly different static widths, known equal: proceed
-- at one width.
sameW :: Expr u -> Expr v -> (Expr v -> r) -> r -> r
sameW x y k other = case testEquality (widthOf x) (widthOf y) of
  Just Refl -> k x
  Nothing -> other

notE :: Expr 'W1 -> Expr 'W1
notE a = case a of
  Rel o x y | Just o' <- lookup o opposite -> Rel o' x y
  Not x -> x
  Logic LAnd x y | isRel x, isRel y -> logic LOr (notE x) (notE y)
  Logic LOr x y | isRel x, isRel y -> logic LAnd (notE x) (notE y)
  _ -> Not a
  where
    isRel (Rel {}) = True
    isRel _ = False

opposite :: [(RelOp, RelOp)]
opposite =
  [ (Eq, Ne), (Ne, Eq), (Lt, Ge), (Ge, Lt), (Gt, Le), (Le, Gt)
  , (ULt, UGe), (UGe, ULt), (UGt, ULe), (ULe, UGt) ]

sel :: Expr 'W1 -> Expr w -> Expr w -> Expr w
sel c a b = case c of
  Const 0 -> b
  Const _ -> a
  _ | a == b -> a
    | otherwise -> Sel c a b
