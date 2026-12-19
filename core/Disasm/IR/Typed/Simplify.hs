-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds, GADTs, RankNTypes, ScopedTypeVariables #-}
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
  , logicE
  ) where

import           Data.Bits ((.&.), (.|.))
import           Data.Type.Equality ((:~:)(Refl), testEquality)
import qualified Disasm.IR.Eval as L
import           Disasm.IR.Float (FpRel(FEq))
import           Disasm.IR.Typed
  ( BinOp(Add, And, Mul, Or, SDiv, SMod, Sub, UDiv, UMod, Xor)
  , Expr(Bin, Const, Logic, MemE, Not, RegE, Rel, Sel, SExt, Shift, Trunc, Un, Unk, ZExt)
  , LogOp(LAnd, LOr)
  , RelOp(Eq, FpIs, Ge, Gt, Le, Lt, Ne, UGe, UGt, ULe, ULt)
  , ShOp(Shl, Shr)
  , SW(SW1)
  , UnOp(Inv)
  , W(W1, W8)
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
  Logic op a b -> logicE op (simplifyT a) (simplifyT b)
  Not a -> notE (simplifyT a)
  Un op a -> case (op, simplifyT a) of
    (Inv, Sel c (Const p) (Const q)) -> withKnown w (Sel c (cnst (-1 - p)) (cnst (-1 - q)))
    (_, a') -> Un op a'
  -- (the width rules are here: rebuilding a ZExt/SExt/Trunc needs the
  -- constraint the original node's match brings into scope)
  ZExt a -> case simplifyT a of
    ZExt x | Just y <- zextTo w x -> y            -- twice is once
    a'@Bin{} | Just y <- unnarrowed w a' -> y
    a' -> ZExt a'
  SExt a -> case simplifyT a of
    SExt x | Just y <- sextTo w x -> y
    ZExt x | Just y <- zextTo w x -> y            -- its sign bit is 0
    a' -> SExt a'
  Trunc a -> case simplifyT a of
    ZExt x -> resize w x                          -- the low bits of x
    SExt x -> sresize w x
    Trunc x | Just y <- truncTo w x -> y
    -- a choice of two constants: of their low bits (a Hexagon predicate,
    -- 0xff or 0, read for its bit 0)
    Sel c x@(Const _) y@(Const _) | Just x' <- truncTo w x, Just y' <- truncTo w y -> sel c (fold x') (fold y')
    a' -> Trunc a'
  Sel c a b -> sel (simplifyT c) (simplifyT a) (simplifyT b)
  MemE a -> MemE (simplifyT a)
  _ -> e
  where w = widthOf e

-- | The low part of a value changed with constants and widened back, said
-- as masks of the whole value: zext ((x16 & 0xfffe) | 2), where x16 is the
-- low half of x, is (x & 0xfffe) | 2.
unnarrowed :: SW w -> Expr v -> Maybe (Expr w)
unnarrowed w e = withKnown w $ case e of
  Trunc x | Just Refl <- testEquality w (widthOf x) -> Just (bin And x (cnst (ones e)))
  Bin And a (Const k) -> (\a' -> bin And a' (cnst k)) <$> unnarrowed w a
  Bin Or a (Const k) -> (\a' -> bin Or a' (cnst k)) <$> unnarrowed w a
  _ -> Nothing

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
  Shift Shl a (Const k) -> min (bitsW (widthOf e)) (bitsBound a + fromInteger (min 64 k))
  _ -> bitsW (widthOf e)

-- | The bits that can be set: the value never has another one.
mayBits :: Expr w -> Integer
mayBits e = case e of
  Const k -> k
  ZExt a -> mayBits a
  Bin And a b -> mayBits a .&. mayBits b
  Bin Or a b -> mayBits a .|. mayBits b
  Bin Xor a b -> mayBits a .|. mayBits b
  Shift Shr a (Const k) | k < 64 -> mayBits a `div` 2 ^ k
  Shift Shl a (Const k) | k < 64 -> (mayBits a * 2 ^ k) .&. ones e
  _ -> 2 ^ bitsBound e - 1

ones :: Expr w -> Integer
ones e = 2 ^ bitsW (widthOf e) - 1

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
  (Mul, x, Const 0) | stable x -> kOf x 0
  (Mul, Const 0, y) | stable y -> kOf y 0
  (And, x, Const q) | q == ones x -> x
  -- masks
  (And, Bin And x (Const p), Const q) -> bin And x (kOf x (p .&. q))
  (And, x, Const q) | mayBits x .&. q == mayBits x -> x
                    | mayBits x .&. q == 0, stable x -> kOf x 0
  -- a register written in halves, (x & 0xffff0000) | (y & 0xffff): a mask
  -- takes one side away, and two sides of the same value are that value
  (And, Bin Or x y, Const q) | mayBits x .&. q == 0, stable x -> bin And y (kOf y q)
                             | mayBits y .&. q == 0, stable y -> bin And x (kOf x q)
  (And, Bin Or x (Const p), Const q) -> bin Or (bin And x (kOf x q)) (kOf x (p .&. q))
  (Or, Bin And x (Const p), Bin And x' (Const q)) | x == x', stable x -> bin And x (kOf x (p .|. q))
  (Or, Bin Or x (Const p), Const q) -> bin Or x (kOf x (p .|. q))
  (Or, Bin Or x (Const p), y) -> bin Or (bin Or x y) (kOf x p)
  (Or, x, Bin Or y (Const p)) -> bin Or (bin Or x y) (kOf x p)
  (And, Bin And x (Const p), y) -> bin And (bin And x y) (kOf x p)
  (And, x, Bin And y (Const p)) -> bin And (bin And x y) (kOf x p)
  -- a comparison made a mask, to choose with
  (And, Sel c p q, x) | isMask p, isMask q, stable x -> sel c (bin And x p) (bin And x q)
  (And, x, Sel c p q) | isMask p, isMask q, stable x -> sel c (bin And x p) (bin And x q)
  (Or, Sel c x (Const 0), Sel c' (Const 0) y) | c == c', stable c -> sel c x y
  (Or, Sel c (Const 0) y, Sel c' x (Const 0)) | c == c', stable c -> sel c x y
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
  where
    isMask x = case x of
      Const k -> k == 0 || k == ones x
      _ -> False

shift :: ShOp -> Expr w -> Expr c -> Expr w
shift op a c = case (op, a, c) of
  (_, x, Const 0) -> x
  (Shl, Bin Mul x (Const k), Const n) | n < 16 -> Bin Mul x (kOf x (k * 2 ^ n))
  -- the high half changed and put back: (((x >> 16) & a) | b) << 16
  (Shl, Shift Shr x (Const k), Const n) | k == n, n < 64 -> bin And x (kOf x (ones x .&. (ones x * 2 ^ n)))
  (Shl, Bin And x@(Shift Shr _ (Const k)) (Const p), Const n) | k == n, n < 64 ->
    bin And (shift Shl x c) (kOf x ((p * 2 ^ n) .&. ones x))
  (Shl, Bin Or x (Const p), Const n) | n < 64 -> bin Or (shift Shl x c) (kOf x ((p * 2 ^ n) .&. ones x))
  -- two shifts the same way
  (Shl, Shift Shl x (Const k), Const n) | k + n < toInteger (bitsW (widthOf x)) -> Shift Shl x (count (k + n))
  (Shr, Shift Shr x (Const k), Const n) | k + n < toInteger (bitsW (widthOf x)) -> Shift Shr x (count (k + n))
  -- up and down again, where no bit of x is lost at the top
  (Shr, Shift Shl x (Const k), Const n)
    | k < 64, n < 64, bitsBound x + fromInteger k <= bitsW (widthOf x) ->
        if n <= k then shift Shl x (count (k - n)) else shift Shr x (count (n - k))
  _ -> Shift op a c
  where
    -- (of its own width: a sum of two counts need not fit in either's)
    count :: Integer -> Expr 'W8
    count = cnst

rel :: RelOp -> Expr w -> Expr w -> Expr 'W1
rel op a b = case op of
  Eq | a == b, stable a -> cnst 1
  Ne | a == b, stable a -> cnst 0
  UGe | Const 0 <- b, stable a -> cnst 1
  ULt | Const 0 <- b, stable a -> cnst 0
  _ -> Rel op a b

-- | Two conditions joined, both simplified already.
logicE :: LogOp -> Expr 'W1 -> Expr 'W1 -> Expr 'W1
logicE op a b = case (op, a, b) of
  (LAnd, Const 0, _) -> cnst 0
  (LAnd, Const _, y) -> y
  (LAnd, x, Const 1) -> x
  (LOr, Const 0, y) -> y
  (LOr, Const _, _) -> cnst 1
  (LOr, x, Const 0) -> x
  -- p || !p && q  is  p || q; p && (!p || q)  is  p && q
  (LOr, p, Logic LAnd q r) | stable p, r == notE p -> logicE LOr p q
                           | stable p, q == notE p -> logicE LOr p r
  (LOr, Logic LAnd q r, p) | stable p, r == notE p -> logicE LOr q p
                           | stable p, q == notE p -> logicE LOr r p
  (LAnd, p, Logic LOr q r) | stable p, r == notE p -> logicE LAnd p q
                           | stable p, q == notE p -> logicE LAnd p r
  (LAnd, Logic LOr q r, p) | stable p, r == notE p -> logicE LAnd q p
                           | stable p, q == notE p -> logicE LAnd r p
  -- what is said of two floats says that neither is a NaN
  (LAnd, p, q) | numbers p q -> q
               | numbers q p -> p
  (LOr, p, Not q) | numbers (notE p) q -> Not q
  (LOr, Not p, q) | numbers (notE q) p -> Not p
  -- x < y || x == y  is  x <= y; x >= y && x != y  is  x > y
  (LOr, Rel ULt x y, Rel Eq x' y') | eqE x x', eqE y y' -> sameW x x' (\x2 -> sameW y y' (\y2 -> Rel ULe x2 y2) (Logic op a b)) (Logic op a b)
  (LAnd, Rel UGe x y, Rel Ne x' y') | eqE x x', eqE y y' -> sameW x x' (\x2 -> sameW y y' (\y2 -> Rel UGt x2 y2) (Logic op a b)) (Logic op a b)
  _ -> Logic op a b

-- | Whether the first says only that operands of the second, a comparison
-- of floats, are no NaNs (x == x).
numbers :: Expr 'W1 -> Expr 'W1 -> Bool
numbers p q = case q of
  Rel (FpIs _) u v | stable u, stable v -> only (\x -> eqE x u || eqE x v) p
  _ -> False
  where
    only :: (forall w. Expr w -> Bool) -> Expr 'W1 -> Bool
    only operand e = case e of
      Rel (FpIs FEq) x x' -> eqE x x' && operand x
      Logic LAnd a b -> only operand a && only operand b
      _ -> False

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
  Logic LAnd x y | isRel x, isRel y -> logicE LOr (notE x) (notE y)
  Logic LOr x y | isRel x, isRel y -> logicE LAnd (notE x) (notE y)
  _ -> Not a
  where
    isRel :: Expr 'W1 -> Bool
    isRel e = case e of
      Rel {} -> True
      Not (Rel {}) -> True
      Logic _ x y -> any float [x, y] && isRel x && isRel y
      _ -> False
    float :: Expr 'W1 -> Bool
    float e = case e of
      Rel (FpIs _) _ _ -> True
      Not x -> float x
      Logic _ x y -> float x && float y
      _ -> False

opposite :: [(RelOp, RelOp)]
opposite =
  [ (Eq, Ne), (Ne, Eq), (Lt, Ge), (Ge, Lt), (Gt, Le), (Le, Gt)
  , (ULt, UGe), (UGe, ULt), (UGt, ULe), (ULe, UGt) ]

sel :: Expr 'W1 -> Expr w -> Expr w -> Expr w
sel c a b = case c of
  Const 0 -> b
  Const _ -> a
  _ | a == b -> a
    -- a bit that is the condition, or its opposite
    | Just Refl <- testEquality (widthOf a) SW1, Const 1 <- a, Const 0 <- b -> c
    | Just Refl <- testEquality (widthOf a) SW1, Const 0 <- a, Const 1 <- b -> notE c
    | otherwise -> Sel c a b
