-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds, GADTs, RankNTypes #-}
-- | Lowering the typed IR ("Disasm.IR.Typed") to the 64-bit-pattern IR
-- ("Disasm.IR"), in which every value is a 64-bit pattern and a register
-- write keeps the register's low bits.
--
-- Two modes, so a mask appears only where the context reads high bits:
--
--  * 'exact': the pattern equals the value (it lies in [0, 2^w)). Needed
--    by comparisons, division, right shifts, conditions.
--  * 'low' n (n <= w): only the low n bits of the pattern are right. Enough
--    for a register write or a store of n bits, and for the operands of
--    +, -, *, &, |, ^, << and negation, whose low bits depend only on their
--    operands' low bits.
--
-- Property: for every typed expression e, legacy evaluation of
-- @exact e@ equals 'Disasm.IR.Typed.Eval.evalT' e, and of @low n e@ agrees
-- in the low n bits (test suite, "lowering").
module Disasm.IR.Lower
  ( exact
  , low
  , lowerStmt
  ) where

import qualified Disasm.IR as L
import           Disasm.IR.Typed
  ( Arg(Arg)
  , BinOp(Add, And, Fp, Mul, Or, SDiv, SMod, SMulHi, Sub, UDiv, UMod, UMulHi, Xor)
  , Expr(Bin, Const, Logic, MemE, Not, RegE, Rel, Sel, SExt, Shift, Trunc, Un, Unk, ZExt)
  , KnownW
  , LogOp(LAnd, LOr)
  , Reads(ReadsAny, ReadsRegs)
  , Reg(regName, regW)
  , RelOp(Eq, FpIs, Ge, Gt, Le, Lt, Ne, UGe, UGt, ULe, ULt)
  , Res(Res)
  , ShOp(Sar, Shl, Shr)
  , SomeReg(SomeReg)
  , Stmt(Call, Comment, Goto, IfGoto, Intrinsic, Ret, Set, Store, Switch, Todo)
  , UnOp(Clz, Ctz, FpTo, Inv, Neg, Popcnt, Sat32)
  , bitsW
  , convKeeps
  , regsOf
  , someName
  , widthOf
  , withKnown
  )

-- | The value itself.
exact :: Expr w -> L.Expr
exact e = case e of
  Const k -> L.Const k
  RegE r -> L.RegE (regName r)
  MemE a -> masked (L.MemE (addrL a) (memBits w))
  -- a constant that is a small negative number reads as a subtraction
  -- (see 'smallNeg')
  Bin Add a (Const k) | negK k -> exact (Bin Sub a (Const (2 ^ w - k) `asWidthOf` a))
  Bin Sub a (Const k) | negK k -> exact (Bin Add a (Const (2 ^ w - k) `asWidthOf` a))
  Bin op a b -> case op of
    And -> L.Bin L.And (exact a) (exact b)
    Or -> L.Bin L.Or (exact a) (exact b)
    Xor -> L.Bin L.Xor (exact a) (exact b)
    Add -> masked (L.Bin L.Add (low w a) (low w b))
    Sub -> masked (L.Bin L.Sub (low w a) (low w b))
    Mul -> masked (L.Bin L.Mul (low w a) (low w b))
    UDiv -> L.Bin L.UDiv (exact a) (exact b)
    UMod -> L.Bin L.UMod (exact a) (exact b)
    SDiv -> sdiv L.SDiv L.SDiv64 a b
    SMod -> sdiv L.SMod L.SMod64 a b
    UMulHi
      | w == 64 -> L.Bin L.UMulHi64 (exact a) (exact b)
      | otherwise -> L.Bin L.Shr (L.Bin L.Mul (exact a) (exact b)) (L.Const (toInteger w))
    SMulHi
      | w == 64 -> L.Bin L.SMulHi64 (exact a) (exact b)
      | otherwise -> masked (L.Bin L.Sar64 (L.Bin L.Mul (sx w a) (sx w b)) (L.Const (toInteger w)))
    Fp o | w `elem` [32, 64] -> L.Bin (L.Fp w o) (exact a) (exact b)
         | otherwise -> L.Unk "float"
  Shift op a c -> case op of
    Shl -> masked (L.Bin L.Shl (low w a) (exact c))
    Shr -> L.Bin L.Shr (exact a) (exact c)
    Sar -> case w of
      64 -> L.Bin L.Sar64 (exact a) (exact c)
      32 -> masked (L.Bin L.Sar32 (low 32 a) (exact c))
      16 -> masked (L.Bin L.Sar16 (low 16 a) (exact c))
      1 -> exact a
      _ -> masked (L.Bin L.Sar32 (sx w a) (exact c))
  Rel op a b ->
    let n = bitsW (widthOf a)
        signedOp o = L.Bin o (sx n a) (sx n b)
    in case op of
      Eq -> L.Bin L.Eq (exact a) (exact b)
      Ne -> L.Bin L.Ne (exact a) (exact b)
      ULt -> L.Bin L.ULt (exact a) (exact b)
      UGt -> L.Bin L.UGt (exact a) (exact b)
      ULe -> L.Bin L.ULe (exact a) (exact b)
      UGe -> L.Bin L.UGe (exact a) (exact b)
      Lt -> signedOp L.Lt
      Gt -> signedOp L.Gt
      Le -> signedOp L.Le
      Ge -> signedOp L.Ge
      FpIs o | n `elem` [32, 64] -> L.Bin (L.FpIs n o) (exact a) (exact b)
             | otherwise -> L.Unk "float"
  Logic LAnd a b -> L.Bin L.LAnd (exact a) (exact b)
  Logic LOr a b -> L.Bin L.LOr (exact a) (exact b)
  Not a -> L.Un L.Not (exact a)
  Un op a -> case op of
    Neg -> masked (L.Un L.Neg (low w a))
    Inv | w == 64 -> L.Un L.Inv (exact a)
        | otherwise -> L.Bin L.Xor (exact a) (L.Const (ones w))
    Popcnt -> L.Un L.Popcnt (exact a)
    Sat32 | w == 64 -> L.Un L.Sat32 (exact a)
          | otherwise -> exact a
    FpTo o | w == 64 -> L.Un (L.FpTo o) (exact a)
           | otherwise -> L.Unk "float"
    Ctz | w == 64 -> L.Un L.Ctz64 (exact a)
        | otherwise -> L.Sel (L.Bin L.Eq (exact a) (L.Const 0)) (L.Const (toInteger w)) (L.Un L.Ctz64 (exact a))
    Clz | w == 64 -> L.Un L.Clz64 (exact a)
        | otherwise -> L.Bin L.Sub (L.Un L.Clz64 (exact a)) (L.Const (toInteger (64 - w)))
  ZExt a -> exact a
  SExt a -> masked (sx (bitsW (widthOf a)) a)
  Trunc a -> masked (low w a)
  Sel c a b -> L.Sel (exact c) (exact a) (exact b)
  Unk s -> L.Unk s
  where
    w = bitsW (widthOf e)
    negK = smallNeg w
    masked x
      | w >= 64 = x
      | otherwise = case x of
          L.Const k -> L.Const (k `mod` (2 ^ w))
          L.MemE _ n | n <= w -> x
          _ -> L.Bin L.And x (L.Const (ones w))
    sdiv o32 o64 a b = case w of
      64 -> L.Bin o64 (exact a) (exact b)
      32 -> masked (L.Bin o32 (low 32 a) (low 32 b))
      _ -> masked (L.Bin o32 (sx w a) (sx w b))

-- | A w-bit constant that reads best as a small negative number: -k with
-- 0 < k <= 2^(w/2), so @sp + 0xfffffff8@ prints as @sp - 8@, while an
-- address such as 0xe000e100 stays a constant. (Strictly above 2^(w-1),
-- so the rewrite never loops: 2^(w-1) itself is its own negation.)
smallNeg :: Int -> Integer -> Bool
smallNeg w k = w > 1 && k > 2 ^ (w - 1) && 2 ^ w - k <= 2 ^ (w `div` 2)

-- | Only the low n bits are right (n at most the width).
low :: Int -> Expr w -> L.Expr
low n e = case e of
  Bin Add a (Const k) | negK' k -> low n (Bin Sub a (Const (2 ^ w - k) `asWidthOf` a))
  Bin Sub a (Const k) | negK' k -> low n (Bin Add a (Const (2 ^ w - k) `asWidthOf` a))
  Bin op a b | op `elem` [Add, Sub, Mul, And, Or, Xor] ->
    L.Bin (binL op) (low n a) (low n b)
  Shift Shl a c -> L.Bin L.Shl (low n a) (exact c)
  Un Neg a -> L.Un L.Neg (low n a)
  Un Inv a -> L.Un L.Inv (low n a)
  Trunc a -> low n a
  ZExt a | n <= bitsW (widthOf a) -> low n a
         | otherwise -> exact a
  SExt a | n <= bitsW (widthOf a) -> low n a
         | otherwise -> sx (bitsW (widthOf a)) a
  Sel c a b -> L.Sel (exact c) (low n a) (low n b)
  -- the final mask of an exact lowering only clears bits above w >= n
  _ -> case exact e of
         L.Bin L.And x (L.Const m) | m == ones w -> x
         x -> x
  where
    w = bitsW (widthOf e)
    negK' = smallNeg w
    binL op = case op of
      Add -> L.Add
      Sub -> L.Sub
      Mul -> L.Mul
      And -> L.And
      Or -> L.Or
      _ -> L.Xor

-- | The value read as signed n bits, as a sign-extended 64-bit pattern.
sx :: Int -> Expr w -> L.Expr
sx n a = case n of
  64 -> exact a
  _ | Const k <- a -> L.Const (L.sext n k)
  32 -> L.Un L.SExt32 (low 32 a)
  16 -> L.Un L.SExt16 (low 16 a)
  8 -> L.Un L.SExt8 (low 8 a)
  _ -> L.Un L.Neg (exact a)          -- 1 bit: 0 or -1

-- | An address. The 64-bit-pattern IR's model is that only the low
-- 'Disasm.IR.rmAddrBits' bits of an address matter (memory is indexed by
-- the address modulo 2^bits), so an address of w bits is lowered with
-- 'low' w: no mask, and the frame pass still sees @sp + k@. (The lowering
-- property checks this with a memory that depends only on the low 16 bits
-- of the address, the narrowest address width.)
addrL :: Expr w -> L.Expr
addrL a = let n = bitsW (widthOf a) in if n < 16 then exact a else low n a

-- | A constant at the width of an expression.
asWidthOf :: (KnownW v => Expr v) -> Expr v -> Expr v
asWidthOf k e = withKnown (widthOf e) k

ones :: Int -> Integer
ones n = 2 ^ n - 1

-- | Loads narrower than a byte read a byte (a 1-bit value in memory is a
-- flag byte).
memBits :: Int -> Int
memBits n = max 8 n

-- | One statement. A register write keeps the register's width, which is
-- the value's ('Set' :: Reg w -> Expr w); a store keeps at least a byte.
-- Storage truncates only to 8, 16, 32 or 64 bits (a C variable, a memory
-- access): a value of such a width is lowered with 'low', any other (a
-- 1-bit flag, held in a byte) with 'exact'.
lowerStmt :: Stmt -> L.Stmt
lowerStmt s = case s of
  Set r e -> L.Set (regName r) (toReg e)
  Store a e -> let n = bitsW (widthOf e) in L.Store (addrL a) (memBits n) (into (memBits n) e)
  Ret -> L.Ret
  Call t c args rs -> L.Call (exact t) (map someName (convKeeps c))
                              [ (regName r, toReg e) | Arg r e <- args ]
                              [ (regName r, regName v) | Res r v <- rs ]
  Goto a -> L.Goto a
  IfGoto c a -> L.IfGoto (exact c) a
  Switch e ts -> L.Switch (exact e) ts
  Intrinsic t -> L.Intrinsic t
  Comment t -> L.Comment t
  Todo t (ReadsRegs rs) -> L.Todo t (L.ReadsRegs (map someName rs))
  Todo t ReadsAny -> L.Todo t L.ReadsAny
  where
    into :: Int -> Expr w -> L.Expr
    into n e = let w = bitsW (widthOf e) in if n == w then low w e else exact e
    -- The passes copy a register's value to where it is read and take it
    -- as the register's whole value. A narrowing (`Trunc`) lowers to its
    -- operand, so a write whose value is then a wider register, a wider
    -- load or a constant out of range keeps its mask. (Arithmetic is left
    -- as the legacy passes have always taken it: the printer computes it
    -- at the variable's width.) A store's width truncates by itself.
    toReg :: Expr w -> L.Expr
    toReg e
      | n `notElem` [8, 16, 32, 64] = exact e
      | n >= 64 || fits x = x
      | otherwise = L.Bin L.And x (L.Const (2 ^ n - 1))
      where
        n = bitsW (widthOf e)
        x = low n e
        -- the registers the value reads, at their own widths
        widths = [ (regName q, bitsW (regW q)) | SomeReg q <- regsOf e ]
        fits y = case y of
          L.Const k -> k >= 0 && k < 2 ^ n
          L.RegE q -> maybe False (<= n) (lookup q widths)
          L.MemE _ m -> m <= n
          _ -> True
