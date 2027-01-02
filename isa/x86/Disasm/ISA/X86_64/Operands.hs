-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds, GADTs, RankNTypes, ScopedTypeVariables, TypeApplications #-}
-- | The x86-64 registers, and reading and writing an instruction's
-- operands: what the integer and the SSE part of the lifter share.
module Disasm.ISA.X86_64.Operands
  ( -- * Registers
    r64, rax, rcx, rdx, rsp, rbp, rsi, rdi
  , tmp, tmp2, res, swIdx
  , ccE, ccB, ccBE, ccS, ccL, ccLE, ccO, ccP, flagRegs
  , xmmLow, xmmHigh, xmmSingles, single, double, sseTemps
    -- * Values
  , sized, k_, n8, lo, lo8, asW, ones, full
    -- * Operands
  , sizeOf, addrOf, offsetOf, baseReg, rd, wr, wrv, opRegs
  , unkF, isZero
  ) where

import           Disasm.IR.Typed
  ( BinOp(Add, And, Mul, Or, Sub)
  , Expr(Bin, MemE, RegE, Rel, Shift, Unk)
  , KnownW
  , Reads(ReadsAny)
  , Reg(Reg)
  , RelOp(Eq)
  , ShOp(Shl, Shr)
  , SomeReg(SomeReg)
  , SomeW(SomeW)
  , Stmt(Set, Store, Todo)
  , SW(SW16, SW32, SW64, SW8)
  , W(W1, W32, W64, W8)
  , cnst
  , reg
  , resize
  , someW
  , widen64
  , withKnown
  )
import           Disasm.ISA.X86_64.Decode
  ( Base(FS, GS)
  , MemX(mBase, mDisp, mIdx, mRip, mSeg, mSize)
  , Op(I, M, One, R, RH, V)
  , Seg(Based, Flat)
  , regName
  )

-- ---------------------------------------------------------------------------
-- registers

r64 :: Int -> Reg 'W64
r64 n = Reg (regName 64 n) SW64

rax, rcx, rdx, rsp, rbp, rsi, rdi, tmp, tmp2, res, swIdx :: Reg 'W64
rax = r64 0
rcx = r64 1
rdx = r64 2
rsp = r64 4
rbp = r64 5
rsi = r64 6
rdi = r64 7
tmp = reg "tmp"
tmp2 = reg "tmp2"
-- | the value a read-modify-write instruction stores to memory (see 'wrv')
res = reg "res"
swIdx = reg "sw.idx"

ccE, ccB, ccBE, ccS, ccL, ccLE, ccO, ccP :: Reg 'W1
ccE = reg "cc.e"
ccB = reg "cc.b"
ccBE = reg "cc.be"
ccS = reg "cc.s"
ccL = reg "cc.l"
ccLE = reg "cc.le"
ccO = reg "cc.o"
ccP = reg "cc.p"

flagRegs :: [Reg 'W1]
flagRegs = [ccE, ccB, ccBE, ccS, ccL, ccLE, ccO, ccP]

-- | The xmm registers: 128 bits in two halves, the low one named as the
-- double in it, the high one only used by what fills whole registers; and
-- each half in two parts, so that a single is a register of its own.
xmmLow, xmmHigh :: Int -> Reg 'W64
xmmLow n = reg ("xmm" ++ show n ++ "d")
xmmHigh n = reg ("xmm" ++ show n ++ "h")

-- | The four singles, the lowest first.
xmmSingles :: Int -> [Reg 'W32]
xmmSingles n = [ reg ("xmm" ++ show n ++ e) | e <- ["", "s1", "s2", "s3"] ]

-- | What a shuffle or a comparison reads, before it writes: singles, or
-- doubles made of them.
single :: Int -> Reg 'W32
single i = reg ("single" ++ show i)

double :: Int -> Reg 'W64
double i = reg ("double" ++ show i)

sseTemps :: [SomeReg]
sseTemps = map (SomeReg . single) [0 .. 7] ++ map (SomeReg . double) [0 .. 3]

-- ---------------------------------------------------------------------------
-- widths and values

-- | Run a lifting at the width of an operand size.
sized :: Int -> (forall w. KnownW w => SW w -> [Stmt]) -> [Stmt]
sized n k = case someW n of
  Just (SomeW w) | n >= 8 -> withKnown w (k w)
  _ -> [Todo ("operand size " ++ show n) ReadsAny]

-- | A constant of the width given by the context.
k_ :: KnownW w => Integer -> Expr w
k_ = cnst

-- | A shift count.
n8 :: Integer -> Expr 'W8
n8 = cnst

lo :: SW v -> Expr w -> Expr v
lo = resize

lo8 :: Expr w -> Expr 'W8
lo8 = resize SW8

-- | Fix an expression's width to that of a singleton (for loads and
-- extensions, whose width only the context says).
asW :: Expr w -> SW w -> Expr w
asW e _ = e

ones :: Int -> Integer
ones s = 2 ^ s - 1

full :: Integer
full = ones 64

sizeOf :: Op -> Int
sizeOf o = case o of
  R _ s -> s
  RH _  -> 8
  M m   -> mSize m
  I _ s -> s
  V _   -> 128
  _     -> 64

-- | Where an access through the operand goes: the segment's base and the
-- offset in it.
addrOf :: MemX -> Expr 'W64
addrOf m = case mSeg m of
  Flat _  -> offsetOf m
  Based b -> Bin Add (RegE (baseReg b)) (offsetOf m)

-- | The base of fs or gs, which no instruction lifted here changes.
baseReg :: Base -> Reg 'W64
baseReg b = case b of
  FS -> Reg "fs_base" SW64
  GS -> Reg "gs_base" SW64

-- | The offset alone: what lea computes, whatever the segment.
offsetOf :: MemX -> Expr 'W64
offsetOf m = case mRip m of
  Just a -> cnst (toInteger a)
  Nothing -> case parts of
    [] -> cnst (maybe 0 id (mDisp m))
    (p : ps) ->
      let base = foldl (Bin Add) p ps
      in case mDisp m of
           Just k | k > 0 -> Bin Add base (cnst k)
                  | k < 0 -> Bin Sub base (cnst (negate k))
           _ -> base
  where
    parts = [ RegE (r64 b) | Just b <- [mBase m] ]
            ++ [ if sc == 1 then RegE (r64 i) else Bin Mul (RegE (r64 i)) (cnst (toInteger sc)) | Just (i, sc) <- [mIdx m] ]

-- | Read an operand at width w.
rd :: SW w -> Op -> Expr w
rd w o = withKnown w $ case o of
  R n _ -> lo w (RegE (r64 n))
  RH n  -> lo w (lo8 (Shift Shr (RegE (r64 n)) (n8 8)))
  M m   -> MemE (addrOf m)
  I v s -> cnst (v `mod` 2 ^ s)
  One   -> cnst 1
  _     -> Unk "operand?"

-- | Write an operand: a 32-bit register write zero-extends, 8/16-bit ones
-- merge into the register.
wr :: Op -> Expr w -> [Stmt]
wr o e = case o of
  R n 64 -> [Set (r64 n) (lo SW64 e)]
  R n 32 -> [Set (r64 n) (widen64 (lo SW32 e))]
  R n 16 -> merge (r64 n) 0 (widen64 (lo SW16 e)) 16
  R n _  -> merge (r64 n) 0 (widen64 (lo8 e)) 8
  RH n   -> merge (r64 n) 8 (widen64 (lo8 e)) 8
  M m    -> [Store (addrOf m) e]
  _      -> [Todo "write?" ReadsAny]
  where
    merge r sh v s = [Set r (Bin Or (Bin And (RegE r) (cnst (full - ones s * 2 ^ sh)))
                                    (if sh == 0 then v else Shift Shl v (n8 sh)))]

-- | Write an operand, and give back the value written, for what the
-- instruction computes from its result (the flags). The CPU computes the
-- flags from the value it stores: it never reads the destination again.
-- So a memory destination gets its value through @res@, and reading the
-- destination after the write (which for memory is a second read: for a
-- device register, another access, and one dead-code removal must keep)
-- is never needed. ("Disasm.Core" would repair such a read for any ISA;
-- here it is not written in the first place.)
wrv :: SW w -> Op -> Expr w -> ([Stmt], Expr w)
wrv w o e = case o of
  M m -> ([Set res (widen64 e), Store (addrOf m) (lo w (RegE res))], lo w (RegE res))
  _   -> (wr o e, rd w o)

-- | Registers an operand reads (a memory operand: its address registers).
opRegs :: Op -> [SomeReg]
opRegs o = case o of
  R n _ -> [SomeReg (r64 n)]
  RH n  -> [SomeReg (r64 n)]
  V n   -> [SomeReg (xmmLow n), SomeReg (xmmHigh n)]
  M m   -> [ SomeReg (baseReg b) | Based b <- [mSeg m] ] ++ [ SomeReg (r64 b) | Just b <- [mBase m] ] ++ [ SomeReg (r64 i) | Just (i, _) <- [mIdx m] ]
  _     -> []

-- ---------------------------------------------------------------------------
-- flags

unkF :: [Reg 'W1] -> [Stmt]
unkF fs = [ Set f (Unk "flags?") | f <- fs ]

isZero :: KnownW w => Expr w -> Expr 'W1
isZero r = Rel Eq r (k_ 0)
