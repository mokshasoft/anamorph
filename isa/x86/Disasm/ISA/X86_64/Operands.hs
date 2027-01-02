-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds, GADTs, RankNTypes, ScopedTypeVariables, TypeApplications #-}
-- | The x86 registers, and reading and writing an instruction's operands:
-- what the integer and the SSE part of the lifter share. What depends on
-- the mode takes it ('Arch'): the general registers and addresses have its
-- width.
module Disasm.ISA.X86_64.Operands
  ( -- * Registers
    gp, swIdx, baseReg
  , tmp, tmp2, res
  , ccE, ccB, ccBE, ccS, ccL, ccLE, ccO, ccP, flagRegs
  , xmmLow, xmmHigh, xmmSingles, single, double, sseTemps
    -- * Values
  , sized, k_, n8, lo, lo8, asW, ones
    -- * Operands
  , sizeOf, addrOf, offsetOf, rd, wr, wrv, opRegs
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
  , SW(SW16, SW32, SW8)
  , W(W1, W32, W64, W8)
  , bitsW
  , cnst
  , reg
  , resize
  , someW
  , widen64
  , withKnown
  )
import           Disasm.ISA.X86_64.Decode
  ( Base(FS, GS)
  , MemX(MemX, mBase, mIdx, mSeg, mSize)
  , Op(I, M, One, R, RH, V)
  , Seg(Based, Flat)
  , regName
  )
import           Disasm.ISA.X86_64.Mode (Arch(arW))

-- ---------------------------------------------------------------------------
-- registers

-- | A general register, whole, by its number: rax or eax is 0, then rcx,
-- rdx, rbx, rsp, rbp, rsi, rdi.
gp :: Arch n -> Int -> Reg n
gp ar n = Reg (regName (bitsW (arW ar)) n) (arW ar)

-- | The index of a jump table, kept where its register is overwritten.
swIdx :: Arch n -> Reg n
swIdx ar = Reg "sw.idx" (arW ar)

-- | 64 bits in every mode: a product or a dividend of two registers of 32.
tmp, tmp2, res :: Reg 'W64
tmp = reg "tmp"
tmp2 = reg "tmp2"
-- | the value a read-modify-write instruction stores to memory (see 'wrv')
res = reg "res"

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
addrOf :: Arch n -> MemX -> Expr n
addrOf ar m = case mSeg m of
  Flat _  -> offsetOf ar m
  Based b -> Bin Add (RegE (baseReg ar b)) (offsetOf ar m)

-- | The base of fs or gs, which no instruction lifted here changes.
baseReg :: Arch n -> Base -> Reg n
baseReg ar b = case b of
  FS -> Reg "fs_base" (arW ar)
  GS -> Reg "gs_base" (arW ar)

-- | The offset alone: what lea computes, whatever the segment.
offsetOf :: Arch n -> MemX -> Expr n
offsetOf ar (MemX _ base idx dsp rip _ wide) = case someW wide of
  Just (SomeW w) -> withKnown w (resize (arW ar) (offsetAt w))
  Nothing -> withKnown (arW ar) (Unk ("address of " ++ show wide ++ " bits"))
  where
    -- (the sum wraps at the address's own width)
    offsetAt :: KnownW w => SW w -> Expr w
    offsetAt w = case rip of
      Just a -> cnst (toInteger a)
      Nothing -> case [ part b 1 | Just b <- [base] ] ++ [ part i sc | Just (i, sc) <- [idx] ] of
        [] -> cnst (maybe 0 id dsp)
        p : ps ->
          let s = foldl (Bin Add) p ps
          in case dsp of
               Just k | k > 0 -> Bin Add s (cnst k)
                      | k < 0 -> Bin Sub s (cnst (negate k))
               _ -> s
      where
        part n sc = let r = lo w (RegE (gp ar n)) in if sc == 1 then r else Bin Mul r (cnst (toInteger sc))

-- | Read an operand at width w.
rd :: Arch n -> SW w -> Op -> Expr w
rd ar w o = withKnown w $ case o of
  R n _ -> lo w (RegE (gp ar n))
  RH n  -> lo w (lo8 (Shift Shr (RegE (gp ar n)) (n8 8)))
  M m   -> MemE (addrOf ar m)
  I v s -> cnst (v `mod` 2 ^ s)
  One   -> cnst 1
  _     -> Unk "operand?"

-- | Write an operand: a whole register; 32 bits of a wider one, which
-- clears the others; 8 or 16 bits, which merge into it.
wr :: Arch n -> Op -> Expr w -> [Stmt]
wr ar o e = case o of
  R n s | s == bitsW (arW ar) -> [Set (gp ar n) (lo (arW ar) e)]
  R n 32 -> [Set (gp ar n) (lo (arW ar) (lo SW32 e))]
  R n 16 -> merge n 0 (lo (arW ar) (lo SW16 e)) 16
  R n _  -> merge n 0 (lo (arW ar) (lo8 e)) 8
  RH n   -> merge n 8 (lo (arW ar) (lo8 e)) 8
  M m    -> [Store (addrOf ar m) e]
  _      -> [Todo "write?" ReadsAny]
  where
    merge n sh v s = withKnown (arW ar)
      [Set (gp ar n) (Bin Or (Bin And (RegE (gp ar n)) (cnst (ones (bitsW (arW ar)) - ones s * 2 ^ sh)))
                             (if sh == 0 then v else Shift Shl v (n8 sh)))]

-- | Write an operand, and give back the value written, for what the
-- instruction computes from its result (the flags). The CPU computes the
-- flags from the value it stores: it never reads the destination again.
-- So a memory destination gets its value through @res@, and reading the
-- destination after the write (which for memory is a second read: for a
-- device register, another access, and one dead-code removal must keep)
-- is never needed. ("Disasm.Core" would repair such a read for any ISA;
-- here it is not written in the first place.)
wrv :: Arch n -> SW w -> Op -> Expr w -> ([Stmt], Expr w)
wrv ar w o e = case o of
  M m -> ([Set res (widen64 e), Store (addrOf ar m) (lo w (RegE res))], lo w (RegE res))
  _   -> (wr ar o e, rd ar w o)

-- | Registers an operand reads (a memory operand: its address registers).
opRegs :: Arch n -> Op -> [SomeReg]
opRegs ar o = case o of
  R n _ -> [whole n]
  RH n  -> [whole n]
  V n   -> [SomeReg (xmmLow n), SomeReg (xmmHigh n)]
  M m   -> [ SomeReg (baseReg ar b) | Based b <- [mSeg m] ] ++ [ whole b | Just b <- [mBase m] ] ++ [ whole i | Just (i, _) <- [mIdx m] ]
  _     -> []
  where whole n = SomeReg (gp ar n)

-- ---------------------------------------------------------------------------
-- flags

unkF :: [Reg 'W1] -> [Stmt]
unkF fs = [ Set f (Unk "flags?") | f <- fs ]

isZero :: KnownW w => Expr w -> Expr 'W1
isZero r = Rel Eq r (k_ 0)
