-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds, GADTs, RankNTypes, ScopedTypeVariables, TypeApplications #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
-- | x86-64 semantics for the decompiler: lift a decoded instruction into
-- the width-typed IR ("Disasm.IR.Typed"), plus the register model (System V
-- AMD64 calling convention).
--
-- Registers are the sixteen 64-bit names; an access to a narrower part is
-- a truncation, a 32-bit write zero-extends and an 8/16-bit write merges,
-- so every statement is exact. An instruction is lifted at its operand
-- size: 'sized' turns the decoder's size into a width type once, and the
-- instruction's arithmetic is then checked at that width.
--
-- Flags are 1-bit virtual registers holding the conditions themselves,
-- written by each flag-setting instruction from its operands or result:
--   cc.e (ZF), cc.b (CF), cc.be (CF|ZF), cc.s (SF),
--   cc.l (SF!=OF), cc.le (ZF | SF!=OF), cc.o (OF), cc.p (PF).
-- The other conditions are their negations. A flag an instruction leaves
-- undefined is a "?" value: a branch on it prints as an unknown instead of
-- a guess.
module Disasm.ISA.X86_64.Sem
  ( semantics
  , liftInsn
  , liftT
  , regModel
  ) where

import           Data.Bits ((.&.))
import           Data.List (isPrefixOf)
import           Data.Word (Word64)
import           Disasm.Core
  ( Instruction(insnAddr, insnMnemonic, insnOps, insnRaw)
  , Operand(Field)
  , Semantics
  , mkSemantics
  , semLift
  )
import           Disasm.IR
  ( MemSym(MemVar)
  , RegModel
        ( RegModel, rmAddrBits, rmArgRegs, rmArgsPositional, rmCallerSave, rmCallPush, rmCodeBits,
          rmCodePtr, rmIO, rmLinkReg, rmMemSym, rmModes, rmModesAtCalls, rmPtrSym, rmRareArgs,
          rmRegs, rmRetRegs, rmSP, rmStackDown, rmViews, rmVirtual )
  )
import qualified Disasm.IR as L
import           Disasm.IR.Lower (lowerStmt)
import           Disasm.IR.Typed
  ( BinOp(Add, And, Mul, Or, SDiv, SMod, SMulHi, Sub, UDiv, UMod, UMulHi, Xor)
  , Expr(Bin, Logic, MemE, Not, RegE, Rel, Sel, SExt, Shift, Un, Unk, ZExt)
  , KnownW
  , LogOp(LOr)
  , Reads(ReadsAny, ReadsRegs)
  , Reg(Reg, regName)
  , RelOp(Eq, Le, Lt, Ne, UGt, ULe, ULt)
  , ShOp(Sar, Shl, Shr)
  , SomeReg(SomeReg)
  , SomeReg(SomeReg)
  , SomeW(SomeW)
  , Stmt(Call, Goto, IfGoto, Intrinsic, Ret, Set, Store, Switch, Todo)
  , SW(SW16, SW32, SW64, SW8)
  , UnOp(Clz, Ctz, Inv, Neg, Popcnt)
  , W(W1, W64, W8)
  , bit0
  , bitsW
  , cnst
  , reg
  , regFile
  , resize
  , someW
  , sresize
  , std
  , widen64
  , widthOf
  , withKnown
  )
import           Disasm.ISA.X86_64.Decode
  ( D(dLen, dMn, dOps, dPfx)
  , MemX(mBase, mDisp, mIdx, mRip, mSize)
  , Op(I, M, One, R, RH, S, T)
  , condName
  , decode
  , formatD
  )
import qualified Disasm.ISA.X86_64.Decode as X
  ( Mn
        ( Adc, Add, And, Bsf, Bsr, Bswap, Bt, Btc, Btr, Bts, Call, Cbw, Cdq, Cdqe, Clc, Cld,
          Cmovcc, Cmp, Cpuid, Cqo, Cwd, Cwde, Dec, Div, Endbr32, Endbr64, Hlt, Idiv, Imul, Inc,
          Int3, Jcc, Jmp, Lea, Leave, Lzcnt, Mov, Movabs, Movs, Movsx, Movsxd, Movzx, Mul, Neg,
          Nop, Not, Or, Pause, Pop, Popcnt, Push, Rcl, Rcr, Ret, Rol, Ror, Sal, Sar, Sbb, Setcc,
          Shl, Shld, Shr, Shrd, Stc, Std, Stos, Sub, Syscall, Test, Tzcnt, Ud2, Xchg, Xor )
  , regName
  )
import           Numeric (showHex)

semantics :: Semantics
semantics = mkSemantics liftT regModel

-- ---------------------------------------------------------------------------
-- registers

r64 :: Int -> Reg 'W64
r64 n = Reg (X.regName 64 n) SW64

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

-- | System V: arguments rdi, rsi, rdx, rcx, r8, r9; result rax(:rdx);
-- rbx, rbp, r12-r15 and rsp are callee-saved.
regModel :: RegModel
regModel = RegModel
  { rmViews      = []
  , rmVirtual    = \r -> "cc." `isPrefixOf` r || "sw." `isPrefixOf` r
  , rmModes      = []
  , rmModesAtCalls = []
  , rmArgRegs    = ["rdi", "rsi", "rdx", "rcx", "r8", "r9"]
  , rmRareArgs   = []
  , rmCallerSave = ["rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "tmp", "tmp2", "res"] ++ map regName flagRegs
  , rmRetRegs    = ["rax", "rdx"]
  , rmArgsPositional = True
  , rmRegs       = regFile ([ SomeReg (r64 n) | n <- [0 .. 15] ] ++ map SomeReg [tmp, tmp2, res, swIdx]
                            ++ map SomeReg flagRegs)
  , rmSP         = Just "rsp"
  , rmStackDown  = True
  , rmLinkReg    = Nothing
  , rmIO         = const False
  , rmCodeBits   = 0
  , rmCodePtr    = const Nothing
  , rmCallPush   = 8
  , rmMemSym     = \k _ -> if k >= 0x400000 && k < 0x80000000 then Just (MemVar ("g_" ++ showHex k "")) else Nothing
  , rmPtrSym     = const Nothing
  , rmAddrBits   = 64
  }

-- | Lifted and lowered to the 64-bit-pattern IR the passes still use.
liftInsn :: Instruction -> [L.Stmt]
liftInsn = map lowerStmt . semLift semantics

liftT :: Instruction -> [Stmt]
liftT insn = case decode (insnAddr insn) (\i -> fromIntegral <$> nth i (insnRaw insn)) of
  Nothing -> [Todo (insnMnemonic insn) ReadsAny]
  Just d | dMn d `elem` [X.Movs, X.Stos] -> stringOp (insnAddr insn) d
  Just d  -> lift d cases index swidx
  where
    nth i xs = if i < length xs then Just (xs !! i) else Nothing
    cases = [ fromInteger v | Field "case" v <- insnOps insn ] :: [Word64]
    index = case [ v | Field "index" v <- insnOps insn ] of { (v : _) -> Just v; [] -> Nothing }
    swidx = case [ v | Field "swidx" v <- insnOps insn ] of { (v : _) -> Just v; [] -> Nothing }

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
  _     -> 64

addrOf :: MemX -> Expr 'W64
addrOf m = case mRip m of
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

-- ---------------------------------------------------------------------------
-- flags

unkF :: [Reg 'W1] -> [Stmt]
unkF fs = [ Set f (Unk "flags?") | f <- fs ]

isZero :: KnownW w => Expr w -> Expr 'W1
isZero r = Rel Eq r (k_ 0)

-- | The sign bit.
msb :: Expr w -> Expr 'W1
msb r = bit0 (Shift Shr r (n8 (toInteger (bitsW (widthOf r)) - 1)))

-- | PF: the low byte of the result has an even number of set bits.
parity :: Expr w -> Expr 'W1
parity r = Rel Eq (Bin And (Un Popcnt (lo8 r)) (n8 1)) (n8 0)

-- | CMP a, b (and SUB, from the operands before the write).
relF :: KnownW w => Expr w -> Expr w -> [Stmt]
relF a b =
  [ Set ccE  (Rel Eq a b)
  , Set ccB  (Rel ULt a b)
  , Set ccBE (Rel ULe a b)
  , Set ccS  (Rel Lt (Bin Sub a b) (k_ 0))
  , Set ccL  (Rel Lt a b)
  , Set ccLE (Rel Le a b)
  , Set ccO  (msb (Bin And (Bin Xor a b) (Bin Xor a (Bin Sub a b))))
  , Set ccP  (parity (Bin Sub a b)) ]

-- | Logical result r (CF = OF = 0).
logicF :: KnownW w => Expr w -> [Stmt]
logicF r =
  [ Set ccE  (isZero r)
  , Set ccB  (k_ 0)
  , Set ccBE (isZero r)
  , Set ccS  (Rel Lt r (k_ 0))
  , Set ccL  (Rel Lt r (k_ 0))
  , Set ccLE (Rel Le r (k_ 0))
  , Set ccO  (k_ 0)
  , Set ccP  (parity r) ]

-- | Arithmetic result r with carry c (Nothing: CF unchanged) and overflow
-- o (Nothing: OF undefined, and with it the signed conditions).
arithF :: KnownW w => Expr w -> Maybe (Expr 'W1) -> Maybe (Expr 'W1) -> [Stmt]
arithF r mc mo =
  [ Set ccE (isZero r)
  , Set ccS (Rel Lt r (k_ 0))
  , Set ccP (parity r) ]
  ++ (case mc of
        Just c  -> [ Set ccB c, Set ccBE (Logic LOr (isZero r) c) ]
        Nothing -> [ Set ccBE (Logic LOr (isZero r) (RegE ccB)) ])
  ++ (case mo of
        Just o  -> let l = Rel Ne (Rel Lt r (k_ 0)) o in
                   [ Set ccO o, Set ccL l, Set ccLE (Logic LOr (isZero r) l) ]
        Nothing -> unkF [ccO, ccL, ccLE])

cond :: Int -> Expr 'W1
cond c = case c of
  2  -> RegE ccB
  3  -> Not (RegE ccB)
  4  -> RegE ccE
  5  -> Not (RegE ccE)
  6  -> RegE ccBE
  7  -> Not (RegE ccBE)
  8  -> RegE ccS
  9  -> Not (RegE ccS)
  12 -> RegE ccL
  13 -> Not (RegE ccL)
  14 -> RegE ccLE
  15 -> Not (RegE ccLE)
  0  -> RegE ccO
  1  -> Not (RegE ccO)
  10 -> RegE ccP
  11 -> Not (RegE ccP)
  _  -> Unk ("flags(" ++ condName c ++ ")")

-- ---------------------------------------------------------------------------
-- string operations

-- | movs / stos, one element (the direction flag is clear: the ABI
-- guarantees it at calls and returns, and compilers rely on it). With a
-- rep prefix the instruction re-executes itself until rcx is 0, which
-- is what it lifts to: a loop on its own address. The step after the
-- test lies at a synthetic address inside the instruction (see
-- 'Disasm.Decompile.CFG.liftFunction').
stringOp :: Word64 -> D -> [Stmt]
stringOp a d = case (dMn d, dOps d) of
  (X.Movs, S kw : _) -> loop (sized (kwBits kw) movs)
  (X.Stos, [_, R _ n]) -> loop (sized n stos)
  _ -> [Todo (show (dMn d)) ReadsAny]
  where
    loop step
      | "rep" `elem` dPfx d =
          [ IfGoto (isZero (RegE rcx)) (a + fromIntegral (dLen d)) ]
          ++ step ++ [ Set rcx (Bin Sub (RegE rcx) (k_ 1)), Goto a ]
      | otherwise = step
    adv :: SW w -> Reg 'W64 -> Stmt
    adv w r = Set r (Bin Add (RegE r) (cnst (toInteger (bitsW w `div` 8))))
    movs :: KnownW w => SW w -> [Stmt]
    movs w = [ Set tmp (widen64 (MemE (RegE rsi) `asW` w)), Store (RegE rdi) (lo w (RegE tmp)), adv w rsi, adv w rdi ]
    stos :: KnownW w => SW w -> [Stmt]
    stos w = [ Store (RegE rdi) (lo w (RegE rax)), adv w rdi ]
    kwBits kw = case words kw of
      ("BYTE" : _)  -> 8
      ("WORD" : _)  -> 16
      ("DWORD" : _) -> 32
      _             -> 64

-- ---------------------------------------------------------------------------
-- instructions
--
-- One alternative per mnemonic and no wildcard: a mnemonic the decoder
-- learns is a compile error here until it is lifted or explicitly left
-- as a TODO that says what it reads. Within an alternative, 'shape' is the
-- fallback for operand forms the decoder never produces.

lift :: D -> [Word64] -> Maybe Integer -> Maybe Integer -> [Stmt]
lift d cases index swidx = case dMn d of
  X.Mov -> two (\dst src -> [ Set swIdx (RegE (r64 (fromInteger ix))) | Just ix <- [swidx] ]
                            ++ sized (sizeOf dst) (\w -> wr dst (rd w src)))
  X.Movabs -> two (\dst src -> sized (sizeOf dst) (\w -> wr dst (rd w src)))
  X.Movzx  -> two (\dst src -> sized (sizeOf src) (\ws -> sized (sizeOf dst) (\w -> wr dst (lo w (rd ws src)))))
  X.Movsx  -> two (\dst src -> sized (sizeOf src) (\ws -> sized (sizeOf dst) (\w -> wr dst (sresize w (rd ws src)))))
  X.Movsxd -> two (\dst src -> sized (sizeOf dst) (\w -> wr dst (sresize w (rd SW32 src))))
  X.Lea    -> case ops of { [dst, M m] -> wr dst (addrOf m); _ -> shape }
  X.Cdqe   -> [Set rax (sresize SW64 (lo SW32 (RegE rax)))]
  X.Cwde   -> wr (R 0 32) (sresize SW32 (lo SW16 (RegE rax)))
  X.Cbw    -> wr (R 0 16) (sresize SW16 (lo8 (RegE rax)))
  X.Cdq    -> wr (R 2 32) (Shift Sar (lo SW32 (RegE rax)) (n8 31))
  X.Cqo    -> [Set rdx (Shift Sar (RegE rax) (n8 63))]
  X.Cwd    -> wr (R 2 16) (Shift Sar (lo SW16 (RegE rax)) (n8 15))

  -- arithmetic / logic ----------------------------------------------------
  X.Cmp  -> two (\a b -> sized (sizeOf a) (\w -> relF (rd w a) (rd w b)))
  X.Test -> two (\a b -> sized (sizeOf a) (\w -> logicF (Bin And (rd w a) (rd w b))))
  X.And  -> two (logic And)
  X.Or   -> two (logic Or)
  X.Xor  -> two (\a b -> if a == b && isReg a then sized (sizeOf a) (\w -> wr a (k_ 0 `asW` w) ++ logicF (k_ 0 `asW` w))
                       else logic Xor a b)
  X.Add  -> two (\a b -> sized (sizeOf a) (\w ->
      let (pre, b') = snap w a b
          (ws, r) = wrv w a (Bin Add (rd w a) b')
          carry = if a == b then Unk "flags?" else Rel ULt r b'
          -- OF: both operands' signs differ from the result's
          ovf = if a == b then Nothing
                else Just (msb (Bin And (Bin Xor (Bin Sub r b') r) (Bin Xor b' r)))
      in pre ++ ws ++ arithF r (Just carry) ovf))
  X.Sub  -> two (\a b -> sized (sizeOf a) (\w ->
      -- flags from the operands: the old value is new + b
      let (pre, b') = snap w a b
          (ws, new) = wrv w a (Bin Sub (rd w a) b')
          old = Bin Add new b'
      in if a == b && isReg a then wr a (k_ 0 `asW` w) ++ relF (k_ 0 `asW` w) (k_ 0)
         else pre ++ ws
              ++ [ Set ccE (isZero new), Set ccB (Rel ULt old b')
                 , Set ccBE (Rel ULe old b'), Set ccS (Rel Lt new (k_ 0))
                 , Set ccL (Rel Lt old b'), Set ccLE (Rel Le old b')
                 , Set ccO (msb (Bin And (Bin Xor old b') (Bin Xor old new)))
                 , Set ccP (parity new) ]))
  X.Adc  -> two (\a b -> sized (sizeOf a) (\w ->
      wr a (Bin Add (Bin Add (rd w a) (rd w b)) (lo w (RegE ccB))) ++ unkF flagRegs))
  X.Sbb  -> two (\a b -> sized (sizeOf a) (\w ->
      wr a (Bin Sub (Bin Sub (rd w a) (rd w b)) (lo w (RegE ccB))) ++ unkF flagRegs))
  -- OF: inc reached the most negative value, dec the most positive, neg of
  -- the most negative value is itself
  X.Inc  -> one (\a -> sized (sizeOf a) (\w -> let s = bitsW w in
      let (ws, v) = wrv w a (Bin Add (rd w a) (k_ 1)) in ws ++ arithF v Nothing (Just (Rel Eq v (k_ (2 ^ (s - 1)))))))
  X.Dec  -> one (\a -> sized (sizeOf a) (\w -> let s = bitsW w in
      let (ws, v) = wrv w a (Bin Sub (rd w a) (k_ 1)) in ws ++ arithF v Nothing (Just (Rel Eq v (k_ (2 ^ (s - 1) - 1))))))
  X.Neg  -> one (\a -> sized (sizeOf a) (\w -> let s = bitsW w in
      let (ws, v) = wrv w a (Un Neg (rd w a)) in ws ++ arithF v (Just (Rel Ne v (k_ 0))) (Just (Rel Eq v (k_ (2 ^ (s - 1)))))))
  X.Not  -> one (\a -> sized (sizeOf a) (\w -> wr a (Un Inv (rd w a))))

  -- shifts ----------------------------------------------------------------
  X.Shl -> two (shift X.Shl)
  X.Sal -> two (shift X.Shl)
  X.Shr -> two (shift X.Shr)
  X.Sar -> two (shift X.Sar)
  X.Rol -> two (shift X.Rol)
  X.Ror -> two (shift X.Ror)
  X.Rcl -> two (rotc True)
  X.Rcr -> two (rotc False)
  X.Shld -> case ops of { [a, b, n] -> shd True a b n; _ -> shape }
  X.Shrd -> case ops of { [a, b, n] -> shd False a b n; _ -> shape }

  -- multiply / divide -------------------------------------------------------
  X.Imul -> case ops of
    [a, b]    -> sized (sizeOf a) (\w -> wr a (Bin Mul (rd w a) (rd w b)) ++ unkF flagRegs)
    [a, b, c] -> sized (sizeOf a) (\w -> wr a (Bin Mul (rd w b) (rd w c)) ++ unkF flagRegs)
    [b] | sizeOf b == 32 ->
            [ Set tmp (Bin Mul (SExt (lo SW32 (RegE rax))) (SExt (rd SW32 b))) ]
            ++ wr (R 0 32) (lo SW32 (RegE tmp)) ++ wr (R 2 32) (lo SW32 (Shift Shr (RegE tmp) (n8 32))) ++ unkF flagRegs
        | sizeOf b == 64 ->
            [ Set tmp (rd SW64 b), Set rdx (Bin SMulHi (RegE rax) (RegE tmp))
            , Set rax (Bin Mul (RegE rax) (RegE tmp)) ] ++ unkF flagRegs
    -- AX = AL * src8; DX:AX = AX * src16 (signed)
        | sizeOf b == 8 ->
            wr (R 0 16) (Bin Mul (SExt (lo8 (RegE rax))) (SExt (rd SW8 b)) `asW` SW16) ++ unkF flagRegs
        | sizeOf b == 16 ->
            [ Set tmp (widen64 (Bin Mul (SExt (lo SW16 (RegE rax))) (SExt (rd SW16 b)) `asW` SW32)) ]
            ++ wr (R 0 16) (lo SW16 (RegE tmp)) ++ wr (R 2 16) (lo SW16 (Shift Shr (RegE tmp) (n8 16))) ++ unkF flagRegs
    _ -> todo [SomeReg rax, SomeReg rdx]
  X.Mul -> case ops of
    [b] | sizeOf b == 32 ->
            [ Set tmp (Bin Mul (ZExt (lo SW32 (RegE rax))) (ZExt (rd SW32 b))) ]
            ++ wr (R 0 32) (lo SW32 (RegE tmp)) ++ wr (R 2 32) (lo SW32 (Shift Shr (RegE tmp) (n8 32))) ++ unkF flagRegs
        | sizeOf b == 64 ->
            [ Set tmp (rd SW64 b), Set rdx (Bin UMulHi (RegE rax) (RegE tmp))
            , Set rax (Bin Mul (RegE rax) (RegE tmp)) ] ++ unkF flagRegs
        | sizeOf b == 8 ->
            wr (R 0 16) (Bin Mul (ZExt (lo8 (RegE rax))) (ZExt (rd SW8 b)) `asW` SW16) ++ unkF flagRegs
        | sizeOf b == 16 ->
            [ Set tmp (widen64 (Bin Mul (ZExt (lo SW16 (RegE rax))) (ZExt (rd SW16 b)) `asW` SW32)) ]
            ++ wr (R 0 16) (lo SW16 (RegE tmp)) ++ wr (R 2 16) (lo SW16 (Shift Shr (RegE tmp) (n8 16))) ++ unkF flagRegs
    _ -> todo [SomeReg rax, SomeReg rdx]
  X.Div -> case ops of
    [b] | sizeOf b == 32 ->
      [ Set tmp (widen64 (rd SW32 b))
      , Set tmp2 (Bin Or (Shift Shl (widen64 (lo SW32 (RegE rdx))) (n8 32)) (widen64 (lo SW32 (RegE rax)))) ]
      ++ wr (R 0 32) (lo SW32 (Bin UDiv (RegE tmp2) (RegE tmp)))
      ++ wr (R 2 32) (lo SW32 (Bin UMod (RegE tmp2) (RegE tmp))) ++ unkF flagRegs
        | sizeOf b == 64 ->
      [ Set tmp (rd SW64 b), Set tmp2 (RegE rax)
      , Set rax (Sel (isZero (RegE rdx)) (Bin UDiv (RegE tmp2) (RegE tmp)) (Unk "div128"))
      , Set rdx (Sel (isZero (RegE rdx)) (Bin UMod (RegE tmp2) (RegE tmp)) (Unk "div128")) ] ++ unkF flagRegs
        -- AL, AH = AX / src8, AX % src8;  AX, DX = DX:AX / src16, DX:AX % src16
        -- (a quotient too wide traps on the CPU: truncated here)
        | sizeOf b == 8 ->
      let n = lo SW16 (RegE tmp2); dv = lo SW16 (RegE tmp) in
      [ Set tmp (widen64 (rd SW8 b)), Set tmp2 (widen64 (lo SW16 (RegE rax))) ]
      ++ wr (R 0 16) (Bin Or (Shift Shl (Bin UMod n dv) (n8 8)) (Bin And (Bin UDiv n dv) (k_ 0xFF))) ++ unkF flagRegs
        | sizeOf b == 16 ->
      [ Set tmp (widen64 (rd SW16 b))
      , Set tmp2 (Bin Or (Shift Shl (widen64 (lo SW16 (RegE rdx))) (n8 16)) (widen64 (lo SW16 (RegE rax)))) ]
      ++ wr (R 0 16) (lo SW16 (Bin UDiv (RegE tmp2) (RegE tmp)))
      ++ wr (R 2 16) (lo SW16 (Bin UMod (RegE tmp2) (RegE tmp))) ++ unkF flagRegs
    _ -> todo [SomeReg rax, SomeReg rdx]
  X.Idiv -> case ops of
    [b] | sizeOf b == 32 ->
      let dv = SExt (lo SW32 (RegE tmp)) in
      [ Set tmp (widen64 (rd SW32 b))
      , Set tmp2 (Bin Or (Shift Shl (widen64 (lo SW32 (RegE rdx))) (n8 32)) (widen64 (lo SW32 (RegE rax)))) ]
      ++ wr (R 0 32) (lo SW32 (Bin SDiv (RegE tmp2) dv))
      ++ wr (R 2 32) (lo SW32 (Bin SMod (RegE tmp2) dv)) ++ unkF flagRegs
        | sizeOf b == 64 ->
      let ok = Rel Eq (RegE rdx) (Shift Sar (RegE rax) (n8 63)) in
      [ Set tmp (rd SW64 b), Set tmp2 (RegE rax)
      , Set rax (Sel ok (Bin SDiv (RegE tmp2) (RegE tmp)) (Unk "idiv128"))
      , Set rdx (Sel (Rel Eq (RegE rdx) (Shift Sar (RegE tmp2) (n8 63))) (Bin SMod (RegE tmp2) (RegE tmp)) (Unk "idiv128")) ]
      ++ unkF flagRegs
        | sizeOf b == 8 ->
      let n = lo SW16 (RegE tmp2); dv = lo SW16 (RegE tmp) in
      [ Set tmp (widen64 (SExt (rd SW8 b) `asW` SW16)), Set tmp2 (widen64 (lo SW16 (RegE rax))) ]
      ++ wr (R 0 16) (Bin Or (Shift Shl (Bin And (Bin SMod n dv) (k_ 0xFF)) (n8 8)) (Bin And (Bin SDiv n dv) (k_ 0xFF))) ++ unkF flagRegs
        | sizeOf b == 16 ->
      let n = lo SW32 (RegE tmp2); dv = lo SW32 (RegE tmp) in
      [ Set tmp (widen64 (SExt (rd SW16 b) `asW` SW32))
      , Set tmp2 (Bin Or (Shift Shl (widen64 (lo SW16 (RegE rdx))) (n8 16)) (widen64 (lo SW16 (RegE rax)))) ]
      ++ wr (R 0 16) (lo SW16 (Bin SDiv n dv)) ++ wr (R 2 16) (lo SW16 (Bin SMod n dv)) ++ unkF flagRegs
    _ -> todo [SomeReg rax, SomeReg rdx]

  -- conditions --------------------------------------------------------------
  X.Jcc c    -> case ops of { [T t] -> [IfGoto (cond c) t]; _ -> shape }
  X.Setcc c  -> one (\a -> wr a (lo SW8 (cond c)))
  X.Cmovcc c -> two (\a b -> sized (sizeOf a) (\w -> wr a (Sel (cond c) (rd w b) (rd w a))))

  -- bits ----------------------------------------------------------------------
  X.Bt -> two (\a n -> if isReg a || isImm n
      then sized (sizeOf a) (\w -> [ Set tmp (widen64 (Bin And (rd w n) (k_ (toInteger (bitsW w) - 1)))) ] ++ btF w a)
      else todo [])
  X.Bts -> two (btw (\v m -> Bin Or v m))
  X.Btr -> two (btw (\v m -> Bin And v (Un Inv m)))
  X.Btc -> two (btw (\v m -> Bin Xor v m))
  X.Bswap -> one (\a -> sized (sizeOf a) (\w ->
      let s = bitsW w; v = rd w a
          byte i = Bin And (Shift Shr v (n8 (8 * i))) (k_ 0xFF)
          n = toInteger (s `div` 8)
      in if s == 16 then wr a (Unk "bswap16" `asW` w)   -- undefined in the SDM
         else wr a (foldl1 (Bin Or) [ Shift Shl (byte i) (n8 (8 * (n - 1 - i))) | i <- [0 .. n - 1] ])))
  -- bsf/bsr: a zero source leaves the destination as it was (undefined in
  -- the SDM, but what AMD documents and Intel does; checked by P4); ZF = (src == 0)
  X.Bsf -> two (\a b -> sized (sizeOf a) (\w ->
      [ Set tmp (widen64 (rd w b)) ]
      ++ keepIfZero w a (Un Ctz (lo w (RegE tmp)))
      ++ [ Set ccE (isZero (RegE tmp)) ] ++ unkF [ccB, ccBE, ccS, ccL, ccLE, ccO, ccP]))
  X.Bsr -> two (\a b -> sized (sizeOf a) (\w ->
      [ Set tmp (widen64 (rd w b)) ]
      ++ keepIfZero w a (Bin Sub (k_ (toInteger (bitsW w) - 1)) (Un Clz (lo w (RegE tmp))))
      ++ [ Set ccE (isZero (RegE tmp)) ] ++ unkF [ccB, ccBE, ccS, ccL, ccLE, ccO, ccP]))
  -- tzcnt/lzcnt: the operand size for a zero source; CF = (src == 0), ZF = (result == 0)
  X.Tzcnt -> two (\a b -> sized (sizeOf b) (\w ->
      [ Set tmp (widen64 (rd w b)), Set tmp2 (widen64 (Un Ctz (lo w (RegE tmp)))) ]
      ++ wr a (lo w (RegE tmp2)) ++ cntF))
  X.Lzcnt -> two (\a b -> sized (sizeOf b) (\w ->
      [ Set tmp (widen64 (rd w b)), Set tmp2 (widen64 (Un Clz (lo w (RegE tmp)))) ]
      ++ wr a (lo w (RegE tmp2)) ++ cntF))
  -- popcnt: ZF = (src == 0); CF, OF, SF cleared
  X.Popcnt -> two (\a b -> sized (sizeOf b) (\w ->
      [ Set tmp (widen64 (rd w b)) ] ++ wr a (Un Popcnt (lo w (RegE tmp)))
      ++ [ Set ccE (isZero (RegE tmp)), Set ccB (k_ 0)
         , Set ccBE (isZero (RegE tmp)), Set ccS (k_ 0)
         , Set ccL (k_ 0), Set ccLE (isZero (RegE tmp))
         , Set ccO (k_ 0), Set ccP (k_ 0) ]))

  -- string operations (rep movs / stos) -----------------------------------------
  X.Movs -> stringOp 0 d   -- (lifted by liftT, which knows the address)
  X.Stos -> stringOp 0 d

  -- stack ---------------------------------------------------------------------
  -- a register push/pop is a plain save/restore (the frame pass hides
  -- those of callee-saved registers)
  X.Push -> case ops of
    [R n 64] | n /= 4 -> [ Set rsp (Bin Sub (RegE rsp) (k_ 8)), Store (RegE rsp) (RegE (r64 n)) ]
    [a] -> sized (sizeOf a) (\w -> [ Set tmp (widen64 (rd w a)), Set rsp (Bin Sub (RegE rsp) (k_ 8)), Store (RegE rsp) (RegE tmp) ])
    _ -> shape
  X.Pop -> case ops of
    [R n 64] | n /= 4 -> [ Set (r64 n) (MemE (RegE rsp)), Set rsp (Bin Add (RegE rsp) (k_ 8)) ]
    [a] -> [ Set tmp (MemE (RegE rsp)), Set rsp (Bin Add (RegE rsp) (k_ 8)) ]
           ++ sized (sizeOf a) (\w -> wr a (lo w (RegE tmp)))
    _ -> shape
  X.Leave -> [ Set rsp (RegE rbp), Set rbp (MemE (RegE rsp)), Set rsp (Bin Add (RegE rsp) (k_ 8)) ]
  -- xchg r32,r32 with itself still zero-extends (0x90, the real no-op, is Nop)
  X.Xchg -> two (\a b -> sized (sizeOf a) (\w ->
      if a == b then (case a of { R _ 32 -> wr a (rd w a); _ -> [] })
      else [Set tmp (widen64 (rd w a))] ++ wr a (rd w b) ++ wr b (lo w (RegE tmp))))

  -- control flow ----------------------------------------------------------------
  X.Call -> case ops of
    [T t] -> [Call (cnst @'W64 (toInteger t)) std [] []]
    [a]   -> sized (sizeOf a) (\w -> [Call (rd w a) std [] []])
    _     -> shape
  X.Ret -> [Ret]
  X.Jmp -> case ops of
    [T t] -> [Goto t]
    [_] | not (null cases), Just ix <- index ->
      [Switch (if ix < 0 then RegE swIdx else RegE (r64 (fromInteger ix))) cases]
    [a] -> sized (sizeOf a) (\w -> [Call (rd w a) std [] [], Ret])
    _   -> shape

  -- no data effect ----------------------------------------------------------------
  X.Nop -> []
  X.Endbr64 -> []
  X.Endbr32 -> []
  X.Pause -> []
  X.Cld -> []
  X.Std -> todo []
  X.Clc -> [Set ccB (k_ 0), Set ccBE (RegE ccE)]
  X.Stc -> [Set ccB (k_ 1), Set ccBE (k_ 1)]
  X.Ud2 -> trap
  X.Int3 -> trap
  X.Hlt -> trap
  X.Syscall -> [Todo (formatD d) ReadsAny]
  X.Cpuid -> [Todo (formatD d) ReadsAny]
  where
    ops = dOps d
    one f = case ops of { [a] -> f a; _ -> shape }
    two f = case ops of { [a, b] -> f a b; _ -> shape }
    trap = [Intrinsic "__builtin_trap()", Ret]
    -- not lifted: reads its register operands and the given implicit ones
    todo implicit = [Todo (formatD d) (ReadsRegs (nubList (concatMap opRegs ops ++ implicit)))]
    shape = todo []
    logic op a b = sized (sizeOf a) (\w -> let (ws, v) = wrv w a (Bin op (rd w a) (rd w b)) in ws ++ logicF v)
    isReg o = case o of { R _ _ -> True; RH _ -> True; _ -> False }
    isImm o = case o of { I _ _ -> True; _ -> False }
    -- does operand b read the register written through a?
    usesReg b a = case (regOf a, b) of
      (Just n, R m _) -> n == m
      (Just n, RH m)  -> n == m
      (Just n, M m)   -> Just n == mBase m || Just n == fmap fst (mIdx m)
      _               -> False
    regOf o = case o of { R n _ -> Just n; RH n -> Just n; _ -> Nothing }
    -- the source operand, read before the destination is written when the
    -- write changes it (flags computed after the write still need it)
    snap :: SW w -> Op -> Op -> ([Stmt], Expr w)
    snap w a b | a /= b && usesReg b a = ([Set tmp2 (widen64 (rd w b))], lo w (RegE tmp2))
               | otherwise             = ([], rd w b)
    -- the masked count of a shift: known, or by cl
    countOf :: Int -> Op -> (Maybe Integer, Expr 'W8)
    countOf s n =
      let cm = if s == 64 then 63 else 31 in
      case n of
        I v _ -> (Just (v .&. cm), n8 (v .&. cm))
        One   -> (Just 1, n8 1)
        _     -> (Nothing, Bin And (lo8 (RegE rcx)) (n8 cm))
    shift kind a n = sized (sizeOf a) (\w ->
      let s = bitsW w
          (cnt, c) = countOf s n
          v = rd w a
          res' = case kind of
            X.Shr -> Shift Shr v c
            X.Sar -> Shift Sar v c
            X.Rol -> rot True v cnt
            X.Ror -> rot False v cnt
            _     -> Shift Shl v c
          rotate = kind == X.Rol || kind == X.Ror
          lastOut k = case kind of
            X.Shr -> Just (bit0 (Shift Shr v (n8 (k - 1))))
            X.Sar -> Just (bit0 (Shift Shr v (n8 (min (k - 1) (toInteger s - 1)))))
            X.Shl | k <= toInteger s -> Just (bit0 (Shift Shr v (n8 (toInteger s - k))))
            _ -> Nothing
      in case cnt of
           -- a zero count changes nothing, but a 32-bit register is still
           -- written: its upper half is cleared
           Just 0 -> case a of { R _ 32 -> wr a v; _ -> [] }
           Just k | rotate -> [Set tmp (widen64 res')] ++ wr a (lo w (RegE tmp)) ++ rotF (lo w (RegE tmp))
                  | otherwise -> case lastOut k of
                      Just co -> let (ws, v') = wrv w a res' in
                                 [Set tmp (widen64 co)] ++ ws ++ arithF v' (Just (bit0 (RegE tmp))) (ovf1 k v')
                      Nothing -> wr a res' ++ unkF flagRegs
           -- by cl: a zero (masked) count changes neither the value nor
           -- the flags; otherwise rotate by count mod size
           Nothing | rotate ->
             -- the count is saved first: the rotated register may be cl's
             let c'  = lo8 (RegE tmp2)
                 k   = if s >= 32 then c' else Bin UMod c' (n8 (toInteger s))
                 sh l r = Bin Or (Shift Shl v l) (Shift Shr v r)
                 sz  = n8 (toInteger s)
                 new = Sel (isZero k) v
                         (if kind == X.Rol then sh k (Bin Sub sz k) else sh (Bin Sub sz k) k)
                 z   = isZero c'
                 keep :: Stmt -> Stmt
                 keep (Set f e) = Set f (Sel z (RegE f) e)
                 keep st = st
             in [Set tmp2 (widen64 c), Set tmp (widen64 new)] ++ wr a (lo w (RegE tmp))
                ++ map keep (rotF (lo w (RegE tmp)))
                   | otherwise -> wr a res' ++ unkF flagRegs)
    -- RCL/RCR: rotate the (s+1)-bit value CF:v by the masked count, mod
    -- s+1 for 8/16-bit operands. A zero count changes nothing (flags
    -- included); ZF, SF unchanged; OF is defined for a count of 1 only.
    rotc left a n = sized (sizeOf a) (\w ->
      let s  = bitsW w
          cm = if s == 64 then 63 else 31
          (pre, c, kc) = case n of
            I v _ -> ([], n8 (v .&. cm), Just (v .&. cm))
            One   -> ([], n8 1, Just 1)
            _     -> ([Set tmp2 (widen64 (Bin And (lo8 (RegE rcx)) (n8 cm)))], lo8 (RegE tmp2), Nothing)
          modS x = if s >= 32 then x else x `mod` (toInteger s + 1)
          k  = if s >= 32 then c else Bin UMod c (n8 (toInteger s + 1))
          v  = rd w a
          cf = RegE ccB
          cfw = lo w cf
          sz = n8 (toInteger s)
          one' = n8 1
          zero = isZero k
          new | left = Bin Or (Bin Or (Shift Shl v k) (Shift Shl cfw (Bin Sub k one')))
                              (Shift Shr v (Bin Sub (Bin Add sz one') k))
              | otherwise = Bin Or (Bin Or (Shift Shr v k) (Shift Shl cfw (Bin Sub sz k)))
                                   (Shift Shl v (Bin Sub (Bin Add sz one') k))
          cf' | left      = bit0 (Shift Shr v (Bin Sub sz k))
              | otherwise = bit0 (Shift Shr v (Bin Sub k one'))
          -- OF for a count of 1: rcl, MSB(result) ^ CF(new); rcr, MSB(v) ^ CF(old)
          ofv | left      = Bin Xor (msb (lo w (RegE tmp))) (RegE ccB)
              | otherwise = Bin Xor (msb v) cf
          keep :: Reg 'W1 -> Expr 'W1 -> Stmt
          keep f e = Set f (Sel zero (RegE f) e)
          sgn = [ keep ccL (Rel Ne (RegE ccS) (RegE ccO))
                , keep ccLE (Logic LOr (RegE ccE) (Rel Ne (RegE ccS) (RegE ccO))) ]
          ofSt = case modS <$> kc of
            Just 0 -> []
            Just 1 -> [Set ccO ofv] ++ sgn
            Just _ -> unkF [ccO, ccL, ccLE]
            Nothing -> [keep ccO (Sel (Rel Eq k one') ofv (Unk "flags?"))] ++ sgn
          -- rcr's OF reads the old v and CF: before the write
          (ofPre, ofPost) = if left then ([], ofSt) else (ofSt, [])
      in pre ++ [ Set tmp (widen64 (Sel zero v new)) ] ++ ofPre
         ++ [ keep ccB cf' ] ++ wr a (lo w (RegE tmp))
         ++ [ keep ccBE (Logic LOr (RegE ccB) (RegE ccE)) ] ++ ofPost)
    -- ROL/ROR with a nonzero masked count: CF is the bit rotated in last
    -- (the result's LSB for rol, its MSB for ror); ZF and SF unchanged;
    -- OF is defined only for a count of 1, so the signed conditions are
    -- unknown.
    rotF :: Expr w -> [Stmt]
    rotF r = let cf = if dMn d == X.Rol then bit0 r else msb r
             in [ Set ccB cf, Set ccBE (Logic LOr cf (RegE ccE)) ]
                ++ unkF [ccL, ccLE, ccO]
    -- bsf/bsr write: with a zero source (in tmp) the whole 64-bit register
    -- is left alone, so a 32-bit destination is not zero-extended then
    keepIfZero :: KnownW w => SW w -> Op -> Expr w -> [Stmt]
    keepIfZero w a e = case a of
      R n 32 -> [Set (r64 n) (Sel (isZero (RegE tmp)) (RegE (r64 n)) (widen64 e))]
      _      -> wr a (Sel (isZero (RegE tmp)) (rd w a) e)
    -- bt-family flags, bit index in tmp: CF = the bit; ZF unchanged; OF, SF undefined
    btF :: SW w -> Op -> [Stmt]
    btF w a = let cf = bit0 (Shift Shr (rd w a) (RegE tmp))
              in [ Set ccB cf, Set ccBE (Logic LOr cf (RegE ccE)) ] ++ unkF [ccS, ccL, ccLE, ccO, ccP]
    -- bts/btr/btc: a register, or memory with an immediate index (a register
    -- index into memory addresses a bit string beyond the operand)
    btw :: (forall w. KnownW w => Expr w -> Expr w -> Expr w) -> Op -> Op -> [Stmt]
    btw f a n | isReg a || isImm n = sized (sizeOf a) (\w ->
      [ Set tmp (widen64 (Bin And (rd w n) (k_ (toInteger (bitsW w) - 1)))) ] ++ btF w a
      ++ wr a (f (rd w a) (Shift Shl (k_ 1) (RegE tmp))))
              | otherwise = todo []
    -- tzcnt/lzcnt flags, source in tmp and result in tmp2
    cntF = let cf = isZero (RegE tmp); zf = isZero (RegE tmp2) in
      [ Set ccE zf, Set ccB cf, Set ccBE (Logic LOr cf zf) ] ++ unkF [ccS, ccL, ccLE, ccO, ccP]
    -- shld a,b,n: a = a:b shifted left, the vacated bits from b's top
    -- (shrd: right, from b's bottom). Count masked to 5 (6) bits; 0 changes
    -- nothing; a count beyond a 16-bit operand is undefined.
    shd left a b n = sized (sizeOf a) (\w ->
      let s = bitsW w
          sz = n8 (toInteger s)
          cm = if s == 64 then 63 else 31
          cnt = case n of { I v _ -> n8 (v .&. cm); _ -> Bin And (lo8 (RegE rcx)) (n8 cm) }
          c = lo8 (RegE tmp2); va = rd w a; vb = rd w b
          z = isZero c
          sh = if left then Bin Or (Shift Shl va c) (Shift Shr vb (Bin Sub sz c))
                        else Bin Or (Shift Shr va c) (Shift Shl vb (Bin Sub sz c))
          new = Sel z va (big sh)
          cf = bit0 (Shift Shr va (if left then Bin Sub sz c else Bin Sub c (n8 1)))
          r = lo w (RegE tmp)
          -- only a 16-bit operand can see a count beyond its size
          big :: KnownW v => Expr v -> Expr v
          big e = if s == 16 then Sel (Rel UGt c sz) (Unk "shd>size") e else e
          keep :: Reg 'W1 -> Expr 'W1 -> Stmt
          keep f e = Set f (Sel z (RegE f) (big e))
      in [ Set tmp2 (widen64 cnt), Set tmp (widen64 new) ]
         ++ [ keep ccB cf
            , keep ccE (isZero r)
            , keep ccBE (Logic LOr cf (isZero r))
            , keep ccS (Rel Lt r (k_ 0))
            , keep ccP (parity r)
            , keep ccL (Unk "flags?"), keep ccLE (Unk "flags?"), keep ccO (Unk "flags?") ]
         ++ wr a r)
    -- OF of a shift by 1, from the value written @v@ (shl: its MSB xor CF)
    ovf1 :: Integer -> Expr w -> Maybe (Expr 'W1)
    ovf1 k v | k /= 1 = Nothing
             | otherwise = case dMn d of
                 X.Sar -> Just (k_ 0)
                 X.Shr -> Nothing                      -- the old MSB: overwritten
                 _     -> Just (Bin Xor (msb v) (bit0 (RegE tmp)))
    rot :: KnownW w => Bool -> Expr w -> Maybe Integer -> Expr w
    rot left v cnt =
      let s = toInteger (bitsW (widthOf v)) in
      case cnt of
        Just k -> let k' = k `mod` s in
                  if k' == 0 then v
                  else Bin Or (Shift Shl v (n8 (if left then k' else s - k')))
                              (Shift Shr v (n8 (if left then s - k' else k')))
        Nothing -> Unk "rotate?"

-- | Registers an operand reads (a memory operand: its address registers).
opRegs :: Op -> [SomeReg]
opRegs o = case o of
  R n _ -> [SomeReg (r64 n)]
  RH n  -> [SomeReg (r64 n)]
  M m   -> [ SomeReg (r64 b) | Just b <- [mBase m] ] ++ [ SomeReg (r64 i) | Just (i, _) <- [mIdx m] ]
  _     -> []

nubList :: Eq a => [a] -> [a]
nubList = foldr (\x acc -> x : filter (/= x) acc) []
