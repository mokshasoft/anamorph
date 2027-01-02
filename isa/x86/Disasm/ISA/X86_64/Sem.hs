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
  , liftIn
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
  ( Control(Accessors)
  , MemSym(MemVar)
  , RegModel
        ( RegModel, rmAddrBits, rmArgOrder, rmArgRegs, rmCallerSave, rmCallPush, rmCodeBits,
          rmCodePtr, rmControl, rmDeclares, rmDevice, rmFloatReg, rmHandler, rmIntBits, rmLinkReg,
          rmMemSym, rmModes, rmModesAtCalls, rmPair, rmPointerArgs, rmPtrSym, rmRareArgs,
          rmRareRets, rmRegs, rmRetRegs, rmSP, rmStackDown, rmViews, rmVirtual )
  , views
  )
import qualified Disasm.IR as L
import           Disasm.IR.Lower (lowerStmt)
import           Disasm.IR.Typed
  ( BinOp(Add, And, Mul, Or, SDiv, SMod, SMulHi, Sub, UDiv, UMod, UMulHi, Xor)
  , Expr(Bin, Logic, MemE, Not, RegE, Rel, Sel, SExt, Shift, Un, Unk, ZExt)
  , KnownW
  , LogOp(LOr)
  , Reads(ReadsAny, ReadsRegs)
  , Reg(regName)
  , RelOp(Eq, Le, Lt, Ne, UGt, ULe, ULt)
  , ShOp(Sar, Shl, Shr)
  , SomeReg(SomeReg)
  , SomeReg(SomeReg)
  , Stmt(Call, Goto, IfGoto, Intrinsic, Ret, Set, Store, Switch, Todo)
  , SW(SW16, SW32, SW64, SW8)
  , UnOp(Clz, Ctz, Inv, Neg, Popcnt)
  , W(W1, W64, W8)
  , bit0
  , bitsW
  , cnst
  , regFile
  , someName
  , sresize
  , std
  , widen64
  , widthOf
  , withKnown
  )
import           Disasm.ISA.X86_64.Decode
  ( Base(FS, GS)
  , D(dLen, dMn, dOps, dPfx)
  , MemX(mBase, mIdx)
  , Op(I, M, One, R, RH, S, T)
  , condName
  , decodeIn
  , formatD
  )
import qualified Disasm.ISA.X86_64.Decode as X
  ( Mn
        ( Adc, Add, And, Bsf, Bsr, Bswap, Bt, Btc, Btr, Bts, Call, Cbw, Cdq, Cdqe, Clc, Cld,
          Cmovcc, Cmp, Cpuid, Cqo, Cwd, Cwde, Dec, Div, Endbr32, Endbr64, Hlt, Idiv, Imul, Inc,
          Int3, Jcc, Jmp, Lea, Leave, Lzcnt, Mov, Movabs, Movs, Movsx, Movsxd, Movzx, Mul, Neg,
          Nop, Not, Or, Other, Pause, Pop, Popcnt, Push, Rcl, Rcr, Ret, Rol, Ror, Sal, Sar, Sbb,
          Setcc, Shl, Shld, Shr, Shrd, Sse, Stc, Std, Stos, Sub, Syscall, Test, Tzcnt, Ud2, Xchg,
          Xor )
  )
import           Disasm.ISA.X86_64.Mode (Arch(arMode, arW), long)
import           Disasm.ISA.X86_64.Operands
  ( asW
  , baseReg
  , ccB
  , ccBE
  , ccE
  , ccL
  , ccLE
  , ccO
  , ccP
  , ccS
  , double
  , flagRegs
  , gp
  , isZero
  , k_
  , lo
  , lo8
  , n8
  , res
  , single
  , sized
  , sizeOf
  , sseTemps
  , tmp
  , tmp2
  , unkF
  , xmmHigh
  , xmmLow
  , xmmSingles
  )
import qualified Disasm.ISA.X86_64.Operands as O (offsetOf, opRegs, rd, swIdx, wr, wrv)
import           Disasm.ISA.X86_64.Sse (liftSse)
import           Numeric (showHex)

semantics :: Semantics
semantics = mkSemantics liftT regModel

-- ---------------------------------------------------------------------------
-- the calling convention

-- | System V: arguments rdi, rsi, rdx, rcx, r8, r9; result rax(:rdx);
-- rbx, rbp, r12-r15 and rsp are callee-saved. Floats are passed in xmm0 to
-- xmm7 and returned in xmm0: a single in the register's lowest part, a
-- double in its low half.
regModel :: RegModel
regModel = RegModel
  { rmViews      = views $ concat [ [ (regName (xmmLow n), map regName (take 2 (xmmSingles n)))
                            , (regName (xmmHigh n), map regName (drop 2 (xmmSingles n))) ] | n <- [0 .. 15] ]
                   ++ [ (regName (double i), map (regName . single) [2 * i, 2 * i + 1]) | i <- [0 .. 3] ]
  , rmVirtual    = \r -> "cc." `isPrefixOf` r || "sw." `isPrefixOf` r
  , rmModes      = []
  , rmModesAtCalls = []
  , rmArgRegs    = integers ++ concat floats
  , rmRareArgs   = concat floats
  , rmPair       = Nothing                 -- (rdx:rax is wider than any type in the C)
  , rmFloatReg   = (`elem` concat floats)
  , rmCallerSave = ["rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "tmp", "tmp2", "res"] ++ map regName flagRegs
                   ++ map someName sseTemps ++ concat [ map regName [xmmLow n, xmmHigh n] ++ map regName (xmmSingles n) | n <- [0 .. 15] ]
  , rmRetRegs    = ["rax", "rdx", regName (xmmLow 0)]
  , rmRareRets   = []
  , rmArgOrder   = [map (: []) integers, floats]
  , rmRegs       = regFile ([ SomeReg (gp long n) | n <- [0 .. 15] ] ++ map SomeReg [baseReg long FS, baseReg long GS, tmp, tmp2, res, O.swIdx long]
                            ++ map SomeReg flagRegs ++ sseTemps
                            ++ concat [ map SomeReg [xmmLow n, xmmHigh n] ++ map SomeReg (xmmSingles n) | n <- [0 .. 15] ])
  , rmSP         = Just "rsp"
  , rmStackDown  = True
  , rmLinkReg    = Nothing
    -- (read as the CPU has them; nothing here sets them)
  , rmControl    = \r -> if r `elem` map fst bases then Just (Accessors ("fw_" ++ r ++ "()") ("fw_set_" ++ r)) else Nothing
  , rmDeclares   = \used ->
      [ "static inline uint64_t fw_" ++ r ++ "(void) { uint64_t v; __asm__ volatile (\"" ++ i ++ " %0\" : \"=r\" (v)); return v; }"
      | (r, i) <- bases, used ("fw_" ++ r) ]
  , rmDevice     = const Nothing
  , rmHandler    = Nothing
  , rmCodeBits   = 0
  , rmCodePtr    = const Nothing
  , rmCallPush   = 8
  , rmMemSym     = \k _ -> if k >= 0x400000 && k < 0x80000000 then Just (MemVar ("g_" ++ showHex k "")) else Nothing
  , rmPtrSym     = const Nothing
  , rmAddrBits   = 64
  , rmIntBits    = 32
  , rmPointerArgs = []
  }
  where
    bases = [ (regName (baseReg long FS), "rdfsbase"), (regName (baseReg long GS), "rdgsbase") ]
    integers = ["rdi", "rsi", "rdx", "rcx", "r8", "r9"]
    floats = [ [regName (xmmLow n)] ++ map regName (take 1 (xmmSingles n)) | n <- [0 .. 7] ]

-- | Lifted and lowered to the 64-bit-pattern IR the passes still use.
liftInsn :: Instruction -> [L.Stmt]
liftInsn = map lowerStmt . semLift semantics

liftT :: Instruction -> [Stmt]
liftT = liftIn long

-- | An instruction of the given mode.
liftIn :: Arch n -> Instruction -> [Stmt]
liftIn ar insn = case decodeIn (arMode ar) (insnAddr insn) (\i -> fromIntegral <$> nth i (insnRaw insn)) of
  Nothing -> [Todo (insnMnemonic insn) ReadsAny]
  Just d | dMn d `elem` [X.Movs, X.Stos] -> stringOp ar (insnAddr insn) d
  Just d  -> withKnown (arW ar) $ lift ar d cases index swidx
  where
    nth i xs = if i < length xs then Just (xs !! i) else Nothing
    cases = [ fromInteger v | Field "case" v <- insnOps insn ] :: [Word64]
    index = case [ v | Field "index" v <- insnOps insn ] of { (v : _) -> Just v; [] -> Nothing }
    swidx = case [ v | Field "swidx" v <- insnOps insn ] of { (v : _) -> Just v; [] -> Nothing }

-- ---------------------------------------------------------------------------
-- flags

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
stringOp :: forall n. Arch n -> Word64 -> D -> [Stmt]
stringOp ar a d = case (dMn d, dOps d) of
  (X.Movs, S kw : _) -> loop (sized (kwBits kw) movs)
  (X.Stos, [_, R _ n]) -> loop (sized n stos)
  _ -> [Todo (show (dMn d)) ReadsAny]
  where
    (rax, rcx, rsi, rdi) = (gp ar 0, gp ar 1, gp ar 6, gp ar 7)
    loop step
      | "rep" `elem` dPfx d =
          [ IfGoto (withKnown (arW ar) (isZero (RegE rcx))) (a + fromIntegral (dLen d)) ]
          ++ step ++ [ withKnown (arW ar) (Set rcx (Bin Sub (RegE rcx) (k_ 1))), Goto a ]
      | otherwise = step
    adv :: SW w -> Reg n -> Stmt
    adv w r = withKnown (arW ar) (Set r (Bin Add (RegE r) (cnst (toInteger (bitsW w `div` 8)))))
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

lift :: forall n. KnownW n => Arch n -> D -> [Word64] -> Maybe Integer -> Maybe Integer -> [Stmt]
lift ar d cases index swidx = case dMn d of
  X.Mov -> two (\dst src -> [ Set swIdx (RegE (gp ar (fromInteger ix))) | Just ix <- [swidx] ]
                            ++ sized (sizeOf dst) (\w -> wr dst (rd w src)))
  X.Movabs -> two (\dst src -> sized (sizeOf dst) (\w -> wr dst (rd w src)))
  X.Movzx  -> two (\dst src -> sized (sizeOf src) (\ws -> sized (sizeOf dst) (\w -> wr dst (lo w (rd ws src)))))
  X.Movsx  -> two (\dst src -> sized (sizeOf src) (\ws -> sized (sizeOf dst) (\w -> wr dst (sresize w (rd ws src)))))
  X.Movsxd -> two (\dst src -> sized (sizeOf dst) (\w -> wr dst (sresize w (rd SW32 src))))
  X.Lea    -> case ops of { [dst, M m] -> wr dst (offsetOf m); _ -> shape }
  X.Cdqe   -> [Set rax (sresize (arW ar) (lo SW32 (RegE rax)))]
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
  X.Adc  -> two (\a b -> sized (sizeOf a) (\w -> carried w Add a b))
  X.Sbb  -> two (\a b -> sized (sizeOf a) (\w -> carried w Sub a b))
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
            [ Set tmp (rd SW64 b), Set rdx (Bin SMulHi (RegE rax) whole)
            , Set rax (Bin Mul (RegE rax) whole) ] ++ unkF flagRegs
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
            [ Set tmp (rd SW64 b), Set rdx (Bin UMulHi (RegE rax) whole)
            , Set rax (Bin Mul (RegE rax) whole) ] ++ unkF flagRegs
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
      divided (isZero (RegE rdx)) UDiv UMod b ++ unkF flagRegs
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
      divided (Rel Eq (RegE rdx) (Shift Sar (RegE rax) (n8 63))) SDiv SMod b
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
  X.Movs -> stringOp ar 0 d   -- (lifted by liftIn, which knows the address)
  X.Stos -> stringOp ar 0 d

  -- stack ---------------------------------------------------------------------
  -- a register push/pop is a plain save/restore (the frame pass hides
  -- those of callee-saved registers)
  X.Push -> case ops of
    [R n s] | s == bitsW (arW ar), n /= 4 -> [ Set rsp (Bin Sub (RegE rsp) (k_ slot)), Store (RegE rsp) (RegE (gp ar n)) ]
    [a] -> sized (sizeOf a) (\w -> [ Set tmp (widen64 (rd w a)), Set rsp (Bin Sub (RegE rsp) (k_ slot)), Store (RegE rsp) whole ])
    _ -> shape
  X.Pop -> case ops of
    [R n s] | s == bitsW (arW ar), n /= 4 -> [ Set (gp ar n) (MemE (RegE rsp)), Set rsp (Bin Add (RegE rsp) (k_ slot)) ]
    [a] -> [ Set tmp (widen64 (MemE (RegE rsp) `asW` arW ar)), Set rsp (Bin Add (RegE rsp) (k_ slot)) ]
           ++ sized (sizeOf a) (\w -> wr a (lo w (RegE tmp)))
    _ -> shape
  X.Leave -> [ Set rsp (RegE rbp), Set rbp (MemE (RegE rsp)), Set rsp (Bin Add (RegE rsp) (k_ slot)) ]
  -- xchg r32,r32 with itself still zero-extends (0x90, the real no-op, is Nop)
  X.Xchg -> two (\a b -> sized (sizeOf a) (\w ->
      if a == b then (case a of { R _ 32 -> wr a (rd w a); _ -> [] })
      else [Set tmp (widen64 (rd w a))] ++ wr a (rd w b) ++ wr b (lo w (RegE tmp))))

  -- control flow ----------------------------------------------------------------
  X.Call -> case ops of
    [T t] -> [Call (cnst @'W64 (toInteger t)) std [] []]
    [a]   -> sized (sizeOf a) (\w -> [Call (rd w a) std [] []])
    _     -> shape
  -- (ret n also takes n bytes of arguments off the stack, which a caller
  -- here does not know of)
  X.Ret -> [ Todo "ret that takes arguments off the stack" (ReadsRegs [SomeReg rsp]) | I n _ <- ops, n /= 0 ] ++ [Ret]
  X.Jmp -> case ops of
    [T t] -> [Goto t]
    [_] | not (null cases), Just ix <- index ->
      [Switch (if ix < 0 then RegE swIdx else RegE (gp ar (fromInteger ix))) cases]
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
  X.Sse o -> maybe shape id (liftSse ar o ops)
  X.Other _ -> [Todo (formatD d) ReadsAny]
  where
    ops = dOps d
    -- the registers and operands of this mode
    (rax, rdx, rsp, rbp) = (gp ar 0, gp ar 2, gp ar 4, gp ar 5)
    rcx = gp ar 1
    swIdx = O.swIdx ar
    offsetOf = O.offsetOf ar
    opRegs = O.opRegs ar
    rd :: SW w -> Op -> Expr w
    rd = O.rd ar
    wr :: Op -> Expr w -> [Stmt]
    wr = O.wr ar
    wrv :: SW w -> Op -> Expr w -> ([Stmt], Expr w)
    wrv = O.wrv ar
    -- what a place on the stack takes, in bytes
    slot = toInteger (bitsW (arW ar) `div` 8)
    one f = case ops of { [a] -> f a; _ -> shape }
    two f = case ops of { [a, b] -> f a b; _ -> shape }
    trap = [Intrinsic "__builtin_trap()", Ret]
    -- not lifted: reads its register operands and the given implicit ones
    todo implicit = [Todo (formatD d) (ReadsRegs (nubList (concatMap opRegs ops ++ implicit)))]
    shape = todo []
    -- tmp as a register of the CPU's: the operand of a 64-bit division
    whole = lo (arW ar) (RegE tmp)
    -- rdx:rax by 64 bits, when @fits@: rdx only extends rax. (Both results
    -- are computed before either register is written: after that the
    -- condition could not be seen to hold.)
    divided fits quotient remainder b =
      let result op = Sel fits (Bin op (RegE rax) whole) (Unk "128-bit division") in
      [ Set tmp (rd SW64 b), Set tmp2 (widen64 (result remainder)), Set rax (result quotient), Set rdx (lo (arW ar) (RegE tmp2)) ]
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
    -- ADC and SBB: a + b + CF, a - b - CF, and every flag of it. The
    -- operands before the write are kept (in tmp, and b in tmp2 if it is
    -- read through a's register), as the flags need them; CF is written
    -- last, as the others read the one before. Carry out of a + b + c: the
    -- result at most a (c = 1) or below it (c = 0); borrow of a - b - c: a
    -- at most b, or below it.
    carried :: KnownW w => SW w -> BinOp -> Op -> Op -> [Stmt]
    carried w op a b =
      let (pre, b0) = snap w a b
          old = lo w (RegE tmp)
          b' = if a == b then old else b0
          c = RegE ccB
          (ws, r) = wrv w a (Bin op (Bin op old b') (lo w c))
          (carry, ovf) = case op of
            Add -> (Sel c (Rel ULe r old) (Rel ULt r old), msb (Bin And (Bin Xor old r) (Bin Xor b' r)))
            _   -> (Sel c (Rel ULe old b') (Rel ULt old b'), msb (Bin And (Bin Xor old b') (Bin Xor old r)))
          l = Rel Ne (Rel Lt r (k_ 0)) ovf
      in pre ++ [Set tmp (widen64 (rd w a))] ++ ws
         ++ [ Set ccE (isZero r), Set ccS (Rel Lt r (k_ 0)), Set ccP (parity r)
            , Set ccO ovf, Set ccL l, Set ccLE (Logic LOr (isZero r) l)
            , Set ccBE (Logic LOr (isZero r) carry), Set ccB carry ]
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
      R n 32 -> [Set (gp ar n) (Sel (isZero (RegE tmp)) (RegE (gp ar n)) (lo (arW ar) e))]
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

nubList :: Eq a => [a] -> [a]
nubList = foldr (\x acc -> x : filter (/= x) acc) []
