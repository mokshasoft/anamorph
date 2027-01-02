-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds #-}
{-# OPTIONS_GHC -Werror=incomplete-patterns #-}
-- | AArch64 semantics for the decompiler: what each instruction does, and the
-- registers and calling convention (AAPCS64).
--
-- In the shape of the proofs' example (formal/Anamorph/Isa/Arm/Lift.agda): an
-- instruction is a list of writes, each value of the state before it
-- ("Anamorph.Isa.Writes"; 'together' puts them in order, with temporaries
-- where one would be read after it was overwritten). Flags and bits are made
-- by the proofs' builders. Calls, jumps and what is not lifted are
-- statements ('Stmts').
--
-- * The registers are the X registers. A W register read is the low half of
--   one, and written is a write of the whole, the high half 0.
-- * The zero register is no register: it reads 0. What is written to it is
--   dropped, but a load into it is a load ('unused').
-- * The flags are the conditions that compilers test, 1 bit each, not N, Z, C
--   and V, so that a compare reads as one.
-- * Hints are nothing here, those of later versions too (pointer
--   authentication, branch targets), which is what an Armv8.0 CPU does.
-- * Exclusive and ordered accesses are not lifted: as plain ones they would be
--   wrong in silence.
--
-- Nothing matches text, and no operation has a wildcard: one the decoder
-- learns is an error here.
module Disasm.ISA.AArch64.Sem
  ( semantics
  , lift
  , regModel
  ) where

import           Anamorph.IR.Expr
  ( BinOp(Add, And, Mul, Or, SDiv, SMulHi, Sub, UDiv, UMulHi, Xor)
  , Expr(Bin, Logic, MemE, Not, RegE, Rel, Sel, SExt, Shift, Trunc, Un, ZExt)
  , LogOp(LAnd, LOr)
  , Reg(MkReg)
  , RelOp(Eq, Ge, Lt, Ne)
  , ShOp(Sar, Shl, Shr)
  , UnOp(Inv)
  , W(W1, W16, W32, W64, W8)
  , eqW
  , widthOf
  )
import qualified Anamorph.IR.Expr as U (UnOp(Clz))
import           Anamorph.IR.Simplify (cnst, kOf)
import           Anamorph.IR.Stmt
  ( Conv(Std)
  , Reads(ReadsAny, ReadsRegs)
  , Stmt(Assign, Call, Comment, Goto, IfGoto, Intrinsic, Ret, Todo)
  )
import           Anamorph.Isa.Arm.Lift
  ( FlagsE(MkFlagsE)
  , ResE(MkResE)
  , adcE
  , addE
  , flagWrites
  , fromZNCV
  , reFlags
  , reVal
  , sbcE
  , subE
  )
import           Anamorph.Isa.Build (negB, zeroB)
import           Anamorph.Isa.Build.Bits (bitB, fieldB, insertB, lowB, rotB, signW)
import           Anamorph.Isa.Writes (Write(ToMem, ToReg), together)
import           Data.Bits ((.|.), shiftL, xor)
import           Data.List (isPrefixOf, nub)
import           Data.Maybe (listToMaybe)
import           Data.Word (Word64)
import           Disasm.Core
  ( Instruction(insnAddr, insnMnemonic, insnOps, insnRaw)
  , Operand(Field)
  , Semantics
  , mkSemantics
  )
import           Disasm.Decompile.Bridge (regB, stmtB)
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
import qualified Disasm.IR.Typed as T
import           Disasm.ISA.AArch64.Insn
  ( Access(Load, LoadS, Store)
  , AddSub(OAdd, OSub)
  , At(Index, Post, Pre, Scaled, Unpriv, Unscaled)
  , Cond(CAl, CCc, CCs, CEq, CGe, CGt, CHi, CLe, CLs, CLt, CMi, CNe, CNv, CPl, CVc, CVs)
  , Dp1K(Cls, Clz, Rbit, Rev16, Rev32, RevAll)
  , Dp2K(Asrv, Lslv, Lsrv, Rorv, Sdiv, Udiv)
  , ExcK(Brk, Dcps1, Dcps2, Dcps3, Hlt, Hvc, Smc, Svc)
  , ExtK(Sxtb, Sxth, Sxtw, Sxtx, Uxtb, Uxth, Uxtw, Uxtx)
  , FieldK(Bfm, Sbfm, Ubfm)
  , Insn
        ( AddSubCarry, AddSubExt, AddSubImm, AddSubShift, Adr, Adrp, Barrier, BCond, BImm,
          Bitfield, BlImm, Blr, Br, CmpBranch, CondCmp, CondSel, Crc32, Dp1, Dp2, Drps, Eret, Exc,
          Extract, Hint, Ldst, LoadAcq, LoadEx, LoadExPair, LoadLit, LogImm, LogShift, MoveWide,
          Mrs, Msr, MsrImm, MulAdd, MulAddLong, MulHigh, Pair, Prfm, PrfmLit, RetTo, StoreEx,
          StoreExPair, StoreRel, Sys, TestBranch, Udf )
  , LitK(LitSw, LitW, LitX)
  , LogK(OAnd, OAnds, OEor, OOrr)
  , PairAt(PairNt, PairOff, PairPost, PairPre)
  , PairK(LdpSw, LdpW, LdpX, StpW, StpX)
  , Rn
        ( SP, X0, X1, X10, X11, X12, X13, X14, X15, X16, X17, X18, X19, X2, X20, X21, X22, X23,
          X24, X25, X26, X27, X28, X29, X3, X30, X4, X5, X6, X7, X8, X9, ZR )
  , Second(ByImm, ByReg)
  , SelK(Csel, Csinc, Csinv, Csneg)
  , Sf(S32, S64)
  , ShiftK(Asr, Lsl, Lsr, Ror)
  , Size(SzB, SzH, SzW, SzX)
  , WideK(MovK, MovN, MovZ)
  , bitsOfSf
  , bytesOf
  )
import           Disasm.ISA.AArch64.Table (decode)
import           Disasm.ISA.AArch64.Text (nameX, render)
import           Numeric (showHex)
import           Numeric.Natural (Natural)

semantics :: Semantics
semantics = mkSemantics liftI regModel

-- | An instruction of the listing: from its word, with what the plugin found
-- in the image.
liftI :: Instruction -> [T.Stmt]
liftI insn = case insnRaw insn of
  [hi, lo] | Right i <- decode (toInteger ((fromIntegral hi :: Word64) `shiftL` 16 .|. fromIntegral lo)) ->
    map stmtB (lift (insnAddr insn) (listToMaybe [ v | Field "literal" v <- insnOps insn ]) i)
  _ -> [T.Todo (insnMnemonic insn) T.ReadsAny]

-- ---------------------------------------------------------------------------
-- Registers

allX :: [Rn]
allX =
  [ X0, X1, X2, X3, X4, X5, X6, X7, X8, X9, X10, X11, X12, X13, X14, X15
  , X16, X17, X18, X19, X20, X21, X22, X23, X24, X25, X26, X27, X28, X29, X30 ]

x64 :: Rn -> Reg
x64 r = MkReg (nameX r) W64

-- | Where a load into the zero register goes: nothing reads it, but the
-- access is one.
unused :: Reg
unused = MkReg "unused" W64

-- | Where rbit is made, in steps.
turned :: W -> Reg
turned w = MkReg ("turned" ++ show (bits w)) w

-- | The thread's pointers: registers of the system that C can read and set.
tpidr, tpidrro :: Reg
tpidr = MkReg "tpidr_el0" W64
tpidrro = MkReg "tpidrro_el0" W64

ccEQ, ccCS, ccMI, ccVS, ccHI, ccLT, ccLE :: Reg
ccEQ = MkReg "cc.eq" W1
ccCS = MkReg "cc.cs" W1
ccMI = MkReg "cc.mi" W1
ccVS = MkReg "cc.vs" W1
ccHI = MkReg "cc.hi" W1
ccLT = MkReg "cc.lt" W1
ccLE = MkReg "cc.le" W1

flagRegs :: [Reg]
flagRegs = [ccEQ, ccCS, ccMI, ccVS, ccHI, ccLT, ccLE]

-- | The temporaries of 'together'. The most an instruction needs is the six
-- conditions after the first, and its result.
temp :: Natural -> W -> Reg
temp k w = MkReg ("t" ++ show k ++ "_" ++ show (bits w)) w

temps :: [Reg]
temps = [ temp k w | k <- [0 .. 9], w <- [W1, W8, W16, W32, W64] ]

bits :: W -> Integer
bits w = case w of
  W1  -> 1
  W8  -> 8
  W16 -> 16
  W32 -> 32
  W64 -> 64

wOf :: Sf -> W
wOf S32 = W32
wOf S64 = W64

wSz :: Size -> W
wSz s = case s of
  SzB -> W8
  SzH -> W16
  SzW -> W32
  SzX -> W64

-- | The low bits of a value, as many as the width.
low :: W -> Expr -> Expr
low w e = if eqW w (widthOf e) then e else Trunc w e

-- | A value no wider than this, extended to it.
zext, sext :: W -> Expr -> Expr
zext w e = if eqW w (widthOf e) then e else ZExt w e
sext w e = if eqW w (widthOf e) then e else SExt w e

-- | A register read at an operation's size, and at an access's.
rd :: Sf -> Rn -> Expr
rd sf = rdW (wOf sf)

rdW :: W -> Rn -> Expr
rdW w ZR = cnst w 0
rdW w r  = low w (RegE (x64 r))

-- | A result: the whole X register, whatever the size.
set :: Rn -> Expr -> [Write]
set ZR _ = []
set r e  = [ToReg (x64 r) (zext W64 e)]

-- | What a load gives.
loaded :: Rn -> Expr -> Write
loaded ZR e = ToReg unused (zext W64 e)
loaded r e  = ToReg (x64 r) (zext W64 e)

-- ---------------------------------------------------------------------------
-- Conditions and flags

condE :: Cond -> Expr
condE c = case c of
  CEq -> RegE ccEQ
  CNe -> Not (RegE ccEQ)
  CCs -> RegE ccCS
  CCc -> Not (RegE ccCS)
  CMi -> RegE ccMI
  CPl -> Not (RegE ccMI)
  CVs -> RegE ccVS
  CVc -> Not (RegE ccVS)
  CHi -> RegE ccHI
  CLs -> Not (RegE ccHI)
  CGe -> Not (RegE ccLT)
  CLt -> RegE ccLT
  CGt -> Not (RegE ccLE)
  CLe -> RegE ccLE
  CAl -> cnst W1 1
  CNv -> cnst W1 1

-- | A logical result: C and V are cleared.
logicE :: Expr -> ResE
logicE v = MkResE v (fromZNCV (zeroB v) (negB v) (cnst W1 0) (cnst W1 0))

-- | The flags where the condition holds, and the constant ones (N, Z, C, V
-- from bit 3 down) where it does not. A condition whose constant is 0 is then
-- @c && flag@, one whose constant is 1 @!c || flag@, as C writes it.
elseFlags :: Expr -> FlagsE -> Integer -> FlagsE
elseFlags c (MkFlagsE eq cs mi vs hi lt le) nzcv =
  MkFlagsE (to eq z) (to cs cy) (to mi n) (to vs v) (to hi (cy && not z)) (to lt (n /= v)) (to le (z || n /= v))
  where
    n = odd (nzcv `div` 8)
    z = odd (nzcv `div` 4)
    cy = odd (nzcv `div` 2)
    v = odd nzcv
    to f k = if k then Logic LOr (Not c) f else Logic LAnd c f

-- | A result to a register, with its flags or without.
put :: Bool -> Rn -> ResE -> [Write]
put f d r = (if f then flagWrites (reFlags r) else []) ++ set d (reVal r)

-- ---------------------------------------------------------------------------
-- Values

-- | By a constant less than the width.
shifted :: ShiftK -> Expr -> Integer -> Expr
shifted k x n
  | n == 0    = x
  | otherwise = case k of
      Lsl -> Shift Shl x (kOf x n)
      Lsr -> Shift Shr x (kOf x n)
      Asr -> Shift Sar x (kOf x n)
      Ror -> rotB x (kOf x n) (kOf x (bits (widthOf x) - n))

-- | By a register: the count is taken modulo the width.
shiftedBy :: ShiftK -> Expr -> Expr -> Expr
shiftedBy k x m = case k of
  Lsl -> Shift Shl x n
  Lsr -> Shift Shr x n
  Asr -> Shift Sar x n
  Ror -> rotB x n (Bin Sub (kOf x (bits (widthOf x))) n)
  where n = lowB (if eqW (widthOf x) W32 then 5 else 6) m

-- | A register extended from its low bits, to this width.
extended :: W -> ExtK -> Rn -> Expr
extended w k r = case k of
  Uxtb -> zext w (rdW W8 r)
  Uxth -> zext w (rdW W16 r)
  Uxtw -> zext w (rdW W32 r)
  Uxtx -> rdW w r
  Sxtb -> sext w (rdW W8 r)
  Sxth -> sext w (rdW W16 r)
  Sxtw -> sext w (rdW W32 r)
  Sxtx -> rdW w r

-- | The n bits from bit o on as a signed number, times 2^up.
signedField :: Integer -> Integer -> Integer -> Expr -> Expr
signedField o n up x = case [ v | v <- [W8, W16, W32], bits v == n, n < w ] of
  v : _ -> shifted Lsl (signW v (shifted Lsr x o)) up
  []    -> shifted Lsl (shifted Asr (shifted Lsl x (w - o - n)) (w - n)) up
  where w = bits (widthOf x)

-- | SBFM, BFM and UBFM: from bit r on, or to bit w - r on.
field :: FieldK -> Expr -> Expr -> Integer -> Integer -> Expr
field k old x r s
  | s >= r    = case k of
      Ubfm | s == w - 1 -> shifted Lsr x r
           | otherwise  -> if r == 0 then lowB n x else fieldB r n x
      Sbfm -> signedField r n 0 x
      Bfm  -> if n == w then x else insertB 0 n (shifted Lsr x r) old
  | otherwise = case k of
      Ubfm | s + 1 == r -> shifted Lsl x (w - r)
           | otherwise  -> shifted Lsl (lowB (s + 1) x) (w - r)
      Sbfm -> signedField 0 (s + 1) (w - r) x
      Bfm  -> insertB (w - r) (s + 1) x old
  where
    w = bits (widthOf x)
    n = s - r + 1

-- | UDIV and SDIV: 0 by 0, and the least number by -1 is itself. (The IR
-- gives these no value.)
unsignedQuotient, signedQuotient :: Expr -> Expr -> Expr
unsignedQuotient a b = Sel (zeroB b) (kOf a 0) (Bin UDiv a b)
signedQuotient a b = Sel (zeroB b) (kOf a 0) (Sel (Rel Eq b (kOf b (-1))) (Bin Sub (kOf a 0) a) (Bin SDiv a b))

-- | The bytes of a value, each to the place the function gives.
bytesTo :: (Integer -> Integer) -> Expr -> Expr
bytesTo to x = foldr1 (Bin Or) [ shifted Lsl (fieldB (8 * i) 8 x) (8 * to i) | i <- [0 .. bits (widthOf x) `div` 8 - 1] ]

-- | Each two neighbouring groups of n bits change places.
swapped :: Integer -> Expr -> Expr
swapped n x = Bin Or (Bin And (Shift Shr x (kOf x n)) m) (Shift Shl (Bin And x m) (kOf x n))
  where
    w = bits (widthOf x)
    m = kOf x (sum [ (2 ^ n - 1) * 2 ^ (2 * n * i) | i <- [0 .. w `div` (2 * n) - 1] ])

-- | How many bits after the sign are equal to it.
signBits :: Expr -> Expr
signBits x = Bin Sub (Un U.Clz (Bin Xor x (Shift Sar x (kOf x 1)))) (kOf x 1)

logic :: LogK -> Expr -> Expr -> Expr
logic k a b = case k of
  OAnd  -> Bin And a b
  OOrr  -> Bin Or a b
  OEor  -> Bin Xor a b
  OAnds -> Bin And a b

arith :: AddSub -> Expr -> Expr -> ResE
arith OAdd = addE
arith OSub = subE

plus :: Expr -> Integer -> Expr
plus e k
  | k > 0     = Bin Add e (kOf e k)
  | k < 0     = Bin Sub e (kOf e (negate k))
  | otherwise = e

-- ---------------------------------------------------------------------------
-- Instructions

-- | What an instruction does: writes, all at once; or statements in order.
data Does = Writes [Write] | Stmts [Stmt]

-- | The instruction at an address, with the constant that one which loads
-- from near the code loads, where the image has it.
lift :: Word64 -> Maybe Integer -> Insn -> [Stmt]
lift a lit i = case does a lit i of
  Writes ws -> together (: []) temp ws
  Stmts ss  -> ss

does :: Word64 -> Maybe Integer -> Insn -> Does
does a lit i = case i of
  Udf _ -> trap
  Adr d off  -> Writes (set d (cnst W64 (here off)))
  Adrp d off -> Writes (set d (cnst W64 (pc - pc `mod` 4096 + off)))

  AddSubImm sf op f d n v sh ->
    Writes (put f d (if v == 0 && not f then plain (rd sf n) else arith op (rd sf n) (cnst (wOf sf) (if sh then 4096 * v else v))))
  LogImm sf k d n m -> Writes (put (k == OAnds) d (logicE (combined k n (rd sf n) (cnst (wOf sf) m))))
  MoveWide sf k d v sh -> Writes (set d (case k of
    MovZ -> cnst (wOf sf) (v * 2 ^ sh)
    MovN -> cnst (wOf sf) (-1 - v * 2 ^ sh)
    MovK -> insertB sh 16 (cnst (wOf sf) v) (rd sf d)))
  Bitfield sf k d n r s -> Writes (set d (field k (rd sf d) (rd sf n) r s))
  Extract sf d n m lsb -> Writes (set d (if lsb == 0 then rd sf m
    else Bin Or (shifted Lsr (rd sf m) lsb) (shifted Lsl (rd sf n) (bitsOfSf sf - lsb))))

  LogShift sf k inv d n m sk s ->
    let v = shifted sk (rd sf m) s
    in Writes (put (k == OAnds) d (logicE (combined k n (rd sf n) (if inv then Un Inv v else v))))
  AddSubShift sf op f d n m sk s -> Writes (put f d (arith op (rd sf n) (shifted sk (rd sf m) s)))
  AddSubExt sf op f d n m k s -> Writes (put f d (arith op (rd sf n) (shifted Lsl (extended (wOf sf) k m) s)))
  AddSubCarry sf OAdd f d n m -> Writes (put f d (adcE (rd sf n) (rd sf m)))
  AddSubCarry sf OSub f d n m -> Writes (put f d (sbcE (rd sf n) (rd sf m)))
  CondCmp sf op n o nzcv c ->
    let b = case o of
          ByReg m -> rd sf m
          ByImm v -> cnst (wOf sf) v
    in Writes (flagWrites (elseFlags (condE c) (reFlags (arith op (rd sf n) b)) nzcv))
  CondSel sf k d n m c -> Writes (set d (case k of
    Csel  -> Sel (condE c) (rd sf n) (rd sf m)
    -- (cset: the truth value itself)
    Csinc | n == ZR, m == ZR -> ZExt (wOf sf) (Not (condE c))
    Csinc -> Sel (condE c) (rd sf n) (plus (rd sf m) 1)
    Csinv | m == ZR -> Sel (condE c) (rd sf n) (cnst (wOf sf) (-1))
    Csinv -> Sel (condE c) (rd sf n) (Un Inv (rd sf m))
    Csneg -> Sel (condE c) (rd sf n) (Bin Sub (cnst (wOf sf) 0) (rd sf m))))
  Dp2 sf k d n m -> Writes (set d (case k of
    Udiv -> unsignedQuotient (rd sf n) (rd sf m)
    Sdiv -> signedQuotient (rd sf n) (rd sf m)
    Lslv -> shiftedBy Lsl (rd sf n) (rd sf m)
    Lsrv -> shiftedBy Lsr (rd sf n) (rd sf m)
    Asrv -> shiftedBy Asr (rd sf n) (rd sf m)
    Rorv -> shiftedBy Ror (rd sf n) (rd sf m)))
  Crc32 _ _ _ n m -> todo [n, m]
  Dp1 sf k d n -> case k of
    -- (in steps: as one expression each step would double it)
    Rbit -> let t = turned (wOf sf)
                steps = takeWhile (> 0) (iterate (`div` 2) (bitsOfSf sf `div` 2))
            in Stmts ([ Assign t (swapped w x) | (w, x) <- zip steps (rd sf n : repeat (RegE t)) ]
                      ++ together (: []) temp (set d (RegE t)))
    Rev16  -> Writes (set d (swapped 8 (rd sf n)))
    Rev32  -> Writes (set d (bytesTo (`xor` 3) (rd sf n)))
    RevAll -> Writes (set d (bytesTo (bitsOfSf sf `div` 8 - 1 -) (rd sf n)))
    Clz    -> Writes (set d (Un U.Clz (rd sf n)))
    Cls    -> Writes (set d (signBits (rd sf n)))
  MulAdd sf op d n m r -> Writes (set d (accumulated op r (rd sf r) (Bin Mul (rd sf n) (rd sf m))))
  MulAddLong s op d n m r ->
    let wide x = if s then SExt W64 (rd S32 x) else ZExt W64 (rd S32 x)
    in Writes (set d (accumulated op r (rd S64 r) (Bin Mul (wide n) (wide m))))
  MulHigh s d n m -> Writes (set d (Bin (if s then SMulHi else UMulHi) (rd S64 n) (rd S64 m)))

  BCond CAl off -> Stmts [Goto (here off)]
  BCond CNv off -> Stmts [Goto (here off)]
  BCond c off   -> Stmts [IfGoto (condE c) (here off)]
  BImm off      -> Stmts [Goto (here off)]
  BlImm off     -> Stmts [Call (cnst W64 (here off)) (Std []) [] []]
  CmpBranch sf nz t off -> Stmts [IfGoto (Rel (if nz then Ne else Eq) (rd sf t) (cnst (wOf sf) 0)) (here off)]
  -- (the highest bit is the sign)
  TestBranch nz t b off
    | b == 31   -> Stmts [IfGoto (Rel (if nz then Lt else Ge) (rd S32 t) (cnst W32 0)) (here off)]
    | b == 63   -> Stmts [IfGoto (Rel (if nz then Lt else Ge) (rd S64 t) (cnst W64 0)) (here off)]
    | otherwise -> let sf = if b < 32 then S32 else S64
                   in Stmts [IfGoto (Rel (if nz then Ne else Eq) (Bin And (rd sf t) (cnst (wOf sf) (2 ^ b))) (cnst (wOf sf) 0)) (here off)]
  Br n    -> jump n
  Blr n   -> Stmts [Call (rd S64 n) (Std []) [] []]
  RetTo n -> jump n
  Eret    -> Stmts [Todo said ReadsAny, Ret]
  Drps    -> Stmts [Todo said ReadsAny, Ret]

  Exc k _ -> case k of
    Brk   -> trap
    -- (to another program, or a debugger, which gives results)
    Svc   -> other
    Hvc   -> other
    Smc   -> other
    Hlt   -> other
    Dcps1 -> other
    Dcps2 -> other
    Dcps3 -> other
  Hint n -> if n `elem` [1 .. 5] then asm else Writes []
  Barrier _ _ -> asm
  MsrImm _ _ _ -> asm
  Sys _ _ _ _ _ t -> todo [t]
  Mrs t r
    | r == nzcvReg    -> Writes (set t (foldr1 (Bin Or) [ shifted Lsl (ZExt W64 (RegE f)) b | (f, b) <- [(ccMI, 31), (ccEQ, 30), (ccCS, 29), (ccVS, 28)] ]))
    | r == tpidrReg   -> Writes (set t (RegE tpidr))
    | r == tpidrroReg -> Writes (set t (RegE tpidrro))
    | otherwise       -> todo []
  Msr r t
    | r == nzcvReg  -> let b n = bitB (rd S64 t) (cnst W64 n) in Writes (flagWrites (fromZNCV (b 30) (b 31) (b 29) (b 28)))
    | r == tpidrReg -> Writes [ToReg tpidr (rd S64 t)]
    | otherwise     -> todo [t]

  Ldst k t n at -> Writes (at' n at (sizeOf k) (\ea -> [case k of
    Load s     -> loaded t (MemE (wSz s) ea)
    LoadS s sf -> loaded t (SExt (wOf sf) (MemE (wSz s) ea))
    Store s    -> ToMem ea (rdW (wSz s) t)]))
  Prfm _ _ _ -> Writes []
  LoadLit k t off -> Writes [loaded t (case k of
    LitW  -> constant W32 off
    LitX  -> constant W64 off
    LitSw -> SExt W64 (constant W32 off))]
  PrfmLit _ _ -> Writes []
  Pair k t t2 n off at ->
    let w = if k `elem` [LdpX, StpX] then W64 else W32
        -- each access from the base as it was
        two ea = let eas = [ea, plus ea (bits w `div` 8)] in case k of
          LdpW  -> zipWith (\r e -> loaded r (MemE w e)) [t, t2] eas
          LdpX  -> zipWith (\r e -> loaded r (MemE w e)) [t, t2] eas
          LdpSw -> zipWith (\r e -> loaded r (SExt W64 (MemE w e))) [t, t2] eas
          StpW  -> zipWith (\r e -> ToMem e (rdW w r)) [t, t2] eas
          StpX  -> zipWith (\r e -> ToMem e (rdW w r)) [t, t2] eas
    in Writes (at' n (case at of
         PairNt   -> Scaled off
         PairOff  -> Scaled off
         PairPost -> Post off
         PairPre  -> Pre off) SzX two)
  LoadAcq _ _ n -> todo [n]
  StoreRel _ t n -> todo [t, n]
  LoadEx _ _ _ n -> todo [n]
  StoreEx _ _ _ t n -> todo [t, n]
  LoadExPair _ _ _ _ n -> todo [n]
  StoreExPair _ _ _ t t2 n -> todo [t, t2, n]
  where
    pc = toInteger a
    here off = (pc + off) `mod` 2 ^ (64 :: Integer)
    said = render a i
    plain e = MkResE e (reFlags (logicE e))
    -- (orr of the zero register is how a register is copied)
    combined k n x y = if k == OOrr && n == ZR then y else logic k x y
    accumulated op r x p = case op of
      OAdd -> if r == ZR then p else Bin Add x p
      OSub -> Bin Sub x p
    -- an access, and the base changed
    at' n at s acc = case at of
      Scaled off   -> acc (plus (rd S64 n) off)
      Unscaled off -> acc (plus (rd S64 n) off)
      Unpriv off   -> acc (plus (rd S64 n) off)
      Post off     -> acc (rd S64 n) ++ set n (plus (rd S64 n) off)
      Pre off      -> acc (plus (rd S64 n) off) ++ set n (plus (rd S64 n) off)
      Index m k sc -> acc (Bin Add (rd S64 n) (shifted Lsl (extended W64 k m) (if sc then shiftOf s else 0)))
    shiftOf s = toInteger (length (takeWhile (< bytesOf s) (iterate (* 2) 1)))
    sizeOf k = case k of
      Load s    -> s
      LoadS s _ -> s
      Store s   -> s
    constant w off = maybe (MemE w (cnst W64 (here off))) (cnst w) lit
    jump n
      | n == X30  = Stmts [Ret]
      -- a call in the place of the last one: its results are this function's
      | otherwise = Stmts [Call (rd S64 n) (Std []) [] [], Ret]
    trap = Stmts [Comment said, Intrinsic "__builtin_trap()", Ret]
    other = Stmts [Todo said ReadsAny]
    todo rs = Stmts [Todo said (ReadsRegs [ x64 r | r <- nub rs, r /= ZR ])]
    -- one without operands, as it is
    asm = Stmts [Intrinsic ("__asm__ volatile (\"" ++ said ++ "\" ::: \"memory\")")]

-- | System registers, as 'Mrs' has them.
nzcvReg, tpidrReg, tpidrroReg :: Integer
nzcvReg = 0xDA10
tpidrReg = 0xDE82
tpidrroReg = 0xDE83

-- ---------------------------------------------------------------------------
-- The calling convention

-- | AAPCS64: arguments in x0 to x7 and v0 to v7, x8 the address of a result
-- in memory; results in x0, x1 and v0. x19 to x29 and sp are kept, and the
-- low 64 bits of v8 to v15.
--
-- The vector registers are halves: the low one, named as the double in it,
-- and the high one; and each is two parts, so that a single is a register of
-- its own. (Nothing lifted reads them yet.)
regModel :: RegModel
regModel = RegModel
  { rmViews      = views (concat [ [ (d n, [s n "", s n "s1"]), (vh n, [s n "s2", s n "s3"]) ] | n <- vs ])
  , rmVirtual    = ("cc." `isPrefixOf`)
  , rmModes      = []
  , rmModesAtCalls = []
  , rmArgRegs    = integers ++ ["x8"] ++ concat floats
  , rmRareArgs   = "x8" : concat floats
  , rmPair       = Nothing                 -- (x1:x0 is wider than any type in the C)
  , rmFloatReg   = (`elem` concat floats)
  , rmCallerSave = map nameX (take 19 allX) ++ ["x30", "unused"] ++ map name ([turned W32, turned W64] ++ temps ++ flagRegs)
                   ++ concat [ d n : s n "" : s n "s1" : high n | n <- vs, n < 8 || n > 15 ] ++ concat [ high n | n <- [8 .. 15] ]
  , rmRetRegs    = ["x0", "x1", d 0]
  , rmRareRets   = []
  , rmArgOrder   = [map (: []) integers, floats]
  , rmRegs       = T.regFile (map regB (map x64 (SP : allX) ++ [unused, turned W32, turned W64, tpidr, tpidrro] ++ temps ++ flagRegs)
                              ++ concat [ T.SomeReg (T.reg (d n) :: T.Reg 'T.W64) : T.SomeReg (T.reg (vh n) :: T.Reg 'T.W64)
                                          : [ T.SomeReg (T.reg (s n e) :: T.Reg 'T.W32) | e <- ["", "s1", "s2", "s3"] ] | n <- vs ])
  , rmSP         = Just "sp"
  , rmStackDown  = True
  , rmLinkReg    = Just "x30"
  , rmControl    = \r -> if r `elem` map name [tpidr, tpidrro] then Just (Accessors ("fw_" ++ r ++ "()") ("fw_set_" ++ r)) else Nothing
  , rmDeclares   = \used -> concat
      [ [ "static inline uint64_t fw_" ++ r ++ "(void) { uint64_t v; __asm__ volatile (\"mrs %0, " ++ r ++ "\" : \"=r\" (v)); return v; }" | used ("fw_" ++ r) ]
        ++ [ "static inline void fw_set_" ++ r ++ "(uint64_t v) { __asm__ volatile (\"msr " ++ r ++ ", %0\" :: \"r\" (v)); }" | used ("fw_set_" ++ r) ]
      | r <- map name [tpidr, tpidrro] ]
  , rmDevice     = const Nothing
  , rmHandler    = Nothing
  , rmCodeBits   = 0
  , rmCodePtr    = const Nothing
  , rmCallPush   = 0
  , rmMemSym     = \k _ -> if k >= 0x400000 && k < 0x80000000 then Just (MemVar ("g_" ++ showHex k "")) else Nothing
  , rmPtrSym     = const Nothing
  , rmAddrBits   = 64
  , rmIntBits    = 32
  , rmPointerArgs = []
  }
  where
    vs = [0 .. 31] :: [Int]
    d, vh :: Int -> String
    d n = 'd' : show n
    vh n = "v" ++ show n ++ "h"
    s :: Int -> String -> String
    s n e = "s" ++ show n ++ e
    high n = [vh n, s n "s2", s n "s3"]
    integers = map nameX (take 8 allX)
    floats = [ [d n, s n ""] | n <- [0 .. 7] ]
    name (MkReg n _) = n
