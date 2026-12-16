-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds #-}
-- | C28x instruction semantics: lift a decoded 'Instruction' into the
-- width-typed IR ("Disasm.IR.Typed"). Demand-driven — only modelled
-- instructions lift; everything else becomes a 'Todo' hole so the output
-- never pretends to understand what it does not. Dispatch is on the
-- SPRU430 syntax (carried in 'insnComment'), which names the exact
-- encoding.
--
-- Covers data movement, ALU, multiplier, byte access, compares/branches
-- (incl. BANZ), calls and returns over all AMODE=0 loc16/loc32 addressing
-- modes (see "Disasm.ISA.C28x.Loc"). Flags are modelled as virtual
-- registers (cmp.w/cmp.lhs/cmp.rhs for N and Z, cmp.c for C, cmp.tc for TC), as are the mode
-- bits that change meaning (DP page, SXM, PM); their widths are in
-- "Disasm.ISA.C28x.Regs". 'regModel' tells the CPU-agnostic passes about
-- register overlap and the calling convention.
module Disasm.ISA.C28x.Sem
  ( semantics
  , liftInsn
  , liftT
  , repeated
  , regModel
  ) where

import           Data.Char (isDigit)
import           Data.List (intercalate, stripPrefix)
import qualified Data.Map.Strict as M
import           Data.Maybe (fromMaybe)
import           Data.Word (Word16)
import           Disasm.Core
  ( Instruction(insnAddr, insnComment, insnMnemonic, insnOps, insnRaw, insnUnits)
  , Operand(Field)
  , Semantics
  , mkSemantics
  , semLift
  )
import           Disasm.IR
  ( RegModel
        ( RegModel, rmAddrBits, rmArgRegs, rmArgsPositional, rmCallerSave, rmCallPush, rmCodeBits,
          rmCodePtr, rmIO, rmLinkReg, rmMemSym, rmModes, rmModesAtCalls, rmPtrSym, rmRareArgs,
          rmRegs, rmRetRegs, rmSP, rmStackDown, rmViews, rmVirtual )
  )
import qualified Disasm.IR as L
import           Disasm.IR.Lower (lowerStmt)
import           Disasm.IR.Typed
  ( BinOp(Add, And, Mul, Or, Sub, UDiv, UMod, Xor)
  , Conv(Own)
  , Expr(Bin, MemE, Not, RegE, Rel, Sel, SExt, Shift, Trunc, Un, Unk, ZExt)
  , KnownW
  , Reads(ReadsAny, ReadsRegs)
  , Reg(regName)
  , RelOp(Eq, Gt, Lt, Ne, UGe, ULt)
  , ShOp(Sar, Shl, Shr)
  , SomeExpr(SomeExpr)
  , SomeReg(SomeReg)
  , Stmt(Call, Goto, IfGoto, Intrinsic, Ret, Set, Store, Switch, Todo)
  , UnOp(Inv, Neg)
  , W(W1, W16, W32, W64, W8)
  , bit0
  , bitsW
  , cnst
  , regFile
  , std
  , subExprs
  , widthOf
  )
import           Disasm.ISA.C28x.Cond (condExpr, isUnconditional)
import qualified Disasm.ISA.C28x.F2806x as Chip
import           Disasm.ISA.C28x.Loc
  ( Loc(LMem, LReg)
  , LocDecode(locPost, locPre, locRef)
  , decodeLoc16
  , decodeLoc32
  , locRValue
  , locStore
  )
import qualified Disasm.ISA.C28x.Op as Op
import           Disasm.ISA.C28x.Pattern (Pattern(patOp, patSyntax))
import           Disasm.ISA.C28x.Regs
  ( acc
  , ar
  , cf
  , cfNew
  , cmpL
  , cmpQ
  , cmpR
  , cmpW
  , dp
  , ier
  , ifr
  , p
  , pm
  , r16
  , r32
  , rb
  , registers
  , rh
  , rpc
  , sp
  , st1
  , stf
  , sxm
  , t
  , tc
  , xar
  , xt
  )
import           Disasm.ISA.C28x.Tables (patterns)

-- | The C28x plugin's decompiler support.
semantics :: Semantics
semantics = mkSemantics liftT regModel

-- | The legacy (64-bit-pattern) lifter the decompiler uses today.
liftInsn :: Instruction -> [L.Stmt]
liftInsn = map lowerStmt . semLift semantics

type E16 = Expr 'W16
type E32 = Expr 'W32

k16 :: Integer -> E16
k16 = cnst

k32 :: Integer -> E32
k32 = cnst

-- | The table's encoding of a decoded instruction, by its syntax (every
-- decoded instruction comes from a row; a placeholder has none). Lifter
-- cases match 'Op' constructors, so a case for an encoding the table does
-- not have does not compile.
opOf :: String -> Maybe Op.Op
opOf s = M.lookup s opBySyntax

opBySyntax :: M.Map String Op.Op
opBySyntax = M.fromList [ (patSyntax pt, patOp pt) | pt <- patterns ]

-- | Lift one instruction to zero or more IR statements.
liftT :: Instruction -> [Stmt]
liftT insn = case opOf syntax of
  -- page register -------------------------------------------------------
  Just Op.MOVW_DP_K16bit   -> [Set dp (k16 (f "C"))]

  -- moves into loc16 (N and Z only if it is AH or AL) -----------------
  Just Op.MOV_loc16_K0     -> move16 (k16 0)
  Just Op.MOV_loc16_K16bit -> move16 (k16 (f "C"))
  Just Op.MOV_loc16_AX     -> move16 axE
  Just Op.MOV_loc16_ARn    -> move16 (RegE (ar (f "n")))
  Just Op.MOV_loc16_T      -> move16 (RegE t)
  Just Op.MOV_loc16_P      -> move16 (Trunc shiftedP)
  Just Op.MOVH_loc16_P     -> move16 (high shiftedP)
  Just Op.MOV_loc16_IER    -> move16 (RegE ier)
  -- the high / low word of ACC << n. SHF = n-1 is inferred (SPRU430 does
  -- not spell it out; it matches the #1..16 forms).
  Just Op.MOVH_loc16_ACC_Shl_1 -> move16 (high (Shift Shl accE (k32 1)))
  Just Op.MOVH_loc16_ACC_Shl_2_8 -> move16 (high (Shift Shl accE (k32 (f "SHF" + 1))))
  Just Op.MOV_loc16_ACC_Shl_1 -> move16 (Trunc (Shift Shl accE (k32 1)))
  Just Op.MOV_loc16_ACC_Shl_2_8 -> move16 (Trunc (Shift Shl accE (k32 (f "SHF" + 1))))
  Just Op.MOV_loc16_Ind_0_Colon_16bit -> move16 (MemE (k32 (f "C")))
  Just Op.MOV_Ind_0_Colon_16bit_loc16 -> load16 (\v -> [Store (k32 (f "C")) v])
  Just Op.MOVB_loc16_K8bit_COND | Just ss <- moveIf d16 1 (flagsAX d16) (k16 (f "C")) -> ss
  Just Op.MOV_loc16_AX_COND | Just ss <- moveIf d16 1 (flagsAX d16) axE -> ss
  Just Op.MOVL_loc32_ACC_COND | Just ss <- moveIf d32 2 (flagsACC d32) accE -> ss

  -- read-modify-write on loc16 and loc32: N, Z (and C) from the result
  Just Op.AND_loc16_AX     -> rmw16 logic2 And axE
  Just Op.OR_loc16_AX      -> rmw16 logic2 Or axE
  Just Op.XOR_loc16_AX     -> rmw16 logic2 Xor axE
  Just Op.AND_loc16_K16bitSigned -> rmw16 logic2 And (k16 (f "C"))
  Just Op.OR_loc16_K16bit  -> rmw16 logic2 Or (k16 (f "C"))
  Just Op.XOR_loc16_K16bit -> rmw16 logic2 Xor (k16 (f "C"))
  Just Op.ADD_loc16_AX     -> rmw16 arith2 Add axE
  Just Op.SUB_loc16_AX     -> rmw16 arith2 Sub axE
  Just Op.SUBR_loc16_AX    -> rmw16 (\o v a -> arith2 o a v) Sub axE
  Just Op.INC_loc16        -> rmw16 arith2 Add (k16 1)
  Just Op.DEC_loc16        -> rmw16 arith2 Sub (k16 1)
  Just Op.ADD_loc16_K16bitSigned -> rmw16 (\_ v c -> (fst (arith2 Add v c), addSigned16 v (f "C"))) Add (k16 (f "C"))
  Just Op.ADDL_loc32_ACC   -> rmw32 arith2 Add accE
  Just Op.SUBL_loc32_ACC   -> rmw32 arith2 Sub accE
  Just Op.SUBRL_loc32_ACC  -> rmw32 (\o v a -> arith2 o a v) Sub accE
  Just Op.TCLR_loc16_Kbit  -> testAnd (Bin And rval16 (k16 (0xFFFF - 2 ^ f "B")))
  Just Op.TSET_loc16_K16bit -> testAnd (Bin Or rval16 (k16 (2 ^ f "B")))

  -- AX <- ... ----------------------------------------------------------
  Just Op.MOV_AX_loc16     -> load16 (setAX . keepC)
  Just Op.MOVB_AX_K8bit    -> setAX (keepC (k16 (f "C")))
  Just Op.ANDB_AX_K8bit    -> setAX (logic2 And axE (k16 (f "C")))
  Just Op.ORB_AX_K8bit     -> setAX (logic2 Or axE (k16 (f "C")))
  Just Op.XORB_AX_K8bit    -> setAX (logic2 Xor axE (k16 (f "C")))
  Just Op.AND_AX_loc16     -> load16 (setAX . logic2 And axE)
  Just Op.OR_AX_loc16      -> load16 (setAX . logic2 Or axE)
  Just Op.XOR_AX_loc16     -> load16 (setAX . logic2 Xor axE)
  Just Op.AND_AX_loc16_K16bit -> load16 (\v -> setAX (logic2 And v (k16 (f "C"))))
  Just Op.NOT_AX           -> setAX (keepC (Un Inv axE))
  Just Op.ADD_AX_loc16     -> load16 (setAX . arith2 Add axE)
  Just Op.SUB_AX_loc16     -> load16 (setAX . arith2 Sub axE)
  Just Op.ADDB_AX_K8bitSigned -> setAX (arith2 Add axE (s8imm (f "C")))
  Just Op.NEG_AX           -> setAX (Carry (Rel Eq axE (k16 0)), Un Neg axE)
  Just Op.LSR_AX_K1_16     -> setAX (shift2 Shr axE sh1)
  Just Op.LSL_AX_K1_16     -> setAX (shift2 Shl axE sh1)
  Just Op.ASR_AX_K1_16     -> setAX (shift2 Sar axE sh1)
  Just Op.LSR_AX_T         -> setAX (shift2 Shr axE (countT 15))
  Just Op.LSL_AX_T         -> setAX (shift2 Shl axE (countT 15))
  Just Op.ASR_AX_T         -> setAX (shift2 Sar axE (countT 15))
  Just Op.MAX_AX_loc16     -> load16 (\v -> nz16of axE v ++ [Set ax (Sel (Rel Lt axE v) v axE)])
  Just Op.MIN_AX_loc16     -> load16 (\v -> nz16of axE v ++ [Set ax (Sel (Rel Gt axE v) v axE)])

  -- bytes: *+XARn[offset] forms address bytes (odd offset = high byte)
  Just Op.MOVB_AX_LSB_loc16 -> byteLoad (setAX . keepC)
  Just Op.MOVB_AX_MSB_loc16 -> byteLoad (\b -> setAX (keepC (Bin Or (Bin And axE (k16 0xFF)) (Shift Shl b (k16 8)))))
  Just Op.MOVB_loc16_AX_LSB -> byteStore (Bin And axE (k16 0xFF))
  Just Op.MOVB_loc16_AX_MSB -> byteStore (Shift Shr axE (k16 8))

  -- ACC <- ... (a 16-bit operand is extended as SXM says, in "sxm") ----
  Just Op.MOVB_ACC_K8bit   -> setACC (keepC (k32 (f "C")))
  Just Op.MOVL_ACC_loc32   -> load32 (setACC . keepC)
  Just Op.MOVL_loc32_ACC   -> move32 accE
  Just Op.MOVU_ACC_loc16   -> load16 (setACC . keepC . ZExt)
  Just Op.MOV_ACC_loc16_Shl_K0 -> load16 (setACC . keepC . ext)
  Just Op.MOV_ACC_loc16_Shl_K1_15 -> load16 (setACC . keepC . shlK (f "SHFT") . ext)
  Just Op.MOV_ACC_loc16_Shl_K16 -> load16 (setACC . keepC . shlK 16 . ZExt)
  Just Op.MOV_ACC_loc16_Shl_T -> load16 (\v -> setACC (keepC (Shift Shl (ext v) (countT 15))))
  Just Op.MOV_ACC_K16bit_Shl_K0_15 -> setACC (keepC imm16)
  Just Op.MOVL_ACC_P_Shl_PM -> setACC (keepC shiftedP)
  Just Op.ADD_ACC_loc16_Shl_K0 -> load16 (setACC . arith2 Add accE . ext)
  Just Op.ADD_ACC_loc16_Shl_K1_15 -> load16 (setACC . arith2 Add accE . shlK (f "SHFT") . ext)
  Just Op.ADD_ACC_loc16_Shl_T -> load16 (\v -> setACC (arith2 Add accE (Shift Shl (ext v) (countT 15))))
  Just Op.ADD_ACC_K16bit_Shl_K0_15 -> setACC (arith2 Add accE imm16)
  Just Op.SUB_ACC_loc16_Shl_K0 -> load16 (setACC . arith2 Sub accE . ext)
  Just Op.SUB_ACC_loc16_Shl_K1_15 -> load16 (setACC . arith2 Sub accE . shlK (f "SHFT") . ext)
  Just Op.SUB_ACC_loc16_Shl_T -> load16 (\v -> setACC (arith2 Sub accE (Shift Shl (ext v) (countT 15))))
  Just Op.SUB_ACC_K16bit_Shl_K0_15 -> setACC (arith2 Sub accE imm16)
  -- shifted by 16, an addition can only set the carry, a subtraction only
  -- clear it
  Just Op.ADD_ACC_loc16_Shl_K16 -> load16 (\v ->
    let (c, r) = arith2 Add accE (shlK 16 (ZExt v)) in setACC (onCarry (Bin Or (RegE cf)) c, r))
  Just Op.SUB_ACC_loc16_Shl_K16 -> load16 (\v ->
    let (c, r) = arith2 Sub accE (shlK 16 (ZExt v)) in setACC (onCarry (Bin And (RegE cf)) c, r))
  Just Op.ADDL_ACC_P_Shl_PM -> setACC (arith2 Add accE shiftedP)
  Just Op.SUBL_ACC_P_Shl_PM -> setACC (arith2 Sub accE shiftedP)
  Just Op.ADDU_ACC_loc16   -> load16 (setACC . arith2 Add accE . ZExt)
  Just Op.SUBU_ACC_loc16   -> load16 (setACC . arith2 Sub accE . ZExt)
  Just Op.ADDB_ACC_K8bit   -> setACC (arith2 Add accE (k32 (f "C")))
  Just Op.SUBB_ACC_K8bit   -> setACC (arith2 Sub accE (k32 (f "C")))
  Just Op.ADDL_ACC_loc32   -> load32 (setACC . arith2 Add accE)
  Just Op.SUBL_ACC_loc32   -> load32 (setACC . arith2 Sub accE)
  Just Op.ADDUL_ACC_loc32  -> load32 (setACC . arith2 Add accE)
  Just Op.SUBUL_ACC_loc32  -> load32 (setACC . arith2 Sub accE)
  Just Op.ADDCL_ACC_loc32  -> load32 (setACC . addCarry)
  Just Op.ADDCU_ACC_loc16  -> load16 (setACC . addCarry . ZExt)
  Just Op.SUBBL_ACC_loc32  -> load32 (setACC . subBorrow)
  Just Op.SBBU_ACC_loc16   -> load16 (setACC . subBorrow . ZExt)
  Just Op.AND_ACC_loc16    -> load16 (setACC . logic2 And accE . ZExt)
  Just Op.OR_ACC_loc16     -> load16 (setACC . logic2 Or accE . ZExt)
  Just Op.XOR_ACC_loc16    -> load16 (setACC . logic2 Xor accE . ZExt)
  Just Op.AND_ACC_K16bit_Shl_K0_15 -> setACC (logic2 And accE (k32 (f "C" * 2 ^ f "SHFT")))
  Just Op.OR_ACC_K16bit_Shl_K0_15 -> setACC (logic2 Or accE (k32 (f "C" * 2 ^ f "SHFT")))
  Just Op.XOR_ACC_K16bit_Shl_K0_15 -> setACC (logic2 Xor accE (k32 (f "C" * 2 ^ f "SHFT")))
  Just Op.AND_ACC_K16bit_Shl_K16 -> setACC (logic2 And accE (k32 (f "C" * 0x10000)))
  Just Op.OR_ACC_K16bit_Shl_K16 -> setACC (logic2 Or accE (k32 (f "C" * 0x10000)))
  Just Op.XOR_ACC_K16bit_Shl_K16 -> setACC (logic2 Xor accE (k32 (f "C" * 0x10000)))
  Just Op.NOT_ACC          -> setACC (keepC (Un Inv accE))
  Just Op.NEG_ACC          -> setACC (Carry (Rel Eq accE (k32 0)), Un Neg accE)
  Just Op.ABS_ACC          -> setACC (Carry (cnst 0), absACC)
  Just Op.ABSTC_ACC        -> Set tc (Bin Xor (RegE tc) (Rel Lt accE (k32 0))) : setACC (Carry (cnst 0), absACC)
  Just Op.NEGTC_ACC        -> setACC ( Carry (Sel (RegE tc) (Rel Eq accE (k32 0)) (RegE cf))
                                     , Sel (RegE tc) (Un Neg accE) accE )
  Just Op.LSL_ACC_K1_16    -> setACC (shift2 Shl accE sh1)
  Just Op.LSL_ACC_T        -> setACC (shift2 Shl accE (countT 15))
  Just Op.LSLL_ACC_T       -> setACC (shift2 Shl accE (countT 31))
  Just Op.LSRL_ACC_T       -> setACC (shift2 Shr accE (countT 31))
  Just Op.ASRL_ACC_T       -> setACC (shift2 Sar accE (countT 31))
  Just Op.SFR_ACC_K1_16    -> setACC (shiftSxm sh1)
  Just Op.SFR_ACC_T        -> setACC (shiftSxm (countT 15))
  Just Op.ROL_ACC          -> setACC ( Carry (Trunc (Shift Shr accE (k32 31)))
                                     , Bin Or (Shift Shl accE (k32 1)) (ZExt (RegE cf)) )
  Just Op.ROR_ACC          -> setACC ( Carry (Trunc accE)
                                     , Bin Or (Shift Shr accE (k32 1)) (Shift Shl (ZExt (RegE cf)) (k32 31)) )
  Just Op.MAXL_ACC_loc32   -> load32 (\v -> cmp32 accE v ++ [Set acc (Sel (Rel Lt accE v) v accE)])
  Just Op.MINL_ACC_loc32   -> load32 (\v -> cmp32 accE v ++ [Set acc (Sel (Rel Gt accE v) v accE)])

  -- the 64-bit ACC:P ----------------------------------------------------
  Just Op.LSR64_ACC_Colon_P_K1_16 -> shiftR64 Shr sh1
  Just Op.LSR64_ACC_Colon_P_T -> shiftR64 Shr (countT 63)
  Just Op.ASR64_ACC_Colon_P_K1_16 -> shiftR64 Sar sh1
  Just Op.ASR64_ACC_Colon_P_T -> shiftR64 Sar (countT 63)
  Just Op.LSL64_ACC_Colon_P_K1_16 -> shiftL64 sh1
  Just Op.LSL64_ACC_Colon_P_T -> shiftL64 (countT 63)
  Just Op.NEG64_ACC_Colon_P ->
    [ Set cf (Rel Eq accP (cnst 0)), Set acc (high64 (Un Neg accP)), Set p (Un Neg pE) ] ++ nzAccP
  Just Op.ZAPA             -> [Set acc (k32 0), Set p (k32 0)] ++ nz32 acc

  Just Op.SETC_SXM         -> [Set sxm (cnst 1)]
  Just Op.CLRC_SXM         -> [Set sxm (cnst 0)]
  Just Op.SETC_C           -> [Set cf (cnst 1)]
  Just Op.CLRC_C           -> [Set cf (cnst 0)]

  -- multiplier: T, P, XT; product shift mode tracked in virtual "pm"
  Just Op.MOV_T_loc16      -> load16 (\v -> [Set t v])
  Just Op.MOV_TL_K0        -> [Set xt (Bin And (RegE xt) (k32 0xFFFF0000))]
  Just Op.MOVX_TL_loc16    -> load16 (\v -> [Set xt (SExt v)])
  Just Op.MOVL_XT_loc32    -> load32 (\v -> [Set xt v])
  Just Op.MOVL_loc32_XT    -> move32 (RegE xt)
  Just Op.MOVL_P_loc32     -> load32 (\v -> [Set p v])
  Just Op.MOVL_loc32_P     -> move32 pE
  Just Op.MOVL_P_ACC       -> [Set p accE]
  Just Op.MOV_PH_loc16     -> load16 (\v -> [Set (r16 "PH") v])
  Just Op.MOV_PL_loc16     -> load16 (\v -> [Set (r16 "PL") v])
  Just Op.SPM_0            -> [Set pm (cnst 0)]
  Just Op.SPM_Plus_1       -> [Set pm (cnst 1)]
  Just Op.ADDUL_P_loc32    -> load32 (setP . arith2 Add pE)
  Just Op.SUBUL_P_loc32    -> load32 (setP . arith2 Sub pE)
  Just Op.MPY_ACC_T_loc16  -> load16 (setACC . keepC . Bin Mul (SExt (RegE t)) . SExt)
  Just Op.MPYU_ACC_T_loc16 -> load16 (setACC . keepC . Bin Mul (ZExt (RegE t)) . ZExt)
  Just Op.MPYXU_ACC_T_loc16 -> load16 (setACC . keepC . Bin Mul (SExt (RegE t)) . ZExt)
  Just Op.MPYB_ACC_T_K8bit -> setACC (keepC (Bin Mul (SExt (RegE t)) (k32 (f "C"))))
  Just Op.MPY_ACC_loc16_K16bit -> load16 (\v -> Set t v : setACC (keepC (Bin Mul (SExt (RegE t)) (SExt (k16 (f "C"))))))
  Just Op.MPY_P_loc16_K16bit -> load16 (\v -> [Set p (Bin Mul (SExt v) (SExt (k16 (f "C"))))])
  Just Op.MPY_P_T_loc16    -> load16 (\v -> [Set p (Bin Mul (SExt (RegE t)) (SExt v))])
  Just Op.MPYU_P_T_loc16   -> load16 (\v -> [Set p (Bin Mul (ZExt (RegE t)) (ZExt v))])
  Just Op.MPYXU_P_T_loc16  -> load16 (\v -> [Set p (Bin Mul (SExt (RegE t)) (ZExt v))])
  Just Op.MPYB_P_T_K8bit   -> [Set p (Bin Mul (SExt (RegE t)) (k32 (f "C")))]
  Just Op.IMPYL_ACC_XT_loc32 -> load32 (setACC . keepC . Bin Mul (RegE xt))
  -- Bits 0-37 of the product, shifted as PM says: the low 32 bits of it.
  -- Those are the same signed and unsigned. (The shifts right, PM < 0, are
  -- not lifted: 'pm' is never negative.)
  Just Op.IMPYL_P_XT_loc32   -> load32 (\v -> [Set p (lowProduct v)])
  Just Op.IMPYXUL_P_XT_loc32 -> load32 (\v -> [Set p (lowProduct v)])
  Just Op.IMPYAL_P_XT_loc32  -> load32 (\v -> nextP (lowProduct v) (arith2 Add accE pE))
  Just Op.IMPYSL_P_XT_loc32  -> load32 (\v -> nextP (lowProduct v) (arith2 Sub accE pE))
  -- the high 32 bits
  Just Op.QMPYL_ACC_XT_loc32 -> load32 (setACC . keepC . highProduct SExt SExt)
  Just Op.QMPYL_P_XT_loc32   -> load32 (\v -> [Set p (highProduct SExt SExt v)])
  Just Op.QMPYUL_P_XT_loc32  -> load32 (\v -> [Set p (highProduct ZExt ZExt v)])
  Just Op.QMPYXUL_P_XT_loc32 -> load32 (\v -> [Set p (highProduct SExt ZExt v)])
  Just Op.QMPYAL_P_XT_loc32  -> load32 (\v -> nextP (highProduct SExt SExt v) (arith2 Add accE shiftedP))
  Just Op.QMPYSL_P_XT_loc32  -> load32 (\v -> nextP (highProduct SExt SExt v) (arith2 Sub accE shiftedP))
  -- ACC takes the last product while the next one is made
  Just Op.MOVP_T_loc16     -> load16 (\v -> Set t v : setACC (keepC shiftedP))
  Just Op.MOVA_T_loc16     -> load16 (\v -> Set t v : setACC (arith2 Add accE shiftedP))
  Just Op.MOVS_T_loc16     -> load16 (\v -> Set t v : setACC (arith2 Sub accE shiftedP))
  Just Op.MPYA_P_T_loc16   -> load16 (\v -> nextP (Bin Mul (SExt (RegE t)) (SExt v)) (arith2 Add accE shiftedP))
  Just Op.MPYS_P_T_loc16   -> load16 (\v -> nextP (Bin Mul (SExt (RegE t)) (SExt v)) (arith2 Sub accE shiftedP))
  -- the second operand is at XAR7, which the first may not move
  Just op | op `elem` [Op.MAC_P_loc16_IndXAR7, Op.MAC_P_loc16_IndXAR7_Inc], not (any setsXar7 (locPre d16 ++ locPost d16)) ->
    load16 (\v -> Set t v : nextP (Bin Mul (SExt (RegE t)) (SExt (MemE (RegE (xar 7)) :: E16))) (arith2 Add accE shiftedP))
    ++ [ Set (xar 7) (Bin Add (RegE (xar 7)) (k32 1)) | op == Op.MAC_P_loc16_IndXAR7_Inc ]

  -- auxiliary registers and the stack pointer
  Just Op.MOVZ_AR0_5_loc16 -> load16 (\v -> [Set (xar (f "n")) (ZExt v)])
  Just Op.MOVZ_AR6_loc16   -> load16 (\v -> [Set (xar 6) (ZExt v)])
  Just Op.MOVZ_AR7_loc16   -> load16 (\v -> [Set (xar 7) (ZExt v)])
  Just Op.MOV_AR6_loc16    -> load16 (\v -> [Set (ar 6) v])
  Just Op.MOV_AR7_loc16    -> load16 (\v -> [Set (ar 7) v])
  Just Op.MOVB_AR6_K8bit   -> [Set (ar 6) (k16 (f "C"))]
  Just Op.MOVB_AR7_K8bit   -> [Set (ar 7) (k16 (f "C"))]
  Just Op.MOVB_XAR_5_K8bit -> [Set (xar (f "n")) (k32 (f "C"))]
  Just Op.MOVB_XAR6_K8bit  -> [Set (xar 6) (k32 (f "C"))]
  Just Op.MOVB_XAR7_K8bit  -> [Set (xar 7) (k32 (f "C"))]
  Just Op.ADDB_XARn_K7bit  -> [Set (xar (f "n")) (Bin Add (RegE (xar (f "n"))) (k32 (f "C")))]
  Just Op.SUBB_XARn_K7bit  -> [Set (xar (f "n")) (Bin Sub (RegE (xar (f "n"))) (k32 (f "C")))]
  Just Op.ADDB_SP_K7bit    -> [Set sp (Bin Add (RegE sp) (k16 (f "C")))]
  Just Op.SUBB_SP_K7bit    -> [Set sp (Bin Sub (RegE sp) (k16 (f "C")))]
  Just Op.NOP_Indind_ARPn  -> locPre d16 ++ locPost d16      -- pointer update only

  -- CPU control: no data effect, keep visible
  Just Op.EALLOW           -> [Intrinsic "EALLOW"]
  Just Op.EDIS             -> [Intrinsic "EDIS"]
  Just Op.DINT             -> [Intrinsic "DINT"]
  Just Op.EINT             -> [Intrinsic "EINT"]

  Just Op.MOVZ_DP_K10bit   -> [Set dp (k16 (f "C"))]
  Just Op.MOV_DP_K10bit    -> [Set dp (Bin Or (Bin And (RegE dp) (k16 0xFC00)) (k16 (f "C")))]

  -- compares: record operands in virtual regs for the next branch ------
  Just Op.CMPB_AX_K8bit    -> cmp16 axE (k16 (f "C"))
  Just Op.CMP_AX_loc16     -> load16 (cmp16 axE)
  Just Op.CMPL_ACC_loc32   -> load32 (cmp32 accE)
  Just Op.CMPL_ACC_P_Shl_PM -> cmp32 accE shiftedP
  Just Op.CMP_loc16_K16bitSigned -> load16 (\v -> cmp16 v (k16 (f "C")))
  Just Op.TEST_ACC         -> nz32 acc
  Just Op.TBIT_loc16_Kbit  -> load16 (\v -> [Set tc (Trunc (Shift Shr v (k16 (f "B"))))])
  Just Op.TBIT_loc16_T     -> load16 (\v -> [Set tc (Trunc (Shift Shr v (Bin Sub (k16 15) (countT 15))))])

  -- branches ------------------------------------------------------------
  Just Op.B_16bitOffset_COND -> branch (f "COND") targetWide
  Just Op.SB_8bitOffset_COND -> branch (f "COND") targetShort
  Just Op.BF_16bitOffset_COND -> branch (f "COND") targetWide
  Just Op.SBF_8bitOffset_EQ -> branch 0x1 targetShort
  Just Op.SBF_8bitOffset_NEQ -> branch 0x0 targetShort
  Just Op.SBF_8bitOffset_TC -> branch 0xD targetShort
  Just Op.SBF_8bitOffset_NTC -> branch 0xC targetShort
  Just Op.LB_22bit         -> [Goto (fromInteger (f "C"))]
  -- an indirect jump is a tail call through a pointer; to the return
  -- address an FFC left in XAR7 it is a return ('linkReturns')
  -- (one that a table was loaded for is a switch; the load left its index)
  Just Op.LB_IndXAR7
    | cases@(_ : _) <- [ fromInteger c | Field "case" c <- insnOps insn ] -> [Switch (RegE cmpQ) cases]
    | otherwise            -> [Call (RegE (xar 7)) std [] [], Ret]
  -- BANZ: branch if ARn != 0, then ARn-- regardless; after the decrement
  -- "old ARn != 0" is exactly "new ARn != 0xFFFF" (16-bit).
  Just Op.BANZ_16bitOffset_ARn_Dec ->
    let r = ar (f "n")
    in [Set r (Bin Sub (RegE r) (k16 1)), IfGoto (Rel Ne (RegE r) (k16 0xFFFF)) targetWide]
  Just Op.BAR_16bitOffset_ARn_ARm_EQ  -> [IfGoto (Rel Eq (RegE (ar (f "n"))) (RegE (ar (f "m")))) targetWide]
  Just Op.BAR_16bitOffset_ARn_ARm_NEQ -> [IfGoto (Rel Ne (RegE (ar (f "n"))) (RegE (ar (f "m")))) targetWide]

  -- calls (args are attached by the decompiler from 'regModel') ---------
  Just Op.LCR_K22bit       -> [Call (k32 (f "C")) std [] []]
  Just Op.LCR_IndXARn      -> [Call (RegE (xar (f "R"))) std [] []]
  Just Op.LC_22bit         -> [Call (k32 (f "C")) std [] []]
  Just Op.LC_IndXAR7       -> [Call (RegE (xar 7)) std [] []]
  -- FFC = fast call to run-time-support helpers (e.g. divide). Compiled
  -- code relies on DP surviving them (it reuses DP right after), so keep it.
  Just Op.FFC_XAR7_22bit   -> [Call (k32 (f "C")) (Own [SomeReg dp]) [] []]

  -- returns -------------------------------------------------------------
  Just Op.LRETR            -> [Ret]
  Just Op.LRET             -> [Ret]

  Just Op.AND_IER_K16bit   -> [Set ier (Bin And (RegE ier) (k16 (f "C")))]
  Just Op.AND_IFR_K16bit   -> [Set ifr (Bin And (RegE ifr) (k16 (f "C")))]
  Just Op.OR_IER_K16bit    -> [Set ier (Bin Or (RegE ier) (k16 (f "C")))]
  Just Op.OR_IFR_K16bit    -> [Set ifr (Bin Or (RegE ifr) (k16 (f "C")))]
  Just Op.MOV_IER_loc16    -> load16 (\v -> [Set ier v])
  -- FPU registers, as interrupt handlers save and restore them. The
  -- arithmetic is not decoded. A load into RaH also sets STF's number flags.
  Just Op.MOV32_mem32_RaH  -> store32 (RegE (rh (f "n")))
  Just Op.MOV32_RaH_mem32  -> load32 (\v -> [Set (rh (f "n")) v, Set stf (Unk "stf_of_load(STF)")])
  Just Op.MOV32_mem32_STF  -> store32 (RegE stf)
  Just Op.MOV32_STF_mem32  -> load32 (\v -> [Set stf v])
  -- 11 bits of which flags, 11 bits of their values
  Just Op.SETFLG_FLAG_VALUE ->
    let (which, value) = (f "C" `div` 0x800, f "C" `mod` 0x800)
    in [Set stf (Bin Or (Bin And (RegE stf) (k32 (0xFFFFFFFF - which))) (Bin And (k32 value) (k32 which)))]
  Just Op.PUSH_RB          -> store32' 0xBD (RegE rb)
  Just Op.POP_RB           -> load32' 0xBE (\v -> [Set rb v])
  -- the upper halves of XAR1 and XAR0, as one 32-bit word
  Just Op.PUSH_AR1H_Colon_AR0H ->
    store32' 0xBD (Bin Or (Bin And (RegE (xar 1)) (k32 0xFFFF0000)) (Shift Shr (RegE (xar 0)) (k32 16)))
  Just Op.POP_AR1H_Colon_AR0H -> load32' 0xBE (\v ->
    [ Set (xar 1) (Bin Or (Bin And (RegE (xar 1)) (k32 0xFFFF)) (Bin And v (k32 0xFFFF0000)))
    , Set (xar 0) (Bin Or (Bin And (RegE (xar 0)) (k32 0xFFFF)) (Shift Shl v (k32 16))) ])
  -- ST1 and the return address, as a task switch saves and restores them:
  -- what is written there decides what runs next, so it is shown.
  -- (Two words each, not one of 32 bits: the data page stays known.)
  Just Op.PUSH_DP_Colon_ST1 ->
    [Store (stack 0) (RegE st1), Store (stack 1) (RegE dp), Set sp (Bin Add (RegE sp) (k16 2))]
  Just Op.POP_DP_Colon_ST1 ->
    [Set sp (Bin Sub (RegE sp) (k16 2)), Set st1 (MemE (stack 0)), Set dp (MemE (stack 1))]
  Just Op.PUSH_RPC         -> store32' 0xBD (RegE rpc)
  Just Op.POP_RPC          -> load32' 0xBE (\v -> [Set rpc v])
  -- the handler finds the registers on the stack and IRET puts them back;
  -- memory it may change, like any call
  Just Op.TRAP_KVectorNumber -> [Call (MemE (k32 (Chip.trapVector (f "C"))) :: E32) (Own registers) [] []]
  -- a breakpoint with a debugger connected, else nothing
  Just Op.ESTOP0           -> [Intrinsic "ESTOP0"]
  Just Op.PREAD_loc16_IndXAR7 | Just ss <- pread 1 -> ss
  -- ASP makes an odd SP even and NASP takes that back. Nothing between them
  -- depends on it: the frame's addresses are relative to the aligned SP.
  Just Op.ASP              -> [Intrinsic "ASP"]
  Just Op.NASP             -> [Intrinsic "NASP"]
  Just Op.C28ADDR          -> [Intrinsic "C28ADDR"]
  Just op | op `elem` [Op.SETC_OVM, Op.SETC_TC, Op.SETC_INTM, Op.SETC_DBGM, Op.SETC_PAGE0, Op.SETC_VMAP, Op.SETC_Mode]
          -> modeBits "SETC" 1
          | op `elem` [Op.CLRC_OVM, Op.CLRC_TC, Op.CLRC_INTM, Op.CLRC_DBGM, Op.CLRC_PAGE0, Op.CLRC_VMAP, Op.CLRC_mode]
          -> modeBits "CLRC" 0
  Just Op.LRETE            -> [Ret]
  Just Op.IRET             -> [Ret]

  _ | take 7 syntax == "POP XAR" -> load32' 0xBE (\v -> [Set (r32 (drop 4 syntax)) v])  -- = MOVL XARn,*--SP
    | take 8 syntax == "PUSH XAR" -> store32' 0xBD (RegE (r32 (drop 5 syntax)))         -- = MOVL *SP++,XARn
    | Just (n, x) <- rptOf -> fromMaybe (Todo syntax todoReads : clobberSP) (repeatN n x)
    -- alone it repeats nothing: the next instruction is none that can be
    | opOf syntax == Just Op.RPT_K8bit -> []
    | syntax `elem` ["PUSH ACC", "PUSH P", "PUSH XT"] -> store32' 0xBD (RegE (r32 (drop 5 syntax)))
    | syntax `elem` ["POP ACC", "POP P", "POP XT"]    -> load32' 0xBE (\v -> [Set (r32 (drop 4 syntax)) v])
    | Just r <- movlXarImm -> [Set r (k32 (f "C"))]               -- MOVL XARn, #22bit
    | Just r <- movlXarLoc ->                                     -- MOVL XARn, loc32
        [ Set cmpQ (Shift Shr (Bin Sub (RegE (xar 7)) (k32 tbl)) (k32 1)) | Field "table" tbl <- insnOps insn ]
        ++ load32 (\v -> [Set r v])
    | Just r <- movlLocXar -> move32 (RegE r)                    -- MOVL loc32, XARn
    | otherwise            -> Todo syntax todoReads : clobberSP
  where
    syntax = fromMaybe (insnMnemonic insn) (insnComment insn)
    -- SETC / CLRC with a mask of status bits: SXM, TC and the carry are
    -- tracked, the others control the CPU.
    modeBits mn v =
      [ Set sxm (cnst v) | has 0 ] ++ [ Set tc (cnst v) | has 2 ] ++ [ Set cf (cnst v) | has 3 ]
                          ++ [ Intrinsic (mn ++ "(" ++ intercalate ", " cpu ++ ")") | not (null cpu) ]
      where
        has n = odd (head raws `div` 2 ^ (n :: Int))
        cpu = [ nm | (n, nm) <- [(1, "OVM"), (4, "INTM"), (5, "DBGM"), (6, "PAGE0"), (7, "VMAP")], has n ]
    -- What an unmodelled instruction may read. A pop or a
    -- debug stop reads no register a caller or a callee could have left a
    -- value in; saying so keeps it from looking like a use of the return
    -- registers of every function called before it.
    todoReads
      | take 4 syntax == "POP " || syntax == "ESTOP1" = ReadsRegs [SomeReg sp]
      | otherwise = ReadsAny
    -- the word n above the stack pointer
    stack n = Bin Add (ZExt (RegE sp)) (k32 n)
    -- RPT #count || x, as 'repeated' decodes it
    rptOf = case (stripPrefix rptSyntax syntax, insnOps insn) of
      (Just x, Field _ n : ops) -> Just (n + 1, insn { insnComment = Just x, insnOps = ops })
      _ -> Nothing
    -- An instruction run n times; Nothing if that is not simply n copies of
    -- it, or too many. (Where the repeated form counts an address up that
    -- the single one does not, there is a case for it or Nothing.)
    repeatN n x = case opOf =<< insnComment x of
      Just Op.PREAD_loc16_IndXAR7 | n <= 32 -> pread n
      -- TI's unsigned division (SPRU430's examples):
      --   MOVU ACC,num; RPT #15 || SUBCU ACC,den  ->  AL = num / den, AH = num % den
      -- exact when the quotient fits 16 bits, i.e. AH < den on entry
      Just Op.SUBCU_ACC_loc16 | n == 16 -> Just (load16 (\v ->
        let q = Bin UDiv accE (ZExt v)
            m = Bin UMod accE (ZExt v)
        in Set acc (Bin Or (Shift Shl m (k32 16)) (Bin And q (k32 0xFFFF))) : unkC ++ nz32 acc))
      --   MOVB ACC,#0; MOVL P,num; RPT #31 || SUBCUL ACC,den  ->  P = num / den, ACC = num % den
      Just Op.SUBCUL_ACC_loc32 | n == 32 -> Just (load32 (\v ->
        let ok = Rel Eq accE (k32 0)
        in [ Set cmpQ (Sel ok (Bin UDiv pE v) (Unk "subcul_step(P)"))
           , Set acc  (Sel ok (Bin UMod pE v) (Unk "subcul_step(ACC)"))
           , Set p    (RegE cmpQ) ] ++ unkC ++ nz32 acc))
      Just op | op `elem` [ Op.SUBCU_ACC_loc16, Op.SUBCUL_ACC_loc32, Op.MOV_loc16_Ind_0_Colon_16bit
                          , Op.MOV_Ind_0_Colon_16bit_loc16 ] -> Nothing
              | null once -> Just []
              | n > 32 || any unlifted once -> Nothing
              | otherwise -> Just (concat (replicate (fromInteger n) once))
        where once = liftT x
      _ -> Nothing
    unlifted (Todo _ _) = True
    unlifted _          = False
    unkC = [Set cf (Unk "carry")]
    -- n words from program memory at XAR7. Repeated, the address goes up in
    -- a copy and XAR7 stays; a destination that changes XAR7 has its own
    -- rules and is left out.
    pread n
      | any setsXar7 once = Nothing
      | otherwise = Just (concat [ copy i | i <- [0 .. n - 1] ])
      where
        copy i = move16 (MemE (Bin Add (RegE (xar 7)) (k32 i)))
        once   = copy 0
    setsXar7 (Set r _) = regName r `elem` ["XAR7", "AR7"]
    setsXar7 _         = False
    -- an unmodelled instruction that moves the stack pointer (PUSH/POP,
    -- or a loc operand *SP++ / *--SP) makes the frame unknown from here
    clobberSP
      | any (`isInfixOf'` syntax) ["PUSH", "POP"] = [Set sp (Unk "SP?")]
      | "loc" `isInfixOf'` syntax
      , any setsSP (locPre d16 ++ locPost d16)    = [Set sp (Unk "SP?")]
      | otherwise = []
    setsSP (Set r _) = regName r == "SP"
    setsSP _         = False
    f name = fieldVal name (insnOps insn)
    ax     = r16 (if f "A" == 0 then "AL" else "AH")
    axE    = RegE ax
    accE   = RegE acc

    -- branch target = own address + signed offset (verified: 602/602)
    addr = insnAddr insn
    raws = insnRaw insn
    targetWide  = addr + fromIntegral (s16 (raws !! 1))
    targetShort = addr + fromIntegral (s8 (head raws))
    branch cond tgt
      | isUnconditional cond = [Goto tgt]
      | otherwise = case condition cond of
          Just c  -> [IfGoto c tgt]
          Nothing -> [Todo (syntax ++ " [COND=0x" ++ hx cond ++ "]") ReadsAny, Goto tgt]

    condition c = condExpr c (RegE cmpW) (RegE cmpL) (RegE cmpR) (RegE cf) (RegE tc)

    d16 = decodeLoc16 (f "L")
    d32 = decodeLoc32 (f "L")
    rval16 = locRValue d16
    rval32 = locRValue d32
    store16 e = locPre d16 ++ [locStore d16 e] ++ locPost d16
    store32 e = locPre d32 ++ [locStore d32 e] ++ locPost d32
    load16 k  = locPre d16 ++ k rval16 ++ locPost d16
    load32 k  = locPre d32 ++ k rval32 ++ locPost d32
    load32' code k = let d = decodeLoc32 code in locPre d ++ k (locRValue d) ++ locPost d
    store32' code e = let d = decodeLoc32 code in locPre d ++ [locStore d e] ++ locPost d

    -- Every result goes through one of these, with what its instruction
    -- does to the carry beside it: the flags cannot be left out.
    setAX  cv = withCarry cv (Set ax) ++ nz16 ax
    setACC cv = withCarry cv (Set acc) ++ nz32 acc
    -- ACC takes the last product and P the next. That one is computed first:
    -- its operand may be ACC.
    nextP v accum = Set cmpQ v : setACC accum ++ [Set p (RegE cmpQ)]
    setP   cv = withCarry cv (Set p) ++ nz32 p
    -- (from the value, before the store: the next branch sees what was written)
    rmw16 op2 o b = let cv = op2 o rval16 b in locPre d16 ++ nz16of (snd cv) (k16 0) ++ withCarry cv (locStore d16) ++ locPost d16
    rmw32 op2 o b = let cv = op2 o rval32 b in locPre d32 ++ nz32of (snd cv) (k32 0) ++ withCarry cv (locStore d32) ++ locPost d32
    -- a move tests its value only if it goes to AH, AL or ACC
    move16 v = store16 v ++ flagsAX d16
    move32 v = store32 v ++ flagsACC d32
    flagsAX d  = case locRef d of { LReg r | regName r `elem` ["AH", "AL"] -> nz16 r; _ -> [] }
    flagsACC d = case locRef d of { LReg r | regName r == "ACC" -> nz32 r; _ -> [] }
    testAnd r = locPre d16 ++ [Set tc (Trunc (Shift Shr rval16 (k16 (f "B")))), locStore d16 r] ++ locPost d16 ++ flagsAX d16

    -- A move that the flags decide. To memory it is a branch over the
    -- store; the pointer moves either way, so before that.
    moveIf :: KnownW w => LocDecode w -> Integer -> [Stmt] -> Expr w -> Maybe [Stmt]
    moveIf d size flags v
      | isUnconditional (f "COND") = Just (locPre d ++ [locStore d v] ++ locPost d ++ flags)
      | otherwise = do
          c <- condition (f "COND")
          Just $ case locRef d of
            LMem a -> locPre d ++ locPost d
                      ++ [IfGoto (Not c) next, Store (if null (locPost d) then a else Bin Sub a (k32 size)) v]
            _ | null flags -> [locStore d (Sel c v (locRValue d))]
              | otherwise  -> IfGoto (Not c) next : locStore d v : flags
    next = addr + fromIntegral (insnUnits insn)

    absACC = Sel (Rel Lt accE (k32 0)) (Un Neg accE) accE
    addCarry v =
      let wide = Bin Add (Bin Add (ZExt accE) (ZExt v)) (ZExt (RegE cf)) :: Expr 'W64
      in (Carry (Trunc (Shift Shr wide (k32 32))), Bin Add (Bin Add accE v) (ZExt (RegE cf)))
    subBorrow v =
      let borrow = ZExt (Not (RegE cf))
      in ( Carry (Rel UGe (ZExt accE :: Expr 'W64) (Bin Add (ZExt v) (ZExt (Not (RegE cf)))))
         , Bin Sub (Bin Sub accE v) borrow )
    shiftSxm n = (fst (shift2 Shr accE n), Sel (RegE sxm) (Shift Sar accE n) (Shift Shr accE n))
    countT m = Bin And (RegE t) (k16 m)
    shlK k v = Shift Shl v (k32 k) :: E32
    imm16    = shlK (f "SHFT") (ext (k16 (f "C")))

    pE       = RegE p
    shiftedP = Shift Shl pE (RegE pm)
    high v   = Trunc (Shift Shr v (k32 16)) :: E16
    lowProduct v = Shift Shl (Bin Mul (RegE xt) v) (RegE pm)
    highProduct :: (E32 -> Expr 'W64) -> (E32 -> Expr 'W64) -> E32 -> E32
    highProduct x y v = high64 (Bin Mul (x (RegE xt)) (y v))

    accP     = Bin Or (Shift Shl (ZExt accE) (k32 32)) (ZExt pE) :: Expr 'W64
    high64 v = Trunc (Shift Shr v (k32 32)) :: E32
    -- each half is set from the old ones: the one the other needs comes last
    shiftR64 o n = [ Set cf (bitBelow accP n), Set p (Trunc (Shift o accP n)), Set acc (Shift o accE n) ] ++ nzAccP
    shiftL64 n   = [ Set cf (bitAbove accP n), Set acc (high64 (Shift Shl accP n)), Set p (Shift Shl pE n) ] ++ nzAccP
    -- N and Z of all 64 bits: the high half's sign, and no bit set
    nzAccP = nz32of (Bin Or accE (ZExt (Rel Ne pE (k32 0)))) (k32 0)
    sh1    = k16 (f "SHFT" + 1)          -- the #1..16 forms encode n-1
    -- v + a 16-bit signed immediate: a negative one is a subtraction (the
    -- lowering only turns small negative constants into one by itself)
    addSigned16 v c
      | c >= 0x8000 = Bin Sub v (k16 (0x10000 - c))
      | otherwise   = Bin Add v (k16 c)
    -- an 8-bit signed immediate at 16 bits
    s8imm c = SExt (cnst c :: Expr 'W8) :: E16
    -- value extended to 32 bits per SXM
    ext :: E16 -> E32
    ext v  = Sel (RegE sxm) (SExt v) (ZExt v)
    -- byte access through loc16: *+XARn[off] addresses bytes; the shift
    -- count is computed at 64 bits (no mask needed, it is 0 or 8)
    byteRef = case byteOffset (f "L") of
      Just (base, off) -> Just ( Bin Add (RegE base) (Shift Shr off (k32 1))
                               , Bin Mul (Bin And (ZExt off) (cnst 1)) (cnst 8) :: Expr 'W64 )
      Nothing          -> Nothing
    byteLoad :: (E16 -> [Stmt]) -> [Stmt]
    byteLoad k = case byteRef of
      Just (a, sh) -> k (Bin And (Shift Shr (MemE a) sh) (k16 0xFF))
      Nothing      -> load16 (\v -> k (Bin And v (k16 0xFF)))
    byteStore b = case byteRef of
      Just (a, sh) -> [Store a (Bin Or (Bin And (MemE a) (Un Inv (Shift Shl (k16 0xFF) sh))) (Shift Shl b sh))]
      Nothing      -> move16 (Bin Or (Bin And rval16 (k16 0xFF00)) b)

    movlXarImm = prefixXar "MOVL XAR" "#22bit"   -- "MOVL XAR4, #22bit"
    movlXarLoc = prefixXar "MOVL XAR" "loc32"    -- "MOVL XAR4, loc32"
    movlLocXar = locXar  "MOVL loc32, XAR"       -- "MOVL loc32, XAR4"
    -- recognise a register-numbered MOVL family by prefix + suffix
    prefixXar pre suf
      | take (length pre) syntax == pre
      , suf `isInfixOf'` syntax
      , (dreg:_) <- drop (length pre) syntax
      , isDigit dreg = Just (r32 ("XAR" ++ [dreg]))
      | otherwise = Nothing
    locXar pre
      | take (length pre) syntax == pre
      , (dreg:_) <- drop (length pre) syntax
      , isDigit dreg = Just (r32 ("XAR" ++ [dreg]))
      | otherwise = Nothing

-- | RPT and the instruction it repeats, as one: the count, then the
-- operands of the other.
repeated :: Instruction -> Instruction -> Instruction
repeated rpt x = x
  { insnAddr     = insnAddr rpt
  , insnUnits    = insnUnits rpt + insnUnits x
  , insnMnemonic = insnMnemonic rpt
  , insnOps      = [ Field "N" v | Field _ v <- take 1 (insnOps rpt) ] ++ insnOps x
  , insnRaw      = insnRaw rpt ++ insnRaw x
  , insnComment  = (\a b -> a ++ " || " ++ b) <$> insnComment rpt <*> insnComment x
  }

rptSyntax :: String
rptSyntax = "RPT #8bit || "

-- | C28x register file and TI C28x C calling convention (SPRU514):
-- 16-bit args in AL, AH; 32-bit in ACC; 64-bit in ACC:P; pointers in XAR4, XAR5; the
-- address for a struct result in XAR6. XAR1-3 are save-on-entry; the rest
-- are save-on-call. DP is reloaded after calls.
regModel :: RegModel
regModel = RegModel
  { rmViews      = [("ACC", ["AL", "AH"]), ("P", ["PL", "PH"]), ("XT", ["TL", "T"])]
                   ++ [ ("XAR" ++ show n, ["AR" ++ show n]) | n <- [0 .. 7 :: Int] ]
  , rmVirtual    = \r -> r `elem` ["DP", "sxm", "pm"] || take 4 r == "cmp."
  , rmModes      = ["DP", "sxm", "pm"]
    -- compiled code assumes SPM 0 when it is entered and when a call
    -- returns; the interrupt handlers set it before they call any
  , rmModesAtCalls = [("pm", 0)]
  , rmArgRegs    = ["ACC", "AL", "AH", "P", "PL", "PH", "XAR4", "AR4", "XAR5", "AR5", "XAR6"]
    -- the low half of a 64-bit argument (ACC:P); where to put a struct result
  , rmRareArgs   = ["P", "XAR6"]
  , rmCallerSave = ["ACC", "AL", "AH", "P", "PL", "PH", "XT", "T", "TL", "DP", "sxm", "pm", "cmp.tc", "cmp.w", "cmp.lhs", "cmp.rhs", "cmp.c", "cmp.cnew"]
                   ++ concat [["XAR" ++ show n, "AR" ++ show n] | n <- [0, 4, 5, 6, 7 :: Int]]
  , rmRetRegs    = ["ACC", "P", "XAR4"]     -- 16-bit in AL, 32-bit in ACC, 64-bit in ACC:P, pointers in XAR4
  , rmArgsPositional = False
  , rmRegs       = regFile registers
  , rmSP         = Just "SP"
  , rmStackDown  = False                    -- C28x stacks grow upward
  , rmLinkReg    = Just "XAR7"              -- FFC's; LCR pushes the return address itself
  , rmCallPush   = 2                      -- LCR pushes the 32-bit return address
  , rmIO         = (`elem` ["IER", "IFR", "ST1", "RPC"])
  , rmCodeBits   = 0
  , rmCodePtr    = const Nothing          -- code and data pointers look alike
  , rmMemSym     = Chip.memSym
  , rmPtrSym     = Chip.ptrSym
  , rmAddrBits   = 32
  }

-- | For the byte instructions: @*+XARn[3bit]@, @*+XARn[AR0]@ and
-- @*+XARn[AR1]@ give a byte offset from XARn (SPRU430, e.g. MOVB AX.LSB).
byteOffset :: Integer -> Maybe (Reg 'W32, E32)
byteOffset code
  | code >= 0xC0 = Just (xar (code `mod` 8), k32 ((code `div` 8) `mod` 8))
  | code >= 0x90, code < 0xA0 =
      Just (xar (code `mod` 8), ZExt (RegE (ar (if code < 0x98 then 0 else 1))))
  | otherwise = Nothing

-- | What an instruction does to the carry.
data Carry
  = Keep                  -- ^ leaves it (loads, moves, logic)
  | Carry !(Expr 'W1)     -- ^ sets it to this, of the values before

-- | Store a result and set the carry. The CPU does both at once, from the
-- values before: the new carry may need the register that the result goes
-- to, and the result the old carry (ADDCL, ROL). This is the only place
-- that takes a 'Carry' apart, so no instruction can get the order wrong.
withCarry :: (Carry, Expr w) -> (Expr w -> Stmt) -> [Stmt]
withCarry (c, v) store = case c of
  Keep -> [store v]
  Carry e
    | or [ regName r == regName cf | SomeExpr (RegE r) <- subExprs v ] -> [Set cfNew e, store v, Set cf (RegE cfNew)]
    | otherwise -> [Set cf e, store v]

onCarry :: (Expr 'W1 -> Expr 'W1) -> Carry -> Carry
onCarry g c = case c of
  Keep    -> Keep
  Carry e -> Carry (g e)

-- | A result that leaves the carry.
keepC :: Expr w -> (Carry, Expr w)
keepC v = (Keep, v)

logic2 :: BinOp -> Expr w -> Expr w -> (Carry, Expr w)
logic2 o a b = keepC (Bin o a b)

-- | An addition sets the carry on overflow, a subtraction unless it borrows.
arith2 :: BinOp -> Expr w -> Expr w -> (Carry, Expr w)
arith2 o a b = (Carry (case o of { Sub -> Rel UGe a b; _ -> Rel ULt (Bin o a b) a }), Bin o a b)

-- | A shift leaves the last bit shifted out in the carry; 0 for no shift.
shift2 :: ShOp -> Expr w -> E16 -> (Carry, Expr w)
shift2 o a n = (Carry (case o of { Shl -> bitAbove a n; _ -> bitBelow a n }), Shift o a n)

-- | The last bit a shift by n moves out: at the bottom bit n - 1, at the
-- top bit w - n. (For n = 0 both shift everything out: a count of w or more.)
bitBelow, bitAbove :: Expr w -> E16 -> Expr 'W1
bitBelow a n = bit0 (Shift Shr a (Bin Sub n (k16 1)))
bitAbove a n = bit0 (Shift Shr a (Bin Sub (k16 (toInteger (bitsW (widthOf a)))) n))

-- | Record a value as the N/Z source for the next branch. @EQ@ then reads
-- as @value == 0@, @LT@ as @value < 0@, etc. These virtual registers are
-- dropped from the emitted C.
nz16 :: Reg 'W16 -> [Stmt]
nz16 r = nz16of (RegE r) (k16 0)

nz32 :: Reg 'W32 -> [Stmt]
nz32 r = nz32of (RegE r) (k32 0)

-- | N and Z of a compare: its width, and its operands zero-extended to 32
-- bits.
nz16of :: E16 -> E16 -> [Stmt]
nz16of a b = [Set cmpW (cnst 16), Set cmpL (ZExt a), Set cmpR (ZExt b)]

nz32of :: E32 -> E32 -> [Stmt]
nz32of a b = [Set cmpW (cnst 32), Set cmpL a, Set cmpR b]

-- | A compare: the carry too.
cmp16 :: E16 -> E16 -> [Stmt]
cmp16 a b = nz16of a b ++ [Set cf (Rel UGe (ZExt a :: E32) (ZExt b))]

cmp32 :: E32 -> E32 -> [Stmt]
cmp32 a b = nz32of a b ++ [Set cf (Rel UGe a b)]

fieldVal :: String -> [Operand] -> Integer
fieldVal name ops = head ([v | Field n v <- ops, n == name] ++ [0])

-- | Sign-extend a word as a 16-bit value.
s16 :: Word16 -> Int
s16 x = if x >= 0x8000 then fromIntegral x - 0x10000 else fromIntegral x

-- | Sign-extend the low 8 bits of a word.
s8 :: Word16 -> Int
s8 x = let b = x `mod` 256 in if b >= 0x80 then fromIntegral b - 0x100 else fromIntegral b

isInfixOf' :: String -> String -> Bool
isInfixOf' needle hay = any (prefix needle) (tails hay)
  where prefix [] _ = True
        prefix _ [] = False
        prefix (x:xs) (y:ys) = x == y && prefix xs ys
        tails [] = [[]]
        tails s@(_:r) = s : tails r

hx :: Integer -> String
hx n
  | n < 16    = [d n]
  | otherwise = hx (n `div` 16) ++ [d (n `mod` 16)]
  where d k = "0123456789abcdef" !! fromIntegral k
