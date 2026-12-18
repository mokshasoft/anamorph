-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE GADTs #-}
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
  ( Control(Declared)
  , Handler(Handler, hdCompiler, hdKeyword, hdReturn, hdVector)
  , RegModel
        ( RegModel, rmAddrBits, rmArgOrder, rmArgRegs, rmCallerSave, rmCallPush, rmCodeBits,
          rmCodePtr, rmControl, rmDeclares, rmDevice, rmFloatReg, rmHandler, rmIntBits, rmLinkReg,
          rmMemSym, rmModes, rmModesAtCalls, rmPair, rmPointerArgs, rmPtrSym, rmRareArgs,
          rmRareRets, rmRegs, rmRetRegs, rmSP, rmStackDown, rmViews, rmVirtual )
  , views
  )
import qualified Disasm.IR as L
import           Disasm.IR.Float
  ( FpFun(F32ToF64, F64SatS16, F64SatS32, F64SatU16, F64SatU32, S64ToF32)
  , FpOp(FAdd, FMul, FSub)
  , FpRel(FEq, FLt)
  )
import           Disasm.IR.Lower (lowerStmt)
import           Disasm.IR.Typed
  ( BinOp(Add, And, Fp, Mul, Or, Sub, UDiv, UMod, Xor)
  , Conv(Own)
  , Expr(Bin, Logic, MemE, Not, RegE, Rel, Sel, SExt, Shift, Trunc, Un, Unk, ZExt)
  , KnownW
  , LogOp(LAnd, LOr)
  , Reads(ReadsAny, ReadsRegs)
  , Reg(regName)
  , RelOp(Eq, FpIs, Ge, Gt, Lt, Ne, UGe, UGt, ULt)
  , ShOp(Sar, Shl, Shr)
  , SomeExpr(SomeExpr)
  , SomeReg(SomeReg)
  , Stmt(Call, Goto, IfGoto, Intrinsic, Ret, Set, Store, Switch, Todo)
  , SW(SW1, SW16, SW32, SW64, SW8)
  , UnOp(Clz, FpTo, Inv, Neg, Sat32)
  , W(W1, W16, W32, W64, W8)
  , bit0
  , bitsW
  , cnst
  , regFile
  , std
  , stmtReads
  , subExprs
  , widthOf
  )
import           Disasm.ISA.C28x.Cond (cndfExpr, condExpr, isUnconditional, testsV)
import qualified Disasm.ISA.C28x.F2806x as Chip
import           Disasm.ISA.C28x.Loc
  ( Loc(LMem, LReg)
  , LocDecode(locPost, locPre, locRef)
  , currentXar
  , decodeLoc16
  , decodeLoc32
  , locRValue
  , locStore
  , stepCurrent
  )
import qualified Disasm.ISA.C28x.Op as Op
import           Disasm.ISA.C28x.Pattern (Pattern(patOp, patSyntax))
import           Disasm.ISA.C28x.Regs
  ( acc
  , ar
  , arp
  , cf
  , cfNew
  , cmpFI
  , cmpFL
  , cmpFR
  , cmpL
  , cmpQ
  , cmpR
  , cmpW
  , dbgier
  , dp
  , ftf
  , ier
  , ifr
  , ovc
  , ovm
  , p
  , pm
  , r16
  , r32
  , rb
  , rc
  , registers
  , rh
  , rpc
  , sp
  , st1
  , stf
  , sxm
  , t
  , tc
  , vf
  , vfWas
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
liftT insn = liftOne insn ++ concat
  [ [Set rc (Bin Sub (RegE rc) (k32 1)), IfGoto (Rel Ne (RegE rc) (k32 0)) (fromInteger start)]
  | Field "again" start <- insnOps insn ]

-- | The same without the jump back at the end of a repeat block.
liftOne :: Instruction -> [Stmt]
liftOne insn = case opOf syntax of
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
  Just Op.ADD_loc16_K16bitSigned -> rmw16 (\_ v c ->
    let (e, _) = arith2 Add v c in (e { efOver = Afresh (Bin Add (signed64 v) (signed64 c)) }, addSigned16 v (f "C"))) Add (k16 (f "C"))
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
  Just Op.NEG_AX           -> setAX (Effect (Carry (Rel Eq axE (k16 0))) (Sticky (negated axE)), Un Neg axE)
  Just Op.LSR_AX_K1_16     -> setAX (shift2 Shr axE sh1)
  Just Op.LSL_AX_K1_16     -> setAX (shift2 Shl axE sh1)
  Just Op.ASR_AX_K1_16     -> setAX (shift2 Sar axE sh1)
  Just Op.LSR_AX_T         -> setAX (shift2 Shr axE (countT 15))
  Just Op.LSL_AX_T         -> setAX (shift2 Shl axE (countT 15))
  Just Op.ASR_AX_T         -> setAX (shift2 Sar axE (countT 15))
  Just Op.MAX_AX_loc16     -> load16 (\v -> nz16of axE v ++ [orV (Rel Lt axE v), Set ax (Sel (Rel Lt axE v) v axE)])
  Just Op.MIN_AX_loc16     -> load16 (\v -> nz16of axE v ++ [orV (Rel Gt axE v), Set ax (Sel (Rel Gt axE v) v axE)])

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
  Just Op.ADDUL_ACC_loc32  -> load32 (setACC . arithU Add accE)
  Just Op.SUBUL_ACC_loc32  -> load32 (setACC . arithU Sub accE)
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
  Just Op.NEG_ACC          -> setACC (Effect (Carry (Rel Eq accE (k32 0))) (Saturates (negated accE)), Un Neg accE)
  Just Op.ABS_ACC          -> setACC absACC
  Just Op.ABSTC_ACC        -> Set tc (Bin Xor (RegE tc) (Rel Lt accE (k32 0))) : setACC absACC
  Just Op.NEGTC_ACC        -> setACC ( Effect (Carry (Sel (RegE tc) (Rel Eq accE (k32 0)) (RegE cf)))
                                              (Saturates (Sel (RegE tc) (negated accE) (signed64 accE)))
                                     , Sel (RegE tc) (Un Neg accE) accE )
  Just Op.LSL_ACC_K1_16    -> setACC (shift2 Shl accE sh1)
  Just Op.LSL_ACC_T        -> setACC (shift2 Shl accE (countT 15))
  Just Op.LSLL_ACC_T       -> setACC (shift2 Shl accE (countT 31))
  Just Op.LSRL_ACC_T       -> setACC (shift2 Shr accE (countT 31))
  Just Op.ASRL_ACC_T       -> setACC (shift2 Sar accE (countT 31))
  Just Op.SFR_ACC_K1_16    -> setACC (shiftSxm sh1)
  Just Op.SFR_ACC_T        -> setACC (shiftSxm (countT 15))
  Just Op.ROL_ACC          -> setACC ( carry (Trunc (Shift Shr accE (k32 31)))
                                     , Bin Or (Shift Shl accE (k32 1)) (ZExt (RegE cf)) )
  Just Op.ROR_ACC          -> setACC ( carry (Trunc accE)
                                     , Bin Or (Shift Shr accE (k32 1)) (Shift Shl (ZExt (RegE cf)) (k32 31)) )
  Just Op.MAXL_ACC_loc32   -> load32 (\v -> cmp32 accE v ++ [orV (Rel Lt accE v), Set acc (Sel (Rel Lt accE v) v accE)])
  Just Op.MINL_ACC_loc32   -> load32 (\v -> cmp32 accE v ++ [orV (Rel Gt accE v), Set acc (Sel (Rel Gt accE v) v accE)])

  -- the 64-bit ACC:P ----------------------------------------------------
  Just Op.LSR64_ACC_Colon_P_K1_16 -> shiftR64 Shr sh1
  Just Op.LSR64_ACC_Colon_P_T -> shiftR64 Shr (countT 63)
  Just Op.ASR64_ACC_Colon_P_K1_16 -> shiftR64 Sar sh1
  Just Op.ASR64_ACC_Colon_P_T -> shiftR64 Sar (countT 63)
  Just Op.LSL64_ACC_Colon_P_K1_16 -> shiftL64 sh1
  Just Op.LSL64_ACC_Colon_P_T -> shiftL64 (countT 63)
  Just Op.NEG64_ACC_Colon_P ->
    let most = Rel Eq accP (cnst (2 ^ (63 :: Int)))
        stays = Logic LAnd (RegE ovm) most
    in [ orV most, Set cf (Rel Eq accP (cnst 0)), Set cmpQ (Sel stays (k32 0x7FFFFFFF) (high64 (Un Neg accP)))
       , Set p (Sel stays (k32 0xFFFFFFFF) (Un Neg pE)), Set acc (RegE cmpQ) ] ++ nzAccP
  Just Op.ZAPA             -> [Set acc (k32 0), Set p (k32 0)] ++ nz32 acc

  -- the overflow counter: how often ACC went over the top, less how often
  -- it went under the bottom
  Just Op.SAT_ACC          ->
    [ Set vf (Rel Ne (RegE ovc) (cnst 0)), Set acc (clamped (k32 0x7FFFFFFF) (k32 0x80000000) accE), Set cf (cnst 0), Set ovc (cnst 0) ] ++ nz32 acc
  Just Op.SAT64_ACC_Colon_P ->
    [ Set vf (Rel Ne (RegE ovc) (cnst 0)), Set acc (clamped (k32 0x7FFFFFFF) (k32 0x80000000) accE)
    , Set p (clamped (k32 0xFFFFFFFF) (k32 0) pE), Set cf (cnst 0), Set ovc (cnst 0) ] ++ nzAccP
  -- the sign is the one ACC:P would have had without the overflow in V
  Just Op.CMP64_ACC_Colon_P ->
    nz32of (Sel (RegE vf) (Sel (Rel Eq accP (cnst 0)) (Unk "cmp64_of_overflow_to_0") (Bin Or (Bin Xor accOrP (k32 0x80000000)) (k32 1))) accOrP) (k32 0)
    ++ [Set vf (cnst 0)]
  Just op | op `elem` [Op.CLRC_OVC, Op.ZAP_OVC] -> [Set ovc (cnst 0)]
  Just Op.MOV_OVC_loc16    -> load16 (\v -> [Set ovc (Trunc (Shift Sar v (k16 10)))])
  Just Op.MOVU_OVC_loc16   -> load16 (\v -> [Set ovc (sixBits (Trunc v))])
  Just Op.MOV_loc16_OVC    -> move16 (Shift Shl (SExt (RegE ovc)) (k16 10))
  Just Op.MOVU_loc16_OVC   -> move16 (Bin And (SExt (RegE ovc)) (k16 0x3F))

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
  Just Op.SPM_Minus_1      -> [Set pm (cnst (-1))]
  Just Op.SPM_Minus_2      -> [Set pm (cnst (-2))]
  Just Op.SPM_Minus_3      -> [Set pm (cnst (-3))]
  Just Op.SPM_Minus_4_Valid_only_when -> [Set pm (cnst (-4))]
  Just Op.SPM_Minus_5      -> [Set pm (cnst (-5))]
  Just Op.SPM_Minus_6      -> [Set pm (cnst (-6))]
  Just Op.MOV_PM_AX        -> [Set pm (pmOf (ZExt axE))]
  Just Op.ADDUL_P_loc32    -> load32 (setP . arithU Add pE)
  Just Op.SUBUL_P_loc32    -> load32 (setP . arithU Sub pE)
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
  -- Those are the same signed and unsigned unless it is shifted right.
  Just Op.IMPYL_P_XT_loc32   -> load32 (\v -> [Set p (lowProduct SExt (RegE xt) v)])
  Just Op.IMPYXUL_P_XT_loc32 -> load32 (\v -> [Set p (lowProduct ZExt (RegE xt) v)])
  Just Op.IMPYAL_P_XT_loc32  -> load32 (\v -> nextP (lowProduct SExt (RegE xt) v) (arithU Add accE pE))
  Just Op.IMPYSL_P_XT_loc32  -> load32 (\v -> nextP (lowProduct SExt (RegE xt) v) (arithU Sub accE pE))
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
  Just Op.SQRA_loc16       -> load16 (\v -> Set t v : nextP (Bin Mul (SExt (RegE t)) (SExt (RegE t))) (arith2 Add accE shiftedP))
  Just Op.SQRS_loc16       -> load16 (\v -> Set t v : nextP (Bin Mul (SExt (RegE t)) (SExt (RegE t))) (arith2 Sub accE shiftedP))
  Just Op.MPYA_P_loc16_K16bit -> mac16 (k16 (f "C")) []
  Just Op.XMAC_P_loc16_Ind_pma -> mac16 (MemE (k32 (0x3F0000 + f "C"))) []
  Just Op.XMACD_P_loc16_Ind_pma | LMem a <- locRef d16 ->
    load16 (\v -> [Set t v, Store (Bin Add a (k32 1)) (RegE t)]
                  ++ nextP (Bin Mul (SExt (RegE t)) (SExt (MemE (k32 (0x3F0000 + f "C")) :: E16))) (arith2 Add accE shiftedP))
  Just Op.MAC_P_loc16_0_Colon_pma -> mac16 (MemE (k32 (f "C"))) []
  -- the second operand is at XAR7, which the first may not move
  Just op | op `elem` atXar7, not (any setsXar7 (locPre d16 ++ locPost d16)) -> case op of
    Op.MAC_P_loc16_IndXAR7       -> mac16 (MemE (RegE (xar 7))) []
    Op.MAC_P_loc16_IndXAR7_Inc   -> mac16 (MemE (RegE (xar 7))) (xar7Up 1)
    Op.IMACL_P_loc32_IndXAR7     -> imacl []
    Op.IMACL_P_loc32_IndXAR7_Inc -> imacl (xar7Up 2)
    Op.QMACL_P_loc32_IndXAR7     -> qmacl []
    Op.QMACL_P_loc32_IndXAR7_Inc -> qmacl (xar7Up 2)
    Op.DMAC_ACC_Colon_P_loc32_IndXAR7 -> dmac []
    _                            -> dmac (xar7Up 2)

  -- the delay line of a filter: a word (two) moved one (two) up
  Just Op.DMOV_loc16 | LMem a <- locRef d16 -> load16 (\v -> [Store (Bin Add a (k32 1)) v])
  Just Op.MOVAD_T_loc16 | LMem a <- locRef d16 ->
    load16 (\v -> [Set t v, Store (Bin Add a (k32 1)) (RegE t)] ++ setACC (arith2 Add accE shiftedP))
  Just Op.MOVDL_XT_loc32 | LMem a <- locRef d32 ->
    load32 (\v -> [Set xt v, Store (Bin Add a (k32 2)) (RegE xt)])
  Just Op.PWRITE_IndXAR7_loc16 | Just ss <- pwrite 1 -> ss
  -- the low 64K of the C2xLP's program memory is at the top of the C28x's
  Just Op.XPREAD_loc16_IndAL -> move16 (MemE (Bin Or (k32 0x3F0000) (ZExt (RegE (r16 "AL")))))
  Just Op.XPWRITE_IndA_loc16 -> load16 (\v -> [Store (Bin Or (k32 0x3F0000) (ZExt (RegE (r16 "AL")))) v])

  -- bits
  Just Op.ZALR_ACC_loc16   -> load16 (\v -> setACC (keepC (Bin Or (Shift Shl (ZExt v) (k32 16)) (k32 0x8000))))
  Just Op.CSB_ACC          ->
    [ Set t (Trunc (Bin Sub (Un Clz (Bin Xor accE (Shift Sar accE (k32 31)))) (k32 1)))
    , Set tc (Rel Lt accE (k32 0)) ] ++ nz32 acc
  Just Op.FLIP_AX          ->
    [ Set ax (Bin Or (Bin And (Shift Shr axE (k16 n)) (k16 m)) (Shift Shl (Bin And axE (k16 m)) (k16 n)))
    | (n, m) <- [(8, 0x00FF), (4, 0x0F0F), (2, 0x3333), (1, 0x5555)] ] ++ nz16 ax
  Just Op.NORM_ACC_XARn_Inc -> norm (\g -> [Set (xar (f "n")) (g (Bin Add xarN (k32 1)) xarN)])
  Just Op.NORM_ACC_XARn_Minus_Minus -> norm (\g -> [Set (xar (f "n")) (g (Bin Sub xarN (k32 1)) xarN)])
  Just Op.NORM_ACC_Ind     -> norm (const [])
  Just Op.NORM_ACC_Ind_Inc -> norm (\g -> stepCurrent (\x -> g (Bin Add x (k32 1)) x))
  Just Op.NORM_ACC_Ind_Minus_Minus -> norm (\g -> stepCurrent (\x -> g (Bin Sub x (k32 1)) x))
  Just Op.NORM_ACC_Ind0_Inc -> norm (\g -> stepCurrent (\x -> g (Bin Add x ar0) x))
  Just Op.NORM_ACC_Ind0_Minus_Minus -> norm (\g -> stepCurrent (\x -> g (Bin Sub x ar0) x))
  -- the low half of a 64-bit maximum or minimum, after MAXL or MINL has
  -- compared the high one
  Just Op.MAXCUL_P_loc32   -> load32 (\v -> [orV (Logic LAnd isEqual (Rel ULt pE v)), Set p (Sel isLess v (Sel (Logic LAnd isEqual (Rel ULt pE v)) v pE))])
  Just Op.MINCUL_P_loc32   -> load32 (\v -> [orV (Logic LAnd isEqual (Rel UGt pE v)), Set p (Sel (Logic LOr isLess isEqual) (Sel (Logic LAnd isEqual (Rel UGt pE v)) v pE) v)])
  -- a loop of one instruction, on its own address
  Just Op.LOOPZ_loc16_K16bit  -> loopWhile Eq
  Just Op.LOOPNZ_loc16_K16bit -> loopWhile Ne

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
  Just Op.ADRK_K8bit       -> stepCurrent (\x -> Bin Add x (k32 (f "I")))
  Just Op.SBRK_K8bit       -> stepCurrent (\x -> Bin Sub x (k32 (f "C")))
  Just Op.CMPR_0           -> cmpr Eq
  Just Op.CMPR_1           -> cmpr UGt
  Just Op.CMPR_2           -> cmpr ULt      -- (SPRU430F prints the same here as for CMPR 1)
  Just Op.CMPR_3           -> cmpr Ne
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

  -- The C2xLP's: to the top 64K of the program memory. XCALL leaves one word
  -- on the stack, the low half of the return address, and XRET takes it.
  Just Op.XB_pma_COND      -> branch (f "COND") targetHigh
  Just Op.XB_pma_Ind_ARPn  -> [Set arp (cnst (f "n")), Goto targetHigh]
  Just Op.XB_IndAL         -> [Call highAL std [] [], Ret]
  Just Op.XCALL_IndAL      -> [Call highAL std [] []]
  Just Op.XCALL_pma_Ind_ARPn -> [Set arp (cnst (f "n")), Call (k32 (toInteger targetHigh)) std [] []]
  Just Op.XCALL_pma_COND   -> onlyIf (f "COND") [Call (k32 (toInteger targetHigh)) std [] []]
  Just Op.XRETC_COND       -> onlyIf (f "COND") [Ret]
  Just Op.XRET             -> [Ret]
  Just Op.XBANZ_pma_Ind    -> xbanz []
  Just Op.XBANZ_pma_Ind_Inc -> xbanz (currentUp (k32 1))
  Just Op.XBANZ_pma_Ind_Dec -> xbanz (currentDown (k32 1))
  Just Op.XBANZ_pma_Ind0_Inc -> xbanz (currentUp ar0)
  Just Op.XBANZ_pma_Ind0_Dec -> xbanz (currentDown ar0)
  Just Op.XBANZ_pma_Ind_ARPn -> xbanz newArp
  Just Op.XBANZ_pma_Ind_Inc_ARPn -> xbanz (currentUp (k32 1) ++ newArp)
  Just Op.XBANZ_pma_Ind_Dec_ARPn -> xbanz (currentDown (k32 1) ++ newArp)
  Just Op.XBANZ_pma_Ind0_Inc_ARPn -> xbanz (currentUp ar0 ++ newArp)
  Just Op.XBANZ_pma_Ind0_Dec_ARPn -> xbanz (currentDown ar0 ++ newArp)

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
  -- the FPU (SPRUHS1) ---------------------------------------------------
  -- An instruction's result is there for the next one: that the CPU takes
  -- a cycle or two more is the assembler's business, which puts something
  -- else in between. Sums and products are rounded to nearest, the mode
  -- that TI's startup code sets.
  Just Op.MOV32_mem32_RaH  -> store32 (RegE (rh (f "n")))
  Just Op.MOV32_RaH_mem32  -> load32 (loaded (rh (f "n")))
  Just Op.MOV32_mem32_STF  -> store32 (RegE stf)
  Just Op.MOV32_STF_mem32  -> load32 (\v -> Set stf v : stfFlags 0x7FF (\n -> bit0 (Shift Shr (RegE stf) (k32 n))))
  -- 11 bits of which flags, 11 bits of their values
  Just Op.SETFLG_FLAG_VALUE ->
    let (which, value) = (f "C" `div` 0x800, f "C" `mod` 0x800)
    in Set stf (Bin Or (Bin And (RegE stf) (k32 (0xFFFFFFFF - which))) (Bin And (k32 value) (k32 which)))
       : stfFlags which (\n -> cnst (value `div` 2 ^ n `mod` 2))
  Just Op.ADDF32_RaH_RbH_RcH -> [Set ra (Bin (Fp FAdd) rbE rcE), stfNew]
  Just Op.SUBF32_RaH_RbH_RcH -> [Set ra (Bin (Fp FSub) rbE rcE), stfNew]
  Just Op.MPYF32_RaH_RbH_RcH -> [Set ra (Bin (Fp FMul) rbE rcE), stfNew]
  Just Op.ADDF32_RaH_K16FHi_RbH -> [Set ra (Bin (Fp FAdd) rbE immHi), stfNew]
  Just Op.SUBF32_RaH_K16FHi_RbH -> [Set ra (Bin (Fp FSub) immHi rbE), stfNew]
  Just Op.MPYF32_RaH_K16FHi_RbH -> [Set ra (Bin (Fp FMul) rbE immHi), stfNew]
  Just Op.MPYF32_RaH_RbH_RcH_ADDF32_RdH_ReH_RfH -> atOnce (ra, Bin (Fp FMul) rbE rcE) (rdR, Bin (Fp FAdd) reE rfE) ++ [stfNew]
  Just Op.MPYF32_RaH_RbH_RcH_SUBF32_RdH_ReH_RfH -> atOnce (ra, Bin (Fp FMul) rbE rcE) (rdR, Bin (Fp FSub) reE rfE) ++ [stfNew]
  -- beside a store or a load: that reads the registers as they were, and
  -- what is loaded is for later
  Just Op.ADDF32_RdH_ReH_RfH_MOV32_mem32_RaH -> store32 (RegE ra) ++ [Set rdR (Bin (Fp FAdd) reE rfE), stfNew]
  Just Op.SUBF32_RdH_ReH_RfH_MOV32_mem32_RaH -> store32 (RegE ra) ++ [Set rdR (Bin (Fp FSub) reE rfE), stfNew]
  Just Op.MPYF32_RdH_ReH_RfH_MOV32_mem32_RaH -> store32 (RegE ra) ++ [Set rdR (Bin (Fp FMul) reE rfE), stfNew]
  Just Op.ADDF32_RdH_ReH_RfH_MOV32_RaH_mem32 -> Set rdR (Bin (Fp FAdd) reE rfE) : load32 (loaded ra)
  Just Op.SUBF32_RdH_ReH_RfH_MOV32_RaH_mem32 -> Set rdR (Bin (Fp FSub) reE rfE) : load32 (loaded ra)
  Just Op.MPYF32_RdH_ReH_RfH_MOV32_RaH_mem32 -> Set rdR (Bin (Fp FMul) reE rfE) : load32 (loaded ra)
  Just Op.MACF32_R3H_R2H_RdH_ReH_RfH_MOV32_RaH_mem32 -> macf (rh 3) (rh 2)
  Just Op.MACF32_R7H_R6H_RdH_ReH_RfH_MOV32_RaH_mem32 -> macf (rh 7) (rh 6)
  Just Op.MACF32_R7H_R3H_mem32_IndXAR7_Inc -> macXar7 insn (rh 3) (rh 2)
  Just Op.CMPF32_RaH_RbH   -> floatFlags raE rbE
  Just Op.CMPF32_RaH_K16FHi -> floatFlags raE immHi
  Just Op.CMPF32_RaH_K0_0  -> floatFlags raE (k32 0)
  Just Op.MAXF32_RaH_RbH   -> floatFlags raE rbE ++ [Set ra (Sel (Rel (FpIs FLt) raE rbE) rbE raE)]
  Just Op.MINF32_RaH_RbH   -> floatFlags raE rbE ++ [Set ra (Sel (Rel (FpIs FLt) rbE raE) rbE raE)]
  Just Op.MAXF32_RaH_K16FHi -> floatFlags raE immHi ++ [Set ra (Sel (Rel (FpIs FLt) raE immHi) immHi raE)]
  Just Op.MINF32_RaH_K16FHi -> floatFlags raE immHi ++ [Set ra (Sel (Rel (FpIs FLt) immHi raE) immHi raE)]
  Just Op.ABSF32_RaH_RbH   -> setFloat (Bin And rbE (k32 0x7FFFFFFF))
  Just Op.NEGF32_RaH_RbH_CNDF
    | always                -> (if f "CNDF" == 0xF then setFloat else \v -> [Set ra v]) (minus rbE)
    | Just c <- cndf        -> [Set ra (Sel c (minus rbE) rbE)]
  Just Op.MOV32_RaH_RbH_CNDF
    | f "CNDF" == 0xF       -> loaded ra rbE
    | always                -> [Set ra rbE]
    | Just c <- cndf        -> [Set ra (Sel c rbE raE)]
  Just Op.MOV32_RaH_mem32_CNDF
    | always                -> load32 (\v -> [Set ra v])
    | Just c <- cndf        -> load32 (\v -> [Set ra (Sel c v raE)])
  Just Op.SWAPF_RaH_RbH_CNDF
    | always                -> atOnce (ra, rbE) (rh (f "b"), raE)
    | Just c <- cndf        -> atOnce (ra, Sel c rbE raE) (rh (f "b"), Sel c raE rbE)
  Just Op.TESTTF_CNDF
    | always                -> [Set ftf (cnst 1), stfNew]
    | Just c <- cndf        -> [Set ftf c, stfNew]
  Just Op.MOVST0_FLAG | Just ss <- movst0 -> ss
  Just Op.I16TOF32_RaH_RbH  -> [Set ra (ofInteger (SExt (Trunc rbE :: E16)))]
  Just Op.I16TOF32_RaH_mem16 -> load16 (\v -> [Set ra (ofInteger (SExt v))])
  Just Op.UI16TOF32_RaH_RbH -> [Set ra (ofInteger (ZExt (Trunc rbE :: E16)))]
  Just Op.UI16TOF32_RaH_mem16 -> load16 (\v -> [Set ra (ofInteger (ZExt v))])
  Just Op.I32TOF32_RaH_RbH  -> [Set ra (ofInteger (SExt rbE))]
  Just Op.I32TOF32_RaH_mem32 -> load32 (\v -> [Set ra (ofInteger (SExt v))])
  Just Op.UI32TOF32_RaH_RbH -> [Set ra (ofInteger (ZExt rbE))]
  Just Op.UI32TOF32_RaH_mem32 -> load32 (\v -> [Set ra (ofInteger (ZExt v))])
  Just Op.F32TOI16_RaH_RbH  -> [Set ra (toInteger' F64SatS16)]
  Just Op.F32TOUI16_RaH_RbH -> [Set ra (toInteger' F64SatU16)]
  Just Op.F32TOI32_RaH_RbH  -> [Set ra (toInteger' F64SatS32)]
  Just Op.F32TOUI32_RaH_RbH -> [Set ra (toInteger' F64SatU32)]
  Just Op.MOVIZ_RaH_K16FHiHex -> [Set ra immHi]
  Just Op.MOVXI_RaH_K16FLoHex -> [Set ra (Bin Or (Bin And raE (k32 0xFFFF0000)) (k32 (f "I")))]
  Just Op.ZERO_RaH         -> [Set ra (k32 0)]
  Just Op.ZEROA            -> [ Set (rh n) (k32 0) | n <- [0 .. 7] ]
  Just Op.MOV16_mem16_RaH  -> store16 (Trunc raE)
  Just Op.MOVD32_RaH_mem32 | LMem a <- locRef d32 -> load32 (\v -> loaded ra v ++ [Store (Bin Add a (k32 2)) raE])
  -- the FPU's registers are in memory for this one
  Just Op.MOV32_Ind_0_Colon_16bitAddr_loc32 -> load32 (\v -> [maybe (Store (k32 (f "I")) v) (`Set` v) fpuAt])
  Just Op.MOV32_loc32_Ind_0_Colon_16bitAddr -> move32 (maybe (MemE (k32 (f "I"))) RegE fpuAt)
  -- the block runs once more than this says; its last instruction jumps back
  Just Op.RPTB_label_loc16 -> load16 (\v -> [Set rc (Bin Add (ZExt v) (k32 1))])
  Just Op.RPTB_label_KRC   -> [Set rc (k32 (f "C" + 1))]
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
    [Set sp (Bin Sub (RegE sp) (k16 2)), Set st1 (MemE (stack 0)), Set dp (MemE (stack 1))] ++ lostArp
  Just Op.PUSH_DP          -> pushes [RegE dp]
  Just Op.POP_DP           -> pops [into dp]
  Just Op.PUSH_ST0         -> pushes [st0Bits]
  Just Op.POP_ST0          -> pops [setST0]
  Just Op.PUSH_T_Colon_ST0 -> pushes [st0Bits, RegE t]
  Just Op.POP_T_Colon_ST0  -> pops [setST0, into t]
  Just Op.PUSH_ST1         -> pushes [RegE st1]
  Just Op.POP_ST1          -> pops [into st1] ++ lostArp
  Just Op.PUSH_IFR         -> pushes [RegE ifr]
  Just Op.POP_IFR          -> pops [into ifr]
  Just Op.PUSH_DBGIER      -> pushes [RegE dbgier]
  Just Op.POP_DBGIER       -> pops [into dbgier]
  Just Op.PUSH_AR1_Colon_AR0 -> pushes [RegE (ar 0), RegE (ar 1)]
  Just Op.POP_AR1_Colon_AR0  -> pops [into (ar 0), into (ar 1)]
  Just Op.PUSH_AR3_Colon_AR2 -> pushes [RegE (ar 2), RegE (ar 3)]
  Just Op.POP_AR3_Colon_AR2  -> pops [into (ar 2), into (ar 3)]
  Just Op.PUSH_AR5_Colon_AR4 -> pushes [RegE (ar 4), RegE (ar 5)]
  Just Op.POP_AR5_Colon_AR4  -> pops [into (ar 4), into (ar 5)]
  Just Op.PUSH_loc16       -> load16 (\v -> pushes [v])
  Just Op.POP_loc16        -> pops [move16]
  Just Op.PUSH_RPC         -> store32' 0xBD (RegE rpc)
  Just Op.POP_RPC          -> load32' 0xBE (\v -> [Set rpc v])
  -- the handler finds the registers on the stack and IRET puts them back;
  -- memory it may change, like any call
  Just Op.TRAP_KVectorNumber -> [Call (MemE (k32 (Chip.trapVector (f "C"))) :: E32) (Own registers) [] []]
  Just Op.INTR_INTx        -> [Call (MemE (k32 (Chip.trapVector (f "C"))) :: E32) (Own registers) [] []]
  Just Op.INTR_EMUINT      -> [Call (MemE (k32 (Chip.trapVector 17)) :: E32) (Own registers) [] []]
  Just Op.INTR_NMI         -> [Call (MemE (k32 (Chip.trapVector 18)) :: E32) (Own registers) [] []]
  -- the CPU's own business, by name
  Just Op.IDLE             -> [Intrinsic "IDLE"]
  Just Op.ABORTI           -> [Intrinsic "ABORTI"]
  Just Op.ESTOP1           -> [Intrinsic "ESTOP1"]
  Just Op.IACK_K16bit      -> [Intrinsic ("IACK(0x" ++ hx (f "C") ++ ")")]
  Just Op.SETC_XF          -> [Intrinsic "SETC(XF)"]
  Just Op.CLRC_XF          -> [Intrinsic "CLRC(XF)"]
  Just op | op `elem` [Op.C28MAP, Op.SETC_M0M1MAP] -> [Intrinsic "SETC(M0M1MAP)"]
          | op `elem` [Op.C27MAP, Op.CLRC_M0M1MAP] -> [Intrinsic "CLRC(M0M1MAP)"]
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
  Just Op.IRET             -> [Intrinsic "IRET", Ret]

  _ | take 7 syntax == "POP XAR" -> load32' 0xBE (\v -> [Set (r32 (drop 4 syntax)) v])  -- = MOVL XARn,*--SP
    | take 8 syntax == "PUSH XAR" -> store32' 0xBD (RegE (r32 (drop 5 syntax)))         -- = MOVL *SP++,XARn
    | Just ss <- rptLoc -> ss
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
    -- SETC / CLRC with a mask of status bits: SXM, OVM, TC and the carry are
    -- tracked, the others control the CPU.
    modeBits mn v =
      [ Set sxm (cnst v) | has 0 ] ++ [ Set ovm (cnst v) | has 1 ] ++ [ Set tc (cnst v) | has 2 ] ++ [ Set cf (cnst v) | has 3 ]
                          ++ [ Intrinsic (mn ++ "(" ++ intercalate ", " cpu ++ ")") | not (null cpu) ]
      where
        has n = odd (head raws `div` 2 ^ (n :: Int))
        cpu = [ nm | (n, nm) <- [(4, "INTM"), (5, "DBGM"), (6, "PAGE0"), (7, "VMAP")], has n ]
    -- What an unmodelled instruction may read. A pop
    -- reads no register a caller or a callee could have left a
    -- value in; saying so keeps it from looking like a use of the return
    -- registers of every function called before it.
    todoReads
      | take 4 syntax == "POP " = ReadsRegs [SomeReg sp]
      -- IN, OUT, UOUT: a location and an I/O port
      | mn' : _ <- words syntax, mn' `elem` ["IN", "OUT", "UOUT"] = ReadsRegs (concatMap stmtReads (load16 (\v -> [Store (k32 0) v])))
      | otherwise = ReadsAny
    -- the word n above the stack pointer
    stack n = Bin Add (ZExt (RegE sp)) (k32 n)
    -- RPT #count || x, as 'repeated' decodes it
    rptOf = case (stripPrefix rptSyntax syntax, insnOps insn) of
      (Just x, Field _ n : ops) -> Just (n + 1, insn { insnComment = Just x, insnOps = ops })
      _ -> Nothing
    -- RPT loc16 || x: the count is not known, so it is a loop
    rptLoc = case (stripPrefix rptLocSyntax syntax, insnOps insn) of
      (Just x, Field _ l : ops) ->
        let d = decodeLoc16 l
        in (\ss -> locPre d ++ Set rc (Bin Add (ZExt (locRValue d)) (k32 1)) : locPost d ++ ss)
             <$> repeatLoop insn { insnComment = Just x, insnOps = ops }
      _ -> Nothing
    -- An instruction run RC times, at least once. The jump over nothing
    -- makes a block of what comes after it, at the next address.
    repeatLoop x = (\steps -> IfGoto (cnst 1) (addr + 1) : go steps) <$> turns x
      where
        go [s]      = s ++ down ++ [IfGoto (Rel Ne (RegE rc) (k32 0)) (addr + 1)]
        go (s : ss) = s ++ down ++ [IfGoto (Rel Eq (RegE rc) (k32 0)) next] ++ go ss
        go []       = []
        down = [Set rc (Bin Sub (RegE rc) (k32 1))]
    -- What a repeated instruction does, turn and turn about; Nothing if that
    -- is not what it does alone, or it is not lifted.
    turns x = case opOf =<< insnComment x of
      Just Op.MACF32_R7H_R3H_mem32_IndXAR7_Inc -> Just [macXar7 x (rh 3) (rh 2), macXar7 x (rh 7) (rh 6)]
      Just op | op `elem` [ Op.SUBCU_ACC_loc16, Op.SUBCUL_ACC_loc32, Op.MOV_loc16_Ind_0_Colon_16bit
                          , Op.MOV_Ind_0_Colon_16bit_loc16, Op.MAC_P_loc16_0_Colon_pma, Op.XMAC_P_loc16_Ind_pma, Op.XMACD_P_loc16_Ind_pma
                          , Op.XPREAD_loc16_IndAL, Op.XPWRITE_IndA_loc16, Op.PREAD_loc16_IndXAR7, Op.PWRITE_IndXAR7_loc16 ] -> Nothing
              | any unlifted once -> Nothing
              | otherwise -> Just [once]
        where once = liftOne x
      _ -> Nothing
    macXar7 x s a =
      let d = decodeLoc32 (fieldVal "L" (insnOps x))
      in locPre d ++ [Set s (Bin (Fp FAdd) (RegE s) (RegE a)), Set a (Bin (Fp FMul) (locRValue d) atXar7_32)]
         ++ locPost d ++ xar7Up 2 ++ [stfNew]
    -- An instruction run n times; Nothing if that is not simply n copies of
    -- it, or too many. (Where the repeated form counts an address up that
    -- the single one does not, there is a case for it or Nothing.)
    repeatN n x = case opOf =<< insnComment x of
      Just Op.PREAD_loc16_IndXAR7 | n <= 32 -> pread n
      Just Op.PWRITE_IndXAR7_loc16 | n <= 32 -> pwrite n
      -- TI's unsigned division (SPRU430's examples):
      --   MOVU ACC,num; RPT #15 || SUBCU ACC,den  ->  AL = num / den, AH = num % den
      -- exact when the quotient fits 16 bits, i.e. AH < den on entry
      Just Op.SUBCU_ACC_loc16 | n == 16 -> Just (load16 (\v ->
        let q = Bin UDiv accE (ZExt v)
            m = Bin UMod accE (ZExt v)
        in Set acc (Bin Or (Shift Shl m (k32 16)) (Bin And q (k32 0xFFFF))) : unkC ++ nz32 acc))
      --   MOVB ACC,#0; MOVL P,num; RPT #31 || SUBCUL ACC,den  ->  P = num / den, ACC = num % den
      -- and, with the remainder of the upper half still in ACC, the lower
      -- half of a division of 64 bits: exact when ACC < den on entry
      Just Op.SUBCUL_ACC_loc32 | n == 32 -> Just (load32 (\v ->
        let exact op s = Sel (Rel Eq accE (k32 0)) (Bin op pE v) (Sel (Rel ULt accE v) (Trunc (Bin op accP (ZExt v))) (Unk s))
        in [ Set cmpQ (exact UDiv "subcul_step(P)")
           , Set acc  (exact UMod "subcul_step(ACC)")
           , Set p    (RegE cmpQ) ] ++ unkC ++ nz32 acc))
      _ | Just steps <- turns x ->
            if all null steps then Just []
            else if n <= 32 then Just (concat (take (fromInteger n) (cycle steps)))
            else (Set rc (k32 n) :) <$> repeatLoop x
        | otherwise -> Nothing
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
    pwrite n
      | any setsXar7 (copy 0) = Nothing
      | otherwise = Just (concat [ copy i | i <- [0 .. n - 1] ])
      where copy i = load16 (\v -> [Store (Bin Add (RegE (xar 7)) (k32 i)) v])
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
    targetHigh  = 0x3F0000 + fromInteger (f "C")
    highAL = Bin Or (k32 0x3F0000) (ZExt (RegE (r16 "AL"))) :: E32
    xarN   = RegE (xar (f "n"))
    ar0    = ZExt (RegE (ar 0)) :: E32
    cmpr o = [Set tc (Rel o (RegE (ar 0)) (Trunc currentXar))]
    currentUp e   = stepCurrent (\x -> Bin Add x e)
    currentDown e = stepCurrent (\x -> Bin Sub x e)
    newArp = [Set arp (cnst (f "n"))]
    -- the register is tested as it was before it moves
    xbanz moves = Set cmpQ (Bin And currentXar (k32 0xFFFF)) : moves ++ [IfGoto (Rel Ne (RegE cmpQ) (k32 0)) targetHigh]
    onlyIf cond ss
      | isUnconditional cond = ss
      | Just (before, c) <- tested cond = before ++ IfGoto (Not c) next : ss
      | otherwise = [Todo syntax ReadsAny]
    branch cond tgt
      | isUnconditional cond = [Goto tgt]
      | otherwise = case tested cond of
          Just (before, c) -> before ++ [IfGoto c tgt]
          Nothing -> [Todo (syntax ++ " [COND=0x" ++ hx cond ++ "]") ReadsAny, Goto tgt]

    condition c = condExpr c (RegE cmpW) (RegE cmpL) (RegE cmpR) (RegE cf) (RegE vf) (RegE tc)
    -- A condition for an instruction to decide on, and what comes before it:
    -- to test V is to clear it.
    tested c
      | testsV c  = (,) [Set vfWas (RegE vf), Set vf (cnst 0)] <$> condExpr c (RegE cmpW) (RegE cmpL) (RegE cmpR) (RegE cf) (RegE vfWas) (RegE tc)
      | otherwise = (,) [] <$> condition c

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
    -- does to the other flags beside it: they cannot be left out.
    setAX  cv = withEffect cv (Set ax) ++ nz16 ax
    setACC cv = withEffect cv (Set acc) ++ nz32 acc
    -- ACC takes the last product and P the next. That one is computed first:
    -- its operand may be ACC.
    nextP v accum = Set cmpQ v : setACC accum ++ [Set p (RegE cmpQ)]
    setP   cv = withEffect cv (Set p) ++ nz32 p
    -- (from the value, before the store: the next branch sees what was written)
    rmw16 op2 o b = let cv = op2 o rval16 b in locPre d16 ++ nz16of (stored cv) (k16 0) ++ withEffect cv (locStore d16) ++ locPost d16
    rmw32 op2 o b = let cv = op2 o rval32 b in locPre d32 ++ nz32of (stored cv) (k32 0) ++ withEffect cv (locStore d32) ++ locPost d32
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
          (before, c) <- tested (f "COND")
          Just $ before ++ case locRef d of
            -- the address is the one before the step: taken back, or, if
            -- the step is no plain one, kept
            LMem a | (kept, back) <- case locPost d of
                        []                                -> ([], a)
                        [Set r (Bin Add (RegE r') _)] | regName r == regName r' -> ([], Bin Sub a (k32 size))
                        _                                 -> ([Set cmpQ a], RegE cmpQ)
                   -> locPre d ++ kept ++ locPost d
                      ++ [IfGoto (Not c) next, Store back v]
            _ | null flags -> [locStore d (Sel c v (locRValue d))]
              | otherwise  -> IfGoto (Not c) next : locStore d v : flags
    next = addr + fromIntegral (insnUnits insn)

    absACC = ( Effect (Carry (cnst 0)) (Saturates (Sel (Rel Lt accE (k32 0)) (negated accE) (signed64 accE)))
             , Sel (Rel Lt accE (k32 0)) (Un Neg accE) accE )
    -- by the overflow counter: above, below or as it is
    clamped :: E32 -> E32 -> E32 -> E32
    clamped hi lo v = Sel (Rel Gt (RegE ovc) (cnst 0)) hi (Sel (Rel Lt (RegE ovc) (cnst 0)) lo v)
    addCarry v =
      let wide = Bin Add (Bin Add (ZExt accE) (ZExt v)) (ZExt (RegE cf)) :: Expr 'W64
      in (Effect (Carry (Trunc (Shift Shr wide (k32 32)))) (Counts (Bin Add (Bin Add (signed64 accE) (signed64 v)) (ZExt (RegE cf)))), Bin Add (Bin Add accE v) (ZExt (RegE cf)))
    subBorrow v =
      let borrow = ZExt (Not (RegE cf))
      in ( Effect (Carry (Rel UGe (ZExt accE :: Expr 'W64) (Bin Add (ZExt v) (ZExt (Not (RegE cf))))))
                  (Counts (Bin Sub (Bin Sub (signed64 accE) (signed64 v)) (ZExt (Not (RegE cf)))))
         , Bin Sub (Bin Sub accE v) borrow )
    shiftSxm n = (fst (shift2 Shr accE n), Sel (RegE sxm) (Shift Sar accE n) (Shift Shr accE n))
    countT m = Bin And (RegE t) (k16 m)
    shlK k v = Shift Shl v (k32 k) :: E32
    imm16    = shlK (f "SHFT") (ext (k16 (f "C")))

    pE       = RegE p
    shiftedP = shiftPM pE
    -- PM is a shift left, or (negative, as two's complement) an arithmetic
    -- shift right
    shiftPM :: E32 -> E32
    shiftPM v = Sel pmLeft (Shift Shl v (RegE pm)) (Shift Sar v (Un Neg (RegE pm)))
    pmLeft    = Rel Ge (RegE pm) (cnst 0)
    -- the bits of ST0 for it: 0 is +1, 1 is 0, 2 is -1 and so on (AMODE = 0)
    pmOf :: E32 -> Expr 'W8
    pmOf v    = Bin Sub (cnst 1) (Bin And (Trunc v) (cnst 7))
    high v   = Trunc (Shift Shr v (k32 16)) :: E16
    lowProduct :: (E32 -> Expr 'W64) -> E32 -> E32 -> E32
    lowProduct y a v = Sel pmLeft (Shift Shl (Bin Mul a v) (RegE pm))
                                  (Trunc (Shift Shr (Bin Mul (SExt a) (y v)) (Un Neg (RegE pm))))
    isEqual  = fromMaybe (Unk "Z") (condition 0x1)
    isLess   = fromMaybe (Unk "N") (condition 0x4)
    atXar7   = [ Op.MAC_P_loc16_IndXAR7, Op.MAC_P_loc16_IndXAR7_Inc, Op.IMACL_P_loc32_IndXAR7, Op.IMACL_P_loc32_IndXAR7_Inc
               , Op.QMACL_P_loc32_IndXAR7, Op.QMACL_P_loc32_IndXAR7_Inc, Op.DMAC_ACC_Colon_P_loc32_IndXAR7
               , Op.DMAC_ACC_Colon_P_loc32_IndXAR7_Inc ]
    xar7Up n = [Set (xar 7) (Bin Add (RegE (xar 7)) (k32 n))]
    atXar7_32 = MemE (RegE (xar 7)) :: E32
    mac16 :: E16 -> [Stmt] -> [Stmt]
    mac16 y after = load16 (\v -> Set t v : nextP (Bin Mul (SExt (RegE t)) (SExt y)) (arith2 Add accE shiftedP)) ++ after
    imacl after = load32 (\v -> nextP (lowProduct SExt v atXar7_32) (arithU Add accE pE)) ++ after
    qmacl after = load32 (\v -> nextP (high64 (Bin Mul (SExt v) (SExt atXar7_32) :: Expr 'W64)) (arith2 Add accE shiftedP)) ++ after
    dmac after = load32 (\v ->
      let both :: (E32 -> E32) -> E32
          both g = shiftPM (Bin Mul (g (RegE xt)) (g (RegE cmpQ)))
      in [Set xt v, Set cmpQ atXar7_32] ++ setACC (arith2 Add accE (both (\x -> Shift Sar x (k32 16))))
         ++ [Set p (Bin Add pE (both (\x -> SExt (Trunc x :: E16))))]) ++ after
    -- One step of a normalization: while the top two bits are the same,
    -- ACC moves up and the register counts. TC says there was none to do.
    -- (given how to choose between a register moved on and as it was)
    norm :: ((E32 -> E32 -> E32) -> [Stmt]) -> [Stmt]
    norm moved =
      [ Set tc (Logic LOr (Rel Eq accE (k32 0)) (Rel Lt (Bin Xor accE (Shift Shl accE (k32 1))) (k32 0))) ]
      ++ moved (\on same -> Sel (RegE tc) same on) ++
      [ Set acc (Sel (RegE tc) accE (Shift Shl accE (k32 1))) ] ++ nz32 acc
    loopWhile o = load16 (\v -> nz16of (Bin And v (k16 (f "C"))) (k16 0)) ++ [IfGoto (Rel o (RegE cmpL) (k32 0)) addr]
    -- ST0: the modes and flags are in registers of their own
    st0Bits = foldr (Bin Or) (Shift Shl (SExt (RegE ovc)) (k16 10))
      [ ZExt (RegE sxm), up 1 (RegE ovm), up 6 (RegE vf), up 2 (RegE tc), up 3 (RegE cf), up 4 isEqual, up 5 isLess
      , Shift Shl (ZExt (Bin And (Bin Sub (cnst 1) (RegE pm)) (cnst 7))) (k16 7) ]
      where up :: Integer -> Expr 'W1 -> E16
            up n b = Shift Shl (ZExt b) (k16 n)
    setST0 :: E16 -> [Stmt]
    setST0 v =
      [ Set cmpQ (ZExt v), Set sxm (bit 0), Set ovm (bit 1), Set vf (bit 6), Set ovc (Trunc (Shift Sar (Trunc q :: E16) (k16 10))), Set tc (bit 2), Set cf (bit 3), Set pm (pmOf (Shift Shr q (k32 7)))
      , Set cmpW (cnst 32), Set cmpR (k32 0), Set cmpL (Sel (bit 4) (k32 0) (Sel (bit 5) (k32 0x80000000) (k32 1))) ]
      where q = RegE cmpQ
            bit :: Integer -> Expr 'W1
            bit n = Trunc (Shift Shr q (k32 n))
    -- the FPU's registers, as the opcodes name them
    ra  = rh (f "a")
    rdR = rh (f "d")
    raE = RegE ra
    rbE = RegE (rh (f "b"))
    rcE = RegE (rh (f "c"))
    reE = RegE (rh (f "e"))
    rfE = RegE (rh (f "f"))
    immHi = k32 (f "I" * 0x10000)
    fpuAt = lookup (f "I") [ (0xF12 + 4 * n, rh n) | n <- [0 .. 7] ]
    -- 0 - x would give +0 for 0
    minus = Bin (Fp FSub) (k32 0x80000000)
    ofInteger :: Expr 'W64 -> E32
    ofInteger = Trunc . Un (FpTo S64ToF32)
    toInteger' :: FpFun -> E32
    toInteger' g = Trunc (Un (FpTo g) (Un (FpTo F32ToF64) (ZExt rbE)) :: Expr 'W64)
    -- two results of the registers as they were
    atOnce :: (Reg 'W32, E32) -> (Reg 'W32, E32) -> [Stmt]
    atOnce (r, x) (s, y)
      | not (r `readBy` y) = [Set r x, Set s y]
      | not (s `readBy` x) = [Set s y, Set r x]
      | otherwise          = [Set cmpQ x, Set s y, Set r (RegE cmpQ)]
    readBy r e = or [ regName r == regName r' | SomeExpr (RegE r') <- subExprs e ]
    macf s a = atOnce (s, Bin (Fp FAdd) (RegE s) (RegE a)) (rdR, Bin (Fp FMul) reE rfE) ++ load32 (loaded ra)
    -- STF as a whole is read by what saves it, and not taken apart for that
    stfNew = Set stf (Unk "fpu_flags(STF)")
    floatFlags a b = [Set cmpFL a, Set cmpFR b, stfNew]
    setFloat v = Set ra v : floatFlags raE (k32 0)
    loaded r v = [Set r v, Set cmpFI (RegE r)] ++ floatFlags (RegE r) (k32 0)
    always = f "CNDF" `elem` [0xE, 0xF]
    cndf   = cndfExpr (f "CNDF") (RegE cmpFL) (RegE cmpFR) (RegE ftf)
    -- some of STF's flags, from its bits: NF 2, ZF 3, NI 4, ZI 5, TF 6
    stfFlags :: Integer -> (Integer -> Expr 'W1) -> [Stmt]
    stfFlags which value =
      [ Set cmpFL (Sel (new 3 (Rel (FpIs FEq) (RegE cmpFL) (RegE cmpFR))) (k32 0)
                       (Sel (new 2 (Rel (FpIs FLt) (RegE cmpFL) (RegE cmpFR))) (k32 0xBF800000) (k32 0x3F800000))) | has 2 || has 3 ]
      ++ [ Set cmpFR (k32 0) | has 2 || has 3 ]
      ++ [ Set cmpFI (Sel (new 5 (Rel Eq (RegE cmpFI) (k32 0))) (k32 0) (Sel (new 4 (Rel Lt (RegE cmpFI) (k32 0))) (k32 0x80000000) (k32 1))) | has 4 || has 5 ]
      ++ [ Set ftf (value 6) | has 6 ]
      where has n = odd (which `div` 2 ^ n)
            new n old = if has n then value n else old
    -- flags of the FPU to those of the CPU: N and Z of one kind, or of none
    movst0 = case [ n | n <- [2 .. 5], has n ] of
      []     -> Just others
      [2, 4] -> Just (others ++ [Set cmpW (cnst 1), Set cmpL (RegE cmpFL), Set cmpR (RegE cmpFR)])   -- NF, ZF
      [3, 5] -> Just (others ++ nz32 cmpFI)                                                          -- NI, ZI
      _      -> Nothing
      where
        others = [ Set r (RegE ftf) | has 7, r <- [tc, cf] ] ++ [ Set vf (Unk "fpu_overflow(STF)") | has 0 || has 1 ]
        has n = odd (f "F" `div` 2 ^ (n :: Int))
    -- pushes and pops of 16-bit values, the low word first
    pushes :: [E16] -> [Stmt]
    pushes es = [ Store (stack i) e | (i, e) <- zip [0 ..] es ] ++ [Set sp (Bin Add (RegE sp) (k16 (toInteger (length es))))]
    pops :: [E16 -> [Stmt]] -> [Stmt]
    pops ks   = Set sp (Bin Sub (RegE sp) (k16 (toInteger (length ks)))) : concat [ k (MemE (stack i)) | (i, k) <- zip [0 ..] ks ]
    -- ARP is in ST1, which is not taken apart
    lostArp = [Set arp (Unk "ARP")]
    into :: Reg 'W16 -> E16 -> [Stmt]
    into rg v = [Set rg v]
    highProduct :: (E32 -> Expr 'W64) -> (E32 -> Expr 'W64) -> E32 -> E32
    highProduct x y v = high64 (Bin Mul (x (RegE xt)) (y v))

    accP     = Bin Or (Shift Shl (ZExt accE) (k32 32)) (ZExt pE) :: Expr 'W64
    high64 :: Expr 'W64 -> E32
    high64 v = Trunc (Shift Shr v (k32 32)) :: E32
    -- each half is set from the old ones: the one the other needs comes last
    shiftR64 o n = [ Set cf (bitBelow accP n), Set p (Trunc (Shift o accP n)), Set acc (Shift o accE n) ] ++ nzAccP
    shiftL64 n   = [ Set cf (bitAbove accP n), Set acc (high64 (Shift Shl accP n)), Set p (Shift Shl pE n) ] ++ nzAccP
    -- N and Z of all 64 bits: the high half's sign, and no bit set
    nzAccP = nz32of accOrP (k32 0)
    accOrP = Bin Or accE (ZExt (Rel Ne pE (k32 0))) :: E32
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

rptLocSyntax :: String
rptLocSyntax = "RPT loc16 || "

-- | C28x register file and TI C28x C calling convention (SPRU514):
-- 16-bit args in AL, AH; 32-bit in ACC; 64-bit in ACC:P; pointers in XAR4, XAR5; the
-- address for a struct result in XAR6; floats in R0H-R3H. XAR1-3 and R4H-R7H
-- are save-on-entry; the rest are save-on-call. DP is reloaded after calls.
regModel :: RegModel
regModel = RegModel
  { rmViews      = views $ [("ACC", ["AL", "AH"]), ("P", ["PL", "PH"]), ("XT", ["TL", "T"])]
                     ++ [ ("XAR" ++ show n, ["AR" ++ show n]) | n <- [0 .. 7 :: Int] ]
  , rmVirtual    = \r -> r `elem` ["DP", "sxm", "pm", "ovm", "arp"] || take 4 r == "cmp."
  , rmModes      = ["DP", "sxm", "pm", "ovm", "arp"]
    -- compiled code assumes SPM 0 and OVM 0 when it is entered and when a
    -- call returns; the interrupt handlers set them before they call any
  , rmModesAtCalls = [("pm", 0), ("ovm", 0)]
  , rmArgRegs    = ["ACC", "AL", "AH", "P", "PL", "PH", "XAR4", "AR4", "XAR5", "AR5", "XAR6"] ++ floatArgs
    -- the low half of a 64-bit argument (ACC:P); where to put a struct result
  , rmRareArgs   = ["P", "XAR6"] ++ floatArgs
  , rmPair       = Just ("P", "ACC")
  , rmFloatReg   = (`elem` floatArgs)
  , rmCallerSave = ["ACC", "AL", "AH", "P", "PL", "PH", "XT", "T", "TL", "DP", "sxm", "pm", "ovm", "arp", "cmp.v", "cmp.ovc", "cmp.tc", "cmp.w", "cmp.lhs", "cmp.rhs", "cmp.c", "cmp.cnew"]
                   ++ ["STF", "RC", "cmp.fl", "cmp.fr", "cmp.fi", "cmp.ftf"] ++ floatArgs
                   ++ concat [["XAR" ++ show n, "AR" ++ show n] | n <- [0, 4, 5, 6, 7 :: Int]]
  , rmRetRegs    = ["ACC", "P", "XAR4", "R0H"]     -- 16-bit in AL, 32-bit in ACC, 64-bit in ACC:P, pointers in XAR4, floats in R0H
  , rmRareRets   = []
  , rmArgOrder   = [map (: []) floatArgs]
  , rmRegs       = regFile registers
  , rmSP         = Just "SP"
  , rmStackDown  = False                    -- C28x stacks grow upward
  , rmLinkReg    = Just "XAR7"              -- FFC's; LCR pushes the return address itself
  , rmCallPush   = 2                      -- LCR pushes the 32-bit return address
  , rmControl    = (`lookup` [ (r, Declared ("extern " ++ t ++ " " ++ r ++ ";"))
                              | (r, t) <- [ ("IER", "cregister volatile unsigned int"), ("IFR", "cregister volatile unsigned int")
                                          , ("ST1", "volatile uint16_t"), ("DBGIER", "volatile uint16_t"), ("RPC", "volatile uint32_t") ] ])
  , rmDeclares   = \used -> instructions ++ Chip.declares used
  , rmDevice     = Chip.device
  , rmHandler    = Just Handler { hdReturn = "IRET", hdCompiler = ["ASP", "NASP", "CLRC(PAGE0)", "C28ADDR"], hdKeyword = "__interrupt"
                              , hdVector = Chip.isVector }
  , rmCodeBits   = 0
  , rmCodePtr    = const Nothing          -- code and data pointers look alike
  , rmMemSym     = Chip.memSym
  , rmPtrSym     = Chip.ptrSym
  , rmAddrBits   = 32
  , rmIntBits    = 16
  , rmPointerArgs = ["XAR4", "XAR5"]
  }
  where
    floatArgs = ["R0H", "R1H", "R2H", "R3H"]
    -- the 'Intrinsic's above, as TI's compiler takes them
    instructions =
      [ "#define " ++ i ++ " __asm(\" " ++ i ++ "\")" | i <- ["EALLOW", "EDIS", "IDLE", "ABORTI", "ESTOP0", "ESTOP1", "ASP", "NASP", "C28ADDR", "IRET"] ]
      ++ [ "#define DINT __asm(\" SETC INTM\")", "#define EINT __asm(\" CLRC INTM\")"
         , "#define SETC(...) __asm(\" SETC \" #__VA_ARGS__)", "#define CLRC(...) __asm(\" CLRC \" #__VA_ARGS__)"
         , "#define IACK(n) __asm(\" IACK #\" #n)" ]

-- | For the byte instructions: @*+XARn[3bit]@, @*+XARn[AR0]@ and
-- @*+XARn[AR1]@ give a byte offset from XARn (SPRU430, e.g. MOVB AX.LSB).
byteOffset :: Integer -> Maybe (Reg 'W32, E32)
byteOffset code
  | code >= 0xC0 = Just (xar (code `mod` 8), k32 ((code `div` 8) `mod` 8))
  | code >= 0x90, code < 0xA0 =
      Just (xar (code `mod` 8), ZExt (RegE (ar (if code < 0x98 then 0 else 1))))
  | otherwise = Nothing

-- | What an instruction does to the flags that not every result sets.
data Effect = Effect { efCarry :: !Carry, efOver :: !Over }

data Carry
  = Keep                  -- ^ leaves it (loads, moves, logic)
  | Carry !(Expr 'W1)     -- ^ sets it to this, of the values before

-- | What it does to V, the overflow counter OVC and, in overflow mode (OVM),
-- the result. Each has the exact result, which overflows if it does not
-- fit. V stays set until a condition tests it.
data Over
  = NoOver
  | Sticky !(Expr 'W64)                 -- ^ sets V
  | Afresh !(Expr 'W64)                 -- ^ sets or clears V
  | Saturates !(Expr 'W64)              -- ^ sets V; saturates (ABS, NEG)
  | Counts !(Expr 'W64)                 -- ^ sets V; saturates, or else counts
  | Unsigned !(Expr 'W64) !(Expr 'W8)   -- ^ sets V; counts carries or borrows, as given

-- | Store a result and set the flags but N and Z. The CPU does it all at
-- once, from the values before: the new carry may need the register that
-- the result goes to, and the result the old carry (ADDCL, ROL). This is the
-- only place that takes an 'Effect' apart, so no instruction can get the
-- order wrong. (No result needs V or OVC.)
withEffect :: (Effect, Expr w) -> (Expr w -> Stmt) -> [Stmt]
withEffect cv@(Effect c o, v) store = over ++ case c of
  Keep -> [store (stored cv)]
  Carry e
    | or [ regName r == regName cf | SomeExpr (RegE r) <- subExprs v ] -> [Set cfNew e, store (stored cv), Set cf (RegE cfNew)]
    | otherwise -> [Set cf e, store (stored cv)]
  where
    over = case o of
      NoOver       -> []
      Sticky x     -> [orV (outside x)]
      Afresh x     -> [Set vf (outside x)]
      Saturates x  -> [orV (outside x)]
      Counts x     -> [orV (outside x), count (Sel (RegE ovm) (cnst 0) (Sel (above v x) (cnst 1) (Sel (below v x) (cnst (-1)) (cnst 0))))]
      Unsigned x n -> [orV (outside x), count n]
    outside x = Logic LOr (above v x) (below v x)
    count n = Set ovc (sixBits (Bin Add (RegE ovc) n))

-- | The result as it is stored: in overflow mode, the nearest there is.
stored :: (Effect, Expr w) -> Expr w
stored (Effect _ o, v) = case o of
  Saturates x -> nearest v x
  Counts x    -> nearest v x
  _           -> v

nearest :: Expr w -> Expr 'W64 -> Expr w
nearest v x = case widthOf v of
  SW32 -> Sel (RegE ovm) (Trunc (Un Sat32 x)) v
  _    -> v

-- | Whether an exact result is too large, or too small, for a width.
above, below :: Expr w -> Expr 'W64 -> Expr 'W1
above v x = Rel Gt x (cnst (2 ^ (bitsW (widthOf v) - 1) - 1))
below v x = Rel Lt x (cnst (negate (2 ^ (bitsW (widthOf v) - 1))))

orV :: Expr 'W1 -> Stmt
orV e = Set vf (Logic LOr e (RegE vf))

-- | The overflow counter has six bits, and a sign.
sixBits :: Expr 'W8 -> Expr 'W8
sixBits e = Shift Sar (Shift Shl e (k16 2)) (k16 2)

signed64, negated :: Expr w -> Expr 'W64
signed64 e = case widthOf e of
  SW1  -> SExt e
  SW8  -> SExt e
  SW16 -> SExt e
  SW32 -> SExt e
  SW64 -> e
negated e = Un Neg (signed64 e)

onCarry :: (Expr 'W1 -> Expr 'W1) -> Effect -> Effect
onCarry g e = case efCarry e of
  Keep    -> e
  Carry c -> e { efCarry = Carry (g c) }

-- | Sets the carry and no other of these flags.
carry :: Expr 'W1 -> Effect
carry c = Effect (Carry c) NoOver

-- | A result that leaves them.
keepC :: Expr w -> (Effect, Expr w)
keepC v = (Effect Keep NoOver, v)

logic2 :: BinOp -> Expr w -> Expr w -> (Effect, Expr w)
logic2 o a b = keepC (Bin o a b)

-- | An addition sets the carry if it does not fit unsigned, a subtraction
-- unless it borrows. Signed overflow is counted in ACC and 32-bit memory,
-- not at 16 bits.
arith2 :: BinOp -> Expr w -> Expr w -> (Effect, Expr w)
arith2 o a b = (Effect (Carry (carryOf o a b)) ((case widthOf a of { SW32 -> Counts; _ -> Sticky }) (exactly o a b)), Bin o a b)

-- | The unsigned forms (ADDUL, SUBUL) count carries up and borrows down,
-- whatever the overflow mode is.
arithU :: BinOp -> Expr w -> Expr w -> (Effect, Expr w)
arithU o a b = (Effect (Carry c) (Unsigned (exactly o a b) n), Bin o a b)
  where c = carryOf o a b
        n = case o of { Sub -> Sel c (cnst 0) (cnst (-1)); _ -> ZExt c }

carryOf :: BinOp -> Expr w -> Expr w -> Expr 'W1
carryOf o a b = case o of { Sub -> Rel UGe a b; _ -> Rel ULt (Bin o a b) a }

exactly :: BinOp -> Expr w -> Expr w -> Expr 'W64
exactly o a b = Bin o (signed64 a) (signed64 b)

-- | A shift leaves the last bit shifted out in the carry; 0 for no shift.
shift2 :: ShOp -> Expr w -> E16 -> (Effect, Expr w)
shift2 o a n = (carry (case o of { Shl -> bitAbove a n; _ -> bitBelow a n }), Shift o a n)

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
