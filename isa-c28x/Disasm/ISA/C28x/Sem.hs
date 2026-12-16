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
-- registers (cmp.w/cmp.lhs/cmp.rhs for N/Z/C, tc for TC), as are the mode
-- bits that change meaning (DP page, SXM, PM); their widths are in
-- "Disasm.ISA.C28x.Regs". 'regModel' tells the CPU-agnostic passes about
-- register overlap and the calling convention.
module Disasm.ISA.C28x.Sem
  ( semantics
  , liftInsn
  , liftT
  , regModel
  ) where

import           Data.Char (isDigit)
import           Data.List (intercalate)
import qualified Data.Map.Strict as M
import           Data.Maybe (fromMaybe)
import           Data.Word (Word16)
import           Disasm.Core
  ( Instruction(insnAddr, insnComment, insnMnemonic, insnOps, insnRaw)
  , Operand(Field)
  , Semantics
  , mkSemantics
  , semLift
  )
import           Disasm.IR
  ( RegModel
        ( RegModel, rmAddrBits, rmArgRegs, rmArgsPositional, rmCallerSave, rmCallPush, rmCodeBits,
          rmCodePtr, rmIO, rmLinkReg, rmMemSym, rmModes, rmModesAtCalls, rmPtrSym, rmRegs,
          rmRetRegs, rmSP, rmStackDown, rmViews, rmVirtual )
  )
import qualified Disasm.IR as L
import           Disasm.IR.Lower (lowerStmt)
import           Disasm.IR.Typed
  ( BinOp(Add, And, Mul, Or, Sub, UDiv, UMod, Xor)
  , Conv(Own)
  , Expr(Bin, Logic, MemE, RegE, Rel, Sel, SExt, Shift, Trunc, Un, Unk, ZExt)
  , LogOp(LAnd)
  , Reads(ReadsAny, ReadsRegs)
  , Reg(regName)
  , RelOp(Eq, Lt, Ne)
  , ShOp(Sar, Shl, Shr)
  , SomeReg(SomeReg)
  , Stmt(Call, Goto, IfGoto, Intrinsic, Ret, Set, Store, Todo)
  , UnOp(Inv, Neg)
  , W(W16, W32, W64, W8)
  , cnst
  , regFile
  , std
  )
import           Disasm.ISA.C28x.Cond (condExpr, isUnconditional)
import qualified Disasm.ISA.C28x.F2806x as Chip
import           Disasm.ISA.C28x.Loc
  ( LocDecode(locPost, locPre)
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
  , rpt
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

-- | Lift one instruction to zero or more IR statements.
-- | The table's encoding of a decoded instruction, by its syntax (every
-- decoded instruction comes from a row; a placeholder has none). Lifter
-- cases match 'Op' constructors, so a case for an encoding the table does
-- not have does not compile.
opOf :: String -> Maybe Op.Op
opOf s = M.lookup s opBySyntax

opBySyntax :: M.Map String Op.Op
opBySyntax = M.fromList [ (patSyntax pt, patOp pt) | pt <- patterns ]

liftT :: Instruction -> [Stmt]
liftT insn = case opOf syntax of
  -- page register -------------------------------------------------------
  Just Op.MOVW_DP_K16bit   -> [Set dp (k16 (f "C"))]

  -- loc16 <- immediate / register --------------------------------------
  Just Op.MOV_loc16_K0     -> store16 (k16 0)
  Just Op.MOV_loc16_K16bit -> store16 (k16 (f "C"))
  Just Op.MOV_loc16_AX     -> store16 axE
  Just Op.OR_loc16_K16bit  -> store16 (Bin Or  rval16 (k16 (f "C")))
  Just Op.AND_loc16_K16bitSigned -> store16 (Bin And rval16 (k16 (f "C")))
  Just Op.INC_loc16        -> store16 (Bin Add rval16 (k16 1))
  Just Op.DEC_loc16        -> store16 (Bin Sub rval16 (k16 1))
  Just Op.MOVB_loc16_K8bit_COND
    | f "COND" == 0xF     -> store16 (k16 (f "C"))                 -- UNC
    | otherwise           -> [Todo (syntax ++ " [COND=0x" ++ hx (f "COND") ++ "]") ReadsAny]

  -- AX/ACC <- ...  (these also set the N/Z flags -> nz) ----------------
  Just Op.MOV_AX_loc16     -> load16 (\v -> Set ax v : nz16 ax)
  Just Op.MOVB_AX_K8bit    -> Set ax (k16 (f "C")) : nz16 ax
  Just Op.MOVB_ACC_K8bit   -> Set acc (k32 (f "C")) : nz32 acc
  Just Op.ANDB_AX_K8bit    -> Set ax (Bin And axE (k16 (f "C"))) : nz16 ax
  Just Op.XORB_AX_K8bit    -> Set ax (Bin Xor axE (k16 (f "C"))) : nz16 ax
  Just Op.ADDB_AX_K8bitSigned -> Set ax (Bin Add axE (s8imm (f "C"))) : nz16 ax
  Just Op.ADDB_SP_K7bit    -> [Set sp (Bin Add (RegE sp) (k16 (f "C")))]
  Just Op.SUBB_SP_K7bit    -> [Set sp (Bin Sub (RegE sp) (k16 (f "C")))]
  Just Op.ADD_AX_loc16     -> load16 (\v -> Set ax (Bin Add axE v) : nz16 ax)
  Just Op.SUB_AX_loc16     -> load16 (\v -> Set ax (Bin Sub axE v) : nz16 ax)
  Just Op.AND_AX_loc16     -> load16 (\v -> Set ax (Bin And axE v) : nz16 ax)
  Just Op.OR_AX_loc16      -> load16 (\v -> Set ax (Bin Or  axE v) : nz16 ax)
  Just Op.XOR_AX_loc16     -> load16 (\v -> Set ax (Bin Xor axE v) : nz16 ax)
  -- read-modify-write on loc16: flags from the result, recorded before the
  -- store so the following branch sees the value written (SPRU430)
  Just Op.XOR_loc16_AX     -> rmw16 (\v -> Bin Xor v axE)
  Just Op.XOR_loc16_K16bit -> rmw16 (\v -> Bin Xor v (k16 (f "C")))
  Just Op.SUBR_loc16_AX    -> rmw16 (\v -> Bin Sub axE v)
  Just Op.ABS_ACC          -> Set acc (Sel (Rel Lt accE (k32 0)) (Un Neg accE) accE) : nz32 acc
  Just Op.LSRL_ACC_T       -> Set acc (Shift Shr accE (Bin And (RegE t) (k16 31))) : nz32 acc
  Just Op.MOVA_T_loc16     -> load16 (\v -> [Set t v, Set acc (Bin Add accE (Shift Shl (RegE p) (RegE pm)))] ++ nz32 acc)
  -- low 32 bits of signed XT * unsigned [loc32] (exact for PM = 0)
  Just Op.IMPYXUL_P_XT_loc32 -> load32 (\v -> [Set p (Sel (Rel Eq (RegE pm) (cnst 0)) (Bin Mul (RegE xt) v) (Unk "impyxul_pm(P)"))])
  Just Op.AND_AX_loc16_K16bit -> load16 (\v -> Set ax (Bin And v (k16 (f "C"))) : nz16 ax)
  Just Op.ADD_loc16_AX     -> store16 (Bin Add rval16 axE)
  Just Op.LSR_AX_K1_16     -> Set ax (Shift Shr axE sh1) : nz16 ax
  Just Op.LSL_AX_K1_16     -> Set ax (Shift Shl axE sh1) : nz16 ax
  Just Op.ASR_AX_K1_16     -> Set ax (Shift Sar axE sh1) : nz16 ax
  Just Op.LSL_AX_T         -> Set ax (Shift Shl axE (Bin And (RegE t) (k16 0xF))) : nz16 ax
  Just Op.ORB_AX_K8bit     -> Set ax (Bin Or  axE (k16 (f "C"))) : nz16 ax
  Just Op.NOT_AX           -> Set ax (Un Inv axE) : nz16 ax
  Just Op.NEG_AX           -> Set ax (Un Neg axE) : nz16 ax
  Just Op.OR_loc16_AX      -> store16 (Bin Or  rval16 axE)
  Just Op.AND_loc16_AX     -> store16 (Bin And rval16 axE)
  Just Op.SUB_loc16_AX     -> store16 (Bin Sub rval16 axE)
  Just Op.ADD_loc16_K16bitSigned -> store16 (addSigned16 rval16 (f "C"))

  -- bytes: *+XARn[offset] forms address bytes (odd offset = high byte)
  Just Op.MOVB_AX_LSB_loc16 -> byteLoad (\b -> Set ax b : nz16 ax)
  Just Op.MOVB_AX_MSB_loc16 -> byteLoad (\b -> Set ax (Bin Or (Bin And axE (k16 0xFF)) (Shift Shl b (k16 8))) : nz16 ax)
  Just Op.MOVB_loc16_AX_LSB -> byteStore (Bin And axE (k16 0xFF))

  -- ACC loads honour SXM (sign-extension mode), tracked in virtual "sxm"
  Just Op.MOV_ACC_loc16_Shl_K0 -> load16 (\v -> Set acc (ext v) : nz32 acc)
  Just Op.MOV_ACC_loc16_Shl_K1_15 -> load16 (\v -> Set acc (Shift Shl (ext v) (k32 (f "SHFT"))) : nz32 acc)
  Just Op.MOV_ACC_K16bit_Shl_K0_15 -> Set acc (Shift Shl (ext (k16 (f "C"))) (k32 (f "SHFT"))) : nz32 acc
  Just Op.MOVU_ACC_loc16   -> load16 (\v -> Set acc (ZExt v) : nz32 acc)
  Just Op.ADD_ACC_loc16_Shl_K0 -> load16 (\v -> Set acc (Bin Add accE (ext v)) : nz32 acc)
  Just Op.ADD_ACC_loc16_Shl_K1_15 -> load16 (\v -> Set acc (Bin Add accE (Shift Shl (ext v) (k32 (f "SHFT")))) : nz32 acc)
  Just Op.ADD_ACC_K16bit_Shl_K0_15 -> Set acc (Bin Add accE (Shift Shl (ext (k16 (f "C"))) (k32 (f "SHFT")))) : nz32 acc
  Just Op.ADDL_ACC_P_Shl_PM -> Set acc (Bin Add accE (Shift Shl (RegE p) (RegE pm))) : nz32 acc
  Just Op.ADDU_ACC_loc16   -> load16 (\v -> Set acc (Bin Add accE (ZExt v)) : nz32 acc)
  Just Op.SUBU_ACC_loc16   -> load16 (\v -> Set acc (Bin Sub accE (ZExt v)) : nz32 acc)
  Just Op.ADDB_ACC_K8bit   -> Set acc (Bin Add accE (k32 (f "C"))) : nz32 acc
  Just Op.SUBB_ACC_K8bit   -> Set acc (Bin Sub accE (k32 (f "C"))) : nz32 acc
  Just Op.ADDL_ACC_loc32   -> load32 (\v -> Set acc (Bin Add accE v) : nz32 acc)
  Just Op.SUBL_ACC_loc32   -> load32 (\v -> Set acc (Bin Sub accE v) : nz32 acc)
  Just Op.SFR_ACC_K1_16    -> Set acc (Sel (RegE sxm) (Shift Sar accE sh1) (Shift Shr accE sh1)) : nz32 acc
  Just Op.LSL_ACC_K1_16    -> Set acc (Shift Shl accE sh1) : nz32 acc
  Just Op.LSLL_ACC_T       -> Set acc (Shift Shl accE (Bin And (RegE t) (k16 0x1F))) : nz32 acc
  Just Op.NOT_ACC          -> Set acc (Un Inv accE) : nz32 acc
  Just Op.NEG_ACC          -> Set acc (Un Neg accE) : nz32 acc
  Just Op.SETC_SXM         -> [Set sxm (cnst 1)]
  Just Op.CLRC_SXM         -> [Set sxm (cnst 0)]

  -- multiplier: T, P, XT; product shift mode tracked in virtual "pm"
  Just Op.MOV_T_loc16      -> load16 (\v -> [Set t v])
  Just Op.MOVX_TL_loc16    -> load16 (\v -> [Set (r16 "TL") v])
  Just Op.MOVL_P_loc32     -> load32 (\v -> [Set p v])
  Just Op.MOVL_loc32_P     -> store32 (RegE p)
  Just Op.MOV_loc16_P      -> store16 (Trunc (Shift Shl (RegE p) (RegE pm)))
  Just Op.SPM_0            -> [Set pm (cnst 0)]
  Just Op.SPM_Plus_1       -> [Set pm (cnst 1)]
  Just Op.MOVL_P_ACC       -> [Set p accE]
  Just Op.LSR_AX_T         -> Set ax (Shift Shr axE (Bin And (RegE t) (k16 15))) : nz16 ax
  Just Op.MPY_ACC_T_loc16  -> load16 (\v -> Set acc (Bin Mul (SExt (RegE t)) (SExt v)) : nz32 acc)
  Just Op.MPYU_ACC_T_loc16 -> load16 (\v -> Set acc (Bin Mul (ZExt (RegE t)) (ZExt v)) : nz32 acc)
  Just Op.MPYXU_ACC_T_loc16 -> load16 (\v -> Set acc (Bin Mul (SExt (RegE t)) (ZExt v)) : nz32 acc)
  Just Op.MPYB_ACC_T_K8bit -> Set acc (Bin Mul (SExt (RegE t)) (k32 (f "C"))) : nz32 acc
  Just Op.MPY_ACC_loc16_K16bit -> load16 (\v -> Set acc (Bin Mul (SExt v) (SExt (k16 (f "C")))) : nz32 acc)
  Just Op.MPY_P_T_loc16    -> load16 (\v -> [Set p (Bin Mul (SExt (RegE t)) (SExt v))])
  Just Op.MPYU_P_T_loc16   -> load16 (\v -> [Set p (Bin Mul (ZExt (RegE t)) (ZExt v))])
  Just Op.IMPYL_ACC_XT_loc32 -> load32 (\v -> Set acc (Bin Mul (RegE xt) v) : nz32 acc)

  -- auxiliary registers
  Just Op.MOVZ_AR0_5_loc16 -> load16 (\v -> [Set (xar (f "n")) (ZExt v)])
  Just Op.MOVZ_AR6_loc16   -> load16 (\v -> [Set (xar 6) (ZExt v)])
  Just Op.MOVZ_AR7_loc16   -> load16 (\v -> [Set (xar 7) (ZExt v)])
  Just Op.MOVB_XAR_5_K8bit -> [Set (xar (f "n")) (k32 (f "C"))]
  Just Op.MOVB_XAR6_K8bit  -> [Set (xar 6) (k32 (f "C"))]
  Just Op.MOVB_XAR7_K8bit  -> [Set (xar 7) (k32 (f "C"))]
  Just Op.ADDB_XARn_K7bit  -> [Set (xar (f "n")) (Bin Add (RegE (xar (f "n"))) (k32 (f "C")))]
  Just Op.SUBB_XARn_K7bit  -> [Set (xar (f "n")) (Bin Sub (RegE (xar (f "n"))) (k32 (f "C")))]
  Just Op.MOV_loc16_ARn    -> store16 (RegE (ar (f "n")))
  Just Op.NOP_Indind_ARPn  -> locPre d16 ++ locPost d16      -- pointer update only

  -- CPU control: no data effect, keep visible
  Just Op.EALLOW           -> [Intrinsic "EALLOW"]
  Just Op.EDIS             -> [Intrinsic "EDIS"]
  Just Op.DINT             -> [Intrinsic "DINT"]
  Just Op.EINT             -> [Intrinsic "EINT"]

  -- 32-bit (loc32 / ACC / XARn) ----------------------------------------
  Just Op.MOVL_ACC_loc32   -> load32 (\v -> Set acc v : nz32 acc)
  Just Op.MOVL_loc32_ACC   -> store32 accE
  -- [loc16] = ACC >> (16 - n) (high / low word of ACC << n). SHF = n-1 is
  -- inferred (SPRU430 does not spell it out; matches the #1..16 forms).
  Just Op.MOVH_loc16_ACC_Shl_1 -> store16 (Trunc (Shift Shr accE (k32 15)))
  Just Op.MOVH_loc16_ACC_Shl_2_8 -> store16 (Trunc (Shift Shr accE (k32 (15 - f "SHF"))))
  Just Op.MOV_loc16_ACC_Shl_1 -> store16 (Trunc (Shift Shl accE (k32 1)))
  Just Op.MOV_loc16_ACC_Shl_2_8 -> store16 (Trunc (Shift Shl accE (k32 (f "SHF" + 1))))
  Just Op.MOVZ_DP_K10bit   -> [Set dp (k16 (f "C"))]
  Just Op.MOV_DP_K10bit    -> [Set dp (Bin Or (Bin And (RegE dp) (k16 0xFC00)) (k16 (f "C")))]
  Just Op.ADDL_loc32_ACC   -> store32 (Bin Add rval32 accE)
  Just Op.SUBL_loc32_ACC   -> store32 (Bin Sub rval32 accE)

  -- compares: record operands in virtual regs for the next branch ------
  Just Op.CMPB_AX_K8bit    -> cmp16 axE (k16 (f "C"))
  Just Op.CMP_AX_loc16     -> load16 (\v -> cmp16 axE v)
  Just Op.CMPL_ACC_loc32   -> load32 (\v -> cmp32 accE v)
  Just Op.CMP_loc16_K16bitSigned -> load16 (\v -> cmp16 v (k16 (f "C")))
  Just Op.TBIT_loc16_Kbit  -> [Set tc (Trunc (Shift Shr rval16 (k16 (f "B"))))]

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
  Just Op.LB_IndXAR7       -> [Call (RegE (xar 7)) std [] [], Ret]
  -- BANZ: branch if ARn != 0, then ARn-- regardless; after the decrement
  -- "old ARn != 0" is exactly "new ARn != 0xFFFF" (16-bit).
  Just Op.BANZ_16bitOffset_ARn_Dec ->
    let r = ar (f "n")
    in [Set r (Bin Sub (RegE r) (k16 1)), IfGoto (Rel Ne (RegE r) (k16 0xFFFF)) targetWide]

  -- calls (args are attached by the decompiler from 'regModel') ---------
  Just Op.LCR_K22bit       -> [Call (k32 (f "C")) std [] []]
  Just Op.LCR_IndXARn      -> [Call (RegE (xar (f "R"))) std [] []]
  Just Op.LC_IndXAR7       -> [Call (RegE (xar 7)) std [] []]
  -- FFC = fast call to run-time-support helpers (e.g. divide). Compiled
  -- code relies on DP surviving them (it reuses DP right after), so keep it.
  Just Op.FFC_XAR7_22bit   -> [Call (k32 (f "C")) (Own [SomeReg dp]) [] []]

  -- returns -------------------------------------------------------------
  Just Op.LRETR            -> [Ret]
  Just Op.LRET             -> [Ret]
  -- RPT || SUBCU/SUBCUL: TI's unsigned division idiom (SPRU430 examples).
  -- "rpt" is a virtual register holding the pending repeat count; the
  -- result is exact when the count and preconditions hold, else a hole.
  Just Op.RPT_K8bit        -> [Set rpt (k32 (f "C"))]
  -- MOVU ACC,num; RPT #15 || SUBCU ACC,den  ->  AL = num / den, AH = num % den
  -- (exact whenever the quotient fits 16 bits, i.e. AH < den on entry)
  Just Op.SUBCU_ACC_loc16  -> load16 (\v ->
      let ok = Rel Eq (RegE rpt) (k32 15)
          q  = Bin UDiv accE (ZExt v)
          r  = Bin UMod accE (ZExt v)
      in [ Set acc (Sel ok (Bin Or (Shift Shl r (k32 16)) (Bin And q (k32 0xFFFF))) (Unk "subcu_step(ACC)"))
         , Set rpt (k32 (-1)) ])
  -- MOVB ACC,#0; MOVL P,num; RPT #31 || SUBCUL ACC,den  ->  P = num / den, ACC = num % den
  Just Op.SUBCUL_ACC_loc32 -> load32 (\v ->
      let ok = Logic LAnd (Rel Eq (RegE rpt) (k32 31)) (Rel Eq accE (k32 0))
      in [ Set cmpQ (Sel ok (Bin UDiv (RegE p) v) (Unk "subcul_step(P)"))
         , Set acc  (Sel ok (Bin UMod (RegE p) v) (Unk "subcul_step(ACC)"))
         , Set p    (RegE cmpQ)
         , Set rpt  (k32 (-1)) ])
  Just Op.AND_IER_K16bit   -> [Set ier (Bin And (RegE ier) (k16 (f "C")))]
  Just Op.AND_IFR_K16bit   -> [Set ifr (Bin And (RegE ifr) (k16 (f "C")))]
  Just Op.OR_IER_K16bit    -> [Set ier (Bin Or (RegE ier) (k16 (f "C")))]
  Just Op.OR_IFR_K16bit    -> [Set ifr (Bin Or (RegE ifr) (k16 (f "C")))]
  Just Op.MOV_IER_loc16    -> load16 (\v -> [Set ier v])
  Just Op.MOV_loc16_IER    -> store16 (RegE ier)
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
  Just Op.RPT_K8bit_PREAD_loc16_IndXAR7 | f "C" < 32, Just ss <- pread (f "C" + 1) -> ss
  -- ASP makes an odd SP even and NASP takes that back. Nothing between them
  -- depends on it: the frame's addresses are relative to the aligned SP.
  Just Op.ASP              -> [Intrinsic "ASP"]
  Just Op.NASP             -> [Intrinsic "NASP"]
  Just Op.C28ADDR          -> [Intrinsic "C28ADDR"]
  Just op | op `elem` [Op.SETC_OVM, Op.SETC_TC, Op.SETC_INTM, Op.SETC_DBGM, Op.SETC_PAGE0, Op.SETC_VMAP, Op.SETC_Mode]
          , Just ss <- modeBits "SETC" 1 -> ss
          | op `elem` [Op.CLRC_OVM, Op.CLRC_TC, Op.CLRC_INTM, Op.CLRC_DBGM, Op.CLRC_PAGE0, Op.CLRC_VMAP, Op.CLRC_mode]
          , Just ss <- modeBits "CLRC" 0 -> ss
  Just Op.LRETE            -> [Ret]
  Just Op.IRET             -> [Ret]

  _ | take 7 syntax == "POP XAR" -> load32' 0xBE (\v -> [Set (r32 (drop 4 syntax)) v])  -- = MOVL XARn,*--SP
    | take 8 syntax == "PUSH XAR" -> store32' 0xBD (RegE (r32 (drop 5 syntax)))         -- = MOVL *SP++,XARn
    | syntax `elem` ["PUSH ACC", "PUSH P", "PUSH XT"] -> store32' 0xBD (RegE (r32 (drop 5 syntax)))
    | syntax `elem` ["POP ACC", "POP P", "POP XT"]    -> load32' 0xBE (\v -> [Set (r32 (drop 4 syntax)) v])
    | Just r <- movlXarImm -> [Set r (k32 (f "C"))]               -- MOVL XARn, #22bit
    | Just r <- movlXarLoc -> load32 (\v -> [Set r v])            -- MOVL XARn, loc32
    | Just r <- movlLocXar -> store32 (RegE r)                    -- MOVL loc32, XARn
    | otherwise            -> Todo syntax todoReads : clobberSP
  where
    syntax = fromMaybe (insnMnemonic insn) (insnComment insn)
    -- SETC / CLRC with a mask of status bits: SXM and TC are tracked, the
    -- carry is not (Nothing), the others control the CPU.
    modeBits mn v
      | has 3     = Nothing
      | otherwise = Just ([ Set sxm (cnst v) | has 0 ] ++ [ Set tc (cnst v) | has 2 ]
                          ++ [ Intrinsic (mn ++ "(" ++ intercalate ", " cpu ++ ")") | not (null cpu) ])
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
    -- n words from program memory at XAR7. Repeated, the address goes up in
    -- a copy and XAR7 stays; a destination that changes XAR7 has its own
    -- rules and is left out.
    pread n
      | any writesXar7 once = Nothing
      | otherwise = Just (concat [ copy i | i <- [0 .. n - 1] ] ++ flags)
      where
        copy i = store16 (MemE (Bin Add (RegE (xar 7)) (k32 i)))
        once   = copy 0
        flags  = concat [ nz16 ax' | n' <- ["AL", "AH"], let ax' = r16 n', any (sets n') once ]
        writesXar7 s = sets "XAR7" s || sets "AR7" s
        sets n' (Set r _) = regName r == n'
        sets _ _          = False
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
      | otherwise = case condExpr cond (RegE cmpW) (RegE cmpL) (RegE cmpR) (RegE tc) of
          Just c  -> [IfGoto c tgt]
          Nothing -> [Todo (syntax ++ " [COND=0x" ++ hx cond ++ "]") ReadsAny, Goto tgt]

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
    rmw16 g = let r = g rval16 in locPre d16 ++ cmp16 r (k16 0) ++ [locStore d16 r] ++ locPost d16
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
    byteLoad k = case byteRef of
      Just (a, sh) -> k (Bin And (Shift Shr (MemE a) sh) (k16 0xFF))
      Nothing      -> load16 (\v -> k (Bin And v (k16 0xFF)))
    byteStore b = case byteRef of
      Just (a, sh) -> [Store a (Bin Or (Bin And (MemE a) (Un Inv (Shift Shl (k16 0xFF) sh))) (Shift Shl b sh))]
      Nothing      -> store16 (Bin Or (Bin And rval16 (k16 0xFF00)) b)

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

-- | C28x register file and TI C28x C calling convention (SPRU514):
-- 16-bit args in AL, AH; 32-bit in ACC; pointers in XAR4, XAR5. XAR1-3 are
-- save-on-entry; the rest are save-on-call. DP is reloaded after calls.
regModel :: RegModel
regModel = RegModel
  { rmViews      = [("ACC", ["AL", "AH"]), ("P", ["PL", "PH"]), ("XT", ["TL", "T"])]
                   ++ [ ("XAR" ++ show n, ["AR" ++ show n]) | n <- [0 .. 7 :: Int] ]
  , rmVirtual    = \r -> r `elem` ["DP", "tc", "sxm", "pm", "rpt"] || take 4 r == "cmp."
  , rmModes      = ["DP", "sxm", "pm"]
    -- compiled code assumes SPM 0 when it is entered and when a call
    -- returns; the interrupt handlers set it before they call any
  , rmModesAtCalls = [("pm", 0)]
  , rmArgRegs    = ["ACC", "AL", "AH", "XAR4", "AR4", "XAR5", "AR5"]
  , rmCallerSave = ["ACC", "AL", "AH", "P", "PL", "PH", "XT", "T", "TL", "DP", "tc", "sxm", "pm", "cmp.w", "cmp.lhs", "cmp.rhs"]
                   ++ concat [["XAR" ++ show n, "AR" ++ show n] | n <- [0, 4, 5, 6, 7 :: Int]]
  , rmRetRegs    = ["ACC", "XAR4"]          -- 16-bit in AL, 32-bit in ACC, pointers in XAR4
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

-- | Flag plumbing: record a value as the N/Z source for the next branch.
-- @EQ@ then reads as @value == 0@, @LT@ as @value < 0@, etc. These virtual
-- registers are dropped from the emitted C.
nz16 :: Reg 'W16 -> [Stmt]
nz16 r = cmp16 (RegE r) (k16 0)

nz32 :: Reg 'W32 -> [Stmt]
nz32 r = cmp32 (RegE r) (k32 0)

-- | Record a compare (or flag-setting result): its width, and its operands
-- zero-extended to 32 bits.
cmp16 :: E16 -> E16 -> [Stmt]
cmp16 a b = [Set cmpW (cnst 16), Set cmpL (ZExt a), Set cmpR (ZExt b)]

cmp32 :: E32 -> E32 -> [Stmt]
cmp32 a b = [Set cmpW (cnst 32), Set cmpL a, Set cmpR b]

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
