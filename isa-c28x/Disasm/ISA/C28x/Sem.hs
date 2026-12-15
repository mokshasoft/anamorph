-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | C28x instruction semantics: lift a decoded 'Instruction' into IR
-- 'Stmt's. Demand-driven — only modelled instructions lift; everything
-- else becomes a 'Todo' hole so the output never pretends to understand
-- what it does not. Dispatch is on the SPRU430 syntax (carried in
-- 'insnComment'), which names the exact encoding.
--
-- Covers data movement, ALU, multiplier, byte access, compares/branches
-- (incl. BANZ), calls and returns over all AMODE=0 loc16/loc32 addressing
-- modes (see "Disasm.ISA.C28x.Loc"). Flags are modelled as virtual
-- registers (cmp.w/cmp.lhs/cmp.rhs for N/Z/C, tc for TC), as are the mode
-- bits that change meaning (DP page, SXM, PM). 'regModel' tells the
-- CPU-agnostic passes about register overlap and the calling convention.
module Disasm.ISA.C28x.Sem
  ( semantics
  , liftInsn
  , regModel
  ) where

import Data.Char (isDigit)
import Data.Maybe (fromMaybe)
import Data.Word (Word16)

import Disasm.Core
import Disasm.IR
import Disasm.ISA.C28x.Loc
import Disasm.ISA.C28x.Cond
import qualified Disasm.ISA.C28x.F2806x as Chip

-- | The C28x plugin's decompiler support.
semantics :: Semantics
semantics = Semantics { semLift = liftInsn, semRegs = regModel }

-- | Lift one instruction to zero or more IR statements.
liftInsn :: Instruction -> [Stmt]
liftInsn insn = case syntax of
  -- page register -------------------------------------------------------
  "MOVW DP, #16bit"       -> [Set "DP" (Const (f "C"))]

  -- loc16 <- immediate / register --------------------------------------
  "MOV loc16, #0"         -> store16 (Const 0)
  "MOV loc16, #16bit"     -> store16 (Const (f "C"))
  "MOV loc16, AX"         -> store16 (RegE ax)
  "OR loc16,#16bit"       -> store16 (Bin Or  (rval16) (Const (f "C")))
  "AND loc16,#16bitSigned"-> store16 (Bin And (rval16) (Const (f "C")))
  "INC loc16"             -> store16 (Bin Add rval16 (Const 1))
  "DEC loc16"             -> store16 (Bin Sub rval16 (Const 1))
  "MOVB loc16,#8bit,COND"
    | f "COND" == 0xF     -> store16 (Const (f "C"))                 -- UNC
    | otherwise           -> [Todo (syntax ++ " [COND=0x" ++ hx (f "COND") ++ "]") ReadsAny]

  -- AX/ACC <- ...  (these also set the N/Z flags -> nz) ----------------
  "MOV AX, loc16"         -> load16 (\v -> Set ax v : nz ax)
  "MOVB AX, #8bit"        -> Set ax (Const (f "C")) : nz ax
  "MOVB ACC,#8bit"        -> Set "ACC" (Const (f "C")) : nz "ACC"
  "ANDB AX, #8bit"        -> Set ax (Bin And (RegE ax) (Const (f "C"))) : nz ax
  "ORB AX, #8bit"         -> Set ax (Bin Or  (RegE ax) (Const (f "C"))) : nz ax
  "XORB AX, #8bit"        -> Set ax (Bin Xor (RegE ax) (Const (f "C"))) : nz ax
  "ADDB AX, #8bitSigned"  -> Set ax (Bin Add (RegE ax) (Const (sImm 8 (f "C")))) : nz ax
  "SUBB AX, #8bitSigned"  -> Set ax (Bin Sub (RegE ax) (Const (sImm 8 (f "C")))) : nz ax
  "ADDB SP, #7bit"        -> [Set "SP" (Bin Add (RegE "SP") (Const (f "C")))]
  "SUBB SP,#7bit"         -> [Set "SP" (Bin Sub (RegE "SP") (Const (f "C")))]
  "ADD AX, loc16"         -> load16 (\v -> Set ax (Bin Add (RegE ax) v) : nz ax)
  "SUB AX, loc16"         -> load16 (\v -> Set ax (Bin Sub (RegE ax) v) : nz ax)
  "AND AX, loc16"         -> load16 (\v -> Set ax (Bin And (RegE ax) v) : nz ax)
  "OR AX, loc16"          -> load16 (\v -> Set ax (Bin Or  (RegE ax) v) : nz ax)
  "XOR AX,loc16"          -> load16 (\v -> Set ax (Bin Xor (RegE ax) v) : nz ax)
  -- read-modify-write on loc16: flags from the result, recorded before the
  -- store so the following branch sees the value written (SPRU430)
  "XOR loc16, AX"         -> rmw16 (\v -> Bin Xor v (RegE ax))
  "XOR loc16,#16bit"      -> rmw16 (\v -> Bin Xor v (Const (f "C")))
  "SUBR loc16,AX"         -> rmw16 (\v -> Bin Sub (RegE ax) v)
  "ABS ACC"               -> Set "ACC" (Sel (Bin Lt (Un SExt32 (RegE "ACC")) (Const 0)) (Bin And (Un Neg (RegE "ACC")) (Const 0xFFFFFFFF)) (RegE "ACC")) : nz "ACC"
  "LSRL ACC,T"            -> Set "ACC" (Bin Shr (RegE "ACC") (Bin And (RegE "T") (Const 31))) : nz "ACC"
  "MOVA T,loc16"          -> load16 (\v -> [Set "T" v, Set "ACC" (Bin Add (RegE "ACC") (Bin Shl (RegE "P") (RegE "pm")))] ++ nz "ACC")
  -- low 32 bits of signed XT * unsigned [loc32] (exact for PM = 0)
  "IMPYXUL P,XT,loc32"    -> load32 (\v -> [Set "P" (Sel (Bin Eq (RegE "pm") (Const 0)) (Bin And (Bin Mul (RegE "XT") v) (Const 0xFFFFFFFF)) (Unk "impyxul_pm(P)"))])
  "AND AX, loc16, #16bit" -> load16 (\v -> Set ax (Bin And v (Const (f "C"))) : nz ax)
  "ADD loc16, AX"         -> store16 (Bin Add rval16 (RegE ax))
  "LSR AX,#1...16"        -> Set ax (Bin Shr (RegE ax) sh1) : nz ax
  "LSL AX,#1...16"        -> Set ax (Bin Shl (RegE ax) sh1) : nz ax
  "ASR AX,#1...16"        -> Set ax (Bin Sar16 (RegE ax) sh1) : nz ax
  "LSL AX,T"              -> Set ax (Bin Shl (RegE ax) (Bin And (RegE "T") (Const 0xF))) : nz ax
  "ORB AX,#8bit"          -> Set ax (Bin Or  (RegE ax) (Const (f "C"))) : nz ax
  "NOT AX"                -> Set ax (Un Inv (RegE ax)) : nz ax
  "NEG AX"                -> Set ax (Un Neg (RegE ax)) : nz ax
  "OR loc16, AX"          -> store16 (Bin Or  rval16 (RegE ax))
  "AND loc16, AX"         -> store16 (Bin And rval16 (RegE ax))
  "SUB loc16, AX"         -> store16 (Bin Sub rval16 (RegE ax))
  "ADD loc16,#16bitSigned"-> store16 (Bin Add rval16 (Const (sImm 16 (f "C"))))

  -- bytes: *+XARn[offset] forms address bytes (odd offset = high byte)
  "MOVB AX.LSB, loc16"    -> byteLoad (\b -> Set ax b : nz ax)
  "MOVB AX.MSB, loc16"    -> byteLoad (\b -> Set ax (Bin Or (Bin And (RegE ax) (Const 0xFF)) (Bin Shl b (Const 8))) : nz ax)
  "MOVB loc16, AX.LSB"    -> byteStore (Bin And (RegE ax) (Const 0xFF))

  -- ACC loads honour SXM (sign-extension mode), tracked in virtual "sxm"
  "MOV ACC,loc16<<#0"     -> load16 (\v -> Set "ACC" (ext v) : nz "ACC")
  "MOV ACC,loc16<<#1..15" -> load16 (\v -> Set "ACC" (Bin Shl (ext v) (Const (f "SHFT"))) : nz "ACC")
  "MOV ACC,#16bit<<#0..15"-> Set "ACC" (Bin Shl (ext (Const (f "C"))) (Const (f "SHFT"))) : nz "ACC"
  "MOVU ACC,loc16"        -> load16 (\v -> Set "ACC" v : nz "ACC")
  "ADD ACC,loc16<<#0"     -> load16 (\v -> Set "ACC" (Bin Add (RegE "ACC") (ext v)) : nz "ACC")
  "ADDU ACC,loc16"        -> load16 (\v -> Set "ACC" (Bin Add (RegE "ACC") v) : nz "ACC")
  "SUBU ACC, loc16"       -> load16 (\v -> Set "ACC" (Bin Sub (RegE "ACC") v) : nz "ACC")
  "ADDB ACC,#8bit"        -> Set "ACC" (Bin Add (RegE "ACC") (Const (f "C"))) : nz "ACC"
  "SUBB ACC,#8bit"        -> Set "ACC" (Bin Sub (RegE "ACC") (Const (f "C"))) : nz "ACC"
  "ADDL ACC,loc32"        -> load32 (\v -> Set "ACC" (Bin Add (RegE "ACC") v) : nz "ACC")
  "SUBL ACC, loc32"       -> load32 (\v -> Set "ACC" (Bin Sub (RegE "ACC") v) : nz "ACC")
  "SFR ACC,#1..16"        -> Set "ACC" (Sel (RegE "sxm") (Bin Sar32 (RegE "ACC") sh1) (Bin Shr (RegE "ACC") sh1)) : nz "ACC"
  "LSL ACC,#1..16"        -> Set "ACC" (Bin Shl (RegE "ACC") sh1) : nz "ACC"
  "LSLL ACC,T"            -> Set "ACC" (Bin Shl (RegE "ACC") (Bin And (RegE "T") (Const 0x1F))) : nz "ACC"
  "NOT ACC"               -> Set "ACC" (Un Inv (RegE "ACC")) : nz "ACC"
  "NEG ACC"               -> Set "ACC" (Un Neg (RegE "ACC")) : nz "ACC"
  "SETC SXM"              -> [Set "sxm" (Const 1)]
  "CLRC SXM"              -> [Set "sxm" (Const 0)]

  -- multiplier: T, P, XT; product shift mode tracked in virtual "pm"
  "MOV T, loc16"          -> load16 (\v -> [Set "T" v])
  "MOVX TL,loc16"         -> load16 (\v -> [Set "TL" v])
  "MOVL P,loc32"          -> load32 (\v -> [Set "P" v])
  "MOVL loc32,P"          -> store32 (RegE "P")
  "MOV loc16,P"           -> store16 (Bin And (Bin Shl (RegE "P") (RegE "pm")) (Const 0xFFFF))
  "SPM 0"                 -> [Set "pm" (Const 0)]
  "SPM +1"                -> [Set "pm" (Const 1)]
  "MOVL P,ACC"            -> [Set "P" (RegE "ACC")]
  "LSR AX,T"              -> Set ax (Bin Shr (RegE ax) (Bin And (RegE "T") (Const 15))) : nz ax
  "MPY ACC, T, loc16"     -> load16 (\v -> Set "ACC" (Bin Mul (Un SExt16 (RegE "T")) (Un SExt16 v)) : nz "ACC")
  "MPYU ACC,T,loc16"      -> load16 (\v -> Set "ACC" (Bin Mul (RegE "T") v) : nz "ACC")
  "MPYXU ACC, T, loc16"   -> load16 (\v -> Set "ACC" (Bin Mul (Un SExt16 (RegE "T")) v) : nz "ACC")
  "MPYB ACC,T,#8bit"      -> Set "ACC" (Bin Mul (Un SExt16 (RegE "T")) (Const (f "C"))) : nz "ACC"
  "MPY ACC,loc16, #16bit" -> load16 (\v -> Set "ACC" (Bin Mul (Un SExt16 v) (Const (sImm 16 (f "C")))) : nz "ACC")
  "MPY P,T,loc16"         -> load16 (\v -> [Set "P" (Bin Mul (Un SExt16 (RegE "T")) (Un SExt16 v))])
  "MPYU P,T,loc16"        -> load16 (\v -> [Set "P" (Bin Mul (RegE "T") v)])
  "IMPYL ACC,XT,loc32"    -> load32 (\v -> Set "ACC" (Bin Mul (RegE "XT") v) : nz "ACC")

  -- auxiliary registers
  "MOVZ AR0...5, loc16"   -> load16 (\v -> [Set (xar (f "n")) v])
  "MOVZ AR6, loc16"       -> load16 (\v -> [Set "XAR6" v])
  "MOVZ AR7, loc16"       -> load16 (\v -> [Set "XAR7" v])
  "MOVB XAR...5, #8bit"   -> [Set (xar (f "n")) (Const (f "C"))]
  "MOVB XAR6, #8bit"      -> [Set "XAR6" (Const (f "C"))]
  "MOVB XAR7, #8bit"      -> [Set "XAR7" (Const (f "C"))]
  "ADDB XARn, #7bit"      -> [Set (xar (f "n")) (Bin Add (RegE (xar (f "n"))) (Const (f "C")))]
  "SUBB XARn,#7bit"       -> [Set (xar (f "n")) (Bin Sub (RegE (xar (f "n"))) (Const (f "C")))]
  "MOV loc16, ARn"        -> store16 (RegE ("AR" ++ show (f "n")))
  "NOP {*ind}{ARPn}"      -> locPre d16 ++ locPost d16      -- pointer update only

  -- CPU control: no data effect, keep visible
  "EALLOW"                -> [Intrinsic "EALLOW"]
  "EDIS"                  -> [Intrinsic "EDIS"]
  "DINT"                  -> [Intrinsic "DINT"]
  "EINT"                  -> [Intrinsic "EINT"]

  -- 32-bit (loc32 / ACC / XARn) ----------------------------------------
  "MOVL ACC,loc32"        -> load32 (\v -> Set "ACC" v : nz "ACC")
  "MOVL loc32, ACC"       -> store32 (RegE "ACC")
  -- [loc16] = ACC >> (16 - n) (high / low word of ACC << n). SHF = n-1 is
  -- inferred (SPRU430 does not spell it out; matches the #1..16 forms).
  "MOVH loc16, ACC << 1"  -> store16 (Bin And (Bin Shr (RegE "ACC") (Const 15)) (Const 0xFFFF))
  "MOVH loc16, ACC << 2..8" -> store16 (Bin And (Bin Shr (RegE "ACC") (Const (15 - f "SHF"))) (Const 0xFFFF))
  "MOV loc16, ACC << 1"   -> store16 (Bin And (Bin Shl (RegE "ACC") (Const 1)) (Const 0xFFFF))
  "MOV loc16, ACC << 2..8" -> store16 (Bin And (Bin Shl (RegE "ACC") (Const (f "SHF" + 1))) (Const 0xFFFF))
  "MOVZ DP, #10bit"       -> [Set "DP" (Const (f "C"))]
  "MOV DP, #10bit"        -> [Set "DP" (Bin Or (Bin And (RegE "DP") (Const 0xFC00)) (Const (f "C")))]
  "ADDL loc32,ACC"        -> store32 (Bin Add rval32 (RegE "ACC"))
  "SUBL loc32,ACC"        -> store32 (Bin Sub rval32 (RegE "ACC"))

  -- compares: record operands in virtual regs for the next branch ------
  "CMPB AX, #8bit"        -> cmp 16 (RegE ax) (Const (f "C"))
  "CMP AX, loc16"         -> load16 (\v -> cmp 16 (RegE ax) v)
  "CMPL ACC,loc32"        -> load32 (\v -> cmp 32 (RegE "ACC") v)
  "CMP loc16,#16bitSigned"-> load16 (\v -> cmp 16 v (Const (f "C")))
  "TBIT loc16,#bit"       -> [Set "tc" (Bin And (Bin Shr rval16 (Const (f "B"))) (Const 1))]

  -- branches ------------------------------------------------------------
  "B 16bitOffset,COND"    -> branch (f "COND") (targetWide)
  "SB 8bitOffset,COND"    -> branch (f "COND") (targetShort)
  "BF 16bitOffset,COND"   -> branch (f "COND") (targetWide)
  "SBF 8bitOffset,EQ"     -> branch 0x1 targetShort
  "SBF 8bitOffset,NEQ"    -> branch 0x0 targetShort
  "SBF 8bitOffset,TC"     -> branch 0xD targetShort
  "SBF 8bitOffset,NTC"    -> branch 0xC targetShort
  "LB 22bit"              -> [Goto (fromInteger (f "C"))]
  -- BANZ: branch if ARn != 0, then ARn-- regardless; after the decrement
  -- "old ARn != 0" is exactly "new ARn != 0xFFFF" (16-bit).
  "BANZ 16bitOffset,ARn\8722 \8722" ->
    let r = "AR" ++ show (f "n")
    in [Set r (Bin Sub (RegE r) (Const 1)), IfGoto (Bin Ne (RegE r) (Const 0xFFFF)) targetWide]

  -- calls (args are attached by the decompiler from 'regModel') ---------
  "LCR #22bit"            -> [Call (Const (f "C")) [] [] []]
  "LCR *XARn"             -> [Call (RegE ("XAR" ++ show (f "R"))) [] [] []]
  "LC *XAR7"              -> [Call (RegE "XAR7") [] [] []]
  -- FFC = fast call to run-time-support helpers (e.g. divide). Compiled
  -- code relies on DP surviving them (it reuses DP right after), so keep it.
  "FFC XAR7,22bit"        -> [Call (Const (f "C")) ["DP"] [] []]

  -- returns -------------------------------------------------------------
  "LRETR"                 -> [Ret]
  "LRET"                  -> [Ret]
  -- RPT || SUBCU/SUBCUL: TI's unsigned division idiom (SPRU430 examples).
  -- "rpt" is a virtual register holding the pending repeat count; the
  -- result is exact when the count and preconditions hold, else a hole.
  "RPT #8bit"             -> [Set "rpt" (Const (f "C"))]
  -- MOVU ACC,num; RPT #15 || SUBCU ACC,den  ->  AL = num / den, AH = num % den
  -- (exact whenever the quotient fits 16 bits, i.e. AH < den on entry)
  "SUBCU ACC,loc16"       -> load16 (\v ->
      let ok = Bin Eq (RegE "rpt") (Const 15)
          q  = Bin UDiv (RegE "ACC") v
          r  = Bin UMod (RegE "ACC") v
      in [ Set "ACC" (Sel ok (Bin Or (Bin Shl r (Const 16)) (Bin And q (Const 0xFFFF))) (Unk "subcu_step(ACC)"))
         , Set "rpt" (Const (-1)) ])
  -- MOVB ACC,#0; MOVL P,num; RPT #31 || SUBCUL ACC,den  ->  P = num / den, ACC = num % den
  "SUBCUL ACC,loc32"      -> load32 (\v ->
      let ok = Bin LAnd (Bin Eq (RegE "rpt") (Const 31)) (Bin Eq (RegE "ACC") (Const 0))
      in [ Set "cmp.q" (Sel ok (Bin UDiv (RegE "P") v) (Unk "subcul_step(P)"))
         , Set "ACC"   (Sel ok (Bin UMod (RegE "P") v) (Unk "subcul_step(ACC)"))
         , Set "P"     (RegE "cmp.q")
         , Set "rpt"   (Const (-1)) ])
  "LRETE"                 -> [Ret]
  "IRET"                  -> [Ret]

  _ | take 7 syntax == "POP XAR" -> load32' 0xBE (\v -> [Set (drop 4 syntax) v])  -- = MOVL XARn,*--SP
    | take 8 syntax == "PUSH XAR" -> store32' 0xBD (RegE (drop 5 syntax))          -- = MOVL *SP++,XARn
    | syntax `elem` ["PUSH ACC", "PUSH P", "PUSH XT"] -> store32' 0xBD (RegE (drop 5 syntax))
    | syntax `elem` ["POP ACC", "POP P", "POP XT"]    -> load32' 0xBE (\v -> [Set (drop 4 syntax) v])
    | Just r <- movlXarImm -> [Set r (Const (f "C"))]               -- MOVL XARn, #22bit
    | Just r <- movlXarLoc -> load32 (\v -> [Set r v])              -- MOVL XARn, loc32
    | Just r <- movlLocXar -> store32 (RegE r)                      -- MOVL loc32, XARn
    | otherwise            -> Todo syntax ReadsAny : clobberModes ++ clobberSP
  where
    syntax = fromMaybe (insnMnemonic insn) (insnComment insn)
    -- an unmodelled instruction keeps the mode registers unless it could
    -- touch them (DP, status register ST1 = SXM/PM/..., mode set/clear);
    -- "m := f(m)" leaves m unknown without emitting anything
    clobberModes
      | any (`isInfixOf'` syntax) ["DP", "ST1", "SXM", "PM", "SETC", "CLRC", "SPM"]
                  = [Set m (RegE m) | m <- rmModes regModel]
      | otherwise = []
    -- an unmodelled instruction that moves the stack pointer (PUSH/POP,
    -- or a loc operand *SP++ / *--SP) makes the frame unknown from here
    clobberSP
      | any (`isInfixOf'` syntax) ["PUSH", "POP"] = [Set "SP" (Unk "SP?")]
      | "loc" `isInfixOf'` syntax
      , any setsSP (locPre d16 ++ locPost d16)    = [Set "SP" (Unk "SP?")]
      | otherwise = []
    setsSP (Set "SP" _) = True
    setsSP _            = False
    f name = fieldVal name (insnOps insn)
    ax     = if f "A" == 0 then "AL" else "AH"

    -- branch target = own address + signed offset (verified: 602/602)
    addr = insnAddr insn
    raws = insnRaw insn
    targetWide  = addr + fromIntegral (s16 (raws !! 1))
    targetShort = addr + fromIntegral (s8 (head raws))
    branch cond tgt
      | isUnconditional cond = [Goto tgt]
      | otherwise = case condExpr cond (RegE "cmp.w") (RegE "cmp.lhs") (RegE "cmp.rhs") (RegE "tc") of
          Just p  -> [IfGoto p tgt]
          Nothing -> [Todo (syntax ++ " [COND=0x" ++ hx cond ++ "]") ReadsAny, Goto tgt]

    d16 = decodeLoc 1 (f "L")
    d32 = decodeLoc 2 (f "L")
    rval16 = locRValue d16
    rval32 = locRValue d32
    store16 e = locPre d16 ++ [locStore d16 e] ++ locPost d16
    store32 e = locPre d32 ++ [locStore d32 e] ++ locPost d32
    load16 k  = locPre d16 ++ k rval16 ++ locPost d16
    load32 k  = locPre d32 ++ k rval32 ++ locPost d32
    load32' code k = let d = decodeLoc 2 code in locPre d ++ k (locRValue d) ++ locPost d
    store32' code e = let d = decodeLoc 2 code in locPre d ++ [locStore d e] ++ locPost d
    rmw16 g = let r = g rval16 in locPre d16 ++ cmp 16 r (Const 0) ++ [locStore d16 r] ++ locPost d16
    sh1    = Const (f "SHFT" + 1)          -- the #1..16 forms encode n-1
    xar n  = "XAR" ++ show n
    -- value extended to 32 bits per SXM
    ext v  = Sel (RegE "sxm") (Un SExt16 v) v
    -- byte access through loc16: *+XARn[off] addresses bytes
    byteRef = case byteOffset (f "L") of
      Just (base, off) -> Just (Bin Add (RegE base) (Bin Shr off (Const 1)), Bin Mul (Bin And off (Const 1)) (Const 8))
      Nothing          -> Nothing
    byteLoad k = case byteRef of
      Just (a, sh) -> k (Bin And (Bin Shr (MemE a 16) sh) (Const 0xFF))
      Nothing      -> load16 (\v -> k (Bin And v (Const 0xFF)))
    byteStore b = case byteRef of
      Just (a, sh) -> [Store a 16 (Bin Or (Bin And (MemE a 16) (Un Inv (Bin Shl (Const 0xFF) sh))) (Bin Shl b sh))]
      Nothing      -> store16 (Bin Or (Bin And rval16 (Const 0xFF00)) b)

    movlXarImm = prefixXar "MOVL XAR" "#22bit"   -- "MOVL XAR4, #22bit"
    movlXarLoc = prefixXar "MOVL XAR" "loc32"    -- "MOVL XAR4, loc32"
    movlLocXar = locXar  "MOVL loc32, XAR"       -- "MOVL loc32, XAR4"
    -- recognise a register-numbered MOVL family by prefix + suffix
    prefixXar pre suf
      | take (length pre) syntax == pre
      , suf `isInfixOf'` syntax
      , (dreg:_) <- drop (length pre) syntax
      , isDigit dreg = Just ("XAR" ++ [dreg])
      | otherwise = Nothing
    locXar pre
      | take (length pre) syntax == pre
      , (dreg:_) <- drop (length pre) syntax
      , isDigit dreg = Just ("XAR" ++ [dreg])
      | otherwise = Nothing

-- | C28x register file and TI C28x C calling convention (SPRU514):
-- 16-bit args in AL, AH; 32-bit in ACC; pointers in XAR4, XAR5. XAR1-3 are
-- save-on-entry; the rest are save-on-call. DP is reloaded after calls.
regModel :: RegModel
regModel = RegModel
  { rmOverlaps   = overlaps
  , rmParts      = parts
  , rmSplit      = \r -> case r of { "ACC" -> ["AL", "AH"]; "P" -> ["PL", "PH"]; "XT" -> ["TL", "T"]; _ -> [] }
  , rmVirtual    = \r -> r `elem` ["DP", "tc", "sxm", "pm", "rpt"] || take 4 r == "cmp."
  , rmModes      = ["DP", "sxm", "pm"]
  , rmArgRegs    = ["ACC", "AL", "AH", "XAR4", "AR4", "XAR5", "AR5"]
  , rmCallerSave = ["ACC", "AL", "AH", "P", "PL", "PH", "XT", "T", "TL", "DP", "tc", "sxm", "pm", "cmp.w", "cmp.lhs", "cmp.rhs"]
                   ++ concat [["XAR" ++ show n, "AR" ++ show n] | n <- [0, 4, 5, 6, 7 :: Int]]
  , rmRetRegs    = ["ACC", "XAR4"]          -- 16-bit in AL, 32-bit in ACC, pointers in XAR4
  , rmArgsPositional = False
  , rmRegBits    = \r -> if r `elem` ["AL", "AH", "PL", "PH", "T", "TL", "SP", "DP"] || take 2 r == "AR" then 16 else 32
  , rmSP         = Just "SP"
  , rmStackDown  = False                    -- C28x stacks grow upward
  , rmLinkReg    = Nothing                  -- LCR pushes the return address itself
  , rmCallPush   = 2                      -- LCR pushes the 32-bit return address
  , rmIO         = (`elem` ["IER", "IFR"])
  , rmCodePtr    = const Nothing          -- code and data pointers look alike
  , rmMemSym     = Chip.memSym
  , rmPtrSym     = Chip.ptrSym
  , rmAddrBits   = 32
  , rmClobbersOf = const Nothing
  }
  where
    groups = [["ACC", "AL", "AH"], ["P", "PL", "PH"], ["XT", "T", "TL"]]
             ++ [["XAR" ++ show n, "AR" ++ show n] | n <- [0 .. 7 :: Int]]
    -- the first name in a group is the whole register
    parts r = head ([g | g@(w:_) <- groups, w == r] ++ [[r]])
    overlaps r = case [g | g <- groups, r `elem` g] of
      (g@(w:_):_) | w == r    -> g
                  | otherwise -> [r, w]
      _                       -> [r]

-- | For the byte instructions: @*+XARn[3bit]@, @*+XARn[AR0]@ and
-- @*+XARn[AR1]@ give a byte offset from XARn (SPRU430, e.g. MOVB AX.LSB).
byteOffset :: Integer -> Maybe (String, Expr)
byteOffset code
  | code >= 0xC0 = Just (x (code `mod` 8), Const ((code `div` 8) `mod` 8))
  | code >= 0x90, code < 0xA0 =
      Just (x (code `mod` 8), RegE (if code < 0x98 then "AR0" else "AR1"))
  | otherwise = Nothing
  where x n = "XAR" ++ show n

-- | Flag plumbing: record a value as the N/Z source for the next branch.
-- @EQ@ then reads as @value == 0@, @LT@ as @value < 0@, etc. These virtual
-- registers are dropped from the emitted C.
nz :: String -> [Stmt]
nz r = cmp (if r == "ACC" then 32 else 16) (RegE r) (Const 0)

-- | Record a compare (or flag-setting result) of the given bit width.
cmp :: Integer -> Expr -> Expr -> [Stmt]
cmp w a b = [Set "cmp.w" (Const w), Set "cmp.lhs" a, Set "cmp.rhs" b]

fieldVal :: String -> [Operand] -> Integer
fieldVal name ops = head ([v | Field n v <- ops, n == name] ++ [0])

-- | Sign-extend a word as a 16-bit value.
s16 :: Word16 -> Int
s16 x = if x >= 0x8000 then fromIntegral x - 0x10000 else fromIntegral x

-- | Sign-extend the low 8 bits of a word.
s8 :: Word16 -> Int
s8 x = let b = x `mod` 256 in if b >= 0x80 then fromIntegral b - 0x100 else fromIntegral b

-- | Sign-extend an n-bit immediate held in an Integer.
sImm :: Int -> Integer -> Integer
sImm n v = let m = 2 ^ n in if v >= m `div` 2 then v - m else v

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
