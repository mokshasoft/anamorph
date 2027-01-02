-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | What a RISC-V instruction does, as the manual says it, over the IR of
-- "Anamorph.IR.Expr", where a width is a value: one lifter for RV32 and RV64.
--
-- In the shape of formal/Anamorph/Isa: an instruction that only computes is
-- a list of writes, every value of the state before it
-- ("Anamorph.Isa.Writes"). One that leads elsewhere, or is not lifted, is
-- statements ("Anamorph.IR.Stmt"); the proofs have no shape for these yet.
module Disasm.ISA.RiscV.Lift
  ( Lifted(..)
  , lift
  , wordOf
  , regOf
  , nowhere
  , controls
  ) where

import           Anamorph.IR.Expr
  ( BinOp(Add, And, Mul, Or, SDiv, SMod, SMulHi, Sub, UDiv, UMod, UMulHi, Xor)
  , Expr(Bin, MemE, RegE, Rel, Sel, SExt, Shift, Trunc, ZExt)
  , Reg(MkReg)
  , RelOp(Eq, Ge, Lt, Ne, UGe, ULt)
  , ShOp(Sar, Shl, Shr)
  , W(W16, W32, W64, W8)
  , eqW
  , widthOf
  )
import           Anamorph.IR.Simplify (cnst, kOf)
import           Anamorph.IR.Stmt
  ( Conv(Std)
  , Reads(ReadsAny, ReadsRegs)
  , Stmt(Call, Goto, IfGoto, Intrinsic, Ret, Todo)
  )
import           Anamorph.Isa.Build (zeroB)
import           Anamorph.Isa.Writes (Write(ToMem, ToReg))
import           Anamorph.Prim.GHC (modI, pow2)
import           Disasm.ISA.RiscV.Insn
  ( BOp(BEQ, BGE, BGEU, BLT, BLTU, BNE)
  , COp(CSRRC, CSRRS, CSRRW)
  , CsrArg(FromImm, FromReg)
  , Ext(Signed, Unsigned)
  , FenceMode(Fence, FenceTso)
  , Insn
        ( AddImmW, Amo, Branch, Csr, Ebreak, Ecall, FenceI, FenceOp, Jal, Jalr, Load, LoadRes,
          Mret, Op, OpImm, OpW, SfenceVma, ShiftImm, ShiftImmW, Sret, Store, StoreCond, Unimp,
          UType, Wfi )
  , IOp(ADDI, ANDI, ORI, SLTI, SLTIU, XORI)
  , ROp
        ( ADD, AND, DIV, DIVU, MUL, MULH, MULHSU, MULHU, OR, REM, REMU, SLL, SLT, SLTU, SRA, SRL,
          SUB, XOR )
  , Rx(X0, X1)
  , SOp(SLLI, SRAI, SRLI)
  , UOp(AUIPC, LUI)
  , Width(Byte, Double, Half, Word)
  , WOp(ADDW, DIVUW, DIVW, MULW, REMUW, REMW, SLLW, SRAW, SRLW, SUBW)
  , Xlen(X32, X64)
  , rxName
  )
import           Numeric (showHex)

data Lifted
  = Sets [Write]
  | Leads [Stmt]

-- | The width of a register.
wordOf :: Xlen -> W
wordOf X32 = W32
wordOf X64 = W64

regOf :: Xlen -> Rx -> Reg
regOf x r = MkReg (rxName r) (wordOf x)

-- | What a load to x0 writes. Nothing reads it.
nowhere :: Xlen -> Reg
nowhere x = MkReg "x0" (wordOf x)

-- | A register's value: x0 is 0.
val :: Xlen -> Rx -> Expr
val x X0 = cnst (wordOf x) 0
val x r  = RegE (regOf x r)

-- | A write of a whole register: one of x0 is none.
put :: Xlen -> Rx -> Expr -> [Write]
put _ X0 _ = []
put x r e  = [ToReg (regOf x r) e]

-- | A narrower value in a register.
grown :: Ext -> W -> Expr -> Expr
grown ext w e
  | eqW (widthOf e) w = e
  | otherwise = case ext of
      Signed   -> SExt w e
      Unsigned -> ZExt w e

-- | The lowest bits of a register's value.
cut :: W -> Expr -> Expr
cut w e = if eqW (widthOf e) w then e else Trunc w e

widthW :: Width -> W
widthW Byte   = W8
widthW Half   = W16
widthW Word   = W32
widthW Double = W64

-- | The instruction at an address. The text is for what is not lifted, and
-- the name of a control register is for C.
lift :: Xlen -> (Integer -> String) -> String -> Integer -> Insn -> Lifted
lift x csr text pc i = case i of
  UType LUI rd v        -> Sets (put x rd (k v))
  UType AUIPC rd v      -> Sets (put x rd (k (pc + v)))
  Load w ext rd a v     -> Sets [ToReg (loaded rd) (grown ext (wordOf x) (MemE (widthW w) (address a v)))]
  Store w s a v         -> Sets [ToMem (address a v) (cut (widthW w) (val x s))]
  OpImm o rd a v        -> Sets (put x rd (immE o (val x a) (k v)))
  ShiftImm o rd a n     -> Sets (put x rd (shiftE o (val x a) (k n)))
  Op o rd a b           -> Sets (put x rd (opE x o (val x a) (val x b)))
  AddImmW rd a v        -> Sets (put x rd (SExt W64 (Bin Add (low a) (cnst W32 v))))
  ShiftImmW o rd a n    -> Sets (put x rd (SExt W64 (shiftE o (low a) (cnst W32 n))))
  OpW o rd a b          -> Sets (put x rd (SExt W64 (opWE o (low a) (low b))))
  Jal rd off            -> linked rd (at (pc + off)) (\t -> [Goto t])
  Jalr X0 X1 0          -> Leads [Ret]
  -- The CPU clears bit 0 of the target. So does the call that C makes of a
  -- register's value, which is this instruction again: only an address
  -- that is known here is the one that it leads to.
  Jalr rd X0 v          -> linked rd (at (v - modI v 2)) (\t -> [Goto t])
  Jalr X0 a v           -> Leads [Call (address a v) (Std []) [] [], Ret]
  Jalr X1 a v           -> Leads [Call (address a v) (Std []) [] []]
  Jalr _ _ _            -> hole ReadsAny
  Branch o a b off      -> Leads [IfGoto (branchE o (val x a) (val x b)) (at (pc + off))]
  -- (a plain load and store would not be atomic, and say nothing of it)
  LoadRes _ _ _ a       -> hole (reads' [a])
  StoreCond _ _ _ s a   -> hole (reads' [s, a])
  Amo _ _ _ _ s a       -> hole (reads' [s, a])
  Csr o rd c arg        -> csrOp o rd c arg
  FenceOp (Fence p s)
    | p == 1 && s == 0  -> says "__pause()"
    -- (between nothing and something: a hint)
    | p == 0 || s == 0  -> Leads []
    | otherwise         -> says ("__fence(" ++ accesses p ++ ", " ++ accesses s ++ ")")
  FenceOp FenceTso      -> says "__fence_tso()"
  FenceI                -> says "__fence_i()"
  -- (who takes it is not known, and so not what it reads and changes)
  Ecall                 -> hole ReadsAny
  Ebreak                -> says "__ebreak()"
  Mret                  -> Leads [Todo text ReadsAny, Ret]
  Sret                  -> Leads [Todo text ReadsAny, Ret]
  Wfi                   -> says "__wfi()"
  SfenceVma X0 X0       -> says "__sfence_vma()"
  SfenceVma a b         -> hole (reads' [a, b])
  Unimp                 -> trap
  where
    k = cnst (wordOf x)
    low r = cut W32 (val x r)
    address a v = Bin Add (val x a) (k v)
    at t = modI t (pow2 (case x of { X32 -> 32; X64 -> 64 }))
    hole r = Leads [Todo text r]
    says t = Leads [Intrinsic t]
    trap = Leads [Intrinsic "__builtin_trap()", Ret]
    reads' rs = ReadsRegs [ regOf x r | r <- rs, r /= X0 ]
    -- to an address known here, by the link register the calling
    -- convention has, or none. (Another is for a compiler's helpers that
    -- save registers; what returns by it is not followed.)
    linked rd t away = case rd of
      X0 -> Leads (away t)
      X1 -> Leads [Call (k t) (Std []) [] []]
      _  -> hole ReadsAny
    -- (a load to x0 reads memory still, which may be a device)
    loaded X0 = nowhere x
    loaded rd = regOf x rd
    -- A read of a control register is not lifted: the passes would take it
    -- for a variable's, that may be read again later or once for two, and a
    -- counter or a status changes by itself. Nor is a change of some bits
    -- by a register, which is one access and not a read and a write.
    csrOp o rd c arg = case (o, rd, arg) of
      -- (the highest two bits say that it is only read: to write it is
      -- illegal, and @unimp@ is such a write)
      _ | c >= 0xC00 && written o arg -> trap
      (CSRRW, X0, FromReg a) | c `elem` controls x -> Sets [ToReg (MkReg (csr c) (wordOf x)) (val x a)]
      (CSRRW, X0, FromImm v) | c `elem` controls x -> Sets [ToReg (MkReg (csr c) (wordOf x)) (k v)]
      (CSRRS, X0, FromImm v) | v /= 0 -> says ("__csrs(" ++ csr c ++ ", 0x" ++ showHex v ")")
      (CSRRC, X0, FromImm v) | v /= 0 -> says ("__csrc(" ++ csr c ++ ", 0x" ++ showHex v ")")
      (_, _, FromReg a) -> hole (reads' [a])
      (_, _, FromImm _) -> hole (reads' [])

-- | Whether an access of a control register writes it, whatever the value:
-- to set or clear the bits of x0 or of 0 does not.
written :: COp -> CsrArg -> Bool
written CSRRW _         = True
written _ (FromReg r)   = r /= X0
written _ (FromImm v)   = v /= 0

-- | The sets of a fence, as the assembler has them.
accesses :: Integer -> String
accesses s = has 8 "i" ++ has 4 "o" ++ has 2 "r" ++ has 1 "w"
  where
    has :: Integer -> String -> String
    has b t = if modI (s `div` b) 2 == 1 then t else ""

branchE :: BOp -> Expr -> Expr -> Expr
branchE BEQ  = Rel Eq
branchE BNE  = Rel Ne
branchE BLT  = Rel Lt
branchE BGE  = Rel Ge
branchE BLTU = Rel ULt
branchE BGEU = Rel UGe

-- | 1 where the condition holds, else 0, at the width of the operand.
flag :: Expr -> Expr -> Expr
flag a = ZExt (widthOf a)

immE :: IOp -> Expr -> Expr -> Expr
immE ADDI a b  = Bin Add a b
immE SLTI a b  = flag a (Rel Lt a b)
immE SLTIU a b = flag a (Rel ULt a b)
immE XORI a b  = Bin Xor a b
immE ORI a b   = Bin Or a b
immE ANDI a b  = Bin And a b

shiftE :: SOp -> Expr -> Expr -> Expr
shiftE SLLI = Shift Shl
shiftE SRLI = Shift Shr
shiftE SRAI = Shift Sar

-- | The count that a register gives: its lowest bits, 5 for a value of 32
-- and 6 for one of 64 (the IR's shifts take a count of more as it is).
count :: Expr -> Expr
count b = Bin And b (kOf b (case widthOf b of { W64 -> 63; _ -> 31 }))

opE :: Xlen -> ROp -> Expr -> Expr -> Expr
opE _ ADD a b      = Bin Add a b
opE _ SUB a b      = Bin Sub a b
opE _ SLL a b      = Shift Shl a (count b)
opE _ SLT a b      = flag a (Rel Lt a b)
opE _ SLTU a b     = flag a (Rel ULt a b)
opE _ XOR a b      = Bin Xor a b
opE _ SRL a b      = Shift Shr a (count b)
opE _ SRA a b      = Shift Sar a (count b)
opE _ OR a b       = Bin Or a b
opE _ AND a b      = Bin And a b
opE _ MUL a b      = Bin Mul a b
opE X32 MULH a b   = upper (SExt W64 a) (SExt W64 b)
opE X32 MULHSU a b = upper (SExt W64 a) (ZExt W64 b)
opE X32 MULHU a b  = upper (ZExt W64 a) (ZExt W64 b)
opE X64 MULH a b   = Bin SMulHi a b
opE X64 MULHSU a b = mulHiSU a b
opE X64 MULHU a b  = Bin UMulHi a b
opE _ DIV a b      = divS a b
opE _ DIVU a b     = divU a b
opE _ REM a b      = remS a b
opE _ REMU a b     = remU a b

opWE :: WOp -> Expr -> Expr -> Expr
opWE ADDW a b  = Bin Add a b
opWE SUBW a b  = Bin Sub a b
opWE SLLW a b  = Shift Shl a (count b)
opWE SRLW a b  = Shift Shr a (count b)
opWE SRAW a b  = Shift Sar a (count b)
opWE MULW a b  = Bin Mul a b
opWE DIVW a b  = divS a b
opWE DIVUW a b = divU a b
opWE REMW a b  = remS a b
opWE REMUW a b = remU a b

-- | The upper 32 bits of a product of 64.
upper :: Expr -> Expr -> Expr
upper a b = Trunc W32 (Shift Shr (Bin Mul a b) (cnst W64 32))

-- | The upper half of the product of a signed and an unsigned number: as a
-- pattern of bits a is a + 2^64 where it is negative, which makes the
-- upper half too large by b.
mulHiSU :: Expr -> Expr -> Expr
mulHiSU a b = Bin Sub (Bin UMulHi a b) (Sel (Rel Lt a (kOf a 0)) b (kOf a 0))

-- | Quotients and remainders. By 0 the manual has all ones and the
-- dividend. The least number by -1 is itself, and the remainder 0: for the
-- divisor -1 the quotient is the negated dividend, whatever that is.
divS, divU, remS, remU :: Expr -> Expr -> Expr
divS a b = Sel (zeroB b) (kOf a (-1)) (Sel (Rel Eq b (kOf b (-1))) (Bin Sub (kOf a 0) a) (Bin SDiv a b))
divU a b = Sel (zeroB b) (kOf a (-1)) (Bin UDiv a b)
remS a b = Sel (zeroB b) a (Sel (Rel Eq b (kOf b (-1))) (kOf a 0) (Bin SMod a b))
remU a b = Sel (zeroB b) a (Bin UMod a b)

-- | The control registers whose writes are lifted: those that firmware sets
-- up. They are in the register file ("Disasm.ISA.RiscV.Sem"), which the
-- passes go through often, so not all 4096 are.
controls :: Xlen -> [Integer]
controls x =
  [0x001, 0x002, 0x003]                                             -- fflags frm fcsr
  ++ [0x100, 0x104, 0x105, 0x106, 0x140, 0x141, 0x142, 0x143, 0x144, 0x180]
                                                                    -- sstatus .. satp
  ++ [0x300 .. 0x306] ++ [0x320] ++ [0x340 .. 0x344]                -- mstatus .. mip
  ++ [0x3A0, 0x3A2] ++ [0x3B0 .. 0x3BF]                             -- pmpcfg, pmpaddr
  ++ [0xB00, 0xB02]                                                 -- mcycle minstret
  ++ case x of { X32 -> [0x310, 0x3A1, 0x3A3, 0xB80, 0xB82]; X64 -> [] }
