-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | A decoded RISC-V instruction, RV32 or RV64. Names are the manual's.
--
-- A compressed instruction is the long one that the manual says it expands
-- to, so the lifter has no case for any of them. That it was a short one is
-- beside it ('Disasm.ISA.RiscV.Table.Decoded').
--
-- Immediates are the values, sign-extended where the manual does so and
-- shifted where it shifts (LUI's has its low 12 bits 0); a jump's and a
-- branch's is the distance from the instruction itself.
module Disasm.ISA.RiscV.Insn
  ( Xlen(..)
  , Rx(..)
  , rxName
  , UOp(..)
  , BOp(..)
  , IOp(..)
  , SOp(..)
  , ROp(..)
  , WOp(..)
  , AOp(..)
  , COp(..)
  , CsrArg(..)
  , Width(..)
  , Ext(..)
  , Order(..)
  , FenceMode(..)
  , Insn(..)
  ) where

-- | The width of a register.
data Xlen = X32 | X64
  deriving (Eq, Show)

-- | The registers. x0 is always 0.
data Rx
  = X0 | X1 | X2 | X3 | X4 | X5 | X6 | X7 | X8 | X9 | X10 | X11 | X12 | X13 | X14 | X15
  | X16 | X17 | X18 | X19 | X20 | X21 | X22 | X23 | X24 | X25 | X26 | X27 | X28 | X29 | X30 | X31
  deriving (Eq, Ord, Enum, Bounded, Show)

-- | By the calling convention.
rxName :: Rx -> String
rxName r = case r of
  X0 -> "zero"
  X1 -> "ra"
  X2 -> "sp"
  X3 -> "gp"
  X4 -> "tp"
  X5 -> "t0"
  X6 -> "t1"
  X7 -> "t2"
  X8 -> "s0"
  X9 -> "s1"
  X10 -> "a0"
  X11 -> "a1"
  X12 -> "a2"
  X13 -> "a3"
  X14 -> "a4"
  X15 -> "a5"
  X16 -> "a6"
  X17 -> "a7"
  X18 -> "s2"
  X19 -> "s3"
  X20 -> "s4"
  X21 -> "s5"
  X22 -> "s6"
  X23 -> "s7"
  X24 -> "s8"
  X25 -> "s9"
  X26 -> "s10"
  X27 -> "s11"
  X28 -> "t3"
  X29 -> "t4"
  X30 -> "t5"
  X31 -> "t6"

data UOp = LUI | AUIPC
  deriving (Eq, Ord, Show)

data BOp = BEQ | BNE | BLT | BGE | BLTU | BGEU
  deriving (Eq, Ord, Show)

data IOp = ADDI | SLTI | SLTIU | XORI | ORI | ANDI
  deriving (Eq, Ord, Show)

-- | Shifts by a constant.
data SOp = SLLI | SRLI | SRAI
  deriving (Eq, Ord, Show)

-- | Of two registers, over all of their bits.
data ROp
  = ADD | SUB | SLL | SLT | SLTU | XOR | SRL | SRA | OR | AND
  | MUL | MULH | MULHSU | MULHU | DIV | DIVU | REM | REMU
  deriving (Eq, Ord, Show)

-- | RV64: of the low 32 bits of two registers, the result sign-extended.
data WOp = ADDW | SUBW | SLLW | SRLW | SRAW | MULW | DIVW | DIVUW | REMW | REMUW
  deriving (Eq, Ord, Show)

data AOp = AMOSWAP | AMOADD | AMOXOR | AMOAND | AMOOR | AMOMIN | AMOMAX | AMOMINU | AMOMAXU
  deriving (Eq, Ord, Show)

data COp = CSRRW | CSRRS | CSRRC
  deriving (Eq, Ord, Show)

data CsrArg = FromReg Rx | FromImm Integer
  deriving (Eq, Ord, Show)

data Width = Byte | Half | Word | Double
  deriving (Eq, Ord, Show)

-- | How a load fills the rest of the register.
data Ext = Signed | Unsigned
  deriving (Eq, Ord, Show)

-- | The bits aq and rl of an atomic.
data Order = Order { acquire :: Bool, release :: Bool }
  deriving (Eq, Ord, Show)

-- | The mode, and for the usual one the sets of accesses before and after
-- it (input 8, output 4, read 2, write 1).
data FenceMode = Fence Integer Integer | FenceTso
  deriving (Eq, Ord, Show)

data Insn
  = UType UOp Rx Integer
  | Jal Rx Integer
  | Jalr Rx Rx Integer                -- ^ link, base, offset
  | Branch BOp Rx Rx Integer
  | Load Width Ext Rx Rx Integer      -- ^ rd, base, offset
  | Store Width Rx Rx Integer         -- ^ the register stored, base, offset
  | OpImm IOp Rx Rx Integer
  | ShiftImm SOp Rx Rx Integer
  | Op ROp Rx Rx Rx
  | AddImmW Rx Rx Integer
  | ShiftImmW SOp Rx Rx Integer
  | OpW WOp Rx Rx Rx
  | LoadRes Width Order Rx Rx         -- ^ rd, address
  | StoreCond Width Order Rx Rx Rx    -- ^ rd, the register stored, address
  | Amo AOp Width Order Rx Rx Rx      -- ^ the same
  | Csr COp Rx Integer CsrArg         -- ^ rd, which, operand
  | FenceOp FenceMode
  | FenceI
  | Ecall
  | Ebreak
  | Mret
  | Sret
  | Wfi
  | SfenceVma Rx Rx
  | Unimp                             -- ^ the 16 zeros that are defined to be illegal
  deriving (Eq, Ord, Show)
