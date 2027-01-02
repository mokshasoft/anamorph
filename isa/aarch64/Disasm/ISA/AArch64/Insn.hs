-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | AArch64's instructions once decoded: what "Disasm.ISA.AArch64.Table"
-- makes of a word, "Disasm.ISA.AArch64.Sem" gives a meaning and
-- "Disasm.ISA.AArch64.Text" prints. Named as in the Arm Architecture
-- Reference Manual (DDI 0487).
--
-- An instruction is what its encoding is, not an alias of it: @cmp@ is a
-- 'AddSubShift' that writes the zero register. Only the text knows aliases.
--
-- In the shape of the proofs' example (formal/Anamorph/Isa/Arm/Insn.agda):
-- sums of first order, no text.
module Disasm.ISA.AArch64.Insn
  ( Rn(..)
  , Sf(..)
  , Cond(..)
  , ShiftK(..)
  , ExtK(..)
  , AddSub(..)
  , LogK(..)
  , WideK(..)
  , FieldK(..)
  , SelK(..)
  , Dp2K(..)
  , Dp1K(..)
  , Size(..)
  , Access(..)
  , At(..)
  , LitK(..)
  , PairK(..)
  , PairAt(..)
  , Second(..)
  , ExcK(..)
  , BarrierK(..)
  , Insn(..)
  , bitsOfSf
  , bytesOf
  , negated
  ) where

-- | A register operand. Number 31 is the stack pointer or the zero register,
-- by instruction and operand: the table says which.
data Rn
  = X0 | X1 | X2 | X3 | X4 | X5 | X6 | X7 | X8 | X9 | X10 | X11 | X12 | X13 | X14 | X15
  | X16 | X17 | X18 | X19 | X20 | X21 | X22 | X23 | X24 | X25 | X26 | X27 | X28 | X29 | X30
  | SP | ZR
  deriving (Eq, Show)

-- | The size of an operation: on W registers or on X registers.
data Sf = S32 | S64
  deriving (Eq, Enum, Show)

-- | The conditions, in the order of their codes (0 to 15). The last two are
-- both "always".
data Cond = CEq | CNe | CCs | CCc | CMi | CPl | CVs | CVc | CHi | CLs | CGe | CLt | CGt | CLe | CAl | CNv
  deriving (Eq, Enum, Show)

data ShiftK = Lsl | Lsr | Asr | Ror
  deriving (Eq, Enum, Show)

-- | How a register is extended (and then shifted left), in the order of
-- the option field.
data ExtK = Uxtb | Uxth | Uxtw | Uxtx | Sxtb | Sxth | Sxtw | Sxtx
  deriving (Eq, Enum, Show)

data AddSub = OAdd | OSub
  deriving (Eq, Enum, Show)

-- | The logical operations; the last sets the flags.
data LogK = OAnd | OOrr | OEor | OAnds
  deriving (Eq, Enum, Show)

data WideK = MovN | MovZ | MovK
  deriving (Eq, Enum, Show)

data FieldK = Sbfm | Bfm | Ubfm
  deriving (Eq, Enum, Show)

data SelK = Csel | Csinc | Csinv | Csneg
  deriving (Eq, Enum, Show)

data Dp2K = Udiv | Sdiv | Lslv | Lsrv | Asrv | Rorv
  deriving (Eq, Show)

-- | 'RevAll' reverses all the register's bytes, 'Rev32' those of each word.
data Dp1K = Rbit | Rev16 | Rev32 | RevAll | Clz | Cls
  deriving (Eq, Enum, Show)

-- | The size of an access.
data Size = SzB | SzH | SzW | SzX
  deriving (Eq, Enum, Show)

-- | A load that zero-extends to the X register, one that sign-extends to
-- a W or X register, and a store.
data Access = Load Size | LoadS Size Sf | Store Size
  deriving (Eq, Show)

-- | Where a load or store goes, from its base register.
data At
  = Scaled Integer             -- ^ a multiple of the size
  | Unscaled Integer           -- ^ LDUR, STUR
  | Unpriv Integer             -- ^ LDTR, STTR: with the rights of EL0
  | Post Integer               -- ^ at the base, which is then changed
  | Pre Integer                -- ^ the base is changed first
  | Index Rn ExtK Bool         -- ^ plus a register, extended, and times the
                               --   size or not
  deriving (Eq, Show)

-- | A load of a constant near the code.
data LitK = LitW | LitX | LitSw
  deriving (Eq, Enum, Show)

data PairK = LdpW | LdpX | LdpSw | StpW | StpX
  deriving (Eq, Show)

-- | 'PairNt': LDNP and STNP, which hint that the data is not used again.
data PairAt = PairNt | PairOff | PairPost | PairPre
  deriving (Eq, Show)

-- | The second operand of a conditional compare.
data Second = ByReg Rn | ByImm Integer
  deriving (Eq, Show)

data ExcK = Svc | Hvc | Smc | Brk | Hlt | Dcps1 | Dcps2 | Dcps3
  deriving (Eq, Show)

data BarrierK = Clrex | Dsb | Dmb | Isb
  deriving (Eq, Show)

-- | Registers in the manual's order of operands. Branches and what reads
-- near the code hold the distance in bytes from the instruction.
data Insn
  = Udf Integer
  -- pc-relative addresses: adrp's in bytes too, from the instruction's page
  | Adr Rn Integer
  | Adrp Rn Integer
  -- data processing with a constant
  | AddSubImm Sf AddSub Bool Rn Rn Integer Bool        -- ^ flags, rd, rn, imm12, shifted by 12
  | LogImm Sf LogK Rn Rn Integer                       -- ^ rd, rn, the mask
  | MoveWide Sf WideK Rn Integer Integer               -- ^ rd, imm16, its shift
  | Bitfield Sf FieldK Rn Rn Integer Integer           -- ^ rd, rn, immr, imms
  | Extract Sf Rn Rn Rn Integer                        -- ^ rd, rn, rm, lsb
  -- data processing with registers
  | LogShift Sf LogK Bool Rn Rn Rn ShiftK Integer      -- ^ rm inverted, rd, rn, rm
  | AddSubShift Sf AddSub Bool Rn Rn Rn ShiftK Integer -- ^ flags, rd, rn, rm
  | AddSubExt Sf AddSub Bool Rn Rn Rn ExtK Integer     -- ^ flags, rd, rn, rm
  | AddSubCarry Sf AddSub Bool Rn Rn Rn                -- ^ flags, rd, rn, rm
  | CondCmp Sf AddSub Rn Second Integer Cond           -- ^ rn, operand, nzcv
  | CondSel Sf SelK Rn Rn Rn Cond                      -- ^ rd, rn, rm
  | Dp2 Sf Dp2K Rn Rn Rn                               -- ^ rd, rn, rm
  | Crc32 Bool Size Rn Rn Rn                           -- ^ Castagnoli's, rd, rn, rm
  | Dp1 Sf Dp1K Rn Rn                                  -- ^ rd, rn
  | MulAdd Sf AddSub Rn Rn Rn Rn                       -- ^ rd, rn, rm, ra
  | MulAddLong Bool AddSub Rn Rn Rn Rn                 -- ^ signed, rd, rn, rm, ra
  | MulHigh Bool Rn Rn Rn                              -- ^ signed, rd, rn, rm
  -- branches
  | BCond Cond Integer
  | BImm Integer
  | BlImm Integer
  | CmpBranch Sf Bool Rn Integer                       -- ^ on not zero, rt
  | TestBranch Bool Rn Integer Integer                 -- ^ on set, rt, bit
  | Br Rn
  | Blr Rn
  | RetTo Rn
  | Eret
  | Drps
  -- exceptions, hints, barriers, the system
  | Exc ExcK Integer
  | Hint Integer
  | Barrier BarrierK Integer
  | MsrImm Integer Integer Integer                     -- ^ op1, op2, CRm
  | Sys Bool Integer Integer Integer Integer Rn        -- ^ with a result, op1, CRn, CRm, op2, rt
  | Mrs Rn Integer                                     -- ^ rt, op0:op1:CRn:CRm:op2
  | Msr Integer Rn
  -- loads and stores
  | Ldst Access Rn Rn At                               -- ^ rt, rn
  | Prfm Integer Rn At                                 -- ^ the operation, rn
  | LoadLit LitK Rn Integer
  | PrfmLit Integer Integer
  | Pair PairK Rn Rn Rn Integer PairAt                 -- ^ rt, rt2, rn
  | LoadAcq Size Rn Rn                                 -- ^ rt, rn
  | StoreRel Size Rn Rn
  | LoadEx Bool Size Rn Rn                             -- ^ acquire, rt, rn
  | StoreEx Bool Size Rn Rn Rn                         -- ^ release, rs, rt, rn
  | LoadExPair Bool Sf Rn Rn Rn                        -- ^ acquire, rt, rt2, rn
  | StoreExPair Bool Sf Rn Rn Rn Rn                    -- ^ release, rs, rt, rt2, rn
  deriving (Eq, Show)

bitsOfSf :: Sf -> Integer
bitsOfSf S32 = 32
bitsOfSf S64 = 64

bytesOf :: Size -> Integer
bytesOf SzB = 1
bytesOf SzH = 2
bytesOf SzW = 4
bytesOf SzX = 8

-- | The opposite condition: the one whose code differs in bit 0.
negated :: Cond -> Cond
negated c = case c of
  CEq -> CNe
  CNe -> CEq
  CCs -> CCc
  CCc -> CCs
  CMi -> CPl
  CPl -> CMi
  CVs -> CVc
  CVc -> CVs
  CHi -> CLs
  CLs -> CHi
  CGe -> CLt
  CLt -> CGe
  CGt -> CLe
  CLe -> CGt
  CAl -> CNv
  CNv -> CAl
