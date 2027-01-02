-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | From the bits to an 'Insn', and its text.
--
-- The encodings are rows of "Anamorph.Isa.Table", generated
-- ("Disasm.ISA.RiscV.Rows"). By hand here: which field values are reserved
-- ('legal'), how an immediate's bits are permuted, and the 'Insn' of each
-- row ('build').
--
-- No two rows of 32 bits match one word, and none of 16 bits do once
-- 'legal' has spoken: test/RiscvT.hs computes both, that the index finds
-- what the rows alone do, and that no field is thrown away.
module Disasm.ISA.RiscV.Table
  ( Decoded(..)
  , Why(..)
  , decode
  , rowsLong
  , rowsShort
  , mnemonic
  , operands
  , render
  , csrName
  ) where

import           Anamorph.Isa.Table (Pattern, Row(MkRow), bitsOfP, decodeBy, maskOf)
import           Data.Bits ((.&.), shiftL, shiftR, xor)
import qualified Data.IntMap.Strict as IM
import           Data.List (intercalate)
import qualified Data.Map.Strict as M
import           Disasm.Core
  ( MemMode(Offset)
  , MemOff(ImmOff, NoOff)
  , Operand(Addr, Imm, Mem, Raw, Reg)
  )
import           Disasm.ISA.RiscV.Insn
  ( AOp(AMOADD, AMOAND, AMOMAX, AMOMAXU, AMOMIN, AMOMINU, AMOOR, AMOSWAP, AMOXOR)
  , BOp(BEQ, BGE, BGEU, BLT, BLTU, BNE)
  , COp(CSRRC, CSRRS, CSRRW)
  , CsrArg(FromImm, FromReg)
  , Ext(Signed, Unsigned)
  , FenceMode(Fence, FenceTso)
  , Insn
        ( AddImmW, Amo, Branch, Csr, Ebreak, Ecall, FenceI, FenceOp, Jal, Jalr, Load, LoadRes,
          Mret, Op, OpImm, OpW, SfenceVma, ShiftImm, ShiftImmW, Sret, Store, StoreCond, Unimp,
          UType, Wfi )
  , IOp(ADDI, ANDI, ORI, SLTI, SLTIU, XORI)
  , Order(Order, acquire, release)
  , ROp
        ( ADD, AND, DIV, DIVU, MUL, MULH, MULHSU, MULHU, OR, REM, REMU, SLL, SLT, SLTU, SRA, SRL,
          SUB, XOR )
  , Rx(X0, X1, X2, X31)
  , SOp(SLLI, SRAI, SRLI)
  , UOp(AUIPC, LUI)
  , Width(Byte, Double, Half, Word)
  , WOp(ADDW, DIVUW, DIVW, MULW, REMUW, REMW, SLLW, SRAW, SRLW, SUBW)
  , Xlen(X32, X64)
  , rxName
  )
import qualified Disasm.ISA.RiscV.Rows as R
import           Numeric (showHex)

data Decoded = Decoded
  { dInsn :: Insn
  , dLen  :: Int          -- ^ in bytes: 2 or 4
  , dOp   :: R.Op         -- ^ its row: for the text, which a compressed
                          --   instruction has of its own
  } deriving (Eq, Show)

-- | Why bits are no instruction here.
data Why
  = Undefined             -- ^ reserved, or of an extension not known here
  | NotYet Int            -- ^ known (floats, bit manipulation, ...), of this length
  deriving (Eq, Show)

-- | The instruction that begins in the lowest bits. One whose lowest two
-- bits are not both set has 16 bits, and the others are not looked at.
decode :: Xlen -> Integer -> Either Why Decoded
decode x w
  | w .&. 3 /= 3 = go 2 (w .&. 0xFFFF) (shortKey w) (shortIndex x) (laterShort x)
  | otherwise    = go 4 (w .&. 0xFFFFFFFF) (longKey w) (longIndex x) (laterLong x)
  where
    go n v k index later = case decodeBy [ r | (q, r) <- IM.findWithDefault [] k index, fits q v ] v of
      Just (op, fs) | Just i <- build op fs -> Right (Decoded i n op)
      _ | any (`fits` v) later -> Left (NotYet n)
        | otherwise                            -> Left Undefined

-- ---------------------------------------------------------------------------
-- The rows

rowsLong, rowsShort :: Xlen -> [Row R.Op]
rowsLong x = [ MkRow p (legal op) op | (op, p) <- R.long x ]
rowsShort x = [ MkRow p (legal op) op | (op, p) <- R.short x ]

-- | The rows by the bits that tell most of them apart: the major opcode
-- and funct3; of 16 bits, the quadrant and the highest three.
longKey, shortKey :: Integer -> Int
longKey w = fromInteger ((w `shiftR` 2) .&. 31 + ((w `shiftR` 12) .&. 7) * 32)
shortKey w = fromInteger (w .&. 3 + ((w `shiftR` 13) .&. 7) * 4)

-- | The bits a pattern fixes, and their values. 'decodeBy' takes a pattern
-- apart field by field; most rows are passed over by this, which is the same.
type Fixed = (Integer, Integer)

fixed :: Pattern -> Fixed
fixed p = (maskOf p, bitsOfP p)

fits :: Fixed -> Integer -> Bool
fits (mask, bits) v = v .&. mask == bits

type Index = IM.IntMap [(Fixed, Row R.Op)]

longIndex, shortIndex :: Xlen -> Index
longIndex x = case x of { X32 -> long32; X64 -> long64 }
shortIndex x = case x of { X32 -> short32; X64 -> short64 }

long32, long64, short32, short64 :: Index
long32 = longOf (rowsLong X32)
long64 = longOf (rowsLong X64)
short32 = shortOf (rowsShort X32)
short64 = shortOf (rowsShort X64)

longOf, shortOf :: [Row R.Op] -> Index
longOf = indexOf longKey [ o `shiftL` 2 + f `shiftL` 12 | o <- [0 .. 31], f <- [0 .. 7] ] 0x707C
shortOf = indexOf shortKey [ q + f `shiftL` 13 | q <- [0 .. 2], f <- [0 .. 7] ] 0xE003

-- | For each value of the key's bits (a word with these and no others), the
-- rows that may match a word that has them.
indexOf :: (Integer -> Int) -> [Integer] -> Integer -> [Row R.Op] -> Index
indexOf key values mask rows =
  IM.fromList [ (key w, [ (q, r) | r@(MkRow p _ _) <- rows, let q = fixed p, agrees w q ]) | w <- values ]
  where agrees w (m, bits) = (w `xor` bits) .&. m .&. mask == 0

-- | What is known and not decoded (a float operation with a reserved
-- rounding mode among it).
laterLong, laterShort :: Xlen -> [Fixed]
laterLong x = case x of { X32 -> laterLong32; X64 -> laterLong64 }
laterShort x = case x of { X32 -> laterShort32; X64 -> laterShort64 }

laterLong32, laterLong64, laterShort32, laterShort64 :: [Fixed]
laterLong32 = map fixed (R.laterLong X32)
laterLong64 = map fixed (R.laterLong X64)
laterShort32 = map fixed (R.laterShort X32)
laterShort64 = map fixed (R.laterShort X64)

-- | Whether a row's free fields are not reserved. (A hint is an instruction,
-- that does nothing: @c.li@ to x0.)
legal :: R.Op -> [Integer] -> Bool
legal op fs = case (op, fs) of
  (R.C_ADDI4SPN, [_, imm])     -> imm /= 0
  (R.C_ADDI, [_, rd, _])       -> rd /= 0                          -- c.nop
  (R.C_ADDIW, [_, rd, _])      -> rd /= 0
  (R.C_LUI, [lo, rd, hi])      -> rd /= 2 && (lo /= 0 || hi /= 0)  -- c.addi16sp
  (R.C_ADDI16SP, [lo, hi])     -> lo /= 0 || hi /= 0
  (R.C_LWSP, [_, rd, _])       -> rd /= 0
  (R.C_LDSP, [_, rd, _])       -> rd /= 0
  (R.C_JR, [rs1])              -> rs1 /= 0
  (R.C_JALR, [rs1])            -> rs1 /= 0                         -- c.ebreak
  (R.C_MV, [rs2, _])           -> rs2 /= 0                         -- c.jr
  (R.C_ADD, [rs2, _])          -> rs2 /= 0                         -- c.jalr, c.ebreak
  -- (the manual has a CPU ignore these fields, and keeps them for finer
  -- fences; no assembler sets them)
  (R.FENCE, [rd, rs1, s, p, m]) -> rd == 0 && rs1 == 0 && (m == 0 || m == 8 && p == 3 && s == 3)
  (R.FENCE_I, [rd, rs1, imm])  -> rd == 0 && rs1 == 0 && imm == 0
  _                            -> True

-- ---------------------------------------------------------------------------
-- Fields

rx, rxP :: Integer -> Rx
rx n = pick [minBound .. maxBound] n
-- | A register of three bits: x8 to x15.
rxP n = rx (n + 8)

-- | The element at a place; x31 past the end, where no field of 5 bits is.
pick :: [Rx] -> Integer -> Rx
pick rs n = case rs of
  []     -> X31
  r : more | n <= 0    -> r
           | otherwise -> pick more (n - 1)

-- | The lowest n bits as a signed number.
signed :: Int -> Integer -> Integer
signed n v = if v >= 2 ^ (n - 1) then v - 2 ^ n else v

-- | An immediate's bits out of a field: each run from a bit of the field,
-- so many, to a bit of the value.
spread :: [(Int, Int, Int)] -> Integer -> Integer
spread runs v = sum [ ((v `shiftR` from) .&. (2 ^ n - 1)) `shiftL` to | (from, n, to) <- runs ]

immI :: Integer -> Integer
immI = signed 12

immS, immB :: Integer -> Integer -> Integer
immS lo hi = signed 12 (lo + hi * 32)
immB lo hi = signed 13 (spread [(0, 1, 11), (1, 4, 1)] lo + spread [(0, 6, 5), (6, 1, 12)] hi)

immU, immJ :: Integer -> Integer
immU v = signed 32 (v * 4096)
immJ v = signed 21 (spread [(0, 8, 12), (8, 1, 11), (9, 10, 1), (19, 1, 20)] v)

-- | The compressed ones, by the names riscv-opcodes has for their fields.
nzuimm10, imm12, uimm8sps, uimm9sps :: Integer -> Integer
nzuimm10 = spread [(0, 1, 3), (1, 1, 2), (2, 4, 6), (6, 2, 4)]
imm12 v = signed 12 (spread [(0, 1, 5), (1, 3, 1), (4, 1, 7), (5, 1, 6), (6, 1, 10), (7, 2, 8), (9, 1, 4), (10, 1, 11)] v)
uimm8sps = spread [(0, 2, 6), (2, 4, 2)]
uimm9sps = spread [(0, 3, 6), (3, 3, 3)]

uimm7, uimm8, uimm6, imm6, nzimm10, nzimm18, bimm9, uimm8sp, uimm9sp :: Integer -> Integer -> Integer
uimm7 lo hi = spread [(0, 1, 6), (1, 1, 2)] lo + hi * 8
uimm8 lo hi = lo * 64 + hi * 8
uimm6 lo hi = lo + hi * 32
imm6 lo hi = signed 6 (uimm6 lo hi)
nzimm10 lo hi = signed 10 (spread [(0, 1, 5), (1, 2, 7), (3, 1, 6), (4, 1, 4)] lo + hi * 512)
nzimm18 lo hi = signed 18 (lo * 4096 + hi * 131072)
bimm9 lo hi = signed 9 (spread [(0, 1, 5), (1, 2, 1), (3, 2, 6)] lo + spread [(0, 2, 3), (2, 1, 8)] hi)
uimm8sp lo hi = spread [(0, 2, 6), (2, 3, 2)] lo + hi * 32
uimm9sp lo hi = spread [(0, 3, 6), (3, 2, 3)] lo + hi * 32

-- | The instruction of a row and its free fields (lowest first, as
-- "Disasm.ISA.RiscV.Rows" notes beside each).
build :: R.Op -> [Integer] -> Maybe Insn
build op = case op of
  R.LUI        -> two (\d v -> UType LUI (rx d) (immU v))
  R.AUIPC      -> two (\d v -> UType AUIPC (rx d) (immU v))
  R.JAL        -> two (\d v -> Jal (rx d) (immJ v))
  R.JALR       -> three (\d a v -> Jalr (rx d) (rx a) (immI v))
  R.BEQ        -> branch BEQ
  R.BNE        -> branch BNE
  R.BLT        -> branch BLT
  R.BGE        -> branch BGE
  R.BLTU       -> branch BLTU
  R.BGEU       -> branch BGEU
  R.LB         -> load Byte Signed
  R.LH         -> load Half Signed
  R.LW         -> load Word Signed
  R.LD         -> load Double Signed
  R.LBU        -> load Byte Unsigned
  R.LHU        -> load Half Unsigned
  R.LWU        -> load Word Unsigned
  R.SB         -> store Byte
  R.SH         -> store Half
  R.SW         -> store Word
  R.SD         -> store Double
  R.ADDI       -> imm ADDI
  R.SLTI       -> imm SLTI
  R.SLTIU      -> imm SLTIU
  R.XORI       -> imm XORI
  R.ORI        -> imm ORI
  R.ANDI       -> imm ANDI
  R.SLLI       -> three (\d a n -> ShiftImm SLLI (rx d) (rx a) n)
  R.SRLI       -> three (\d a n -> ShiftImm SRLI (rx d) (rx a) n)
  R.SRAI       -> three (\d a n -> ShiftImm SRAI (rx d) (rx a) n)
  R.ADD        -> regs (Op ADD)
  R.SUB        -> regs (Op SUB)
  R.SLL        -> regs (Op SLL)
  R.SLT        -> regs (Op SLT)
  R.SLTU       -> regs (Op SLTU)
  R.XOR        -> regs (Op XOR)
  R.SRL        -> regs (Op SRL)
  R.SRA        -> regs (Op SRA)
  R.OR         -> regs (Op OR)
  R.AND        -> regs (Op AND)
  R.MUL        -> regs (Op MUL)
  R.MULH       -> regs (Op MULH)
  R.MULHSU     -> regs (Op MULHSU)
  R.MULHU      -> regs (Op MULHU)
  R.DIV        -> regs (Op DIV)
  R.DIVU       -> regs (Op DIVU)
  R.REM        -> regs (Op REM)
  R.REMU       -> regs (Op REMU)
  R.ADDIW      -> three (\d a v -> AddImmW (rx d) (rx a) (immI v))
  R.SLLIW      -> three (\d a n -> ShiftImmW SLLI (rx d) (rx a) n)
  R.SRLIW      -> three (\d a n -> ShiftImmW SRLI (rx d) (rx a) n)
  R.SRAIW      -> three (\d a n -> ShiftImmW SRAI (rx d) (rx a) n)
  R.ADDW       -> regs (OpW ADDW)
  R.SUBW       -> regs (OpW SUBW)
  R.SLLW       -> regs (OpW SLLW)
  R.SRLW       -> regs (OpW SRLW)
  R.SRAW       -> regs (OpW SRAW)
  R.MULW       -> regs (OpW MULW)
  R.DIVW       -> regs (OpW DIVW)
  R.DIVUW      -> regs (OpW DIVUW)
  R.REMW       -> regs (OpW REMW)
  R.REMUW      -> regs (OpW REMUW)
  R.LR_W       -> reserve Word
  R.LR_D       -> reserve Double
  R.SC_W       -> atomic (StoreCond Word)
  R.SC_D       -> atomic (StoreCond Double)
  R.AMOSWAP_W  -> atomic (Amo AMOSWAP Word)
  R.AMOADD_W   -> atomic (Amo AMOADD Word)
  R.AMOXOR_W   -> atomic (Amo AMOXOR Word)
  R.AMOAND_W   -> atomic (Amo AMOAND Word)
  R.AMOOR_W    -> atomic (Amo AMOOR Word)
  R.AMOMIN_W   -> atomic (Amo AMOMIN Word)
  R.AMOMAX_W   -> atomic (Amo AMOMAX Word)
  R.AMOMINU_W  -> atomic (Amo AMOMINU Word)
  R.AMOMAXU_W  -> atomic (Amo AMOMAXU Word)
  R.AMOSWAP_D  -> atomic (Amo AMOSWAP Double)
  R.AMOADD_D   -> atomic (Amo AMOADD Double)
  R.AMOXOR_D   -> atomic (Amo AMOXOR Double)
  R.AMOAND_D   -> atomic (Amo AMOAND Double)
  R.AMOOR_D    -> atomic (Amo AMOOR Double)
  R.AMOMIN_D   -> atomic (Amo AMOMIN Double)
  R.AMOMAX_D   -> atomic (Amo AMOMAX Double)
  R.AMOMINU_D  -> atomic (Amo AMOMINU Double)
  R.AMOMAXU_D  -> atomic (Amo AMOMAXU Double)
  R.CSRRW      -> three (\d a c -> Csr CSRRW (rx d) c (FromReg (rx a)))
  R.CSRRS      -> three (\d a c -> Csr CSRRS (rx d) c (FromReg (rx a)))
  R.CSRRC      -> three (\d a c -> Csr CSRRC (rx d) c (FromReg (rx a)))
  R.CSRRWI     -> three (\d v c -> Csr CSRRW (rx d) c (FromImm v))
  R.CSRRSI     -> three (\d v c -> Csr CSRRS (rx d) c (FromImm v))
  R.CSRRCI     -> three (\d v c -> Csr CSRRC (rx d) c (FromImm v))
  R.FENCE      -> fence
  R.FENCE_I    -> three (\_ _ _ -> FenceI)                -- (all 0: 'legal')
  R.ECALL      -> none Ecall
  R.EBREAK     -> none Ebreak
  R.MRET       -> none Mret
  R.SRET       -> none Sret
  R.WFI        -> none Wfi
  R.SFENCE_VMA -> two (\a b -> SfenceVma (rx a) (rx b))
  -- what the manual expands the compressed ones to
  R.C_ADDI4SPN -> two (\d v -> OpImm ADDI (rxP d) X2 (nzuimm10 v))
  R.C_LW       -> four (\d lo a hi -> Load Word Signed (rxP d) (rxP a) (uimm7 lo hi))
  R.C_LD       -> four (\d lo a hi -> Load Double Signed (rxP d) (rxP a) (uimm8 lo hi))
  R.C_SW       -> four (\s lo a hi -> Store Word (rxP s) (rxP a) (uimm7 lo hi))
  R.C_SD       -> four (\s lo a hi -> Store Double (rxP s) (rxP a) (uimm8 lo hi))
  R.C_NOP      -> two (\lo hi -> OpImm ADDI X0 X0 (imm6 lo hi))
  R.C_ADDI     -> three (\lo d hi -> OpImm ADDI (rx d) (rx d) (imm6 lo hi))
  R.C_ADDIW    -> three (\lo d hi -> AddImmW (rx d) (rx d) (imm6 lo hi))
  R.C_LI       -> three (\lo d hi -> OpImm ADDI (rx d) X0 (imm6 lo hi))
  R.C_ADDI16SP -> two (\lo hi -> OpImm ADDI X2 X2 (nzimm10 lo hi))
  R.C_LUI      -> three (\lo d hi -> UType LUI (rx d) (nzimm18 lo hi))
  R.C_SRLI     -> shiftP SRLI
  R.C_SRAI     -> shiftP SRAI
  R.C_ANDI     -> three (\lo d hi -> OpImm ANDI (rxP d) (rxP d) (imm6 lo hi))
  R.C_SUB      -> regsP (Op SUB)
  R.C_XOR      -> regsP (Op XOR)
  R.C_OR       -> regsP (Op OR)
  R.C_AND      -> regsP (Op AND)
  R.C_SUBW     -> regsP (OpW SUBW)
  R.C_ADDW     -> regsP (OpW ADDW)
  R.C_J        -> one (\v -> Jal X0 (imm12 v))
  R.C_JAL      -> one (\v -> Jal X1 (imm12 v))
  R.C_BEQZ     -> three (\lo a hi -> Branch BEQ (rxP a) X0 (bimm9 lo hi))
  R.C_BNEZ     -> three (\lo a hi -> Branch BNE (rxP a) X0 (bimm9 lo hi))
  R.C_SLLI     -> shift5 SLLI
  R.C_LWSP     -> three (\lo d hi -> Load Word Signed (rx d) X2 (uimm8sp lo hi))
  R.C_LDSP     -> three (\lo d hi -> Load Double Signed (rx d) X2 (uimm9sp lo hi))
  R.C_JR       -> one (\a -> Jalr X0 (rx a) 0)
  R.C_JALR     -> one (\a -> Jalr X1 (rx a) 0)
  R.C_MV       -> two (\b d -> Op ADD (rx d) X0 (rx b))
  R.C_ADD      -> two (\b d -> Op ADD (rx d) (rx d) (rx b))
  R.C_EBREAK   -> none Ebreak
  R.C_SWSP     -> two (\s v -> Store Word (rx s) X2 (uimm8sps v))
  R.C_UNIMP    -> none Unimp
  R.C_SDSP     -> two (\s v -> Store Double (rx s) X2 (uimm9sps v))
  where
    none i fs = case fs of { [] -> Just i; _ -> Nothing }
    one f fs = case fs of { [a] -> Just (f a); _ -> Nothing }
    two f fs = case fs of { [a, b] -> Just (f a b); _ -> Nothing }
    three f fs = case fs of { [a, b, c] -> Just (f a b c); _ -> Nothing }
    four f fs = case fs of { [a, b, c, d] -> Just (f a b c d); _ -> Nothing }
    branch o = four (\lo a b hi -> Branch o (rx a) (rx b) (immB lo hi))
    load w e = three (\d a v -> Load w e (rx d) (rx a) (immI v))
    store w = four (\lo a s hi -> Store w (rx s) (rx a) (immS lo hi))
    imm o = three (\d a v -> OpImm o (rx d) (rx a) (immI v))
    regs f = three (\d a b -> f (rx d) (rx a) (rx b))
    regsP f = two (\b d -> f (rxP d) (rxP d) (rxP b))
    order rl aq = Order { acquire = aq == 1, release = rl == 1 }
    reserve w = four (\d a rl aq -> LoadRes w (order rl aq) (rx d) (rx a))
    atomic f fs = case fs of
      [d, a, b, rl, aq] -> Just (f (order rl aq) (rx d) (rx b) (rx a))
      _                 -> Nothing
    fence fs = case fs of
      [_, _, s, p, m] -> Just (FenceOp (if m == 0 then Fence p s else FenceTso))
      _               -> Nothing
    -- (RV32 has no highest bit of the count)
    shiftP o = shifted o rxP
    shift5 o = shifted o rx
    shifted o r fs = case fs of
      [n, d]      -> Just (ShiftImm o (r d) (r d) n)
      [lo, d, hi] -> Just (ShiftImm o (r d) (r d) (uimm6 lo hi))
      _           -> Nothing

-- ---------------------------------------------------------------------------
-- Text: as llvm-objdump has it with -M no-aliases

mnemonic :: Decoded -> String
mnemonic d = case dInsn d of
  LoadRes _ o _ _         -> name ++ ordered o
  StoreCond _ o _ _ _     -> name ++ ordered o
  Amo _ _ o _ _ _         -> name ++ ordered o
  FenceOp FenceTso        -> "fence.tso"
  -- (LLVM: a count of 0 is the 64 of RV128)
  ShiftImm _ _ _ 0 | dLen d == 2 -> name ++ "64"
  _                       -> name
  where
    name = R.opName (dOp d)
    ordered o = case o of
      Order False False -> ""
      Order True False  -> ".aq"
      Order False True  -> ".rl"
      Order True True   -> ".aqrl"

-- | The operands as the text has them, at an address.
operands :: Xlen -> Integer -> Decoded -> [Operand]
operands x pc d
  | dLen d == 4 = full
  | otherwise = case (dOp d, dInsn d, full) of
      -- (a compressed one has less: one register is both source and
      -- result, or x0 is not written)
      (R.C_NOP, OpImm _ _ _ v, _) -> [ Imm v | v /= 0 ]
      (R.C_LUI, _, _)             -> full
      (R.C_ADDI4SPN, _, _)        -> full
      (_, ShiftImm _ rd _ 0, _)   -> [r rd]
      (_, Jal _ _, [_, t])        -> [t]
      (_, Jalr _ a _, _)          -> [r a]
      (_, _, [a, _, c])           -> [a, c]
      _                           -> full
  where
    r = Reg . rxName
    mem a v = Mem (rxName a) (ImmOff (v < 0) (abs v)) Offset
    at a = Mem (rxName a) NoOff Offset
    to off = Addr (fromInteger ((pc + off) .&. (2 ^ xlen - 1)))
    xlen = case x of { X32 -> 32; X64 -> 64 } :: Int
    full = case dInsn d of
      UType _ rd v          -> [r rd, Imm ((v `shiftR` 12) .&. 0xFFFFF)]
      Jal rd off            -> [r rd, to off]
      Jalr rd a v           -> [r rd, mem a v]
      Branch _ a b off      -> [r a, r b, to off]
      Load _ _ rd a v       -> [r rd, mem a v]
      Store _ s a v         -> [r s, mem a v]
      OpImm _ rd a v        -> [r rd, r a, Imm v]
      ShiftImm _ rd a n     -> [r rd, r a, Imm n]
      Op _ rd a b           -> [r rd, r a, r b]
      AddImmW rd a v        -> [r rd, r a, Imm v]
      ShiftImmW _ rd a n    -> [r rd, r a, Imm n]
      OpW _ rd a b          -> [r rd, r a, r b]
      LoadRes _ _ rd a      -> [r rd, at a]
      StoreCond _ _ rd s a  -> [r rd, r s, at a]
      Amo _ _ _ rd s a      -> [r rd, r s, at a]
      Csr _ rd c arg        -> [r rd, Raw (csrName x c), case arg of { FromReg a -> r a; FromImm v -> Imm v }]
      FenceOp (Fence p s)   -> [Raw (accesses p), Raw (accesses s)]
      FenceOp FenceTso      -> []
      FenceI                -> []
      Ecall                 -> []
      Ebreak                -> []
      Mret                  -> []
      Sret                  -> []
      Wfi                   -> []
      SfenceVma a b         -> [r a, r b]
      Unimp                 -> []
    accesses s = case [ c | (c, b) <- zip "iorw" [8, 4, 2, 1], s .&. b /= 0 ] of
      "" -> "0"
      t  -> t

-- | A control and status register's name, or its number where it has none.
csrName :: Xlen -> Integer -> String
csrName x n = M.findWithDefault (hex n) n (case x of { X32 -> names32; X64 -> names64 })

names32, names64 :: M.Map Integer String
names32 = M.fromList (R.csrs X32)
names64 = M.fromList (R.csrs X64)

-- | The line of a listing.
render :: String -> [Operand] -> String
render mn ops = unwords (mn : [ intercalate ", " (map operand ops) | not (null ops) ])
  where
    operand o = case o of
      Reg n -> n
      Imm v -> hex v
      Addr t -> hex (toInteger t)
      Raw t -> t
      Mem b (ImmOff neg v) _ -> hex (if neg then negate v else v) ++ "(" ++ b ++ ")"
      Mem b _ _ -> "(" ++ b ++ ")"
      _ -> ""

hex :: Integer -> String
hex v = (if v < 0 then "-0x" else "0x") ++ showHex (abs v) ""
