-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | TI TMS320C28x (C2000 DSP) instruction set plugin.
--
-- The C28x is word-addressed: one address = one 16-bit word, and
-- instructions are 1 or 2 words long. Decoding is table-driven
-- ("Disasm.ISA.C28x.Tables", generated from TI SPRU430F): the first
-- entry whose fixed bits match the fetched words wins. Its length comes
-- from how many words the manual draws, so a 2-word instruction fetches
-- its second word too. An instruction that RPT repeats and that is lifted
-- with its count is an entry of two words, @RPT || x@. Operand field bits are pulled out generically by
-- "Disasm.ISA.C28x.Pattern".
--
-- Anything not in the table decodes to a one-word @.word@ placeholder so
-- the sweep resynchronises on the next word rather than guessing.
module Disasm.ISA.C28x
  ( isa
  ) where

import           Data.Bits ((.&.))
import           Data.List (find)
import           Data.Word (Word16, Word64)
import           Disasm.Core
  ( AddressUnit(WordAddressed)
  , DecodeError
  , Endian(BigEndian)
  , Image
  , Instruction(Instruction, insnAddr, insnComment, insnMnemonic, insnOps, insnRaw, insnUnits)
  , Isa(Isa, isaAlign, isaDecode, isaEndian, isaFormat, isaName, isaSem, isaUnit)
  , Operand(Addr, Field, Imm, Raw, Reg, Rel)
  , imgUnit
  , imgUnitsFrom
  )
import           Disasm.ISA.C28x.Pattern
  ( Pattern(patFixed, patLen, patMnem, patSyntax)
  , extractOperands
  )
import qualified Disasm.ISA.C28x.Sem as Sem
import           Disasm.ISA.C28x.Tables (patterns)
import           Numeric (showHex)

isa :: Isa
isa = Isa
  { isaName   = "C28x"
  , isaUnit   = WordAddressed 16
  , isaEndian = BigEndian
    -- This image stores each 16-bit word MSB-first. Evidence: restricting
    -- to opcode patterns with >=12 fixed bits (rarely matched by chance),
    -- BE matches 21% of non-blank words vs 1.4% for LE — a 15x gap. Also
    -- the first words are bytes 00 7E 3A 57 = the 0x007E3A57 header read
    -- big-endian. (Still to confirm structurally via branch self-consistency.)
  , isaDecode = decode
  , isaFormat = format
  , isaSem    = Just Sem.semantics
  , isaAlign  = 1
  }

decode :: Image -> Word64 -> Either DecodeError Instruction
decode img addr = do
  w0 <- imgUnit img addr
  case find (matches w0) patterns of
    Nothing  -> pure (placeholder addr w0)
    Just pat -> do
      raws <- imgUnitsFrom img addr (patLen pat)
      pure Instruction
        { insnAddr     = addr
        , insnUnits    = patLen pat
        , insnMnemonic = patMnem pat
        , insnOps      = extractOperands pat raws
        , insnRaw      = raws
        , insnComment  = Just (patSyntax pat)
        }
  where
    matches w0 p = and (zipWith fits (Just w0 : map later [1 ..]) (patFixed p))
    later i = either (const Nothing) Just (imgUnit img (addr + i))
    fits w (mask, match) = mask == 0 || fmap (.&. mask) w == Just match

-- | One-word unknown: rendered as data, flagged so it stands out.
placeholder :: Word64 -> Word16 -> Instruction
placeholder addr w0 = Instruction
  { insnAddr     = addr
  , insnUnits    = 1
  , insnMnemonic = ".word"
  , insnOps      = [Imm (fromIntegral w0)]
  , insnRaw      = [w0]
  , insnComment  = Just "???"
  }

format :: Instruction -> String
format insn =
  let ops = case insnOps insn of
              [] -> ""
              os -> " " ++ commaSep (map fmtOp os)
      tgt = maybe "" ("  -> " ++) (branchTarget insn)
      cmt = maybe "" (" ; " ++) (insnComment insn)
  in insnMnemonic insn ++ ops ++ tgt ++ cmt

-- | Resolve a PC-relative branch target to an absolute word address.
-- Verified against this image: every 16-bit @B@ target computed as
-- @addr + signed(offset)@ lands on an instruction boundary (602/602).
-- 16-bit-offset branches carry the offset in word2; short branches carry
-- a signed 8-bit offset in the low byte of word1.
branchTarget :: Instruction -> Maybe String
branchTarget insn
  | mnem `elem` wide16, [_, off] <- insnRaw insn =
      Just (hexAddr (insnAddr insn + fromIntegral (s16 off)))
  | mnem `elem` short8, [w0] <- insnRaw insn =
      Just (hexAddr (insnAddr insn + fromIntegral (s8 (w0 .&. 0xFF))))
  | otherwise = Nothing
  where
    mnem   = insnMnemonic insn
    wide16 = ["B", "BF", "BANZ"]
    short8 = ["SB", "SBF"]
    hexAddr a = "0x" ++ showHex a ""

s16 :: Word16 -> Int
s16 x = if x >= 0x8000 then fromIntegral x - 0x10000 else fromIntegral x

s8 :: Word16 -> Int
s8 x = if x >= 0x80 then fromIntegral x - 0x100 else fromIntegral x

fmtOp :: Operand -> String
fmtOp (Reg r)     = r
fmtOp (Imm i)     = "#0x" ++ showHex i ""
fmtOp (Addr a)    = "0x" ++ showHex a ""
fmtOp (Rel d)     = (if d < 0 then "-" else "+") ++ show (abs d)
fmtOp (Field n v) = n ++ "=0x" ++ showHex v ""
fmtOp (Raw s)     = s
fmtOp o           = show o      -- ARM-style operands; the C28x decoder never makes them

commaSep :: [String] -> String
commaSep []     = ""
commaSep [x]    = x
commaSep (x:xs) = x ++ ", " ++ commaSep xs
