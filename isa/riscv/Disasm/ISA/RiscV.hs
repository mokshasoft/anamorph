-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | RISC-V plugin, RV32 and RV64: the base, multiplication, atomics,
-- compressed instructions, control registers, and the privileged
-- instructions that firmware has (IMAC, Zicsr, Zifencei). One decoder and
-- one lifter for both widths; floats and bit manipulation are known and not
-- decoded yet.
--
-- Byte-addressed, little-endian, instructions of 2 and 4 bytes on any even
-- address. The bits are decoded in "Disasm.ISA.RiscV.Table" and lifted in
-- "Disasm.ISA.RiscV.Lift"; here is what needs the image.
--
-- Bits that are no instruction are a @.half@, and the sweep goes on after
-- two bytes, where the next may start. One that is known but not decoded
-- is a @.word@ (or a @.half@, compressed) of its own length, as its second
-- half is none.
--
-- 'insnRaw' holds the halves, the high one first, so that the listing shows
-- a word as the manual writes it.
--
-- The text is LLVM's without aliases (llvm-objdump -M no-aliases).
module Disasm.ISA.RiscV
  ( rv32
  , rv64
  ) where

import           Data.Bits ((.&.), (.|.), shiftL)
import           Data.Word (Word16, Word64)
import           Disasm.Core
  ( AddressUnit(ByteAddressed)
  , DecodeError(DecodeError)
  , Endian(LittleEndian)
  , Image(imgRead)
  , Instruction(Instruction, insnAddr, insnComment, insnMnemonic, insnOps, insnRaw, insnUnits)
  , Isa
        ( Isa, isaAlign, isaAsm, isaBuild, isaDecode, isaEndian, isaEntries, isaFormat, isaName,
          isaPacket, isaSem, isaUnit )
  , Operand(Field, Raw)
  , isUnknown
  )
import           Disasm.ISA.RiscV.Insn (Insn(Ebreak), Xlen(X32, X64))
import           Disasm.ISA.RiscV.Sem (codeOf, semantics)
import           Disasm.ISA.RiscV.Table
  ( Decoded(dInsn, dLen)
  , Why(NotYet, Undefined)
  , decode
  , mnemonic
  , operands
  , render
  )
import           Numeric (showHex)

rv32 :: Isa
rv32 = plugin "RV32" X32

rv64 :: Isa
rv64 = plugin "RV64" X64

plugin :: String -> Xlen -> Isa
plugin name x = Isa
  { isaName    = name
  , isaUnit    = ByteAddressed
  , isaEndian  = LittleEndian
  , isaDecode  = decodeAt x
  , isaPacket  = Nothing
  , isaFormat  = format x
  , isaSem     = Just (semantics x)
  , isaAlign   = 2
  , isaEntries = const []
  , isaAsm     = Nothing
  , isaBuild   = Nothing
  }

-- | The little-endian halfword at an address.
half :: Image -> Word64 -> Maybe Word16
half img a = do
  lo <- imgRead img a
  hi <- imgRead img (a + 1)
  pure (lo .|. hi `shiftL` 8)

decodeAt :: Xlen -> Image -> Word64 -> Either DecodeError Instruction
decodeAt x img a = case half img a of
  Nothing -> Left (DecodeError a "fetch past end of image")
  Just lo
    | lo .&. 3 /= 3              -> Right (at [lo])
    | Just hi <- half img (a + 2) -> Right (at [hi, lo])
    -- (the image ends in it)
    | otherwise                  -> Right (unknown [lo] "undefined")
  where
    at hs = case decode x (codeOf hs) of
      Right d -> Instruction
        { insnAddr = a, insnUnits = dLen d, insnMnemonic = mnemonic d
        , insnOps = operands x (toInteger a) d ++ [ Field "semihosting" 1 | dInsn d == Ebreak, semihosting ]
        , insnRaw = hs, insnComment = Nothing }
      Left (NotYet _) -> unknown hs "not decoded yet"
      Left Undefined  -> unknown (drop (length hs - 1) hs) "undefined"
    unknown hs why = Instruction
      { insnAddr = a, insnUnits = 2 * length hs
      , insnMnemonic = if length hs == 2 then ".word" else ".half"
      , insnOps = [Raw ("0x" ++ concatMap hex4 hs)], insnRaw = hs, insnComment = Just why }
    -- The three instructions that ask a debugger or an emulator for a
    -- service: slli x0,x0,0x1f; ebreak; srai x0,x0,7, none of them compressed.
    semihosting = mapM (half img . (+ a) . subtract 4) [0, 2 .. 10] == Just [0x1013, 0x01F0, 0x0073, 0x0010, 0x5013, 0x4070]

hex4 :: Word16 -> String
hex4 h = let t = showHex h "" in replicate (4 - length t) '0' ++ t

format :: Xlen -> Instruction -> String
format x insn
  | isUnknown insn = unwords (insnMnemonic insn : [ t | Raw t <- insnOps insn ]) ++ maybe "" (" ; " ++) (insnComment insn)
  | otherwise = case decode x (codeOf (insnRaw insn)) of
      Right d -> render (mnemonic d) (operands x (toInteger (insnAddr insn)) d)
      Left _  -> insnMnemonic insn
