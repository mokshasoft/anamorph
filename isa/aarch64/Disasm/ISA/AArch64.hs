-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | AArch64 plugin: the A64 instruction set of Armv8.0-A, for now without
-- floats and Advanced SIMD.
--
-- Byte-addressed, little-endian, every instruction one aligned word. The
-- encodings are in "Disasm.ISA.AArch64.Table", the text in
-- "Disasm.ISA.AArch64.Text", the meaning in "Disasm.ISA.AArch64.Sem"; this
-- module adds what needs the image: the constant a load from near the code
-- loads. (Not yet: jump tables, assembly and building.)
--
-- 'insnRaw' holds the word's two halves, the high one first, so that the
-- listing shows the word as the manual writes it.
module Disasm.ISA.AArch64
  ( isa
  ) where

import           Data.List (intercalate)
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
  , Operand(Addr, Field, Raw)
  )
import           Disasm.ISA.AArch64.Insn (Insn(LoadLit), LitK(LitX))
import           Disasm.ISA.AArch64.Sem (semantics)
import           Disasm.ISA.AArch64.Table (Why(NotYet, Undefined, Unpredictable), decode)
import           Disasm.ISA.AArch64.Text (hex, targetOf, text)
import           Numeric (showHex)

isa :: Isa
isa = Isa
  { isaName    = "AArch64"
  , isaUnit    = ByteAddressed
  , isaEndian  = LittleEndian
  , isaDecode  = decodeAt
  , isaPacket  = Nothing
  , isaFormat  = format
  , isaSem     = Just semantics
  , isaAlign   = 4
  , isaEntries = const []
  , isaAsm     = Nothing
  , isaBuild   = Nothing
  }

-- | The little-endian value of so many bytes at an address.
valueAt :: Image -> Word64 -> Word64 -> Maybe Integer
valueAt img a n = foldr (\b acc -> acc * 256 + toInteger b) 0 <$> mapM (\k -> imgRead img (a + k)) [0 .. n - 1]

decodeAt :: Image -> Word64 -> Either DecodeError Instruction
decodeAt img a = case valueAt img a 4 of
  Nothing -> Left (DecodeError a "fetch past end of image")
  Just w  -> Right $ case decode w of
    Left why -> Instruction
      { insnAddr = a, insnUnits = 4, insnMnemonic = ".word"
      , insnOps = [Raw ("0x" ++ hex8 w)], insnRaw = halves w
      , insnComment = Just (case why of
          Undefined -> "undefined"
          Unpredictable -> "unpredictable"
          NotYet -> "not decoded yet") }
    Right i ->
      let (m, os) = text a i
          -- (an address is the last operand, where there is one)
          ops = case targetOf a i of
            Just t | not (null os) -> map Raw (init os) ++ [Addr t]
            _                      -> map Raw os
      in Instruction
        { insnAddr = a, insnUnits = 4, insnMnemonic = m
        , insnOps = ops ++ literal img a i, insnRaw = halves w, insnComment = Nothing }
  where
    halves w = map fromInteger [w `div` 65536, w `mod` 65536] :: [Word16]

hex8 :: Integer -> String
hex8 w = let h = showHex w "" in replicate (8 - length h) '0' ++ h

-- | A load from near the code: the value it loads, as @Field "literal" v@
-- (shown as a "; =0x..." comment). Code and its constants are read-only.
literal :: Image -> Word64 -> Insn -> [Operand]
literal img a i = case i of
  LoadLit k _ _ | Just t <- targetOf a i, Just v <- valueAt img t (if k == LitX then 8 else 4) -> [Field "literal" v]
  _ -> []

format :: Instruction -> String
format insn = insnMnemonic insn ++ (if null os then "" else ' ' : intercalate ", " os)
  ++ concat [ " ; =" ++ hex v | Field "literal" v <- insnOps insn ] ++ maybe "" (" ; " ++) (insnComment insn)
  where
    os = concatMap shown (insnOps insn)
    shown o = case o of
      Raw s  -> [s]
      Addr t -> [hex (toInteger t)]
      _      -> []
