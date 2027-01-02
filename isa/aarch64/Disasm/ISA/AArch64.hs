-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | AArch64, the 64-bit instruction set of ARMv8-A.
--
-- Not written yet (plan 0.27): it reads every word as one it does not
-- know, which is right and useless, and nothing is decompiled.
module Disasm.ISA.AArch64
  ( isa
  ) where

import           Disasm.Core
  ( AddressUnit(ByteAddressed)
  , DecodeError(DecodeError)
  , Endian(LittleEndian)
  , Image(imgRead)
  , Instruction(Instruction, insnAddr, insnComment, insnMnemonic, insnOps, insnRaw, insnUnits)
  , Isa
        ( Isa, isaAlign, isaAsm, isaBuild, isaDecode, isaEndian, isaEntries, isaFormat, isaName,
          isaPacket, isaSem, isaUnit )
  )
import           Numeric (showHex)

isa :: Isa
isa = stub "AArch64"

stub :: String -> Isa
stub name = Isa
  { isaName    = name
  , isaUnit    = ByteAddressed
  , isaEndian  = LittleEndian
  , isaDecode  = \img a -> case mapM (\i -> imgRead img (a + i)) [0 .. 4 - 1] of
      Nothing -> Left (DecodeError a "past the end")
      Just bs -> Right Instruction { insnAddr = a, insnUnits = 4, insnMnemonic = ".byte", insnOps = [], insnRaw = bs, insnComment = Just "???" }
  , isaPacket  = Nothing
  , isaFormat  = \i -> unwords (".byte" : [ "0x" ++ showHex b "" | b <- insnRaw i ])
  , isaSem     = Nothing
  , isaAlign   = 4
  , isaEntries = const []
  , isaAsm     = Nothing
  , isaBuild   = Nothing
  }
