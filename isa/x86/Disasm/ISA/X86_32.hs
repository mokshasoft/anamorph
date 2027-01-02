-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | x86 in 32-bit mode (i386 and on).
--
-- Not written yet (plan 0.27): it reads every byte as one it does not
-- know, which is right and useless, and nothing is decompiled.
module Disasm.ISA.X86_32
  ( isa
  ) where

import           Disasm.Core
  ( AddressUnit(ByteAddressed)
  , DecodeError(DecodeError)
  , Endian(LittleEndian)
  , Image(imgRead)
  , Instruction(Instruction, insnAddr, insnComment, insnMnemonic, insnOps, insnRaw, insnUnits)
  , Isa
        ( Isa, isaAlign, isaAsm, isaBuild, isaDecode, isaEndian, isaEntries, isaFormat, isaName, isaPacket,
          isaSem, isaUnit )
  )
import           Numeric (showHex)

isa :: Isa
isa = stub "X86_32"

stub :: String -> Isa
stub name = Isa
  { isaName    = name
  , isaUnit    = ByteAddressed
  , isaEndian  = LittleEndian
  , isaDecode  = \img a -> case mapM (\i -> imgRead img (a + i)) [0 .. 1 - 1] of
      Nothing -> Left (DecodeError a "past the end")
      Just bs -> Right Instruction { insnAddr = a, insnUnits = 1, insnMnemonic = ".byte", insnOps = [], insnRaw = bs, insnComment = Just "???" }
  , isaPacket  = Nothing
  , isaFormat  = \i -> unwords (".byte" : [ "0x" ++ showHex b "" | b <- insnRaw i ])
  , isaSem     = Nothing
  , isaAlign   = 1
  , isaEntries = const []
  , isaAsm     = Nothing
  , isaBuild   = Nothing
  }
