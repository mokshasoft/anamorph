-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | RISC-V, RV32 and RV64, with compressed instructions.
--
-- Not written yet (plan 0.27): it reads every halfword as one it does not
-- know, which is right and useless, and nothing is decompiled.
module Disasm.ISA.RiscV
  ( rv32
  , rv64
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

rv32 :: Isa
rv32 = stub "RV32"

rv64 :: Isa
rv64 = stub "RV64"

stub :: String -> Isa
stub name = Isa
  { isaName    = name
  , isaUnit    = ByteAddressed
  , isaEndian  = LittleEndian
  , isaDecode  = \img a -> case mapM (\i -> imgRead img (a + i)) [0 .. 2 - 1] of
      Nothing -> Left (DecodeError a "past the end")
      Just bs -> Right Instruction { insnAddr = a, insnUnits = 2, insnMnemonic = ".byte", insnOps = [], insnRaw = bs, insnComment = Just "???" }
  , isaPacket  = Nothing
  , isaFormat  = \i -> unwords (".byte" : [ "0x" ++ showHex b "" | b <- insnRaw i ])
  , isaSem     = Nothing
  , isaAlign   = 2
  , isaEntries = const []
  , isaAsm     = Nothing
  , isaBuild   = Nothing
  }
