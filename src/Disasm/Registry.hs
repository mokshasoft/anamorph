-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | The ISA registry: the one place that knows which CPUs exist.
--
-- Adding a processor means adding its 'Isa' import and one line here.
-- Nothing else in the codebase enumerates architectures.
module Disasm.Registry
  ( registry
  , lookupIsa
  , isaNames
  ) where

import           Data.List (find)
import           Disasm.Core (Isa(isaName))
import qualified Disasm.ISA.AArch64 as AArch64
import qualified Disasm.ISA.ARMv7A as ARMv7A
import qualified Disasm.ISA.C28x as C28x
import qualified Disasm.ISA.Hexagon as Hexagon
import qualified Disasm.ISA.RiscV as RiscV
import qualified Disasm.ISA.Thumb2 as Thumb2
import qualified Disasm.ISA.X86_32 as X86_32
import qualified Disasm.ISA.X86_64 as X86_64

-- | All known ISAs. Add new CPUs here.
registry :: [Isa]
registry =
  [ ARMv7A.isa
  , C28x.isa
  , Hexagon.isa
  , Thumb2.isa
  , X86_64.isa
  , AArch64.isa
  , RiscV.rv32
  , RiscV.rv64
  , X86_32.isa
  ]

-- | Find an ISA by (case-insensitive) name.
lookupIsa :: String -> Maybe Isa
lookupIsa name = find ((== lower name) . lower . isaName) registry
  where lower = map toLowerAscii

isaNames :: [String]
isaNames = map isaName registry

toLowerAscii :: Char -> Char
toLowerAscii c
  | c >= 'A' && c <= 'Z' = toEnum (fromEnum c + 32)
  | otherwise            = c
