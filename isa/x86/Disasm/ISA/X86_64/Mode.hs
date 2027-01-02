-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds, KindSignatures #-}
-- | The mode an x86 CPU runs in. The encodings of 32 and 64 bits are one
-- but for some cells, and so are their meanings but for the width of a
-- register and an address: one decoder and one lifter take the mode.
module Disasm.ISA.X86_64.Mode
  ( Mode(..)
  , native
  , Arch(arMode, arW)
  , long
  , protected
  ) where

import           Disasm.IR.Typed (SW(SW32, SW64), W(W32, W64))

data Mode
  = Long        -- ^ 64 bits
  | Protected   -- ^ 32 bits, with flat segments
  deriving (Eq, Show)

-- | The width of a whole register, of an address and of a place on the stack.
native :: Mode -> Int
native m = case m of
  Long -> 64
  Protected -> 32

-- | A mode with that width as a type, so that what is made of the registers
-- of one cannot meet those of the other. There are these two, no others.
data Arch (n :: W) = Arch { arMode :: !Mode, arW :: !(SW n) }

long :: Arch 'W64
long = Arch Long SW64

protected :: Arch 'W32
protected = Arch Protected SW32
