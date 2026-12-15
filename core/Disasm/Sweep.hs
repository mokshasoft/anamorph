-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Linear sweep driver: decode an image from a start address to its
-- end, one instruction at a time, resynchronising on anything the ISA
-- could not decode.
--
-- The resync rule is deliberate: when a decoder cannot recognise an
-- opcode it still returns a one-unit placeholder, so the sweep advances
-- by a single addressable unit and tries again. A stretch of bad
-- alignment therefore shows up as a run of obvious @???@ lines rather
-- than plausible-looking garbage — exactly the self-reporting behaviour
-- we want from a variable-length ISA.
module Disasm.Sweep
  ( sweep
  , renderLine
  ) where

import           Data.Word (Word64)
import           Disasm.Core
  ( DecodeError(deAddr, deMsg)
  , Image(imgBase, imgSize)
  , Instruction(insnAddr, insnRaw, insnUnits)
  , Isa(isaDecode, isaFormat)
  )
import           Numeric (showHex)
import           Text.Printf (printf)

-- | Decode from @start@ until the image is exhausted.
sweep :: Isa -> Image -> Word64 -> [Either DecodeError Instruction]
sweep isa img = go
  where
    end = imgBase img + imgSize img
    go a
      | a >= end  = []
      | otherwise = case isaDecode isa img a of
          Left err ->
            -- Hard failure (e.g. fetch past end): record and stop.
            [Left err]
          Right insn ->
            let step = max 1 (insnUnits insn)
            in Right insn : go (a + fromIntegral step)

-- | One text line: @addr: raw   mnemonic operands ; comment@.
renderLine :: Isa -> Either DecodeError Instruction -> String
renderLine _   (Left err) =
  printf "%08x:  !! %s" (deAddr err) (deMsg err)
renderLine isa (Right insn) =
  let addr = printf "%08x" (insnAddr insn) :: String
      raw  = unwords [pad4 (showHex w "") | w <- insnRaw insn]
      body = isaFormat isa insn
  in printf "%s:  %-14s %s" addr raw body
  where
    pad4 s = replicate (4 - length s) '0' ++ s
