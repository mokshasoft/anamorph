-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | x86-64 plugin: the general-purpose integer subset compilers emit.
-- Exists mainly so the decompiler can be round-trip tested with the host
-- compilers (gcc, clang) and run natively; see roundtrip/.
--
-- Byte-addressed, little-endian, variable length (1-15 bytes). Decoding
-- is in "Disasm.ISA.X86_64.Decode", and what needs the image (jump tables)
-- in "Disasm.ISA.X86_64.Tables".
module Disasm.ISA.X86_64
  ( isa
  ) where

import           Data.Bits ((.&.), shiftR)
import           Data.List (intercalate, isPrefixOf, partition)
import           Data.Maybe (isNothing)
import           Disasm.Core
  ( AddressUnit(ByteAddressed)
  , AsmStyle(OneStatement)
  , Assembler
        ( Assembler, asConstants, asEnd, asEntry, asInsn, asOutside, asPassed, asPrologue, asStyle,
          asUnits )
  , Build(blAt, blEntry, blFlags, blSource, blSymbols)
  , Builder(Builder, bdByLink, bdHint, bdJump, bdKeeps, bdSteps)
  , Endian(LittleEndian)
  , Instruction(insnAddr, insnOps, insnRaw)
  , Isa
        ( Isa, isaAlign, isaAsm, isaBuild, isaDecode, isaEndian, isaEntries, isaFormat, isaName,
          isaPacket, isaSem, isaUnit )
  , Operand(Field)
  , Passed(paName, paStack)
  , Piece(Name, Text)
  , Target(There)
  , inSlots
  )
import           Disasm.ISA.X86_64.Decode (D(dOps), MemX(mRip), Op(M))
import           Disasm.ISA.X86_64.Mode (Mode(Long))
import qualified Disasm.ISA.X86_64.Sem as Sem
import           Disasm.ISA.X86_64.Tables (decodeAt, decoded, format)
import           Numeric (showHex)

isa :: Isa
isa = Isa
  { isaName   = "X86_64"
  , isaUnit   = ByteAddressed
  , isaEndian = LittleEndian
  , isaDecode = decodeAt Long
  , isaPacket = Nothing
  , isaFormat = format Long
  , isaSem    = Just Sem.semantics
  , isaAlign  = 1
  , isaEntries = const []
  , isaAsm    = Just assembler
  , isaBuild  = Just builder
  }

-- | GNU's compiler, for code at addresses below 2 GB.
builder :: Builder
builder = Builder
  { bdSteps = \b ->
      -- (.text at its address, not after it: placed by the location counter
      -- it would start where its constants' alignment allows, after the entry)
      ( [ ("at.ld", "SECTIONS { .text " ++ hex (blAt b) ++ " : { *(.text." ++ blEntry b ++ ") *(.text*) *(.rodata*) } .data : { *(.data*) *(.bss*) *(COMMON) }\n"
                    ++ "/DISCARD/ : { *(.comment) *(.note*) *(.eh_frame*) } }\n" ++ concat [ "PROVIDE(" ++ n ++ " = " ++ hex a ++ ");\n" | (n, a, _) <- blSymbols b ]) ]
      , [ ["gcc", "-Os", "-std=gnu11", "-ffreestanding", "-fno-pie", "-ffunction-sections", "-fcf-protection=none", "-fno-stack-protector", "-fno-asynchronous-unwind-tables"
          , "-fwrapv", "-fno-strict-aliasing", "-fno-delete-null-pointer-checks", "-fbuiltin", "-fno-math-errno"] ++ blFlags b ++ ["-c", blSource b, "-o", "new.o"]
        , ["ld", "-n", "-T", "at.ld", "-e", blEntry b, "new.o", "-o", "out"] ] )
    -- jmp rel32
  , bdJump = \from to ->
      let d = toInteger to - toInteger from - 5
      in if abs d >= 2 ^ (31 :: Int) then Nothing else Just (0xE9 : [ fromInteger (d `div` 256 ^ k `mod` 256) | k <- [0 .. 3 :: Int] ])
  , bdHint = const Nothing
  , bdByLink = False
  , bdKeeps = null
  }
  where hex n = "0x" ++ showHex n ""

-- | For GNU as. What an instruction has relative to itself that leads out
-- of the function is found in its bytes (the last four that hold the
-- distance: the decoder does not say where it was).
assembler :: Assembler
assembler = Assembler
  { asStyle = OneStatement
  , asPrologue = const [[Text ".pushsection .text,\"ax\""], [Text ".p2align 4"]]
  , asEntry = \f -> [[Text ".globl ", Name f], [Text ".type ", Name f, Text ", @function"], [Name f, Text ":"]]
  , asOutside = const []
  , asEnd = [[Text ".popsection"]]
  , asInsn = insn
  , asUnits = bytes
  , asConstants = const Nothing
  , asPassed = \ps -> let { (fs, is) = partition ("xmm" `isPrefixOf`) [ paName p | p <- ps, isNothing (paStack p) ]; ints = ["rdi", "rsi", "rdx", "rcx", "r8", "r9"] }
                       in is == take (length is) ints && (length is + length fs == length ps || length is == 6) && length fs <= 8
                          -- (above the return address)
                          && inSlots 8 8 ps
  }
  where
    bytes ws = ".byte " ++ intercalate ", " [ "0x" ++ showHex w "" | w <- ws ]
    insn goals dataName i
      | [] /= [ () | Field k _ <- insnOps i, k `elem` ["case", "swidx"] ] = Left "a jump table of whole addresses"
      | otherwise = case [ (t, Name n) | (t, There n) <- goals ] ++ [ (t, dataName t) | Just d <- [decoded Long i], M m <- dOps d, Just t <- [mRip m] ] of
          [] -> Right [Text (bytes raw)]
          (t, n) : _ -> case [ k | k <- [length raw - 4, length raw - 5 .. 1], take 4 (drop k raw) == distance t ] of
            k : _ -> Right ([ Text (bytes (take k raw) ++ "; .long "), n, Text (" - . - " ++ show (length raw - k)) ]
                            ++ [ Text ("; " ++ bytes (drop (k + 4) raw)) | length raw > k + 4 ])
            [] -> Left "a short jump out of the function"
      where
        raw = insnRaw i
        distance t = [ fromIntegral ((t - insnAddr i - fromIntegral (length raw)) `shiftR` s .&. 0xFF) | s <- [0, 8, 16, 24] ]
