-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | How a whole image is built again for a CPU ("Cli.Rebuild"): its compiler,
-- and the few lines of assembler that are not the same on all.
--
-- (This belongs in 'Disasm.Core.Builder', with what 'replace' uses. It is
-- apart while other work changes the plugins: plans/0.14, section 2.)
module Cli.Target
  ( Target(..)
  , targetOf
  ) where

import           Data.Bits ((.&.), complement, shiftL)
import           Data.Word (Word16, Word64)
import           Disasm.Core (Image(imgRead, imgSpans))
import           Numeric (showHex)

data Target = Target
  { tgCompile  :: [String]   -- ^ the compiler, with its flags for C
  , tgAssemble :: [String]   -- ^ and for assembler
  , tgLink     :: [String]   -- ^ and to link
  , tgHeader   :: [String]   -- ^ how an assembler file starts
  , tgJump     :: String -> String
                             -- ^ a jump to a function, always of the same size
  , tgJumpSize :: Word64     -- ^ in units; the same as 'Disasm.Core.bdJump' makes
  , tgTrap     :: [Word16]   -- ^ an instruction that stops, in units, where its
                             --   address is a multiple of their number
  , tgKnown    :: String -> Word64 -> [String]
                             -- ^ a name for a function that is at this address
  , tgCodeBits :: Word64     -- ^ what a function's symbol has set that is not in
                             --   its address (Thumb)
  , tgStart    :: Image -> [Word64] -> [Word64]
                             -- ^ what runs first, before memory is as C has it:
                             --   of the functions the image says it starts with
  }

-- | For an ISA, by its name.
targetOf :: String -> Maybe Target
targetOf name = lookup name [("X86_64", x86), ("Thumb2", thumb2), ("ARMv7A", a32)]

-- | What the printed C asks of every compiler. Loops are not to be made into
-- calls of memcpy: one of them may be memcpy.
asPrinted :: [String]
asPrinted =
  [ "-Os", "-std=gnu11", "-ffreestanding", "-ffunction-sections", "-fwrapv", "-fno-strict-aliasing"
  , "-fno-delete-null-pointer-checks", "-fno-tree-loop-distribute-patterns", "-ffp-contract=off" ]

x86 :: Target
x86 = Target
  { tgCompile = ["gcc"] ++ asPrinted ++ ["-fno-pie", "-fcf-protection=none", "-fno-stack-protector", "-fno-asynchronous-unwind-tables", "-Dsqrt=__builtin_sqrt", "-Dsqrtf=__builtin_sqrtf", "-fno-math-errno"]
  , tgAssemble = ["gcc"]
  , tgLink = ["gcc", "-no-pie", "-static"]
  , tgHeader = [".text"]
  , tgJump = ("jmp " ++)          -- (rel32: the function is in another file)
  , tgJumpSize = 5
  , tgTrap = [0xCC]               -- int3
  , tgKnown = \n a -> [".globl " ++ n, ".type " ++ n ++ ",@function", ".set " ++ n ++ ", 0x" ++ showHex a ""]
  , tgCodeBits = 0
  , tgStart = \_ _ -> []          -- (no image of this CPU says)
  }

thumb2 :: Target
thumb2 = Target
  { tgCompile = cpu ++ asPrinted
  , tgAssemble = cpu
  , tgLink = cpu
  , tgHeader = [".syntax unified", ".thumb"]
  , tgJump = ("b.w " ++)
  , tgJumpSize = 4
  , tgTrap = [0xDE, 0xDE]         -- udf #0xde
  , tgKnown = \n a -> [".globl " ++ n, ".type " ++ n ++ ",%function", ".thumb_set " ++ n ++ ", 0x" ++ showHex (a + 1) ""]
  , tgCodeBits = 1
  -- the reset handler, the second word of the vector table
  , tgStart = \img entries -> [ r | (b, _) : _ <- [imgSpans img], Just v <- [word img (b + 4)], let r = v .&. complement 1, r `elem` entries ]
  }
  where cpu = ["arm-none-eabi-gcc", "-mcpu=cortex-m3", "-mthumb"]

a32 :: Target
a32 = Target
  { tgCompile = cpu ++ asPrinted
  , tgAssemble = cpu
  -- (the libraries in ARM code are the default's: those for ARMv7-A are Thumb)
  , tgLink = ["arm-none-eabi-gcc", "-marm"]
  , tgHeader = [".syntax unified", ".arm"]
  , tgJump = ("b " ++)
  , tgJumpSize = 4
  , tgTrap = [0xF0, 0x00, 0xF0, 0xE7]   -- udf #0
  , tgKnown = \n a -> [".globl " ++ n, ".type " ++ n ++ ",%function", ".set " ++ n ++ ", 0x" ++ showHex a ""]
  , tgCodeBits = 0
  -- (the vectors in their order, reset the first)
  , tgStart = \_ entries -> take 1 entries
  }
  where cpu = ["arm-none-eabi-gcc", "-march=armv7-a", "-marm", "-mfloat-abi=soft"]

-- | A little-endian word.
word :: Image -> Word64 -> Maybe Word64
word img a = foldr (\b acc -> acc `shiftL` 8 + fromIntegral b) 0 <$> mapM (\k -> imgRead img (a + k)) [0 .. 3]
