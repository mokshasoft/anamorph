-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Core, CPU-agnostic types for the disassembler.
--
-- Everything CPU-specific lives behind the 'Isa' record, so a new
-- processor is added by implementing one value of this type and
-- registering it (see "Disasm.Registry"). Nothing here mentions ARM,
-- C28x or any concrete architecture.
module Disasm.Core
  ( Endian(..)
  , AddressUnit(..)
  , Operand(..)
  , MemOff(..)
  , MemMode(..)
  , Instruction(..)
  , DecodeError(..)
  , Image(..)
  , inImage
  , everyUnits
  , isUnknown
  , Isa(..)
  , unitAt
  , Builder(..)
  , Build(..)
  , Assembler(..)
  , AsmStyle(..)
  , Passed(..)
  , inSlots
  , Piece(..)
  , Target(..)
  , Semantics
  , mkSemantics
  , semLift
  , semRegs
  , imgUnit
  , imgUnitsFrom
  ) where

import           Data.Word (Word16, Word64)
import           Disasm.IR (RegModel)
import qualified Disasm.IR.Typed as T
import           Disasm.IR.Typed.Access (oneAccess)

-- | Byte order within a single fetched word.
data Endian = LittleEndian | BigEndian
  deriving (Eq, Show)

-- | How the CPU addresses memory. One address step covers this many
-- bits. ARM is 'ByteAddressed' (8); the C28x is @'WordAddressed' 16@ —
-- one address = one 16-bit word, which is why its lengths are counted
-- in words, not bytes.
data AddressUnit
  = ByteAddressed
  | WordAddressed !Int
  deriving (Eq, Show)

-- | A decoded operand. Kept deliberately loose while tables are young:
-- an addressing mode we have not modelled yet can still be rendered via
-- 'Raw' instead of forcing a premature structure.
data Operand
  = Reg   !String           -- ^ register by name, e.g. "ACC", "AR0"
  | Imm   !Integer          -- ^ immediate / constant
  | Addr  !Word64           -- ^ absolute code/data address
  | Rel   !Integer          -- ^ pc-relative branch displacement (in units)
  | Field !String !Integer  -- ^ a named encoding field and its value
  | Shifted !String !String !Integer
                            -- ^ register with a shift: reg, kind ("lsl",
                            --   "lsr", "asr", "ror", "rrx"), amount
  | RegList ![String]       -- ^ register list (load/store multiple)
  | Mem   !String !MemOff !MemMode
                            -- ^ memory through a base register
  | Raw   !String           -- ^ not-yet-structured operand text
  deriving (Eq, Show)

-- | Offset part of a 'Mem' operand.
data MemOff
  = NoOff
  | ImmOff !Bool !Integer              -- ^ subtract?, magnitude (keeps #-0 distinct)
  | RegOff !String !Integer            -- ^ index register, lsl amount
  deriving (Eq, Show)

-- | Indexing mode of a 'Mem' operand: @[b, o]@, @[b, o]!@ or @[b], o@.
data MemMode = Offset | PreIndex | PostIndex
  deriving (Eq, Show)

-- | One decoded instruction. Addresses and lengths are in the CPU's
-- addressable units (bytes or words per 'AddressUnit').
data Instruction = Instruction
  { insnAddr     :: !Word64      -- ^ start address, in addressable units
  , insnUnits    :: !Int         -- ^ length in addressable units (>= 1)
  , insnMnemonic :: !String
  , insnOps      :: ![Operand]
  , insnRaw      :: ![Word16]    -- ^ the raw fetched words, in order
  , insnComment  :: !(Maybe String)
  } deriving (Eq, Show)

-- | A decode that could not be completed at a given address.
data DecodeError = DecodeError
  { deAddr :: !Word64
  , deMsg  :: !String
  } deriving (Eq, Show)

-- | Random-access view of the firmware image, in addressable units.
-- 'imgRead' already resolves endianness, so an ISA decoder sees clean
-- 16-bit units regardless of how the bytes were packed on disk.
data Image = Image
  { imgSpans :: ![(Word64, Word64)]    -- ^ where its code is when it runs: first address,
                                       --   number of units; apart, and in order. (What
                                       --   is copied before it runs can be read where it
                                       --   was, but is no code there.)
  , imgRead :: Word64 -> Maybe Word16  -- ^ read one unit, 'Nothing' if out of range
  }

-- | Is there code of the image at this address?
inImage :: Image -> Word64 -> Bool
inImage img a = or [ a >= s && a - s < n | (s, n) <- imgSpans img ]

-- | Every so many units of it.
everyUnits :: Image -> Word64 -> [Word64]
everyUnits img step = concat [ takeWhile (< s + n) (iterate (+ step) s) | (s, n) <- imgSpans img ]

-- | What a decoder gives for bits that are no instruction: a directive.
isUnknown :: Instruction -> Bool
isUnknown i = take 1 (insnMnemonic i) == "."

-- | An ISA plugin. A new CPU = one of these.
data Isa = Isa
  { isaName   :: !String
  , isaUnit   :: !AddressUnit
  , isaEndian :: !Endian
    -- | Decode exactly one instruction at the given address. Must either
    -- return an 'Instruction' with @insnUnits >= 1@, or a 'DecodeError'.
    -- On an unrecognised opcode the decoder should still succeed with a
    -- placeholder of the smallest instruction size (one unit for C28x, a
    -- halfword for Thumb) so the caller resynchronises on the next
    -- possible instruction start rather than guessing a length.
  , isaDecode :: Image -> Word64 -> Either DecodeError Instruction
    -- | Decode what runs as one from the given address, if that is more
    -- than an instruction: a packet of a VLIW (Hexagon), whose instructions
    -- all read the registers as they were before it, and which is the unit
    -- of jumps (a target is a packet's start, and a jump in it leaves after
    -- all of it has run). One 'Instruction' with all of it, lifted as one.
    -- 'Nothing' (every other CPU): the instruction 'isaDecode' gives. The
    -- listing goes by 'isaDecode', the analysis by 'unitAt'.
  , isaPacket :: Maybe (Image -> Word64 -> Either DecodeError Instruction)
    -- | Render one instruction to assembly text (mnemonic + operands).
  , isaFormat :: Instruction -> String
    -- | Decompiler support, if this ISA has it. The decompiler is
    -- CPU-agnostic and uses only this; a new CPU plugs in here.
  , isaSem    :: Maybe Semantics
    -- | Instruction alignment in address units (Thumb: 2 bytes, C28x: 1
    -- word): the step for a whole-image sweep for call sites.
  , isaAlign  :: Int
    -- | The functions an image says itself that it starts with: what its
    -- first branch leads to, its vector table.
  , isaEntries :: Image -> [Word64]
    -- | How its code is written for the C compiler's assembler.
  , isaAsm    :: Maybe Assembler
    -- | How C is built for it.
  , isaBuild  :: Maybe Builder
  }

-- | What runs as one from an address ('isaPacket'): what the decompiler
-- decodes and lifts.
unitAt :: Isa -> Image -> Word64 -> Either DecodeError Instruction
unitAt isa = maybe (isaDecode isa) id (isaPacket isa)

-- | The C compiler of an ISA, for one function that takes the place of an
-- original one ("Disasm.Decompile.Place").
data Builder = Builder
  { bdSteps :: Build -> ([(FilePath, String)], [[String]])
                                        -- ^ the files it needs and the commands to run
                                        --   among them; they leave an ELF file @out@
  , bdJump  :: Word64 -> Word64 -> Maybe [Word16]
                                        -- ^ a jump from an address to another, in units
  , bdHint  :: String -> Maybe String   -- ^ what a tool's error means, where it does
                                        --   not say it
  , bdByLink :: !Bool                   -- ^ it heeds 'blByLink'
  , bdKeeps :: [String] -> Bool         -- ^ it heeds 'blKeeps', for these registers
  }

data Build = Build
  { blSource  :: !FilePath
  , blFlags   :: ![String]              -- ^ more for the compiler
  , blEntry   :: !String                -- ^ the function
  , blAt      :: !Word64                -- ^ its address, and that of what comes with it after
  , blByLink  :: ![(String, Word64, Int)]
                                        -- ^ what of the image is called by the link
                                        --   register (C28x: FFC), which C has no call for:
                                        --   the name is to be a function called as C does
                                        --   that calls it. With each, the units of its
                                        --   arguments on the stack
  , blKeeps   :: ![String]              -- ^ caller-save registers a caller knows to be left
                                        --   alone, which a compiler does not: what comes
                                        --   first saves them, calls the function and puts
                                        --   them back (it has no arguments on the stack)
  , blSymbols :: ![(String, Word64, Bool)]
                                        -- ^ what is in the image; with each, whether it is
                                        --   a function
  }

-- | How to write an ISA's code as assembly within C
-- ("Disasm.Decompile.Assembly").
data Assembler = Assembler
  { asStyle     :: AsmStyle
  , asPrologue  :: Word64 -> [[Piece]]  -- ^ before the code that starts at this address
                                        --   (section, alignment)
  , asEntry     :: String -> [[Piece]]  -- ^ where the function of this name starts
  , asOutside   :: String -> [[Piece]]  -- ^ declares another function it leads to
  , asEnd       :: [[Piece]]
    -- | One instruction: its bits, with what leads out of the function by
    -- name. Given each code address it leads to, and the names of data.
    -- 'Left': it cannot be moved.
  , asInsn      :: [(Word64, Target)] -> (Word64 -> Piece) -> Instruction -> Either String [Piece]
  , asUnits     :: [Word16] -> String   -- ^ data between the instructions
  , asConstants :: Instruction -> Maybe (Word64, Word64)
                                        -- ^ constants it reads from near the code, which
                                        --   must move with it: from, to
  , asPassed    :: [Passed] -> Bool
                                        -- ^ whether the C compiler passes a function's
                                        --   parameters, printed in this order, where
                                        --   their names say
  }

-- | A parameter as the C of a function declares it.
data Passed = Passed
  { paName    :: String          -- ^ the register it is named after
  , paBits    :: Int             -- ^ its width
  , paPointer :: Bool            -- ^ declared a pointer
  , paFloat   :: Bool            -- ^ a float
  , paStack   :: Maybe Integer   -- ^ on the stack: where, from the stack pointer on entry
  } deriving (Eq, Show)

-- | Whether the parameters on the stack are where a C compiler puts them
-- (as GNU C does on x86-64 and ARM): in the order they are declared, the
-- first at this place, each in the slots of this size after the one before
-- it, one wider than a slot aligned to its size. (Of a function that
-- does not read its first, that one is declared too: 'cellsOf'.)
inSlots :: Integer -> Integer -> [Passed] -> Bool
inSlots first slot ps = go first [ (c, toInteger (paBits p)) | p <- ps, Just c <- [paStack p] ]
  where
    go _ [] = True
    go at ((c, bits) : more) =
      let n = max 1 ((bits + 8 * slot - 1) `div` (8 * slot)) * slot
          here = if n > slot then (at - first + n - 1) `div` n * n + first else at
      in c == here && go (here + n) more

-- | GNU C takes any number of lines in a statement, TI's one, and keeps
-- the statements' order.
data AsmStyle = OneStatement | PerLine

-- | Text for the assembler, or the name of something in the C text.
data Piece = Text !String | Name !String

-- | A code address an instruction leads to: in the function (its label), or
-- another function.
data Target = Here !String | There !String

-- | What an ISA supplies so "Disasm.Decompile" can lift its code. Built
-- only by 'mkSemantics', so every lifter's output keeps the rules the
-- core relies on.
data Semantics = Semantics
  { semLift :: Instruction -> [T.Stmt] -- ^ one instruction to the typed IR
  , semRegs :: RegModel                -- ^ register file + calling convention
  }

-- | An ISA's lifter and register model. Every instruction's statements
-- read each memory operand once and never read back what they stored
-- ('oneAccess': a CPU computes from the value it read or stored), through
-- variables of the core's own ('Disasm.IR.Typed.Access.isAccessReg').
mkSemantics :: (Instruction -> [T.Stmt]) -> RegModel -> Semantics
mkSemantics lift rm = Semantics
  { semLift = oneAccess . lift
  , semRegs = rm }

-- | Read a single unit or fail with a 'DecodeError' (convenience for
-- decoders).
imgUnit :: Image -> Word64 -> Either DecodeError Word16
imgUnit img a = case imgRead img a of
  Just w  -> Right w
  Nothing -> Left (DecodeError a "fetch past end of image")

-- | Read @n@ consecutive units starting at @a@, failing if any is out
-- of range.
imgUnitsFrom :: Image -> Word64 -> Int -> Either DecodeError [Word16]
imgUnitsFrom img a n =
  traverse (imgUnit img) [a + fromIntegral i | i <- [0 .. n - 1]]
