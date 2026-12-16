-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | TI TMS320C28x (C2000 DSP) instruction set plugin.
--
-- The C28x is word-addressed: one address = one 16-bit word, and
-- instructions are 1 or 2 words long. Decoding is table-driven
-- ("Disasm.ISA.C28x.Tables", generated from TI SPRU430F): the first
-- entry whose fixed bits match the fetched words wins. Its length comes
-- from how many words the manual draws, so a 2-word instruction fetches
-- its second word too. Operand field bits are pulled out generically by
-- "Disasm.ISA.C28x.Pattern". RPT and the instruction it repeats are one
-- instruction here, @RPT || x@: what x does depends on it.
--
-- Anything not in the table decodes to a one-word @.word@ placeholder so
-- the sweep resynchronises on the next word rather than guessing.
module Disasm.ISA.C28x
  ( isa
  ) where

import           Data.Bits ((.&.))
import           Data.List (find)
import           Data.Maybe (listToMaybe)
import           Data.Word (Word16, Word64)
import           Disasm.Core
  ( AddressUnit(WordAddressed)
  , DecodeError
  , Endian(BigEndian)
  , Image
  , Instruction(Instruction, insnAddr, insnComment, insnMnemonic, insnOps, insnRaw, insnUnits)
  , Isa(Isa, isaAlign, isaDecode, isaEndian, isaFormat, isaName, isaSem, isaUnit)
  , Operand(Addr, Field, Imm, Raw, Reg, Rel)
  , imgUnit
  , imgUnitsFrom
  )
import qualified Disasm.ISA.C28x.Op as Op
import           Disasm.ISA.C28x.Pattern
  ( Pattern(patFixed, patLen, patMnem, patOp, patRepeat, patSyntax)
  , Repeat(Repeats)
  , extractOperands
  )
import qualified Disasm.ISA.C28x.Sem as Sem
import           Disasm.ISA.C28x.Tables (patterns)
import           Numeric (showHex)

isa :: Isa
isa = Isa
  { isaName   = "C28x"
  , isaUnit   = WordAddressed 16
  , isaEndian = BigEndian
    -- This image stores each 16-bit word MSB-first. Evidence: restricting
    -- to opcode patterns with >=12 fixed bits (rarely matched by chance),
    -- BE matches 21% of non-blank words vs 1.4% for LE — a 15x gap. Also
    -- the first words are bytes 00 7E 3A 57 = the 0x007E3A57 header read
    -- big-endian. (Still to confirm structurally via branch self-consistency.)
  , isaDecode = decode
  , isaFormat = format
  , isaSem    = Just Sem.semantics
  , isaAlign  = 1
  }

decode :: Image -> Word64 -> Either DecodeError Instruction
decode img addr = do
  w0 <- imgUnit img addr
  case find (matchesAt addr w0) patterns of
    Nothing  -> pure (placeholder addr w0)
    Just pat -> do
      raws <- imgUnitsFrom img addr (patLen pat)
      let insn = Instruction
            { insnAddr     = addr
            , insnUnits    = patLen pat
            , insnMnemonic = patMnem pat
            , insnOps      = extractOperands pat raws ++ jumpTable img addr w0
            , insnRaw      = raws
            , insnComment  = Just (patSyntax pat)
            }
      pure $ if patOp pat `elem` [Op.RPT_K8bit, Op.RPT_loc16] then maybe insn (Sem.repeated insn) (repeats (addr + fromIntegral (patLen pat))) else insn
  where
    -- the instruction at an address, if RPT repeats it
    repeats a = do
      w <- either (const Nothing) Just (imgUnit img a)
      pat <- find (matchesAt a w) patterns
      if patRepeat pat == Repeats then either (const Nothing) Just (decode img a) else Nothing
    matchesAt a w0 p = and (zipWith fits (Just w0 : map (later a) [1 ..]) (patFixed p))
    later a i = either (const Nothing) Just (imgUnit img (a + i))
    fits w (mask, match) = mask == 0 || fmap (.&. mask) w == Just match

-- | The jump table of a dense switch, as TI's compiler writes it:
--
-- > CMPB AL,#last; SB default,HI
-- > MOVL XAR7,#table; MOVL ACC,XAR7; (add twice the index); MOVL XAR7,ACC
-- > MOVL XAR7,*+XAR7[0]; LB *XAR7
--
-- The load gets the table's address (@table@), from which the semantics
-- have the index whatever way it was added; the jump gets the targets
-- (@case@). Without the comparison nothing says how long the table is, and
-- the jump stays one through a pointer.
jumpTable :: Image -> Word64 -> Word16 -> [Operand]
jumpTable img addr w0 = case w0 of
  0xC5C7 | at (addr + 1) == Just 0x7620 -> [ Field "table" (toInteger tbl) | Just (tbl, _) <- [table addr] ]
  0x7620 | at (addr - 1) == Just 0xC5C7 -> [ Field "case" (toInteger c) | Just (_, cs) <- [table (addr - 1)], c <- cs ]
  _ -> []
  where
    at a = either (const Nothing) Just (imgUnit img a)
    before a n = [ (a', w) | k <- [1 .. n], k <= a, let a' = a - k, Just w <- [at a'] ]
    table load = listToMaybe
      [ (tbl, cs) | at (load - 1) == Just 0x1EA7                       -- MOVL XAR7,ACC
                  , (a, hi) : _ <- [[ x | x@(_, w) <- before load 14, w .&. 0xFFC0 == 0x76C0 ]]
                  , 0x06A7 `elem` map snd (before load (load - a))     -- MOVL ACC,XAR7
                  , Just lo <- [at (a + 1)]
                  , let tbl = fromIntegral (hi .&. 0x3F) * 0x10000 + fromIntegral lo
                  , (_, cmp) : _ <- [[ x | x@(g, w) <- before a 10, w .&. 0xFE00 == 0x5200, Just b <- [at (g + 1)], higher b ]]
                  , Just cs <- [mapM (entry tbl) [0 .. fromIntegral (cmp .&. 0xFF)]] ]
    higher b = b .&. 0xFF00 == 0x6600 || b == 0xFFE6                   -- SB, B ..,HI
    entry tbl i = do
      lo <- at (tbl + 2 * i)
      hi <- at (tbl + 2 * i + 1)
      let target = fromIntegral hi * 0x10000 + fromIntegral lo
      target <$ at target

-- | One-word unknown: rendered as data, flagged so it stands out.
placeholder :: Word64 -> Word16 -> Instruction
placeholder addr w0 = Instruction
  { insnAddr     = addr
  , insnUnits    = 1
  , insnMnemonic = ".word"
  , insnOps      = [Imm (fromIntegral w0)]
  , insnRaw      = [w0]
  , insnComment  = Just "???"
  }

format :: Instruction -> String
format insn =
  let cases = length [ () | Field "case" _ <- insnOps insn ]
      ops = case [ o | o <- insnOps insn, not (ofTable o) ] of
              [] -> ""
              os -> " " ++ commaSep (map fmtOp os)
      tgt = maybe "" ("  -> " ++) (branchTarget insn)
      cmt = maybe "" (" ; " ++) (insnComment insn)
      sw  = if cases > 0 then " ; switch, " ++ show cases ++ " cases" else ""
  in insnMnemonic insn ++ ops ++ tgt ++ cmt ++ sw
  where
    ofTable o = case o of { Field n _ -> n `elem` ["case", "table"]; _ -> False }

-- | Resolve a PC-relative branch target to an absolute word address.
-- Verified against this image: every 16-bit @B@ target computed as
-- @addr + signed(offset)@ lands on an instruction boundary (602/602).
-- 16-bit-offset branches carry the offset in word2; short branches carry
-- a signed 8-bit offset in the low byte of word1.
branchTarget :: Instruction -> Maybe String
branchTarget insn
  | mnem `elem` wide16, [_, off] <- insnRaw insn =
      Just (hexAddr (insnAddr insn + fromIntegral (s16 off)))
  | mnem `elem` short8, [w0] <- insnRaw insn =
      Just (hexAddr (insnAddr insn + fromIntegral (s8 (w0 .&. 0xFF))))
  | otherwise = Nothing
  where
    mnem   = insnMnemonic insn
    wide16 = ["B", "BF", "BANZ"]
    short8 = ["SB", "SBF"]
    hexAddr a = "0x" ++ showHex a ""

s16 :: Word16 -> Int
s16 x = if x >= 0x8000 then fromIntegral x - 0x10000 else fromIntegral x

s8 :: Word16 -> Int
s8 x = if x >= 0x80 then fromIntegral x - 0x100 else fromIntegral x

fmtOp :: Operand -> String
fmtOp (Reg r)     = r
fmtOp (Imm i)     = "#0x" ++ showHex i ""
fmtOp (Addr a)    = "0x" ++ showHex a ""
fmtOp (Rel d)     = (if d < 0 then "-" else "+") ++ show (abs d)
fmtOp (Field n v) = n ++ "=0x" ++ showHex v ""
fmtOp (Raw s)     = s
fmtOp o           = show o      -- ARM-style operands; the C28x decoder never makes them

commaSep :: [String] -> String
commaSep []     = ""
commaSep [x]    = x
commaSep (x:xs) = x ++ ", " ++ commaSep xs
