-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | The C28x 'Pattern' type and the machinery that turns a SPRU430 bit
-- pattern (e.g. @\"1001 010A LLLL LLLL\"@) into a matcher and an operand
-- extractor. Hand-written and reviewable; the actual table of patterns
-- ("Disasm.ISA.C28x.Tables") is generated data that calls 'mkPattern'.
module Disasm.ISA.C28x.Pattern
  ( Pattern(..)
  , Repeat(..)
  , mkPattern
  , extractOperands
  ) where

import           Data.Bits ((.&.), setBit, shiftR)
import           Data.List (nub)
import qualified Data.List as L
import           Data.Word (Word16)
import           Disasm.Core (Operand(Field))
import           Disasm.ISA.C28x.Op (Op)

-- | One decoded encoding. @patFixed@ is derived from the words'
-- fixed bits, @patFields@ from the others, so that
-- operands can be pulled out generically at decode time.
data Pattern = Pattern
  { patOp     :: !Op          -- ^ the encoding, as the lifter matches it
  , patSyntax :: !String      -- ^ SPRU430 syntax, shown as a comment
  , patMnem   :: !String      -- ^ mnemonic (first token of the syntax)
  , patFields :: [(String, [Bits])] -- ^ the operands, each with where its bits are, the high ones first
  , patFixed  :: ![(Word16, Word16)] -- ^ per word: which bits are fixed, and their values
  , patLen    :: !Int         -- ^ length in words
  , patRepeat :: !Repeat
  }

-- | Some bits of one of the words: which word, the lowest bit, how many.
data Bits = Bits !Int !Int !Int

-- | What RPT does to an instruction that follows it (SPRU430, "Repeat").
data Repeat
  = Repeats   -- ^ runs it once more than the count
  | Once      -- ^ nothing: the instruction resets the repeat counter
  deriving (Eq, Show)

-- | Build a 'Pattern' from its 'Op', the SPRU430 syntax, mnemonic and the list of
-- 16-bit pattern strings (any spaces are ignored). Fixed bits are '0'/'1';
-- every other character marks a field bit.
mkPattern :: Op -> String -> String -> Repeat -> [String] -> Pattern
mkPattern op syn mnem rep rawWords =
  Pattern { patOp     = op
          , patSyntax = syn
          , patMnem   = mnem
          , patFields = merged (concat (zipWith wordFields [0 ..] ws))
          , patFixed  = map (\w -> L.foldl' step (0, 0) (zip [15,14..0] w)) ws
          , patLen    = length ws
          , patRepeat = rep
          }
  where
    ws = map (filter (/= ' ')) rawWords
    step (m, v) (i, c)
      | c == '0'  = (setBit m i, v)
      | c == '1'  = (setBit m i, setBit v i)
      | otherwise = (m, v)
    merged fs = [ (n, [ b | (n', b) <- fs, n' == n ]) | n <- nub (map fst fs) ]

-- | Pull operands out of the fetched words.
extractOperands :: Pattern -> [Word16] -> [Operand]
extractOperands pat fetched = [ Field name (L.foldl' with 0 bs) | (name, bs) <- patFields pat ]
  where
    with v (Bits w low n) = case drop w fetched of
      x : _ -> v * 2 ^ n + toInteger ((x `shiftR` low) .&. (2 ^ n - 1))
      []    -> v

-- | The fields of one 16-char pattern, the word of this number. The
-- multi-letter names @SHFT@, @COND@ and @CNDF@ are 4-bit fields (@SHF@ a
-- 3-bit one), every other field is a maximal run of one letter (@L@ loc,
-- @C@ const, @A@ AX-select, @n@ reg number, @B@ bit, @M@/@I@/@R@ misc).
-- Fixed bits (@0@/@1@) and don't-cares (@x@) are ignored. Fields that share
-- a name, also across words, are one (word 1 high).
wordFields :: Int -> String -> [(String, Bits)]
wordFields word = go 16
  where
    -- (so many bits are left)
    go _ [] = []
    go left s@(c : _)
      | take 4 s `elem` ["SHFT", "COND", "CNDF"] = field (take 4 s) 4
      | take 3 s == "SHF" = field "SHF" 3
      | c `elem` "01xX"   = go (left - 1) (drop 1 s)
      | otherwise         = field [c] (length (takeWhile (== c) s))
      where field name n = (name, Bits word (left - n) n) : go (left - n) (drop n s)
