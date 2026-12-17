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

import           Data.Bits (setBit, testBit)
import           Data.List (nub)
import qualified Data.List as L
import           Data.Word (Word16)
import           Disasm.Core (Operand(Field))
import           Disasm.ISA.C28x.Op (Op)

-- | One decoded encoding. @patFixed@ is derived from the words'
-- fixed bits; @patWords@ keeps every word's raw pattern string so
-- operands can be pulled out generically at decode time.
data Pattern = Pattern
  { patOp     :: !Op          -- ^ the encoding, as the lifter matches it
  , patSyntax :: !String      -- ^ SPRU430 syntax, shown as a comment
  , patMnem   :: !String      -- ^ mnemonic (first token of the syntax)
  , patWords  :: ![String]    -- ^ per-word 16-char bit patterns (spaces stripped)
  , patFixed  :: ![(Word16, Word16)] -- ^ per word: which bits are fixed, and their values
  , patLen    :: !Int         -- ^ length in words (= length patWords)
  , patRepeat :: !Repeat
  }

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
          , patWords  = ws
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

-- | Pull operands out of the fetched words. Each pattern word is
-- tokenised into fields: the multi-letter names @SHFT@ and @COND@ are
-- atomic 4-bit fields (@SHF@ a 3-bit one), every other field is a maximal run of one letter
-- (@L@ loc, @C@ const, @A@ AX-select, @n@ reg number, @B@ bit, @M@/@I@/@R@
-- misc). Fixed bits (@0@/@1@) and don't-cares (@x@) are ignored. Fields
-- that share a name across words are concatenated (word1 high). Each
-- field renders as @name=0xHEX@ in first-appearance order.
extractOperands :: Pattern -> [Word16] -> [Operand]
extractOperands pat fetched =
  [ Field name val | (name, val) <- merged ]
  where
    -- (fieldName, [bit]) for every field token, word1 first
    perWord = concat (zipWith wordFields (patWords pat) fetched)
    -- merge same-named fields across words, preserving first appearance
    order   = nub (map fst perWord)
    merged  = [ (nm, bitsToInt (concat [bs | (n, bs) <- perWord, n == nm]))
              | nm <- order ]

-- | Tokenise one 16-char pattern against its fetched word into
-- (fieldName, bits) pairs (MSB-first within each field).
wordFields :: String -> Word16 -> [(String, [Bool])]
wordFields patStr w = go 0 patStr
  where
    bitAt i = testBit w (15 - i)           -- i counts from MSB
    go _ [] = []
    go i s@(c:_)
      | take 4 s == "SHFT" = ("SHFT", slice i 4) : go (i + 4) (drop 4 s)
      | take 4 s == "COND" = ("COND", slice i 4) : go (i + 4) (drop 4 s)
      | take 4 s == "CNDF" = ("CNDF", slice i 4) : go (i + 4) (drop 4 s)
      | take 3 s == "SHF"  = ("SHF",  slice i 3) : go (i + 3) (drop 3 s)
      | c == '0' || c == '1' || c == 'x' || c == 'X'
                           = go (i + 1) (drop 1 s)
      | otherwise =
          let run = length (takeWhile (== c) s)
          in ([c], slice i run) : go (i + run) (drop run s)
    slice start len = [bitAt j | j <- [start .. start + len - 1]]

bitsToInt :: [Bool] -> Integer
bitsToInt = L.foldl' (\acc b -> acc * 2 + (if b then 1 else 0)) 0
