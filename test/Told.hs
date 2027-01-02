-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | What the listing tells of an instruction, its lifting uses.
--
-- The lifter takes what it needs out of the decoded instruction, and
-- nothing says what it left: x86's @fs:@ and @gs:@ were read, printed and
-- not lifted, so @mov rax, fs:0x28@ was a read of address 0x28. So: of two
-- encodings one bit apart, of the same length, whose listings differ, the
-- lifted statements must differ too. Each pair that is rightly the same is
-- 'excused' by name below; a new one is a bug, or a line there.
--
-- It cannot see what the decoder itself leaves out (no listing tells it:
-- the comparison with another disassembler does), nor a value used wrongly
-- (the tests against the CPUs do). For every ISA in "Disasm.Registry" with
-- decompiler support.
module Told
  ( toldTests
  ) where

import           Data.Bits ((.&.), complementBit)
import           Data.Char (isDigit, isSpace)
import           Data.List (isInfixOf, isPrefixOf, nub, stripPrefix)
import           Data.Maybe (mapMaybe)
import           Data.Word (Word16, Word64)
import           Disasm.Core
  ( AddressUnit(ByteAddressed, WordAddressed)
  , Image(Image, imgRead, imgSpans)
  , Isa(isaFormat, isaName, isaSem, isaUnit)
  , Semantics
  , insnUnits
  , isUnknown
  , semLift
  , unitAt
  )
import qualified Disasm.IR.Typed as T
import           Disasm.Registry (registry)
import           Test.Tasty (TestTree, adjustOption, testGroup)
import           Test.Tasty.QuickCheck
  ( Gen
  , Property
  , QuickCheckTests(QuickCheckTests)
  , choose
  , classify
  , counterexample
  , elements
  , forAll
  , frequency
  , testProperty
  , vectorOf
  )

toldTests :: TestTree
toldTests = testGroup "what the listing tells is lifted"
  [ adjustOption (max (QuickCheckTests 4000)) $ testProperty (isaName isa) (propTold isa sem)
  | isa <- registry, Just sem <- [isaSem isa] ]

propTold :: Isa -> Semantics -> Property
propTold isa sem = forAll (genUnits isa) $ \us -> case look us of
  Nothing -> classify True "not lifted" (counterexample "" True)
  Just (n, text, ss) ->
    let same = [ (text, text') | i <- [0 .. n * unitBits isa - 1]
               , Just (n', text', ss') <- [look (flipped i us)], n' == n, text' /= text, ss' == ss
               , not (excused (isaName isa) (idle ss) text text') ]
    in counterexample (unlines [ a ++ "   and   " ++ b | (a, b) <- same ] ++ "both: " ++ ss) (null same)
  where
    base = 0x1000 :: Word64
    flipped i us = [ if j == i `div` unitBits isa then complementBit u (i `mod` unitBits isa) else u | (j, u) <- zip [0 ..] us ]
    -- (what is not lifted says so, and is printed as its bytes)
    look us = case unitAt isa (image us) base of
      Right insn | not (isUnknown insn), let ss = semLift sem insn, null [ () | T.Todo _ _ <- ss ] ->
        Just (insnUnits insn, isaFormat isa insn, show ss)
      _ -> Nothing
    image us = Image { imgSpans = [(base, fromIntegral (length us))]
                     , imgRead = \a -> if a >= base && a < base + fromIntegral (length us)
                                         then Just (us !! fromIntegral (a - base)) else Nothing }

unitBits :: Isa -> Int
unitBits isa = case isaUnit isa of { ByteAddressed -> 8; WordAddressed n -> n }

-- | Any units; on x86 often a prefix first, which few of them begin with, and
-- on AArch64 often an amount or an offset of 0.
genUnits :: Isa -> Gen [Word16]
genUnits isa = do
  us <- vectorOf 12 (choose (0, 2 ^ unitBits isa - 1))
  pre <- if isaName isa == "X86_64" then frequency [(1, pure []), (1, (: []) <$> elements [0x26, 0x2E, 0x36, 0x3E, 0x64, 0x65, 0x66, 0xF2, 0xF3])] else pure []
  none <- if isaName isa == "AArch64" then elements [False, True] else pure False
  pure (case us of
    b0 : b1 : b2 : more | none -> b0 : b1 .&. 3 : b2 .&. 0xE0 : more
    _ -> pre ++ us)

-- | No effect, or none of its operands': no statement, a register first given
-- to itself, or registers cleared (@xorps@ and @andnps@ of one with itself).
idle :: String -> Bool
idle ss = case map words (statements (drop 1 ss)) of
  [[]]                   -> True
  [r, ":=", v] : _ | r == v -> True
  sts                    -> all (\st -> length st == 3 && "0x0:" `isPrefixOf` last st) sts
  where
    statements t = case break (`elem` ",]") t of
      (s, ',' : r) -> s : statements r
      (s, _)       -> [s]

-- | Two listings whose instructions do the same (or nothing, both).
excused :: String -> Bool -> String -> String -> Bool
excused isa nothing a b = case isa of
  "X86_64" ->
       nothing
       -- segments whose base is 0
    || on flat
       -- lea gives the offset, whatever the segment
    || on (flat . (\t -> if "lea " `isPrefixOf` t then based t else t))
       -- a count is taken modulo the width, or 32 at least (so by 32 no bit
       -- moves, whichever way, and by half the width both ways round are one); sal is shl
    || all shift [a, b] && (nothing || all by32 [a, b] && on (dropLast ',' . operands) || on (flat . dropLast ',' . shl) || on (replace "rol" "ror"))
       -- hints, and the no-operation with a 16-bit operand
    || on (flat . without ["notrack ", "repz ", "repnz ", "rep "])
    || all (`elem` ["nop", "pause", "xchg ax,ax"]) [a, b]
  "Thumb2" ->
       -- the instructions after it have its conditions; hints
       all (\t -> "it" `isPrefixOf` t || mnemonic t `elem` hints) [a, b]
       -- constants at two places that are equal
    || on (dropLast '[')
       -- the a of cps: M has no such mask
    || "cps" `isPrefixOf` a && on (filter (/= 'a') . operands)
       -- an offset of 0 up or down
    || on (without [", #0x0", ", #-0x0", "#-0x0", "#0x0"])
  "ARMv7A" ->
       -- an access with the rights of a program: the same in a program
    on unprivileged
       -- hints
    || any (`isPrefixOf` a) ["pld", "pli"]
       -- 0, rotated, up or down
    || "#0" `isInfixOf` a && on (takeWhile (/= '#'))
    || on (replace ", #-0x0]" "]" . atEnd ", #-0" ", #0")
  "C28x" ->
    nothing ||
       -- the instruction after it is repeated (read with it, 'repeated'); the
       -- block after it is ('until')
       any (`isPrefixOf` a) ["RPT ", "RPTB "]
       -- an access of nothing: only its effect on the registers
    || "NOP " `isPrefixOf` a
       -- the two overflow flags are one unknown, and a bit has no flag
    || "MOVST0 " `isPrefixOf` a
       -- *BR0++ and *BR0--: the address after it is not modelled, and says so
    || on (replace "L=0xaf" "L=0xae")
       -- a 16-bit register where 32 bits are asked for, which no assembler
       -- writes: an instruction for 16 bits reads the same
    || any (`isInfixOf` a) ["L=0xa8 ", "L=0xaa ", "L=0xad "]
       -- program and data memory are one: a word copied to itself
    || all ((`elem` ["PREAD", "PWRITE"]) . mnemonic) [a, b]
       -- a far and a near branch to one target
    || all ((`elem` ["BF", "XB"]) . mnemonic) [a, b]
  -- an extender is part of the next instruction, and last in a packet it is
  -- of none; a packet that writes a register twice is none; which way a jump
  -- goes is a hint
  "Hexagon" -> all (isPrefixOf "immext(" . dropWhile isSpace . last . pieces) [a, b] || any twice [a, b] || on (replace "jump:nt" "jump:t")
  "AArch64" ->
       -- prefetches and hints (pointer authentication and the targets of
       -- branches are hints to an Armv8.0 CPU), and a result that is dropped
       nothing && all (\t -> mnemonic t `elem` hintsA64 || toZero t) [a, b]
       -- a register shifted by nothing, or extended from all its bits
    || on (without [", lsr #0", ", asr #0", ", ror #0", ", ror #0x0"] . replace " #0]" "]" . unextended)
    || all (`endsIn` ", #0") [a, b] && all ((`elem` ["lsr", "asr"]) . mnemonic) [a, b] && on operands
       -- the lowest bits of a pair of registers are those of the second
    || all ("extr " `isPrefixOf`) [a, b] && all (`endsIn` ", #0x0") [a, b] && on sansSecond
       -- the two conditions that are always
    || on (without ["b.al", "b.nv", ", al", ", nv"])
       -- an access with the rights of a program: the same in a program; an
       -- offset in bytes or in multiples of the size; and an access that says
       -- its data is not used again
    || on (replace "ldtr" "ldr" . replace "ldur" "ldr" . replace "sttr" "str" . replace "stur" "str")
    || on (replace "ldnp" "ldp" . replace "stnp" "stp")
       -- a base changed by nothing, before or after
    || on (replace ", #0x0]!" "]" . replace "], #0x0" "]")
       -- a constant 0, shifted, or added or subtracted
    || all ("#0x0" `isInfixOf`) [a, b] && on (replace "movz" "mov" . replace "sub" "add" . without [", lsl #12", ", lsl #16", ", lsl #32", ", lsl #48"])
  _ -> False
  where
    on f = f a == f b
    endsIn t e = drop (length t - length e) t == e
    hintsA64 = ["prfm", "prfum", "nop", "hint", "dgh", "xpaclri", "esb", "psb", "tsb", "gcsb", "csdb", "clrbhb", "bti", "pacm", "chkfeat"]
               ++ [ p ++ k ++ x | p <- ["pac", "aut"], k <- ["ia", "ib"], x <- ["1716", "z", "sp"] ]
    toZero t = take 4 (dropWhile isSpace (operands t)) `elem` ["xzr,", "wzr,"]
    sansSecond t = case words t of { m : d : _ : r -> m : d : r; ws -> ws }
    -- (of a W register all bits are 32, of an index or a sum of X registers 64)
    unextended t = without ([", uxtx", ", sxtx", ", lsl"] ++ concat [ [", uxtw", ", sxtw"] | take 1 (dropWhile isSpace (operands t)) == "w", '[' `notElem` t ]) t
    flat = without ["cs:", "ds:", "es:", "ss:"]
    based = without ["fs:", "gs:"]
    by32 t = drop (length t - 3) t `elem` ["x20", "x40", "x60", "x80", "xa0", "xc0", "xe0"]
    shift t = any (`isPrefixOf` t) ["rol", "ror", "rcl", "rcr", "shl", "sal", "shr", "sar"]
    shl t = maybe t ("shl" ++) (stripPrefix "sal" t)
    hints = ["nop", "yield", "wfe", "wfi", "sev"]
    -- ldrt is ldr, strbthi is strbhi
    unprivileged t = let (m, r) = break isSpace t in (if any (`isPrefixOf` m) ["ldr", "str"] then filter (/= 't') m else m) ++ r
    twice t = let ws = mapMaybe written (pieces t) in length (nub ws) < length ws
    written p = case words p of { r : "=" : _ | 'r' : ds <- r, all isDigit ds -> Just r; _ -> Nothing }
    pieces t = case break (== ';') (filter (`notElem` "{}") t) of
      (p, _ : r) -> p : pieces r
      (p, [])    -> [p]

mnemonic, operands :: String -> String
mnemonic = takeWhile (not . isSpace)
operands = dropWhile (not . isSpace)

-- | Without what is from the last such character on.
dropLast :: Char -> String -> String
dropLast c t = case break (== c) (reverse t) of
  (_, _ : r) -> reverse r
  _          -> t

atEnd :: String -> String -> String -> String
atEnd w v t = maybe t (\r -> reverse r ++ v) (stripPrefix (reverse w) (reverse t))

without :: [String] -> String -> String
without ws t = foldr (`replace` "") t ws

replace :: String -> String -> String -> String
replace w v t = case stripPrefix w t of
  Just r  -> v ++ replace w v r
  Nothing -> case t of { c : r -> c : replace w v r; [] -> [] }

