-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | RISC-V's encodings, without a CPU or another disassembler:
--
--  * the rows are as the proofs ask (@tableOk@ of formal/Anamorph/Isa/Table):
--    every number fits its field, and each two differ in a bit both fix. The
--    rows of 16 bits that do not are told apart by what is reserved: no
--    word has two;
--  * the index the decoder ships with gives what the rows alone give;
--  * no field is thrown away: two words of one row are never one
--    instruction, and the fields the row gives back make the word again;
--  * what a jump, a call and a return lift to.
module RiscvT
  ( riscvTests
  ) where

import           Anamorph.Isa.Table (Field(Fix, Free), Pattern, Row(MkRow), clash, fill, rowFor)
import           Data.Bits ((.&.), complementBit, shiftR)
import qualified Data.Map.Strict as M
import           Data.Word (Word64)
import           Disasm.Core
  ( Image(Image, imgRead, imgSpans)
  , Isa(isaDecode, isaFormat, isaSem)
  , semLift
  )
import           Disasm.ISA.RiscV (rv32, rv64)
import           Disasm.ISA.RiscV.Insn (Insn, Xlen(X32, X64))
import qualified Disasm.ISA.RiscV.Rows as R
import           Disasm.ISA.RiscV.Table (Decoded(dInsn, dOp), decode, rowsLong, rowsShort)
import           Test.Tasty (TestTree, adjustOption, testGroup)
import           Test.Tasty.QuickCheck
  ( Gen
  , Property
  , QuickCheckTests(QuickCheckTests)
  , (===)
  , choose
  , conjoin
  , counterexample
  , elements
  , forAll
  , frequency
  , once
  , testProperty
  )

riscvTests :: TestTree
riscvTests = testGroup "RISC-V encodings"
  [ testProperty "numbers fit their fields, and a row has all the bits" (once (conjoin (map fitted widths)))
  , testProperty "each two rows of 32 bits differ in a bit both fix" (once (conjoin [ overlaps (rowsLong x) === [] | x <- widths ]))
  , testProperty "all words of 16 bits: one row, the index, and no field lost" (once (conjoin (map allShort widths)))
  , adjustOption (max (QuickCheckTests 2000)) (testProperty "words of 32 bits: the index, and no field lost" (conjoin (map someLong widths)))
  , testProperty "jumps, calls and returns" (once (conjoin (map flow flows)))
  ]

widths :: [Xlen]
widths = [X32, X64]

pattern' :: Row a -> Pattern
pattern' (MkRow p _ _) = p

opOf :: Row a -> a
opOf (MkRow _ _ o) = o

fitted :: Xlen -> Property
fitted x = conjoin [ bad (rowsLong x) 32 === [], bad (rowsShort x) 16 === [] ]
  where
    bad rows n = [ opOf r | r <- rows, sum (map size (pattern' r)) /= n || not (all ok (pattern' r)) ]
    size f = case f of { Fix n _ -> n; Free n -> n }
    ok f = case f of { Fix n v -> v >= 0 && v < 2 ^ n; Free _ -> True }

overlaps :: [Row R.Op] -> [(R.Op, R.Op)]
overlaps rows = case rows of
  []       -> []
  r : more -> [ (opOf r, opOf s) | s <- more, not (clash (pattern' r) (pattern' s)) ] ++ overlaps more

shorts :: [Integer]
shorts = [ w | w <- [0 .. 0xFFFF], w .&. 3 /= 3 ]

-- | Of every word: no two rows have it, the decoder gives what its row does,
-- the fields make the word again, and of one row no two words are the same
-- instruction (so there is an encoder, and the decoder looked at every bit).
allShort :: Xlen -> Property
allShort x = conjoin [ [ w | w <- shorts, not (agrees x (rowsShort x) w) ] === [], M.filter ((> 1) . length) same === M.empty ]
  where same = M.fromListWith (++) [ ((show (dOp d), dInsn d), [w]) | w <- shorts, Right d <- [decode x w] ]

agrees :: Xlen -> [Row R.Op] -> Integer -> Bool
agrees x rows w = case ([ (r, fs) | r <- rows, Just (_, fs) <- [rowFor r w] ], decode x w) of
  ([(r, fs)], Right d) -> dOp d == opOf r && fill (pattern' r) fs == w
  ([], Left _)         -> True
  _                    -> False

-- | The same of a word of a row: and with any one bit of it changed, it is
-- another instruction, or none.
someLong :: Xlen -> Property
someLong x = forAll (genLong x) $ \w ->
  let near = [ complementBit w i | i <- [0 .. 31] ]
      what v = (\d -> (dOp d, dInsn d)) <$> either (const Nothing) Just (decode x v) :: Maybe (R.Op, Insn)
  in counterexample (show (x, showBits w, what w)) $ conjoin
       [ filter (not . agrees x (rowsLong x)) [w] === []
       , [ v | v <- near, v .&. 3 == 3, Just i <- [what v], Just i == what w ] === [] ]
  where showBits w = [ w `shiftR` 16, w .&. 0xFFFF ]

-- | Half of them of a row, its fields anything.
genLong :: Xlen -> Gen Integer
genLong x = frequency
  [ (3, do r <- elements (rowsLong x)
           fill (pattern' r) <$> sequence [ choose (0, 2 ^ n - 1) | Free n <- pattern' r ])
  , (1, (\w -> w * 4 + 3) <$> choose (0, 2 ^ (30 :: Int) - 1)) ]

-- | Code at 0x1000, and of the instruction after so many of it: its text
-- and its statements (W: the width of a register).
data Flow = Flow [Xlen] [Integer] Int String String

flow :: Flow -> Property
flow (Flow xs code n text stmts) = conjoin
  [ counterexample (show x) ((isaFormat isa <$> at, show . semLift sem <$> at) === (Right text, Right ("[" ++ concatMap (wide x) stmts ++ "]")))
  | x <- xs, let isa = case x of { X32 -> rv32; X64 -> rv64 }, Just sem <- [isaSem isa]
  , let at = isaDecode isa image (0x1000 + fromIntegral (sum (map size (take n code)))) ]
  where
    wide x c = case (c, x) of { ('W', X32) -> "32"; ('W', X64) -> "64"; _ -> [c] }
    size c = if c .&. 3 == 3 then 4 else 2 :: Int
    bytes = concat [ [ fromInteger ((c `shiftR` (8 * i)) .&. 0xFF) | i <- [0 .. size c - 1] ] | c <- code ]
    image = Image { imgSpans = [(0x1000, fromIntegral (length bytes))]
                  , imgRead = \a -> if a >= 0x1000 && a < 0x1000 + fromIntegral (length bytes)
                                      then Just (bytes !! fromIntegral (a - 0x1000 :: Word64)) else Nothing }

flows :: [Flow]
flows =
  [ Flow widths [0x8082] 0 "c.jr ra" "ret"
  , Flow widths [0x00008067] 0 "jalr zero, 0x0(ra)" "ret"
  , Flow widths [0x0000, 0xFFDFF0EF] 1 "jal ra, 0xffe" "call 0xffe:W Std [] args [] res []"
  , Flow [X32] [0x2001] 0 "c.jal 0x1000" "call 0x1000:32 Std [] args [] res []"
  , Flow widths [0x0040006F] 0 "jal zero, 0x1004" "goto 0x1004"
  , Flow widths [0xBFFD] 0 "c.j 0xffe" "goto 0xffe"
  , Flow widths [0xC501] 0 "c.beqz a0, 0x1008" "if Eq a0 0x0:W goto 0x1008"
  , Flow [X32] [0x00B56463] 0 "bltu a0, a1, 0x1008" "if ULt a0 a1 goto 0x1008"
  , Flow [X32] [0x9502] 0 "c.jalr a0" "call Add a0 0x0:32 Std [] args [] res []"
  , Flow [X64] [0x00450067] 0 "jalr zero, 0x4(a0)" "call Add a0 0x4:64 Std [] args [] res [],ret"
  , Flow widths [0x005000E7] 0 "jalr ra, 0x5(zero)" "call 0x4:W Std [] args [] res []"
  , Flow widths [0x008002EF] 0 "jal t0, 0x1008" "TODO jal t0, 0x1008 ReadsAny"
  , Flow widths [0x00000073] 0 "ecall" "TODO ecall ReadsAny"
  , Flow widths [0x30200073] 0 "mret" "TODO mret ReadsAny,ret"
  , Flow widths [0x0000] 0 "c.unimp" "__builtin_trap(),ret"
  , Flow widths [0xC0001073] 0 "csrrw zero, cycle, zero" "__builtin_trap(),ret"
  , Flow widths [0x9002] 0 "c.ebreak" "__ebreak()"
  , Flow widths [0x01F01013, 0x00100073, 0x40705013] 1 "ebreak" "TODO semihosting ReadsRegs [a0,a1]"
  ]
