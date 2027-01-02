-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | A lifter of a few A64 instructions, right, and with an error put in:
-- what the comparison of "CpuA64" is tested on. It shares nothing with the
-- plugin's lifter, and is made for reading: one instruction, one word.
{-# LANGUAGE DataKinds #-}
module A64Planted
  ( Plant(Plant, plName, plWord, plIsa)
  , holes
  , plants
  , reference
  , referenceWords
  ) where

import           Data.Bits ((.|.), shiftL)
import           Data.List (isPrefixOf)
import qualified Data.Map.Strict as M
import           Data.Word (Word32)
import           Disasm.Core
  ( AddressUnit(ByteAddressed)
  , DecodeError(DecodeError)
  , Endian(LittleEndian)
  , Image(imgRead)
  , Instruction(Instruction, insnAddr, insnComment, insnMnemonic, insnOps, insnRaw, insnUnits)
  , Isa
        ( Isa, isaAlign, isaAsm, isaBuild, isaDecode, isaEndian, isaEntries, isaFormat, isaName,
          isaPacket, isaSem, isaUnit )
  , mkSemantics
  )
import           Disasm.IR
  ( RegModel
        ( RegModel, rmAddrBits, rmArgOrder, rmArgRegs, rmCallerSave, rmCallPush, rmCodeBits,
          rmCodePtr, rmControl, rmDeclares, rmDevice, rmFloatReg, rmHandler, rmIntBits, rmLinkReg,
          rmMemSym, rmModes, rmModesAtCalls, rmPair, rmPointerArgs, rmPtrSym, rmRareArgs,
          rmRareRets, rmRegs, rmRetRegs, rmSP, rmStackDown, rmViews, rmVirtual )
  , views
  )
import           Disasm.IR.Typed
  ( BinOp(Add, And, Or, SDiv, Sub, Xor)
  , Expr(Bin, MemE, Not, RegE, Rel, Sel, SExt, Trunc, ZExt)
  , Reads(ReadsAny, ReadsRegs)
  , Reg
  , RelOp(Eq, Le, Lt, UGe, UGt)
  , SomeReg(SomeReg)
  , Stmt(Call, IfGoto, Ret, Set, Store, Todo)
  , W(W1, W32, W64)
  , cnst
  , reg
  , regFile
  , std
  )

-- | An error: what it is, the instruction it is in, and the plugin with it.
data Plant = Plant { plName :: String, plWord :: Word32, plIsa :: Isa }

-- | The instructions as they are.
table :: [(Word32, Integer -> [Stmt])]
table =
  [ (0x0b020020, \_ -> [Set (x 0) (ZExt (Bin Add (w 1) (w 2)))])                       -- add w0, w1, w2
  , (0xeb010000, \_ -> flags (rx 0) (rx 1) ++ [Set (x 0) (Bin Sub (rx 0) (rx 1))])     -- subs x0, x0, x1
  , (0xa9400800, \_ -> [ Set (x 2) (MemE (Bin Add (rx 0) (cnst 8))), Set (x 0) (MemE (rx 0)) ])   -- ldp x0, x2, [x0]
  , (0xb8004c01, \_ -> [ Store (Bin Add (rx 0) (cnst 4)) (w 1), Set (x 0) (Bin Add (rx 0) (cnst 4)) ])   -- str w1, [x0, #4]!
  , (0x1ac20c20, \_ -> [Set (x 0) (ZExt (quotient (w 1) (w 2)))])                      -- sdiv w0, w1, w2
  , (0x54000100, \a -> [IfGoto (RegE (cc "eq")) (fromInteger a + 0x20)])               -- b.eq +0x20
  , (0xd63f0020, \_ -> [Call (rx 1) std [] []])                                        -- blr x1
  , (0xd61f0020, \_ -> [Call (rx 1) std [] [], Ret])                                   -- br x1
  , (0xd65f03c0, const [Ret])                                                          -- ret
  , (0x9b020c20, \_ -> [Todo "madd" (ReadsRegs [SomeReg (x 1), SomeReg (x 2), SomeReg (x 3)])])   -- madd x0, x1, x2, x3
  , (0xf2a00020, \_ -> [Set (x 0) (Bin Or (Bin And (rx 0) (cnst 0xFFFFFFFF0000FFFF)) (cnst 0x10000))])   -- movk x0, #1, lsl #16
  , (0x1e620c20, \_ -> [Set (d 0) (Sel (RegE (cc "eq")) (RegE (d 1)) (RegE (d 2))), Set (vh 0) (cnst 0)]) ]   -- fcsel d0, d1, d2, eq

referenceWords :: [Word32]
referenceWords = map fst table

reference :: Isa
reference = plugin (`M.lookup` M.fromList table)

-- | It knows every word, and lifts none.
holes :: Isa
holes = plugin (const (Just (\_ -> [Todo "a hole" ReadsAny])))

plants :: [Plant]
plants =
  [ plant "a 32-bit result keeps the upper half" 0x0b020020
      (\_ -> [Set (x 0) (Bin Or (Bin And (rx 0) (cnst 0xFFFFFFFF00000000)) (ZExt (Bin Add (w 1) (w 2))))])
  , plant "a 32-bit result is sign-extended" 0x0b020020 (\_ -> [Set (x 0) (SExt (Bin Add (w 1) (w 2)))])
  , plant "a wrong register is read" 0x0b020020 (\_ -> [Set (x 0) (ZExt (Bin Add (w 1) (w 3)))])
  , plant "a wrong register is written too" 0x0b020020 (\_ -> [Set (x 0) (ZExt (Bin Add (w 1) (w 2))), Set (x 9) (cnst 0)])
  , plant "the flags are made after the destination is written" 0xeb010000
      (\_ -> Set (x 0) (Bin Sub (rx 0) (rx 1)) : flags (rx 0) (rx 1))
  , plant "one flag is left as it was" 0xeb010000 (\_ -> drop 1 (flags (rx 0) (rx 1)) ++ [Set (x 0) (Bin Sub (rx 0) (rx 1))])
  , plant "a base is loaded before its last use" 0xa9400800
      (\_ -> [ Set (x 0) (MemE (rx 0)), Set (x 2) (MemE (Bin Add (rx 0) (cnst 8))) ])
  , plant "a base is not written back" 0xb8004c01 (\_ -> [Store (Bin Add (rx 0) (cnst 4)) (w 1)])
  , plant "a store is too wide" 0xb8004c01
      (\_ -> [ Store (Bin Add (rx 0) (cnst 4)) (rx 1), Set (x 0) (Bin Add (rx 0) (cnst 4)) ])
  , plant "a store is left out" 0xb8004c01 (\_ -> [Set (x 0) (Bin Add (rx 0) (cnst 4))])
  , plant "a store is at a wrong address" 0xb8004c01
      (\_ -> [ Store (rx 0) (w 1), Set (x 0) (Bin Add (rx 0) (cnst 4)) ])
  , plant "a division that has no value at the edges" 0x1ac20c20 (\_ -> [Set (x 0) (ZExt (Bin SDiv (w 1) (w 2)))])
  , plant "a condition is the wrong way round" 0x54000100 (\a -> [IfGoto (Not (RegE (cc "eq"))) (fromInteger a + 0x20)])
  , plant "a jump leads next to its target" 0x54000100 (\a -> [IfGoto (RegE (cc "eq")) (fromInteger a + 0x24)])
  , plant "a jump is not lifted, and nothing says so" 0x54000100 (const [])
  , plant "a call is a jump" 0xd63f0020 (\_ -> [Call (rx 1) std [] [], Ret])
  , plant "a jump is a call" 0xd61f0020 (\_ -> [Call (rx 1) std [] []])
  , plant "a return goes on" 0xd65f03c0 (const [])
  , plant "a temporary is read that nothing set" 0x0b020020 (\_ -> [Set (x 0) (RegE (reg "tmp" :: Reg 'W64))])
  , plant "the bits an instruction keeps are cleared" 0xf2a00020 (\_ -> [Set (x 0) (cnst 0x10000)])
  , plant "a scalar result keeps the upper half of the vector" 0x1e620c20 (\_ -> [Set (d 0) (Sel (RegE (cc "eq")) (RegE (d 1)) (RegE (d 2)))])
    -- (seen only by the test of what a Todo reads)
  , plant "a Todo leaves out a register" 0x9b020c20 (\_ -> [Todo "madd" (ReadsRegs [SomeReg (x 1), SomeReg (x 2)])]) ]
  where plant n word lift = Plant n word (plugin (`M.lookup` M.insert word lift (M.fromList table)))

-- | The lowest first: what the sixth plant drops is equality.
flags :: Expr 'W64 -> Expr 'W64 -> [Stmt]
flags a b =
  [ Set (cc "eq") (Rel Eq a b), Set (cc "cs") (Rel UGe a b), Set (cc "mi") (neg r)
  , Set (cc "vs") (neg (Bin And (Bin Xor a b) (Bin Xor a r)))
  , Set (cc "hi") (Rel UGt a b), Set (cc "lt") (Rel Lt a b), Set (cc "le") (Rel Le a b) ]
  where
    r = Bin Sub a b
    neg e = Rel Lt e (cnst 0)

quotient :: Expr 'W32 -> Expr 'W32 -> Expr 'W32
quotient a b = Sel (Rel Eq b (cnst 0)) (cnst 0) (Sel (Rel Eq b (cnst (-1))) (Bin Sub (cnst 0) a) (Bin SDiv a b))

x, d, vh :: Int -> Reg 'W64
x n = reg ('x' : show n)
d n = reg ('d' : show n)
vh n = reg ('v' : show n ++ "h")

rx :: Int -> Expr 'W64
rx = RegE . x

w :: Int -> Expr 'W32
w = Trunc . rx

cc :: String -> Reg 'W1
cc = reg . ("cc." ++)

-- ---------------------------------------------------------------------------

plugin :: (Word32 -> Maybe (Integer -> [Stmt])) -> Isa
plugin known = Isa
  { isaName    = "reference"
  , isaUnit    = ByteAddressed
  , isaEndian  = LittleEndian
  , isaDecode  = \img a -> case mapM (\i -> imgRead img (a + i)) [0 .. 3] of
      Nothing -> Left (DecodeError a "past the end")
      Just bs -> Right Instruction
        { insnAddr = a, insnUnits = 4, insnMnemonic = maybe ".word" (const "known") (known (wordOf bs))
        , insnOps = [], insnRaw = bs, insnComment = Nothing }
  , isaPacket  = Nothing
  , isaFormat  = insnMnemonic
  , isaSem     = Just (mkSemantics (\i -> maybe [] ($ toInteger (insnAddr i)) (known (wordOf (insnRaw i)))) model)
  , isaAlign   = 4
  , isaEntries = const []
  , isaAsm     = Nothing
  , isaBuild   = Nothing
  }
  where wordOf bs = foldr (\b acc -> acc `shiftL` 8 .|. fromIntegral b) 0 bs :: Word32

model :: RegModel
model = RegModel
  { rmViews = views [ (d' n, [s' n, s' n ++ "s1"]) | n <- [0 .. 31] ]
  , rmVirtual = ("cc." `isPrefixOf`), rmModes = [], rmModesAtCalls = [], rmArgRegs = [], rmRareArgs = []
  , rmCallerSave = [], rmRetRegs = [], rmRareRets = [], rmPair = Nothing, rmFloatReg = const False, rmArgOrder = []
  , rmRegs = regFile (map (SomeReg . x) [0 .. 30] ++ [SomeReg (reg "sp" :: Reg 'W64), SomeReg (reg "tmp" :: Reg 'W64)]
                      ++ concat [ [SomeReg (d n), SomeReg (vh n), SomeReg (reg (s' n) :: Reg 'W32), SomeReg (reg (s' n ++ "s1") :: Reg 'W32)] | n <- [0 .. 31] ]
                      ++ map (SomeReg . cc) ["eq", "cs", "mi", "vs", "hi", "lt", "le"])
  , rmSP = Just "sp", rmStackDown = True, rmLinkReg = Just "x30", rmControl = const Nothing, rmCodePtr = const Nothing
  , rmCallPush = 0, rmCodeBits = 0, rmMemSym = \_ _ -> Nothing, rmPtrSym = const Nothing, rmAddrBits = 64, rmIntBits = 32
  , rmPointerArgs = [], rmDeclares = const [], rmDevice = const Nothing, rmHandler = Nothing
  }
  where
    d' n = 'd' : show (n :: Int)
    s' n = 's' : show (n :: Int)
