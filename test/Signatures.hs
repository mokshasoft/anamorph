-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds #-}
-- | Parameters and results ('Disasm.Decompile.Program') of small whole
-- programs, written directly as statements, one instruction per address.
-- The register file is the C28x's shape: a whole register A that is two
-- halves, AL and AH, and two more registers: X, which can also carry a
-- result, and Y, which cannot.
module Signatures
  ( signatureTests
  ) where

import qualified Data.Map.Strict as M
import           Data.Word (Word64)
import           Disasm.Core
  ( AddressUnit(WordAddressed)
  , DecodeError(DecodeError)
  , Endian(LittleEndian)
  , Image(Image, imgRead, imgSpans)
  , Instruction(Instruction, insnAddr)
  , Isa
        ( Isa, isaAlign, isaAsm, isaBuild, isaDecode, isaEndian, isaEntries, isaFormat, isaName,
          isaPacket, isaSem, isaUnit )
  , mkSemantics
  )
import           Disasm.Decompile.Program (Sig(sigParams, sigRets), buildProgram, sigOf)
import           Disasm.IR
  ( RegModel
        ( RegModel, rmAddrBits, rmArgOrder, rmArgRegs, rmCallerSave, rmCallPush, rmCodeBits,
          rmCodePtr, rmControl, rmDeclares, rmDevice, rmFloatReg, rmHandler, rmIntBits, rmLinkReg,
          rmMemSym, rmModes, rmModesAtCalls, rmPair, rmPointerArgs, rmPtrSym, rmRareArgs,
          rmRareRets, rmRegs, rmRetRegs, rmSP, rmStackDown, rmViews, rmVirtual )
  , views
  )
import           Disasm.IR.Typed
  ( Expr(RegE, Rel)
  , Reads(ReadsAny)
  , Reg
  , RelOp(Eq)
  , SomeReg(SomeReg)
  , Stmt(Call, IfGoto, Ret, Set, Store, Todo)
  , W(W16, W32)
  , cnst
  , reg
  , regFile
  , std
  )
import           Test.Tasty (TestTree, testGroup)
import           Test.Tasty.QuickCheck (Property, (===), once, testProperty)

a, x, y :: Reg 'W32
a = reg "A"
x = reg "X"
y = reg "Y"

al, ah, s :: Reg 'W16
al = reg "AL"
ah = reg "AH"
s = reg "S"

rm :: RegModel
rm = RegModel
  { rmViews = views [("A", ["AL", "AH"])]
  , rmVirtual = const False, rmModes = [], rmModesAtCalls = [], rmRareArgs = [], rmRareRets = [], rmPair = Nothing, rmFloatReg = const False
  , rmArgRegs = ["A", "AL", "AH", "X", "Y"], rmCallerSave = ["A", "AL", "AH", "X", "Y"]
  , rmRetRegs = ["A", "X"], rmArgOrder = []
  , rmRegs = regFile [SomeReg a, SomeReg x, SomeReg y, SomeReg al, SomeReg ah, SomeReg s]
  , rmSP = Nothing, rmStackDown = True, rmLinkReg = Nothing, rmControl = const Nothing, rmDeclares = const [], rmDevice = const Nothing, rmHandler = Nothing
  , rmCodeBits = 0, rmCodePtr = const Nothing, rmCallPush = 0, rmMemSym = \_ _ -> Nothing, rmPtrSym = const Nothing
  , rmAddrBits = 32, rmIntBits = 32, rmPointerArgs = [] }

-- | The signature of each function: (entry, parameters, results). Only the
-- first function is an entry point; the others are found by their calls.
-- The one at 0x1000, which calls the others, is left out.
signatures :: [(Word64, [Stmt])] -> [(Word64, [String], [String])]
signatures fs =
  [ (f, maybe [] sigParams sig, maybe [] sigRets sig) | (f, _) <- fs, f /= 0x1000, let sig = sigOf prog f ]
  where
    code = M.fromList (concat [ zip [f ..] (map pure ss) | (f, ss) <- fs ])
    prog = buildProgram isa sem img (map fst (take 1 fs))
    img = Image { imgSpans = [(0x1000, 0x1000)], imgRead = const (Just 0) }
    sem = mkSemantics (\i -> M.findWithDefault [] (insnAddr i) code) rm
    isa = Isa { isaName = "test", isaUnit = WordAddressed 16, isaEndian = LittleEndian
              , isaDecode = \_ at -> if M.member at code then Right (Instruction at 1 "" [] [] Nothing)
                                                         else Left (DecodeError at "no code")
              , isaFormat = const "", isaSem = Just sem, isaAlign = 1, isaEntries = const [], isaAsm = Nothing, isaBuild = Nothing, isaPacket = Nothing }

call :: Word64 -> Stmt
call f = Call (cnst (toInteger f) :: Expr 'W32) std [] []

out :: Reg w -> Stmt
out r = Store (cnst 0x40 :: Expr 'W32) (RegE r)

signatureTests :: TestTree
signatureTests = testGroup "signatures"
  [ expect "a result read" [(main_, [call f, out al, Set a (cnst 0), Ret]), (f, [Set al (cnst 1), Ret])]
      [(f, [], ["AL"])]
  , expect "both halves overwritten before the whole is passed on"
      [(main_, [call f, Set al (cnst 1), Set ah (cnst 2), call g, Ret]), (f, [Set al (cnst 3), Ret]), (g, [out a, Ret])]
      [(f, [], []), (g, ["A"], [])]
    -- f writes AH on one path only: AH is neither its parameter nor, for
    -- the functions called before it, a result
  , expect "a half written on one path"
      [ (main_, [call g, call f, Set a (cnst 0), Ret])
      , (f, [IfGoto (Rel Eq (RegE s) (cnst 0)) (f + 3), Set ah (cnst 1), Set al (cnst 1), Ret]), (g, [Set ah (cnst 1), Ret]) ]
      [(f, [], []), (g, [], [])]
    -- what reaches the return unwritten, and is read, is a parameter
  , expect "a value passed through"
      [(main_, [Set x (cnst 5), call f, out x, Ret]), (f, [IfGoto (Rel Eq (RegE s) (cnst 0)) (f + 2), Set x (cnst 1), Ret])]
      [(f, ["X"], ["X"])]
    -- Y is an argument register, not a result: reading it after f says
    -- nothing about f
  , expect "a read of a register that carries no result"
      [(main_, [call f, out y, Ret]), (f, [IfGoto (Rel Eq (RegE s) (cnst 0)) (f + 2), Set y (cnst 1), Ret])]
      [(f, [], [])]
    -- the hole may read f's result, so f returns one; that is no reason to
    -- think the function f calls last does
  , expect "a guess does not travel"
      [ (main_, [call f, Todo "hole" ReadsAny, Ret])
      , (f, [Set al (cnst 1), call g, Ret]), (g, [Set al (cnst 2), Set x (cnst 3), Ret]) ]
      [(f, [], ["AL", "X"]), (g, [], [])]
    -- the arguments of a call through a pointer are not known: f's result
    -- may be one
  , expect "a result passed to a call through a pointer"
      [(main_, [call f, Call (RegE s) std [] [], Ret]), (f, [Set al (cnst 1), Ret])]
      [(f, [], ["AL"])]
    -- g may return its argument
  , expect "callers unknown, the result of its last call returned"
      [(g, [call f, Ret]), (f, [Set a (cnst 1), Ret])] [(g, [], ["A"]), (f, [], ["A"])]
  , expect "callers unknown, the argument left in place" [(g, [Ret])] [(g, ["A"], ["A"])]
  , expect "an address with no code returns nothing" [(g, [])] [(g, [], [])] ]
  where
    (main_, f, g) = (0x1000, 0x1100, 0x1200)
    expect :: String -> [(Word64, [Stmt])] -> [(Word64, [String], [String])] -> TestTree
    expect name fs want = testProperty name (once (signatures fs === want) :: Property)
