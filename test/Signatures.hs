-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds #-}
-- | Parameters and results ('Disasm.Decompile.Program') of small whole
-- programs, written directly as statements, one instruction per address.
-- The register file is the C28x's shape: a whole register A that is two
-- halves, AL and AH, and two more registers: X, which can also carry a
-- result, and Y, which cannot. And how 'replace' holds a C file's
-- declarations of the functions it calls against the image's.
module Signatures
  ( signatureTests
  ) where

import           Data.List (intercalate, isPrefixOf)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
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
import           Disasm.Decompile (plainProto)
import           Disasm.Decompile.Place (declaredAs)
import           Disasm.Decompile.Program
  ( Program(pHelpers)
  , Sig
        ( Sig, sigCalled, sigClobbers, sigHandler, sigLeaves, sigLeft, sigParams, sigPointers,
          sigRets, sigStack )
  , buildProgram
  , sigOf
  )
import           Disasm.IR
  ( RegModel
        ( RegModel, rmAddrBits, rmArgOrder, rmArgRegs, rmCallerSave, rmCallPush, rmCodeBits,
          rmCodePtr, rmControl, rmDeclares, rmDevice, rmFloatReg, rmHandler, rmIntBits, rmLinkReg,
          rmMemSym, rmModes, rmModesAtCalls, rmPair, rmPointerArgs, rmPtrSym, rmRareArgs,
          rmRareRets, rmRegs, rmRetRegs, rmSP, rmStackDown, rmUnlifted, rmViews, rmVirtual )
  , views
  )
import           Disasm.IR.Typed
  ( Conv(Own)
  , Expr(RegE, Rel)
  , Reads(ReadsAny)
  , Reg
  , RelOp(Eq)
  , SomeReg(SomeReg)
  , Stmt(Call, IfGoto, Ret, Set, Store, Todo)
  , W(W1, W16, W32)
  , cnst
  , reg
  , regFile
  , std
  )
import qualified Disasm.ISA.X86_64.Sem as X86
import           Test.Tasty (TestTree, testGroup)
import           Test.Tasty.QuickCheck
  ( Property
  , (===)
  , choose
  , counterexample
  , elements
  , forAll
  , once
  , property
  , testProperty
  )

a, x, y :: Reg 'W32
a = reg "A"
x = reg "X"
y = reg "Y"

-- | A flag: a register the model calls virtual ('rmVirtual').
fl :: Reg 'W1
fl = reg "F"

al, ah, s :: Reg 'W16
al = reg "AL"
ah = reg "AH"
s = reg "S"

rm :: RegModel
rm = RegModel
  { rmViews = views [("A", ["AL", "AH"])]
  , rmVirtual = const False, rmUnlifted = const Nothing, rmModes = [], rmModesAtCalls = [], rmRareArgs = [], rmRareRets = [], rmPair = Nothing, rmFloatReg = const False
  , rmArgRegs = ["A", "AL", "AH", "X", "Y"], rmCallerSave = ["A", "AL", "AH", "X", "Y"]
  , rmRetRegs = ["A", "X"], rmArgOrder = []
  , rmRegs = regFile [SomeReg a, SomeReg x, SomeReg y, SomeReg al, SomeReg ah, SomeReg s]
  , rmSP = Nothing, rmStackDown = True, rmLinkReg = Nothing, rmControl = const Nothing, rmDeclares = const [], rmDevice = const Nothing, rmHandler = Nothing
  , rmCodeBits = 0, rmCodePtr = const Nothing, rmCallPush = 0, rmMemSym = \_ _ -> Nothing, rmPtrSym = const Nothing
  , rmAddrBits = 32, rmIntBits = 32, rmPointerArgs = [] }

-- | The same, where A and X together are one integer of twice the width
-- ('rmPair', X its high half, as r1 is of r0:r1 on ARM), and with a flag.
rmPairs :: RegModel
rmPairs = rm { rmPair = Just ("A", "X"), rmVirtual = (== "F")
             , rmRegs = regFile [SomeReg a, SomeReg x, SomeReg y, SomeReg al, SomeReg ah, SomeReg s, SomeReg fl] }

-- | The signature of each function: (entry, parameters, results). Only the
-- first function is an entry point; the others are found by their calls.
-- The one at 0x1000, which calls the others, is left out.
signatures :: RegModel -> [(Word64, [Stmt])] -> [(Word64, [String], [String])]
signatures model fs =
  [ (f, maybe [] sigParams sig, maybe [] sigRets sig) | (f, _) <- fs, f /= 0x1000, let sig = sigOf (program model fs) f ]

program :: RegModel -> [(Word64, [Stmt])] -> Program
program model fs = prog
  where
    code = M.fromList (concat [ zip [f ..] (map pure ss) | (f, ss) <- fs ])
    prog = buildProgram isa sem img (map fst (take 1 fs))
    img = Image { imgSpans = [(0x1000, 0x1000)], imgRead = const (Just 0) }
    sem = mkSemantics (\i -> M.findWithDefault [] (insnAddr i) code) model
    isa = Isa { isaName = "test", isaUnit = WordAddressed 16, isaEndian = LittleEndian
              , isaDecode = \_ at -> if M.member at code then Right (Instruction at 1 "" [] [] Nothing)
                                                         else Left (DecodeError at "no code")
              , isaFormat = const "", isaSem = Just sem, isaAlign = 1, isaEntries = const [], isaAsm = Nothing, isaBuild = Nothing, isaPacket = Nothing }

call :: Word64 -> Stmt
call f = Call (cnst (toInteger f) :: Expr 'W32) std [] []

-- | A call of a helper with a convention of its own, its return address in
-- the link register (the C28x's FFC).
callOwn :: Word64 -> Stmt
callOwn f = Call (cnst (toInteger f) :: Expr 'W32) (Own []) [] []

-- | With a link register, Y; S is the caller's over a call.
rmLinked :: RegModel
rmLinked = rm { rmLinkReg = Just "Y" }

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
  , expect "an address with no code returns nothing" [(g, [])] [(g, [], [])]
    -- With a pair. g's callers are not known, and one way to its return
    -- leaves X written and unread. On the other, f is called last; f reads
    -- X itself and leaves no pair, so what is in X there is not g's: g
    -- returns no pair
  , expectP "no pair where a way leaves a callee's second register"
      [ (g, [IfGoto (Rel Eq (RegE s) (cnst 0)) (g + 4), Set x (cnst 1), Set a (cnst 2), Ret, call f, Ret])
      , (f, [Set x (cnst 3), out x, Set a (cnst 4), Ret]) ]
      [(g, [], ["A"]), (f, [], ["A"])]
    -- The same, but the way through f too long to follow back: g is
    -- guessed to return the pair; f does not get that guess (it returned
    -- X alone, in C the value of the function)
  , expectP "a guess of a pair does not travel to a callee that leaves none"
      [ (g, [IfGoto (Rel Eq (RegE s) (cnst 0)) (g + 4), Set x (cnst 1), Set a (cnst 2), Ret, call f]
              ++ [ IfGoto (Rel Eq (RegE s) (cnst 0)) (g + i + 1) | i <- [5 .. 10] ] ++ [Ret])
      , (f, [Set x (cnst 3), out x, Set a (cnst 4), Ret]) ]
      [(g, [], ["A", "X"]), (f, [], ["A"])]
    -- f compares X and a branch tests the flag: the comparison reads X, f
    -- leaves no pair, and neither does g, which calls f last
  , expectP "a register compared before the return is not left for the caller"
      [ (g, [call f, Ret])
      , (f, [Set a (cnst 1), Set x (cnst 5), Set fl (Rel Eq (RegE x) (cnst 0)), IfGoto (RegE fl) (f + 5), out a, Ret]) ]
      [(g, [], ["A"]), (f, [], ["A"])]
    -- the caller reads only the high half of what f leaves: f returns
    -- the pair; when f leaves no pair, X is what f left there, no result
    -- (it was X alone, in C the value of the function)
  , expectP "the second register of a pair is read as the pair"
      [(main_, [call f, out x, Set a (cnst 0), Ret]), (f, [Set a (cnst 1), Set x (cnst 2), Ret])]
      [(f, [], ["A", "X"])]
  , expectP "the second register alone, of a function that leaves no pair, is no result"
      [(main_, [call f, out x, Set a (cnst 0), Ret]), (f, [Set x (cnst 2), out x, Set a (cnst 1), Ret])]
      [(f, [], [])]
    -- a helper that changes only what any call may: its call reads what the
    -- helper reads, so g takes no more than that
  , expectL "a helper's call reads its parameters"
      [(main_, [call g, Set a (cnst 0), Ret]), (g, [callOwn f, Set a (cnst 0), Ret]), (f, [out x, Set al (cnst 1), Ret])]
      [(g, ["X"], []), (f, ["X"], [])]
    -- one that changes a register that is the caller's (S), and one whose
    -- callee does: nothing is known of their calls
  , testProperty "a helper that changes a register of its caller's stays one" $ once $
      let own ss = pHelpers (program rmLinked ([(main_, [callOwn f, Ret]), (f, ss)] ++ [(g, [Set s (cnst 1), Ret])]))
      in (own [Set al (cnst 1), Ret], own [Set s (cnst 1), Ret], own [callOwn g, Ret], own [Call (RegE x) std [] [], Ret], own [Todo "hole" ReadsAny, Ret])
           === (S.singleton f, S.empty, S.empty, S.empty, S.empty)
    -- the call itself writes the link register, which f does not
  , testProperty "a helper's call changes the link register" $ once $
      let clobbered c = maybe [] sigClobbers (sigOf (program rmLinked [(main_, [c f, Ret]), (f, [Set al (cnst 1), Ret])]) f)
      in ("Y" `elem` clobbered callOwn, "Y" `elem` clobbered call, "X" `elem` clobbered callOwn) === (True, False, False)
  , testProperty "a callee declared as the image's, or refused" propDeclared ]
  where
    (main_, f, g) = (0x1000, 0x1100, 0x1200)
    expect, expectL, expectP :: String -> [(Word64, [Stmt])] -> [(Word64, [String], [String])] -> TestTree
    expect name fs want = testProperty name (once (signatures rm fs === want) :: Property)
    expectL name fs want = testProperty name (once (signatures rmLinked fs === want) :: Property)
    expectP name fs want = testProperty name (once (signatures rmPairs fs === want) :: Property)

-- | What 'declaredAs' lets through: a C file's declaration of a function it
-- calls, against the image's prototype ('plainProto', of an x86-64
-- signature). Written otherwise where a call is made the same (a pointer, a
-- signed integer, another name for a parameter, volatile), it is let
-- through; with another result (an fw_ret for one register, the way two
-- analyses that know other callers disagree), a parameter more or less, or
-- a narrower one, it is refused.
propDeclared :: Property
propDeclared = forAll sigs $ \(ps, rets) -> forAll (elements [Nothing, Just ResultOther, Just ParamMore, Just ParamLess, Just ParamNarrow]) $ \change ->
  let image = plainProto X86.regModel "sub_401000" (sig ps rets)
      ints = filter (not . rmFloatReg X86.regModel) ps
  in forAll (declaration rets ps change) $ \decl ->
       let text = unlines ["#include \"image.h\"", decl, "uint64_t sub_402000(uint64_t rdi)", "{", "    rax = sub_401000(rdi);", "    return rax;", "}"]
           got = declaredAs X86.regModel text [("sub_401000", image)]
       in counterexample (image ++ "\n" ++ decl) $
            case change of
              Nothing -> got === Right ()
              Just ParamLess | null ints -> property True
              Just _ -> property (either (const True) (const False) got)
  where
    regs = rmArgRegs X86.regModel
    (intRegs, floatRegs) = (filter (not . rmFloatReg X86.regModel) regs, filter (rmFloatReg X86.regModel) regs)
    sigs = do
      n <- choose (0, length intRegs)
      f <- choose (0, 2)
      rets <- elements [[], ["rax"], ["rax", "rdx"], take 1 [ r | r <- rmRetRegs X86.regModel, rmFloatReg X86.regModel r ]]
      pure (take n intRegs ++ take f floatRegs, rets)
    sig ps rets = Sig { sigParams = ps, sigStack = [], sigRets = rets, sigLeft = [], sigCalled = True, sigClobbers = [], sigLeaves = [], sigPointers = [], sigHandler = False }
    -- the C's declaration, as a printer with another analysis may write it
    declaration rets ps change = do
      params <- mapM param ps
      r <- result rets
      let (r', params') = case change of
            Nothing -> (r, params)
            Just ResultOther -> (case rets of { ["rax"] -> "fw_ret"; [] -> "uint64_t"; _ -> "void" }, params)
            Just ParamMore -> (r, params ++ ["uint64_t extra"])
            Just ParamLess -> (r, [ q | (q, i) <- zip params [0 :: Int ..], i /= length (filter (not . rmFloatReg X86.regModel) ps) - 1 ])
            Just ParamNarrow -> (r, case params of { [] -> ["uint32_t narrow"]; q : more -> (if "double" `isPrefixOf` q then "uint64_t x" else "uint32_t x") : more })
      pure (r' ++ " sub_401000(" ++ (if null params' then "void" else intercalate ", " params') ++ ");")
    param r
      | rmFloatReg X86.regModel r = (++ (" " ++ r)) <$> elements ["double", "float"]
      | otherwise = (++ r) <$> elements ["uint64_t ", "int64_t ", "volatile struct s_401000_rdi *", "uint8_t *", "const uint64_t "]
    result rets = case rets of
      [] -> pure "void"
      [r] | rmFloatReg X86.regModel r -> pure "double"
      [_] -> elements ["uint64_t", "int64_t", "struct s_1 *"]
      _ -> pure "fw_ret"

-- | How a declaration is made to differ.
data Change = ResultOther | ParamMore | ParamLess | ParamNarrow
  deriving (Show)
