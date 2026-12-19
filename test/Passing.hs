-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later

-- | Where the C compiler passes parameters ('asPassed'). For the C28x the
-- cases are what TI's compiler (C2000-CGT 22.6, EABI, -O2, fpu32) did with
-- functions of these parameter types: which registers each read, and where
-- on the stack, from the stack pointer on entry.
module Passing
  ( passingTests
  ) where

import           Data.Maybe (fromJust)
import           Disasm.Core (Assembler(asPassed), Isa(isaAsm), Passed(Passed))
import qualified Disasm.ISA.C28x as C28x
import qualified Disasm.ISA.Thumb2 as Thumb2
import qualified Disasm.ISA.X86_64 as X86
import           Test.Tasty (TestTree, testGroup)
import           Test.Tasty.QuickCheck (conjoin, counterexample, once, testProperty)

passingTests :: TestTree
passingTests = testGroup "calling convention"
  [ testProperty "C28x parameters are where TI's compiler puts them" (once (conjoin (map (check c28x) c28xCases)))
  , testProperty "C28x parameters elsewhere are not" (once (conjoin (map (refused c28x) c28xWrong)))
  , testProperty "ARM and x86-64 stack parameters are where GNU C puts them" (once (conjoin (map (check arm) armCases ++ map (check x86) x86Cases)))
  , testProperty "ARM and x86-64 stack parameters elsewhere are not" (once (conjoin (map (refused arm) armWrong ++ map (refused x86) x86Wrong))) ]
  where
    c28x = asPassed (fromJust (isaAsm C28x.isa))
    arm = asPassed (fromJust (isaAsm Thumb2.isa))
    x86 = asPassed (fromJust (isaAsm X86.isa))
    check passed (what, ps) = counterexample (what ++ ": " ++ show ps) (passed ps)
    refused passed (what, ps) = counterexample (what ++ ": " ++ show ps) (not (passed ps))

-- | A 16-bit, a 32-bit integer, a pointer, a float; in a register or at a
-- place on the stack.
s, l, p, f :: String -> Passed
s r = Passed r 16 False False Nothing
l r = Passed r 32 False False Nothing
p r = Passed r 32 True False Nothing
f r = Passed r 32 False True Nothing

at, atP, atF :: Int -> Integer -> Passed
at n c = Passed "stk" n False False (Just c)
atP n c = Passed "stk" n True False (Just c)
atF n c = Passed "stk" n False True (Just c)

c28xCases :: [(String, [Passed])]
c28xCases =
  [ ("sssss", [s "AL", s "AH", s "AR4", s "AR5", at 16 (-3)])
  , ("sssssss", [s "AL", s "AH", s "AR4", s "AR5", at 16 (-3), at 16 (-4), at 16 (-5)])
  , ("ll", [l "ACC", at 32 (-4)])
  , ("lll", [l "ACC", at 32 (-4), at 32 (-6)])
  -- the 32-bit one first: the others in what is left
  , ("sl", [s "AR4", l "ACC"])
  , ("sls", [s "AR4", l "ACC", s "AR5"])
  , ("sssl", [s "AR4", s "AR5", at 16 (-3), l "ACC"])
  , ("lsl", [l "ACC", s "AR4", at 32 (-4)])
  , ("llsss", [l "ACC", at 32 (-4), s "AR4", s "AR5", at 16 (-5)])
  , ("sssssls", [s "AR4", s "AR5", at 16 (-3), at 16 (-4), at 16 (-5), l "ACC", at 16 (-6)])
  , ("pp", [p "XAR4", p "XAR5"])
  , ("pppp", [p "XAR4", p "XAR5", atP 32 (-4), atP 32 (-6)])
  , ("sp", [s "AL", p "XAR4"])
  , ("plp", [p "XAR4", l "ACC", p "XAR5"])
  , ("slp", [s "AR5", l "ACC", p "XAR4"])
  , ("ppplss", [p "XAR4", p "XAR5", atP 32 (-4), l "ACC", at 16 (-5), at 16 (-6)])
  , ("ff", [f "R0H", f "R1H"])
  , ("ffffff", [f "R0H", f "R1H", f "R2H", f "R3H", atF 32 (-4), atF 32 (-6)])
  , ("fl", [f "R0H", l "ACC"]) ]

-- | What the decompiler may see that TI's compiler would pass otherwise.
c28xWrong :: [(String, [Passed])]
c28xWrong =
  [ ("a 32-bit integer is not passed in XAR4", [l "ACC", l "XAR4"])
  , ("a 16-bit one not in AL where ACC is taken", [s "AL", l "ACC"])
  , ("nor in AR4 before AL is", [s "AR4"])
  , ("a pointer not in XAR6", [p "XAR4", p "XAR5", p "XAR6"])
  , ("a stack argument is where those before it end", [l "ACC", at 32 (-6)])
  , ("of 32 bits at an even place", [s "AL", s "AH", s "AR4", s "AR5", at 16 (-3), at 32 (-5)])
  , ("not in P", [l "ACC", l "P"])
  -- (the decompiler declares what is on the stack an integer)
  , ("an integer where pointers are passed takes ACC", [p "XAR4", p "XAR5", at 32 (-4)]) ]

-- | Four registers, then the stack from where the stack pointer is on entry.
armCases, armWrong :: [(String, [Passed])]
armCases =
  [ ("lllll", map l ["r0", "r1", "r2", "r3"] ++ [at 32 0])
  , ("lllllll", map l ["r0", "r1", "r2", "r3"] ++ [at 32 0, at 32 4, at 32 8])
  , ("a 64-bit one at the next even place", map l ["r0", "r1", "r2", "r3"] ++ [at 32 0, at 64 8]) ]
armWrong =
  [ ("the second stack argument alone", map l ["r0", "r1", "r2", "r3"] ++ [at 32 4])
  , ("with a gap", map l ["r0", "r1", "r2", "r3"] ++ [at 32 0, at 32 8])
  , ("out of order", map l ["r0", "r1", "r2", "r3"] ++ [at 32 4, at 32 0])
  , ("a 64-bit one at an odd place", map l ["r0", "r1", "r2", "r3"] ++ [at 32 0, at 64 4])
  , ("on the stack before the registers are taken", [l "r0", at 32 0]) ]

-- | Six registers, then the stack above the return address.
x86Cases, x86Wrong :: [(String, [Passed])]
x86Cases =
  [ ("lllllll", map q ["rdi", "rsi", "rdx", "rcx", "r8", "r9"] ++ [at 64 8])
  , ("lllllllll", map q ["rdi", "rsi", "rdx", "rcx", "r8", "r9"] ++ [at 64 8, at 32 16, at 64 24]) ]
  where q r = Passed r 64 False False Nothing
x86Wrong =
  [ ("the second stack argument alone", map q ["rdi", "rsi", "rdx", "rcx", "r8", "r9"] ++ [at 64 16])
  , ("at the return address", map q ["rdi", "rsi", "rdx", "rcx", "r8", "r9"] ++ [at 64 0])
  , ("with a gap", map q ["rdi", "rsi", "rdx", "rcx", "r8", "r9"] ++ [at 64 8, at 64 24]) ]
  where q r = Passed r 64 False False Nothing
