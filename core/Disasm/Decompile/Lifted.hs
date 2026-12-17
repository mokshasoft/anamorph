-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE GADTs #-}
-- | The lifted instructions of functions as C to be run: an emulator of
-- those functions, against which their decompiled C can be compared
-- (roundtrip/functions_c28x.py). It is not made to be read.
--
-- Nothing after the lifter is in it, on purpose: no simplification, no
-- variables, no types, not the C printer. Registers are globals, every
-- operator is a function that masks its result to the width, and a statement
-- is done before the next one. What the names mean is in
-- roundtrip/lifted.h.
module Disasm.Decompile.Lifted
  ( lifted
  ) where

import           Data.Char (isAlphaNum)
import           Data.List (intercalate)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import           Data.Word (Word64)
import           Disasm.Core (Image, Isa, Semantics, semLift, semRegs)
import           Disasm.Decompile.CFG
  ( BlockOf(bStart, bStmts, bTerm)
  , Label(Default, Is)
  , TBlock
  , TTerm(TTEnd, TTFall, TTGoto, TTIf, TTRet, TTSwitch)
  , functionBlocks
  , labelled
  , linkReturns
  )
import           Disasm.IR (RegModel(rmRegs, rmSP, rmViews), Views(viewRows), callPushes)
import           Disasm.IR.Typed
  ( Expr(Bin, Const, Logic, MemE, Not, RegE, Rel, Sel, SExt, Shift, Trunc, Un, Unk, ZExt)
  , LogOp(LAnd, LOr)
  , Reg(Reg)
  , SomeReg(SomeReg)
  , Stmt(Call, Comment, Goto, IfGoto, Intrinsic, Ret, Set, Store, Switch, Todo)
  , bitsW
  , someBits
  , someName
  , stmtRegs
  , widthOf
  )
import           Numeric (showHex)

-- | The functions at these addresses, and a table of them.
lifted :: Isa -> Semantics -> Image -> [Word64] -> String
lifted isa sem img entries = unlines $
  [ "#include \"lifted.h\"" ]
  ++ [ "REGISTER(" ++ cName r ++ ")" | r <- S.toList registers ]
  ++ [ "void f_" ++ hex f ++ "(void);" | f <- entries ]
  ++ concat [ function rm f bs | (f, bs) <- code ]
  ++ [ "const struct lifted_function lifted_functions[] = {" ]
  ++ [ "  { 0x" ++ hex f ++ ", f_" ++ hex f ++ " }," | f <- entries ]
  ++ [ "  { 0, 0 }", "};", "const struct lifted_register lifted_registers[] = {" ]
  ++ [ "  { " ++ show r ++ ", &" ++ cName r ++ " }," | r <- S.toList registers ]
  ++ [ "  { 0, 0 }", "};" ]
  where
    rm = semRegs sem
    code = [ (f, linkReturns rm (functionBlocks isa (semLift sem) (S.fromList entries) img f)) | f <- entries ]
    registers = S.fromList (map (fst . place rm) (M.elems (rmRegs rm) ++ concat [ stmtRegs s | (_, bs) <- code, b <- bs, s <- bStmts b ]))

-- | Where a register is: a whole one, and from which bit.
place :: RegModel -> SomeReg -> (String, Int)
place rm r = case [ (whole, at) | (whole, parts) <- viewRows (rmViews rm), (p, at) <- zip parts (scanl (+) 0 (map bits parts)), p == someName r ] of
  w : _ -> w
  []    -> (someName r, 0)
  where bits p = maybe 0 someBits (M.lookup p (rmRegs rm))

cName :: String -> String
cName r = "R_" ++ [ if isAlphaNum c then c else '_' | c <- r ]

hex :: Word64 -> String
hex a = showHex a ""

function :: RegModel -> Word64 -> [TBlock] -> [String]
function rm f bs = [ "void f_" ++ hex f ++ "(void)", "{" ] ++ concatMap block bs ++ [ "}" ]
  where
    block b = [ " L_" ++ hex (bStart b) ++ ": BLOCK;" ] ++ map (("  " ++) . stmt rm) (bStmts b) ++ [ "  " ++ term (bTerm b) ]
    term t = case t of
      TTRet _ -> "return;"
      TTFall a -> jump a
      TTGoto a -> jump a
      TTIf c a n -> "if (" ++ expr rm c ++ ") " ++ jump a ++ " else " ++ jump n
      TTSwitch e cs -> "switch (" ++ expr rm e ++ ") { " ++ concat [ concatMap label ls ++ jump a ++ " " | (ls, a) <- labelled cs ] ++ "} HOLE(\"switch\"); return;"
      TTEnd -> "HOLE(\"end\"); return;"
    jump a = "goto L_" ++ hex a ++ ";"
    label l = case l of { Is k -> "case " ++ number k ++ ": "; Default -> "default: " }

number :: Integer -> String
number k = "0x" ++ showHex k "ull"

stmt :: RegModel -> Stmt -> String
stmt rm s = case s of
  Set r@(Reg _ w) e | (whole, at) <- place rm (SomeReg r) -> "PUT(" ++ intercalate ", " [cName whole, show at, show (bitsW w), expr rm e] ++ ");"
  Store a e -> "STORE(" ++ intercalate ", " [show (bitsW (widthOf e)), expr rm a, expr rm e] ++ ");"
  Call t c _ _ -> pushed (callPushes rm c) (case t of
    Const k -> "CALL(" ++ number k ++ ");"
    _       -> "CALL(" ++ expr rm t ++ ");")
  Intrinsic i -> "CPU(" ++ show i ++ ");"
  Todo t _ -> "HOLE(" ++ show t ++ ");"
  Comment _ -> ";"
  -- (the blocks' ends)
  Ret -> bad
  Goto _ -> bad
  IfGoto _ _ -> bad
  Switch _ _ -> bad
  where
    bad = "HOLE(\"jump\");"
    pushed n c = case rmSP rm of
      Just sp | n /= 0 -> cName sp ++ " += " ++ show n ++ "; " ++ c ++ " " ++ cName sp ++ " -= " ++ show n ++ ";"
      _ -> c

-- | An expression of C's uint64_t, with nothing above its width. Its parts
-- are done in order.
expr :: RegModel -> Expr w -> String
expr rm ex = case ex of
  Const k -> number (k `mod` 2 ^ w)
  RegE r | (whole, at) <- place rm (SomeReg r) -> "GET(" ++ intercalate ", " [cName whole, show at, show w] ++ ")"
  MemE a -> op "LOAD" [go a]
  Bin o a b -> op ("BIN_" ++ name o) [go a, go b]
  Shift o a b -> op ("SHIFT_" ++ name o) [go a, go b]
  Rel o a b -> call ("REL_" ++ name o) (show (bitsW (widthOf a)) : [go a, go b])
  Logic LAnd a b -> "(" ++ go a ++ " && " ++ go b ++ ")"
  Logic LOr a b -> "(" ++ go a ++ " || " ++ go b ++ ")"
  Not a -> "!" ++ go a
  Un o a -> op ("UN_" ++ name o) [go a]
  ZExt a -> go a
  SExt a -> op "SEXT" [show (bitsW (widthOf a)), go a]
  Trunc a -> op "TRUNC" [go a]
  Sel c a b -> "(" ++ go c ++ " ? " ++ go a ++ " : " ++ go b ++ ")"
  Unk t -> "UNKNOWN(" ++ show t ++ ")"
  where
    w = bitsW (widthOf ex)
    go :: Expr v -> String
    go = expr rm
    op f as = call f (show w : as)
    call f as = f ++ "(" ++ intercalate ", " as ++ ")"
    -- (Fp FAdd: Fp_FAdd)
    name :: Show a => a -> String
    name = map (\c -> if c == ' ' then '_' else c) . show
