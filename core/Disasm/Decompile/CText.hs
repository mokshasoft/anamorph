-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | The text of the formal printer's C expressions (formal/Anamorph/C/Syntax.agda,
-- printed by Anamorph.C.PrintE): every operation in parentheses, each
-- literal in hexadecimal from ten on, with the suffix that gives it the
-- type the syntax says (none where C's own rule gives it), written as
-- Print.hs's printer writes (a load through the stack pointer plain, any
-- other volatile). This is the part of the printing no proof covers
-- (formal/TRUSTED.md).
module Disasm.Decompile.CText
  ( ceText
  , csText
  , peText
  , renameVars
  , tyText
  ) where

import           Anamorph.C.Stmt (CS(SSet, SSetP, SSetT, SSetter, SStore, SStoreT, SText))
import           Anamorph.C.Syntax
  ( AtS(ADeref, AFld, AIdx)
  , CE(EBin, ECast, EGlob, EIx, ELit, ELoad, EPAt, EPIx, EPVar, ESel, EUn, EUnk, EVar)
  , COp
        ( CAdd, CAnd, CDiv, CEq, CGe, CGt, CLAnd, CLe, CLOr, CLt, CMod, CMul, CMulHi, CNe, COr,
          CShl, CShr, CShv, CSub, CXor )
  , CSh(CSa, CSl, CSr)
  , CTy(Ty)
  , CUop(CClz, CCtz, CInv, CNeg, CNot, CPop, CSat)
  , PE(PCast, PStep, PVar)
  )
import           Data.Char (isAlphaNum)
import           Numeric (showHex)

-- | The text of a C expression of the formal printer (Anamorph.C.Syntax),
-- where int has ib bits: every operation in parentheses, each literal with
-- the suffix that gives it its type.
-- | A statement's text, of its expressions' and pointer expressions'
-- texts.
csText :: (CE -> String) -> (PE -> String) -> CS -> String
csText ce pe s = case s of
  SSet v e     -> v ++ " = " ++ ce e ++ ";"
  SSetP v p    -> v ++ " = " ++ pe p ++ ";"
  SStore pl e  -> ce pl ++ " = " ++ ce e ++ ";"
  SSetter _ f e -> f ++ "(" ++ ce e ++ ");"
  SSetT v t    -> v ++ " = " ++ t ++ ";"
  SStoreT pl t -> ce pl ++ " = " ++ t ++ ";"
  SText t      -> t

-- | The expression with its variables renamed (a control register read by
-- its getter, whose text names it as a variable does). A name declared as
-- a pointer stays: a control register is never one. (No wildcard: a form
-- left out would keep the register's bare name, which C does not have.)
renameVars :: (String -> String) -> CE -> CE
renameVars f = go
  where
    go e = case e of
      EVar v t            -> EVar (f v) t
      ELoad t a           -> ELoad t (go a)
      EIx s k i sc n a t  -> EIx s k (go i) sc n a t
      EPIx s k i n t      -> EPIx s k (go i) n t
      ECast t a           -> ECast t (go a)
      EBin o a b          -> EBin o (go a) (go b)
      EUn o a             -> EUn o (go a)
      ESel c a b          -> ESel (go c) (go a) (go b)
      EPVar _ _           -> e
      EPAt _ _ _ _ _      -> e
      EGlob _ _           -> e
      ELit _ _            -> e
      EUnk _ _            -> e

ceText :: Integer -> CE -> String
ceText ib e = strip (ceIn ib e)

-- | The text of what a pointer variable is given: a pointer, some elements
-- on from one, or a number converted to the pointer's type (in
-- parentheses unless a name). The number's text is the caller's, who knows
-- the registers that have getters: 'ceText' here would not.
peText :: (CE -> String) -> PE -> String
peText ce p = case p of
  PVar q -> q
  PStep q _ j _ -> q ++ (if j < 0 then " - " else " + ") ++ show (abs j)
  PCast t _ e -> let x = ce e in
    "(" ++ t ++ ")" ++ (if all (\ch -> isAlphaNum ch || ch == '_') x then x else "(" ++ x ++ ")")

-- (a binary operation and ?: in parentheses, so every operand stands
-- alone; the whole without them)
ceIn :: Integer -> CE -> String
ceIn ib e = case e of
  ELit k t -> litText ib k t
  EVar v _ -> v
  EGlob v _ -> v
  EPVar v t -> "(" ++ tyText t ++ ")" ++ v
  EPAt v _ _ s _ -> case s of
    ADeref -> '*' : v
    AIdx j -> v ++ "[" ++ show j ++ "]"
    AFld f -> v ++ "->" ++ f
  EIx v _ i _ _ s _ -> v ++ "[" ++ strip (ceIn ib i) ++ "]" ++ (case s of { AFld f -> '.' : f; _ -> "" })
  EPIx v _ i _ _ -> v ++ "[" ++ strip (ceIn ib i) ++ "]"
  -- (fwdec.h's: it stops the program)
  EUnk w _ -> "unknown(" ++ show w ++ ")"
  ELoad t a -> "*(" ++ (if usesSp0 a then "" else "volatile ") ++ tyText t ++ " *)(" ++ strip (ceIn ib a) ++ ")"
  ECast t a -> "(" ++ tyText t ++ ")" ++ ceIn ib a
  -- (the high half of a product: fwdec.h's helpers, of the values and the width)
  EBin (CMulHi s n) a b -> (if s then "fw_smulhi(" else "fw_umulhi(") ++ strip (ceIn ib a) ++ ", " ++ strip (ceIn ib b) ++ ", " ++ show n ++ ")"
  -- (a shift by a count not known below the width: fwdec.h's helpers)
  EBin (CShv k n) a b -> (case k of { CSl -> "fw_shl("; CSr -> "fw_shr("; CSa -> "fw_sar(" }) ++ strip (ceIn ib a) ++ ", " ++ strip (ceIn ib b) ++ ", " ++ show n ++ ")"
  EBin o a b -> "(" ++ ceIn ib a ++ " " ++ opText o ++ " " ++ ceIn ib b ++ ")"
  -- (- -x would be --x)
  -- (the counts: fwdec.h's helpers, of the value and its width)
  EUn (CClz n) a -> "fw_clz(" ++ strip (ceIn ib a) ++ ", " ++ show n ++ ")"
  EUn (CCtz n) a -> "fw_ctz(" ++ strip (ceIn ib a) ++ ", " ++ show n ++ ")"
  EUn (CPop n) a -> "fw_popcnt(" ++ strip (ceIn ib a) ++ ", " ++ show n ++ ")"
  EUn (CSat n) a -> "fw_sat32(" ++ strip (ceIn ib a) ++ ", " ++ show n ++ ")"
  EUn o a@(EUn _ _) -> unText o ++ "(" ++ ceIn ib a ++ ")"
  EUn o a -> unText o ++ ceIn ib a
  ESel c a b -> "(" ++ ceIn ib c ++ " ? " ++ ceIn ib a ++ " : " ++ ceIn ib b ++ ")"

-- | A literal of k, of type t: decimal below ten, else hexadecimal; the
-- suffix the first of none, u, LL, ULL (and L, UL where int has 16 bits
-- and long 32) whose C type is t. (From 2^63 always ULL, as Print.hs.)
litText :: Integer -> Integer -> CTy -> String
litText ib k t
  | k < 0 = error "ceText: a negative literal"
  | otherwise = case [ sfx | sfx <- sfxs, k < 2 ^ (63 :: Int) || sfx == "ULL", litType sfx == Just t ] of
      sfx : _ -> digits ++ sfx
      []      -> error ("ceText: no literal " ++ show k ++ " of type " ++ show t)
  where
    digits = if k < 10 then show k else "0x" ++ showHex k ""
    sfxs = ["", "u"] ++ (if ib == 16 then ["L", "UL"] else []) ++ ["LL", "ULL"]
    fits s w = if s then k < 2 ^ (w - 1) else k < 2 ^ w
    firstOf ts = case [ Ty s w | (s, w) <- ts, fits s w ] of
      x : _ -> Just x
      []    -> Nothing
    long = if ib == 16 then [(True, 32), (False, 32)] else []
    -- C's types for each suffix, decimal (signed only) or hexadecimal
    litType sfx = case sfx of
      ""    | k < 10    -> firstOf [(True, ib)]
            | otherwise -> firstOf ([(True, ib), (False, ib)] ++ long ++ [(True, 64), (False, 64)])
      "u"   -> firstOf ([(False, ib)] ++ [ x | x@(False, _) <- long ] ++ [(False, 64)])
      "L"   -> firstOf (long ++ [(True, 64), (False, 64)])
      "UL"  -> firstOf ([ x | x@(False, _) <- long ] ++ [(False, 64)])
      "LL"  -> firstOf [(True, 64), (False, 64)]
      _     -> firstOf [(False, 64)]

usesSp0 :: CE -> Bool
usesSp0 e = case e of
  EVar v _ -> v == "sp0"
  ELit _ _ -> False
  EGlob _ _ -> False
  EPVar v _ -> v == "sp0"
  EPAt v _ _ _ _ -> v == "sp0"
  EIx _ _ i _ _ _ _ -> usesSp0 i
  EPIx v _ i _ _ -> v == "sp0" || usesSp0 i
  EUnk _ _ -> False
  ELoad _ a -> usesSp0 a
  ECast _ a -> usesSp0 a
  EBin _ a b -> usesSp0 a || usesSp0 b
  EUn _ a -> usesSp0 a
  ESel c a b -> usesSp0 c || usesSp0 a || usesSp0 b

-- (the outer parentheses, where they enclose the whole)
strip :: String -> String
strip t = case t of
  '(' : rest | not (null rest), last rest == ')', encloses (init rest) -> init rest
  _ -> t
  where
    encloses = go (0 :: Int)
    go d s = case s of
      [] -> d == 0
      c : cs | c == '(' -> go (d + 1) cs
             | c == ')' -> d > 0 && go (d - 1) cs
             | otherwise -> go d cs

tyText :: CTy -> String
tyText (Ty s n) = (if s then "int" else "uint") ++ show n ++ "_t"

opText :: COp -> String
opText o = case o of
  CAdd -> "+"; CSub -> "-"; CMul -> "*"; CDiv -> "/"; CMod -> "%"; CShl -> "<<"; CShr -> ">>"
  CAnd -> "&"; COr -> "|"; CXor -> "^"; CLt -> "<"; CLe -> "<="; CGt -> ">"; CGe -> ">="
  CEq -> "=="; CNe -> "!="; CLAnd -> "&&"; CLOr -> "||"
  CMulHi _ _ -> ""
  CShv _ _ -> ""

unText :: CUop -> String
unText o = case o of { CNeg -> "-"; CInv -> "~"; CNot -> "!"; _ -> "" }
