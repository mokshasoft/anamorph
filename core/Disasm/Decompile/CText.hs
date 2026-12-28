-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | The text of the formal printer's C expressions (formal/Anamorph/C/Syntax.agda,
-- printed by Anamorph.C.PrintE): every operation in parentheses, each
-- literal with the suffix that gives it the type the syntax says. This is
-- the part of the printing no proof covers (formal/TRUSTED.md).
module Disasm.Decompile.CText
  ( ceText
  , tyText
  ) where

import           Anamorph.C.Syntax
  ( CE(EBin, ECast, ELit, ELoad, ESel, EUn, EVar)
  , COp
        ( CAdd, CAnd, CDiv, CEq, CGe, CGt, CLAnd, CLe, CLOr, CLt, CMod, CMul, CNe, COr, CShl, CShr,
          CSub, CXor )
  , CTy(Ty)
  , CUop(CInv, CNeg, CNot)
  )

-- | The text of a C expression of the formal printer (Anamorph.C.Syntax),
-- where int has ib bits: every operation in parentheses, each literal with
-- the suffix that gives it its type.
ceText :: Integer -> CE -> String
ceText ib e = case e of
  ELit k t
    | k < 0 -> error "ceText: a negative literal"
    | t == Ty True ib  -> show k
    | t == Ty False ib -> show k ++ "u"
    | t == Ty True 64  -> show k ++ "LL"
    | t == Ty False 64 -> show k ++ "ULL"
    | otherwise -> error ("ceText: a literal of type " ++ show t)
  EVar v _ -> v
  ELoad t a -> "(*(" ++ tyText t ++ " *)(" ++ ceText ib a ++ "))"
  ECast t a -> "((" ++ tyText t ++ ")" ++ ceText ib a ++ ")"
  EBin o a b -> "(" ++ ceText ib a ++ " " ++ opText o ++ " " ++ ceText ib b ++ ")"
  EUn o a -> "(" ++ unText o ++ ceText ib a ++ ")"
  ESel c a b -> "(" ++ ceText ib c ++ " ? " ++ ceText ib a ++ " : " ++ ceText ib b ++ ")"

tyText :: CTy -> String
tyText (Ty s n) = (if s then "int" else "uint") ++ show n ++ "_t"

opText :: COp -> String
opText o = case o of
  CAdd -> "+"; CSub -> "-"; CMul -> "*"; CDiv -> "/"; CMod -> "%"; CShl -> "<<"; CShr -> ">>"
  CAnd -> "&"; COr -> "|"; CXor -> "^"; CLt -> "<"; CLe -> "<="; CGt -> ">"; CGe -> ">="
  CEq -> "=="; CNe -> "!="; CLAnd -> "&&"; CLOr -> "||"

unText :: CUop -> String
unText o = case o of { CNeg -> "-"; CInv -> "~"; CNot -> "!" }
