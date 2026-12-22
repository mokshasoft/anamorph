-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: COMPILE pragmas; formal/check.sh refuses what --safe would.)
--
-- Statements and blocks of the typed IR (core/Disasm/IR/Typed.hs's Stmt,
-- core/Disasm/Decompile/CFG.hs's TTerm and BlockOf), on the expressions of
-- Anamorph.IR.Expr, whose width is a value (plan 0.16, section 3). The
-- passes proved on them are compiled by agda2hs; the GADT's statements are
-- converted at the boundary (core/Disasm/Decompile/Bridge.hs).
--
-- What differs from Typed.hs: a register write is Assign (Set is Agda's);
-- a block address is an Integer (Word64 there); a switch's terminator keeps
-- only its targets (the cases stay on the Haskell side, as no pass proved
-- here changes a terminator).
module Anamorph.IR.Stmt where

open import Haskell.Prelude hiding (Eq)

open import Anamorph.IR.Expr

-- What a call may change, as its caller sees it: the convention's
-- caller-save registers, but these; or (a helper with its own convention)
-- any machine register, but these.
data Conv : Set where
  Std : List Reg → Conv
  Own : List Reg → Conv
{-# COMPILE AGDA2HS Conv #-}

-- What an unlifted instruction may read.
data Reads : Set where
  ReadsRegs : List Reg → Reads
  ReadsAny  : Reads
{-# COMPILE AGDA2HS Reads #-}

-- The callee's register, and the caller's value for it.
record Arg : Set where
  no-eta-equality
  pattern
  constructor MkArg
  field
    argReg : Reg
    argVal : Expr
open Arg public
{-# COMPILE AGDA2HS Arg #-}

-- The callee's register, and the caller's variable it is given to.
record Res : Set where
  no-eta-equality
  constructor MkRes
  field
    resReg : Reg
    resVar : Reg
open Res public
{-# COMPILE AGDA2HS Res #-}

data Stmt : Set where
  Assign    : Reg → Expr → Stmt
  Store     : Expr → Expr → Stmt
  Ret       : Stmt
  Call      : Expr → Conv → List Arg → List Res → Stmt
  Goto      : Integer → Stmt
  IfGoto    : Expr → Integer → Stmt
  Switch    : Expr → List Integer → Stmt
  Intrinsic : String → Stmt
  Comment   : String → Stmt
  Todo      : String → Reads → Stmt
{-# COMPILE AGDA2HS Stmt #-}

data Term : Set where
  TRet    : List Arg → Term
  TFall   : Integer → Term
  TGoto   : Integer → Term
  TIf     : Expr → Integer → Integer → Term
  TSwitch : Expr → List Integer → Term
  TEnd    : Term
{-# COMPILE AGDA2HS Term #-}

record Block : Set where
  no-eta-equality
  pattern
  constructor MkBlock
  field
    bStart : Integer
    bStmts : List Stmt
    bTerm  : Term
open Block public
{-# COMPILE AGDA2HS Block #-}

-- ---------------------------------------------------------------------------
-- Names

-- The registers an expression reads, by name (Typed.hs's regsOf).
namesE : Expr → List String
namesE (RegE r)      = regName r ∷ []
namesE (MemE _ a)    = namesE a
namesE (Bin _ a b)   = namesE a ++ namesE b
namesE (Shift _ a b) = namesE a ++ namesE b
namesE (Rel _ a b)   = namesE a ++ namesE b
namesE (Logic _ a b) = namesE a ++ namesE b
namesE (Not a)       = namesE a
namesE (Un _ a)      = namesE a
namesE (ZExt _ a)    = namesE a
namesE (SExt _ a)    = namesE a
namesE (Trunc _ a)   = namesE a
namesE (Sel c a b)   = namesE c ++ namesE a ++ namesE b
namesE (Const _ _)   = []
namesE (Unk _ _)     = []
{-# COMPILE AGDA2HS namesE #-}

-- The expressions a statement holds (Typed.hs's stmtExprs).
stmtExprs : Stmt → List Expr
stmtExprs (Assign _ e)      = e ∷ []
stmtExprs (Store a e)       = a ∷ e ∷ []
stmtExprs (Call t _ args _) = t ∷ map argVal args
stmtExprs (IfGoto c _)      = c ∷ []
stmtExprs (Switch e _)      = e ∷ []
stmtExprs Ret               = []
stmtExprs (Goto _)          = []
stmtExprs (Intrinsic _)     = []
stmtExprs (Comment _)       = []
stmtExprs (Todo _ _)        = []
{-# COMPILE AGDA2HS stmtExprs #-}

-- The registers a statement reads, by name (Flow.hs's stmtNames).
stmtNames : Stmt → List String
stmtNames s = concatMap namesE (stmtExprs s)
{-# COMPILE AGDA2HS stmtNames #-}

-- The expressions of a terminator (CFG.hs's ttermExprs).
termExprs : Term → List Expr
termExprs (TRet xs)     = map argVal xs
termExprs (TIf c _ _)   = c ∷ []
termExprs (TSwitch e _) = e ∷ []
termExprs (TFall _)     = []
termExprs (TGoto _)     = []
termExprs TEnd          = []
{-# COMPILE AGDA2HS termExprs #-}

-- The registers a terminator reads (Flow.hs's termRegs).
termNames : Term → List String
termNames t = concatMap namesE (termExprs t)
{-# COMPILE AGDA2HS termNames #-}

-- Where a terminator may go (CFG.hs's succsOf).
succsOf : Term → List Integer
succsOf (TFall n)      = n ∷ []
succsOf (TGoto g)      = g ∷ []
succsOf (TIf _ g n)    = g ∷ n ∷ []
succsOf (TSwitch _ ts) = ts
succsOf (TRet _)       = []
succsOf TEnd           = []
{-# COMPILE AGDA2HS succsOf #-}
