-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- A register model's views (plan 0.16, item 6): its registers with named
-- parts, each row a whole and its parts from the low bits up. What
-- overlaps what, what a write wholly overwrites and what parts exactly
-- make a register up are computed from the rows here, extracted, so
-- that the configuration the passes run with is the one the register
-- file of Model/RegFile.agda is built from (IR.hs's views, rmOverlaps,
-- rmParts, rmSplit).
module Anamorph.Flow.Model where

open import Haskell.Prelude hiding (Eq)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Prop using (regsOf; flagReg; wasReg; retReg)
open import Anamorph.IR.EvalI using (bitsI)
open import Anamorph.Prim using (addI; eqI; leI)
open import Haskell.Data.Maybe using (isJust)

Rows : Set
Rows = List (String × List String)
{-# COMPILE AGDA2HS Rows #-}

-- What overlaps a name, and its parts, by the row it is in.
viewOf : Rows → String → Maybe (List String × List String)
viewOf []              _ = Nothing
viewOf ((w , ps) ∷ rs) r =
  if r == w then Just (w ∷ ps , ps) else (if elem r ps then Just (r ∷ w ∷ [] , []) else viewOf rs r)
{-# COMPILE AGDA2HS viewOf #-}

-- The names sharing any bits with r (r included).
-- every name of the rows: each row's and its parts'
rowNames : Rows → List String
rowNames []              = []
rowNames ((w , ps) ∷ rs) = w ∷ ps ++ rowNames rs
{-# COMPILE AGDA2HS rowNames #-}

overlapsOf : Rows → String → List String
overlapsOf rs n = maybe (n ∷ []) fst (viewOf rs n)
{-# COMPILE AGDA2HS overlapsOf #-}

viewParts : Rows → String → List String
viewParts rs n = maybe [] snd (viewOf rs n)
{-# COMPILE AGDA2HS viewParts #-}

-- The names wholly overwritten by writing r (r included).
partsOf : Rows → String → List String
partsOf rs r = r ∷ viewParts rs r
{-# COMPILE AGDA2HS partsOf #-}

-- A register's width, by the machine's registers.
widthAt : (String → Maybe Reg) → String → Integer
widthAt regAt n = maybe 0 (λ q → bitsI (regW q)) (regAt n)
{-# COMPILE AGDA2HS widthAt #-}

sumWidths : (String → Maybe Reg) → List String → Integer
sumWidths _     []       = 0
sumWidths regAt (p ∷ ps) = addI (widthAt regAt p) (sumWidths regAt ps)
{-# COMPILE AGDA2HS sumWidths #-}

splitBy : (String → Maybe Reg) → String → List String → List String
splitBy _     _ []         = []
splitBy regAt r (p ∷ ps) = if eqI (sumWidths regAt (p ∷ ps)) (widthAt regAt r) then p ∷ ps else []
{-# COMPILE AGDA2HS splitBy #-}

-- The parts that exactly make up r, from the low bits up; none when r has
-- none, or has bits no part names.
splitOf : Rows → (String → Maybe Reg) → String → List String
splitOf rs regAt r = splitBy regAt r (viewParts rs r)
{-# COMPILE AGDA2HS splitOf #-}

-- ---------------------------------------------------------------------------
-- The rows well formed (Model/RegFile.agda's laws hold of a model whose
-- rows pass): no name twice in all the rows, each whole and each part a
-- machine register (each part named as itself), a row's parts no wider
-- together than its whole, and a whole no parts exactly make up with
-- just the one part (its low bits).

namesOf : Rows → List String
namesOf []              = []
namesOf ((w , ps) ∷ rs) = w ∷ (ps ++ namesOf rs)
{-# COMPILE AGDA2HS namesOf #-}

distinct : List String → Bool
distinct []       = True
distinct (x ∷ xs) = not (elem x xs) && distinct xs
{-# COMPILE AGDA2HS distinct #-}

namedAt : (String → Maybe Reg) → String → Bool
namedAt regAt q = maybe False (λ r → regName r == q) (regAt q)
{-# COMPILE AGDA2HS namedAt #-}

single : List String → Bool
single []           = False
single (_ ∷ [])     = True
single (_ ∷ _ ∷ _)  = False
{-# COMPILE AGDA2HS single #-}

rowOk : (String → Maybe Reg) → String × List String → Bool
rowOk regAt (w , ps) =
  isJust (regAt w) && (all (namedAt regAt) ps && (leI (sumWidths regAt ps) (widthAt regAt w)
                                                 && (not (null (splitBy regAt w ps)) || single ps)))
{-# COMPILE AGDA2HS rowOk #-}

rowsOk : (String → Maybe Reg) → Rows → Bool
rowsOk regAt rs = distinct (namesOf rs) && all (rowOk regAt) rs
{-# COMPILE AGDA2HS rowsOk #-}

-- ---------------------------------------------------------------------------
-- One width per name (plan 0.16, item 6, step 4). A function's register
-- file gives each of its names one width: the machine's for a machine
-- register, else the one its code uses it at, in every version of the
-- function the passes make. Checked as the passes run: every register the
-- code reads or writes, at one width per name, a machine register's the
-- model's.

regsOfS : Stmt → List Reg
regsOfS (Assign r e)       = r ∷ regsOf e
regsOfS (Call t _ args rs) = regsOf t ++ concatMap (λ a → argReg a ∷ regsOf (argVal a)) args
                                     ++ concatMap (λ x → resVar x ∷ resReg x ∷ []) rs
regsOfS s                  = concatMap regsOf (stmtExprs s)
{-# COMPILE AGDA2HS regsOfS #-}

regsOfT : Term → List Reg
regsOfT (TRet xs) = concatMap (λ a → argReg a ∷ regsOf (argVal a)) xs
regsOfT t         = concatMap regsOf (termExprs t)
{-# COMPILE AGDA2HS regsOfT #-}

regsOfB : Block → List Reg
regsOfB b = concatMap regsOfS (bStmts b) ++ regsOfT (bTerm b)
{-# COMPILE AGDA2HS regsOfB #-}

-- The width a table gives a name: its first entry's.
widthIn : List Reg → String → Maybe W
widthIn []       _ = Nothing
widthIn (r ∷ rs) n = if regName r == n then Just (regW r) else widthIn rs n
{-# COMPILE AGDA2HS widthIn #-}

-- A register into the table: a name new to it, or at the width it has.
addAt : List Reg → Reg → Maybe W → Maybe (List Reg)
addAt t r Nothing  = Just (r ∷ t)
addAt t r (Just w) = if eqW w (regW r) then Just t else Nothing
{-# COMPILE AGDA2HS addAt #-}

addW : Maybe (List Reg) → Reg → Maybe (List Reg)
addW Nothing  _ = Nothing
addW (Just t) r = addAt t r (widthIn t (regName r))
{-# COMPILE AGDA2HS addW #-}

tableFrom : Maybe (List Reg) → List Reg → Maybe (List Reg)
tableFrom m []       = m
tableFrom m (r ∷ rs) = tableFrom (addW m r) rs
{-# COMPILE AGDA2HS tableFrom #-}

-- The table of the registers' widths, where each name has one.
widthTable : List Reg → Maybe (List Reg)
widthTable rs = tableFrom (Just []) rs
{-# COMPILE AGDA2HS widthTable #-}

-- A machine register at the model's width.
machAt : (String → Maybe Reg) → Reg → Bool
machAt regAt r = maybe True (λ m → eqW (regW m) (regW r)) (regAt (regName r))
{-# COMPILE AGDA2HS machAt #-}

-- The names propagation makes of a register (its flag's copy, the copy's
-- saved value, the value after a call), at its width.
derivedOf : Reg → List Reg
derivedOf r = flagReg r ∷ wasReg r ∷ retReg r ∷ []
{-# COMPILE AGDA2HS derivedOf #-}

-- The registers of every version of a function.
allRegs : List (List Block) → List Reg
allRegs vs = concatMap (concatMap regsOfB) vs
{-# COMPILE AGDA2HS allRegs #-}

-- What the function's file gives a width: its code's registers, and the
-- names propagation may make of them and of the machine's registers.
entriesOf : List Reg → List (List Block) → List Reg
entriesOf machs vs = allRegs vs ++ concatMap derivedOf (allRegs vs ++ machs)
{-# COMPILE AGDA2HS entriesOf #-}

-- A function's versions: one width per name over all, the machine's
-- registers the model's.
widthsOne : (String → Maybe Reg) → List Reg → List (List Block) → Bool
widthsOne regAt machs vs = isJust (widthTable (entriesOf machs vs)) && all (machAt regAt) (entriesOf machs vs)
{-# COMPILE AGDA2HS widthsOne #-}

-- The function's table: the check's (none where it fails).
tableOf : List Reg → List (List Block) → List Reg
tableOf machs vs = maybe [] (λ t → t) (widthTable (entriesOf machs vs))
{-# COMPILE AGDA2HS tableOf #-}

-- A name's width in the function's file: a machine register's, else the
-- table's.
nameWidth : (String → Maybe Reg) → List Reg → String → Maybe W
nameWidth regAt t n = maybe (widthIn t n) (λ q → Just (regW q)) (regAt n)
{-# COMPILE AGDA2HS nameWidth #-}

eqMW : Maybe W → Maybe W → Bool
eqMW Nothing  Nothing  = True
eqMW (Just u) (Just v) = eqW u v
eqMW _        _        = False
{-# COMPILE AGDA2HS eqMW #-}

-- A name given in place of another (webs' variables): at its width.
basesOk : (String → Maybe Reg) → List Reg → List (List Block) → List (String × String) → Bool
basesOk regAt machs vs bases =
  all (λ p → eqMW (nameWidth regAt (tableOf machs vs) (fst p)) (nameWidth regAt (tableOf machs vs) (snd p))) bases
{-# COMPILE AGDA2HS basesOk #-}

-- The name a definition gets, where it is one so given; else its own.
guardDef : List (String × String) → (Integer → Integer → String → String) → Integer → Integer → String → String
guardDef bases f a i v = if any (λ p → fst p == f a i v && snd p == v) bases then f a i v else v
{-# COMPILE AGDA2HS guardDef #-}


-- ---------------------------------------------------------------------------
-- What a call may change (IR.hs's callClobbers)

-- A name whose bits meet one of ks: a write of it may reach them.
meets : Rows → List String → String → Bool
meets _  []       _ = False
meets rs (k ∷ ks) n = elem k (overlapsOf rs n) || meets rs ks n
{-# COMPILE AGDA2HS meets #-}

keepOne : Bool → String → List String → List String
keepOne True  x r = x ∷ r
keepOne False _ r = r
{-# COMPILE AGDA2HS keepOne #-}

-- The names of ns not among ks.
without : List String → List String → List String
without _  []       = []
without ks (n ∷ ns) = keepOne (not (elem n ks)) n (without ks ns)
{-# COMPILE AGDA2HS without #-}

-- The names of ns whose bits meet none of kept.
apart : Rows → List String → List String → List String
apart _  _    []       = []
apart rs kept (n ∷ ns) = keepOne (not (meets rs kept n)) n (apart rs kept ns)
{-# COMPILE AGDA2HS apart #-}

-- The caller-save registers (save), or with a convention of its own every
-- machine register (regs) whose bits meet none of kept (the stack
-- pointer and sp0: a call returns with them as they were); but those the
-- call keeps (ks).
clobbersOf : Rows → List String → List String → List String → Bool → List String → List String
clobbersOf _  _    save _    False ks = without ks save
clobbersOf rs kept _    regs True  ks = without ks (apart rs kept regs)
{-# COMPILE AGDA2HS clobbersOf #-}

convOwn : Conv → Bool
convOwn (Std _) = False
convOwn (Own _) = True
{-# COMPILE AGDA2HS convOwn #-}

convKeeps : Conv → List String
convKeeps (Std ks) = map regName ks
convKeeps (Own ks) = map regName ks
{-# COMPILE AGDA2HS convKeeps #-}

-- The model's law: no caller-save register meets kept (test/Regs.hs).
keptOk : Rows → List String → List String → Bool
keptOk _  _    []       = True
keptOk rs kept (n ∷ ns) = not (meets rs kept n) && keptOk rs kept ns
{-# COMPILE AGDA2HS keptOk #-}
