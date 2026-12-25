-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- framePass's step 3a (plan 0.16, "How step 3 is built"; core/Disasm/
-- Decompile/Frame.hs): a frame whose address never escapes has its slots
-- as variables. Frame.hs chooses the regions, each a variable (its offset
-- from sp0, its width, its name); this checks them, so they are not
-- trusted, and rewrites: a load inside a region is the variable's bits, a
-- store inside one merges into them. The check: sp0 is read only as the
-- address sp0 + c of a load or a store (the frame never escapes); every
-- such access is inside one region or apart from all; the regions are
-- apart, of a width of bytes, their names new and one each; and each
-- region is at or above the depth of every call (a callee's frame and its
-- return address are below it). Where the check fails the function is
-- left as it was.
module Anamorph.Flow.Frame.Slots where

open import Haskell.Prelude hiding (Eq)
open import Haskell.Data.Maybe using (isJust)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.EvalI using (bitsI; mod2I; signedI)
open import Anamorph.Prim using (divI; pow2; addI; subI; mulI; leI; ltI; eqI)
open import Anamorph.Flow.Live
open import Anamorph.Flow.Prop using (regsOf; mapStmtE; mapTerm)
open import Anamorph.Flow.Sep using (keepOf)
open import Anamorph.Flow.Cases using (typedE)
open import Anamorph.Flow.Frame.Sp using (SpCfg; scSp; slotOff; sp0Name; mapE; regsIn)

-- A region of the frame that is a variable: sp0 + rgOff, rgW wide.
record Region : Set where
  no-eta-equality
  constructor MkRegion
  field
    rgOff  : Integer
    rgW    : W
    rgName : String
open Region public
{-# COMPILE AGDA2HS Region #-}

rgVar : Region → Reg
rgVar g = MkReg (rgName g) (rgW g)
{-# COMPILE AGDA2HS rgVar #-}

-- A width's bytes (none for a flag, which no slot is).
bytesOf : W → Integer
bytesOf W1 = 0
bytesOf w  = divI (bitsI w) 8
{-# COMPILE AGDA2HS bytesOf #-}

rgEnd : Region → Integer
rgEnd g = addI (rgOff g) (bytesOf (rgW g))
{-# COMPILE AGDA2HS rgEnd #-}

-- c .. c + n inside the region; apart from it.
inside : Integer → Integer → Region → Bool
inside c n g = leI (rgOff g) c && leI (addI c n) (rgEnd g)
{-# COMPILE AGDA2HS inside #-}

apart : Integer → Integer → Region → Bool
apart c n g = leI (addI c n) (rgOff g) || leI (rgEnd g) c
{-# COMPILE AGDA2HS apart #-}

-- The region an access is inside.
regionAt : List Region → Integer → Integer → Maybe Region
regionAt []       _ _ = Nothing
regionAt (g ∷ gs) c n = if inside c n g then Just g else regionAt gs c n
{-# COMPILE AGDA2HS regionAt #-}

-- ---------------------------------------------------------------------------
-- The rewrite

shiftBy : Integer → Expr → Expr
shiftBy sh x = if eqI sh 0 then x else Shift Shr x (Const W8 sh)
{-# COMPILE AGDA2HS shiftBy #-}

fitTo : W → W → Expr → Expr
fitTo w v x = if eqW w v then x else Trunc w x
{-# COMPILE AGDA2HS fitTo #-}

-- A load of w bits at sp0 + c, inside g: g's bits there.
loadOf : Region → W → Integer → Expr
loadOf g w c = fitTo w (rgW g) (shiftBy (mulI (subI c (rgOff g)) 8) (RegE (rgVar g)))
{-# COMPILE AGDA2HS loadOf #-}

loadAt : SpCfg → List Region → W → Expr → Maybe Expr
loadAt sc gs w a =
  maybe Nothing (λ c → maybe Nothing (λ g → Just (loadOf g w c)) (regionAt gs c (bytesOf w))) (slotOff sc a)
{-# COMPILE AGDA2HS loadAt #-}

loadNode : SpCfg → List Region → Expr → Expr
loadNode sc gs (MemE w a)    = maybe (MemE w a) id (loadAt sc gs w a)
loadNode _ _ (Const w k)     = Const w k
loadNode _ _ (RegE r)        = RegE r
loadNode _ _ (Bin o a b)     = Bin o a b
loadNode _ _ (Shift o a b)   = Shift o a b
loadNode _ _ (Rel o a b)     = Rel o a b
loadNode _ _ (Logic o a b)   = Logic o a b
loadNode _ _ (Not a)         = Not a
loadNode _ _ (Un o a)        = Un o a
loadNode _ _ (ZExt w a)      = ZExt w a
loadNode _ _ (SExt w a)      = SExt w a
loadNode _ _ (Trunc w a)     = Trunc w a
loadNode _ _ (Sel c a b)     = Sel c a b
loadNode _ _ (Unk w t)       = Unk w t
{-# COMPILE AGDA2HS loadNode #-}

loads : SpCfg → List Region → Expr → Expr
loads sc gs e = mapE (loadNode sc gs) e
{-# COMPILE AGDA2HS loads #-}

shiftUp : Integer → Expr → Expr
shiftUp sh x = if eqI sh 0 then x else Shift Shl x (Const W8 sh)
{-# COMPILE AGDA2HS shiftUp #-}

-- The region's bits with e's bits at bit sh in place of its (the mask as
-- Sep's, a whole's bits but a part's: Anamorph.Flow.Sep.keepOf).
merged : Region → Integer → Expr → Expr
merged g sh e =
  if eqW (widthOf e) (rgW g) then e
  else Bin Or (Bin And (RegE (rgVar g))
                       (Const (rgW g) (keepOf (subI (pow2 (bitsI (rgW g))) 1) ((sh , MkReg "" (widthOf e)) ∷ []))))
              (shiftUp sh (ZExt (rgW g) e))
{-# COMPILE AGDA2HS merged #-}

storeOf : Region → Integer → Expr → Stmt
storeOf g c e = Assign (rgVar g) (merged g (mulI (subI c (rgOff g)) 8) e)
{-# COMPILE AGDA2HS storeOf #-}

storeAtR : SpCfg → List Region → Expr → Expr → Maybe Stmt
storeAtR sc gs a e =
  maybe Nothing (λ c → maybe Nothing (λ g → Just (storeOf g c e)) (regionAt gs c (bytesOf (widthOf e)))) (slotOff sc a)
{-# COMPILE AGDA2HS storeAtR #-}

slotStmt : SpCfg → List Region → Stmt → Stmt
slotStmt sc gs (Store a e)       = maybe (Store (loads sc gs a) (loads sc gs e)) id (storeAtR sc gs a (loads sc gs e))
slotStmt sc gs (Assign r e)      = Assign r (loads sc gs e)
slotStmt sc gs (Call t c xs rs)  = mapStmtE (loads sc gs) (Call t c xs rs)
slotStmt sc gs (IfGoto c g)      = IfGoto (loads sc gs c) g
slotStmt sc gs (Switch e ts)     = Switch (loads sc gs e) ts
slotStmt _ _ Ret                 = Ret
slotStmt _ _ (Goto g)            = Goto g
slotStmt _ _ (Intrinsic t)       = Intrinsic t
slotStmt _ _ (Comment t)         = Comment t
slotStmt _ _ (Todo t rd)         = Todo t rd
{-# COMPILE AGDA2HS slotStmt #-}

slotBlock : SpCfg → List Region → Block → Block
slotBlock sc gs b = MkBlock (bStart b) (map (slotStmt sc gs) (bStmts b)) (mapTerm (loads sc gs) (bTerm b))
{-# COMPILE AGDA2HS slotBlock #-}

-- ---------------------------------------------------------------------------
-- The check

isSp0N : Reg → Bool
isSp0N r = regName r == sp0Name
{-# COMPILE AGDA2HS isSp0N #-}

-- A register the code names: neither sp0 nor a region's variable.
codeReg : List Region → Reg → Bool
codeReg gs r = not (isSp0N r) && all (λ g → not (regName r == rgName g)) gs
{-# COMPILE AGDA2HS codeReg #-}

-- An access of n bytes at sp0 + c is fine: inside one region, or apart
-- from all.
accessOk : List Region → Integer → Integer → Bool
accessOk gs c n = ltI 0 n && (isJust (regionAt gs c n) || all (apart c n) gs)
{-# COMPILE AGDA2HS accessOk #-}

-- Every load in the frame fine, and sp0 read nowhere else.
exprOkS : SpCfg → List Region → Expr → Bool
exprOkS sc gs (MemE w a)    = maybe (exprOkS sc gs a) (λ c → typedE a && accessOk gs c (bytesOf w)) (slotOff sc a)
exprOkS _ gs (RegE r)       = codeReg gs r
exprOkS _ _ (Const _ _)     = True
exprOkS sc gs (Bin _ a b)   = exprOkS sc gs a && exprOkS sc gs b
exprOkS sc gs (Shift _ a b) = exprOkS sc gs a && exprOkS sc gs b
exprOkS sc gs (Rel _ a b)   = exprOkS sc gs a && exprOkS sc gs b
exprOkS sc gs (Logic _ a b) = exprOkS sc gs a && exprOkS sc gs b
exprOkS sc gs (Not a)       = exprOkS sc gs a
exprOkS sc gs (Un _ a)      = exprOkS sc gs a
exprOkS sc gs (ZExt _ a)    = exprOkS sc gs a
exprOkS sc gs (SExt _ a)    = exprOkS sc gs a
exprOkS sc gs (Trunc _ a)   = exprOkS sc gs a
exprOkS sc gs (Sel c a b)   = exprOkS sc gs c && exprOkS sc gs a && exprOkS sc gs b
exprOkS _ _ (Unk _ _)       = True
{-# COMPILE AGDA2HS exprOkS #-}

-- A store's address: in the frame and fine, or sp0 nowhere in it.
addrOkS : SpCfg → List Region → Expr → Expr → Bool
addrOkS sc gs a e = maybe (exprOkS sc gs a) (λ c → typedE a && accessOk gs c (bytesOf (widthOf e))) (slotOff sc a)
{-# COMPILE AGDA2HS addrOkS #-}

-- Each region at or above a call's depth.
depthAt : List Region → Expr → Bool
depthAt gs (Const w k)   = all (λ g → leI (signedI (bitsI w) k) (rgOff g)) gs
depthAt _ (RegE _)       = False
depthAt _ (MemE _ _)     = False
depthAt _ (Bin _ _ _)    = False
depthAt _ (Shift _ _ _)  = False
depthAt _ (Rel _ _ _)    = False
depthAt _ (Logic _ _ _)  = False
depthAt _ (Not _)        = False
depthAt _ (Un _ _)       = False
depthAt _ (ZExt _ _)     = False
depthAt _ (SExt _ _)     = False
depthAt _ (Trunc _ _)    = False
depthAt _ (Sel _ _ _)    = False
depthAt _ (Unk _ _)      = False
{-# COMPILE AGDA2HS depthAt #-}

depthOk : List Region → Arg → Bool
depthOk gs x = if regName (argReg x) == "@sp" then depthAt gs (argVal x) else True
{-# COMPILE AGDA2HS depthOk #-}

-- A call's argument: its value fine (the depth one a constant above every
-- region); its register, and each result's two, the code's.
argOkS : SpCfg → List Region → Arg → Bool
argOkS sc gs x = depthOk gs x && (regName (argReg x) == "@sp" || exprOkS sc gs (argVal x))
{-# COMPILE AGDA2HS argOkS #-}

argCode : List Region → Arg → Bool
argCode gs x = codeReg gs (argReg x)
{-# COMPILE AGDA2HS argCode #-}

resCode : List Region → Res → Bool
resCode gs r = codeReg gs (resVar r) && codeReg gs (resReg r)
{-# COMPILE AGDA2HS resCode #-}

stmtOkS : SpCfg → List Region → Stmt → Bool
stmtOkS sc gs (Store a e)       = addrOkS sc gs a e && typedE e && exprOkS sc gs e
stmtOkS sc gs (Assign r e)      = codeReg gs r && exprOkS sc gs e
stmtOkS sc gs (Call t _ xs rs)  =
  exprOkS sc gs t && all (argOkS sc gs) xs && all (argCode gs) xs && all (resCode gs) rs
stmtOkS sc gs (IfGoto c _)      = exprOkS sc gs c
stmtOkS sc gs (Switch e _)      = exprOkS sc gs e
stmtOkS _ _ Ret                 = True
stmtOkS _ _ (Goto _)            = True
stmtOkS _ _ (Intrinsic _)       = True
stmtOkS _ _ (Comment _)         = True
stmtOkS _ _ (Todo _ _)          = False
{-# COMPILE AGDA2HS stmtOkS #-}

blockOkS : SpCfg → List Region → Block → Bool
blockOkS sc gs b = all (stmtOkS sc gs) (bStmts b) && all (exprOkS sc gs) (termExprs (bTerm b))
{-# COMPILE AGDA2HS blockOkS #-}

-- The regions apart, each of a width of bytes, their names one each and
-- none the code's.
regionsApart : List Region → Bool
regionsApart []       = True
regionsApart (g ∷ gs) = all (λ h → apart (rgOff h) (bytesOf (rgW h)) g && not (rgName h == rgName g)) gs && regionsApart gs
{-# COMPILE AGDA2HS regionsApart #-}

regionsOk : List Block → List Region → Bool
regionsOk bs gs =
  regionsApart gs && all (λ g → ltI 0 (bytesOf (rgW g)) && not (rgName g == sp0Name) && not (elem (rgName g) (map regName (concatMap regsIn bs)))) gs
{-# COMPILE AGDA2HS regionsOk #-}

slotsOk : SpCfg → List Region → List Block → Bool
slotsOk sc gs bs = regionsOk bs gs && all (blockOkS sc gs) bs
{-# COMPILE AGDA2HS slotsOk #-}

-- The step: checked, or the blocks as they were.
slotsRewrite : SpCfg → List Region → List Block → Maybe (List Block)
slotsRewrite sc gs bs = if slotsOk sc gs bs then Just (map (slotBlock sc gs) bs) else Nothing
{-# COMPILE AGDA2HS slotsRewrite #-}
