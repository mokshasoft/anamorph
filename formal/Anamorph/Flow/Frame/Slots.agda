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
open import Anamorph.Flow.Frame.Sp using (SpCfg; scSp; slotOff; sp0Name; sp0Of; constOf; mapE; regsIn)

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

-- The slots a call's callee reads, by its target, convention and depth:
-- each at sp0 plus an offset of the caller's, and the argument register
-- it is given as (step 3c; Frame.hs's, Link checks them against the
-- callee's reads).
StkOf : Set
StkOf = Expr → Conv → Integer → List (Integer × Reg)
{-# COMPILE AGDA2HS StkOf #-}

-- Frame.hs's three lists (step 3c): a call's slot arguments; the slots a
-- call's callee leaves results in, at the caller's offsets, and the
-- result register each is (a hand written helper's, the C28x's); the
-- slots this function leaves results in, each a return's value.
record FrameIO : Set where
  no-eta-equality
  constructor MkFrameIO
  field
    fiStk    : StkOf
    fiGot    : StkOf
    fiLeaves : List (Integer × Reg)
open FrameIO public
{-# COMPILE AGDA2HS FrameIO #-}

-- A call's depth: its `@sp` argument's constant.
depthOf : List Arg → Maybe Integer
depthOf []       = Nothing
depthOf (x ∷ xs) =
  if regName (argReg x) == "@sp"
  then maybe Nothing (λ wk → Just (signedI (bitsI (fst wk)) (snd wk))) (constOf (argVal x))
  else depthOf xs
{-# COMPILE AGDA2HS depthOf #-}

spPlus : SpCfg → Integer → Expr
spPlus sc m = Bin Add (RegE (sp0Of sc)) (Const (regW (scSp sc)) (mod2I (bitsI (regW (scSp sc))) m))
{-# COMPILE AGDA2HS spPlus #-}

-- The slot arguments of a call, as loads of the input.
stkArgs : SpCfg → FrameIO → Expr → Conv → List Arg → List Arg
stkArgs sc so t c xs =
  maybe [] (λ k → map (λ cr → MkArg (snd cr) (MemE (regW (snd cr)) (spPlus sc (fst cr)))) (fiStk so t c k)) (depthOf xs)
{-# COMPILE AGDA2HS stkArgs #-}

slotArg : SpCfg → List Region → Arg → Arg
slotArg sc gs a = MkArg (argReg a) (loads sc gs (argVal a))
{-# COMPILE AGDA2HS slotArg #-}

pick : Bool → Region → Maybe Region → Maybe Region
pick True  g _ = Just g
pick False _ r = r
{-# COMPILE AGDA2HS pick #-}

-- The region that is exactly c's n bytes.
regionIs : List Region → Integer → W → Maybe Region
regionIs []       _ _ = Nothing
regionIs (g ∷ gs) c w = pick (eqI (rgOff g) c && eqW (rgW g) w) g (regionIs gs c w)
{-# COMPILE AGDA2HS regionIs #-}

gotOne : List Region → Integer × Reg → List Res
gotOne gs cr = maybe [] (λ g → MkRes (snd cr) (rgVar g) ∷ []) (regionIs gs (fst cr) (regW (snd cr)))
{-# COMPILE AGDA2HS gotOne #-}

-- A call's results left in the caller's slots: each set to the slot's
-- variable.
gotAll : List Region → List (Integer × Reg) → List Res
gotAll _  []         = []
gotAll gs (cr ∷ crs) = gotOne gs cr ++ gotAll gs crs
{-# COMPILE AGDA2HS gotAll #-}

gotRes : List Region → FrameIO → Expr → Conv → List Arg → List Res
gotRes gs so t c xs = maybe [] (λ k → gotAll gs (fiGot so t c k)) (depthOf xs)
{-# COMPILE AGDA2HS gotRes #-}

gotOk : List Region → FrameIO → Expr → Conv → List Arg → Bool
gotOk gs so t c xs = maybe True (λ k → all (λ cr → isJust (regionIs gs (fst cr) (regW (snd cr)))) (fiGot so t c k)) (depthOf xs)
{-# COMPILE AGDA2HS gotOk #-}

-- A return's values: also the slots this function leaves results in.
leafArgs : SpCfg → List (Integer × Reg) → List Arg
leafArgs sc ls = map (λ l → MkArg (snd l) (MemE (regW (snd l)) (spPlus sc (fst l)))) ls
{-# COMPILE AGDA2HS leafArgs #-}

leafT : SpCfg → List (Integer × Reg) → Term → Term
leafT sc ls (TRet xs)     = TRet (xs ++ leafArgs sc ls)
leafT _  _  (TFall a)     = TFall a
leafT _  _  (TGoto a)     = TGoto a
leafT _  _  (TIf c a b)   = TIf c a b
leafT _  _  (TSwitch e k) = TSwitch e k
leafT _  _  TEnd          = TEnd
{-# COMPILE AGDA2HS leafT #-}

slotStmt : SpCfg → List Region → FrameIO → Stmt → Stmt
slotStmt sc gs _ (Store a e)       = maybe (Store (loads sc gs a) (loads sc gs e)) id (storeAtR sc gs a (loads sc gs e))
slotStmt sc gs _ (Assign r e)      = Assign r (loads sc gs e)
slotStmt sc gs so (Call t c xs rs)  = Call (loads sc gs t) c (map (slotArg sc gs) (xs ++ stkArgs sc so t c xs)) (rs ++ gotRes gs so t c xs)
slotStmt sc gs _ (IfGoto c g)      = IfGoto (loads sc gs c) g
slotStmt sc gs _ (Switch e ts)     = Switch (loads sc gs e) ts
slotStmt _ _ _ Ret                  = Ret
slotStmt _ _ _ (Goto g)             = Goto g
slotStmt _ _ _ (Intrinsic t)        = Intrinsic t
slotStmt _ _ _ (Comment t)          = Comment t
slotStmt _ _ _ (Todo t rd)          = Todo t rd
{-# COMPILE AGDA2HS slotStmt #-}

slotBlock : SpCfg → List Region → FrameIO → Block → Block
slotBlock sc gs so b = MkBlock (bStart b) (map (slotStmt sc gs so) (bStmts b)) (mapTerm (loads sc gs) (leafT sc (fiLeaves so) (bTerm b)))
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

-- A slot argument's address is sp0 plus its offset (for Link).
stkAt : SpCfg → Integer → Bool
stkAt sc m = maybe False (λ c → eqI c m) (slotOff sc (spPlus sc m))
{-# COMPILE AGDA2HS stkAt #-}

stkOk : SpCfg → FrameIO → Expr → Conv → List Arg → Bool
stkOk sc so t c xs = maybe True (λ k → all (λ cr → stkAt sc (fst cr)) (fiStk so t c k)) (depthOf xs)
{-# COMPILE AGDA2HS stkOk #-}

stmtOkS : SpCfg → List Region → FrameIO → Stmt → Bool
stmtOkS sc gs _ (Store a e)       = addrOkS sc gs a e && typedE e && exprOkS sc gs e
stmtOkS sc gs _ (Assign r e)      = codeReg gs r && exprOkS sc gs e
stmtOkS sc gs so (Call t c xs rs)  =
  exprOkS sc gs t && all (argOkS sc gs) (xs ++ stkArgs sc so t c xs) && all (argCode gs) (xs ++ stkArgs sc so t c xs)
  && all (resCode gs) rs && stkOk sc so t c xs && gotOk gs so t c xs
stmtOkS sc gs _ (IfGoto c _)      = exprOkS sc gs c
stmtOkS sc gs _ (Switch e _)      = exprOkS sc gs e
stmtOkS _ _ _ Ret                  = True
stmtOkS _ _ _ (Goto _)             = True
stmtOkS _ _ _ (Intrinsic _)        = True
stmtOkS _ _ _ (Comment _)          = True
stmtOkS _ _ _ (Todo _ _)           = False
{-# COMPILE AGDA2HS stmtOkS #-}

blockOkS : SpCfg → List Region → FrameIO → Block → Bool
blockOkS sc gs so b = all (stmtOkS sc gs so) (bStmts b) && all (exprOkS sc gs) (termExprs (leafT sc (fiLeaves so) (bTerm b)))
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

slotsOk : SpCfg → List Region → FrameIO → List Block → Bool
slotsOk sc gs so bs = regionsOk bs gs && all (blockOkS sc gs so) bs
{-# COMPILE AGDA2HS slotsOk #-}

-- The step: checked, or the blocks as they were.
slotsRewrite : SpCfg → List Region → FrameIO → List Block → Maybe (List Block)
slotsRewrite sc gs so bs = if slotsOk sc gs so bs then Just (map (slotBlock sc gs so) bs) else Nothing
{-# COMPILE AGDA2HS slotsRewrite #-}
