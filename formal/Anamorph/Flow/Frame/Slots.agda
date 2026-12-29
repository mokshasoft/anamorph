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
-- apart, of a width of cells, their names new and one each; and each
-- region is at or above the depth of every call (a callee's frame and its
-- return address are below it). Where the check fails the function is
-- left as it was. Offsets and sizes are in the memory's cells, of u bits
-- (the ISA's address unit: 8, but 16 on the word-addressed C28x).
open import Haskell.Prelude hiding (Eq)

module Anamorph.Flow.Frame.Slots (u : Integer) (down : Bool) where

-- (agda2hs gives every function the module's parameters, the cell's bits
-- and whether the stack grows down; a clause that does not read them is no
-- mistake of the code)
{-# FOREIGN AGDA2HS
{-# OPTIONS_GHC -Wno-unused-matches #-}
#-}

open import Haskell.Data.Maybe using (isJust)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.EvalI using (bitsI; mod2I; signedI)
open import Anamorph.Prim using (divI; modI; pow2; addI; subI; mulI; leI; ltI; eqI)
open import Anamorph.Flow.Live
open import Anamorph.Flow.Prop using (regsOf; mapStmtE; mapTerm)
open import Anamorph.Flow.Sep using (keepOf)
open import Anamorph.Flow.Cases using (typedE)
open import Anamorph.Flow.Frame.Sp using (SpCfg; scShared; scSp; slotOff; sp0Name; sp0Of; constOf; mapE; regsIn)
open import Anamorph.Flow.FixCall using (nameOff; isSlot)
open import Anamorph.Prim.Names using (memberM)
-- (the types: of no cell)
open import Anamorph.Flow.Frame.Slots.Types public

-- A width's cells: none where its bits are not a whole number of cells
-- (a flag, which no slot is; a byte, where a cell is wider).
bytesOf : W → Integer
bytesOf w = if eqI (modI (bitsI w) u) 0 then divI (bitsI w) u else 0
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
loadOf g w c = fitTo w (rgW g) (shiftBy (mulI (subI c (rgOff g)) u) (RegE (rgVar g)))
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
storeOf g c e = Assign (rgVar g) (merged g (mulI (subI c (rgOff g)) u) e)
{-# COMPILE AGDA2HS storeOf #-}

storeAtR : SpCfg → List Region → Expr → Expr → Maybe Stmt
storeAtR sc gs a e =
  maybe Nothing (λ c → maybe Nothing (λ g → Just (storeOf g c e)) (regionAt gs c (bytesOf (widthOf e)))) (slotOff sc a)
{-# COMPILE AGDA2HS storeAtR #-}

-- A call's depth: its `@sp` argument's constant, of 64 bits (Frame.Sp's:
-- the callee's entry is the depth's 64-bit value from sp0, which the
-- slots' offsets are from).
depthW : W → Integer → Maybe Integer
depthW w k = if eqW w W64 then Just (signedI (bitsI w) k) else Nothing
{-# COMPILE AGDA2HS depthW #-}

depthOf : List Arg → Maybe Integer
depthOf []       = Nothing
depthOf (x ∷ xs) =
  if regName (argReg x) == "@sp"
  then maybe Nothing (λ wk → depthW (fst wk) (snd wk)) (constOf (argVal x))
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

-- A register the code reads or writes: none with a slot's name either
-- (those carry a call's slot arguments into its callee's variables: step
-- 3's link, where the two runs' registers of such names differ).
plainReg : List Region → Reg → Bool
plainReg gs r = codeReg gs r && not (isSlot (regName r))
{-# COMPILE AGDA2HS plainReg #-}

-- An access of n bytes at sp0 + c is fine: inside one region, or apart
-- from all.
accessOk : List Region → Integer → Integer → Bool
accessOk gs c n = ltI 0 n && isJust (regionAt gs c n)
{-# COMPILE AGDA2HS accessOk #-}

-- n bytes at c on the frame's own side of sp0 (below it on a stack
-- growing down): no caller's byte, none of the stale set.
ownSide : Integer → Integer → Bool
ownSide c n = if down then leI (addI c n) 0 else leI 0 c
{-# COMPILE AGDA2HS ownSide #-}

-- An access at sp0 + c: inside one region, or (plan 0.16, G3) apart from
-- all on the frame's own side, kept as memory (a frame whose address
-- escapes: its objects stay in the stack).
-- (the side an access apart from the regions may be on: its own frame;
-- or, of a frame on the shared stack, any: its callers' are on it too,
-- their regions only their saves, which no callee reaches, the stack
-- discipline's premise, Link.Top.RunC's AccAt)
sideOk : SpCfg → Integer → Integer → Bool
sideOk sc c n = scShared sc || ownSide c n
{-# COMPILE AGDA2HS sideOk #-}

memOk : SpCfg → List Region → Integer → Integer → Bool
memOk sc gs c n = accessOk gs c n || (ltI 0 n && sideOk sc c n && all (apart c n) gs)
{-# COMPILE AGDA2HS memOk #-}

-- A register an expression reads: the code's, or sp0 (a frame address
-- as a value: both runs' sp0 alike, and the stack discipline keeps what
-- is reached through it off the regions).
readReg : List Region → Reg → Bool
readReg gs r = isSp0N r || plainReg gs r
{-# COMPILE AGDA2HS readReg #-}

-- Every load in the frame fine.
exprOkS : SpCfg → List Region → Expr → Bool
exprOkS sc gs (MemE w a)    = maybe (exprOkS sc gs a) (λ c → typedE a && memOk sc gs c (bytesOf w)) (slotOff sc a)
exprOkS _ gs (RegE r)       = readReg gs r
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
addrOkS sc gs a e = maybe (exprOkS sc gs a) (λ c → typedE a && memOk sc gs c (bytesOf (widthOf e))) (slotOff sc a)
{-# COMPILE AGDA2HS addrOkS #-}

-- A call's depth: a constant (the regions below it are dead after the call:
-- slotRegions).
depthAt : List Region → Expr → Bool
depthAt _ (Const _ _)    = True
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
resCode gs r = plainReg gs (resVar r) && plainReg gs (resReg r)
{-# COMPILE AGDA2HS resCode #-}

-- A slot argument's address is sp0 plus its offset (for Link).
stkAt : SpCfg → Integer → Bool
stkAt sc m = maybe False (λ c → eqI c m) (slotOff sc (spPlus sc m))
{-# COMPILE AGDA2HS stkAt #-}

-- (each slot passed in a region: a slot kept as memory is no argument)
stkOk : SpCfg → List Region → FrameIO → Expr → Conv → List Arg → Bool
stkOk sc gs so t c xs = maybe True (λ k → all (λ cr → stkAt sc (fst cr) && accessOk gs (fst cr) (bytesOf (regW (snd cr)))) (fiStk so t c k)) (depthOf xs)
{-# COMPILE AGDA2HS stkOk #-}

stmtOkS : SpCfg → List Region → FrameIO → Stmt → Bool
stmtOkS sc gs _ (Store a e)       = addrOkS sc gs a e && typedE e && exprOkS sc gs e
stmtOkS sc gs _ (Assign r e)      = plainReg gs r && exprOkS sc gs e
stmtOkS sc gs so (Call t c xs rs)  =
  exprOkS sc gs t && all (argOkS sc gs) (xs ++ stkArgs sc so t c xs)
  && all (resCode gs) rs && stkOk sc gs so t c xs && gotOk gs so t c xs
stmtOkS sc gs _ (IfGoto c _)      = exprOkS sc gs c
stmtOkS sc gs _ (Switch e _)      = exprOkS sc gs e
stmtOkS _ _ _ Ret                  = True
stmtOkS _ _ _ (Goto _)             = True
stmtOkS _ _ _ (Intrinsic _)        = True
stmtOkS _ _ _ (Comment _)          = True
stmtOkS _ _ _ (Todo _ _)           = True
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

-- ---------------------------------------------------------------------------
-- Dead regions (plan 0.16, step 3's link, 3): after a call, the regions its
-- slots overlap hold what the callee left there, which the caller's
-- variables do not; nothing reads one till a store of the whole region.

deadAt : FrameIO → Integer → List String
deadAt so a = maybe [] id (lookup a (fiDead so))
{-# COMPILE AGDA2HS deadAt #-}

liveAt : List Region → List String → Integer → Integer → Bool
liveAt gs ds c n = maybe True (λ g → not (elem (rgName g) ds)) (regionAt gs c n)
{-# COMPILE AGDA2HS liveAt #-}

readsLive : SpCfg → List Region → List String → Expr → Bool
readsLive sc gs ds (MemE w a)    = maybe (readsLive sc gs ds a) (λ c → liveAt gs ds c (bytesOf w)) (slotOff sc a)
readsLive _  _  _  (RegE _)      = True
readsLive _  _  _  (Const _ _)   = True
readsLive sc gs ds (Bin _ a b)   = readsLive sc gs ds a && readsLive sc gs ds b
readsLive sc gs ds (Shift _ a b) = readsLive sc gs ds a && readsLive sc gs ds b
readsLive sc gs ds (Rel _ a b)   = readsLive sc gs ds a && readsLive sc gs ds b
readsLive sc gs ds (Logic _ a b) = readsLive sc gs ds a && readsLive sc gs ds b
readsLive sc gs ds (Not a)       = readsLive sc gs ds a
readsLive sc gs ds (Un _ a)      = readsLive sc gs ds a
readsLive sc gs ds (ZExt _ a)    = readsLive sc gs ds a
readsLive sc gs ds (SExt _ a)    = readsLive sc gs ds a
readsLive sc gs ds (Trunc _ a)   = readsLive sc gs ds a
readsLive sc gs ds (Sel c a b)   = readsLive sc gs ds c && readsLive sc gs ds a && readsLive sc gs ds b
readsLive _  _  _  (Unk _ _)     = True
{-# COMPILE AGDA2HS readsLive #-}

-- A store into a region: of the whole, or merged into a live one.
storeLive : SpCfg → List Region → List String → Expr → Expr → Bool
storeLive sc gs ds a e =
  maybe (readsLive sc gs ds a)
        (λ c → maybe True (λ g → eqW (widthOf e) (rgW g) || not (elem (rgName g) ds)) (regionAt gs c (bytesOf (widthOf e))))
        (slotOff sc a)
  && readsLive sc gs ds e
{-# COMPILE AGDA2HS storeLive #-}

-- The regions a call may change: those its slots overlap, and those below
-- its depth (in the callee's frame: clang's `push; ...; pop; call` at sp0).
-- a region reaching the callee's side of a call's depth k (below it on a
-- stack growing down)
calleeSide : Integer → Region → Bool
calleeSide k g = if down then ltI (rgOff g) k else ltI k (rgEnd g)
{-# COMPILE AGDA2HS calleeSide #-}

slotRegions : List Region → FrameIO → Expr → Conv → List Arg → List String
slotRegions gs so t c xs =
  maybe [] (λ k → map rgName (filter (λ g → any (λ cr → not (apart (fst cr) (bytesOf (regW (snd cr))) g)) (fiStk so t c k) || calleeSide k g) gs)) (depthOf xs)
{-# COMPILE AGDA2HS slotRegions #-}

dropName : String → List String → List String
dropName n ds = filter (λ m → not (m == n)) ds
{-# COMPILE AGDA2HS dropName #-}

dropAll : List String → List String → List String
dropAll []       ds = ds
dropAll (n ∷ ns) ds = dropAll ns (dropName n ds)
{-# COMPILE AGDA2HS dropAll #-}

deadStore : SpCfg → List Region → List String → Expr → Expr → List String
deadStore sc gs ds a e =
  maybe ds (λ c → maybe ds (λ g → if eqW (widthOf e) (rgW g) then dropName (rgName g) ds else ds) (regionAt gs c (bytesOf (widthOf e))))
        (slotOff sc a)
{-# COMPILE AGDA2HS deadStore #-}

-- After a statement: a call's slots dead (its results left in slots set
-- their variables: live), a store of a whole region live.
slotDead : SpCfg → List Region → FrameIO → List String → Stmt → List String
slotDead sc gs _  ds (Store a e)      = deadStore sc gs ds a e
slotDead _  gs so ds (Call t c xs _)  = dropAll (map (λ x → regName (resVar x)) (gotRes gs so t c xs)) (ds ++ slotRegions gs so t c xs)
slotDead _  _  _  ds (Assign _ _)     = ds
slotDead _  _  _  ds (IfGoto _ _)     = ds
slotDead _  _  _  ds (Switch _ _)     = ds
slotDead _  _  _  ds Ret              = ds
slotDead _  _  _  ds (Goto _)         = ds
slotDead _  _  _  ds (Intrinsic _)    = ds
slotDead _  _  _  ds (Comment _)      = ds
slotDead _  _  _  ds (Todo _ _)       = ds
{-# COMPILE AGDA2HS slotDead #-}

stmtLive : SpCfg → List Region → FrameIO → List String → Stmt → Bool
stmtLive sc gs _  ds (Store a e)      = storeLive sc gs ds a e
stmtLive sc gs _  ds (Assign _ e)     = readsLive sc gs ds e
stmtLive sc gs so ds (Call t c xs _)  = readsLive sc gs ds t && all (λ x → readsLive sc gs ds (argVal x)) (xs ++ stkArgs sc so t c xs)
stmtLive sc gs _  ds (IfGoto c _)     = readsLive sc gs ds c
stmtLive sc gs _  ds (Switch e _)     = readsLive sc gs ds e
stmtLive _  _  _  _  Ret              = True
stmtLive _  _  _  _  (Goto _)         = True
stmtLive _  _  _  _  (Intrinsic _)    = True
stmtLive _  _  _  _  (Comment _)      = True
stmtLive _  _  _  _  (Todo _ _)       = True
{-# COMPILE AGDA2HS stmtLive #-}

subsetS : List String → List String → Bool
subsetS ds es = all (λ n → elem n es) ds
{-# COMPILE AGDA2HS subsetS #-}

-- A block run from its start's dead regions: nothing read dead, and each
-- successor's start holds the end's.
liveRun : SpCfg → List Region → FrameIO → List String → List Stmt → Term → Bool
liveRun sc gs so ds []       t = all (readsLive sc gs ds) (termExprs (leafT sc (fiLeaves so) t)) && all (λ a → subsetS ds (deadAt so a)) (succsOf t)
liveRun sc gs so ds (s ∷ ss) t = stmtLive sc gs so ds s && liveRun sc gs so (slotDead sc gs so ds s) ss t
{-# COMPILE AGDA2HS liveRun #-}

blockLive : SpCfg → List Region → FrameIO → Block → Bool
blockLive sc gs so b = liveRun sc gs so (deadAt so (bStart b)) (bStmts b) (bTerm b)
{-# COMPILE AGDA2HS blockLive #-}

-- ---------------------------------------------------------------------------
-- Its callers' frames (plan 0.16, step 3's link, 1): the function touches
-- them only in its own slots, as its callers write and read them. Every
-- access through sp0 + c not wholly in its own frame (localAt) is inside a region that is
-- one of them (the return address's slot is none).

-- c .. c + n wholly in the function's own frame, on sp0's side away from
-- its callers: below sp0 on a stack growing down, at or above it else
localAt : Integer → Integer → Bool
localAt c n = if down then leI (addI c n) 0 else leI 0 c
{-# COMPILE AGDA2HS localAt #-}

ownAt : FrameIO → List Region → Integer → Integer → Bool
ownAt so gs c n =
  localAt c n
  || maybe False (λ g → any (λ cw → eqI (fst cw) (rgOff g) && eqW (snd cw) (rgW g)) (fiOwn so)) (regionAt gs c n)
{-# COMPILE AGDA2HS ownAt #-}

-- An access of the code: its own, or, of a frame on the shared stack, in
-- none of its regions (its callers' side is theirs on the shared stack,
-- their regions only their saves: sideOk)
ownAcc : SpCfg → FrameIO → List Region → Integer → Integer → Bool
ownAcc sc so gs c n = ownAt so gs c n || (scShared sc && maybe True (λ _ → False) (regionAt gs c n))
{-# COMPILE AGDA2HS ownAcc #-}

ownE : SpCfg → List Region → FrameIO → Expr → Bool
ownE sc gs so (MemE w a)    = maybe (ownE sc gs so a) (λ c → ownAcc sc so gs c (bytesOf w)) (slotOff sc a)
ownE _  _  _  (RegE _)      = True
ownE _  _  _  (Const _ _)   = True
ownE sc gs so (Bin _ a b)   = ownE sc gs so a && ownE sc gs so b
ownE sc gs so (Shift _ a b) = ownE sc gs so a && ownE sc gs so b
ownE sc gs so (Rel _ a b)   = ownE sc gs so a && ownE sc gs so b
ownE sc gs so (Logic _ a b) = ownE sc gs so a && ownE sc gs so b
ownE sc gs so (Not a)       = ownE sc gs so a
ownE sc gs so (Un _ a)      = ownE sc gs so a
ownE sc gs so (ZExt _ a)    = ownE sc gs so a
ownE sc gs so (SExt _ a)    = ownE sc gs so a
ownE sc gs so (Trunc _ a)   = ownE sc gs so a
ownE sc gs so (Sel c a b)   = ownE sc gs so c && ownE sc gs so a && ownE sc gs so b
ownE _  _  _  (Unk _ _)     = True
{-# COMPILE AGDA2HS ownE #-}

stmtOwn : SpCfg → List Region → FrameIO → Stmt → Bool
stmtOwn sc gs so (Store a e)      = maybe (ownE sc gs so a) (λ c → ownAcc sc so gs c (bytesOf (widthOf e))) (slotOff sc a) && ownE sc gs so e
stmtOwn sc gs so (Assign _ e)     = ownE sc gs so e
stmtOwn sc gs so (Call t c xs _)  = ownE sc gs so t && all (λ x → ownE sc gs so (argVal x)) (xs ++ stkArgs sc so t c xs)
stmtOwn sc gs so (IfGoto c _)     = ownE sc gs so c
stmtOwn sc gs so (Switch e _)     = ownE sc gs so e
stmtOwn _  _  _  Ret              = True
stmtOwn _  _  _  (Goto _)         = True
stmtOwn _  _  _  (Intrinsic _)    = True
stmtOwn _  _  _  (Comment _)      = True
stmtOwn _  _  _  (Todo _ _)       = True
{-# COMPILE AGDA2HS stmtOwn #-}

blockOwn : SpCfg → List Region → FrameIO → Block → Bool
blockOwn sc gs so b = all (stmtOwn sc gs so) (bStmts b) && all (ownE sc gs so) (termExprs (leafT sc (fiLeaves so) (bTerm b)))
{-# COMPILE AGDA2HS blockOwn #-}

-- The slots a function leaves results in: each named as a slot (its
-- register no machine register, none a caller reads: Link's retR).
leavesOk : FrameIO → Bool
leavesOk so = all (λ l → isSlot (regName (snd l))) (fiLeaves so)
{-# COMPILE AGDA2HS leavesOk #-}

-- Each region at or above sp0 one of its own slots (offset and width):
-- a caller passes it (coversOwn), in the caller's regions (Link's leaveR).
ownRegs : FrameIO → List Region → Bool
ownRegs so gs = all (λ g → localAt (rgOff g) (bytesOf (rgW g)) || any (λ cw → eqI (fst cw) (rgOff g) && eqW (snd cw) (rgW g)) (fiOwn so)) gs
{-# COMPILE AGDA2HS ownRegs #-}

-- The callee's side: a region named as a slot (`stk.c`, an incoming one)
-- is at that offset, so a call's slot argument of its name is its bytes;
-- and every region not wholly its own (localAt) is one of its own slots, which
-- each call's slots cover (b).
regionsLinked : FrameIO → List Region → Bool
regionsLinked so gs = all (λ g → maybe True (λ o → eqI o (rgOff g)) (nameOff (rgName g)) && ownAt so gs (rgOff g) (bytesOf (rgW g))) gs
{-# COMPILE AGDA2HS regionsLinked #-}

slotsOk : SpCfg → List Region → FrameIO → List Block → Bool
slotsOk sc gs so bs = regionsOk bs gs && all (blockOkS sc gs so) bs && all (blockLive sc gs so) bs && (all (blockOwn sc gs so) bs && (leavesOk so && (ownRegs so gs && regionsLinked so gs)))
{-# COMPILE AGDA2HS slotsOk #-}

-- The step: checked, or the blocks as they were.
slotsRewrite : SpCfg → List Region → FrameIO → List Block → Maybe (List Block)
slotsRewrite sc gs so bs = if slotsOk sc gs so bs then Just (map (slotBlock sc gs so) bs) else Nothing
{-# COMPILE AGDA2HS slotsRewrite #-}

-- ---------------------------------------------------------------------------
-- The program's (plan 0.16, step 3's link, 4): the functions whose frames
-- are on the shared stack (reached) are closed under their callers: no
-- function outside calls one inside, by its address or through a pointer
-- (which may reach any function whose address the program takes).
reachedOk : List (Integer × List Integer) → List Integer → List Integer → List Integer → Bool
reachedOk calls indirect pointed reached =
  all (λ fc → elem (fst fc) reached || not (any (λ g → elem g reached) (snd fc))) calls
  && (not (any (λ g → elem g reached) pointed) || all (λ f → elem f reached) indirect)
{-# COMPILE AGDA2HS reachedOk #-}

-- ---------------------------------------------------------------------------
-- The program's (plan 0.16, step 3's link): a callee writes its own slots,
-- its caller counts dead after the call those it passes and takes back.
-- At each call of a function of (1): (a) each such slot's name gives its
-- offset from the callee's entry stack pointer (the caller's offset less
-- the call's base: its depth and the convention's push, toward the
-- stack's growth); (b) the callee's own slots (a call by address), or
-- those of every function whose address is taken (through a pointer), are
-- among them. `own` gives the own slots of the functions of (1).

-- the callee's entry stack pointer, from the caller's sp0, of a call at
-- depth k: the convention's push past the call's base, toward the callee
calleeBase : (Conv → Integer) → Integer → Conv → Integer
calleeBase push k c = if down then subI k (push c) else addI k (push c)
{-# COMPILE AGDA2HS calleeBase #-}

slotName1 : (Conv → Integer) → Integer → Conv → Integer × Reg → Bool
slotName1 push k c oc =
  maybe False (λ n → eqI n (subI (fst oc) (calleeBase push k c))) (nameOff (regName (snd oc)))
{-# COMPILE AGDA2HS slotName1 #-}

coversOwn : List (Integer × Reg) → Integer × W → Bool
coversOwn ps cw = any (λ oc → nameOff (regName (snd oc)) == Just (fst cw) && eqW (regW (snd oc)) (snd cw)) ps
{-# COMPILE AGDA2HS coversOwn #-}

callTargets : List Integer → Expr → List Integer
callTargets _       (Const _ v) = v ∷ []
callTargets pointed _           = pointed
{-# COMPILE AGDA2HS callTargets #-}

-- (c) the call takes no results back in its slots (its output would read
-- them from registers its callee does not keep); (d) each slot at or above
-- the call's base (none where the return address goes), no two at one
-- offset; (e) a call through a pointer passes slots only if no function
-- of the program is of (2) (`isC2`): its callee may be any of them, and
-- the analysis's guess of which is not trusted. (A call by address needs
-- no such check: the closure of (2) takes in each caller of its
-- functions, `reachedOk`.)
offsetsUniq : List (Integer × Reg) → Bool
offsetsUniq []         = True
offsetsUniq (cr ∷ crs) = not (any (λ x → eqI (fst x) (fst cr)) crs) && offsetsUniq crs
{-# COMPILE AGDA2HS offsetsUniq #-}

ptrOk : List Integer → (Integer → Bool) → Expr → Bool
ptrOk _       _    (Const _ _) = True
ptrOk pointed isC2 _           = not (any isC2 pointed)
{-# COMPILE AGDA2HS ptrOk #-}

-- a slot argument a callee can be given: of whole cells, not far above the
-- call's stack pointer (its bytes, past the return address the call
-- pushes, wrap no stack pointer's address space of 32 bits or more)
slotFits : (Conv → Integer) → Integer → Conv → Integer × Reg → Bool
slotFits push k c cr =
  ltI 0 (bytesOf (regW (snd cr))) && leI 0 (push c)
  && (if down then ltI (addI (subI (fst cr) k) (push c)) 1048576 else leI (subI (addI k (push c)) (fst cr)) 1048576)
{-# COMPILE AGDA2HS slotFits #-}

-- a call of no depth: no callee has slots of its own (none could be
-- given their bytes)
noOwnCall : List Integer → (Integer → List (Integer × W)) → Expr → Bool
noOwnCall pointed own t = all (λ e → null (own e)) (callTargets pointed t)
{-# COMPILE AGDA2HS noOwnCall #-}

-- a slot a call passes in the caller's live stack: at or above its depth
-- on a stack growing down, wholly below it else
slotSide : Integer → Integer × Reg → Bool
slotSide k cr = if down then leI k (fst cr) else leI (addI (fst cr) (bytesOf (regW (snd cr)))) k
{-# COMPILE AGDA2HS slotSide #-}

callSlotsOk : (Conv → Integer) → List Integer → (Integer → List (Integer × W)) → (Integer → Bool) → FrameIO → Expr → Conv → Integer → Bool
callSlotsOk push pointed own isC2 so t c k =
  all (slotName1 push k c) (fiStk so t c k ++ fiGot so t c k)
  && null (fiGot so t c k)
  && all (slotSide k) (fiStk so t c k)
  && all (slotFits push k c) (fiStk so t c k)
  && offsetsUniq (fiStk so t c k)
  && (null (fiStk so t c k) || ptrOk pointed isC2 t)
  && all (λ e → all (coversOwn (fiStk so t c k ++ fiGot so t c k)) (own e)) (callTargets pointed t)
{-# COMPILE AGDA2HS callSlotsOk #-}

-- (f) no argument has a slot's name (only the step's own slot arguments do)
noStkArgs : List Arg → Bool
noStkArgs xs = all (λ x → not (isJust (nameOff (regName (argReg x))))) xs
{-# COMPILE AGDA2HS noStkArgs #-}

stmtSlotsOk : (Conv → Integer) → List Integer → (Integer → List (Integer × W)) → (Integer → Bool) → FrameIO → Stmt → Bool
stmtSlotsOk push pointed own isC2 so (Call t c xs _) = noStkArgs xs && maybe (noOwnCall pointed own t) (callSlotsOk push pointed own isC2 so t c) (depthOf xs)
stmtSlotsOk _    _       _   _    _  (Assign _ _)    = True
stmtSlotsOk _    _       _   _    _  (Store _ _)     = True
stmtSlotsOk _    _       _   _    _  (IfGoto _ _)    = True
stmtSlotsOk _    _       _   _    _  (Switch _ _)    = True
stmtSlotsOk _    _       _   _    _  Ret             = True
stmtSlotsOk _    _       _   _    _  (Goto _)        = True
stmtSlotsOk _    _       _   _    _  (Intrinsic _)   = True
stmtSlotsOk _    _       _   _    _  (Comment _)     = True
stmtSlotsOk _    _       _   _    _  (Todo _ _)      = True
{-# COMPILE AGDA2HS stmtSlotsOk #-}

callerSlotsOk : (Conv → Integer) → List Integer → (Integer → List (Integer × W)) → (Integer → Bool) → FrameIO → List Block → Bool
callerSlotsOk push pointed own isC2 so bs = all (λ b → all (stmtSlotsOk push pointed own isC2 so) (bStmts b)) bs
{-# COMPILE AGDA2HS callerSlotsOk #-}


-- the program's check of a function of (1)
linkOk : (Conv → Integer) → List Integer → (Integer → List (Integer × W)) → (Integer → Bool) → List Region → FrameIO → List Block → Bool
linkOk push pointed own isC2 gs so bs = callerSlotsOk push pointed own isC2 so bs && regionsLinked so gs
{-# COMPILE AGDA2HS linkOk #-}

-- ---------------------------------------------------------------------------
-- The program's (plan 0.16, step 3's link): no run jumps out of its
-- function. CFG.hs makes every terminator's target a block of its
-- function (`checkFunction`: a jump to another function is a call and a
-- return); checked here, the entry a block too.
blockAt : List Block → Integer → Bool
blockAt bs a = memberM a (byAddr bs)
{-# COMPILE AGDA2HS blockAt #-}

-- every target of a terminator a block (a switch's: each arm's, its default)
termIn : List Block → Term → Bool
termIn bs (TFall n)                  = blockAt bs n
termIn bs (TGoto g)                  = blockAt bs g
termIn bs (TIf _ g n)                = blockAt bs g && blockAt bs n
termIn bs (TSwitch _ (MkCases arms other)) = all (λ a → blockAt bs (snd a)) arms && maybe True (blockAt bs) other
termIn _  (TRet _)                   = True
termIn _  TEnd                       = True
{-# COMPILE AGDA2HS termIn #-}

closedOk : Integer → List Block → Bool
closedOk entry bs = blockAt bs entry && all (λ b → termIn bs (bTerm b)) bs
{-# COMPILE AGDA2HS closedOk #-}

-- every target of a terminator a block or one `ok` lets a run jump out to
-- (plan 0.16 §3, D8: a function of (2) may jump to the entry of one of
-- (2), a tail call; one of (1) to none)
termTo : (Integer → Bool) → List Block → Term → Bool
termTo ok bs (TFall n)                  = blockAt bs n || ok n
termTo ok bs (TGoto g)                  = blockAt bs g || ok g
termTo ok bs (TIf _ g n)                = (blockAt bs g || ok g) && (blockAt bs n || ok n)
termTo ok bs (TSwitch _ (MkCases arms other)) = all (λ a → blockAt bs (snd a) || ok (snd a)) arms && maybe True (λ o → blockAt bs o || ok o) other
termTo _  _  (TRet _)                   = True
termTo _  _  TEnd                       = True
{-# COMPILE AGDA2HS termTo #-}

closedTo : (Integer → Bool) → Integer → List Block → Bool
closedTo ok entry bs = blockAt bs entry && all (λ b → termTo ok bs (bTerm b)) bs
{-# COMPILE AGDA2HS closedTo #-}

-- the targets a terminator names
termTargets : Term → List Integer
termTargets (TFall n)                  = n ∷ []
termTargets (TGoto g)                  = g ∷ []
termTargets (TIf _ g n)                = g ∷ n ∷ []
termTargets (TSwitch _ (MkCases arms other)) = map snd arms ++ maybe [] (λ o → o ∷ []) other
termTargets (TRet _)                   = []
termTargets TEnd                       = []
{-# COMPILE AGDA2HS termTargets #-}

-- where a function's run may jump out to (Program.hs: such a function
-- and its targets of (2)): its entry if no block, a target no block
outTargets : Integer → List Block → List Integer
outTargets entry bs = filter (λ a → not (blockAt bs a)) (entry ∷ concatMap (λ b → termTargets (bTerm b)) bs)
{-# COMPILE AGDA2HS outTargets #-}

-- ---------------------------------------------------------------------------
-- The program's check of step 3's choice (plan 0.16 §3, the link's
-- composition). Of each function: its entry, its blocks, and its regions
-- and lists if it is of (1) (checked and rewritten), none if of (2). A
-- function's own slots: its lists', of (1); none, of (2) or outside the
-- program. A call through a pointer may reach any function of the program
-- (its entries: the analysis's pointedTo is not trusted). The check:
-- every function closed; no call's argument named as a region of (1);
-- each call's target, by its address, a number of its width; each
-- function of (1) passes the program's check of its calls (linkOk); no call of a function of (2) reaches a function with slots of
-- its own (a caller of (2) passes no slot and takes none back: D10); no
-- two functions at one entry.
-- (ProgFn: a function of the program, Anamorph.Flow.Frame.Slots.Types)

progKeys : List ProgFn → List Integer
progKeys fs = map fst fs
{-# COMPILE AGDA2HS progKeys #-}

lookupFn : Integer → List ProgFn → Maybe (List Block × Maybe (List Region × FrameIO))
lookupFn _ []       = Nothing
lookupFn e (f ∷ fs) = if fst f == e then Just (snd f) else lookupFn e fs
{-# COMPILE AGDA2HS lookupFn #-}

ownOf : List ProgFn → Integer → List (Integer × W)
ownOf fs e = maybe [] (λ p → maybe [] (λ gso → fiOwn (snd gso)) (snd p)) (lookupFn e fs)
{-# COMPILE AGDA2HS ownOf #-}

isC2Of : List ProgFn → Integer → Bool
isC2Of fs e = maybe False (λ p → not (isJust (snd p))) (lookupFn e fs)
{-# COMPILE AGDA2HS isC2Of #-}

-- where a function's run may jump out to: of one of (2) (no frame
-- taken), the entry of one of (2); of one of (1), nowhere
outOk : List ProgFn → ProgFn → Integer → Bool
outOk fs f a = not (isJust (snd (snd f))) && isC2Of fs a
{-# COMPILE AGDA2HS outOk #-}

-- a call's target by its address: a number of its width (its own
-- reduction to it)
targetOk : Expr → Bool
targetOk (Const w v) = mod2I (bitsI w) v == v
targetOk _           = True
{-# COMPILE AGDA2HS targetOk #-}

stmtTargetOk : Stmt → Bool
stmtTargetOk (Call t _ _ _) = targetOk t
stmtTargetOk _              = True
{-# COMPILE AGDA2HS stmtTargetOk #-}

-- a call of a function of (2): to no function with slots of its own
stmtNoOwn : List Integer → (Integer → List (Integer × W)) → Stmt → Bool
stmtNoOwn pointed own (Call t _ _ _) = noOwnCall pointed own t
stmtNoOwn _       _   _              = True
{-# COMPILE AGDA2HS stmtNoOwn #-}

-- the names of the regions of the functions of (1)
regionNames : List ProgFn → List String
regionNames fs = concatMap (λ f → maybe [] (λ gso → map rgName (fst gso)) (snd (snd f))) fs
{-# COMPILE AGDA2HS regionNames #-}

-- a call's arguments: none of a region's name (a region's variable is its
-- function's alone)
stmtArgsFresh : List String → Stmt → Bool
stmtArgsFresh ns (Call _ _ xs _) = all (λ a → not (elem (regName (argReg a)) ns)) xs
stmtArgsFresh _  _               = True
{-# COMPILE AGDA2HS stmtArgsFresh #-}

fnSlotsOk : (Conv → Integer) → List ProgFn → ProgFn → Bool
fnSlotsOk push fs f =
  closedTo (outOk fs f) (fst f) (fst (snd f))
  && all (λ b → all (stmtArgsFresh (regionNames fs)) (bStmts b)) (fst (snd f))
  && all (λ b → all stmtTargetOk (bStmts b)) (fst (snd f))
  && maybe (all (λ b → all (stmtNoOwn (progKeys fs) (ownOf fs)) (bStmts b)) (fst (snd f)))
           (λ gso → linkOk push (progKeys fs) (ownOf fs) (isC2Of fs) (fst gso) (snd gso) (fst (snd f)))
           (snd (snd f))
{-# COMPILE AGDA2HS fnSlotsOk #-}

-- no two functions at one entry
distinctI : List Integer → Bool
distinctI []       = True
distinctI (x ∷ xs) = not (elem x xs) && distinctI xs
{-# COMPILE AGDA2HS distinctI #-}

-- The names (plan 0.16 §3, the link's names): ns the register model's
-- (Model.Cfg's modelNames: the rows', the caller-save and machine
-- registers) and the convention's registers; none a slot's name, and none
-- a region's of a function of (1).
namesClean : List String → Bool
namesClean ns = all (λ n → not (isSlot n)) ns
{-# COMPILE AGDA2HS namesClean #-}

regionsFresh : List String → List Region → Bool
regionsFresh ns gs = all (λ g → not (elem (rgName g) ns)) gs
{-# COMPILE AGDA2HS regionsFresh #-}

fnNamesOk : List String → ProgFn → Bool
fnNamesOk ns f = maybe True (λ gso → regionsFresh ns (fst gso)) (snd (snd f))
{-# COMPILE AGDA2HS fnNamesOk #-}

progSlotsOk : (Conv → Integer) → List String → List ProgFn → Bool
progSlotsOk push ns fs = distinctI (progKeys fs) && (all (fnSlotsOk push fs) fs && (namesClean ns && all (fnNamesOk ns) fs))
{-# COMPILE AGDA2HS progSlotsOk #-}

-- ---------------------------------------------------------------------------
-- A frame whose address escapes (plan 0.16, G3). Of such a frame the stack
-- discipline says "a pointer stays in its object" only if no region is
-- part of a C object: `escOk`, the guard Frame.hs puts before step 3 (not
-- read by the proof: the premise's meaning). Each address that escapes is
-- sp0 + c, apart from every region; each region is a save (a callee-saved
-- register stored at the entry before anything writes it, the region
-- written by nothing else, no call's slot) or, where every address that
-- escapes is on the frame's own side, an incoming slot.

-- the frame addresses an expression gives other than to a load or a
-- store (Nothing: sp0 in arithmetic not known)
escs : SpCfg → Expr → List (Maybe Integer)
escSub : SpCfg → Expr → List (Maybe Integer)
escs sc e = maybe (escSub sc e) (λ c → Just c ∷ []) (slotOff sc e)
escSub sc (MemE _ a)    = maybe (escs sc a) (λ _ → []) (slotOff sc a)
escSub _  (RegE r)      = if isSp0N r then Nothing ∷ [] else []
escSub _  (Const _ _)   = []
escSub sc (Bin _ a b)   = escs sc a ++ escs sc b
escSub sc (Shift _ a b) = escs sc a ++ escs sc b
escSub sc (Rel _ a b)   = escs sc a ++ escs sc b
escSub sc (Logic _ a b) = escs sc a ++ escs sc b
escSub sc (Not a)       = escs sc a
escSub sc (Un _ a)      = escs sc a
escSub sc (ZExt _ a)    = escs sc a
escSub sc (SExt _ a)    = escs sc a
escSub sc (Trunc _ a)   = escs sc a
escSub sc (Sel c a b)   = escs sc c ++ escs sc a ++ escs sc b
escSub _  (Unk _ _)     = []
{-# COMPILE AGDA2HS escs #-}
{-# COMPILE AGDA2HS escSub #-}

argEscs : SpCfg → Arg → List (Maybe Integer)
argEscs sc x = if regName (argReg x) == "@sp" then [] else escs sc (argVal x)
{-# COMPILE AGDA2HS argEscs #-}

stmtEscs : SpCfg → Stmt → List (Maybe Integer)
stmtEscs sc (Store a e)      = maybe (escs sc a) (λ _ → []) (slotOff sc a) ++ escs sc e
stmtEscs sc (Assign _ e)     = escs sc e
stmtEscs sc (Call t _ xs _)  = escs sc t ++ concatMap (argEscs sc) xs
stmtEscs sc (IfGoto c _)     = escs sc c
stmtEscs sc (Switch e _)     = escs sc e
stmtEscs _  _                = []
{-# COMPILE AGDA2HS stmtEscs #-}

blockEscs : SpCfg → Block → List (Maybe Integer)
blockEscs sc b = concatMap (stmtEscs sc) (bStmts b) ++ concatMap (escs sc) (termExprs (bTerm b))
{-# COMPILE AGDA2HS blockEscs #-}

-- the saves at the start of the entry block: each slot (offset, width)
-- of a callee-saved register stored before anything writes it (`ov`: the
-- names a name overlaps; `done`: those written so far)
saveSlots : SpCfg → (String → List String) → List String → List String → List Stmt → List (Integer × W)
saveSlots sc ov saved done (Store a (RegE r) ∷ ss) =
  (if elem (regName r) saved && not (any (λ n → elem n done) (regName r ∷ ov (regName r)))
   then maybe [] (λ c → (c , regW r) ∷ []) (slotOff sc a) else [])
  ++ saveSlots sc ov saved done ss
saveSlots sc ov saved done (Assign r _ ∷ ss)        = saveSlots sc ov saved (regName r ∷ done) ss
saveSlots sc ov saved done (Call _ _ _ rs ∷ ss)     = saveSlots sc ov saved (map (λ x → regName (resReg x)) rs ++ map (λ x → regName (resVar x)) rs ++ done) ss
saveSlots sc ov saved done (_ ∷ ss)                 = saveSlots sc ov saved done ss
saveSlots _  _  _     _    []                       = []
{-# COMPILE AGDA2HS saveSlots #-}

-- The argument registers the entry stores next to sp0 before writing
-- them: the varargs home area (AAPCS: `va_start` makes it one object with
-- the incoming slots, and `va_arg` walks from one into the other). Its far
-- edge, sp0 + it (0: none).
nextEdge : List (Integer × W) → Integer → Maybe Integer
nextEdge []        h = Nothing
nextEdge (cw ∷ hs) h =
  if (if down then eqI (addI (fst cw) (bytesOf (snd cw))) h else eqI (fst cw) h)
  then Just (if down then fst cw else addI (fst cw) (bytesOf (snd cw)))
  else nextEdge hs h
{-# COMPILE AGDA2HS nextEdge #-}

-- (`fs`: fuel, one step a slot)
growEdge : List (Integer × W) → List (Integer × W) → Integer → Integer
growEdge hs []       h = h
growEdge hs (_ ∷ fs) h = maybe h (growEdge hs fs) (nextEdge hs h)
{-# COMPILE AGDA2HS growEdge #-}

homeSlots : SpCfg → (String → List String) → List String → Integer → List Block → List (Integer × W)
homeSlots sc ov args ent bs = concatMap (λ b → if eqI (bStart b) ent then saveSlots sc ov args [] (bStmts b) else []) bs
{-# COMPILE AGDA2HS homeSlots #-}

homeEdge : SpCfg → (String → List String) → List String → Integer → List Block → Integer
homeEdge sc ov args ent bs = growEdge (homeSlots sc ov args ent bs) (homeSlots sc ov args ent bs) 0
{-# COMPILE AGDA2HS homeEdge #-}

-- an escaped address on the frame's own side, past the home area
escOwnH : Integer → Maybe Integer → Bool
escOwnH h m = maybe False (λ c → if down then leI (addI c 1) h else leI h c) m
{-# COMPILE AGDA2HS escOwnH #-}

-- whether an address above sp0, in the home area, or not known escapes:
-- the incoming slots are then no regions (`args`: the argument registers)
escAbove : SpCfg → (String → List String) → List String → Integer → List Block → Bool
escAbove sc ov args ent bs = not (all (escOwnH (homeEdge sc ov args ent bs)) (concatMap (blockEscs sc) bs))
{-# COMPILE AGDA2HS escAbove #-}

regOf : Expr → Maybe Reg
regOf (RegE r) = Just r
regOf _        = Nothing
{-# COMPILE AGDA2HS regOf #-}

-- a store reaching region g only as one of the entry's saves
storeSave : SpCfg → List String → Integer → Region → Integer → Stmt → Bool
storeSave sc saved ent g at (Store a e) =
  maybe True (λ c → apart c (bytesOf (widthOf e)) g
                    || (eqI at ent && eqI c (rgOff g) && eqW (widthOf e) (rgW g)
                        && maybe False (λ r → elem (regName r) saved) (regOf e)))
        (slotOff sc a)
storeSave sc _ _ g _ (Call t c xs _) = True
storeSave _ _ _ _ _ _ = True
{-# COMPILE AGDA2HS storeSave #-}

-- no call's slot reaching region g
callApart : FrameIO → Region → Stmt → Bool
callApart so g (Call t c xs _) = maybe True (λ k → all (λ cr → apart (fst cr) (bytesOf (regW (snd cr))) g) (fiStk so t c k ++ fiGot so t c k)) (depthOf xs)
callApart _ _ _ = True
{-# COMPILE AGDA2HS callApart #-}

saveRg : SpCfg → (String → List String) → List String → FrameIO → Integer → List Block → Region → Bool
saveRg sc ov saved so ent bs g =
  ownSide (rgOff g) (bytesOf (rgW g))
  && any (λ cw → eqI (fst cw) (rgOff g) && eqW (snd cw) (rgW g)) (concatMap (λ b → if eqI (bStart b) ent then saveSlots sc ov saved [] (bStmts b) else []) bs)
  && all (λ b → all (λ s → storeSave sc saved ent g (bStart b) s && callApart so g s) (bStmts b)) bs
{-# COMPILE AGDA2HS saveRg #-}

-- a region wholly on the callers' side of sp0
callerSide : Region → Bool
callerSide g = if down then leI 0 (rgOff g) else leI (rgEnd g) 0
{-# COMPILE AGDA2HS callerSide #-}

-- (an address escaping at an offset not known, `sp0 + i` of an array
-- indexed by a variable, is no harm where every region is a save: by the
-- premise the pointer stays in its object, and a save is none)
escOkOf : SpCfg → (String → List String) → List String → List String → FrameIO → Integer → List Block → List Region → List (Maybe Integer) → Bool
escOkOf sc ov saved args so ent bs gs es =
  null es
  || (all (λ m → maybe (all (saveRg sc ov saved so ent bs) gs) (λ c → all (apart c 1) gs) m) es
      && all (λ g → saveRg sc ov saved so ent bs g || (callerSide g && all (escOwnH (homeEdge sc ov args ent bs)) es)) gs)
{-# COMPILE AGDA2HS escOkOf #-}

escOk : SpCfg → (String → List String) → List String → List String → FrameIO → Integer → List Block → List Region → Bool
escOk sc ov saved args so ent bs gs = escOkOf sc ov saved args so ent bs gs (concatMap (blockEscs sc) bs)
{-# COMPILE AGDA2HS escOk #-}
