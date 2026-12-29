-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- framePass's first step (plan 0.16, section 3; core/Disasm/Decompile/
-- Frame.hs): the stack pointer as its value on entry (sp0) plus a constant
-- at every point. Its updates go (they only allocate the frame), each read
-- of it, and of a register that holds a frame address (a frame pointer),
-- is sp0 + k, an address in the frame is written sp0 + k, and a call is
-- given the depth it is made at (an argument @sp).
--
-- Frame.hs finds the offsets (a dataflow over the blocks); this checks
-- them, so they are not trusted: the entry is at 0 with no frame pointer,
-- each block's statements take its offsets to offsets every block it may
-- go to starts with (the same depth, and of its frame pointers at most
-- these), and what the proof needs of the code holds: no register that
-- overlaps the stack pointer is written but it, or read where it is not
-- known, sp0 is not the code's, each register has one width, and the
-- expressions are typed. Where the check fails the function is left as it
-- was. The theorem: Anamorph.Flow.Frame.Sp.Sound.
module Anamorph.Flow.Frame.Sp where

open import Haskell.Prelude hiding (Eq)
open import Haskell.Data.Maybe using (fromMaybe; isJust)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.EvalI using (MachineI; bitsI; mod2I; signedI)
open import Anamorph.IR.Simplify using (simplifyT)
open import Anamorph.Prim using (addI; subI)
open import Anamorph.Prim.Names
open import Anamorph.Flow.Live
open import Anamorph.Flow.Prop using (substWith; regsOf; mapStmtE; mapTerm)
open import Anamorph.Flow.Cases using (typedE)

-- What a point knows of the stack: the stack pointer's offset from its
-- value on entry, and the registers that hold sp0 + k.
SpAt : Set
SpAt = Integer × NameMap Integer
{-# COMPILE AGDA2HS SpAt #-}

-- What the step is told: the simplifier's evaluator, the stack pointer, and
-- what overlaps it.
record SpCfg : Set where
  no-eta-equality
  constructor MkSpCfg
  field
    scMachine : MachineI
    scSp      : Reg
    scOver    : List String      -- ^ the names that overlap the stack pointer
    scShared  : Bool             -- ^ the frame is on the shared stack (plan 0.16, item 5)
open SpCfg public
{-# COMPILE AGDA2HS SpCfg #-}

sp0Name : String
sp0Name = "sp0"
{-# COMPILE AGDA2HS sp0Name #-}

sp0Of : SpCfg → Reg
sp0Of sc = MkReg sp0Name (regW (scSp sc))
{-# COMPILE AGDA2HS sp0Of #-}

-- ---------------------------------------------------------------------------
-- An address in the frame (Flow.hs's slotOff)

constOf : Expr → Maybe (W × Integer)
constOf (Const w k)   = Just (w , k)
constOf (RegE _)      = Nothing
constOf (MemE _ _)    = Nothing
constOf (Bin _ _ _)   = Nothing
constOf (Shift _ _ _) = Nothing
constOf (Rel _ _ _)   = Nothing
constOf (Logic _ _ _) = Nothing
constOf (Not _)       = Nothing
constOf (Un _ _)      = Nothing
constOf (ZExt _ _)    = Nothing
constOf (SExt _ _)    = Nothing
constOf (Trunc _ _)   = Nothing
constOf (Sel _ _ _)   = Nothing
constOf (Unk _ _)     = Nothing
{-# COMPILE AGDA2HS constOf #-}

addConst : BinOp → Integer → Integer → Maybe Integer
addConst Add    c k = Just (addI c k)
addConst Sub    c k = Just (subI c k)
addConst Mul    _ _ = Nothing
addConst And    _ _ = Nothing
addConst Or     _ _ = Nothing
addConst Xor    _ _ = Nothing
addConst UDiv   _ _ = Nothing
addConst UMod   _ _ = Nothing
addConst SDiv   _ _ = Nothing
addConst SMod   _ _ = Nothing
addConst UMulHi _ _ = Nothing
addConst SMulHi _ _ = Nothing
addConst (Fp _) _ _ = Nothing
{-# COMPILE AGDA2HS addConst #-}

addK : BinOp → Maybe Integer → Maybe (W × Integer) → Maybe Integer
addK o (Just c) (Just wk) = addConst o c (signedI (bitsI (fst wk)) (snd wk))
addK _ (Just _) Nothing   = Nothing
addK _ Nothing  _         = Nothing
{-# COMPILE AGDA2HS addK #-}

isSp0 : SpCfg → Reg → Bool
isSp0 sc r = regName r == sp0Name && eqW (regW r) (regW (scSp sc))
{-# COMPILE AGDA2HS isSp0 #-}

-- sp0 + c: the c.
slotOff : SpCfg → Expr → Maybe Integer
slotOff sc (RegE r)      = if isSp0 sc r then Just 0 else Nothing
slotOff sc (Bin o a b)   = addK o (slotOff sc a) (constOf b)
slotOff sc (ZExt _ a)    = slotOff sc a
slotOff _ (Const _ _)   = Nothing
slotOff _ (MemE _ _)    = Nothing
slotOff _ (Shift _ _ _) = Nothing
slotOff _ (Rel _ _ _)   = Nothing
slotOff _ (Logic _ _ _) = Nothing
slotOff _ (Not _)       = Nothing
slotOff _ (Un _ _)      = Nothing
slotOff _ (SExt _ _)    = Nothing
slotOff _ (Trunc _ _)   = Nothing
slotOff _ (Sel _ _ _)   = Nothing
slotOff _ (Unk _ _)     = Nothing
{-# COMPILE AGDA2HS slotOff #-}

-- sp0 + k at the stack pointer's width, and at a wider one (a wider
-- register holds the widened address).
atSp : SpCfg → Integer → Expr
atSp sc k = simplifyT (scMachine sc) (Bin Add (RegE (sp0Of sc)) (Const (regW (scSp sc)) (mod2I (bitsI (regW (scSp sc))) k)))
{-# COMPILE AGDA2HS atSp #-}

atWide : SpCfg → W → Integer → Expr
atWide sc v k = simplifyT (scMachine sc) (Bin Add (ZExt v (RegE (sp0Of sc))) (Const v (mod2I (bitsI v) k)))
{-# COMPILE AGDA2HS atWide #-}

atW : SpCfg → W → Integer → Maybe Expr
atW sc v k =
  if eqW v (regW (scSp sc)) then Just (atSp sc k)
  else if ltW (regW (scSp sc)) v then Just (atWide sc v k) else Nothing
{-# COMPILE AGDA2HS atW #-}

isSpR : SpCfg → Reg → Bool
isSpR sc r = regName r == regName (scSp sc)
{-# COMPILE AGDA2HS isSpR #-}

-- The stack pointer, and each register that holds a frame address here.
held : SpCfg → SpAt → Reg → Maybe Expr
held sc st r =
  if isSpR sc r then atW sc (regW r) (fst st)
  else maybe Nothing (atW sc (regW r)) (lookupNM (regName r) (snd st))
{-# COMPILE AGDA2HS held #-}

-- An address in the frame, written sp0 + c (but sp0 itself).
canonAt : SpCfg → Expr → Expr
canonAt sc e = maybe e (λ c → fromMaybe e (atW sc (widthOf e) c)) (slotOff sc e)
{-# COMPILE AGDA2HS canonAt #-}

canon : SpCfg → Expr → Expr
canon _ (RegE r)        = RegE r
canon sc (Const w k)     = canonAt sc (Const w k)
canon sc (MemE w a)      = canonAt sc (MemE w a)
canon sc (Bin o a b)     = canonAt sc (Bin o a b)
canon sc (Shift o a b)   = canonAt sc (Shift o a b)
canon sc (Rel o a b)     = canonAt sc (Rel o a b)
canon sc (Logic o a b)   = canonAt sc (Logic o a b)
canon sc (Not a)         = canonAt sc (Not a)
canon sc (Un o a)        = canonAt sc (Un o a)
canon sc (ZExt w a)      = canonAt sc (ZExt w a)
canon sc (SExt w a)      = canonAt sc (SExt w a)
canon sc (Trunc w a)     = canonAt sc (Trunc w a)
canon sc (Sel c a b)     = canonAt sc (Sel c a b)
canon sc (Unk w t)       = canonAt sc (Unk w t)
{-# COMPILE AGDA2HS canon #-}

-- Each node, after its operands (Typed.hs's mapExpr).
mapE : (Expr → Expr) → Expr → Expr
mapE f (Const w k)   = f (Const w k)
mapE f (RegE r)      = f (RegE r)
mapE f (MemE w a)    = f (MemE w (mapE f a))
mapE f (Bin o a b)   = f (Bin o (mapE f a) (mapE f b))
mapE f (Shift o a b) = f (Shift o (mapE f a) (mapE f b))
mapE f (Rel o a b)   = f (Rel o (mapE f a) (mapE f b))
mapE f (Logic o a b) = f (Logic o (mapE f a) (mapE f b))
mapE f (Not a)       = f (Not (mapE f a))
mapE f (Un o a)      = f (Un o (mapE f a))
mapE f (ZExt w a)    = f (ZExt w (mapE f a))
mapE f (SExt w a)    = f (SExt w (mapE f a))
mapE f (Trunc w a)   = f (Trunc w (mapE f a))
mapE f (Sel c a b)   = f (Sel (mapE f c) (mapE f a) (mapE f b))
mapE f (Unk w t)     = f (Unk w t)
{-# COMPILE AGDA2HS mapE #-}

-- An expression at a point: what is known put in, simplified, and the
-- addresses in the frame written sp0 + c.
spSubst : SpCfg → SpAt → Expr → Expr
spSubst sc st e = mapE (canon sc) (simplifyT (scMachine sc) (substWith (held sc st) e))
{-# COMPILE AGDA2HS spSubst #-}

-- What a value is as an address in the frame.
valAt : SpCfg → SpAt → Expr → Maybe Integer
valAt sc st e = slotOff sc (simplifyT (scMachine sc) (substWith (held sc st) e))
{-# COMPILE AGDA2HS valAt #-}

-- ---------------------------------------------------------------------------
-- One statement's step

dropAll : List String → NameMap Integer → NameMap Integer
dropAll []       fr = fr
dropAll (n ∷ ns) fr = deleteNM n (dropAll ns fr)
{-# COMPILE AGDA2HS dropAll #-}

setFr : String → Maybe Integer → NameMap Integer → NameMap Integer
setFr _ Nothing  fr = fr
setFr n (Just k) fr = insertNM n k fr
{-# COMPILE AGDA2HS setFr #-}

-- A call changes what its convention clobbers, and its results.
callGone : LiveCfg → Conv → List Res → List String
callGone cfg c rs = concatMap (lcOverlaps cfg) (lcClobbers cfg c ++ map (λ x → regName (resVar x)) rs)
{-# COMPILE AGDA2HS callGone #-}

spStep : LiveCfg → SpCfg → SpAt → Stmt → Maybe SpAt
spStep cfg sc st (Assign r e) =
  if isSpR sc r then fmap (λ o → (o , snd st)) (valAt sc st e)
  else Just (fst st , setFr (regName r) (valAt sc st e) (dropAll (lcOverlaps cfg (regName r)) (snd st)))
spStep cfg _ st (Call _ c _ rs) = Just (fst st , dropAll (callGone cfg c rs) (snd st))
spStep _ _ st (Todo _ _)      = Just (fst st , emptyNM)
spStep _ _ st (Store _ _)     = Just st
spStep _ _ st Ret             = Just st
spStep _ _ st (Goto _)        = Just st
spStep _ _ st (IfGoto _ _)    = Just st
spStep _ _ st (Switch _ _)    = Just st
spStep _ _ st (Intrinsic _)   = Just st
spStep _ _ st (Comment _)     = Just st
{-# COMPILE AGDA2HS spStep #-}

-- ---------------------------------------------------------------------------
-- The rewrite

-- A call is told the depth it is made at.
atSpArg : Integer → Arg
atSpArg o = MkArg (MkReg "@sp" W64) (Const W64 (mod2I 64 o))
{-# COMPILE AGDA2HS atSpArg #-}

withDepth : Integer → Stmt → Stmt
withDepth o (Call t c args rs) = Call t c (args ++ (atSpArg o ∷ [])) rs
withDepth _ (Assign r e)       = Assign r e
withDepth _ (Store a e)        = Store a e
withDepth _ Ret                = Ret
withDepth _ (Goto g)           = Goto g
withDepth _ (IfGoto c g)       = IfGoto c g
withDepth _ (Switch e ts)      = Switch e ts
withDepth _ (Intrinsic t)      = Intrinsic t
withDepth _ (Comment t)        = Comment t
withDepth _ (Todo t rd)        = Todo t rd
{-# COMPILE AGDA2HS withDepth #-}

-- A write of the stack pointer goes.
isSpSet : SpCfg → Stmt → Bool
isSpSet sc (Assign r _)      = isSpR sc r
isSpSet _ (Store _ _)       = False
isSpSet _ (Call _ _ _ _)    = False
isSpSet _ Ret               = False
isSpSet _ (Goto _)          = False
isSpSet _ (IfGoto _ _)      = False
isSpSet _ (Switch _ _)      = False
isSpSet _ (Intrinsic _)     = False
isSpSet _ (Comment _)       = False
isSpSet _ (Todo _ _)        = False
{-# COMPILE AGDA2HS isSpSet #-}

consS : Stmt → List Stmt × SpAt → List Stmt × SpAt
consS s p = (s ∷ fst p , snd p)
{-# COMPILE AGDA2HS consS #-}

rewriteStmts : LiveCfg → SpCfg → SpAt → List Stmt → List Stmt × SpAt
rewriteStmts _ _ st []       = ([] , st)
rewriteStmts cfg sc st (s ∷ ss) =
  if isSpSet sc s then rewriteStmts cfg sc (fromMaybe st (spStep cfg sc st s)) ss
  else consS (withDepth (fst st) (mapStmtE (spSubst sc st) s)) (rewriteStmts cfg sc (fromMaybe st (spStep cfg sc st s)) ss)
{-# COMPILE AGDA2HS rewriteStmts #-}

-- (a return's values are left: they are read as they are)
rewriteTerm : SpCfg → SpAt → Term → Term
rewriteTerm _ _ (TRet xs)     = TRet xs
rewriteTerm sc st (TIf c g n)   = TIf (spSubst sc st c) g n
rewriteTerm sc st (TSwitch e cs) = TSwitch (spSubst sc st e) cs
rewriteTerm _ _ (TFall n)     = TFall n
rewriteTerm _ _ (TGoto g)     = TGoto g
rewriteTerm _ _ TEnd          = TEnd
{-# COMPILE AGDA2HS rewriteTerm #-}

rewriteAt : LiveCfg → SpCfg → SpAt → Block → Block
rewriteAt cfg sc st0 b =
  MkBlock (bStart b) (fst (rewriteStmts cfg sc st0 (bStmts b))) (rewriteTerm sc (snd (rewriteStmts cfg sc st0 (bStmts b))) (bTerm b))
{-# COMPILE AGDA2HS rewriteAt #-}

rewriteBlock : LiveCfg → SpCfg → AddrMap SpAt → Block → Block
rewriteBlock cfg sc offs b = maybe b (λ st0 → rewriteAt cfg sc st0 b) (lookupM (bStart b) offs)
{-# COMPILE AGDA2HS rewriteBlock #-}

-- ---------------------------------------------------------------------------
-- The check

-- Each register's width (the code's registers have one each: checked
-- where they are read and written).
Widths : Set
Widths = NameMap W
{-# COMPILE AGDA2HS Widths #-}

-- Read as it is, in either.
plainR : SpCfg → Reg → Bool
plainR sc r = not (elem (regName r) (scOver sc) || regName r == sp0Name)
{-# COMPILE AGDA2HS plainR #-}

-- Known here: the stack pointer at its width, a frame pointer at its one.
heldOk : SpCfg → Widths → Reg → Bool
heldOk sc ws r =
  if isSpR sc r then eqW (regW r) (regW (scSp sc))
  else maybe False (eqW (regW r)) (lookupNM (regName r) ws)
{-# COMPILE AGDA2HS heldOk #-}

regOk : SpCfg → Widths → SpAt → Reg → Bool
regOk sc ws st r = maybe (plainR sc r) (λ _ → heldOk sc ws r) (held sc st r)
{-# COMPILE AGDA2HS regOk #-}

exprOk : SpCfg → Widths → SpAt → Expr → Bool
exprOk sc ws st e = typedE e && all (regOk sc ws st) (regsOf e)
{-# COMPILE AGDA2HS exprOk #-}

plainOk : SpCfg → Expr → Bool
plainOk sc e = typedE e && all (plainR sc) (regsOf e)
{-# COMPILE AGDA2HS plainOk #-}

-- A register written: the stack pointer at its width, or one at its
-- width that overlaps neither it nor sp0.
writeOk : LiveCfg → SpCfg → Widths → Reg → Bool
writeOk cfg sc ws r =
  (if isSpR sc r then eqW (regW r) (regW (scSp sc))
   else not (elem (regName r) (scOver sc)) && not (elem (regName (scSp sc)) (lcOverlaps cfg (regName r)))
        && maybe False (eqW (regW r)) (lookupNM (regName r) ws))
  && not (regName r == sp0Name) && not (elem sp0Name (lcOverlaps cfg (regName r)))
{-# COMPILE AGDA2HS writeOk #-}

-- A call's result: read from a register the stack pointer's write does
-- not hold, set in a variable over neither the stack pointer nor sp0.
resOk : LiveCfg → SpCfg → Res → Bool
resOk cfg sc x =
  plainR sc (resReg x) && not (elem (regName (scSp sc)) (lcOverlaps cfg (regName (resVar x))))
  && not (elem sp0Name (lcOverlaps cfg (regName (resVar x))))
{-# COMPILE AGDA2HS resOk #-}

stmtOk : LiveCfg → SpCfg → Widths → SpAt → Stmt → Bool
stmtOk cfg sc ws st (Assign r e)       = writeOk cfg sc ws r && exprOk sc ws st e && eqW (widthOf e) (regW r)
stmtOk _ sc ws st (Store a e)        = exprOk sc ws st a && exprOk sc ws st e
stmtOk cfg sc ws st (Call t _ args rs) = (exprOk sc ws st t && all (λ a → exprOk sc ws st (argVal a)) args) && all (resOk cfg sc) rs
stmtOk _ _ _ _ Ret                = True
stmtOk _ _ _ _ (Goto _)           = True
stmtOk _ _ _ _ (IfGoto _ _)       = True
stmtOk _ _ _ _ (Switch _ _)       = True
stmtOk _ _ _ _ (Intrinsic _)      = True
stmtOk _ _ _ _ (Comment _)        = True
stmtOk _ _ _ _ (Todo _ _)         = True
{-# COMPILE AGDA2HS stmtOk #-}

termOk : SpCfg → Widths → SpAt → Term → Bool
termOk sc _ _ (TRet xs)      = all (λ a → plainOk sc (argVal a)) xs
termOk sc ws st (TIf c _ _)    = exprOk sc ws st c
termOk sc ws st (TSwitch e _)  = exprOk sc ws st e
termOk _ _ _ (TFall _)      = True
termOk _ _ _ (TGoto _)      = True
termOk _ _ _ TEnd           = True
{-# COMPILE AGDA2HS termOk #-}

-- Of the frame pointers a block starts with, each is one here, the same.
subFr : NameMap Integer → NameMap Integer → Bool
subFr small big = all (λ p → lookupNM (fst p) big == Just (snd p)) (toListNM small)
{-# COMPILE AGDA2HS subFr #-}

startsOk : AddrMap SpAt → SpAt → Integer → Bool
startsOk offs st x = maybe False (λ st2 → fst st2 == fst st && subFr (snd st2) (snd st)) (lookupM x offs)
{-# COMPILE AGDA2HS startsOk #-}

stmtsOk : LiveCfg → SpCfg → Widths → AddrMap SpAt → SpAt → List Stmt → Term → Bool
stmtsOk _ sc ws offs st []       t = termOk sc ws st t && all (startsOk offs st) (succsOf t)
stmtsOk cfg sc ws offs st (s ∷ ss) t =
  stmtOk cfg sc ws st s && maybe False (λ st2 → stmtsOk cfg sc ws offs st2 ss t) (spStep cfg sc st s)
{-# COMPILE AGDA2HS stmtsOk #-}

blockOk : LiveCfg → SpCfg → Widths → AddrMap SpAt → Block → Bool
blockOk cfg sc ws offs b = maybe True (λ st0 → stmtsOk cfg sc ws offs st0 (bStmts b) (bTerm b)) (lookupM (bStart b) offs)
{-# COMPILE AGDA2HS blockOk #-}

-- Each register at one width.
stmtRegs : Stmt → List Reg
stmtRegs (Assign r e)       = r ∷ regsOf e
stmtRegs (Store a e)        = regsOf a ++ regsOf e
stmtRegs (Call t _ args _) = regsOf t ++ concatMap (λ a → regsOf (argVal a)) args
stmtRegs Ret                = []
stmtRegs (Goto _)           = []
stmtRegs (IfGoto c _)       = regsOf c
stmtRegs (Switch e _)       = regsOf e
stmtRegs (Intrinsic _)      = []
stmtRegs (Comment _)        = []
stmtRegs (Todo _ _)         = []
{-# COMPILE AGDA2HS stmtRegs #-}

regsIn : Block → List Reg
regsIn b = concatMap stmtRegs (bStmts b) ++ concatMap regsOf (termExprs (bTerm b))
{-# COMPILE AGDA2HS regsIn #-}

widthsOf : List Reg → NameMap W
widthsOf rs = fromListNM (map (λ r → (regName r , regW r)) rs)
{-# COMPILE AGDA2HS widthsOf #-}


entryOk : AddrMap SpAt → Integer → Bool
entryOk offs entry = maybe False (λ st → fst st == 0 && null (toListNM (snd st))) (lookupM entry offs)
{-# COMPILE AGDA2HS entryOk #-}

-- An address no block starts at (a jump out of the function, a tail call)
-- is reached at the entry's depth: the function jumped to is given the
-- stack pointer it would have been called with, which the step no longer
-- keeps up to date.
outAt : AddrMap SpAt → List Block → Integer → Bool
outAt offs bs x = isJust (lookupM x (byAddr bs)) || maybe False (λ st → fst st == 0) (lookupM x offs)
{-# COMPILE AGDA2HS outAt #-}

outsOk : AddrMap SpAt → List Block → Bool
outsOk offs bs = all (λ b → all (outAt offs bs) (succsOf (bTerm b))) bs
{-# COMPILE AGDA2HS outsOk #-}

-- A call's arguments: none is the depth's, which the step adds.
noSpArgs : Stmt → Bool
noSpArgs (Call _ _ args _) = all (λ g → not (regName g == "@sp")) (map argReg args)
noSpArgs (Assign _ _)      = True
noSpArgs (Store _ _)       = True
noSpArgs Ret               = True
noSpArgs (Goto _)          = True
noSpArgs (IfGoto _ _)      = True
noSpArgs (Switch _ _)      = True
noSpArgs (Intrinsic _)     = True
noSpArgs (Comment _)       = True
noSpArgs (Todo _ _)        = True
{-# COMPILE AGDA2HS noSpArgs #-}

argsOk : List Block → Bool
argsOk bs = all (λ b → all noSpArgs (bStmts b)) bs
{-# COMPILE AGDA2HS argsOk #-}

spOk : LiveCfg → SpCfg → Integer → AddrMap SpAt → List Block → Bool
spOk cfg sc entry offs bs =
  entryOk offs entry && (all (blockOk cfg sc (widthsOf (concatMap regsIn bs)) offs) bs && (outsOk offs bs && argsOk bs))
{-# COMPILE AGDA2HS spOk #-}

-- The step: checked, or the blocks as they were.
spRewrite : LiveCfg → SpCfg → Integer → AddrMap SpAt → List Block → Maybe (List Block)
spRewrite cfg sc entry offs bs =
  if spOk cfg sc entry offs bs then Just (map (rewriteBlock cfg sc offs) bs) else Nothing
{-# COMPILE AGDA2HS spRewrite #-}
