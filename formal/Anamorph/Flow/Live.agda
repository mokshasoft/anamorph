-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: COMPILE pragmas; formal/check.sh refuses what --safe would.)
--
-- Liveness and dead-store elimination (core/Disasm/Decompile/Flow.hs's
-- LiveCfg, liveness, backBlock, expandLive, dse, liveIn, liveIns,
-- liveAfterCalls), clause for clause, compiled by agda2hs (plan 0.16,
-- section 3). What a function's parameters are, and which registers a call
-- returns, is decided here: the place with most bugs (`conv`).
--
-- Backward, over register names: reading r makes r live; writing r kills
-- the registers it wholly overwrites; a write is live when any register
-- overlapping it is. Unknown code makes everything live.
--
-- What differs from Flow.hs:
--  * The register model comes as functions (LiveCfg's lc fields), each what
--    Disasm.IR's of the same name gives; ioRead is asked of the expression
--    (the boundary lowers it).
--  * Fuel. expandLive and the parts of a register written whole recurse on
--    what they make, not on what they were given: they take a depth, one
--    more than there are rows of views (no register is split deeper). The
--    worklist of liveness takes a number of visits far above any seen; what
--    it gives is checked (validLive) before dse uses it, and where the check
--    fails dse leaves the code as it was. Without fuel, the same answers.
--  * A block address is an Integer.
module Anamorph.Flow.Live where

open import Haskell.Prelude hiding (Eq)

open import Anamorph.IR.Expr
open import Anamorph.IR.EvalI using (MachineI; bitsI)
open import Anamorph.Flow.FixCall using (paramRegsRd; Sigs)
open import Anamorph.IR.Simplify using (simplifyT; cnst; resize; Fuel; Done; More; dbl)
open import Anamorph.IR.Stmt
open import Anamorph.Prim using (addI; divI; pow2; eqI; leI)
open import Anamorph.Prim.Names
open import Haskell.Data.Maybe using (isJust; isNothing; mapMaybe)

record LiveCfg : Set where
  no-eta-equality
  constructor MkLiveCfg
  field
    lcOverlaps : String → List String   -- ^ rmOverlaps
    lcParts    : String → List String   -- ^ rmParts: what writing it wholly overwrites
    lcSplit    : String → List String   -- ^ rmSplit: the parts that exactly make it up
    lcRows     : List String            -- ^ the wholes of the views, in order
    lcRegAt    : String → Maybe Reg     -- ^ rmRegs
    lcIO       : String → Bool          -- ^ rmIO: a control register
    lcIoRead   : Expr → Bool            -- ^ ioRead of the expression lowered
    lcDrop     : Reg → Expr → Bool      -- ^ a dead write the pass may drop (framePass: frame addresses only)
    lcClobbers : Conv → List String     -- ^ callClobbers
    lcAll      : NameSet                -- ^ "everything": unknown code reads this
    lcAtRet    : List Arg → NameSet     -- ^ live at a return
    lcCallRd   : Expr → NameSet         -- ^ more a call to this target reads
    lcSigs     : Sigs     -- ^ each target's parameters, where it has a signature
    lcResults  : Expr → NameSet → List Reg  -- ^ results of a call used afterwards
    lcMachine  : MachineI               -- ^ the simplifier's
open LiveCfg public
{-# COMPILE AGDA2HS LiveCfg #-}

-- ---------------------------------------------------------------------------
-- A register that is exactly a pair of halves is live as its halves

countF : List String → Fuel
countF []       = Done
countF (_ ∷ xs) = More (countF xs)
{-# COMPILE AGDA2HS countF #-}

-- One more than there are rows: how deep a register can be split.
depth : LiveCfg → Fuel
depth cfg = More (countF (lcRows cfg))
{-# COMPILE AGDA2HS depth #-}

mutual
  expandF : LiveCfg → Fuel → NameSet → NameSet
  expandF _   Done    live = live
  expandF cfg (More n) live = foldl (wholeF cfg n) live (lcRows cfg)

  wholeF : LiveCfg → Fuel → NameSet → String → NameSet
  wholeF cfg n l r = wholeOf cfg n l r (lcSplit cfg r)

  wholeOf : LiveCfg → Fuel → NameSet → String → List String → NameSet
  wholeOf _   _ l _ []       = l
  wholeOf cfg n l r (h ∷ hs) =
    if memberN r l then unionN (deleteN r l) (expandF cfg n (fromListN (h ∷ hs))) else l
{-# COMPILE AGDA2HS expandF #-}
{-# COMPILE AGDA2HS wholeF #-}
{-# COMPILE AGDA2HS wholeOf #-}

expandLive : LiveCfg → NameSet → NameSet
expandLive cfg live = expandF cfg (depth cfg) live
{-# COMPILE AGDA2HS expandLive #-}

-- ---------------------------------------------------------------------------
-- One statement, backward

killAll : LiveCfg → NameSet → List String → NameSet
killAll cfg live rs = foldr (λ r l → foldr deleteN l (lcParts cfg r)) live rs
{-# COMPILE AGDA2HS killAll #-}

readsE : LiveCfg → List Expr → NameSet
readsE cfg es = expandLive cfg (fromListN (concatMap namesE es))
{-# COMPILE AGDA2HS readsE #-}

anyLive : NameSet → List String → Bool
anyLive live xs = any (λ x → memberN x live) xs
{-# COMPILE AGDA2HS anyLive #-}

-- Of a register copied whole (or changed bit by bit) of which only some
-- parts are needed, those are copied: each part depends on the same part of
-- what it is made of.
isLogic : BinOp → Bool
isLogic And = True
isLogic Or  = True
isLogic Xor = True
isLogic Add = False
isLogic Sub = False
isLogic Mul = False
isLogic UDiv = False
isLogic UMod = False
isLogic SDiv = False
isLogic SMod = False
isLogic UMulHi = False
isLogic SMulHi = False
isLogic (Fp _) = False
{-# COMPILE AGDA2HS isLogic #-}

isInv : UnOp → Bool
isInv Inv = True
isInv Neg = False
isInv Popcnt = False
isInv Ctz = False
isInv Clz = False
isInv Sat32 = False
isInv (FpTo _) = False
{-# COMPILE AGDA2HS isInv #-}

bitwise : Expr → Bool
bitwise (RegE _)      = True
bitwise (Const _ _)   = True
bitwise (Bin op a b)  = isLogic op && bitwise a && bitwise b
bitwise (Un op a)     = isInv op && bitwise a
bitwise (MemE _ _)    = False
bitwise (Shift _ _ _) = False
bitwise (Rel _ _ _)   = False
bitwise (Logic _ _ _) = False
bitwise (Not _)       = False
bitwise (ZExt _ _)    = False
bitwise (SExt _ _)    = False
bitwise (Trunc _ _)   = False
bitwise (Sel _ _ _)   = False
bitwise (Unk _ _)     = False
{-# COMPILE AGDA2HS bitwise #-}

-- The parts that make up a register, each with its lowest bit.
partRegs : LiveCfg → Reg → List Reg
partRegs cfg r = mapMaybe (lcRegAt cfg) (lcSplit cfg (regName r))
{-# COMPILE AGDA2HS partRegs #-}

partsAt : LiveCfg → Reg → List (Integer × Reg)
partsAt cfg r = zip (scanl addI 0 (map (λ p → bitsI (regW p)) (partRegs cfg r))) (partRegs cfg r)
{-# COMPILE AGDA2HS partsAt #-}

lookupOff : Integer → List (Integer × Reg) → Maybe Reg
lookupOff _ []             = Nothing
lookupOff o ((k , p) ∷ ps) = if eqI o k then Just p else lookupOff o ps
{-# COMPILE AGDA2HS lookupOff #-}

-- The part at offset o and width w of what an expression gives.
partRest : W → Integer → Expr → Expr
partRest w o e = resize w (if eqI o 0 then e else Shift Shr e (cnst W8 o))
{-# COMPILE AGDA2HS partRest #-}

partReg : LiveCfg → W → Integer → Reg → Maybe Reg → Expr
partReg _   w o r (Just p) = if eqW (regW p) w then RegE p else partRest w o (RegE r)
partReg _   w o r Nothing  = partRest w o (RegE r)
{-# COMPILE AGDA2HS partReg #-}

partOf : LiveCfg → W → Integer → Expr → Expr
partOf _   w o (Const _ k)   = cnst w (divI k (pow2 o))
partOf cfg w o (Bin op a b)  = Bin op (partOf cfg w o a) (partOf cfg w o b)
partOf cfg w o (Un op a)     = Un op (partOf cfg w o a)
partOf cfg w o (RegE r)      = partReg cfg w o r (lookupOff o (partsAt cfg r))
partOf _   w o (MemE v a)    = partRest w o (MemE v a)
partOf _   w o (Shift s a b) = partRest w o (Shift s a b)
partOf _   w o (Rel s a b)   = partRest w o (Rel s a b)
partOf _   w o (Logic s a b) = partRest w o (Logic s a b)
partOf _   w o (Not a)       = partRest w o (Not a)
partOf _   w o (ZExt v a)    = partRest w o (ZExt v a)
partOf _   w o (SExt v a)    = partRest w o (SExt v a)
partOf _   w o (Trunc v a)   = partRest w o (Trunc v a)
partOf _   w o (Sel c a b)   = partRest w o (Sel c a b)
partOf _   w o (Unk v t)     = partRest w o (Unk v t)
{-# COMPILE AGDA2HS partOf #-}

neededParts : LiveCfg → Reg → NameSet → List (Integer × Reg)
neededParts cfg r live = filter (λ q → memberN (regName (snd q)) live) (partsAt cfg r)
{-# COMPILE AGDA2HS neededParts #-}

partStmt : LiveCfg → Expr → Integer × Reg → Stmt
partStmt cfg e q = Assign (snd q) (simplifyT (lcMachine cfg) (partOf cfg (regW (snd q)) (fst q) e))
{-# COMPILE AGDA2HS partStmt #-}

-- What is checked of the parts before they are written in place of the
-- whole (Anamorph.Flow.Live.Parts proves them so): each lies within the
-- register; of what overlaps the register or a part, only the parts written
-- are live; and no part's write changes a part written before it, or what a
-- part written after it reads.
partNames : List (Integer × Reg) → List String
partNames qs = map (λ q → regName (snd q)) qs
{-# COMPILE AGDA2HS partNames #-}

fitsOK : Reg → List (Integer × Reg) → Bool
fitsOK r qs = all (λ q → leI (addI (fst q) (bitsI (regW (snd q)))) (bitsI (regW r))) qs
{-# COMPILE AGDA2HS fitsOK #-}

liveOK : LiveCfg → Reg → List (Integer × Reg) → NameSet → Bool
liveOK cfg r qs live =
  all (λ n → not (memberN n live) || elem n (partNames qs))
      (lcOverlaps cfg (regName r) ++ concatMap (λ q → lcOverlaps cfg (regName (snd q))) qs)
{-# COMPILE AGDA2HS liveOK #-}

clearOf : LiveCfg → Expr → Integer × Reg → Integer × Reg → Bool
clearOf cfg e q q2 =
  not (elem (regName (snd q)) (lcOverlaps cfg (regName (snd q2))))
  && all (λ n → not (elem n (lcOverlaps cfg (regName (snd q))))) (stmtNames (partStmt cfg e q2))
{-# COMPILE AGDA2HS clearOf #-}

orderOK : LiveCfg → Expr → List (Integer × Reg) → Bool
orderOK _   _ []       = True
orderOK cfg e (q ∷ qs) = all (clearOf cfg e q) qs && orderOK cfg e qs
{-# COMPILE AGDA2HS orderOK #-}

partsOK : LiveCfg → Reg → Expr → NameSet → List (Integer × Reg) → Bool
partsOK cfg r e live qs = fitsOK r qs && liveOK cfg r qs live && orderOK cfg e qs
{-# COMPILE AGDA2HS partsOK #-}

usedParts : LiveCfg → Reg → Expr → NameSet → Maybe (List Stmt)
usedParts cfg r e live =
  if null (neededParts cfg r live) || length (neededParts cfg r live) == length (partsAt cfg r) || not (bitwise e)
     || not (partsOK cfg r e live (neededParts cfg r live))
  then Nothing
  else Just (map (partStmt cfg e) (neededParts cfg r live))
{-# COMPILE AGDA2HS usedParts #-}

-- A write nothing reads, of no control register, reading no device.
deadSet : LiveCfg → NameSet → Reg → Expr → Bool
deadSet cfg live r e =
  not (anyLive live (lcOverlaps cfg (regName r))) && not (lcIoRead cfg e) && not (lcIO cfg (regName r)) && lcDrop cfg r e
{-# COMPILE AGDA2HS deadSet #-}

-- A result that gives a register to itself (the same register, as wide).
selfRes : Res → Bool
selfRes x = regName (resReg x) == regName (resVar x) && eqW (regW (resReg x)) (regW (resVar x))
{-# COMPILE AGDA2HS selfRes #-}

-- A result is kept where its variable is live, but one that gives a
-- machine register to itself: those are made again from what is live
-- (`lcResults`). (A result on the stack, its register no machine register,
-- or a machine register given to another variable, is kept.)
keptRes : LiveCfg → NameSet → Res → Bool
keptRes cfg live x =
  (isNothing (lcRegAt cfg (regName (resReg x))) || not (selfRes x))
  && anyLive live (lcOverlaps cfg (regName (resVar x)))
{-# COMPILE AGDA2HS keptRes #-}

-- What is live before a call: a helper with its own convention (C28x
-- FFC) may read any machine register and need not change any, and reads
-- its target and its arguments as any call does (a slot argument's
-- variable, framePass's step 3: not a machine register); the calling
-- convention's call reads its target, its arguments, the slots of its stack
-- arguments, and kills what it may change.
-- The parameters a call gives its callee that the annotation does not:
-- each its register at the call (Flow.FixCall, the call rule).
paramsRd : LiveCfg → Expr → List Arg → NameSet
paramsRd cfg t args = fromListN (map regName (paramRegsRd (lcSigs cfg) t args))
{-# COMPILE AGDA2HS paramsRd #-}

-- What a call reads besides its target and its arguments' expressions.
callExtra : LiveCfg → Expr → List Arg → NameSet
callExtra cfg t args = unionN (lcCallRd cfg t) (paramsRd cfg t args)
{-# COMPILE AGDA2HS callExtra #-}

callBefore : LiveCfg → Conv → NameSet → Expr → List Arg → NameSet
callBefore cfg (Own _) after t args =
  unionsN (after ∷ readsE cfg (t ∷ map argVal args) ∷ expandLive cfg (unionN (lcAll cfg) (paramsRd cfg t args)) ∷ [])
callBefore cfg (Std ks) after t args =
  unionsN (killAll cfg after (lcClobbers cfg (Std ks))
           ∷ readsE cfg (t ∷ map argVal args)
           ∷ expandLive cfg (callExtra cfg t args) ∷ [])
{-# COMPILE AGDA2HS callBefore #-}

stepCall : LiveCfg → Expr → Conv → List Arg → List Res → List Stmt × NameSet → List Stmt × NameSet
stepCall cfg t c args was (acc , live) =
  ( Call t c args (map (λ r → MkRes r r) (lcResults cfg t live) ++ filter (keptRes cfg live) was) ∷ acc
  , callBefore cfg c (differenceN live (fromListN (map (λ x → regName (resVar x)) was))) t args )
{-# COMPILE AGDA2HS stepCall #-}

stepRead : LiveCfg → Stmt → List Stmt × NameSet → List Stmt × NameSet
stepRead cfg s (acc , live) = (s ∷ acc , unionN live (expandLive cfg (fromListN (stmtNames s))))
{-# COMPILE AGDA2HS stepRead #-}

stepKept : LiveCfg → Reg → Expr → List Stmt × NameSet → List Stmt × NameSet
stepKept cfg r e (acc , live) = (Assign r e ∷ acc , unionN (readsE cfg (e ∷ [])) (killAll cfg live (regName r ∷ [])))
{-# COMPILE AGDA2HS stepKept #-}

-- A write split into its used parts drops the others: only where the
-- pass may drop the write.
usedIf : LiveCfg → Reg → Expr → NameSet → Maybe (List Stmt)
usedIf cfg r e live = if lcDrop cfg r e then usedParts cfg r e live else Nothing
{-# COMPILE AGDA2HS usedIf #-}

mutual
  step : LiveCfg → Fuel → Stmt → List Stmt × NameSet → List Stmt × NameSet
  step cfg n (Assign r e)            al = stepSet cfg n r e al
  step cfg _ (Call t c args was)     al = stepCall cfg t c args was al
  step cfg _ (Todo x (ReadsRegs rs)) (acc , live) =
    (Todo x (ReadsRegs rs) ∷ acc , unionN live (expandLive cfg (fromListN (map regName rs))))
  step cfg _ (Todo x ReadsAny)       (acc , live) =
    (Todo x ReadsAny ∷ acc , unionN live (expandLive cfg (lcAll cfg)))
  step cfg _ (Store a e)             al = stepRead cfg (Store a e) al
  step cfg _ Ret                     al = stepRead cfg Ret al
  step cfg _ (Goto g)                al = stepRead cfg (Goto g) al
  step cfg _ (IfGoto c g)            al = stepRead cfg (IfGoto c g) al
  step cfg _ (Switch e ts)           al = stepRead cfg (Switch e ts) al
  step cfg _ (Intrinsic x)           al = stepRead cfg (Intrinsic x) al
  step cfg _ (Comment x)             al = stepRead cfg (Comment x) al

  stepSet : LiveCfg → Fuel → Reg → Expr → List Stmt × NameSet → List Stmt × NameSet
  stepSet cfg n r e (acc , live) =
    if deadSet cfg live r e then (acc , live) else stepParts cfg n r e (acc , live)

  stepParts : LiveCfg → Fuel → Reg → Expr → List Stmt × NameSet → List Stmt × NameSet
  stepParts cfg Done    r e al           = stepKept cfg r e al
  stepParts cfg (More n) r e (acc , live) = stepUsed cfg n r e (usedIf cfg r e live) (acc , live)

  stepUsed : LiveCfg → Fuel → Reg → Expr → Maybe (List Stmt) → List Stmt × NameSet → List Stmt × NameSet
  stepUsed cfg _ r e Nothing   al = stepKept cfg r e al
  stepUsed cfg n _ _ (Just ss) al = stepAll cfg n ss al

  stepAll : LiveCfg → Fuel → List Stmt → List Stmt × NameSet → List Stmt × NameSet
  stepAll _   _ []       al = al
  stepAll cfg n (s ∷ ss) al = step cfg n s (stepAll cfg n ss al)
{-# COMPILE AGDA2HS step #-}
{-# COMPILE AGDA2HS stepSet #-}
{-# COMPILE AGDA2HS stepParts #-}
{-# COMPILE AGDA2HS stepUsed #-}
{-# COMPILE AGDA2HS stepAll #-}

-- The statements kept (calls with the results read after them), and what
-- is live before them, from what is live after.
backBlock : LiveCfg → NameSet → List Stmt → List Stmt × NameSet
backBlock cfg liveEnd ss = stepAll cfg (depth cfg) ss ([] , expandLive cfg liveEnd)
{-# COMPILE AGDA2HS backBlock #-}

-- ---------------------------------------------------------------------------
-- Every block

byAddr : List Block → AddrMap Block
byAddr bs = fromListM (map (λ b → (bStart b , b)) bs)
{-# COMPILE AGDA2HS byAddr #-}

predMap : List Block → AddrMap (List Integer)
predMap bs = fromListWithM _++_ (concatMap (λ b → map (λ s → (s , bStart b ∷ [])) (succsOf (bTerm b))) bs)
{-# COMPILE AGDA2HS predMap #-}

-- What a successor needs: what is live at its start, or everything where
-- it is no block of the function.
succNeeds : LiveCfg → AddrMap Block → AddrMap NameSet → Integer → NameSet
succNeeds cfg byA starts s = if memberM s byA then findWithDefaultM emptyN s starts else lcAll cfg
{-# COMPILE AGDA2HS succNeeds #-}

outGo : LiveCfg → AddrMap Block → AddrMap NameSet → Term → NameSet
outGo cfg byA starts t = unionsN (fromListN (termNames t) ∷ map (succNeeds cfg byA starts) (succsOf t))
{-# COMPILE AGDA2HS outGo #-}

outRaw : LiveCfg → AddrMap Block → AddrMap NameSet → Term → NameSet
outRaw cfg _   _      (TRet rs)       = lcAtRet cfg rs
outRaw cfg _   _      TEnd            = lcAll cfg
outRaw cfg byA starts (TFall n)       = outGo cfg byA starts (TFall n)
outRaw cfg byA starts (TGoto g)       = outGo cfg byA starts (TGoto g)
outRaw cfg byA starts (TIf c g n)     = outGo cfg byA starts (TIf c g n)
outRaw cfg byA starts (TSwitch e ts)  = outGo cfg byA starts (TSwitch e ts)
{-# COMPILE AGDA2HS outRaw #-}

-- What is live at a block's end, from what is live at the starts of
-- those after it.
outOf : LiveCfg → AddrMap Block → AddrMap NameSet → Block → NameSet
outOf cfg byA starts b = expandLive cfg (outRaw cfg byA starts (bTerm b))
{-# COMPILE AGDA2HS outOf #-}

sameAs : Maybe NameSet → NameSet → Bool
sameAs (Just x) y = eqN x y
sameAs Nothing  _ = False
{-# COMPILE AGDA2HS sameAs #-}

-- What is live at each block's end and at its start, and the blocks to look
-- at (again): those before one whose start has changed. The last one
-- first, as most of what comes after a block is behind it.
mutual
  goLive : LiveCfg → AddrMap Block → AddrMap (List Integer) → Fuel
         → AddrMap NameSet → AddrMap NameSet → AddrSet → AddrMap NameSet
  goLive _   _   _      Done    ends _      _    = ends
  goLive cfg byA before (More n) ends starts todo = goNext cfg byA before n ends starts (maxViewA todo)

  goNext : LiveCfg → AddrMap Block → AddrMap (List Integer) → Fuel
         → AddrMap NameSet → AddrMap NameSet → Maybe (Integer × AddrSet) → AddrMap NameSet
  goNext _   _   _      _ ends _      Nothing           = ends
  goNext cfg byA before n ends starts (Just (a , rest)) = goBlock cfg byA before n ends starts a rest (lookupM a byA)

  goBlock : LiveCfg → AddrMap Block → AddrMap (List Integer) → Fuel
          → AddrMap NameSet → AddrMap NameSet → Integer → AddrSet → Maybe Block → AddrMap NameSet
  goBlock cfg byA before n ends starts _ rest Nothing  = goLive cfg byA before n ends starts rest
  goBlock cfg byA before n ends starts a rest (Just b) = goEnd cfg byA before n ends starts a rest b (outOf cfg byA starts b)

  goEnd : LiveCfg → AddrMap Block → AddrMap (List Integer) → Fuel
        → AddrMap NameSet → AddrMap NameSet → Integer → AddrSet → Block → NameSet → AddrMap NameSet
  goEnd cfg byA before n ends starts a rest b end =
    goVisit cfg byA before n ends starts a rest end (snd (backBlock cfg end (bStmts b)))

  goVisit : LiveCfg → AddrMap Block → AddrMap (List Integer) → Fuel
          → AddrMap NameSet → AddrMap NameSet → Integer → AddrSet → NameSet → NameSet → AddrMap NameSet
  goVisit cfg byA before n ends starts a rest end start =
    if isJust (lookupM a starts) && sameAs (lookupM a ends) end
    then goLive cfg byA before n ends starts rest
    else goLive cfg byA before n (insertM a end ends) (insertM a start starts)
                (if sameAs (lookupM a starts) start then rest
                 else unionA rest (fromListA (findWithDefaultM [] a before)))
{-# COMPILE AGDA2HS goLive #-}
{-# COMPILE AGDA2HS goNext #-}
{-# COMPILE AGDA2HS goBlock #-}
{-# COMPILE AGDA2HS goEnd #-}
{-# COMPILE AGDA2HS goVisit #-}

-- Visits of the worklist, far above any seen.
visits : Fuel
visits = dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (More Done)))))))))))))))))))))))))))
{-# COMPILE AGDA2HS visits #-}

-- Live registers at the end of each block's statements.
liveness : LiveCfg → List Block → AddrMap NameSet
liveness cfg bs =
  goLive cfg (byAddr bs) (predMap bs) visits
         (fromListM (map (λ b → (bStart b , emptyN)) bs)) emptyM (fromListA (map bStart bs))
{-# COMPILE AGDA2HS liveness #-}

-- What is live at a block's start, by what is live at its end.
startOf : LiveCfg → AddrMap NameSet → Block → NameSet
startOf cfg lv b = snd (backBlock cfg (findWithDefaultM emptyN (bStart b) lv) (bStmts b))
{-# COMPILE AGDA2HS startOf #-}

startsOf : LiveCfg → AddrMap NameSet → List Block → AddrMap NameSet
startsOf cfg lv bs = fromListM (map (λ b → (bStart b , startOf cfg lv b)) bs)
{-# COMPILE AGDA2HS startsOf #-}

-- Is it a solution: each block's end holds what those after it need?
validWith : LiveCfg → AddrMap Block → AddrMap NameSet → AddrMap NameSet → List Block → Bool
validWith cfg byA starts lv bs =
  all (λ b → subsetN (outOf cfg byA starts b) (findWithDefaultM emptyN (bStart b) lv)) bs
{-# COMPILE AGDA2HS validWith #-}

validLive : LiveCfg → List Block → AddrMap NameSet → Bool
validLive cfg bs lv = validWith cfg (byAddr bs) (startsOf cfg lv bs) lv bs
{-# COMPILE AGDA2HS validLive #-}

-- Registers live on entry to the function.
liveInOf : LiveCfg → List Block → List Block → NameSet
liveInOf _   _  []      = emptyN
liveInOf cfg bs (b ∷ _) = startOf cfg (liveness cfg bs) b
{-# COMPILE AGDA2HS liveInOf #-}

liveIn : LiveCfg → Integer → List Block → NameSet
liveIn cfg entry bs = liveInOf cfg bs (filter (λ b → bStart b == entry) bs)
{-# COMPILE AGDA2HS liveIn #-}

-- Live registers on entry to each block.
liveIns : LiveCfg → List Block → AddrMap NameSet
liveIns cfg bs = startsOf cfg (liveness cfg bs) bs
{-# COMPILE AGDA2HS liveIns #-}

dseWith : LiveCfg → AddrMap NameSet → Block → Block
dseWith cfg lv b = MkBlock (bStart b) (fst (backBlock cfg (findWithDefaultM emptyN (bStart b) lv) (bStmts b))) (bTerm b)
{-# COMPILE AGDA2HS dseWith #-}

-- Drop dead register writes and record which call results are used; where
-- liveness is no solution, nothing.
dseFrom : LiveCfg → List Block → AddrMap NameSet → List Block
dseFrom cfg bs lv = if validLive cfg bs lv then map (dseWith cfg lv) bs else bs
{-# COMPILE AGDA2HS dseFrom #-}

dse : LiveCfg → List Block → List Block
dse cfg bs = dseFrom cfg bs (liveness cfg bs)
{-# COMPILE AGDA2HS dse #-}

-- Each call, with the registers live right after it.
callsAfter : LiveCfg → NameSet → List Stmt → List (Stmt × NameSet)
callsAfter _   _   []                       = []
callsAfter cfg end (Call t c xs rs ∷ rest) = (Call t c xs rs , snd (backBlock cfg end rest)) ∷ callsAfter cfg end rest
callsAfter cfg end (Assign _ _ ∷ rest)     = callsAfter cfg end rest
callsAfter cfg end (Store _ _ ∷ rest)      = callsAfter cfg end rest
callsAfter cfg end (Ret ∷ rest)            = callsAfter cfg end rest
callsAfter cfg end (Goto _ ∷ rest)         = callsAfter cfg end rest
callsAfter cfg end (IfGoto _ _ ∷ rest)     = callsAfter cfg end rest
callsAfter cfg end (Switch _ _ ∷ rest)    = callsAfter cfg end rest
callsAfter cfg end (Intrinsic _ ∷ rest)    = callsAfter cfg end rest
callsAfter cfg end (Comment _ ∷ rest)      = callsAfter cfg end rest
callsAfter cfg end (Todo _ _ ∷ rest)       = callsAfter cfg end rest
{-# COMPILE AGDA2HS callsAfter #-}

callsAfterAll : LiveCfg → AddrMap NameSet → List Block → List (Stmt × NameSet)
callsAfterAll cfg lv bs = concatMap (λ b → callsAfter cfg (findWithDefaultM emptyN (bStart b) lv) (bStmts b)) bs
{-# COMPILE AGDA2HS callsAfterAll #-}

liveAfterCalls : LiveCfg → List Block → List (Stmt × NameSet)
liveAfterCalls cfg bs = callsAfterAll cfg (liveness cfg bs) bs
{-# COMPILE AGDA2HS liveAfterCalls #-}
