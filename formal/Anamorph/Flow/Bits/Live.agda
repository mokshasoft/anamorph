-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: COMPILE pragmas; formal/check.sh refuses what --safe would.)
--
-- Liveness by bits, and what is needed of no bit taken out. Of each
-- register that is live: all of it, or the bits of a mask; one needed of no
-- bit is not there. Backward, as Flow.Live does names, and as there what is
-- found is checked (validBits) before it is used.
--
-- It runs in the variables' file, where a name overlaps itself alone: a
-- write kills its own name, and no views are asked. What is live across a
-- call is live whole there: a call says of a register it keeps that it is
-- as it was, not that some of its bits are.
module Anamorph.Flow.Bits.Live where

open import Haskell.Prelude hiding (Eq)
open import Haskell.Data.Maybe using (fromMaybe; isJust)

open import Anamorph.Flow.Bits
open import Anamorph.Flow.Live using (callBefore; predMap; visits)
open import Anamorph.Flow.Target
open import Anamorph.Fuel using (Done; Fuel; More)
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim using (andI; eqI; leI; orI)
open import Anamorph.Prim.Names

LiveB : Set
LiveB = NameMap Ask
{-# COMPILE AGDA2HS LiveB #-}

-- ---------------------------------------------------------------------------
-- What is asked, ordered

noAsk : Ask → Bool
noAsk Every    = False
noAsk (Only m) = eqI m 0
{-# COMPILE AGDA2HS noAsk #-}

joinAsk : Ask → Ask → Ask
joinAsk Every    _        = Every
joinAsk (Only _) Every    = Every
joinAsk (Only m) (Only k) = Only (orI m k)
{-# COMPILE AGDA2HS joinAsk #-}

leAsk : Ask → Ask → Bool
leAsk _        Every    = True
leAsk Every    (Only _) = False
leAsk (Only m) (Only k) = eqI (andI m k) m
{-# COMPILE AGDA2HS leAsk #-}

askAt : String → LiveB → Ask
askAt n l = fromMaybe (Only 0) (lookupNM n l)
{-# COMPILE AGDA2HS askAt #-}

addAsk : String → Ask → LiveB → LiveB
addAsk n a l = if noAsk a then l else insertNM n (joinAsk a (askAt n l)) l
{-# COMPILE AGDA2HS addAsk #-}

addNeed : Need → LiveB → LiveB
addNeed ns l = foldr (λ q acc → addAsk (fst q) (Only (snd q)) acc) l ns
{-# COMPILE AGDA2HS addNeed #-}

-- All of each.
wholeS : NameSet → LiveB
wholeS s = fromSetNM Every s
{-# COMPILE AGDA2HS wholeS #-}

joinB : LiveB → LiveB → LiveB
joinB a b = foldr (λ q acc → addAsk (fst q) (snd q) acc) b (toListNM a)
{-# COMPILE AGDA2HS joinB #-}

leB : LiveB → LiveB → Bool
leB a b = all (λ q → leAsk (snd q) (askAt (fst q) b)) (toListNM a)
{-# COMPILE AGDA2HS leB #-}

-- ---------------------------------------------------------------------------
-- What is needed of no bit, taken out of an expression

noMem : Expr → Bool
noMem (Const _ _)   = True
noMem (RegE _)      = True
noMem (MemE _ _)    = False
noMem (Bin _ a b)   = noMem a && noMem b
noMem (Shift _ a b) = noMem a && noMem b
noMem (Rel _ a b)   = noMem a && noMem b
noMem (Logic _ a b) = noMem a && noMem b
noMem (Not a)       = noMem a
noMem (Un _ a)      = noMem a
noMem (ZExt _ a)    = noMem a
noMem (SExt _ a)    = noMem a
noMem (Trunc _ a)   = noMem a
noMem (Sel c a b)   = noMem c && noMem a && noMem b
noMem (Unk _ _)     = True
{-# COMPILE AGDA2HS noMem #-}

maskedBy : Maybe Integer → Integer → Bool
maskedBy (Just k) m = eqI (andI m k) 0
maskedBy Nothing  _ = False
{-# COMPILE AGDA2HS maskedBy #-}

-- The bits of m an expression has are 0, whatever its registers hold.
zeroOn : Expr → Integer → Bool
zeroOn (Const w k)       m = maskedBy (constAt (Const w k)) m
zeroOn (Bin And a b)     m = maskedBy (constAt b) m || zeroOn a m || zeroOn b m
zeroOn (Bin Or a b)      m = zeroOn a m && zeroOn b m
zeroOn (ZExt _ a)        m = zeroOn a (andI m (maskW (widthOf a)))
zeroOn _                 _ = False
{-# COMPILE AGDA2HS zeroOn #-}

-- An operand may go: nothing asked for is in it, and it reads no memory
-- (a device's may not be left unread).
idle : Expr → Integer → Bool
idle e m = zeroOn e m && noMem e
{-# COMPILE AGDA2HS idle #-}

-- `a | b`, of which the bits of m are asked, each operand as trimmed (they
-- are as wide as each other, as every expression here is typed).
trimOr : Integer → Expr → Expr → Expr → Expr → Expr
trimOr m a b ta tb =
  if idle b m then ta
  else if idle a m then tb
  else Bin Or ta tb
{-# COMPILE AGDA2HS trimOr #-}

-- `a & k`, where k has every bit that is asked: a.
trimAnd : Integer → Expr → Maybe Integer → Expr → Expr
trimAnd m ta (Just k) b = if eqI (andI m k) m then ta else Bin And ta b
trimAnd _ ta Nothing  b = Bin And ta b
{-# COMPILE AGDA2HS trimAnd #-}

trim : Expr → Ask → Expr
trim (Bin Or a b)  ask = trimOr (atW (widthOf a) ask) a b (trim a (Only (atW (widthOf a) ask))) (trim b (Only (atW (widthOf a) ask)))
trim (Bin And a b) ask = trimAnd (atW (widthOf a) ask) (trim a (Only (atW (widthOf a) ask))) (constAt b) b
trim (ZExt w a)    ask = ZExt w (trim a ask)
trim (Trunc w a)   ask = Trunc w (trim a (Only (andI (atW w ask) (maskW w))))
trim e             _   = e
{-# COMPILE AGDA2HS trim #-}

-- ---------------------------------------------------------------------------
-- One statement, backward

wholeE : List Expr → LiveB → LiveB
wholeE es l = foldr (λ e acc → addNeed (needs e Every) acc) l es
{-# COMPILE AGDA2HS wholeE #-}

-- No mask is negative; were one, all would be asked.
maskAsk : Ask → Ask
maskAsk Every    = Every
maskAsk (Only m) = if leI 0 m then Only m else Every
{-# COMPILE AGDA2HS maskAsk #-}

-- What is asked of what a register is given: what is live of it after, all
-- of it where it is a control register.
askSet : LiveCfg → Reg → LiveB → Ask
askSet cfg r l = if lcIO cfg (regName r) then Every else maskAsk (askAt (regName r) l)
{-# COMPILE AGDA2HS askSet #-}

setBits : Reg → Expr → Ask → List Stmt × LiveB → List Stmt × LiveB
setBits r e ask (acc , l) = (Assign r e ∷ acc , addNeed (needs e ask) (deleteNM (regName r) l))
{-# COMPILE AGDA2HS setBits #-}

stepB : LiveCfg → Stmt → List Stmt × LiveB → List Stmt × LiveB
stepB cfg (Assign r e) (acc , l) = setBits r (trim e (askSet cfg r l)) (askSet cfg r l) (acc , l)
stepB cfg (Call t c args rs) (acc , l) =
  ( Call t c args rs ∷ acc
  , wholeS (callBefore cfg c (differenceN (fromListN (keysNM l)) (fromListN (map (λ x → regName (resVar x)) rs))) t args) )
stepB cfg (Todo x ReadsAny)       (acc , l) = (Todo x ReadsAny ∷ acc , joinB (wholeS (lcAll cfg)) l)
stepB _   (Todo x (ReadsRegs rs)) (acc , l) = (Todo x (ReadsRegs rs) ∷ acc , joinB (wholeS (fromListN (map regName rs))) l)
stepB _   (Store a e)   (acc , l) = (Store a e ∷ acc , wholeE (a ∷ e ∷ []) l)
stepB _   (IfGoto c g)  (acc , l) = (IfGoto c g ∷ acc , wholeE (c ∷ []) l)
stepB _   (Switch e ts) (acc , l) = (Switch e ts ∷ acc , wholeE (e ∷ []) l)
stepB _   Ret           (acc , l) = (Ret ∷ acc , l)
stepB _   (Goto g)      (acc , l) = (Goto g ∷ acc , l)
stepB _   (Intrinsic x) (acc , l) = (Intrinsic x ∷ acc , l)
stepB _   (Comment x)   (acc , l) = (Comment x ∷ acc , l)
{-# COMPILE AGDA2HS stepB #-}

-- The statements trimmed, and what is live before them, from what is live
-- after.
backB : LiveCfg → LiveB → List Stmt → List Stmt × LiveB
backB _   end []       = ([] , end)
backB cfg end (s ∷ ss) = stepB cfg s (backB cfg end ss)
{-# COMPILE AGDA2HS backB #-}

-- ---------------------------------------------------------------------------
-- Every block

-- What a successor needs: all there is, where it is no block of the
-- function.
succB : LiveCfg → AddrMap Block → AddrMap LiveB → Integer → LiveB
succB cfg byA starts s = if memberM s byA then findWithDefaultM emptyNM s starts else wholeS (lcAll cfg)
{-# COMPILE AGDA2HS succB #-}

outB : LiveCfg → AddrMap Block → AddrMap LiveB → Term → LiveB
outB cfg _   _      (TRet xs) = wholeS (lcAtRet cfg xs)
outB cfg _   _      TEnd      = wholeS (lcAll cfg)
outB cfg byA starts t         = wholeE (termExprs t) (foldr (λ s acc → joinB (succB cfg byA starts s) acc) emptyNM (succsOf t))
{-# COMPILE AGDA2HS outB #-}

endB : AddrMap LiveB → Block → LiveB
endB lv b = findWithDefaultM emptyNM (bStart b) lv
{-# COMPILE AGDA2HS endB #-}

startB : LiveCfg → AddrMap LiveB → Block → LiveB
startB cfg lv b = snd (backB cfg (endB lv b) (bStmts b))
{-# COMPILE AGDA2HS startB #-}

startsB : LiveCfg → AddrMap LiveB → List Block → AddrMap LiveB
startsB cfg lv bs = fromListM (map (λ b → (bStart b , startB cfg lv b)) bs)
{-# COMPILE AGDA2HS startsB #-}

-- The worklist: a block whose end asks more than it was seen with is done
-- again, and those before it where its start then asks more.
known : Maybe LiveB → LiveB → Bool
known (Just x) y = leB y x
known Nothing  _ = False
{-# COMPILE AGDA2HS known #-}

mutual
  goB : LiveCfg → AddrMap Block → AddrMap (List Integer) → Fuel → AddrMap LiveB → AddrMap LiveB → AddrSet → AddrMap LiveB
  goB _   _   _      Done     ends _      _    = ends
  goB cfg byA before (More n) ends starts todo = goNextB cfg byA before n ends starts (maxViewA todo)

  goNextB : LiveCfg → AddrMap Block → AddrMap (List Integer) → Fuel → AddrMap LiveB → AddrMap LiveB
          → Maybe (Integer × AddrSet) → AddrMap LiveB
  goNextB _   _   _      _ ends _      Nothing           = ends
  goNextB cfg byA before n ends starts (Just (a , rest)) = goBlockB cfg byA before n ends starts a rest (lookupM a byA)

  goBlockB : LiveCfg → AddrMap Block → AddrMap (List Integer) → Fuel → AddrMap LiveB → AddrMap LiveB
           → Integer → AddrSet → Maybe Block → AddrMap LiveB
  goBlockB cfg byA before n ends starts _ rest Nothing  = goB cfg byA before n ends starts rest
  goBlockB cfg byA before n ends starts a rest (Just b) =
    goEndB cfg byA before n ends starts a rest b (outB cfg byA starts (bTerm b))

  goEndB : LiveCfg → AddrMap Block → AddrMap (List Integer) → Fuel → AddrMap LiveB → AddrMap LiveB
         → Integer → AddrSet → Block → LiveB → AddrMap LiveB
  goEndB cfg byA before n ends starts a rest b end =
    if isJust (lookupM a starts) && known (lookupM a ends) end
    then goB cfg byA before n ends starts rest
    else goStartB cfg byA before n (insertM a end ends) starts a rest (snd (backB cfg end (bStmts b)))

  goStartB : LiveCfg → AddrMap Block → AddrMap (List Integer) → Fuel → AddrMap LiveB → AddrMap LiveB
           → Integer → AddrSet → LiveB → AddrMap LiveB
  goStartB cfg byA before n ends starts a rest start =
    goB cfg byA before n ends (insertM a start starts)
        (if known (lookupM a starts) start then rest else unionA rest (fromListA (findWithDefaultM [] a before)))
{-# COMPILE AGDA2HS goB #-}
{-# COMPILE AGDA2HS goNextB #-}
{-# COMPILE AGDA2HS goBlockB #-}
{-# COMPILE AGDA2HS goEndB #-}
{-# COMPILE AGDA2HS goStartB #-}

-- What is live at the end of each block's statements, by bits.
liveBits : LiveCfg → List Block → AddrMap LiveB
liveBits cfg bs = goB cfg (byAddr bs) (predMap bs) visits emptyM emptyM (fromListA (map bStart bs))
{-# COMPILE AGDA2HS liveBits #-}

-- Is it a solution: each block's end holds what those after it need?
validBits : LiveCfg → List Block → AddrMap LiveB → Bool
validBits cfg bs lv = all (λ b → leB (outB cfg (byAddr bs) (startsB cfg lv bs) (bTerm b)) (endB lv b)) bs
{-# COMPILE AGDA2HS validBits #-}

trimBlock : LiveCfg → AddrMap LiveB → Block → Block
trimBlock cfg lv b = MkBlock (bStart b) (fst (backB cfg (endB lv b) (bStmts b))) (bTerm b)
{-# COMPILE AGDA2HS trimBlock #-}

trimWith : LiveCfg → List Block → AddrMap LiveB → List Block
trimWith cfg bs lv = if validBits cfg bs lv then map (trimBlock cfg lv) bs else bs
{-# COMPILE AGDA2HS trimWith #-}

-- What is needed of no bit taken out; where the liveness is no solution,
-- nothing.
trimBits : LiveCfg → List Block → List Block
trimBits cfg bs = trimWith cfg bs (liveBits cfg bs)
{-# COMPILE AGDA2HS trimBits #-}
