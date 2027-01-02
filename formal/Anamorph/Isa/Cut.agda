-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: COMPILE pragmas; formal/check.sh refuses what --safe would.)
--
-- Lifted instructions cut into blocks (core's CFG.hs, toBlocks). An
-- instruction runs into the one after it in the list only where that one
-- is its fall-through and no jump goes there; every address some block's
-- end goes to is a block's start, the fall-through of an instruction whose
-- next in the list is another one too (a branch into the middle of an
-- instruction: both run into the same code). A head with no instruction
-- gets a hole.
module Anamorph.Isa.Cut where

open import Haskell.Prelude hiding (Eq)
open import Haskell.Data.Maybe using (isNothing)

open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names using (AddrMap; fromListM; memberM)

-- | A lifted instruction, or a part of one: its address, the address it
-- runs on to, its statements, and its end if it is not that.
record Piece : Set where
  no-eta-equality
  pattern
  constructor MkPiece
  field
    pcAt    : Integer
    pcNext  : Integer
    pcStmts : List Stmt
    pcEnd   : Maybe Term
open Piece public
{-# COMPILE AGDA2HS Piece #-}

endOr : Integer → Maybe Term → Term
endOr n Nothing  = TFall n
endOr _ (Just t) = t
{-# COMPILE AGDA2HS endOr #-}

-- | The piece as a block of its own.
own : Piece → Block
own p = MkBlock (pcAt p) (pcStmts p) (endOr (pcNext p) (pcEnd p))
{-# COMPILE AGDA2HS own #-}

-- | Is the next in the list at n?
follows : Integer → List Piece → Bool
follows _ []      = False
follows n (q ∷ _) = n == pcAt q
{-# COMPILE AGDA2HS follows #-}

goesTo : Integer → Maybe Term → Bool → List Integer
goesTo _ (Just t) _     = succsOf t
goesTo _ Nothing  True  = []
goesTo n Nothing  False = n ∷ []
{-# COMPILE AGDA2HS goesTo #-}

-- | Where the ends go.
headsOf : List Piece → List Integer
headsOf []       = []
headsOf (p ∷ ps) = goesTo (pcNext p) (pcEnd p) (follows (pcNext p) ps) ++ headsOf ps
{-# COMPILE AGDA2HS headsOf #-}

setOf : List Integer → AddrMap Integer
setOf xs = fromListM (map (λ a → (a , a)) xs)
{-# COMPILE AGDA2HS setOf #-}

-- | The piece runs into the block at a.
joins : AddrMap Integer → Piece → Integer → Bool
joins m p a = isNothing (pcEnd p) && (pcNext p == a && not (memberM a m))
{-# COMPILE AGDA2HS joins #-}

glue : AddrMap Integer → Piece → List Block → List Block
glue _ p []       = own p ∷ []
glue m p (b ∷ bs) =
  if joins m p (bStart b) then MkBlock (pcAt p) (pcStmts p ++ bStmts b) (bTerm b) ∷ bs else own p ∷ b ∷ bs
{-# COMPILE AGDA2HS glue #-}

cutAt : AddrMap Integer → List Piece → List Block
cutAt _ []       = []
cutAt m (p ∷ ps) = glue m p (cutAt m ps)
{-# COMPILE AGDA2HS cutAt #-}

-- | A hole for each head that starts no block, by what a hole holds.
holesAt : (Integer → List Stmt) → List Integer → List Block → List Block
holesAt hole hs bs =
  map (λ a → MkBlock a (hole a) TEnd) (targetsOnce (filter (λ a → not (memberM a (setOf (map bStart bs)))) hs))
{-# COMPILE AGDA2HS holesAt #-}

cutBy : (Integer → List Stmt) → List Integer → List Block → List Block
cutBy hole hs bs = bs ++ holesAt hole hs bs
{-# COMPILE AGDA2HS cutBy #-}

-- | The function's blocks, from its entry and its pieces.
cut : (Integer → List Stmt) → Integer → List Piece → List Block
cut hole entry ps = cutBy hole (entry ∷ headsOf ps) (cutAt (setOf (entry ∷ headsOf ps)) ps)
{-# COMPILE AGDA2HS cut #-}
