-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads modules agda2hs compiles; formal/check.sh refuses
-- what --safe would.)
--
-- The pieces of a function of ARM's instructions (Anamorph.Isa.Arm.Pieces),
-- and where its blocks begin. Of no world of calls.
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ)
open import Haskell.Prelude using (String)

open import Anamorph.IR.Expr using (Reg; W)
open import Anamorph.IR.Stmt using (Conv)

module Anamorph.Isa.Arm.Blocks (ov : String → List String) (tmp : ℕ → W → Reg) (cv : ℤ → Conv) where

import Haskell.Prelude as HP
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Anamorph.Isa.Arm.Machine using (Word; adr; pcOf; nxOf; cond; insn)
open import Anamorph.Isa.Arm.Pieces using (pieces)
open import Anamorph.Isa.Cut using (Piece; setOf; headsOf)
open import Anamorph.Prim.Names using (memberM)

piecesOf : Word → List Piece
piecesOf w = pieces cv ov tmp (+ adr w) (+ pcOf w) (+ nxOf w) (cond w) (insn w)

piecesAll : List Word → List Piece
piecesAll []       = []
piecesAll (w ∷ ws) = piecesOf w HP.++ piecesAll ws

-- | Where the blocks begin: at the entry, and where the pieces' ends go.
Heads : List Word → ℤ → ℤ → Set
Heads ws entry a = memberM a (setOf (entry ∷ headsOf (piecesAll ws))) ≡ HP.True
