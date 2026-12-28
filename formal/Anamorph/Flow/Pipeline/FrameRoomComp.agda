-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- Link/Top.agda's roomS (room in a target's file for each slot a call of
-- a function of (1) passes), of the code's checks (plan 0.16, step 3's
-- link): the program's progRoomOk (Program.hs's progCheck) and each
-- function's slotsAt and machsNS (Decompile.hs), at the register files
-- of the model (Model/RegFile.agda, each function's of its versions).
-- RoomComp at the files of FrameRoom's RoomFits, its room-tab their room.
-- (cp: the memory cell's bits less one, Flow.Sem's Floats' cellP)

open import Data.Nat.Base using (ℕ; suc)
open import Data.Bool.Base using (Bool)

module Anamorph.Flow.Pipeline.FrameRoomComp (cp : ℕ) (dn : Bool) where

open import Haskell.Prelude using (List; Integer; String; Maybe; Just; True; _≡_)
import Haskell.Prelude as HP
import Haskell.Prim.Tuple as HT
open import Data.Integer.Base using (+_)
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names.Maps using (In)
open import Anamorph.Flow.Live using (LiveCfg; lcRegAt; lcSplit; lcParts; lcOverlaps)
open import Anamorph.Flow.Sem using (Floats)
open import Anamorph.Flow.Sem.Prog using (Func; Proto; pDown; Env; Conv)
open import Anamorph.Flow.Frame.Sp using (SpCfg)
open import Anamorph.Flow.Frame.Slots.Types using (Region; FrameIO)
open import Anamorph.Flow.Model using (Rows; rowsOk; splitOf; partsOf; overlapsOf; widthsOne)
import Anamorph.Flow.Frame.Slots.Room as SR
open import Anamorph.Flow.Pipeline.FrameRoom using (module RoomFits)
open import Anamorph.Flow.Frame.Slots.Link.Comp cp dn using (module SlotsComp)
open import Anamorph.Flow.Frame.Slots.Link.RoomComp cp dn using (module SlotsRoomComp)

module RoomS (cfg : LiveCfg) (rows : Rows) (machs : List Reg)
  (rok   : rowsOk (lcRegAt cfg) rows ≡ True)
  (split : ∀ n → lcSplit cfg n ≡ splitOf rows (lcRegAt cfg) n)
  (parts : ∀ n → lcParts cfg n ≡ partsOf rows n)
  (ov    : ∀ n → lcOverlaps cfg n ≡ overlapsOf rows n)
  (machs-all : ∀ n q → lcRegAt cfg n ≡ Just q → In q machs)
  (mach-named : ∀ n q → lcRegAt cfg n ≡ Just q → regName q ≡ n)
  -- each function's versions, the code's check of one width per name
  (vsOf : ℕ → List (List Block))
  (okW : ∀ tv → widthsOne (lcRegAt cfg) machs (vsOf tv) ≡ True)
  -- the program's tables (untrusted data) and the code's checks of them
  (tabs : List (Integer HP.× List (String HP.× Integer)))
  (sl : ∀ tv → SR.slotsAt (SR.tabOf tabs (+ tv)) machs (vsOf tv) ≡ True)
  (mn : SR.machsNS machs ≡ True)
  -- the program (as SlotsComp's)
  (F : Floats cp) (P : Proto) (pd : pDown P ≡ dn) (E : Env cp) (progP : List Func) (sc : SpCfg)
  (frOf : Func → HP.Maybe (List Region HT.× FrameIO)) (push : Conv → Integer) (ns : List String) where

  open RoomFits (+ suc cp) dn cfg rows machs rok split parts ov machs-all mach-named vsOf okW tabs sl mn using (RF; module At)
  open SlotsComp cfg F RF P pd E progP sc frOf push ns using (okP; fsP)
  open SlotsRoomComp cfg F RF P pd E progP sc frOf push ns using (module OkR)

  -- Top's roomS, where the program passes step 3's check and progRoomOk
  module Room (ok : okP ≡ True) (rokP : SR.progRoomOk (+ suc cp) dn tabs fsP ≡ True) where
    open OkR ok tabs rokP (λ tv cr sn big → At.room tv cr sn big) using (roomSite) public
