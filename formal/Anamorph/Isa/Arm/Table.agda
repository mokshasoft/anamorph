-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads modules agda2hs compiles; formal/check.sh refuses
-- what --safe would.)
--
-- ARM's table (Anamorph.Isa.State): the core registers but the pc, and the
-- flags as the lifter keeps them, each with its value in the machine's
-- state. Of no configuration, and no world of calls.
module Anamorph.Isa.Arm.Table where

open import Data.List.Base using (List; []; _∷_; map; _++_)

open import Anamorph.Isa.Arm.Insn
open import Anamorph.Isa.Arm.Lift
open import Anamorph.Isa.Arm.Spec
open import Anamorph.Isa.Op
open import Anamorph.Isa.Place
open import Anamorph.Word using (bit)

rowR : Rn → Place State
rowR n = _reads_ (core n) (λ s → reg s n)

rowEQ rowCS rowMI rowVS rowHI rowLT rowLE : Place State
rowEQ = _reads_ (ccEQ) (λ s → bit (Z (fl s)))
rowCS = _reads_ (ccCS) (λ s → bit (C (fl s)))
rowMI = _reads_ (ccMI) (λ s → bit (N (fl s)))
rowVS = _reads_ (ccVS) (λ s → bit (V (fl s)))
rowHI = _reads_ (ccHI) (λ s → bit (higherC (fl s)))
rowLT = _reads_ (ccLT) (λ s → bit (less (fl s)))
rowLE = _reads_ (ccLE) (λ s → bit (lessEq (fl s)))

cores : List Rn
cores = R0 ∷ R1 ∷ R2 ∷ R3 ∷ R4 ∷ R5 ∷ R6 ∷ R7 ∷ R8 ∷ R9 ∷ R10 ∷ R11 ∷ R12 ∷ SP ∷ LR ∷ []

flagRows rows : List (Place State)
flagRows = rowEQ ∷ rowCS ∷ rowMI ∷ rowVS ∷ rowHI ∷ rowLT ∷ rowLE ∷ []
rows = map rowR cores ++ flagRows
