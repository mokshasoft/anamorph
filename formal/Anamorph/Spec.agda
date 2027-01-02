-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- WHAT IS CLAIMED. This module and what it imports are all there is to
-- read to know what the theorem says: no pass and no proof is among them
-- (formal/check.sh's gate). The proof is Anamorph.Whole's `right`.
--
-- A program is the functions as they are lifted; its printed C, one tree of
-- statements for each function of the last version, and how each statement
-- and value of it is printed (`fp`).
--
-- `Claim.Holds`: seen by any caller of G, where Q holds of the call,
--   `done`  each call of the lifted program that returns is a run of the
--           printed C of the function called (`PDone`): the same events
--           (the calls out of the program and the device accesses, in
--           order), the same memory, and the same values given back; or it
--           is a call of a function that is not the program's;
--   `cut`   each run of it that is cut at any place is a run of the printed
--           C that is cut, with the same events: so what a program that
--           does not end makes seen, its C makes seen.
--
-- The words, and where each is said:
--   a register file, a state, a statement's run   Flow.Sem, Flow.Sem.Graph
--   a call: what it starts from and what it leaves Flow.Sem.Prog
--   the target: registers, convention, signatures Flow.Target
--   the same end                                  Flow.Sem.Ends
--   what C means, and the printed C's run         C.Int, C.Exec, C.Steps,
--                                                 C.Printed
-- What the theorem asks, and what is trusted: formal/TRUSTED.md.
module Anamorph.Spec where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (Σ; _×_)
open import Data.Sum.Base using (_⊎_)

open import Anamorph.C.Printed using (FunP; module PrintedProg)
open import Anamorph.C.Prog using (module CProg)
open import Anamorph.C.Tree using (CTree)
open import Anamorph.Flow.Sem using (Floats; RegFile; St; cut; done)
open import Anamorph.Flow.Sem.Ends using (Back; Good; SameEnd)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.Flow.Target using (LiveCfg)
open import Anamorph.IR.Expr using (Reg)
open import Anamorph.IR.Stmt using (Conv; Func)

module Claim {cp : ℕ} (F : Floats cp) (P : Proto) (E : Env cp)
  -- the lifted program, over the machine's registers
  (cfg : LiveCfg) (RFof : ℕ → RegFile cfg) (lifted : List Func)
  -- the last version, over its variables, and its C
  (cfgF : LiveCfg) (RFf : ℕ → RegFile cfgF) (last : List Func) (treeOf : Func → List CTree)
  (fp : ∀ n tv → FunP cfgF F (RFf tv) (CProg.callsC cfgF F RFf P E last treeOf n tv)) where
  open PrintedProg cfgF F RFf P E last treeOf fp using (PCut; PDone)

  record Holds (G : Good) (B : Back) (Q : ℕ → ℕ → ℕ → List Reg → List ℕ → Conv → St → Set) : Set where
    field
      right-done : ∀ n k {tv args avs c σ σ′ ev} → G k σ args avs → Q (suc n) k tv args avs c σ
                 → done (Prog.callsAt cfg F RFof P E lifted (suc n) k) tv args avs c σ σ′ ev
                 → Σ St (λ ρ′ → Prog.ExtDone cfgF F RFf P E last k tv args avs c σ ρ′ ev × SameEnd B c σ′ ρ′)
                   ⊎ PDone B n k tv args avs c σ σ′ ev
      right-cut  : ∀ n k {tv args avs c σ ev} → G k σ args avs → Q (suc n) k tv args avs c σ
                 → cut (Prog.callsAt cfg F RFof P E lifted (suc n) k) tv args avs c σ ev
                 → PCut n tv args avs c σ ev
