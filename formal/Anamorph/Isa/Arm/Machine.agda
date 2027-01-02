-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads modules agda2hs compiles; formal/check.sh refuses
-- what --safe would.)
--
-- How ARM runs a function's instructions, from address to address: what
-- Anamorph.Isa.Arm.Spec says of one, and where it goes. Of no configuration
-- of the IR and no world of its calls. What a call does is the callee's
-- (`Callees`).
--
-- Where a run ends. A `bx lr`, or a pop or an ldm with the pc, returns when
-- what it goes to is what lr was at the entry (`ra`); a run that comes to
-- one with another address goes there, and there is no `Walk` of it.
module Anamorph.Isa.Arm.Machine where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥)
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _^_)
open import Data.Product.Base using (∃; _×_; _,_)
open import Data.Sum.Base using (_⊎_)
import Haskell.Prim.Maybe as HM
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Anamorph.Flow.Sem using (Event)
open import Anamorph.IR.Stmt using (TRet)
open import Anamorph.Isa.Arm.Insn
open import Anamorph.Isa.Arm.Pieces using (atEnd)
open import Anamorph.Isa.Arm.Spec
open import Anamorph.Prim.Names.Maps using (In)

-- ---------------------------------------------------------------------------
-- The function's instructions, by the number of their word

record Word : Set where
  constructor word
  field
    num  : ℕ
    cond : Cond
    insn : Insn
open Word public

-- | Where it is, what it reads of the pc, and the next one's.
adr pcOf nxOf : Word → ℕ
adr w  = num w ℕ.* 4
pcOf w = num w ℕ.* 4 ℕ.+ 8
nxOf w = num w ℕ.* 4 ℕ.+ 4

-- | One instruction at each address, all in the lower 2^32, and proved.
record Listed (ws : List Word) : Set where
  field
    once  : ∀ {v w} → In v ws → In w ws → num v ≡ num w → v ≡ w
    low   : ∀ {w} → In w ws → pcOf w < 2 ^ 32
    good  : ∀ {w} → In w ws → Good (insn w)
open Listed

-- | What the machine's callees do, entered at an address in a state (lr
-- where they are to return to): how they return, and how they are cut.
record Callees : Set₁ where
  field
    Done : ℕ → State → List Event → State → Set
    Cut  : ℕ → State → List Event → Set
open Callees public

-- | Is it a return? A call?
Returns Calls : Insn → Set
Returns i = atEnd i ≡ HM.Just (TRet [])
Calls i   = ∃ λ o → i ≡ Link o

-- ---------------------------------------------------------------------------
-- Its runs

-- | How they end: returned, or cut.
data End : Set where
  home : State → End
  lost : End

module _ (C : Callees) (ws : List Word) where

  -- | ARM's steps, at an address: all but the returns and the calls that are
  -- taken.
  data StepA : ℤ → State → ℤ → State → Set where
    stepA : ∀ {w s} → In w ws → (Returns (insn w) ⊎ Calls (insn w) → holds (cond w) (fl s) ≡ false)
          → StepA (+ adr w) s (+ goes (pcOf w) (nxOf w) (cond w) (insn w) s) (step (pcOf w) (cond w) (insn w) s)

  -- | Runs of the instructions, with what their calls do, until they return
  -- to ra, or are cut, at a head or in a call.
  data Walk (ra : ℕ) (Hd : ℤ → Set) : ℤ → State → List Event → End → Set where
    stop : ∀ {a s} → Hd a → Walk ra Hd a s [] lost
    left : ∀ {w s} → In w ws → Returns (insn w) → holds (cond w) (fl s) ≡ true → lands (insn w) s ≡ ra
         → Walk ra Hd (+ adr w) s [] (home (exec (pcOf w) (insn w) s))
    go   : ∀ {a s a′ s′ e end} → StepA a s a′ s′ → Walk ra Hd a′ s′ e end → Walk ra Hd a s e end
    call : ∀ {w s o e s′ e′ end} → In w ws → insn w ≡ Link o → holds (cond w) (fl s) ≡ true
         → Done C (plus (pcOf w) o) (exec (pcOf w) (insn w) s) e s′ → Walk ra Hd (+ nxOf w) s′ e′ end → Walk ra Hd (+ adr w) s (e ++ e′) end
    gone : ∀ {w s o e} → In w ws → insn w ≡ Link o → holds (cond w) (fl s) ≡ true
         → Cut C (plus (pcOf w) o) (exec (pcOf w) (insn w) s) e → Walk ra Hd (+ adr w) s e lost

-- ---------------------------------------------------------------------------
-- A program's

-- | A function: the address of its entry, and its instructions.
record Fn : Set where
  constructor fn
  field
    entry : ℕ
    words : List Word
open Fn public

-- | The callees are the program's functions, run until they return to what
-- lr is at their entry, their own calls nested at most so deep. A call is
-- one if the stack pointer is in the stack (`Stack`), and if the callee
-- leaves what its convention says it does (`Keeps`, of its address): of one
-- that does not, and of a call out of the program, nothing is said. A run
-- may be cut where Hd says.
module Nested (fs : List Fn) (Hd : Fn → ℤ → Set) (Stack : ℕ → Bool) (Keeps : ℕ → State → State → Set) where

  callees : ℕ → Callees
  callees zero    = record { Done = λ _ _ _ _ → ⊥ ; Cut = λ _ _ _ → ⊥ }
  callees (suc n) = record
    { Done = λ t s e s′ → ∃ λ f → In f fs × entry f ≡ t × Stack (reg s SP) ≡ true
               × Walk (callees n) (words f) (reg s LR) (Hd f) (+ t) s e (home s′) × Keeps t s s′
    ; Cut  = λ t s e → ∃ λ f → In f fs × entry f ≡ t × Stack (reg s SP) ≡ true
               × Walk (callees n) (words f) (reg s LR) (Hd f) (+ t) s e lost }
