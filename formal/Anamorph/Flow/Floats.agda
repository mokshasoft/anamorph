-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The floats defined once (plan 0.16, section 3, item 6): the semantics'
-- float operations are the simplifier's (`floatsOf`), each result at its
-- width (`guardI`: the machine the code folds constants with is the
-- guarded one), so that they agree is a theorem (`floats-agree`), and so
-- is each result's range. What is left of FloatsOK is the float laws
-- (FloatLaws: a NaN compares false, a comparison at 32 and 64 bits has an
-- answer), of the float operations themselves: the ISA's floats, trusted.
module Anamorph.Flow.Floats where

open import Haskell.Prelude hiding (Eq; _<_)
open import Data.Maybe.Base using (just; nothing) renaming (Maybe to MaybeS)
open import Data.Nat.Base using (ℕ; _<_; _^_)
open import Data.Integer.Base using (ℤ; +_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)
import Haskell.Prim.Maybe as HM

open import Anamorph.IR.Expr
open import Anamorph.IR.Eval using (Machine)
open import Anamorph.IR.EvalI using (MachineI; regI; byteI; fpArithI; fpRelI; fpFunI; mod2I; atWidth; guardI) public
open import Anamorph.IR.EvalI.Model using (hs; hsB; mod2I-ok)
open import Anamorph.IR.EvalI.Closed using (FloatsAgree)
open import Anamorph.IR.Simplify.Value.Laws using (FloatLaws)
open import Anamorph.Word using (mod2)
open import Anamorph.Word.Laws using (mod2-<)
open import Anamorph.Word.Arith using (mod2-mod2)
open import Anamorph.Flow.Live using (LiveCfg; lcMachine)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Sem using (Floats; St; mach)

-- ---------------------------------------------------------------------------
-- The semantics' floats: the machine's

natOf : ℕ → Maybe ℤ → MaybeS ℕ
natOf w Nothing  = nothing
natOf w (Just z) = just (mod2 w z)

boolOf : Maybe Bool → MaybeS Bool
boolOf Nothing  = nothing
boolOf (Just b) = just b

natOf-< : ∀ w (m : Maybe ℤ) {r} → natOf w m ≡ just r → r < 2 ^ w
natOf-< w (Just z) refl = mod2-< w z

-- (cp: the memory's cell, its bits less one)
floatsOf : ∀ cp → MachineI → Floats cp
floatsOf cp m = record
  { fpArith   = λ o w x y → natOf w (fpArithI m o (+ w) (+ x) (+ y))
  ; fpRel     = λ o w x y → boolOf (fpRelI m o (+ w) (+ x) (+ y))
  ; fpFun     = λ o x → natOf 64 (fpFunI m o (+ x))
  ; fpArith-< = λ {o} {w} {x} {y} h → natOf-< w (fpArithI m o (+ w) (+ x) (+ y)) h
  ; fpFun-<   = λ {o} {x} h → natOf-< 64 (fpFunI m o (+ x)) h }

-- ---------------------------------------------------------------------------
-- They agree

agree-w : ∀ w (mz : Maybe ℤ) → atWidth (+ w) mz ≡ hs (natOf w (atWidth (+ w) mz))
agree-w w Nothing  = refl
agree-w w (Just z) =
  cong Just (trans (mod2I-ok w z) (sym (trans (cong (λ t → + mod2 w t) (mod2I-ok w z)) (cong +_ (mod2-mod2 w z)))))

agree-b : ∀ (mb : Maybe Bool) → mb ≡ hsB (boolOf mb)
agree-b Nothing  = refl
agree-b (Just b) = refl

floats-agree : ∀ cp m σ → FloatsAgree (mach (floatsOf cp (guardI m)) σ) (guardI m)
floats-agree cp m σ = record
  { fpArith-ok = λ o w x y → agree-w w (fpArithI m o (+ w) (+ x) (+ y))
  ; fpRel-ok   = λ o w x y → agree-b (fpRelI m o (+ w) (+ x) (+ y))
  ; fpFun-ok   = λ o x → agree-w 64 (fpFunI m o (+ x)) }

-- A configuration whose simplifier's machine is the guarded one: its
-- floats are these, given the float laws.
floats-ok : ∀ cfg cp m → lcMachine cfg ≡ guardI m → (∀ σ → FloatLaws (mach (floatsOf cp (guardI m)) σ)) → FloatsOK cfg (floatsOf cp (guardI m))
floats-ok cfg cp m e fl = record
  { fl = fl
  ; fa = λ σ → subst (FloatsAgree (mach (floatsOf cp (guardI m)) σ)) (sym e) (floats-agree cp m σ) }
