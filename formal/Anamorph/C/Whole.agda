-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- From the lifted program to the printed C, one theorem.
-- The parts: the passes' (any of Pipeline.Frame's `Joins` whose last
-- version is `prog`: Pipeline.FrameWhole's `whole-mid` is one), the check
-- of each function's structured C (C.Link's `AllChecked`), and how each
-- function is printed (C.Printed's `FunP`, which C.PrintLink gives of the
-- proved printer).
-- `printed-done`: a call into the lifted program that returns is, of the
-- function called, a run of its printed C: the same events; it returns the
-- values its structured C returns, and leaves the memory the call leaves;
-- and those values are what the lifted program's call gives back (`leave`
-- and `same`, for each result the call clobbers).
-- `printed-cut`: a run of the lifted program cut inside the call is one of
-- the printed C's, cut, with the same events: so what a program that does
-- not end makes seen, its printed C makes seen.
-- What it asks that is not proved elsewhere, each by name:
--   `enters`  the printed C starts in a state related to where the call
--             enters (the parameters hold the arguments);
--   `tails`   the same where a function goes on in another one;
--   and in `fp`, C.PrintLink's `txs`, `tks`, `tvs`: the trusted texts.
module Anamorph.C.Whole where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Product.Base using (Σ; _,_; _×_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Integer.Base using (+_)
import Haskell.Prim.Maybe as HM

open import Anamorph.C.Check using (Tab)
open import Anamorph.C.Exec using (CSt)
open import Anamorph.C.Link using (module CProg; module StructLink)
open import Anamorph.C.Printed
open import Anamorph.C.Tree using (CTree)
open import Anamorph.Flow.Live using (LiveCfg)
open import Anamorph.Flow.Pipeline.Frame using (Joins)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Compose using (Back; Good; Dones; Cuts; SameEnd)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.IR.Expr
open import Anamorph.IR.Simplify using (Fuel)
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names using (lookupM)

module Whole (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env cp)
  -- the last version of the program, each function's structured C and the
  -- check's table
  (prog : List Func) (treeOf : Func → List CTree) (tabOf : Func → Tab) (nn : Fuel)
  (fp : ∀ n tv → FunP cfg F (RFof tv) (CProg.callsC cfg F RFof P E prog treeOf n tv)) where
  open Prog cfg F RFof P E prog using (byEntry; Enter; Leave; ExtDone; TailEnter; callerBase; callsAt)
  open PrintedProg cfg F RFof P E prog treeOf fp using (Same; PBody; EndR; module Joined)
  module SL = StructLink cfg F RFof P E prog treeOf tabOf nn

  -- A call that returned, of the printed C: the function's run from a state
  -- related to where the call enters it, and after it memory as the
  -- caller finds it (σ′).
  record PDone (B : Back) (n k tv : ℕ) (args : List Reg) (avs : List ℕ) (c : Conv) (σ σ′ : St) (ev : List Event) : Set where
    constructor pdone
    field
      {fn}       : Func
      {σi σe ρ′} : St
      {τ}        : CSt
      {end}      : PEnd
      here   : lookupM (+ tv) byEntry ≡ HM.Just fn
      enter  : Enter tv σ args avs c σi
      start  : Same n tv σi τ
      run    : PBody n tv τ ev end
      ends   : EndR n (HM.Just σe) end
      leave  : Leave k c (fRets fn) (callerBase σ args avs) σ σe ρ′
      same   : SameEnd B c σ′ ρ′

  record PCut (n tv : ℕ) (args : List Reg) (avs : List ℕ) (c : Conv) (σ : St) (ev : List Event) : Set where
    constructor pcut
    field
      {σi}  : St
      {τ}   : CSt
      {end} : PEnd
      enter : Enter tv σ args avs c σi
      start : Same n tv σi τ
      run   : PBody n tv τ ev end
      ends  : EndR n HM.Nothing end

  module Of
    (ok     : SL.AllChecked)
    (enters : ∀ n tv {σ args avs c σi} → Enter tv σ args avs c σi → Σ CSt (λ τ → Same n tv σi τ))
    (tails  : ∀ n tv a {σ1 σ1′ τ1} → Same n tv σ1 τ1 → TailEnter a σ1 σ1′ → Σ CSt (λ τ1′ → Same n a σ1′ τ1′))
    {G : Good} {B : Back} {Q : ℕ → ℕ → ℕ → List Reg → List ℕ → Conv → St → Set} {D₀ : Dones} {K₀ : Cuts}
    (passes : Joins G B Q D₀ K₀ (λ n k → done (callsAt n k)) (λ n k → cut (callsAt n k))) where
    module J = Joined tails

    structured : Joins G B Q D₀ K₀ (SL.Checked.Dc ok) (SL.Checked.Kc ok)
    structured = SL.Checked.joins-struct ok {G} {B} {Q} {D₀} {K₀} passes

    printed-done : ∀ n k {tv args avs c σ σ′ ev} → G k σ args avs → Q (suc n) k tv args avs c σ → D₀ (suc n) k tv args avs c σ σ′ ev
                 → Σ St (λ ρ′ → ExtDone k tv args avs c σ ρ′ ev × SameEnd B c σ′ ρ′) ⊎ PDone B n k tv args avs c σ σ′ ev
    printed-done n k {tv} {args} {avs} {c} {σ} {σ′} {ev} g q d with Joins.j-done structured (suc n) k {tv} {args} {avs} {c} {σ} {σ′} {ev} g q d
    ... | ρ′ , inj₁ x , m = inj₁ (ρ′ , x , m)
    ... | ρ′ , inj₂ (f , hf , σi , en , σe , b , l) , m with enters n tv {σ} {args} {avs} {c} {σi} en
    ...   | τ , r with J.body-printed n {tv} {σi} {τ} r b
    ...     | r′ , pb , e = inj₂ (pdone hf en r pb e l m)

    printed-cut : ∀ n k {tv args avs c σ ev} → G k σ args avs → Q (suc n) k tv args avs c σ → K₀ (suc n) k tv args avs c σ ev
                → PCut n tv args avs c σ ev
    printed-cut n k {tv} {args} {avs} {c} {σ} {ev} g q x with Joins.j-cut structured (suc n) k {tv} {args} {avs} {c} {σ} {ev} g q x
    ... | σi , en , b with enters n tv {σ} {args} {avs} {c} {σi} en
    ...   | τ , r with J.body-printed n {tv} {σi} {τ} r b
    ...     | r′ , pb , e = pcut en r pb e
