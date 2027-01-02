-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads modules agda2hs compiles; formal/check.sh refuses
-- what --safe would.)
--
-- A machine's state and the IR's: a table gives each register and flag of
-- the machine its name and width in the IR, and the two states agree where
-- every row reads the same and memory holds the same (`Agree`).
--
-- What an instruction set has to show of an instruction is then only of
-- numbers: that its writes have their values (Anamorph.Isa.Build's proofs),
-- and that they take each row from what it has to what the machine's next
-- state has there (`Ends`, parts of registers and whole ones). `instr-ok` makes the run of
-- the statements from it, and `steps-ok` the run of instructions one after
-- another.
open import Anamorph.Flow.Live using (LiveCfg; lcOverlaps; partsAt)
open import Anamorph.Flow.Sem
open import Anamorph.Isa.Part using (PartWrite)

module Anamorph.Isa.State (cfg : LiveCfg) {cp : _} (F : Floats cp) (RF : RegFile cfg) (Wd : World)
  (PW : PartWrite cfg RF) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base using (ℤ; +_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _^_; _<_; _≤_)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
import Haskell.Prim.Tuple as HT

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt using (Stmt)
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Isa.Memory using (SameCells; store-ok)
open import Anamorph.Isa.Op.Memory using (Mem; set; writeLE; writeLE-cells)
import Anamorph.Isa.Op.Memory as OM
open import Anamorph.Isa.Place
open import Anamorph.Isa.Writes
open import Anamorph.Isa.Writes.Sound cfg F RF Wd
import Anamorph.Prim.Names.Maps as Parts
open import Anamorph.Prim.Names.Laws using (_∉N_)
open import Anamorph.Word using (mod2)
open import Anamorph.Word.Insert using (insert)
open import Anamorph.Word.Slice using (slice)

open RegFile RF
open Run cfg F RF Wd

-- | What a register reads.
view : St → Reg → ℕ
view σ r = mod2 (bits (regW r)) (regs σ (regName r))

module _ (tmp : ℕ → W → Reg) (T : Temps tmp) where

  -- -------------------------------------------------------------------------
  -- The values written, read back

  -- | What q reads, through the writes in turn: from x to y. Each write is
  -- of q itself, of a register that has nothing of q, of a part of q (its
  -- bits change), or of a register q is a part of (q is its bits there).
  data Ends (q : Reg) : ℕ → List (Val tmp T) → ℕ → Set where
    []    : ∀ {x} → Ends q x [] x
    same  : ∀ {x v vs y} → Fits q → v < 2 ^ bits (regW q) → Ends q v vs y → Ends q x (VReg q v ∷ vs) y
    other : ∀ {x r v vs y} → regName q ∉N lcOverlaps cfg (regName r) → Ends q x vs y → Ends q x (VReg r v ∷ vs) y
    part  : ∀ {x r v vs y} o → Parts.In (+ o HT., r) (partsAt cfg q) → Fits q
          → Ends q (insert o (bits (regW r)) v x) vs y → Ends q x (VReg r v ∷ vs) y
    whole : ∀ {x r v vs y} o → Parts.In (+ o HT., q) (partsAt cfg r) → Fits r → v < 2 ^ bits (regW r)
          → Ends q (slice o (bits (regW q)) v) vs y → Ends q x (VReg r v ∷ vs) y
    cell  : ∀ {x w a v vs y} → Ends q x vs y → Ends q x (VMem w a v ∷ vs) y

  view-ends : ∀ q vs σ {x y} → Ok (regs σ) → view σ q ≡ x → Ends q x vs y → view (applyAll tmp T vs σ) q ≡ y
  view-ends q []              σ ok h []             = h
  view-ends q (VReg r v ∷ vs) σ ok h (same f lt e)  =
    view-ends q vs (setReg r v σ) (write-ok r v (regs σ) ok) (write-read r v (regs σ) ok f lt) e
  view-ends q (VReg r v ∷ vs) σ ok h (other n e)    =
    view-ends q vs (setReg r v σ) (write-ok r v (regs σ) ok) (trans (cong (mod2 (bits (regW q))) (frame r v (regs σ) (regName q) n)) h) e
  view-ends q (VReg r v ∷ vs) σ ok h (part o i f e) =
    view-ends q vs (setReg r v σ) (write-ok r v (regs σ) ok) (trans (PW q o r v (regs σ) ok i f) (cong (insert o (bits (regW r)) v) h)) e
  view-ends q (VReg r v ∷ vs) σ ok h (whole o i f lt e) =
    view-ends q vs (setReg r v σ) (write-ok r v (regs σ) ok)
      (trans (part-read (write r v (regs σ)) r o q (write-ok r v (regs σ) ok) i (part-fit r o q i f))
        (cong (slice o (bits (regW q))) (write-read r v (regs σ) ok f lt))) e
  view-ends q (VMem w a v ∷ vs) σ ok h (cell e)     = view-ends q vs (st (regs σ) (storeAt cp (bits w) a v (bytes σ))) ok h e

  -- | Memory, with the cells written, in turn.
  data Cells (m : Mem) : List (Val tmp T) → Mem → Set where
    []   : ∀ {m′} → (∀ a → m a ≡ m′ a) → Cells m [] m′
    reg  : ∀ {r v vs m′} → Cells m vs m′ → Cells m (VReg r v ∷ vs) m′
    mem  : ∀ {w a v vs m′} n → bits w ≡ suc n * suc cp → a + suc n ≤ 2 ^ 64
         → Cells (writeLE (suc cp) (suc n) a v m) vs m′ → Cells m (VMem w a v ∷ vs) m′

  cells-written : ∀ vs σ {m m′} → SameCells m (bytes σ) → Cells m vs m′ → SameCells m′ (bytes (applyAll tmp T vs σ))
  cells-written []                σ h ([] e)         a = trans (h a) (cong +_ (e a))
  cells-written (VReg r v ∷ vs)   σ h (reg c)          = cells-written vs (setReg r v σ) h c
  cells-written (VMem w a v ∷ vs) σ {m} h (mem n e le c) = cells-written vs (st (regs σ) (storeAt cp (bits w) a v (bytes σ)))
    (λ x → trans (cong (λ k → storeAt cp k a v (bytes σ) x) e) (store-ok cp m (bytes σ) h n a v le x)) c

  -- cells written, memory still holds cells
  cells-full : ∀ {m m′} vs → OM.Cells (suc cp) m → Cells m vs m′ → OM.Cells (suc cp) m′
  cells-full []                h ([] e)         a = subst (_< 2 ^ suc cp) (e a) (h a)
  cells-full (VReg r v ∷ vs)   h (reg c)          = cells-full vs h c
  cells-full (VMem w a v ∷ vs) h (mem n e le c)   = cells-full vs (writeLE-cells (suc cp) (suc n) a v _ h) c

  -- -------------------------------------------------------------------------
  -- The two states

  module _ {S : Set} (rows : List (Place S)) (memory : S → Mem) where

    record Agree (σ : St) (s : S) : Set where
      constructor agree
      field
        okay  : Ok (regs σ)
        reads : ∀ p → In p rows → view σ (place p) ≡ gets p s
        holds : SameCells (memory s) (bytes σ)
        full  : OM.Cells (suc cp) (memory s)
    open Agree public

    -- | What an instruction's writes have to be, from s to s′.
    record Does (σ : St) (s : S) (ws : List Write) (s′ : S) : Set where
      constructor does
      field
        vals   : List (Val tmp T)
        gives  : GivesAll tmp T σ ws vals
        reg-ok : ∀ p → In p rows → Ends (place p) (gets p s) vals (gets p s′)
        mem-ok : Cells (memory s) vals (memory s′)

    -- | No row is a temporary.
    Named : Set
    Named = ∀ p → In p rows → Old tmp T 0 (regName (place p))

    -- | Then its statements run, to a state that agrees with s′.
    instr-ok : Named → ∀ {σ s ws s′} → Agree σ s → OldWs tmp T 0 ws → Does σ s ws s′
             → ∃ λ τ → Exec σ (together (lcOverlaps cfg) tmp ws) τ [] × Agree τ s′
    instr-ok named {σ} {s} {ws} {s′} ag os (does vs gs rg mm) = by (together-ok tmp T σ ws vs (okay ag) gs os)
      where
      by : Ran tmp T 0 σ vs (together (lcOverlaps cfg) tmp ws) → _
      by (ran τ x ok r) = τ , x , agree ok
        (λ p i → trans (cong (mod2 (bits (regW (place p)))) (Like.names r (regName (place p)) (named p i)))
                   (view-ends (place p) vs σ (okay ag) (reads ag p i) (rg p i)))
        (λ a → trans (Like.cells r a) (cells-written vs σ (holds ag) mm a))
        (cells-full vs (full ag) mm)

    -- -----------------------------------------------------------------------
    -- One after another

    -- | An instruction, lifted: from every state that agrees with one the
    -- machine steps from, its statements run to one that agrees with the
    -- machine's next.
    Lifts : (S → S → Set) → List Stmt → Set
    Lifts step ss = ∀ {σ s s′} → Agree σ s → step s s′ → ∃ λ τ → Exec σ ss τ [] × Agree τ s′

    data Steps : List (S → S → Set) → S → S → Set₁ where
      []  : ∀ {s} → Steps [] s s
      _∷_ : ∀ {i is s s′ s″} → i s s′ → Steps is s′ s″ → Steps (i ∷ is) s s″

    data LiftsAll : List (S → S → Set) → List Stmt → Set₁ where
      []  : LiftsAll [] []
      _∷_ : ∀ {i is ss ts} → Lifts i ss → LiftsAll is ts → LiftsAll (i ∷ is) (ss ++ ts)

    -- | A run of instructions is a run of what they are lifted to.
    steps-ok : ∀ {is ss} → LiftsAll is ss → ∀ {σ s s′} → Agree σ s → Steps is s s′ → ∃ λ τ → Exec σ ss τ [] × Agree τ s′
    steps-ok []       {σ} ag []       = σ , xNil , ag
    steps-ok (l ∷ ls) ag (x ∷ xs) = one (l ag x)
      where
      one : _ → _
      one (σ₁ , e₁ , a₁) = two (steps-ok ls a₁ xs)
        where
        two : _ → _
        two (σ₂ , e₂ , a₂) = σ₂ , RunL.exec-++ cfg F RF e₁ e₂ , a₂
