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
-- and that the last value written to each row's register is what the
-- machine's next state has there (`written`). `instr-ok` makes the run of
-- the statements from it, and `steps-ok` the run of instructions one after
-- another.
open import Anamorph.Flow.Live using (LiveCfg; lcOverlaps)
open import Anamorph.Flow.Sem

module Anamorph.Isa.State (cfg : LiveCfg) {cp : _} (F : Floats cp) (RF : RegFile cfg) (Wd : World) where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base using (ℤ; +_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _^_; _<_; _≤_)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Haskell.Prim using (Bool; True; False; if_then_else_)
open import Haskell.Prelude using (_==_; String)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt using (Stmt)
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Isa.Memory using (SameCells; store-ok)
open import Anamorph.Isa.Op.Memory using (Mem; set; writeLE)
open import Anamorph.Isa.Writes
open import Anamorph.Isa.Writes.Sound cfg F RF Wd
open import Anamorph.Prim.Names.Laws using (_∈N_; _∉N_; eqS-refl)
open import Anamorph.Word using (mod2)

open RegFile RF
open Run cfg F RF Wd

-- | What a register reads.
view : St → Reg → ℕ
view σ r = mod2 (bits (regW r)) (regs σ (regName r))

-- | A register or flag of the machine: its IR register, and its value.
record Place (S : Set) : Set where
  constructor _reads_
  field
    place : Reg
    gets  : S → ℕ
open Place public

data In {A : Set} (x : A) : List A → Set where
  here  : ∀ {xs} → In x (x ∷ xs)
  there : ∀ {y xs} → In x xs → In x (y ∷ xs)

module _ (tmp : ℕ → W → Reg) (T : Temps tmp) where

  -- -------------------------------------------------------------------------
  -- The values written, read back

  -- | The last one written to q, or the one it had.
  written : List (Val tmp T) → Reg → ℕ → ℕ
  written []              q x = x
  written (VReg r v ∷ vs) q x = written vs q (if regName q == regName r then v else x)
  written (VMem _ _ _ ∷ vs) q x = written vs q x

  -- | A register written is q, or has nothing of it. (A table whose
  -- registers overlap, as AL and AX do, reads the whole ones only, and its
  -- instructions write those.)
  data Beside (q : Reg) : List (Val tmp T) → Set where
    []    : Beside q []
    same  : ∀ {r v vs} → q ≡ r → Fits r → v < 2 ^ bits (regW r) → Beside q vs → Beside q (VReg r v ∷ vs)
    other : ∀ {r v vs} → (regName q == regName r) ≡ False → regName q ∉N lcOverlaps cfg (regName r) → Beside q vs → Beside q (VReg r v ∷ vs)
    cell  : ∀ {w a v vs} → Beside q vs → Beside q (VMem w a v ∷ vs)

  view-written : ∀ q vs σ → Ok (regs σ) → Beside q vs → view (applyAll tmp T vs σ) q ≡ written vs q (view σ q)
  view-written q []              σ ok []                 = refl
  view-written q (VReg r v ∷ vs) σ ok (same refl f lt b) =
    trans (view-written q vs (setReg r v σ) (write-ok r v (regs σ) ok) b)
      (cong (written vs q) (trans (write-read r v (regs σ) ok f lt) (sym (cong (λ t → if t then v else view σ q) (eqS-refl (regName q))))))
  view-written q (VReg r v ∷ vs) σ ok (other ne n b)     =
    trans (view-written q vs (setReg r v σ) (write-ok r v (regs σ) ok) b)
      (cong (written vs q) (trans (cong (mod2 (bits (regW q))) (frame r v (regs σ) (regName q) n)) (sym (cong (λ t → if t then v else view σ q) ne))))
  view-written q (VMem w a v ∷ vs) σ ok (cell b)         = view-written q vs (st (regs σ) (storeAt cp (bits w) a v (bytes σ))) ok b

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

  -- -------------------------------------------------------------------------
  -- The two states

  module _ {S : Set} (rows : List (Place S)) (memory : S → Mem) where

    record Agree (σ : St) (s : S) : Set where
      constructor agree
      field
        okay  : Ok (regs σ)
        reads : ∀ p → In p rows → view σ (place p) ≡ gets p s
        holds : SameCells (memory s) (bytes σ)
    open Agree public

    -- | What an instruction's writes have to be, from s to s′.
    record Does (σ : St) (s : S) (ws : List Write) (s′ : S) : Set where
      constructor does
      field
        vals   : List (Val tmp T)
        gives  : GivesAll tmp T σ ws vals
        reg-ok : ∀ p → In p rows → Beside (place p) vals × written vals (place p) (gets p s) ≡ gets p s′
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
                   (trans (view-written (place p) vs σ (okay ag) (proj₁ (rg p i)))
                     (trans (cong (written vs (place p)) (reads ag p i)) (proj₂ (rg p i)))))
        (λ a → trans (Like.cells r a) (cells-written vs σ (holds ag) mm a))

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
