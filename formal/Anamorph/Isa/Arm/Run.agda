-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads modules agda2hs compiles; formal/check.sh refuses
-- what --safe would.)
--
-- A run of ARM's instructions from a function's entry until it returns is a
-- run of the blocks their pieces are cut into, and returns in the same
-- state (`arm-returns`), with the same events: for a function of the
-- instructions proved so far, whatever its branches, and wherever they go.
--
-- What a call does is the callee's (`Callees`), and the blocks' calls are to
-- do the same (`Agreed`).
--
-- Where a run ends. A `bx lr`, or a pop or an ldm with the pc, returns when
-- what it goes to is what lr was at the entry (`home`); a run that comes to
-- one with another address goes there, and nothing is claimed of it. Of a
-- run that is cut before it returns (at a hole, in a call) the blocks have
-- one cut too, with the same events; nothing is said of its state.
--
-- An instruction is at a multiple of four, and what a branch round it
-- leaves for later at one more, where no instruction is. The machine of
-- Anamorph.Isa.Block steps through both (`Step`); ARM's steps are its
-- steps, one or two (`to-steps`).
open import Anamorph.Flow.Live using (LiveCfg; lcOverlaps)
open import Anamorph.Flow.Sem hiding (cut)
open import Anamorph.Isa.Part using (PartWrite)
open import Anamorph.Isa.Writes.Sound using (Temps)
open import Anamorph.Isa.Writes using (Write)
open import Anamorph.IR.Expr
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _^_)

module Anamorph.Isa.Arm.Run (cfg : LiveCfg) (F : Floats 7) (RF : RegFile cfg) (Wd : World)
  (PW : PartWrite cfg RF) (tmp : ℕ → W → Reg) (T : Temps cfg F RF Wd tmp) where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ℤP
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Properties using (++-identityʳ)
open import Data.Maybe.Base using (just)
import Data.Nat.Properties as NP
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import Anamorph.Flow.Sem.Graph
open import Anamorph.IR.EvalI.Model using (mod2I-ok)
open import Anamorph.IR.Stmt using (Stmt; Call; Conv; TGoto; TIf; TRet)
open import Anamorph.Isa.Arm.Insn
open import Anamorph.Isa.Arm.Lift
open import Anamorph.Isa.Arm.Pieces
open import Anamorph.Isa.Arm.Sound cfg F RF Wd PW tmp T
open import Anamorph.Isa.Arm.Spec hiding (Out; back)
open import Anamorph.Isa.Block cfg F RF Wd hiding (step)
import Anamorph.Isa.Build.Has as H
open import Anamorph.Isa.Cut
open import Anamorph.Isa.Cut.Sound cfg F RF Wd
open import Anamorph.Isa.Flat cfg F RF Wd PW tmp T rows mem using (Flat)
open import Anamorph.Prim using (modI; addI; pow2)
open import Anamorph.Prim.Names using (memberM)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)

open Run cfg F RF Wd
open Graph cfg F RF Wd
open RunL cfg F RF using (exec-++; exec-cut-++)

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

-- | The world of the blocks' calls does what the callees do, from a state
-- that agrees to one that does.
record Agreed (cv : ℤ → Conv) (C : Callees) : Set where
  field
    done-ok : ∀ {σ s t e s′} → σ ≈ s → Done C t s e s′
            → ∃ λ σ′ → done Wd t (callGs cfg t [] []) (callGv cfg (regs σ) t [] []) (cv (+ t)) σ σ′ e × σ′ ≈ s′
    cut-in  : ∀ {σ s t e} → σ ≈ s → Cut C t s e → World.cut Wd t (callGs cfg t [] []) (callGv cfg (regs σ) t [] []) (cv (+ t)) σ e
open Agreed

module _ (cv : ℤ → Conv) where

 piecesOf : Word → List Piece
 piecesOf w = pieces cv (lcOverlaps cfg) tmp (+ adr w) (+ pcOf w) (+ nxOf w) (cond w) (insn w)

 piecesAll : List Word → List Piece
 piecesAll []       = []
 piecesAll (w ∷ ws) = piecesOf w HP.++ piecesAll ws

 module _ (C : Callees) (ws : List Word) where

  -- | ARM's steps, at an address: all but the returns and the calls that are
  -- taken.
  data StepA : ℤ → State → ℤ → State → Set where
    stepA : ∀ {w s} → In w ws → (Returns (insn w) ⊎ Calls (insn w) → holds (cond w) (fl s) ≡ false)
          → StepA (+ adr w) s (+ goes (pcOf w) (nxOf w) (cond w) (insn w) s) (step (pcOf w) (cond w) (insn w) s)

  -- | The same, an instruction that is not all writes in two: whether it is
  -- done, and then, one address on, what it does.
  data Step : ℤ → State → List Event → Out → State → Set where
    whole : ∀ {a w ss s} → a ≡ + adr w → In w ws → lift (+ pcOf w) (cond w) (insn w) ≡ HM.Just ss
          → Step a s [] (to (+ nxOf w)) (step (pcOf w) (cond w) (insn w) s)
    jump  : ∀ {a w o s} → a ≡ + adr w → In w ws → insn w ≡ Jump o
          → Step a s [] (to (+ goes (pcOf w) (nxOf w) (cond w) (Jump o) s)) s
    asked : ∀ {a w s} → a ≡ + adr w → In w ws → lift (+ pcOf w) (cond w) (insn w) ≡ HM.Nothing → jumps (insn w) ≡ false
          → Step a s [] (to (+ (if holds (cond w) (fl s) then suc (adr w) else nxOf w))) s
    homes : ∀ {a w s} → a ≡ + suc (adr w) → In w ws → Returns (insn w) → Step a s [] ret (exec (pcOf w) (insn w) s)
    does  : ∀ {a w s} → a ≡ + suc (adr w) → In w ws → lift (+ pcOf w) (cond w) (insn w) ≡ HM.Nothing → jumps (insn w) ≡ false → atEnd (insn w) ≡ HM.Nothing → (Calls (insn w) → ⊥)
          → Step a s [] (to (+ nxOf w)) (exec (pcOf w) (insn w) s)

    calls : ∀ {a w s o e s′} → a ≡ + suc (adr w) → In w ws → insn w ≡ Link o → Done C (plus (pcOf w) o) (exec (pcOf w) (insn w) s) e s′
          → Step a s e (to (+ nxOf w)) s′

  -- | Cut inside a call.
  data Stop : ℤ → State → List Event → Set where
    inside : ∀ {a w s o e} → a ≡ + suc (adr w) → In w ws → insn w ≡ Link o → Cut C (plus (pcOf w) o) (exec (pcOf w) (insn w) s) e → Stop a s e

  module _ (Hd : ℤ → Set) where
    arm : Machine State
    arm = record { step = Step ; halt = Stop ; Head = Hd }

  -- | Runs of the instructions, with what their calls do, until they return
  -- to home, or are cut, at a head or in a call.
  data Walk (home : ℕ) (Hd : ℤ → Set) : ℤ → State → List Event → End State → Set where
    stop : ∀ {a s} → Hd a → Walk home Hd a s [] cutE
    left : ∀ {w s} → In w ws → Returns (insn w) → holds (cond w) (fl s) ≡ true → lands (insn w) s ≡ home
         → Walk home Hd (+ adr w) s [] (back (exec (pcOf w) (insn w) s))
    go   : ∀ {a s a′ s′ e end} → StepA a s a′ s′ → Walk home Hd a′ s′ e end → Walk home Hd a s e end
    call : ∀ {w s o e s′ e′ end} → In w ws → insn w ≡ Link o → holds (cond w) (fl s) ≡ true
         → Done C (plus (pcOf w) o) (exec (pcOf w) (insn w) s) e s′ → Walk home Hd (+ nxOf w) s′ e′ end → Walk home Hd (+ adr w) s (e ++ e′) end
    lost : ∀ {w s o e} → In w ws → insn w ≡ Link o → holds (cond w) (fl s) ≡ true
         → Cut C (plus (pcOf w) o) (exec (pcOf w) (insn w) s) e → Walk home Hd (+ adr w) s e cutE

  -- -------------------------------------------------------------------------
  -- ARM's steps are the machine's

  private
    next-plain : ∀ pc nx c i s → jumps i ≡ false → goes pc nx c i s ≡ nx
    next-plain pc nx c (Jump o)             s ()
    next-plain pc nx c Back                 s e = refl
    next-plain pc nx c (Link _)             s e = refl
    next-plain pc nx c (Leave _ _ _ _)      s e = refl
    next-plain pc nx c (DataP _ _ _ _ _)    s e = refl
    next-plain pc nx c (Test _ _ _)         s e = refl
    next-plain pc nx c (MulA _ _ _ _ _)     s e = refl
    next-plain pc nx c (MulS _ _ _ _)       s e = refl
    next-plain pc nx c (Long _ _ _ _ _ _ _) s e = refl
    next-plain pc nx c (Maal _ _ _ _)       s e = refl
    next-plain pc nx c (Top _ _)            s e = refl
    next-plain pc nx c (Zeros _ _)          s e = refl
    next-plain pc nx c (Bits _ _ _ _ _ _)   s e = refl
    next-plain pc nx c (Insert _ _ _ _)     s e = refl
    next-plain pc nx c (Ldr _ _ _ _)        s e = refl
    next-plain pc nx c (Str _ _ _)          s e = refl
    next-plain pc nx c (Ldm _ _ _ _)        s e = refl
    next-plain pc nx c (Stm _ _ _ _)        s e = refl

    jump-of : ∀ i → (∃ λ o → i ≡ Jump o) ⊎ jumps i ≡ false
    jump-of (Jump o)             = inj₁ (o , refl)
    jump-of Back                 = inj₂ refl
    jump-of (Link _)             = inj₂ refl
    jump-of (Leave _ _ _ _)      = inj₂ refl
    jump-of (DataP _ _ _ _ _)    = inj₂ refl
    jump-of (Test _ _ _)         = inj₂ refl
    jump-of (MulA _ _ _ _ _)     = inj₂ refl
    jump-of (MulS _ _ _ _)       = inj₂ refl
    jump-of (Long _ _ _ _ _ _ _) = inj₂ refl
    jump-of (Maal _ _ _ _)       = inj₂ refl
    jump-of (Top _ _)            = inj₂ refl
    jump-of (Zeros _ _)          = inj₂ refl
    jump-of (Bits _ _ _ _ _ _)   = inj₂ refl
    jump-of (Insert _ _ _ _)     = inj₂ refl
    jump-of (Ldr _ _ _ _)        = inj₂ refl
    jump-of (Str _ _ _)          = inj₂ refl
    jump-of (Ldm _ _ _ _)        = inj₂ refl
    jump-of (Stm _ _ _ _)        = inj₂ refl

    -- no return is only writes, and none is a jump
    no-lift : ∀ pc i → touches i ≡ true → leaves i ≡ true → ∀ c → lift pc c i ≡ HM.Nothing
    no-lift pc i t l CAl = cong (λ b → unless b (writes pc i)) l
    no-lift pc i t l CEq = cong (λ b → unless b (guarded (condE CEq) (writes pc i))) t
    no-lift pc i t l CNe = cong (λ b → unless b (guarded (condE CNe) (writes pc i))) t
    no-lift pc i t l CCs = cong (λ b → unless b (guarded (condE CCs) (writes pc i))) t
    no-lift pc i t l CCc = cong (λ b → unless b (guarded (condE CCc) (writes pc i))) t
    no-lift pc i t l CMi = cong (λ b → unless b (guarded (condE CMi) (writes pc i))) t
    no-lift pc i t l CPl = cong (λ b → unless b (guarded (condE CPl) (writes pc i))) t
    no-lift pc i t l CVs = cong (λ b → unless b (guarded (condE CVs) (writes pc i))) t
    no-lift pc i t l CVc = cong (λ b → unless b (guarded (condE CVc) (writes pc i))) t
    no-lift pc i t l CHi = cong (λ b → unless b (guarded (condE CHi) (writes pc i))) t
    no-lift pc i t l CLs = cong (λ b → unless b (guarded (condE CLs) (writes pc i))) t
    no-lift pc i t l CGe = cong (λ b → unless b (guarded (condE CGe) (writes pc i))) t
    no-lift pc i t l CLt = cong (λ b → unless b (guarded (condE CLt) (writes pc i))) t
    no-lift pc i t l CGt = cong (λ b → unless b (guarded (condE CGt) (writes pc i))) t
    no-lift pc i t l CLe = cong (λ b → unless b (guarded (condE CLe) (writes pc i))) t

    lift-back : ∀ pc c i → Returns i → (lift pc c i ≡ HM.Nothing) × (jumps i ≡ false)
    lift-back pc c i r = by i r
      where
      by : ∀ i → Returns i → (lift pc c i ≡ HM.Nothing) × (jumps i ≡ false)
      by Back              _ = no-lift pc Back refl refl c , refl
      by (Leave n o z ts)  _ = no-lift pc (Leave n o z ts) refl refl c , refl
      by (Jump o)              ()
      by (Link _)              ()
      by (DataP _ _ _ _ _)     ()
      by (Test _ _ _)          ()
      by (MulA _ _ _ _ _)      ()
      by (MulS _ _ _ _)        ()
      by (Long _ _ _ _ _ _ _)  ()
      by (Maal _ _ _ _)        ()
      by (Top _ _)             ()
      by (Zeros _ _)           ()
      by (Bits _ _ _ _ _ _)    ()
      by (Insert _ _ _ _)      ()
      by (Ldr _ _ _ _)         ()
      by (Str _ _ _)           ()
      by (Ldm _ _ _ _)         ()
      by (Stm _ _ _ _)         ()

    lift-link : ∀ pc c {i o} → i ≡ Link o → (lift pc c i ≡ HM.Nothing) × (jumps i ≡ false)
    lift-link pc c {o = o} refl = no-lift pc (Link o) refl refl c , refl

    back-call : ∀ {i o} → Returns i → i ≡ Link o → ⊥
    back-call () refl

    call-of : ∀ i → Calls i ⊎ (Calls i → ⊥)
    call-of (Link o)             = inj₁ (o , refl)
    call-of (Jump o)             = inj₂ (λ { (_ , ()) })
    call-of Back                 = inj₂ (λ { (_ , ()) })
    call-of (Leave _ _ _ _)      = inj₂ (λ { (_ , ()) })
    call-of (DataP _ _ _ _ _)    = inj₂ (λ { (_ , ()) })
    call-of (Test _ _ _)         = inj₂ (λ { (_ , ()) })
    call-of (MulA _ _ _ _ _)     = inj₂ (λ { (_ , ()) })
    call-of (MulS _ _ _ _)       = inj₂ (λ { (_ , ()) })
    call-of (Long _ _ _ _ _ _ _) = inj₂ (λ { (_ , ()) })
    call-of (Maal _ _ _ _)       = inj₂ (λ { (_ , ()) })
    call-of (Top _ _)            = inj₂ (λ { (_ , ()) })
    call-of (Zeros _ _)          = inj₂ (λ { (_ , ()) })
    call-of (Bits _ _ _ _ _ _)   = inj₂ (λ { (_ , ()) })
    call-of (Insert _ _ _ _)     = inj₂ (λ { (_ , ()) })
    call-of (Ldr _ _ _ _)        = inj₂ (λ { (_ , ()) })
    call-of (Str _ _ _)          = inj₂ (λ { (_ , ()) })
    call-of (Ldm _ _ _ _)        = inj₂ (λ { (_ , ()) })
    call-of (Stm _ _ _ _)        = inj₂ (λ { (_ , ()) })

    no-call : ∀ pc i → (Calls i → ⊥) → stmtsOf cv (lcOverlaps cfg) tmp pc i ≡ run (lcOverlaps cfg) tmp (writes pc i)
    no-call pc (Link o)             n = ⊥-elim (n (o , refl))
    no-call pc (Jump o)             n = refl
    no-call pc Back                 n = refl
    no-call pc (Leave _ _ _ _)      n = refl
    no-call pc (DataP _ _ _ _ _)    n = refl
    no-call pc (Test _ _ _)         n = refl
    no-call pc (MulA _ _ _ _ _)     n = refl
    no-call pc (MulS _ _ _ _)       n = refl
    no-call pc (Long _ _ _ _ _ _ _) n = refl
    no-call pc (Maal _ _ _ _)       n = refl
    no-call pc (Top _ _)            n = refl
    no-call pc (Zeros _ _)          n = refl
    no-call pc (Bits _ _ _ _ _ _)   n = refl
    no-call pc (Insert _ _ _ _)     n = refl
    no-call pc (Ldr _ _ _ _)        n = refl
    no-call pc (Str _ _ _)          n = refl
    no-call pc (Ldm _ _ _ _)        n = refl
    no-call pc (Stm _ _ _ _)        n = refl

    back-of : ∀ i → Returns i ⊎ atEnd i ≡ HM.Nothing
    back-of Back                 = inj₁ refl
    back-of (Leave _ _ _ _)      = inj₁ refl
    back-of (Jump o)             = inj₂ refl
    back-of (Link _)             = inj₂ refl
    back-of (DataP _ _ _ _ _)    = inj₂ refl
    back-of (Test _ _ _)         = inj₂ refl
    back-of (MulA _ _ _ _ _)     = inj₂ refl
    back-of (MulS _ _ _ _)       = inj₂ refl
    back-of (Long _ _ _ _ _ _ _) = inj₂ refl
    back-of (Maal _ _ _ _)       = inj₂ refl
    back-of (Top _ _)            = inj₂ refl
    back-of (Zeros _ _)          = inj₂ refl
    back-of (Bits _ _ _ _ _ _)   = inj₂ refl
    back-of (Insert _ _ _ _)     = inj₂ refl
    back-of (Ldr _ _ _ _)        = inj₂ refl
    back-of (Str _ _ _)          = inj₂ refl
    back-of (Ldm _ _ _ _)        = inj₂ refl
    back-of (Stm _ _ _ _)        = inj₂ refl

    step-jump : ∀ pc c o s → step pc c (Jump o) s ≡ s
    step-jump pc c o s = by (holds c (fl s))
      where by : ∀ b → (if b then s else s) ≡ s
            by true  = refl
            by false = refl

  private
    test : ∀ {w s b} → In w ws → lift (+ pcOf w) (cond w) (insn w) ≡ HM.Nothing → jumps (insn w) ≡ false → holds (cond w) (fl s) ≡ b
         → Step (+ adr w) s [] (to (+ (if b then suc (adr w) else nxOf w))) s
    test {w} {s} i l n h = subst (λ b → Step (+ adr w) s [] (to (+ (if b then suc (adr w) else nxOf w))) s) h (asked refl i l n)

  to-steps : ∀ {home Hd a s e end} → Walk home Hd a s e end → MRuns (arm Hd) a s e end
  to-steps (stop h) = mCut h
  to-steps (left {w} {s} i k h _) = mStep (test i (proj₁ q) (proj₂ q) h) (mRet (homes refl i k))
    where q = lift-back (+ pcOf w) (cond w) (insn w) k
  to-steps (call {w} {s} i k h d r) = mStep (test i (proj₁ q) (proj₂ q) h) (mStep (calls refl i k d) (to-steps r))
    where q = lift-link (+ pcOf w) (cond w) k
  to-steps (lost {w} {s} i k h d) = mStep (test i (proj₁ q) (proj₂ q) h) (mHalt (inside refl i k d))
    where q = lift-link (+ pcOf w) (cond w) k
  to-steps {Hd = Hd} {e = e} {end = end} (go {s = s} (stepA {w} i nb) r) = case (jump-of (insn w)) (to-steps r)
    where
    Goal = MRuns (arm Hd) (+ adr w) s e end
    then′ = + goes (pcOf w) (nxOf w) (cond w) (insn w) s
    after = step (pcOf w) (cond w) (insn w) s
    plainly : jumps (insn w) ≡ false → ∀ x → lift (+ pcOf w) (cond w) (insn w) ≡ x → MRuns (arm Hd) (+ nxOf w) after e end → Goal
    plainly n (HM.Just ss) l r = mStep (whole refl i l) r
    plainly n HM.Nothing   l r = by (holds (cond w) (fl s)) refl r
      where
      by : ∀ b → holds (cond w) (fl s) ≡ b → MRuns (arm Hd) (+ nxOf w) (if b then exec (pcOf w) (insn w) s else s) e end → Goal
      by true  h r = ends (back-of (insn w)) (call-of (insn w))
        where
        no : true ≡ false → ⊥
        no ()
        ends : Returns (insn w) ⊎ atEnd (insn w) ≡ HM.Nothing → Calls (insn w) ⊎ (Calls (insn w) → ⊥) → Goal
        ends (inj₁ k) _        = ⊥-elim (no (trans (sym h) (nb (inj₁ k))))
        ends (inj₂ q) (inj₁ k) = ⊥-elim (no (trans (sym h) (nb (inj₂ k))))
        ends (inj₂ q) (inj₂ k) = mStep (test i l n h) (mStep (does refl i l n q k) r)
      by false h r = mStep (test i l n h) r
    case : (∃ λ o → insn w ≡ Jump o) ⊎ jumps (insn w) ≡ false → MRuns (arm Hd) then′ after e end → Goal
    case (inj₁ (o , q)) r = mStep (jump refl i q)
      (subst (λ x → MRuns (arm Hd) (+ goes (pcOf w) (nxOf w) (cond w) x s) s e end) q
        (subst (λ y → MRuns (arm Hd) then′ y e end) (trans (cong (λ x → step (pcOf w) (cond w) x s) q) (step-jump (pcOf w) (cond w) o s)) r))
    case (inj₂ n) r = plainly n _ refl (subst (λ x → MRuns (arm Hd) (+ x) after e end) (next-plain (pcOf w) (nxOf w) (cond w) (insn w) s n) r)

  -- -------------------------------------------------------------------------
  -- Each piece is right

  private
    adr-inj : ∀ {v w} → + adr v ≡ + adr w → num v ≡ num w
    adr-inj {v} {w} e = NP.*-cancelʳ-≡ (num v) (num w) 4 (ℤP.+-injective e)

    -- four times a number is not one more than four times another
    apart4 : ∀ m n → m ℕ.* 4 ≡ suc (n ℕ.* 4) → ⊥
    apart4 zero    n       ()
    apart4 (suc m) zero    ()
    apart4 (suc m) (suc n) e = apart4 m n (NP.suc-injective (NP.suc-injective (NP.suc-injective (NP.suc-injective e))))

  module _ (W : Agreed cv C) (L : Listed ws) (fl-rows : Flat) (Hd : ℤ → Set) where

    private
      M = arm Hd

      -- a branch goes where its condition says
      tested : ∀ c {t n σ s} → H.Has (mach F σ) (condE c) W1 (H.bool (mach F σ) (holds c (fl s)))
             → ∃ λ nx → Go σ (branch c t n) nx × Meets M _≈_ nx (to (if holds c (fl s) then t else n))
      tested c {t} {n} {σ} {s} h = by c (holds c (fl s)) refl (H.value h)
        where
        Goal : Cond → Bool → Set
        Goal c b = ∃ λ nx → Go σ (branch c t n) nx × Meets M _≈_ nx (to (if b then t else n))
        sided : ∀ c b → evalS σ (condE c) ≡ just (H.bool (mach F σ) b) → ∃ λ nx → Go σ (TIf (condE c) t n) nx × Meets M _≈_ nx (to (if b then t else n))
        sided c true  e = goTo t , gIfT e , mTo
        sided c false e = goTo n , gIfF e , mTo
        by : ∀ c b → holds c (fl s) ≡ b → evalS σ (condE c) ≡ just (H.bool (mach F σ) b) → Goal c b
        by CEq b _ e = sided CEq b e
        by CNe b _ e = sided CNe b e
        by CCs b _ e = sided CCs b e
        by CCc b _ e = sided CCc b e
        by CMi b _ e = sided CMi b e
        by CPl b _ e = sided CPl b e
        by CVs b _ e = sided CVs b e
        by CVc b _ e = sided CVc b e
        by CHi b _ e = sided CHi b e
        by CLs b _ e = sided CLs b e
        by CGe b _ e = sided CGe b e
        by CLt b _ e = sided CLt b e
        by CGt b _ e = sided CGt b e
        by CLe b _ e = sided CLe b e
        by CAl true refl e = goTo t , gGoto , mTo

      lift-jump : ∀ pc c o → lift pc c (Jump o) ≡ HM.Nothing
      lift-jump pc CEq o = refl
      lift-jump pc CNe o = refl
      lift-jump pc CCs o = refl
      lift-jump pc CCc o = refl
      lift-jump pc CMi o = refl
      lift-jump pc CPl o = refl
      lift-jump pc CVs o = refl
      lift-jump pc CVc o = refl
      lift-jump pc CHi o = refl
      lift-jump pc CLs o = refl
      lift-jump pc CGe o = refl
      lift-jump pc CLt o = refl
      lift-jump pc CGt o = refl
      lift-jump pc CLe o = refl
      lift-jump pc CAl o = refl

      no-just : ∀ {x : HM.Maybe (List Write)} {ss} → x ≡ HM.Just ss → x ≡ HM.Nothing → ⊥
      no-just refl ()

      no-jump : ∀ i {o} → i ≡ Jump o → jumps i ≡ false → ⊥
      no-jump .(Jump _) refl ()

      -- the steps there are at an instruction's address, and at the next
      at-whole : ∀ {w ss a s e o s′} → In w ws → lift (+ pcOf w) (cond w) (insn w) ≡ HM.Just ss → a ≡ + adr w → Step a s e o s′
               → (e ≡ []) × (o ≡ to (+ nxOf w)) × (s′ ≡ step (pcOf w) (cond w) (insn w) s)
      at-whole {w} i l q (whole {w = v} p j l′) = case (once L j i (adr-inj {v} {w} (trans (sym p) q)))
        where case : v ≡ w → _
              case refl = refl , refl , refl
      at-whole {w} i l q (jump {w = v} {o} p j k) = case (once L j i (adr-inj {v} {w} (trans (sym p) q))) k
        where case : v ≡ w → insn v ≡ Jump o → _
              case refl k = ⊥-elim (no-just l (trans (cong (lift (+ pcOf w) (cond w)) k) (lift-jump (+ pcOf w) (cond w) o)))
      at-whole {w} i l q (asked {w = v} p j l′ _) = case (once L j i (adr-inj {v} {w} (trans (sym p) q))) l′
        where case : v ≡ w → lift (+ pcOf v) (cond v) (insn v) ≡ HM.Nothing → _
              case refl l′ = ⊥-elim (no-just l l′)
      at-whole {w} i l q (does {w = v} p j _ _ _ _) = ⊥-elim (apart4 (num w) (num v) (ℤP.+-injective (trans (sym q) p)))
      at-whole {w} i l q (homes {w = v} p j _) = ⊥-elim (apart4 (num w) (num v) (ℤP.+-injective (trans (sym q) p)))
      at-whole {w} i l q (calls {w = v} p j _ _) = ⊥-elim (apart4 (num w) (num v) (ℤP.+-injective (trans (sym q) p)))

      at-jump : ∀ {w o a s e x s′} → In w ws → insn w ≡ Jump o → a ≡ + adr w → Step a s e x s′
              → (e ≡ []) × (x ≡ to (+ goes (pcOf w) (nxOf w) (cond w) (Jump o) s)) × (s′ ≡ s)
      at-jump {w} {o} i k q (jump {w = v} {o′} p j k′) = case (once L j i (adr-inj {v} {w} (trans (sym p) q))) k′
        where case : v ≡ w → insn v ≡ Jump o′ → _
              case refl k′ = two (trans (sym k) k′)
                where two : Jump o ≡ Jump o′ → _
                      two refl = refl , refl , refl
      at-jump {w} {o} i k q (whole {w = v} p j l) = case (once L j i (adr-inj {v} {w} (trans (sym p) q))) l
        where case : v ≡ w → ∀ {ss} → lift (+ pcOf v) (cond v) (insn v) ≡ HM.Just ss → _
              case refl l = ⊥-elim (no-just l (trans (cong (lift (+ pcOf w) (cond w)) k) (lift-jump (+ pcOf w) (cond w) o)))
      at-jump {w} i k q (asked {w = v} p j _ n) = case (once L j i (adr-inj {v} {w} (trans (sym p) q))) n
        where case : v ≡ w → jumps (insn v) ≡ false → _
              case refl n = ⊥-elim (no-jump (insn w) k n)
      at-jump {w} i k q (does {w = v} p j _ _ _ _) = ⊥-elim (apart4 (num w) (num v) (ℤP.+-injective (trans (sym q) p)))
      at-jump {w} i k q (homes {w = v} p j _) = ⊥-elim (apart4 (num w) (num v) (ℤP.+-injective (trans (sym q) p)))
      at-jump {w} i k q (calls {w = v} p j _ _) = ⊥-elim (apart4 (num w) (num v) (ℤP.+-injective (trans (sym q) p)))

      at-asked : ∀ {w a s e x s′} → In w ws → lift (+ pcOf w) (cond w) (insn w) ≡ HM.Nothing → jumps (insn w) ≡ false → a ≡ + adr w → Step a s e x s′
               → (e ≡ []) × (x ≡ to (+ (if holds (cond w) (fl s) then suc (adr w) else nxOf w))) × (s′ ≡ s)
      at-asked {w} i l n q (asked {w = v} p j _ _) = case (once L j i (adr-inj {v} {w} (trans (sym p) q)))
        where case : v ≡ w → _
              case refl = refl , refl , refl
      at-asked {w} i l n q (whole {w = v} p j l′) = case (once L j i (adr-inj {v} {w} (trans (sym p) q))) l′
        where case : v ≡ w → ∀ {ss} → lift (+ pcOf v) (cond v) (insn v) ≡ HM.Just ss → _
              case refl l′ = ⊥-elim (no-just l′ l)
      at-asked {w} i l n q (jump {w = v} p j k) = ⊥-elim (case (once L j i (adr-inj {v} {w} (trans (sym p) q))) k)
        where case : v ≡ w → ∀ {o} → insn v ≡ Jump o → ⊥
              case refl k = no-jump (insn w) k n
      at-asked {w} i l n q (does {w = v} p j _ _ _ _) = ⊥-elim (apart4 (num w) (num v) (ℤP.+-injective (trans (sym q) p)))
      at-asked {w} i l n q (homes {w = v} p j _) = ⊥-elim (apart4 (num w) (num v) (ℤP.+-injective (trans (sym q) p)))
      at-asked {w} i l n q (calls {w = v} p j _ _) = ⊥-elim (apart4 (num w) (num v) (ℤP.+-injective (trans (sym q) p)))

      at-done : ∀ {w a s e x s′} → In w ws → atEnd (insn w) ≡ HM.Nothing → (Calls (insn w) → ⊥) → a ≡ + suc (adr w) → Step a s e x s′
              → (e ≡ []) × (x ≡ to (+ nxOf w)) × (s′ ≡ exec (pcOf w) (insn w) s)
      at-done {w} i n m q (does {w = v} p j _ _ _ _) = case (once L j i (adr-inj {v} {w} (cong (ℤ._- + 1) (trans (sym p) q))))
        where case : v ≡ w → _
              case refl = refl , refl , refl
      at-done {w} i n m q (homes {w = v} p j k)   = ⊥-elim (case (once L j i (adr-inj {v} {w} (cong (ℤ._- + 1) (trans (sym p) q)))) k)
        where case : v ≡ w → Returns (insn v) → ⊥
              case refl k = no (trans (sym k) n)
                where no : ∀ {t} → HM.Just t ≡ HM.Nothing → ⊥
                      no ()
      at-done {w} i n m q (calls {w = v} {o = o} p j k _) = ⊥-elim (case (once L j i (adr-inj {v} {w} (cong (ℤ._- + 1) (trans (sym p) q)))) k)
        where case : v ≡ w → insn v ≡ Link o → ⊥
              case refl k = m (o , k)
      at-done {w} i n m q (whole {w = v} p j _)   = ⊥-elim (apart4 (num v) (num w) (ℤP.+-injective (trans (sym p) q)))
      at-done {w} i n m q (jump {w = v} p j _)    = ⊥-elim (apart4 (num v) (num w) (ℤP.+-injective (trans (sym p) q)))
      at-done {w} i n m q (asked {w = v} p j _ _) = ⊥-elim (apart4 (num v) (num w) (ℤP.+-injective (trans (sym p) q)))

      at-home : ∀ {w a s e x s′} → In w ws → Returns (insn w) → a ≡ + suc (adr w) → Step a s e x s′
              → (e ≡ []) × (x ≡ ret) × (s′ ≡ exec (pcOf w) (insn w) s)
      at-home {w} i k q (homes {w = v} p j _) = case (once L j i (adr-inj {v} {w} (cong (ℤ._- + 1) (trans (sym p) q))))
        where case : v ≡ w → _
              case refl = refl , refl , refl
      at-home {w} i k q (does {w = v} p j _ _ n _) = ⊥-elim (case (once L j i (adr-inj {v} {w} (cong (ℤ._- + 1) (trans (sym p) q)))) n)
        where case : v ≡ w → atEnd (insn v) ≡ HM.Nothing → ⊥
              case refl n = no (trans (sym k) n)
                where no : ∀ {t} → HM.Just t ≡ HM.Nothing → ⊥
                      no ()
      at-home {w} i k q (calls {w = v} {o = o} p j k′ _) = ⊥-elim (case (once L j i (adr-inj {v} {w} (cong (ℤ._- + 1) (trans (sym p) q)))) k′)
        where case : v ≡ w → insn v ≡ Link o → ⊥
              case refl k′ = back-call k k′
      at-home {w} i k q (whole {w = v} p j _)   = ⊥-elim (apart4 (num v) (num w) (ℤP.+-injective (trans (sym p) q)))
      at-home {w} i k q (jump {w = v} p j _)    = ⊥-elim (apart4 (num v) (num w) (ℤP.+-injective (trans (sym p) q)))
      at-home {w} i k q (asked {w = v} p j _ _) = ⊥-elim (apart4 (num v) (num w) (ℤP.+-injective (trans (sym p) q)))

      at-call : ∀ {w a s e x s′ o} → In w ws → insn w ≡ Link o → a ≡ + suc (adr w) → Step a s e x s′
              → (x ≡ to (+ nxOf w)) × Done C (plus (pcOf w) o) (exec (pcOf w) (insn w) s) e s′
      at-call {w} {s = s} {e} {s′ = s′} {o = o} i k q (calls {w = v} {o = o′} p j k′ d) = case (once L j i (adr-inj {v} {w} (cong (ℤ._- + 1) (trans (sym p) q)))) k′ d
        where case : v ≡ w → insn v ≡ Link o′ → Done C (plus (pcOf v) o′) (exec (pcOf v) (insn v) s) e s′
                   → (to (+ nxOf v) ≡ to (+ nxOf w)) × Done C (plus (pcOf w) o) (exec (pcOf w) (insn w) s) e s′
              case refl k′ d = refl , subst (λ z → Done C (plus (pcOf w) z) (exec (pcOf w) (insn w) s) e s′) (link-inj (trans (sym k′) k)) d
                where link-inj : ∀ {a b} → Link a ≡ Link b → a ≡ b
                      link-inj refl = refl
      at-call {w} {o = o} i k q (does {w = v} p j _ _ _ m) = ⊥-elim (case (once L j i (adr-inj {v} {w} (cong (ℤ._- + 1) (trans (sym p) q)))) m)
        where case : v ≡ w → (Calls (insn v) → ⊥) → ⊥
              case refl m = m (o , k)
      at-call {w} i k q (homes {w = v} p j k′) = ⊥-elim (case (once L j i (adr-inj {v} {w} (cong (ℤ._- + 1) (trans (sym p) q)))) k′)
        where case : v ≡ w → Returns (insn v) → ⊥
              case refl k′ = back-call k′ k
      at-call {w} i k q (whole {w = v} p j _)   = ⊥-elim (apart4 (num v) (num w) (ℤP.+-injective (trans (sym p) q)))
      at-call {w} i k q (jump {w = v} p j _)    = ⊥-elim (apart4 (num v) (num w) (ℤP.+-injective (trans (sym p) q)))
      at-call {w} i k q (asked {w = v} p j _ _) = ⊥-elim (apart4 (num v) (num w) (ℤP.+-injective (trans (sym p) q)))

      -- where a run is cut
      not-first : ∀ {w a s e} → a ≡ + adr w → Stop a s e → ⊥
      not-first {w} q (inside {w = v} p j _ _) = apart4 (num w) (num v) (ℤP.+-injective (trans (sym q) p))

      not-other : ∀ {w a s e} → In w ws → (Calls (insn w) → ⊥) → a ≡ + suc (adr w) → Stop a s e → ⊥
      not-other {w} i m q (inside {w = v} {o = o} p j k _) = case (once L j i (adr-inj {v} {w} (cong (ℤ._- + 1) (trans (sym p) q)))) k
        where case : v ≡ w → insn v ≡ Link o → ⊥
              case refl k = m (o , k)

      cut-call : ∀ {w a s e o} → In w ws → insn w ≡ Link o → a ≡ + suc (adr w) → Stop a s e → Cut C (plus (pcOf w) o) (exec (pcOf w) (insn w) s) e
      cut-call {w} {s = s} {e} {o} i k q (inside {w = v} {o = o′} p j k′ d) = case (once L j i (adr-inj {v} {w} (cong (ℤ._- + 1) (trans (sym p) q)))) k′ d
        where case : v ≡ w → insn v ≡ Link o′ → Cut C (plus (pcOf v) o′) (exec (pcOf v) (insn v) s) e → Cut C (plus (pcOf w) o) (exec (pcOf w) (insn w) s) e
              case refl k′ d = subst (λ z → Cut C (plus (pcOf w) z) (exec (pcOf w) (insn w) s) e) (link-inj (trans (sym k′) k)) d
                where link-inj : ∀ {a b} → Link a ≡ Link b → a ≡ b
                      link-inj refl = refl

      around-two : ∀ a pc nx c i → jumps i ≡ false → around cv (lcOverlaps cfg) tmp a pc nx c i
                 ≡ MkPiece a nx [] (HM.Just (branch c (addI a (+ 1)) nx)) ∷ MkPiece (addI a (+ 1)) nx (stmtsOf cv (lcOverlaps cfg) tmp pc i) (atEnd i) ∷ []
      around-two a pc nx c (Jump o)              ()
      around-two a pc nx c Back                  e = refl
      around-two a pc nx c (Link _)              e = refl
      around-two a pc nx c (Leave _ _ _ _)       e = refl
      around-two a pc nx c (DataP _ _ _ _ _)     e = refl
      around-two a pc nx c (Test _ _ _)          e = refl
      around-two a pc nx c (MulA _ _ _ _ _)      e = refl
      around-two a pc nx c (MulS _ _ _ _)        e = refl
      around-two a pc nx c (Long _ _ _ _ _ _ _)  e = refl
      around-two a pc nx c (Maal _ _ _ _)        e = refl
      around-two a pc nx c (Top _ _)             e = refl
      around-two a pc nx c (Zeros _ _)           e = refl
      around-two a pc nx c (Bits _ _ _ _ _ _)    e = refl
      around-two a pc nx c (Insert _ _ _ _)      e = refl
      around-two a pc nx c (Ldr _ _ _ _)         e = refl
      around-two a pc nx c (Str _ _ _)           e = refl
      around-two a pc nx c (Ldm _ _ _ _)         e = refl
      around-two a pc nx c (Stm _ _ _ _)         e = refl

      plus1 : ∀ n → addI (+ n) (+ 1) ≡ + suc n
      plus1 n = cong +_ (NP.+-comm n 1)

      to-if : ∀ b {m n : ℕ} → to (if b then + m else + n) ≡ to (+ (if b then m else n))
      to-if true  = refl
      to-if false = refl

    right : ∀ w → In w ws → ∀ {p} → In p (piecesOf w) → RightP M _≈_ p
    right w i = by (lift (+ pcOf w) (cond w) (insn w)) refl
      where
      a = + adr w
      nx = + nxOf w

      wholly : ∀ {ss} → lift (+ pcOf w) (cond w) (insn w) ≡ HM.Just ss → Falls M _≈_ a (run (lcOverlaps cfg) tmp ss) nx
      wholly {ss} l = record { runs = λ ag st → case ag (at-whole i l refl st) ; cuts = λ _ h → ⊥-elim (not-first {w} refl h) }
        where
        case : ∀ {σ s e o s′} → σ ≈ s → (e ≡ []) × (o ≡ to nx) × (s′ ≡ step (pcOf w) (cond w) (insn w) s)
           → (o ≡ to nx) × ∃ λ τ → Exec σ (run (lcOverlaps cfg) tmp ss) τ e × τ ≈ s′
        case ag (refl , refl , refl) = refl , lift-ok fl-rows ag (low L i) (cond w) (insn w) (good L i) l

      branches : ∀ {σ s x t} m → σ ≈ s → t ≡ + m → x ≡ to (+ (if holds (cond w) (fl s) then m else nxOf w))
               → ∃ λ n → Go σ (branch (cond w) t nx) n × Meets M _≈_ n x
      branches {σ} {s} m ag refl refl = case (tested (cond w) {+ m} {nx} {σ} {s} (proj₁ (round-ok fl-rows ag (low L i) (cond w) (insn w) (good L i))))
        where case : _ → _
              case (n , g , mt) = n , g , subst (Meets M _≈_ n) (to-if (holds (cond w) (fl s))) mt

      jumped : ∀ o → insn w ≡ Jump o → Ends M _≈_ a [] (branch (cond w) (modI (addI (+ pcOf w) o) (pow2 (+ 32))) nx)
      jumped o k = record { runs = λ ag st → case ag (at-jump i k refl st) ; cuts = λ _ h → ⊥-elim (not-first {w} refl h) }
        where
        case : ∀ {σ s e x s′} → σ ≈ s → (e ≡ []) × (x ≡ to (+ goes (pcOf w) (nxOf w) (cond w) (Jump o) s)) × (s′ ≡ s)
           → ∃ λ τ → ∃ λ n → Exec σ [] τ e × Go τ (branch (cond w) (modI (addI (+ pcOf w) o) (pow2 (+ 32))) nx) n × Meets M _≈_ n x × τ ≈ s′
        case {σ} {s} ag (refl , refl , refl) = two (branches (plus (pcOf w) o) ag (mod2I-ok 32 (+ pcOf w ℤ.+ o)) refl)
          where two : _ → _
                two (n , g , mt) = σ , n , xNil , g , mt , ag

      asks : lift (+ pcOf w) (cond w) (insn w) ≡ HM.Nothing → jumps (insn w) ≡ false → Ends M _≈_ a [] (branch (cond w) (addI a (+ 1)) nx)
      asks l n = record { runs = λ ag st → case ag (at-asked i l n refl st) ; cuts = λ _ h → ⊥-elim (not-first {w} refl h) }
        where
        case : ∀ {σ s e x s′} → σ ≈ s → (e ≡ []) × (x ≡ to (+ (if holds (cond w) (fl s) then suc (adr w) else nxOf w))) × (s′ ≡ s)
           → ∃ λ τ → ∃ λ n → Exec σ [] τ e × Go τ (branch (cond w) (addI a (+ 1)) nx) n × Meets M _≈_ n x × τ ≈ s′
        case {σ} ag (refl , refl , refl) = two (branches (suc (adr w)) ag (plus1 (adr w)) refl)
          where two : _ → _
                two (n , g , mt) = σ , n , xNil , g , mt , ag

      acts : atEnd (insn w) ≡ HM.Nothing → (Calls (insn w) → ⊥) → Falls M _≈_ (addI a (+ 1)) (run (lcOverlaps cfg) tmp (writes (+ pcOf w) (insn w))) nx
      acts n m = record { runs = λ ag st → case ag (at-done i n m (plus1 (adr w)) st) ; cuts = λ _ h → ⊥-elim (not-other i m (plus1 (adr w)) h) }
        where
        case : ∀ {σ s e o s′} → σ ≈ s → (e ≡ []) × (o ≡ to nx) × (s′ ≡ exec (pcOf w) (insn w) s)
           → (o ≡ to nx) × ∃ λ τ → Exec σ (run (lcOverlaps cfg) tmp (writes (+ pcOf w) (insn w))) τ e × τ ≈ s′
        case ag (refl , refl , refl) = refl , exec-ok fl-rows ag (low L i) (insn w) (good L i)

      goes-home : Returns (insn w) → Ends M _≈_ (addI a (+ 1)) (run (lcOverlaps cfg) tmp (writes (+ pcOf w) (insn w))) (TRet [])
      goes-home k = record { runs = λ ag st → case ag (at-home i k (plus1 (adr w)) st) ; cuts = λ _ h → ⊥-elim (not-other i (λ c → back-call k (proj₂ c)) (plus1 (adr w)) h) }
        where
        case : ∀ {σ s e x s′} → σ ≈ s → (e ≡ []) × (x ≡ ret) × (s′ ≡ exec (pcOf w) (insn w) s)
             → ∃ λ τ → ∃ λ n → Exec σ (run (lcOverlaps cfg) tmp (writes (+ pcOf w) (insn w))) τ e × Go τ (TRet []) n × Meets M _≈_ n x × τ ≈ s′
        case ag (refl , refl , refl) = two (exec-ok fl-rows ag (low L i) (insn w) (good L i))
          where two : _ → _
                two (τ , x , ag′) = τ , goRet [] , x , gRet , mBack , ag′

      -- a call: lr written, and the callee as the world has it
      callee : ∀ {o} → insn w ≡ Link o → Falls M _≈_ (addI a (+ 1)) (stmtsOf cv (lcOverlaps cfg) tmp (+ pcOf w) (insn w)) nx
      callee {o} k = record { runs = λ ag st → case ag (at-call i k (plus1 (adr w)) st) ; cuts = λ ag h → cuts′ ag (cut-call i k (plus1 (adr w)) h) }
        where
        t = plus (pcOf w) o
        theCall = Call (Const W32 (addI (+ pcOf w) o)) (cv (modI (addI (+ pcOf w) o) (pow2 (+ 32)))) [] []
        is : stmtsOf cv (lcOverlaps cfg) tmp (+ pcOf w) (insn w) ≡ run (lcOverlaps cfg) tmp (writes (+ pcOf w) (insn w)) ++ theCall ∷ []
        is = subst (λ y → stmtsOf cv (lcOverlaps cfg) tmp (+ pcOf w) y ≡ run (lcOverlaps cfg) tmp (writes (+ pcOf w) y) ++ theCall ∷ []) (sym k)
               (sym (append (run (lcOverlaps cfg) tmp (writes (+ pcOf w) (Link o))) (theCall ∷ [])))
          where append : ∀ (x y : List Stmt) → x ++ y ≡ x HP.++ y
                append []      y = refl
                append (z ∷ x) y = cong (z ∷_) (append x y)
        conv : cv (+ t) ≡ cv (modI (addI (+ pcOf w) o) (pow2 (+ 32)))
        conv = cong cv (sym (mod2I-ok 32 (+ pcOf w ℤ.+ o)))
        before = λ {σ s} (ag : σ ≈ s) → exec-ok fl-rows ag (low L i) (insn w) (good L i)
        case : ∀ {σ s e x s′} → σ ≈ s → (x ≡ to nx) × Done C t (exec (pcOf w) (insn w) s) e s′
             → (x ≡ to nx) × ∃ λ τ → Exec σ (stmtsOf cv (lcOverlaps cfg) tmp (+ pcOf w) (insn w)) τ e × τ ≈ s′
        case {σ} {e = e} {s′ = s′} ag (x , d) = x , two (before ag)
          where
          Goal = ∃ λ τ → Exec σ (stmtsOf cv (lcOverlaps cfg) tmp (+ pcOf w) (insn w)) τ e × τ ≈ s′
          two : (∃ λ τ → Exec σ (run (lcOverlaps cfg) tmp (writes (+ pcOf w) (insn w))) τ [] × τ ≈ exec (pcOf w) (insn w) _) → Goal
          two (τ , r , ag′) = three (done-ok W ag′ d)
            where three : (∃ λ σ′ → done Wd t (callGs cfg t [] []) (callGv cfg (regs τ) t [] []) (cv (+ t)) τ σ′ e × σ′ ≈ s′) → Goal
                  three (σ′ , dn , ag″) = σ′ , subst (λ ss → Exec σ ss σ′ e) (sym is)
                    (subst (Exec σ _ σ′) (++-identityʳ e) (exec-++ r (xCons (xCall refl refl (subst (λ c → done Wd t (callGs cfg t [] []) (callGv cfg (regs τ) t [] []) c τ σ′ e) conv dn) (λ _ ())) xNil))) , ag″
        cuts′ : ∀ {σ s e} → σ ≈ s → Cut C t (exec (pcOf w) (insn w) s) e → ExecCut σ (stmtsOf cv (lcOverlaps cfg) tmp (+ pcOf w) (insn w)) e
        cuts′ {σ} {e = e} ag d = two (before ag)
          where
          two : (∃ λ τ → Exec σ (run (lcOverlaps cfg) tmp (writes (+ pcOf w) (insn w))) τ [] × τ ≈ exec (pcOf w) (insn w) _) → ExecCut σ (stmtsOf cv (lcOverlaps cfg) tmp (+ pcOf w) (insn w)) e
          two (τ , r , ag′) = subst (λ ss → ExecCut σ ss e) (sym is)
            (exec-cut-++ r (cHere (xCallCut refl refl (subst (λ c → World.cut Wd t (callGs cfg t [] []) (callGv cfg (regs τ) t [] []) c τ e) conv (cut-in W ag′ d)))))

      last-right : Returns (insn w) ⊎ atEnd (insn w) ≡ HM.Nothing → Calls (insn w) ⊎ (Calls (insn w) → ⊥)
                 → Right M _≈_ (addI a (+ 1)) nx (stmtsOf cv (lcOverlaps cfg) tmp (+ pcOf w) (insn w)) (atEnd (insn w))
      last-right (inj₁ k) _        = subst (λ ss → Right M _≈_ (addI a (+ 1)) nx ss (atEnd (insn w))) (sym (no-call (+ pcOf w) (insn w) (λ c → back-call k (proj₂ c))))
        (subst (Right M _≈_ (addI a (+ 1)) nx _) (sym k) (off (goes-home k)))
      last-right (inj₂ n) (inj₂ m) = subst (λ ss → Right M _≈_ (addI a (+ 1)) nx ss (atEnd (insn w))) (sym (no-call (+ pcOf w) (insn w) m))
        (subst (Right M _≈_ (addI a (+ 1)) nx _) (sym n) (on (acts n m)))
      last-right (inj₂ n) (inj₁ c) = subst (Right M _≈_ (addI a (+ 1)) nx _) (sym n) (on (callee (proj₂ c)))

      by : ∀ x → lift (+ pcOf w) (cond w) (insn w) ≡ x → ∀ {p}
         → In p (plain (lcOverlaps cfg) tmp a nx x (around cv (lcOverlaps cfg) tmp a (+ pcOf w) nx (cond w) (insn w))) → RightP M _≈_ p
      by (HM.Just ss) l in-here        = on (wholly l)
      by (HM.Just ss) l (in-there ())
      by HM.Nothing   l {p} j          = two (jump-of (insn w))
        where
        two : (∃ λ o → insn w ≡ Jump o) ⊎ jumps (insn w) ≡ false → RightP M _≈_ p
        two (inj₁ (o , k)) = one (subst (λ y → In p (around cv (lcOverlaps cfg) tmp a (+ pcOf w) nx (cond w) y)) k j)
          where one : In p (MkPiece a nx [] (HM.Just (branch (cond w) (modI (addI (+ pcOf w) o) (pow2 (+ 32))) nx)) ∷ []) → RightP M _≈_ p
                one in-here = off (jumped o k)
                one (in-there ())
        two (inj₂ n) = one (subst (In p) (around-two a (+ pcOf w) nx (cond w) (insn w) n) j)
          where one : In p (MkPiece a nx [] (HM.Just (branch (cond w) (addI a (+ 1)) nx)) ∷ MkPiece (addI a (+ 1)) nx (stmtsOf cv (lcOverlaps cfg) tmp (+ pcOf w) (insn w)) (atEnd (insn w)) ∷ []) → RightP M _≈_ p
                one in-here            = off (asks l n)
                one (in-there in-here) = last-right (back-of (insn w)) (call-of (insn w))
                one (in-there (in-there ()))

    -- each piece is a word's, and every step is from a piece's address
    split : ∀ {p : Piece} xs {ys} → In p (xs HP.++ ys) → In p xs ⊎ In p ys
    split []       i            = inj₂ i
    split (x ∷ xs) in-here      = inj₁ in-here
    split {p} (x ∷ xs) {ys} (in-there i) = on′ (split xs i)
      where on′ : In p xs ⊎ In p ys → In p (x ∷ xs) ⊎ In p ys
            on′ (inj₁ j) = inj₁ (in-there j)
            on′ (inj₂ j) = inj₂ j

    joinˡ : ∀ {p : Piece} xs {ys} → In p xs → In p (xs HP.++ ys)
    joinˡ (x ∷ xs) in-here      = in-here
    joinˡ (x ∷ xs) (in-there i) = in-there (joinˡ xs i)

    joinʳ : ∀ {p : Piece} xs {ys} → In p ys → In p (xs HP.++ ys)
    joinʳ []       i = i
    joinʳ (x ∷ xs) i = in-there (joinʳ xs i)

    of-word : ∀ vs {p} → In p (piecesAll vs) → ∃ λ w → In w vs × In p (piecesOf w)
    of-word (v ∷ vs) {p} i = at (split (piecesOf v) i)
      where at : In p (piecesOf v) ⊎ In p (piecesAll vs) → ∃ λ w → In w (v ∷ vs) × In p (piecesOf w)
            at (inj₁ j) = v , in-here , j
            at (inj₂ j) = up (of-word vs j)
              where up : (∃ λ w → In w vs × In p (piecesOf w)) → ∃ λ w → In w (v ∷ vs) × In p (piecesOf w)
                    up (w , k , l) = w , in-there k , l

    to-word : ∀ vs {w p} → In w vs → In p (piecesOf w) → In p (piecesAll vs)
    to-word (v ∷ vs) in-here      j = joinˡ (piecesOf v) j
    to-word (v ∷ vs) (in-there i) j = joinʳ (piecesOf v) (to-word vs i j)

    Here : ℤ → Set
    Here a = ∃ λ p → In p (piecesAll ws) × pcAt p ≡ a

    piece₁ : ∀ w → ∃ λ p → In p (piecesOf w) × pcAt p ≡ + adr w
    piece₁ w = by (lift (+ pcOf w) (cond w) (insn w))
      where
      two : (∃ λ o → insn w ≡ Jump o) ⊎ jumps (insn w) ≡ false → ∃ λ p → In p (around cv (lcOverlaps cfg) tmp (+ adr w) (+ pcOf w) (+ nxOf w) (cond w) (insn w)) × pcAt p ≡ + adr w
      two (inj₁ (o , k)) = p₀ , subst (λ y → In p₀ (around cv (lcOverlaps cfg) tmp (+ adr w) (+ pcOf w) (+ nxOf w) (cond w) y)) (sym k) in-here , refl
        where p₀ = MkPiece (+ adr w) (+ nxOf w) [] (HM.Just (branch (cond w) (modI (addI (+ pcOf w) o) (pow2 (+ 32))) (+ nxOf w)))
      two (inj₂ n) = MkPiece (+ adr w) (+ nxOf w) [] (HM.Just (branch (cond w) (addI (+ adr w) (+ 1)) (+ nxOf w)))
        , subst (In _) (sym (around-two (+ adr w) (+ pcOf w) (+ nxOf w) (cond w) (insn w) n)) in-here , refl
      by : ∀ x → ∃ λ p → In p (plain (lcOverlaps cfg) tmp (+ adr w) (+ nxOf w) x (around cv (lcOverlaps cfg) tmp (+ adr w) (+ pcOf w) (+ nxOf w) (cond w) (insn w))) × pcAt p ≡ + adr w
      by (HM.Just ss) = _ , in-here , refl
      by HM.Nothing   = two (jump-of (insn w))

    piece₂ : ∀ w → lift (+ pcOf w) (cond w) (insn w) ≡ HM.Nothing → jumps (insn w) ≡ false → ∃ λ p → In p (piecesOf w) × pcAt p ≡ + suc (adr w)
    piece₂ w l n = p₀ , subst (λ x → In p₀ (plain (lcOverlaps cfg) tmp (+ adr w) (+ nxOf w) x (around cv (lcOverlaps cfg) tmp (+ adr w) (+ pcOf w) (+ nxOf w) (cond w) (insn w)))) (sym l)
        (subst (In p₀) (sym (around-two (+ adr w) (+ pcOf w) (+ nxOf w) (cond w) (insn w) n)) (in-there in-here))
      , plus1 (adr w)
      where p₀ = MkPiece (addI (+ adr w) (+ 1)) (+ nxOf w) (stmtsOf cv (lcOverlaps cfg) tmp (+ pcOf w) (insn w)) (atEnd (insn w))

    stepped : ∀ {a s e o s′} → Step a s e o s′ → Here a
    stepped (whole {w = w} p i l)   = at w i p (piece₁ w)
      where at : ∀ w → In w ws → ∀ {a} → a ≡ + adr w → (∃ λ p → In p (piecesOf w) × pcAt p ≡ + adr w) → Here a
            at w i refl (p , j , q) = p , to-word ws i j , q
    stepped (jump {w = w} p i k)    = at w i p (piece₁ w)
      where at : ∀ w → In w ws → ∀ {a} → a ≡ + adr w → (∃ λ p → In p (piecesOf w) × pcAt p ≡ + adr w) → Here a
            at w i refl (p , j , q) = p , to-word ws i j , q
    stepped (homes {w = w} p i k)   = at w i p (piece₂ w (proj₁ (lift-back (+ pcOf w) (cond w) (insn w) k)) (proj₂ (lift-back (+ pcOf w) (cond w) (insn w) k)))
      where at : ∀ w → In w ws → ∀ {a} → a ≡ + suc (adr w) → (∃ λ p → In p (piecesOf w) × pcAt p ≡ + suc (adr w)) → Here a
            at w i refl (p , j , q) = p , to-word ws i j , q
    stepped (asked {w = w} p i l n) = at w i p (piece₁ w)
      where at : ∀ w → In w ws → ∀ {a} → a ≡ + adr w → (∃ λ p → In p (piecesOf w) × pcAt p ≡ + adr w) → Here a
            at w i refl (p , j , q) = p , to-word ws i j , q
    stepped (does {w = w} p i l n _ _) = at w i p (piece₂ w l n)
      where at : ∀ w → In w ws → ∀ {a} → a ≡ + suc (adr w) → (∃ λ p → In p (piecesOf w) × pcAt p ≡ + suc (adr w)) → Here a
            at w i refl (p , j , q) = p , to-word ws i j , q
    stepped (calls {w = w} p i k _) = at w i p (piece₂ w (proj₁ (lift-link (+ pcOf w) (cond w) k)) (proj₂ (lift-link (+ pcOf w) (cond w) k)))
      where at : ∀ w → In w ws → ∀ {a} → a ≡ + suc (adr w) → (∃ λ p → In p (piecesOf w) × pcAt p ≡ + suc (adr w)) → Here a
            at w i refl (p , j , q) = p , to-word ws i j , q

    halted : ∀ {a s e} → Stop a s e → Here a
    halted (inside {w = w} p i k _) = at w i p (piece₂ w (proj₁ (lift-link (+ pcOf w) (cond w) k)) (proj₂ (lift-link (+ pcOf w) (cond w) k)))
      where at : ∀ w → In w ws → ∀ {a} → a ≡ + suc (adr w) → (∃ λ p → In p (piecesOf w) × pcAt p ≡ + suc (adr w)) → Here a
            at w i refl (p , j , q) = p , to-word ws i j , q

  -- | Where the blocks begin: at the entry, and where the pieces' ends go.
  Heads : ℤ → ℤ → Set
  Heads entry a = memberM a (setOf (entry ∷ headsOf (piecesAll ws))) ≡ HP.True

  -- | What the instructions do from the entry until they return, the
  -- function's blocks do, whatever it has for holes.
  arm-run : Agreed cv C → Listed ws → Flat → ∀ hole entry {home σ s e end} → σ ≈ s → Walk home (Heads entry) entry s e end
          → Like (arm (Heads entry)) _≈_ (cut hole entry (piecesAll ws)) entry σ e end
  arm-run W L f hole entry ag r =
    cut-ok M _≈_ hole entry (piecesAll ws) (λ h → h) (λ h → h) (λ j → each (of-word W L f (Heads entry) ws j)) (stepped W L f (Heads entry)) (halted W L f (Heads entry)) ag (to-steps r)
    where
    M = arm (Heads entry)
    each : ∀ {p} → (∃ λ w → In w ws × In p (piecesOf w)) → RightP M _≈_ p
    each (w , i , j) = right W L f (Heads entry) w i j

  -- | The same of a run that returns: so do the blocks, in the same state.
  arm-returns : Agreed cv C → Listed ws → Flat → ∀ hole entry {home σ s e s′} → σ ≈ s → Walk home (Heads entry) entry s e (back s′)
              → ∃ λ xs → ∃ λ τ → Runs (cut hole entry (piecesAll ws)) entry σ e (fRet xs τ) × τ ≈ s′
  arm-returns W L f hole entry ag r = case (arm-run W L f hole entry ag r)
    where
    case : ∀ {σ e s′} → Like (arm (Heads entry)) _≈_ (cut hole entry (piecesAll ws)) entry σ e (back s′)
         → ∃ λ xs → ∃ λ τ → Runs (cut hole entry (piecesAll ws)) entry σ e (fRet xs τ) × τ ≈ s′
    case (_ , r , sRet a) = _ , _ , r , a
