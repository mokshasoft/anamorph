-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads modules agda2hs compiles; formal/check.sh refuses
-- what --safe would.)
--
-- A run of ARM's instructions from a function's entry until it returns is a
-- run of the blocks their pieces are cut into, and returns in the same
-- state (`arm-run`): for a function of the instructions proved so far (so
-- without calls yet), whatever its branches, and wherever they go.
--
-- Where a run ends. A `bx lr` returns when lr is what it was at the entry
-- (`home`); a run that comes to one with another lr goes where that says,
-- and nothing is claimed of it. Nor is anything of a run that is cut before
-- it returns (at a hole, say) but that the blocks have one cut too: these
-- instructions have no events.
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
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (just)
import Data.Nat.Properties as NP
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import Anamorph.Flow.Sem.Graph
open import Anamorph.IR.EvalI.Model using (mod2I-ok)
open import Anamorph.IR.Stmt using (TGoto; TIf; TRet)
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

piecesOf : Word → List Piece
piecesOf w = pieces (lcOverlaps cfg) tmp (+ adr w) (+ pcOf w) (+ nxOf w) (cond w) (insn w)

piecesAll : List Word → List Piece
piecesAll []       = []
piecesAll (w ∷ ws) = piecesOf w HP.++ piecesAll ws

module _ (ws : List Word) where

  -- | ARM's steps, at an address: all but the returns that are taken.
  data StepA : ℤ → State → ℤ → State → Set where
    stepA : ∀ {w s} → In w ws → (insn w ≡ Back → holds (cond w) (fl s) ≡ false)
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
    homes : ∀ {a w s} → a ≡ + suc (adr w) → In w ws → insn w ≡ Back → Step a s [] ret s
    does  : ∀ {a w s} → a ≡ + suc (adr w) → In w ws → lift (+ pcOf w) (cond w) (insn w) ≡ HM.Nothing → jumps (insn w) ≡ false → atEnd (insn w) ≡ HM.Nothing
          → Step a s [] (to (+ nxOf w)) (exec (pcOf w) (insn w) s)

  module _ (Hd : ℤ → Set) where
    arm : Machine State
    arm = record { step = Step ; halt = λ _ _ _ → ⊥ ; Head = Hd }

  -- | Runs of the instructions, until they return to home, or are cut at a
  -- head.
  data Walk (home : ℕ) (Hd : ℤ → Set) : ℤ → State → End State → Set where
    stop : ∀ {a s} → Hd a → Walk home Hd a s cutE
    left : ∀ {w s} → In w ws → insn w ≡ Back → holds (cond w) (fl s) ≡ true → reg s LR ≡ home → Walk home Hd (+ adr w) s (back s)
    go   : ∀ {a s a′ s′ end} → StepA a s a′ s′ → Walk home Hd a′ s′ end → Walk home Hd a s end

  -- -------------------------------------------------------------------------
  -- ARM's steps are the machine's

  private
    next-plain : ∀ pc nx c i s → jumps i ≡ false → goes pc nx c i s ≡ nx
    next-plain pc nx c (Jump o)             s ()
    next-plain pc nx c Back                 s e = refl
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

    lift-back : ∀ pc c → lift pc c Back ≡ HM.Nothing
    lift-back pc CEq = refl
    lift-back pc CNe = refl
    lift-back pc CCs = refl
    lift-back pc CCc = refl
    lift-back pc CMi = refl
    lift-back pc CPl = refl
    lift-back pc CVs = refl
    lift-back pc CVc = refl
    lift-back pc CHi = refl
    lift-back pc CLs = refl
    lift-back pc CGe = refl
    lift-back pc CLt = refl
    lift-back pc CGt = refl
    lift-back pc CLe = refl
    lift-back pc CAl = refl

    back-of : ∀ i → i ≡ Back ⊎ atEnd i ≡ HM.Nothing
    back-of Back                 = inj₁ refl
    back-of (Jump o)             = inj₂ refl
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

  to-steps : ∀ {home Hd a s end} → Walk home Hd a s end → ∃ λ e → MRuns (arm Hd) a s e end
  to-steps (stop h) = [] , mCut h
  to-steps {Hd = Hd} (left {w} {s} i k h _) =
    [] , mStep (subst (λ b → Step (+ adr w) s [] (to (+ (if b then suc (adr w) else nxOf w))) s) h
                 (asked refl i (trans (cong (lift (+ pcOf w) (cond w)) k) (lift-back (+ pcOf w) (cond w))) (cong jumps k)))
           (mRet (homes refl i k))
  to-steps {Hd = Hd} {end = end} (go {s = s} (stepA {w} i nb) r) = case (jump-of (insn w)) (to-steps r)
    where
    Goal = ∃ λ e → MRuns (arm Hd) (+ adr w) s e end
    then′ = + goes (pcOf w) (nxOf w) (cond w) (insn w) s
    after = step (pcOf w) (cond w) (insn w) s
    test : ∀ {b} → lift (+ pcOf w) (cond w) (insn w) ≡ HM.Nothing → jumps (insn w) ≡ false → holds (cond w) (fl s) ≡ b
         → Step (+ adr w) s [] (to (+ (if b then suc (adr w) else nxOf w))) s
    test l n h = subst (λ b → Step (+ adr w) s [] (to (+ (if b then suc (adr w) else nxOf w))) s) h (asked refl i l n)
    plainly : jumps (insn w) ≡ false → ∀ x → lift (+ pcOf w) (cond w) (insn w) ≡ x → (∃ λ e → MRuns (arm Hd) (+ nxOf w) after e end) → Goal
    plainly n (HM.Just ss) l (e , r) = e , mStep (whole refl i l) r
    plainly n HM.Nothing   l (e , r) = by (holds (cond w) (fl s)) refl r
      where
      by : ∀ b → holds (cond w) (fl s) ≡ b → MRuns (arm Hd) (+ nxOf w) (if b then exec (pcOf w) (insn w) s else s) e end → Goal
      by true  h r = ends (back-of (insn w))
        where
        ends : insn w ≡ Back ⊎ atEnd (insn w) ≡ HM.Nothing → Goal
        ends (inj₁ k) = ⊥-elim (no (trans (sym h) (nb k)))
          where no : true ≡ false → ⊥
                no ()
        ends (inj₂ q) = e , mStep (test l n h) (mStep (does refl i l n q) r)
      by false h r = e , mStep (test l n h) r
    case : (∃ λ o → insn w ≡ Jump o) ⊎ jumps (insn w) ≡ false → (∃ λ e → MRuns (arm Hd) then′ after e end) → Goal
    case (inj₁ (o , q)) (e , r) = e , mStep (jump refl i q)
      (subst (λ x → MRuns (arm Hd) (+ goes (pcOf w) (nxOf w) (cond w) x s) s e end) q
        (subst (λ y → MRuns (arm Hd) then′ y e end) (trans (cong (λ x → step (pcOf w) (cond w) x s) q) (step-jump (pcOf w) (cond w) o s)) r))
    case (inj₂ n) r = plainly n _ refl (subst (λ x → ∃ λ e → MRuns (arm Hd) (+ x) after e end) (next-plain (pcOf w) (nxOf w) (cond w) (insn w) s n) r)

  -- -------------------------------------------------------------------------
  -- Each piece is right

  -- | One instruction at each address, all in the lower 2^32, and proved.
  record Listed : Set where
    field
      once  : ∀ {v w} → In v ws → In w ws → num v ≡ num w → v ≡ w
      low   : ∀ {w} → In w ws → pcOf w < 2 ^ 32
      good  : ∀ {w} → In w ws → Good (insn w)
  open Listed

  private
    adr-inj : ∀ {v w} → + adr v ≡ + adr w → num v ≡ num w
    adr-inj {v} {w} e = NP.*-cancelʳ-≡ (num v) (num w) 4 (ℤP.+-injective e)

    -- four times a number is not one more than four times another
    apart4 : ∀ m n → m ℕ.* 4 ≡ suc (n ℕ.* 4) → ⊥
    apart4 zero    n       ()
    apart4 (suc m) zero    ()
    apart4 (suc m) (suc n) e = apart4 m n (NP.suc-injective (NP.suc-injective (NP.suc-injective (NP.suc-injective e))))

  module _ (L : Listed) (fl-rows : Flat) (Hd : ℤ → Set) where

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
      at-whole {w} i l q (does {w = v} p j _ _ _) = ⊥-elim (apart4 (num w) (num v) (ℤP.+-injective (trans (sym q) p)))
      at-whole {w} i l q (homes {w = v} p j _) = ⊥-elim (apart4 (num w) (num v) (ℤP.+-injective (trans (sym q) p)))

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
      at-jump {w} i k q (does {w = v} p j _ _ _) = ⊥-elim (apart4 (num w) (num v) (ℤP.+-injective (trans (sym q) p)))
      at-jump {w} i k q (homes {w = v} p j _) = ⊥-elim (apart4 (num w) (num v) (ℤP.+-injective (trans (sym q) p)))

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
      at-asked {w} i l n q (does {w = v} p j _ _ _) = ⊥-elim (apart4 (num w) (num v) (ℤP.+-injective (trans (sym q) p)))
      at-asked {w} i l n q (homes {w = v} p j _) = ⊥-elim (apart4 (num w) (num v) (ℤP.+-injective (trans (sym q) p)))

      at-done : ∀ {w a s e x s′} → In w ws → atEnd (insn w) ≡ HM.Nothing → a ≡ + suc (adr w) → Step a s e x s′
              → (e ≡ []) × (x ≡ to (+ nxOf w)) × (s′ ≡ exec (pcOf w) (insn w) s)
      at-done {w} i n q (does {w = v} p j _ _ _) = case (once L j i (adr-inj {v} {w} (cong (ℤ._- + 1) (trans (sym p) q))))
        where case : v ≡ w → _
              case refl = refl , refl , refl
      at-done {w} i n q (homes {w = v} p j k)   = ⊥-elim (case (once L j i (adr-inj {v} {w} (cong (ℤ._- + 1) (trans (sym p) q)))) k)
        where case : v ≡ w → insn v ≡ Back → ⊥
              case refl k = no (trans (sym (cong atEnd k)) n)
                where no : ∀ {t} → HM.Just t ≡ HM.Nothing → ⊥
                      no ()
      at-done {w} i n q (whole {w = v} p j _)   = ⊥-elim (apart4 (num v) (num w) (ℤP.+-injective (trans (sym p) q)))
      at-done {w} i n q (jump {w = v} p j _)    = ⊥-elim (apart4 (num v) (num w) (ℤP.+-injective (trans (sym p) q)))
      at-done {w} i n q (asked {w = v} p j _ _) = ⊥-elim (apart4 (num v) (num w) (ℤP.+-injective (trans (sym p) q)))

      at-home : ∀ {w a s e x s′} → In w ws → insn w ≡ Back → a ≡ + suc (adr w) → Step a s e x s′ → (e ≡ []) × (x ≡ ret) × (s′ ≡ s)
      at-home i k q (homes p j _) = refl , refl , refl
      at-home {w} i k q (does {w = v} p j _ _ n) = ⊥-elim (case (once L j i (adr-inj {v} {w} (cong (ℤ._- + 1) (trans (sym p) q)))) n)
        where case : v ≡ w → atEnd (insn v) ≡ HM.Nothing → ⊥
              case refl n = no (trans (sym (cong atEnd k)) n)
                where no : ∀ {t} → HM.Just t ≡ HM.Nothing → ⊥
                      no ()
      at-home {w} i k q (whole {w = v} p j _)   = ⊥-elim (apart4 (num v) (num w) (ℤP.+-injective (trans (sym p) q)))
      at-home {w} i k q (jump {w = v} p j _)    = ⊥-elim (apart4 (num v) (num w) (ℤP.+-injective (trans (sym p) q)))
      at-home {w} i k q (asked {w = v} p j _ _) = ⊥-elim (apart4 (num v) (num w) (ℤP.+-injective (trans (sym p) q)))

      around-two : ∀ a pc nx c i → jumps i ≡ false → around (lcOverlaps cfg) tmp a pc nx c i
                 ≡ MkPiece a nx [] (HM.Just (branch c (addI a (+ 1)) nx)) ∷ MkPiece (addI a (+ 1)) nx (run (lcOverlaps cfg) tmp (writes pc i)) (atEnd i) ∷ []
      around-two a pc nx c (Jump o)              ()
      around-two a pc nx c Back                  e = refl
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
      wholly {ss} l = record { runs = λ ag st → case ag (at-whole i l refl st) ; cuts = λ _ () }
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
      jumped o k = record { runs = λ ag st → case ag (at-jump i k refl st) ; cuts = λ _ () }
        where
        case : ∀ {σ s e x s′} → σ ≈ s → (e ≡ []) × (x ≡ to (+ goes (pcOf w) (nxOf w) (cond w) (Jump o) s)) × (s′ ≡ s)
           → ∃ λ τ → ∃ λ n → Exec σ [] τ e × Go τ (branch (cond w) (modI (addI (+ pcOf w) o) (pow2 (+ 32))) nx) n × Meets M _≈_ n x × τ ≈ s′
        case {σ} {s} ag (refl , refl , refl) = two (branches (plus (pcOf w) o) ag (mod2I-ok 32 (+ pcOf w ℤ.+ o)) refl)
          where two : _ → _
                two (n , g , mt) = σ , n , xNil , g , mt , ag

      asks : lift (+ pcOf w) (cond w) (insn w) ≡ HM.Nothing → jumps (insn w) ≡ false → Ends M _≈_ a [] (branch (cond w) (addI a (+ 1)) nx)
      asks l n = record { runs = λ ag st → case ag (at-asked i l n refl st) ; cuts = λ _ () }
        where
        case : ∀ {σ s e x s′} → σ ≈ s → (e ≡ []) × (x ≡ to (+ (if holds (cond w) (fl s) then suc (adr w) else nxOf w))) × (s′ ≡ s)
           → ∃ λ τ → ∃ λ n → Exec σ [] τ e × Go τ (branch (cond w) (addI a (+ 1)) nx) n × Meets M _≈_ n x × τ ≈ s′
        case {σ} ag (refl , refl , refl) = two (branches (suc (adr w)) ag (plus1 (adr w)) refl)
          where two : _ → _
                two (n , g , mt) = σ , n , xNil , g , mt , ag

      acts : atEnd (insn w) ≡ HM.Nothing → Falls M _≈_ (addI a (+ 1)) (run (lcOverlaps cfg) tmp (writes (+ pcOf w) (insn w))) nx
      acts n = record { runs = λ ag st → case ag (at-done i n (plus1 (adr w)) st) ; cuts = λ _ () }
        where
        case : ∀ {σ s e o s′} → σ ≈ s → (e ≡ []) × (o ≡ to nx) × (s′ ≡ exec (pcOf w) (insn w) s)
           → (o ≡ to nx) × ∃ λ τ → Exec σ (run (lcOverlaps cfg) tmp (writes (+ pcOf w) (insn w))) τ e × τ ≈ s′
        case ag (refl , refl , refl) = refl , exec-ok fl-rows ag (low L i) (insn w) (good L i)

      goes-home : insn w ≡ Back → Ends M _≈_ (addI a (+ 1)) (run (lcOverlaps cfg) tmp (writes (+ pcOf w) (insn w))) (TRet [])
      goes-home k = record { runs = λ ag st → case ag (at-home i k (plus1 (adr w)) st) ; cuts = λ _ () }
        where
        case : ∀ {σ s e x s′} → σ ≈ s → (e ≡ []) × (x ≡ ret) × (s′ ≡ s)
             → ∃ λ τ → ∃ λ n → Exec σ (run (lcOverlaps cfg) tmp (writes (+ pcOf w) (insn w))) τ e × Go τ (TRet []) n × Meets M _≈_ n x × τ ≈ s′
        case {σ} ag (refl , refl , refl) = σ , goRet [] , subst (λ y → Exec σ (run (lcOverlaps cfg) tmp (writes (+ pcOf w) y)) σ []) (sym k) xNil , gRet , mBack , ag

      last-right : insn w ≡ Back ⊎ atEnd (insn w) ≡ HM.Nothing → Right M _≈_ (addI a (+ 1)) nx (run (lcOverlaps cfg) tmp (writes (+ pcOf w) (insn w))) (atEnd (insn w))
      last-right (inj₁ k) = subst (Right M _≈_ (addI a (+ 1)) nx _) (sym (cong atEnd k)) (off (goes-home k))
      last-right (inj₂ n) = subst (Right M _≈_ (addI a (+ 1)) nx _) (sym n) (on (acts n))

      by : ∀ x → lift (+ pcOf w) (cond w) (insn w) ≡ x → ∀ {p}
         → In p (plain (lcOverlaps cfg) tmp a nx x (around (lcOverlaps cfg) tmp a (+ pcOf w) nx (cond w) (insn w))) → RightP M _≈_ p
      by (HM.Just ss) l in-here        = on (wholly l)
      by (HM.Just ss) l (in-there ())
      by HM.Nothing   l {p} j          = two (jump-of (insn w))
        where
        two : (∃ λ o → insn w ≡ Jump o) ⊎ jumps (insn w) ≡ false → RightP M _≈_ p
        two (inj₁ (o , k)) = one (subst (λ y → In p (around (lcOverlaps cfg) tmp a (+ pcOf w) nx (cond w) y)) k j)
          where one : In p (MkPiece a nx [] (HM.Just (branch (cond w) (modI (addI (+ pcOf w) o) (pow2 (+ 32))) nx)) ∷ []) → RightP M _≈_ p
                one in-here = off (jumped o k)
                one (in-there ())
        two (inj₂ n) = one (subst (In p) (around-two a (+ pcOf w) nx (cond w) (insn w) n) j)
          where one : In p (MkPiece a nx [] (HM.Just (branch (cond w) (addI a (+ 1)) nx)) ∷ MkPiece (addI a (+ 1)) nx (run (lcOverlaps cfg) tmp (writes (+ pcOf w) (insn w))) (atEnd (insn w)) ∷ []) → RightP M _≈_ p
                one in-here            = off (asks l n)
                one (in-there in-here) = last-right (back-of (insn w))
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
      two : (∃ λ o → insn w ≡ Jump o) ⊎ jumps (insn w) ≡ false → ∃ λ p → In p (around (lcOverlaps cfg) tmp (+ adr w) (+ pcOf w) (+ nxOf w) (cond w) (insn w)) × pcAt p ≡ + adr w
      two (inj₁ (o , k)) = p₀ , subst (λ y → In p₀ (around (lcOverlaps cfg) tmp (+ adr w) (+ pcOf w) (+ nxOf w) (cond w) y)) (sym k) in-here , refl
        where p₀ = MkPiece (+ adr w) (+ nxOf w) [] (HM.Just (branch (cond w) (modI (addI (+ pcOf w) o) (pow2 (+ 32))) (+ nxOf w)))
      two (inj₂ n) = MkPiece (+ adr w) (+ nxOf w) [] (HM.Just (branch (cond w) (addI (+ adr w) (+ 1)) (+ nxOf w)))
        , subst (In _) (sym (around-two (+ adr w) (+ pcOf w) (+ nxOf w) (cond w) (insn w) n)) in-here , refl
      by : ∀ x → ∃ λ p → In p (plain (lcOverlaps cfg) tmp (+ adr w) (+ nxOf w) x (around (lcOverlaps cfg) tmp (+ adr w) (+ pcOf w) (+ nxOf w) (cond w) (insn w))) × pcAt p ≡ + adr w
      by (HM.Just ss) = _ , in-here , refl
      by HM.Nothing   = two (jump-of (insn w))

    piece₂ : ∀ w → lift (+ pcOf w) (cond w) (insn w) ≡ HM.Nothing → jumps (insn w) ≡ false → ∃ λ p → In p (piecesOf w) × pcAt p ≡ + suc (adr w)
    piece₂ w l n = p₀ , subst (λ x → In p₀ (plain (lcOverlaps cfg) tmp (+ adr w) (+ nxOf w) x (around (lcOverlaps cfg) tmp (+ adr w) (+ pcOf w) (+ nxOf w) (cond w) (insn w)))) (sym l)
        (subst (In p₀) (sym (around-two (+ adr w) (+ pcOf w) (+ nxOf w) (cond w) (insn w) n)) (in-there in-here))
      , plus1 (adr w)
      where p₀ = MkPiece (addI (+ adr w) (+ 1)) (+ nxOf w) (run (lcOverlaps cfg) tmp (writes (+ pcOf w) (insn w))) (atEnd (insn w))

    stepped : ∀ {a s e o s′} → Step a s e o s′ → Here a
    stepped (whole {w = w} p i l)   = at w i p (piece₁ w)
      where at : ∀ w → In w ws → ∀ {a} → a ≡ + adr w → (∃ λ p → In p (piecesOf w) × pcAt p ≡ + adr w) → Here a
            at w i refl (p , j , q) = p , to-word ws i j , q
    stepped (jump {w = w} p i k)    = at w i p (piece₁ w)
      where at : ∀ w → In w ws → ∀ {a} → a ≡ + adr w → (∃ λ p → In p (piecesOf w) × pcAt p ≡ + adr w) → Here a
            at w i refl (p , j , q) = p , to-word ws i j , q
    stepped (homes {w = w} p i k)   = at w i p (piece₂ w (trans (cong (lift (+ pcOf w) (cond w)) k) (lift-back (+ pcOf w) (cond w))) (cong jumps k))
      where at : ∀ w → In w ws → ∀ {a} → a ≡ + suc (adr w) → (∃ λ p → In p (piecesOf w) × pcAt p ≡ + suc (adr w)) → Here a
            at w i refl (p , j , q) = p , to-word ws i j , q
    stepped (asked {w = w} p i l n) = at w i p (piece₁ w)
      where at : ∀ w → In w ws → ∀ {a} → a ≡ + adr w → (∃ λ p → In p (piecesOf w) × pcAt p ≡ + adr w) → Here a
            at w i refl (p , j , q) = p , to-word ws i j , q
    stepped (does {w = w} p i l n _) = at w i p (piece₂ w l n)
      where at : ∀ w → In w ws → ∀ {a} → a ≡ + suc (adr w) → (∃ λ p → In p (piecesOf w) × pcAt p ≡ + suc (adr w)) → Here a
            at w i refl (p , j , q) = p , to-word ws i j , q

  -- | Where the blocks begin: at the entry, and where the pieces' ends go.
  Heads : ℤ → ℤ → Set
  Heads entry a = memberM a (setOf (entry ∷ headsOf (piecesAll ws))) ≡ HP.True

  -- | What the instructions do from the entry until they return, the
  -- function's blocks do, whatever it has for holes.
  arm-run : Listed → Flat → ∀ hole entry {home σ s end} → σ ≈ s → Walk home (Heads entry) entry s end
          → ∃ λ e → Like (arm (Heads entry)) _≈_ (cut hole entry (piecesAll ws)) entry σ e end
  arm-run L f hole entry {σ = σ} {s} {end} ag r = case (to-steps r)
    where
    M = arm (Heads entry)
    each : ∀ {p} → (∃ λ w → In w ws × In p (piecesOf w)) → RightP M _≈_ p
    each (w , i , j) = right L f (Heads entry) w i j
    case : (∃ λ e → MRuns M entry s e end) → ∃ λ e → Like M _≈_ (cut hole entry (piecesAll ws)) entry σ e end
    case (e , r) = e , cut-ok M _≈_ hole entry (piecesAll ws) (λ h → h) (λ h → h) (λ j → each (of-word L f (Heads entry) ws j)) (stepped L f (Heads entry)) (λ ()) ag r

  -- | The same of a run that returns: so do the blocks, in the same state.
  arm-returns : Listed → Flat → ∀ hole entry {home σ s s′} → σ ≈ s → Walk home (Heads entry) entry s (back s′)
              → ∃ λ e → ∃ λ xs → ∃ λ τ → Runs (cut hole entry (piecesAll ws)) entry σ e (fRet xs τ) × τ ≈ s′
  arm-returns L f hole entry ag r = case (arm-run L f hole entry ag r)
    where
    case : ∀ {σ s′} → (∃ λ e → Like (arm (Heads entry)) _≈_ (cut hole entry (piecesAll ws)) entry σ e (back s′))
         → ∃ λ e → ∃ λ xs → ∃ λ τ → Runs (cut hole entry (piecesAll ws)) entry σ e (fRet xs τ) × τ ≈ s′
    case (e , _ , r , sRet a) = e , _ , _ , r , a
