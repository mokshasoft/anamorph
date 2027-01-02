-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads modules agda2hs compiles; formal/check.sh refuses
-- what --safe would.)
--
-- ARM's instructions, lifted (Anamorph.Isa.Arm.Lift), do what the manual
-- says (Anamorph.Isa.Arm.Spec): from a state of the IR that agrees with the
-- machine's, the statements run to one that agrees with the machine's next
-- (`lift-ok`), for every condition, operation and operand.
open import Anamorph.Flow.Live using (LiveCfg; lcOverlaps)
open import Anamorph.Flow.Sem
open import Anamorph.Isa.Part using (PartWrite)
open import Anamorph.Isa.Writes.Sound using (Temps)
open import Anamorph.IR.Expr
open import Data.Nat.Base as ℕ using (ℕ; suc; zero; _<_; _^_; _≡ᵇ_)

module Anamorph.Isa.Arm.Sound (cfg : LiveCfg) (F : Floats 7) (RF : RegFile cfg) (Wd : World)
  (PW : PartWrite cfg RF) (tmp : ℕ → W → Reg) (T : Temps cfg F RF Wd tmp) where

open import Data.Bool.Base as Bl using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.List.Base using (List; []; _∷_; map; _++_)
open import Data.List.Properties using (map-++)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Anamorph.Isa.Arm.Insn
open import Anamorph.Isa.Arm.Lift
open import Anamorph.Isa.Arm.Spec
import Anamorph.Isa.Arm.Value as V
import Anamorph.Isa.Build.Has as H
open import Anamorph.Isa.Op
open import Anamorph.Isa.State cfg F RF Wd PW using (Place; _reads_; place; gets; In; here; there; Agree)
open import Anamorph.Isa.Writes using (Write; ToReg; ToMem; together)
open import Anamorph.Isa.Op.Memory using (writeLE)
import Anamorph.Isa.Op.Laws as L
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Word using (bit; mod2)
open import Anamorph.Word.Slice using (slice)

open Run cfg F RF Wd

-- ---------------------------------------------------------------------------
-- The table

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

open import Anamorph.Isa.Flat cfg F RF Wd PW tmp T rows mem

-- | The states of the IR and of the machine.
_≈_ : St → State → Set
_≈_ = Agree tmp T rows mem

-- | No two registers or flags have one name.
all-differ : distinct rows ≡ true
all-differ = refl

private
  in-l : ∀ {A : Set} {x : A} {a} b → In x a → In x (a ++ b)
  in-l b here      = here
  in-l b (there i) = there (in-l b i)

  in-r : ∀ {A : Set} {x : A} a {b} → In x b → In x (a ++ b)
  in-r []      i = i
  in-r (_ ∷ a) i = there (in-r a i)

  in-++ : ∀ {A : Set} {x : A} a {b} → In x (a ++ b) → In x a ⊎ In x b
  in-++ []      i         = inj₂ i
  in-++ (_ ∷ a) here      = inj₁ here
  in-++ (_ ∷ a) (there i) = at (in-++ a i)
    where at : _ ⊎ _ → _ ⊎ _
          at (inj₁ j) = inj₁ (there j)
          at (inj₂ j) = inj₂ j

  in-map : ∀ {A B : Set} (f : A → B) {x a} → In x a → In (f x) (map f a)
  in-map f here      = here
  in-map f (there i) = there (in-map f i)

  map-in : ∀ {A B : Set} (f : A → B) {y} a → In y (map f a) → ∃ λ x → y ≡ f x
  map-in f (x ∷ a) here      = x , refl
  map-in f (x ∷ a) (there i) = map-in f a i

  in-cores : ∀ n → (n ≡ PC → ⊥) → In n cores
  in-cores R0  _ = here
  in-cores R1  _ = there here
  in-cores R2  _ = there (there here)
  in-cores R3  _ = there (there (there here))
  in-cores R4  _ = there (there (there (there here)))
  in-cores R5  _ = there (there (there (there (there here))))
  in-cores R6  _ = there (there (there (there (there (there here)))))
  in-cores R7  _ = there (there (there (there (there (there (there here))))))
  in-cores R8  _ = there (there (there (there (there (there (there (there here)))))))
  in-cores R9  _ = there (there (there (there (there (there (there (there (there here))))))))
  in-cores R10 _ = there (there (there (there (there (there (there (there (there (there here)))))))))
  in-cores R11 _ = there (there (there (there (there (there (there (there (there (there (there here))))))))))
  in-cores R12 _ = there (there (there (there (there (there (there (there (there (there (there (there here)))))))))))
  in-cores SP  _ = there (there (there (there (there (there (there (there (there (there (there (there (there here))))))))))))
  in-cores LR  _ = there (there (there (there (there (there (there (there (there (there (there (there (there (there here)))))))))))))
  in-cores PC  h = ⊥-elim (h refl)

  inR : ∀ n → (n ≡ PC → ⊥) → In (rowR n) rows
  inR n h = in-l flagRows (in-map rowR (in-cores n h))

  inF : ∀ {q} → In q flagRows → In q rows
  inF i = in-r (map rowR cores) i

  iEQ = inF {rowEQ} here
  iCS = inF {rowCS} (there here)
  iMI = inF {rowMI} (there (there here))
  iVS = inF {rowVS} (there (there (there here)))
  iHI = inF {rowHI} (there (there (there (there here))))
  iLT = inF {rowLT} (there (there (there (there (there here)))))
  iLE = inF {rowLE} (there (there (there (there (there (there here))))))

-- ---------------------------------------------------------------------------
-- A register written

private
  atN : ℕ → Rn
  atN 0  = R0
  atN 1  = R1
  atN 2  = R2
  atN 3  = R3
  atN 4  = R4
  atN 5  = R5
  atN 6  = R6
  atN 7  = R7
  atN 8  = R8
  atN 9  = R9
  atN 10 = R10
  atN 11 = R11
  atN 12 = R12
  atN 13 = SP
  atN 14 = LR
  atN _  = PC

  at-num : ∀ n → atN (numR n) ≡ n
  at-num R0  = refl
  at-num R1  = refl
  at-num R2  = refl
  at-num R3  = refl
  at-num R4  = refl
  at-num R5  = refl
  at-num R6  = refl
  at-num R7  = refl
  at-num R8  = refl
  at-num R9  = refl
  at-num R10 = refl
  at-num R11 = refl
  at-num R12 = refl
  at-num SP  = refl
  at-num LR  = refl
  at-num PC  = refl

  eqN : ∀ m n → (m ≡ n) ⊎ (m ≡ᵇ n) ≡ false
  eqN zero    zero    = inj₁ refl
  eqN zero    (suc n) = inj₂ refl
  eqN (suc m) zero    = inj₂ refl
  eqN (suc m) (suc n) = by (eqN m n)
    where by : (m ≡ n) ⊎ (m ≡ᵇ n) ≡ false → (suc m ≡ suc n) ⊎ (m ≡ᵇ n) ≡ false
          by (inj₁ e) = inj₁ (cong suc e)
          by (inj₂ e) = inj₂ e

  reflN : ∀ n → (n ≡ᵇ n) ≡ true
  reflN zero    = refl
  reflN (suc n) = reflN n

  eqR : ∀ n d → n ≡ d ⊎ (numR n ≡ᵇ numR d) ≡ false
  eqR n d = by (eqN (numR n) (numR d))
    where by : _ → n ≡ d ⊎ (numR n ≡ᵇ numR d) ≡ false
          by (inj₁ e) = inj₁ (trans (sym (at-num n)) (trans (cong atN e) (at-num d)))
          by (inj₂ e) = inj₂ e

  set-same : ∀ d v r → setR d v r d ≡ v
  set-same d v r = cong (λ b → if b then v else r d) (reflN (numR d))

-- ---------------------------------------------------------------------------
-- What the expressions read is of the table

private
  O : Expr → Set
  O = Only Row

  record OS (e : Shifted) : Set where
    constructor os
    field
      o-val : O (shVal e)
      o-cy  : O (shCy e)
  open OS

  record OF (f : FlagsE) : Set where
    constructor ofl
    field
      o-eq : O (feEQ f)
      o-cs : O (feCS f)
      o-mi : O (feMI f)
      o-vs : O (feVS f)
      o-hi : O (feHI f)
      o-lt : O (feLT f)
      o-le : O (feLE f)

  record OR (e : ResE) : Set where
    constructor ores
    field
      o-res : O (reVal e)
      o-fl  : OF (reFlags e)
  open OR

  rEQ : Row (regName ccEQ)
  rEQ = rowEQ , iEQ , refl
  rCS : Row (regName ccCS)
  rCS = rowCS , iCS , refl
  rMI : Row (regName ccMI)
  rMI = rowMI , iMI , refl
  rVS : Row (regName ccVS)
  rVS = rowVS , iVS , refl
  rHI : Row (regName ccHI)
  rHI = rowHI , iHI , refl
  rLT : Row (regName ccLT)
  rLT = rowLT , iLT , refl
  rLE : Row (regName ccLE)
  rLE = rowLE , iLE , refl

  rowOf : ∀ n → (n ≡ PC → ⊥) → Row (regName (core n))
  rowOf n h = rowR n , inR n h , refl

  o-rd : ∀ pc n → O (readR pc n)
  o-rd pc PC  = tt
  o-rd pc R0  = rowOf R0 (λ ())
  o-rd pc R1  = rowOf R1 (λ ())
  o-rd pc R2  = rowOf R2 (λ ())
  o-rd pc R3  = rowOf R3 (λ ())
  o-rd pc R4  = rowOf R4 (λ ())
  o-rd pc R5  = rowOf R5 (λ ())
  o-rd pc R6  = rowOf R6 (λ ())
  o-rd pc R7  = rowOf R7 (λ ())
  o-rd pc R8  = rowOf R8 (λ ())
  o-rd pc R9  = rowOf R9 (λ ())
  o-rd pc R10 = rowOf R10 (λ ())
  o-rd pc R11 = rowOf R11 (λ ())
  o-rd pc R12 = rowOf R12 (λ ())
  o-rd pc SP  = rowOf SP (λ ())
  o-rd pc LR  = rowOf LR (λ ())

  o-byImm : ∀ k {a} n → O a → OS (byImm k a n)
  o-byImm Lsl n o = os (o , tt) (o , tt)
  o-byImm Lsr n o = os (o , tt) (o , tt)
  o-byImm Asr n o = os (o , tt) (o , tt)
  o-byImm Ror n o = os ((o , tt) , (o , tt)) (((o , tt) , (o , tt)) , tt)

  o-byCount : ∀ k {a c} → O a → O c → OS (orKept c (byCount k a c))
  o-byCount Lsl o c = os (o , c) ((c , tt) , rCS , (o , (tt , c)))
  o-byCount Lsr o c = os (o , c) ((c , tt) , rCS , (o , (c , tt)))
  o-byCount Asr o c = os (o , c) ((c , tt) , rCS , (o , (c , tt)))
  o-byCount Ror {a} {c} o oc = os r ((oc , tt) , rCS , (r , tt))
    where r = (o , (oc , tt)) , (o , (tt , (oc , tt)))

  o-op2 : ∀ pc b → OS (op2E pc b)
  o-op2 pc (Imm v HM.Nothing)      = os tt rCS
  o-op2 pc (Imm v (HM.Just true))  = os tt tt
  o-op2 pc (Imm v (HM.Just false)) = os tt tt
  o-op2 pc (Plain m)               = os (o-rd pc m) rCS
  o-op2 pc (ByImm m k (+ zero))    = os (o-rd pc m) rCS
  o-op2 pc (ByImm m k (+ suc j))   = o-byImm k (+ suc j) (o-rd pc m)
  o-op2 pc (ByImm m k ℤ.-[1+ j ])  = o-byImm k ℤ.-[1+ j ] (o-rd pc m)
  o-op2 pc (Rrx m)                 = os ((o-rd pc m , tt) , (rCS , tt)) (o-rd pc m , tt)
  o-op2 pc (ByReg m k r)           = o-byCount k (o-rd pc m) (o-rd pc r , tt)

  o-zncv : ∀ {z n c v} → O z → O n → O c → O v → OF (fromZNCV z n c v)
  o-zncv z n c v = ofl z c n v (c , z) (n , v) (z , (n , v))

  o-logic : ∀ {v c} → O v → O c → OR (logicE v c)
  o-logic v c = ores v (o-zncv (v , tt) (v , tt) c rVS)

  o-add : ∀ {a b} → O a → O b → OR (addE a b)
  o-add a b = ores (a , b) (o-zncv ((a , b) , tt) ((a , b) , tt) ((a , b) , a) (((a , (a , b)) , (b , (a , b))) , tt))

  o-sub : ∀ {a b} → O a → O b → OR (subE a b)
  o-sub a b = ores (a , b) (ofl (a , b) (a , b) ((a , b) , tt) (((a , b) , (a , (a , b))) , tt) (a , b) (a , b) (a , b))

  o-adc : ∀ {a b} → O a → O b → OR (adcE a b)
  o-adc {a′} {b′} a b = ores r (o-zncv (r , tt) (r , tt) (rCS , (r , a) , (r , a)) (((a , r) , (b , r)) , tt))
    where r : O (reVal (adcE a′ b′))
          r = (a , b) , rCS

  o-sbc : ∀ {a b} → O a → O b → OR (sbcE a b)
  o-sbc {a′} {b′} a b = ores r (o-zncv (r , tt) (r , tt) (rCS , (a , b) , (a , b)) (((a , b) , (a , r)) , tt))
    where r : O (reVal (sbcE a′ b′))
          r = (a , b) , rCS

  o-alu : ∀ o {a e} → O a → OS e → OR (aluE o a e)
  o-alu OAnd a e = o-logic (a , o-val e) (o-cy e)
  o-alu OEor a e = o-logic (a , o-val e) (o-cy e)
  o-alu OOrr a e = o-logic (a , o-val e) (o-cy e)
  o-alu OBic a e = o-logic (a , (o-val e , tt)) (o-cy e)
  o-alu OMov a e = o-logic (o-val e) (o-cy e)
  o-alu OMvn a e = o-logic (o-val e , tt) (o-cy e)
  o-alu OAdd a e = o-add a (o-val e)
  o-alu OAdc a e = o-adc a (o-val e)
  o-alu OSub a e = o-sub a (o-val e)
  o-alu OSbc a e = o-sbc a (o-val e)
  o-alu ORsb a e = o-sub (o-val e) a
  o-alu ORsc a e = o-sbc (o-val e) a

  o-cond : ∀ c → O (condE c)
  o-cond CEq = rEQ
  o-cond CNe = rEQ
  o-cond CCs = rCS
  o-cond CCc = rCS
  o-cond CMi = rMI
  o-cond CPl = rMI
  o-cond CVs = rVS
  o-cond CVc = rVS
  o-cond CHi = rHI
  o-cond CLs = rHI
  o-cond CGe = rLT
  o-cond CLt = rLT
  o-cond CGt = rLE
  o-cond CLe = rLE
  o-cond CAl = tt

-- ---------------------------------------------------------------------------
-- The instructions

private
  asBit : ∀ M b → H.bool M b ≡ bit b
  asBit M true  = refl
  asBit M false = refl

module _ (fl-rows : Flat) {σ : St} {s : State} (ag : σ ≈ s) {pc : ℕ} (pc< : pc < 2 ^ 32) where
  private
    M = mach F σ
    module VM = V M
    open H M using (Has; to; h-sel)
    open import Anamorph.Isa.Arm.Access F σ (Agree.holds ag) using (sizeW; word-room; load-has; store-has) renaming (cells to cellsOf)

    flag : ∀ {e b} → Has e W1 (bit b) → Has e W1 (H.bool M b)
    flag {b = b} h = to (sym (asBit M b)) h

    place′ : ∀ {e b} → Has e W1 (H.bool M b) → Has e W1 (bit b)
    place′ {b = b} h = to (asBit M b) h

    R : VM.Reads s
    R = record
      { regs = λ n h → row-has fl-rows ag (rowR n) (inR n h)
      ; isEq = flag (row-has fl-rows ag rowEQ iEQ)
      ; cs   = flag (row-has fl-rows ag rowCS iCS)
      ; mi   = flag (row-has fl-rows ag rowMI iMI)
      ; vs   = flag (row-has fl-rows ag rowVS iVS)
      ; hi   = flag (row-has fl-rows ag rowHI iHI)
      ; isLt = flag (row-has fl-rows ag rowLT iLT)
      ; isLe = flag (row-has fl-rows ag rowLE iLE) }

    flagItems : ∀ {f} s′ → VM.FlHas R pc< f (fl s′) → OF f → List (Item σ s′)
    flagItems {f} s′ (VM.flHas a b c d e g h) (ofl a′ b′ c′ d′ e′ g′ h′) =
      item rowEQ iEQ (feEQ f) (place′ a) a′ ∷ item rowCS iCS (feCS f) (place′ b) b′ ∷ item rowMI iMI (feMI f) (place′ c) c′
      ∷ item rowVS iVS (feVS f) (place′ d) d′ ∷ item rowHI iHI (feHI f) (place′ e) e′ ∷ item rowLT iLT (feLT f) (place′ g) g′
      ∷ item rowLE iLE (feLE f) (place′ h) h′ ∷ []

    regItem : ∀ d {e v} s′ → (d ≡ PC → ⊥) → reg s′ d ≡ v → Has e W32 v → O e → Item σ s′
    regItem d {e} s′ h eq he o = item (rowR d) (inR d h) e (to (sym eq) he) o

    -- | The writes, and every row that is not one of them the same.
    record Writes (ws : List Write) (s′ : State) : Set where
      constructor wr
      field
        items : List (Item σ s′)
        are   : map writeI items ≡ ws
        every : ∀ q → In q rows → gets q s ≡ gets q s′ ⊎ In q (map Item.to items)
        cells : ∀ a → mem s a ≡ mem s′ a

    flags-same : ∀ {q s₁ s₂} → fl s₁ ≡ fl s₂ → In q flagRows → gets q s₁ ≡ gets q s₂
    flags-same e here = cong (λ f → bit (Z f)) e
    flags-same e (there here) = cong (λ f → bit (C f)) e
    flags-same e (there (there here)) = cong (λ f → bit (N f)) e
    flags-same e (there (there (there here))) = cong (λ f → bit (V f)) e
    flags-same e (there (there (there (there here)))) = cong (λ f → bit (higherC f)) e
    flags-same e (there (there (there (there (there here))))) = cong (λ f → bit (less f)) e
    flags-same e (there (there (there (there (there (there here)))))) = cong (λ f → bit (lessEq f)) e
    flags-same e (there (there (there (there (there (there (there ())))))))

    -- a core register: written, or the same
    core-same : ∀ {d v q} → In q (map rowR cores) → ∀ f m → gets q s ≡ gets q (state (setR d v (reg s)) f m) ⊎ q ≡ rowR d
    core-same {d} {v} {q} i f m = by (map-in rowR cores i)
      where
      by : (∃ λ n → q ≡ rowR n) → gets q s ≡ gets q (state (setR d v (reg s)) f m) ⊎ q ≡ rowR d
      by (n , refl) = at (eqR n d)
        where at : n ≡ d ⊎ (numR n ≡ᵇ numR d) ≡ false → gets (rowR n) s ≡ gets (rowR n) (state (setR d v (reg s)) f m) ⊎ rowR n ≡ rowR d
              at (inj₁ refl) = inj₂ refl
              at (inj₂ e)    = inj₁ (cong (λ b → if b then v else reg s n) (sym e))

    -- | A result to rd, with its flags or without.
    toRd-ok : ∀ sf d {e r} → (d ≡ PC → ⊥) → VM.ResHas R pc< e r → OR e → Writes (putE sf d e) (put sf d r s)
    toRd-ok true d {e} {r} h ok on = wr (fs ++ w ∷ []) refl every (λ a → refl)
      where
      s′ = put true d r s
      fs = flagItems s′ (VM.fl-ok ok) (o-fl on)
      w  = regItem d s′ h (set-same d (val r) (reg s)) (VM.res-ok ok) (o-res on)
      every : ∀ q → In q rows → gets q s ≡ gets q s′ ⊎ In q (flagRows ++ rowR d ∷ [])
      every q j = at (in-++ (map rowR cores) j)
        where ofCore : gets q s ≡ gets q s′ ⊎ q ≡ rowR d → gets q s ≡ gets q s′ ⊎ In q (flagRows ++ rowR d ∷ [])
              ofCore (inj₁ e)    = inj₁ e
              ofCore (inj₂ refl) = inj₂ (in-r flagRows here)
              at : In q (map rowR cores) ⊎ In q flagRows → gets q s ≡ gets q s′ ⊎ In q (flagRows ++ rowR d ∷ [])
              at (inj₁ k) = ofCore (core-same k _ _)
              at (inj₂ k) = inj₂ (in-l (rowR d ∷ []) k)
    toRd-ok false d {e} {r} h ok on = wr (w ∷ []) refl every (λ a → refl)
      where
      s′ = put false d r s
      w  = regItem d s′ h (set-same d (val r) (reg s)) (VM.res-ok ok) (o-res on)
      every : ∀ q → In q rows → gets q s ≡ gets q s′ ⊎ In q (rowR d ∷ [])
      every q j = at (in-++ (map rowR cores) j)
        where ofCore : gets q s ≡ gets q s′ ⊎ q ≡ rowR d → gets q s ≡ gets q s′ ⊎ In q (rowR d ∷ [])
              ofCore (inj₁ e)    = inj₁ e
              ofCore (inj₂ refl) = inj₂ here
              at : In q (map rowR cores) ⊎ In q flagRows → gets q s ≡ gets q s′ ⊎ In q (rowR d ∷ [])
              at (inj₁ k) = ofCore (core-same k _ _)
              at (inj₂ k) = inj₁ (flags-same {q} {s} {s′} refl k)

    -- a core register, where two are written
    core-same2 : ∀ {l h v w q} → In q (map rowR cores) → ∀ f m
               → gets q s ≡ gets q (state (setR l v (setR h w (reg s))) f m) ⊎ In q (rowR l ∷ rowR h ∷ [])
    core-same2 {l} {h} {v} {w} {q} i f m = by (map-in rowR cores i)
      where
      s′ = state (setR l v (setR h w (reg s))) f m
      by : (∃ λ n → q ≡ rowR n) → gets q s ≡ gets q s′ ⊎ In q (rowR l ∷ rowR h ∷ [])
      by (n , refl) = at (eqR n l) (eqR n h)
        where at : n ≡ l ⊎ (numR n ≡ᵇ numR l) ≡ false → n ≡ h ⊎ (numR n ≡ᵇ numR h) ≡ false
                 → gets (rowR n) s ≡ gets (rowR n) s′ ⊎ In (rowR n) (rowR l ∷ rowR h ∷ [])
              at (inj₁ refl) _           = inj₂ here
              at (inj₂ _)    (inj₁ refl) = inj₂ (there here)
              at (inj₂ a)    (inj₂ b)    = inj₁ (sym (trans (cong (λ c → if c then v else setR h w (reg s) n) a) (cong (λ c → if c then w else reg s n) b)))

    -- | 64 bits to two registers.
    pair-ok : ∀ sf lo hi {e v} → Two lo hi → Has e W64 v → O e → Writes (pairE sf lo hi e) (putPair sf lo hi v s)
    pair-ok sf lo hi {e} {v} (nl , nh , ne) he oe = by sf
      where
      low : ∀ f → Item σ (state (setR lo (slice 0 32 v) (setR hi (slice 32 32 v) (reg s))) f (mem s))
      low f = regItem lo _ nl (set-same lo (slice 0 32 v) (setR hi (slice 32 32 v) (reg s))) (VM.low-ok R pc< he) oe
      hi-at : setR lo (slice 0 32 v) (setR hi (slice 32 32 v) (reg s)) hi ≡ slice 32 32 v
      hi-at = at (eqR hi lo)
        where at : hi ≡ lo ⊎ (numR hi ≡ᵇ numR lo) ≡ false → setR lo (slice 0 32 v) (setR hi (slice 32 32 v) (reg s)) hi ≡ slice 32 32 v
              at (inj₁ q) = ⊥-elim (ne q)
              at (inj₂ q) = trans (cong (λ c → if c then slice 0 32 v else setR hi (slice 32 32 v) (reg s) hi) q) (set-same hi (slice 32 32 v) (reg s))
      high : ∀ f → Item σ (state (setR lo (slice 0 32 v) (setR hi (slice 32 32 v) (reg s))) f (mem s))
      high f = regItem hi _ nh hi-at (VM.high-ok R pc< he) (oe , tt)
      by : ∀ sf → Writes (pairE sf lo hi e) (putPair sf lo hi v s)
      by true = wr (fs ++ low _ ∷ high _ ∷ []) refl every (λ a → refl)
        where
        s′ = putPair true lo hi v s
        fs = flagItems s′ (VM.wide-flags R pc< he) (o-zncv (oe , tt) (oe , tt) rCS rVS)
        every : ∀ q → In q rows → gets q s ≡ gets q s′ ⊎ In q (flagRows ++ rowR lo ∷ rowR hi ∷ [])
        every q j = at (in-++ (map rowR cores) j)
          where ofCore : gets q s ≡ gets q s′ ⊎ In q (rowR lo ∷ rowR hi ∷ []) → gets q s ≡ gets q s′ ⊎ In q (flagRows ++ rowR lo ∷ rowR hi ∷ [])
                ofCore (inj₁ e) = inj₁ e
                ofCore (inj₂ m) = inj₂ (in-r flagRows m)
                at : In q (map rowR cores) ⊎ In q flagRows → gets q s ≡ gets q s′ ⊎ In q (flagRows ++ rowR lo ∷ rowR hi ∷ [])
                at (inj₁ k) = ofCore (core-same2 k _ _)
                at (inj₂ k) = inj₂ (in-l (rowR lo ∷ rowR hi ∷ []) k)
      by false = wr (low _ ∷ high _ ∷ []) refl every (λ a → refl)
        where
        s′ = putPair false lo hi v s
        every : ∀ q → In q rows → gets q s ≡ gets q s′ ⊎ In q (rowR lo ∷ rowR hi ∷ [])
        every q j = at (in-++ (map rowR cores) j)
          where at : In q (map rowR cores) ⊎ In q flagRows → gets q s ≡ gets q s′ ⊎ In q (rowR lo ∷ rowR hi ∷ [])
                at (inj₁ k) = core-same2 k _ _
                at (inj₂ k) = inj₁ (flags-same {q} {s} {s′} refl k)

    writes-ok : ∀ i → touches i ≡ false → Good i → Writes (writes (+ pc) i) (exec pc i s)
    writes-ok (DataP o sf d n b) _ (h , g) = toRd-ok sf d h (VM.result-ok R pc< o n b g) (o-alu o (o-rd (+ pc) n) (o-op2 (+ pc) b))
    writes-ok (MulA sf d n m a) _ h = toRd-ok sf d h (VM.mulA-ok R pc< n m a) (o-logic (o-plus a) rCS)
      where o-plus : ∀ a → O (plusE (+ pc) (Bin Mul (readR (+ pc) n) (readR (+ pc) m)) a)
            o-plus HM.Nothing  = o-rd (+ pc) n , o-rd (+ pc) m
            o-plus (HM.Just a) = (o-rd (+ pc) n , o-rd (+ pc) m) , o-rd (+ pc) a
    writes-ok (MulS d n m a) _ h = toRd-ok false d h (VM.mulS-ok R pc< n m a) (o-logic (o-rd (+ pc) a , (o-rd (+ pc) n , o-rd (+ pc) m)) rCS)
    writes-ok (Long sg ac sf lo hi n m) _ h = pair-ok sf lo hi h
      (VM.long-ok R pc< sg ac (rdH n) (rdH m) (rdH lo) (rdH hi)) (o-long sg ac)
      where
      rdH = VM.readR-ok R pc<
      o-prod : ∀ sg → O (productE sg (readR (+ pc) n) (readR (+ pc) m))
      o-prod true  = o-rd (+ pc) n , o-rd (+ pc) m
      o-prod false = o-rd (+ pc) n , o-rd (+ pc) m
      o-long : ∀ sg ac → O (longE ac (productE sg (readR (+ pc) n) (readR (+ pc) m)) (readR (+ pc) lo) (readR (+ pc) hi))
      o-long sg false = o-prod sg
      o-long sg true  = o-prod sg , ((o-rd (+ pc) hi , tt) , o-rd (+ pc) lo)
    writes-ok (Maal lo hi n m) _ h = pair-ok false lo hi h (VM.maal-ok R pc< (rdH n) (rdH m) (rdH lo) (rdH hi))
      (((o-rd (+ pc) n , o-rd (+ pc) m) , o-rd (+ pc) lo) , o-rd (+ pc) hi)
      where rdH = VM.readR-ok R pc<
    writes-ok (Top d v) _ h = toRd-ok false d h (VM.top-ok R pc< d v) (o-logic ((o-rd (+ pc) d , tt) , ((tt , tt) , tt)) rCS)
    writes-ok (Bits sg o n d a b) _ (h , g , r) = toRd-ok false d h (VM.field-ok R pc< sg a b r g) (o-logic (o-added a (o-field sg)) rCS)
      where
      v = o-val (o-op2 (+ pc) b)
      o-field : ∀ sg → O (fieldE sg o n (shVal (op2E (+ pc) b)))
      o-field true  = (((v , tt) , tt) , tt) , tt
      o-field false = (v , tt) , tt
      o-added : ∀ a {e} → O e → O (plusE (+ pc) e a)
      o-added HM.Nothing  oe = oe
      o-added (HM.Just a) oe = oe , o-rd (+ pc) a
    writes-ok (Insert o n d a) _ (h , r) = toRd-ok false d h (VM.put-in-ok R pc< d a r) (o-logic ((o-rd (+ pc) d , tt) , ((o-in a , tt) , tt)) rCS)
      where o-in : ∀ a → O (addendE (+ pc) a)
            o-in HM.Nothing  = tt
            o-in (HM.Just a) = o-rd (+ pc) a
    writes-ok (Zeros d m) _ h = toRd-ok false d h (VM.zeros-ok R pc< m) (o-logic (o-rd (+ pc) m) rCS)
    writes-ok i@(Test o n b) _ g = wr fs refl every (λ a → refl)
      where
      ok = VM.result-ok R pc< o n b g
      on = o-alu o (o-rd (+ pc) n) (o-op2 (+ pc) b)
      fs = flagItems (exec pc i s) (VM.fl-ok ok) (o-fl on)
      every : ∀ q → In q rows → gets q s ≡ gets q (exec pc i s) ⊎ In q flagRows
      every q j = at (in-++ (map rowR cores) j)
        where ofCore : (∃ λ n → q ≡ rowR n) → gets q s ≡ gets q (exec pc i s) ⊎ In q flagRows
              ofCore (n , refl) = inj₁ refl
              at : In q (map rowR cores) ⊎ In q flagRows → gets q s ≡ gets q (exec pc i s) ⊎ In q flagRows
              at (inj₁ k) = ofCore (map-in rowR cores k)
              at (inj₂ k) = inj₂ k

    -- | Loads and stores.
    ba-ok : ∀ n → O (baseE (+ pc) n)
    ba-ok PC  = tt
    ba-ok R0  = rowOf R0 (λ ())
    ba-ok R1  = rowOf R1 (λ ())
    ba-ok R2  = rowOf R2 (λ ())
    ba-ok R3  = rowOf R3 (λ ())
    ba-ok R4  = rowOf R4 (λ ())
    ba-ok R5  = rowOf R5 (λ ())
    ba-ok R6  = rowOf R6 (λ ())
    ba-ok R7  = rowOf R7 (λ ())
    ba-ok R8  = rowOf R8 (λ ())
    ba-ok R9  = rowOf R9 (λ ())
    ba-ok R10 = rowOf R10 (λ ())
    ba-ok R11 = rowOf R11 (λ ())
    ba-ok R12 = rowOf R12 (λ ())
    ba-ok SP  = rowOf SP (λ ())
    ba-ok LR  = rowOf LR (λ ())

    o-moved : ∀ n add b → O (movedE (+ pc) n add b)
    o-moved n true  b = ba-ok n , o-val (o-op2 (+ pc) b)
    o-moved n false b = ba-ok n , o-val (o-op2 (+ pc) b)

    o-address : ∀ a → O (addressE (+ pc) a)
    o-address (At n add b Off)  = o-moved n add b
    o-address (At n add b Pre)  = o-moved n add b
    o-address (At n add b Post) = ba-ok n

    o-load : ∀ sz sg {a} → O a → O (loadE sz sg a)
    o-load SByte false o = o
    o-load SByte true  o = o
    o-load SHalf false o = o
    o-load SHalf true  o = o
    o-load SWord sg    o = o

    o-store : ∀ sz {a} → O a → O (storeE sz a)
    o-store SByte o = o
    o-store SHalf o = o
    o-store SWord o = o

    -- | The register loaded and the base written back.
    load-ok : ∀ sz sg t a → Good (Ldr sz sg t a) → Writes (writes (+ pc) (Ldr sz sg t a)) (exec pc (Ldr sz sg t a) s)
    load-ok sz sg t a@(At n add b m) (nt , ga , ap) = by m refl
      where
      v = loaded sz sg (mem s) (address pc s a)
      hv : Has (loadE sz sg (addressE (+ pc) a)) W32 v
      hv = load-has sz sg (VM.addressE-ok R pc< a ga)
      oval : O (loadE sz sg (addressE (+ pc) a))
      oval = o-load sz sg (o-address a)
      w = moved pc s n add b
      none : Writes (ToReg (core t) (loadE sz sg (addressE (+ pc) a)) ∷ []) (state (setR t v (reg s)) (fl s) (mem s))
      none = wr (regItem t _ nt (set-same t v (reg s)) hv oval ∷ []) refl every (λ c → refl)
        where
        s′ = state (setR t v (reg s)) (fl s) (mem s)
        every : ∀ q → In q rows → gets q s ≡ gets q s′ ⊎ In q (rowR t ∷ [])
        every q j = at (in-++ (map rowR cores) j)
          where ofCore : gets q s ≡ gets q s′ ⊎ q ≡ rowR t → gets q s ≡ gets q s′ ⊎ In q (rowR t ∷ [])
                ofCore (inj₁ e)    = inj₁ e
                ofCore (inj₂ refl) = inj₂ here
                at : In q (map rowR cores) ⊎ In q flagRows → gets q s ≡ gets q s′ ⊎ In q (rowR t ∷ [])
                at (inj₁ k) = ofCore (core-same k _ _)
                at (inj₂ k) = inj₁ (flags-same {q} {s} {s′} refl k)
      both : (n ≡ PC → ⊥) → (n ≡ t → ⊥) → Good2 b
           → Writes (ToReg (core t) (loadE sz sg (addressE (+ pc) a)) ∷ ToReg (core n) (movedE (+ pc) n add b) ∷ []) (state (setR t v (setR n w (reg s))) (fl s) (mem s))
      both nn ne gb = wr (regItem t s′ nt (set-same t v (setR n w (reg s))) hv oval ∷ regItem n s′ nn n-at (VM.movedE-ok R pc< n add b gb) (o-moved n add b) ∷ []) refl every (λ c → refl)
        where
        s′ = state (setR t v (setR n w (reg s))) (fl s) (mem s)
        n-at : setR t v (setR n w (reg s)) n ≡ w
        n-at = at (eqR n t)
          where at : n ≡ t ⊎ (numR n ≡ᵇ numR t) ≡ false → setR t v (setR n w (reg s)) n ≡ w
                at (inj₁ q) = ⊥-elim (ne q)
                at (inj₂ q) = trans (cong (λ c → if c then v else setR n w (reg s) n) q) (set-same n w (reg s))
        every : ∀ q → In q rows → gets q s ≡ gets q s′ ⊎ In q (rowR t ∷ rowR n ∷ [])
        every q j = at (in-++ (map rowR cores) j)
          where at : In q (map rowR cores) ⊎ In q flagRows → gets q s ≡ gets q s′ ⊎ In q (rowR t ∷ rowR n ∷ [])
                at (inj₁ k) = core-same2 k _ _
                at (inj₂ k) = inj₁ (flags-same {q} {s} {s′} refl k)
      by : ∀ k → k ≡ m → Writes (writes (+ pc) (Ldr sz sg t a)) (exec pc (Ldr sz sg t a) s)
      by Off  refl = none
      by Pre  refl = both (proj₁ ga) ap (proj₂ ga)
      by Post refl = both (proj₁ ga) ap (proj₂ ga)

    -- | The base written back, or nothing: after a store.
    record Backs (a : Addr) (s′ : State) : Set where
      constructor backs
      field
        bItems : List (Item σ s′)
        bAre   : map writeI bItems ≡ backE (+ pc) a
        bEvery : ∀ q → In q rows → gets q s ≡ gets q s′ ⊎ In q (map Item.to bItems)

    back-ok : ∀ a m′ → GoodA a → Backs a (state (back pc s a) (fl s) m′)
    back-ok (At n add b m) m′ = by m
      where
      w = moved pc s n add b
      one : (n ≡ PC → ⊥) × Good2 b → ∀ k → backE (+ pc) (At n add b k) ≡ ToReg (core n) (movedE (+ pc) n add b) ∷ []
          → back pc s (At n add b k) ≡ setR n w (reg s) → Backs (At n add b k) (state (back pc s (At n add b k)) (fl s) m′)
      one (nn , gb) k e f = subst (λ r → Backs (At n add b k) (state r (fl s) m′)) (sym f)
        (backs (regItem n s′ nn (set-same n w (reg s)) (VM.movedE-ok R pc< n add b gb) (o-moved n add b) ∷ []) (sym e) every)
        where
        s′ = state (setR n w (reg s)) (fl s) m′
        every : ∀ q → In q rows → gets q s ≡ gets q s′ ⊎ In q (rowR n ∷ [])
        every q j = at (in-++ (map rowR cores) j)
          where ofCore : gets q s ≡ gets q s′ ⊎ q ≡ rowR n → gets q s ≡ gets q s′ ⊎ In q (rowR n ∷ [])
                ofCore (inj₁ e)    = inj₁ e
                ofCore (inj₂ refl) = inj₂ here
                at : In q (map rowR cores) ⊎ In q flagRows → gets q s ≡ gets q s′ ⊎ In q (rowR n ∷ [])
                at (inj₁ k) = ofCore (core-same k _ _)
                at (inj₂ k) = inj₁ (flags-same {q} {s} {s′} refl k)
      by : ∀ k → GoodA (At n add b k) → Backs (At n add b k) (state (back pc s (At n add b k)) (fl s) m′)
      by Off  g = backs [] refl (λ q j → inj₁ (at q (in-++ (map rowR cores) j)))
        where at : ∀ q → In q (map rowR cores) ⊎ In q flagRows → gets q s ≡ gets q (state (reg s) (fl s) m′)
              at q (inj₁ k) = ofC (map-in rowR cores k)
                where ofC : (∃ λ x → q ≡ rowR x) → gets q s ≡ gets q (state (reg s) (fl s) m′)
                      ofC (x , refl) = refl
              at q (inj₂ k) = flags-same {q} {s} {state (reg s) (fl s) m′} refl k
      by Pre  g = one g Pre refl refl
      by Post g = one g Post refl refl

    -- | Under a condition: where it does not hold, each row is written what
    -- it has.
    guard-ok : ∀ {g ws s′} b → Has g W1 (H.bool M b) → O g → Writes ws s′ → Writes (guarded g ws) (if b then s′ else s)
    guard-ok {g} {ws} {s′} b hg og (wr is refl ev ce) = wr (map one is) (are is) (every b) (cells b)
      where
      pick : ∀ b q → (if b then gets q s′ else gets q s) ≡ gets q (if b then s′ else s)
      pick true  q = refl
      pick false q = refl
      one : Item σ s′ → Item σ (if b then s′ else s)
      one (item q i e h o) = item q i (Sel g e (RegE (place q))) (to (pick b q) (h-sel hg h (row-has fl-rows ag q i))) (og , o , (q , i , refl))
      are : ∀ is → map writeI (map one is) ≡ guarded g (map writeI is)
      are []       = refl
      are (i ∷ is) = cong (_ ∷_) (are is)
      tos : ∀ is → map Item.to (map one is) ≡ map Item.to is
      tos []       = refl
      tos (i ∷ is) = cong (Item.to i ∷_) (tos is)
      every : ∀ b′ q → In q rows → gets q s ≡ gets q (if b′ then s′ else s) ⊎ In q (map Item.to (map one is))
      every true  q j = subst (λ l → gets q s ≡ gets q s′ ⊎ In q l) (sym (tos is)) (ev q j)
      every false q j = inj₁ refl
      cells : ∀ b′ a → mem s a ≡ mem (if b′ then s′ else s) a
      cells true  a = ce a
      cells false a = refl

    Done : List Write → State → Set
    Done ws s′ = ∃ λ τ → Exec σ (together (lcOverlaps cfg) tmp ws) τ [] × τ ≈ s′

    run : ∀ {ws s′} → Writes ws s′ → Done ws s′
    run {s′ = s′} (wr is e every cells) = subst (λ ws → Done ws s′) e (flat-ok fl-rows ag is every cells)

    -- | One register stored is a list of one.
    flat-store-ok′ : ∀ {s′ a e w x v} n → Has a W32 x → Has e w v → O a → O e → bits w ≡ suc n ℕ.* 8 → x ℕ.+ suc n ℕ.≤ 2 ^ 64
                   → (is : List (Item σ s′)) → (∀ q → In q rows → gets q s ≡ gets q s′ ⊎ In q (map Item.to is))
                   → (∀ c → writeLE 8 (suc n) x v (mem s) c ≡ mem s′ c) → Done (ToMem a e ∷ map writeI is) s′
    flat-store-ok′ n ha he oa oe bw le is every m = flat-stores-ok fl-rows ag (putting n ha he oa oe bw le ∷ []) is every m

    store-ok : ∀ sz t a → GoodA a → Done (writes (+ pc) (Str sz t a)) (exec pc (Str sz t a) s)
    store-ok sz t a g = by (back-ok a (mem (exec pc (Str sz t a) s)) g)
      where
      x = address pc s a
      hx = VM.addressE-ok R pc< a g
      v = mod2 (8 ℕ.* bytesIn sz) (+ rd pc s t)
      by : Backs a (exec pc (Str sz t a) s) → Done (writes (+ pc) (Str sz t a)) (exec pc (Str sz t a) s)
      by (backs is e every) = at (cellsOf sz (H.below M hx))
        where
        at : (∃ λ n → (bits (sizeW sz) ≡ suc n ℕ.* 8) × (x ℕ.+ suc n ℕ.≤ 2 ^ 64) × (suc n ≡ bytesIn sz)) → Done (writes (+ pc) (Str sz t a)) (exec pc (Str sz t a) s)
        at (n , bw , le , k) = subst (λ ws → Done (ToMem (addressE (+ pc) a) (storeE sz (readR (+ pc) t)) ∷ ws) (exec pc (Str sz t a) s)) e
          (flat-store-ok′ n hx (store-has sz (VM.readR-ok R pc< t)) (o-address a) (o-store sz (o-rd (+ pc) t)) bw le is every
            (λ c → cong (λ j → writeLE 8 j x v (mem s) c) k))

    -- (the lifter's lists are joined by Haskell's)
    append : ∀ (a b : List Write) → a ++ b ≡ a HP.++ b
    append []      b = refl
    append (x ∷ a) b = cong (x ∷_) (append a b)

    -- | Several loaded: a register's value is its word's, as no later one is
    -- of it.
    Hold : ℕ → ℤ → List Rn → (Rn → ℕ) → Set
    Hold b o []       r = ⊤
    Hold b o (t ∷ ts) r = r t ≡ loaded SWord false (mem s) (plus b o) × Hold b (o ℤ.+ + 4) ts r

    set-other : ∀ {t u} v r → (t ≡ u → ⊥) → setR t v r u ≡ r u
    set-other {t} {u} v r ne = at (eqR u t)
      where at : u ≡ t ⊎ (numR u ≡ᵇ numR t) ≡ false → setR t v r u ≡ r u
            at (inj₁ e) = ⊥-elim (ne (sym e))
            at (inj₂ e) = cong (λ c → if c then v else r u) e

    hold-set : ∀ {b} t v o us {r} → Out t us → Hold b o us r → Hold b o us (setR t v r)
    hold-set t v o []       out       h        = tt
    hold-set t v o (u ∷ us) {r} (ne , out) (h , hs) = trans (set-other v r ne) h , hold-set t v (o ℤ.+ + 4) us out hs

    loads-hold : ∀ b o ts r → Once ts → Hold b o ts (loads (mem s) b o ts r)
    loads-hold b o []       r g = tt
    loads-hold b o (t ∷ ts) r (_ , out , g) = set-same t _ (loads (mem s) b (o ℤ.+ + 4) ts r) , hold-set t _ (o ℤ.+ + 4) ts out (loads-hold b (o ℤ.+ + 4) ts r g)

    -- | And every other is as it was.
    loads-at : ∀ b o ts r x → loads (mem s) b o ts r x ≡ r x ⊎ In (rowR x) (map rowR ts)
    loads-at b o []       r x = inj₁ refl
    loads-at b o (t ∷ ts) r x = at (eqR x t) (loads-at b (o ℤ.+ + 4) ts r x)
      where at : x ≡ t ⊎ (numR x ≡ᵇ numR t) ≡ false → loads (mem s) b (o ℤ.+ + 4) ts r x ≡ r x ⊎ In (rowR x) (map rowR ts)
               → loads (mem s) b o (t ∷ ts) r x ≡ r x ⊎ In (rowR x) (map rowR (t ∷ ts))
            at (inj₁ refl) _        = inj₂ here
            at (inj₂ e)    (inj₁ h) = inj₁ (trans (cong (λ c → if c then loaded SWord false (mem s) (plus b o) else loads (mem s) b (o ℤ.+ + 4) ts r x) e) h)
            at (inj₂ e)    (inj₂ m) = inj₂ (there m)

    loads-out : ∀ b o ts r x → Out x ts → loads (mem s) b o ts r x ≡ r x
    loads-out b o []       r x out        = refl
    loads-out b o (t ∷ ts) r x (ne , out) = trans (set-other _ (loads (mem s) b (o ℤ.+ + 4) ts r) (λ e → ne (sym e))) (loads-out b (o ℤ.+ + 4) ts r x out)

    record Loaded (n : Rn) (o : ℤ) (ts : List Rn) (s′ : State) : Set where
      constructor loadedAs
      field
        lItems : List (Item σ s′)
        lAre   : map writeI lItems ≡ loadsE n o ts
        lRows  : map Item.to lItems ≡ map rowR ts

    loads-ok : ∀ n o ts s′ → (n ≡ PC → ⊥) → Once ts → Hold (reg s n) o ts (reg s′) → Loaded n o ts s′
    loads-ok n o []       s′ nn g h = loadedAs [] refl refl
    loads-ok n o (t ∷ ts) s′ nn (nt , _ , g) (h , hs) = on (loads-ok n (o ℤ.+ + 4) ts s′ nn g hs)
      where
      i = regItem t s′ nt h (load-has SWord false (VM.atE-ok R pc< n o nn)) (rowOf n nn , tt)
      on : Loaded n (o ℤ.+ + 4) ts s′ → Loaded n o (t ∷ ts) s′
      on (loadedAs is e r) = loadedAs (i ∷ is) (cong (writeI i ∷_) e) (cong (rowR t ∷_) r)

    -- | The base changed, or not.
    Changed : HM.Maybe ℤ → Rn → State → Set
    Changed HM.Nothing  n s′ = ⊤
    Changed (HM.Just z) n s′ = reg s′ n ≡ plus (reg s n) z

    record Added (z : HM.Maybe ℤ) (n : Rn) (s′ : State) : Set where
      constructor addedAs
      field
        aItems : List (Item σ s′)
        aAre   : map writeI aItems ≡ addedE z n
        aEvery : ∀ x → added z n (reg s) x ≡ reg s x ⊎ In (rowR x) (map Item.to aItems)

    added-ok : ∀ z n s′ → (n ≡ PC → ⊥) → Changed z n s′ → Added z n s′
    added-ok HM.Nothing  n s′ nn h = addedAs [] refl (λ x → inj₁ refl)
    added-ok (HM.Just z) n s′ nn h =
      addedAs (regItem n s′ nn h (VM.atE-ok R pc< n z nn) (rowOf n nn , tt) ∷ []) refl (λ x → at x (eqR x n))
      where at : ∀ x → x ≡ n ⊎ (numR x ≡ᵇ numR n) ≡ false → added (HM.Just z) n (reg s) x ≡ reg s x ⊎ In (rowR x) (rowR n ∷ [])
            at x (inj₁ refl) = inj₂ here
            at x (inj₂ e)    = inj₁ (cong (λ c → if c then plus (reg s n) z else reg s x) e)

    -- | Every row, if every core register is as before or written.
    core-rows : ∀ {r′ m′ ws} → (∀ x → reg s x ≡ r′ x ⊎ In (rowR x) ws) → ∀ q → In q rows → gets q s ≡ gets q (state r′ (fl s) m′) ⊎ In q ws
    core-rows {r′} {m′} {ws} h q j = at (in-++ (map rowR cores) j)
      where ofCore : (∃ λ x → q ≡ rowR x) → gets q s ≡ gets q (state r′ (fl s) m′) ⊎ In q ws
            ofCore (x , refl) = h x
            at : In q (map rowR cores) ⊎ In q flagRows → gets q s ≡ gets q (state r′ (fl s) m′) ⊎ In q ws
            at (inj₁ k) = ofCore (map-in rowR cores k)
            at (inj₂ k) = inj₁ (flags-same {q} {s} {state r′ (fl s) m′} refl k)

    ldm-ok : ∀ n o z ts → Good (Ldm n o z ts) → Writes (writes (+ pc) (Ldm n o z ts)) (exec pc (Ldm n o z ts) s)
    ldm-ok n o z ts (nn , g , f) = by (loads-ok n o ts s′ nn g (loads-hold (reg s n) o ts r₁ g)) (added-ok z n s′ nn (still z f))
      where
      r₁ = added z n (reg s)
      s′ = exec pc (Ldm n o z ts) s
      still : ∀ z → Free z n ts → Changed z n (exec pc (Ldm n o z ts) s)
      still (HM.Just z) f = trans (loads-out (reg s n) o ts (added (HM.Just z) n (reg s)) n f) (set-same n _ (reg s))
      still HM.Nothing  f = tt
      by : Loaded n o ts s′ → Added z n s′ → Writes (writes (+ pc) (Ldm n o z ts)) s′
      by (loadedAs is e r) (addedAs js e′ h) = wr (is ++ js) (trans (trans (map-++ writeI is js) (cong₂ _++_ e e′)) (append (loadsE n o ts) (addedE z n))) (core-rows every) (λ c → refl)
        where
        every : ∀ x → reg s x ≡ reg s′ x ⊎ In (rowR x) (map Item.to (is ++ js))
        every x = at (loads-at (reg s n) o ts r₁ x) (h x)
          where
          at : reg s′ x ≡ r₁ x ⊎ In (rowR x) (map rowR ts) → r₁ x ≡ reg s x ⊎ In (rowR x) (map Item.to js) → reg s x ≡ reg s′ x ⊎ In (rowR x) (map Item.to (is ++ js))
          at (inj₁ a) (inj₁ b) = inj₁ (sym (trans a b))
          at (inj₁ a) (inj₂ m) = inj₂ (subst (In (rowR x)) (sym (map-++ Item.to is js)) (in-r (map Item.to is) m))
          at (inj₂ m) _        = inj₂ (subst (In (rowR x)) (sym (map-++ Item.to is js)) (in-l (map Item.to js) (subst (In (rowR x)) (sym r) m)))

    core-has : ∀ t → (t ≡ PC → ⊥) → Has (RegE (core t)) W32 (reg s t)
    core-has t nt = row-has fl-rows ag (rowR t) (inR t nt)

    -- | Several stored.
    record Stored (n : Rn) (o : ℤ) (ts : List Rn) : Set where
      constructor storedAs
      field
        sPuts : List (Put σ)
        sAre  : map writeP sPuts ≡ storesE n o ts
        sMem  : ∀ m → putAll sPuts m ≡ stores (reg s) (reg s n) o ts m

    stores-ok : ∀ n o ts → (n ≡ PC → ⊥) → Once ts → Stored n o ts
    stores-ok n o []       nn g = storedAs [] refl (λ m → refl)
    stores-ok n o (t ∷ ts) nn (nt , _ , g) = on (stores-ok n (o ℤ.+ + 4) ts nn g)
      where
      ha = VM.atE-ok R pc< n o nn
      p : Put σ
      p = putting 3 ha (core-has t nt) (rowOf n nn , tt) (rowOf t nt) refl (word-room (H.below M ha))
      on : Stored n (o ℤ.+ + 4) ts → Stored n o (t ∷ ts)
      on (storedAs ps e h) = storedAs (p ∷ ps) (cong (writeP p ∷_) e) (λ m → h (writeLE 8 4 (plus (reg s n) o) (reg s t) m))

    stm-ok : ∀ n o z ts → Good (Stm n o z ts) → Done (writes (+ pc) (Stm n o z ts)) (exec pc (Stm n o z ts) s)
    stm-ok n o z ts (nn , g) = by (stores-ok n o ts nn g) (added-ok z n s′ nn (still z))
      where
      s′ = exec pc (Stm n o z ts) s
      still : ∀ z → Changed z n (exec pc (Stm n o z ts) s)
      still HM.Nothing  = tt
      still (HM.Just z) = set-same n _ (reg s)
      by : Stored n o ts → Added z n s′ → Done (writes (+ pc) (Stm n o z ts)) s′
      by (storedAs ps e h) (addedAs is e′ k) = subst (λ ws → Done ws s′) (trans (cong₂ _++_ e e′) (append (storesE n o ts) (addedE z n)))
        (flat-stores-ok fl-rows ag ps is (core-rows (λ x → turn (k x))) (λ c → cong (λ m → m c) (h (mem s))))
        where turn : ∀ {x} → added z n (reg s) x ≡ reg s x ⊎ In (rowR x) (map Item.to is) → reg s x ≡ added z n (reg s) x ⊎ In (rowR x) (map Item.to is)
              turn (inj₁ q) = inj₁ (sym q)
              turn (inj₂ m) = inj₂ m

    always : ∀ i → Good i → Done (writes (+ pc) i) (exec pc i s)
    always (Ldr sz sg t a) g          = run (load-ok sz sg t a g)
    always (Str sz t a) g             = store-ok sz t a g
    always (Ldm n o z ts) g           = run (ldm-ok n o z ts g)
    always (Stm n o z ts) g           = stm-ok n o z ts g
    always i@(DataP _ _ _ _ _) g      = run (writes-ok i refl g)
    always i@(Test _ _ _) g           = run (writes-ok i refl g)
    always i@(MulA _ _ _ _ _) g       = run (writes-ok i refl g)
    always i@(MulS _ _ _ _) g         = run (writes-ok i refl g)
    always i@(Long _ _ _ _ _ _ _) g   = run (writes-ok i refl g)
    always i@(Maal _ _ _ _) g         = run (writes-ok i refl g)
    always i@(Top _ _) g              = run (writes-ok i refl g)
    always i@(Bits _ _ _ _ _ _) g    = run (writes-ok i refl g)
    always i@(Insert _ _ _ _) g       = run (writes-ok i refl g)
    always (Leave n o z ts) g         = run (ldm-ok n o z ts g)
    always (Link o) g                 = run (toRd-ok false LR (λ ()) (VM.link-ok R pc<) (o-logic tt rCS))
    always Back g                     = flat-ok fl-rows ag [] (λ q j → inj₁ refl) (λ c → refl)
    always (Jump o) g                 = flat-ok fl-rows ag [] (λ q j → inj₁ refl) (λ c → refl)
    always i@(Zeros _ _) g            = run (writes-ok i refl g)

  -- | An instruction's statements run, to a state that agrees with the one
  -- the manual gives.
  lift-ok : ∀ c i {ws} → Good i → lift (+ pc) c i ≡ HM.Just ws
          → ∃ λ τ → Exec σ (together (lcOverlaps cfg) tmp ws) τ [] × τ ≈ step pc c i s
  lift-ok c i {ws} g = at c
    where
    under : ∀ c → unless (touches i) (guarded (condE c) (writes (+ pc) i)) ≡ HM.Just ws → Done ws (step pc c i s)
    under c = by (touches i) refl
      where by : ∀ b → touches i ≡ b → unless b (guarded (condE c) (writes (+ pc) i)) ≡ HM.Just ws → Done ws (step pc c i s)
            by false e refl = run (guard-ok (holds c (fl s)) (VM.condE-ok R pc< c) (o-cond c) (writes-ok i e g))
            by true  e ()
    at : ∀ c → lift (+ pc) c i ≡ HM.Just ws → Done ws (step pc c i s)
    at CEq = under CEq
    at CNe = under CNe
    at CCs = under CCs
    at CCc = under CCc
    at CMi = under CMi
    at CPl = under CPl
    at CVs = under CVs
    at CVc = under CVc
    at CHi = under CHi
    at CLs = under CLs
    at CGe = under CGe
    at CLt = under CLt
    at CGt = under CGt
    at CLe = under CLe
    at CAl = by (leaves i)
      where by : ∀ b → unless b (writes (+ pc) i) ≡ HM.Just ws → Done ws (exec pc i s)
            by false refl = always i g
            by true  ()

  -- | What a branch round an instruction needs (a load or a store under a
  -- condition): the condition's value; where it holds, the writes do what
  -- the manual says; where not, nothing is to be done.
  round-ok : ∀ c i → Good i
           → Has (condE c) W1 (H.bool M (holds c (fl s)))
           × (holds c (fl s) ≡ true → Done (writes (+ pc) i) (step pc c i s))
           × (holds c (fl s) ≡ false → σ ≈ step pc c i s)
  round-ok c i g = VM.condE-ok R pc< c
    , (λ e → subst (λ b → Done (writes (+ pc) i) (if b then exec pc i s else s)) (sym e) (always i g))
    , (λ e → subst (λ b → σ ≈ (if b then exec pc i s else s)) (sym e) ag)

  -- | Its writes do what it does, whatever its condition.
  exec-ok : ∀ i → Good i → ∃ λ τ → Exec σ (together (lcOverlaps cfg) tmp (writes (+ pc) i)) τ [] × τ ≈ exec pc i s
  exec-ok = always
