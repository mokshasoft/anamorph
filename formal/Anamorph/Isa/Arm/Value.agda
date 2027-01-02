-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it imports Anamorph.IR.Simplify; formal/check.sh refuses
-- what --safe would.)
--
-- The values ARM's lifter writes (Anamorph.Isa.Arm.Lift) are the manual's
-- (Anamorph.Isa.Arm.Spec): of the second operand and its carry, of each
-- data-processing result and the seven flags kept of it, and of each
-- condition; in any machine whose registers and flags read as the state's.
open import Anamorph.IR.Eval using (Machine)

module Anamorph.Isa.Arm.Value (M : Machine) where

open import Data.Bool.Base as B using (Bool; true; false; not; _∧_; _∨_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base as ℤ using (ℤ; +_; ∣_∣)
import Data.Integer.Properties as ℤP
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:=_; _:+_; _:-_; :-_; con)
open import Data.Maybe.Base using (just)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _∸_; _^_; _<_; _≤_; _<ᵇ_; z≤n; s≤s)
open import Data.Nat.DivMod using (_%_; m%n<n; [m+kn]%n≡m%n)
import Data.Nat.Properties as NP
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
import Haskell.Prim.Maybe as HM

open import Anamorph.IR.Expr
open import Anamorph.IR.Simplify using (cnst; kOf)
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Isa.Arm.Insn
open import Anamorph.Isa.Arm.Lift
open import Anamorph.Isa.Arm.Spec
open import Anamorph.Isa.Build
open import Anamorph.Isa.Build.Bits
open import Anamorph.Isa.Build.Flags M
open import Anamorph.Isa.Build.Has M hiding (value)
open import Anamorph.Isa.Build.Parts M
open import Anamorph.Isa.Op
import Anamorph.Isa.Op.Laws as L
open import Anamorph.Isa.Op.Bits using (bitOf≡)
open import Anamorph.Isa.Op.Sum using (lt-t; lt-f)
open import Anamorph.Prim using (modI; subI)
import Anamorph.Word as Word
open Word using (mod2; inv; shl; shr; sar; bit; odd; shiftRℕ)
open import Anamorph.Word.Bits using (bitAt; bit-ext; mod-bit; mul-bit; xorN-bit; below-bit; below-or)
open import Anamorph.Word.BitLaws using (ones-bit)
open import Anamorph.Word.Arith using (mod2-+ˡ; mod2-+ʳ; mod2--ʳ; mod2-*ˡ; mod2-*ʳ)
open import Anamorph.Word.Halves using (shift-0; slice-0)
open import Anamorph.Word.Insert using (insert)
open import Anamorph.Word.Laws using (mod2-<; mod2-id; mod2-signed)
open import Anamorph.Word.Slice using (inv-bit; inv-eq; slice)

-- ---------------------------------------------------------------------------
-- Counts and constants

private
  n<2^ : ∀ n → n < 2 ^ n
  n<2^ zero    = s≤s z≤n
  n<2^ (suc n) = NP.<-≤-trans (s≤s (n<2^ n)) (NP.≤-trans (NP.+-monoˡ-≤ (2 ^ n) (NP.m^n>0 2 n)) (NP.≤-reflexive (cong (λ z → 2 ^ n + z) (sym (NP.+-identityʳ (2 ^ n))))))

  less32 : ∀ {k} → k ≤ 32 → k < 2 ^ 32
  less32 le = NP.≤-<-trans le (n<2^ 32)

  minus : ∀ {m n} → n ≤ m → + m ℤ.- + n ≡ + (m ∸ n)
  minus {m} {n} le = trans (ℤP.m-n≡m⊖n m n) (ℤP.⊖-≥ le)

  count : ∀ z {k} → z ≡ + k → k ≤ 32 → Has (k32 z) W32 k
  count .(+ k) {k} refl le = to (mod2-id 32 (less32 le)) (h-cnst W32 (+ k))

  ≤32 : ∀ {m} → m < 32 → m ≤ 32
  ≤32 = NP.<⇒≤

-- ---------------------------------------------------------------------------
-- Shifts by nothing, and the last bit of a shift to the left past the width

private
  shl-0 : ∀ x → x < 2 ^ 32 → shl 32 x 0 ≡ x
  shl-0 x lt = trans (cong (λ z → mod2 32 (+ z)) (NP.*-identityʳ x)) (mod2-id 32 lt)

  shr-0 : ∀ x → shr 32 x 0 ≡ x
  shr-0 x = shift-0 x

  sar-0 : ∀ x → x < 2 ^ 32 → sar 32 x 0 ≡ x
  sar-0 x lt = trans (cong (mod2 32) (at (Word.signed 32 x))) (trans (sym (L.same 32 x)) (mod2-id 32 lt))
    where
    open import Data.Integer.DivMod using (a≡a%ℕn+[a/ℕn]*n; n%ℕd<d; _%ℕ_; _/ℕ_)
    at : ∀ z → Word.shiftRℤ z 0 ≡ z
    at z = sym (trans (a≡a%ℕn+[a/ℕn]*n z 1) (trans (cong (λ r → + r ℤ.+ (z /ℕ 1) ℤ.* + 1) (NP.n<1⇒n≡0 (n%ℕd<d z 1))) (trans (ℤP.+-identityˡ _) (ℤP.*-identityʳ (z /ℕ 1)))))

-- | x with all its 32 bits turned round.
private
  xor-ones : ∀ w x → x < 2 ^ w → Word.xor w x (2 ^ w ∸ 1) ≡ inv w x
  xor-ones w x lt = bit-ext _ _ λ i →
    trans (mod-bit w (Word.xorN x (2 ^ w ∸ 1)) i)
      (trans (cong (_∧ (i <ᵇ w)) (trans (xorN-bit x (2 ^ w ∸ 1) i) (cong (bitAt x i B.xor_) (ones-bit w i))))
        (trans (by (bitAt x i) (i <ᵇ w)) (sym (inv-bit w x i lt))))
    where by : ∀ a b → ((a B.xor b) ∧ b) ≡ (not a ∧ b)
          by true  true  = refl
          by true  false = refl
          by false true  = refl
          by false false = refl

  ones32 : mod2 32 (+ 0xFFFFFFFF) ≡ 2 ^ 32 ∸ 1
  ones32 = refl

complE-ok : ∀ {a x} → Has a W32 x → Has (complE a) W32 (inv 32 x)
complE-ok {x = x} h = h-bin {o = Xor} h (to ones32 (h-cnst W32 (+ 0xFFFFFFFF))) (cong just (xor-ones 32 x (below h)))

-- | The bit a shift to the left by a count leaves, whatever the count: it
-- is at the width less the count.
private
  -- a shift to the left past the width leaves nothing, nor does one to
  -- the right by what 32 less the count is then
  past : ∀ w x j → w + suc j ≤ 2 ^ w → odd (shr w x (Word.sub w w (suc w + j))) ≡ shlOut w x (suc w + j)
  past w x j le = trans (cong odd big) (sym (trans (bitOf≡ (x * 2 ^ (suc w + j)) w) (trans (mul-bit (suc w + j) x w) (cong (λ b → B.if b then false else bitAt x (w ∸ (suc w + j))) (lt-t {w} {suc w + j} (NP.m≤m+n (suc w) j))))))
    where
    minus1 : ∀ w j → w ℤ.- (+ 1 ℤ.+ w ℤ.+ j) ≡ ℤ.- j ℤ.- + 1
    minus1 = solve 2 (λ w j → w :- (con (+ 1) :+ w :+ j) := :- j :- con (+ 1)) refl
    wrapped : Word.sub w w (suc w + j) ≡ 2 ^ w ∸ suc j
    wrapped = trans (cong (mod2 w) (minus1 (+ w) (+ j))) (inv-eq w j (NP.≤-trans (NP.m≤n+m (suc j) w) le))
    big : shr w x (Word.sub w w (suc w + j)) ≡ 0
    big = trans (cong (shr w x) wrapped) (cong (λ b → B.if b then shiftRℕ x (2 ^ w ∸ suc j) else 0) (lt-f (NP.m+n≤o⇒m≤o∸n w le)))

  word : ∀ w {k} → k ≤ bits w → mod2 (bits w) (+ k) ≡ k
  word w le = mod2-id (bits w) (NP.≤-<-trans le (n<2^ (bits w)))

toLeft : ∀ {a c w x} n → W1 <W w → n ≤ 2 ^ bits w → Has a w x → Has c w n → Has (bitB a (Bin Sub (cnst w (+ bits w)) c)) W1 (bool (shlOut (bits w) x n))
toLeft {a} {c} {w} {x} n lw le ha hc = by (NP.≤-total n (bits w))
  where
  ŵ = bits w
  Goal = Has (bitB a (Bin Sub (cnst w (+ ŵ)) c)) W1 (bool (shlOut ŵ x n))
  whole : Has (cnst w (+ ŵ)) w ŵ
  whole = to (word w NP.≤-refl) (h-cnst w (+ ŵ))
  within : n ≤ ŵ → Goal
  within l = shlOut-ok lw ha (h-bin {o = Sub} whole hc (cong just (trans (cong (mod2 ŵ) (minus l)) (word w (NP.m∸n≤m ŵ n))))) n l refl
  beyond : ∀ m → n ≡ ŵ + m → Goal
  beyond zero    e = within (NP.≤-reflexive (trans e (NP.+-identityʳ ŵ)))
  beyond (suc j) e = to (cong bool (trans (cong (λ k → odd (shr ŵ x (Word.sub ŵ ŵ k))) e′) (trans (past ŵ x j (subst (_≤ 2 ^ ŵ) e le)) (cong (shlOut ŵ x) (sym e′)))))
                       (bitB-ok lw ha (h-bin {o = Sub} {v = Word.sub ŵ ŵ n} whole hc refl))
    where e′ : n ≡ suc ŵ + j
          e′ = trans e (NP.+-suc ŵ j)
  by : n ≤ ŵ ⊎ ŵ ≤ n → Goal
  by (inj₁ l) = within l
  by (inj₂ g) = beyond (n ∸ ŵ) (sym (NP.m+[n∸m]≡n g))

-- ---------------------------------------------------------------------------
-- The state, read

-- | The machine's registers and flags read as the state's.
record Reads (s : State) : Set where
  field
    regs : ∀ n → (n ≡ PC → ⊥) → Has (RegE (core n)) W32 (reg s n)
    isEq : Has (RegE ccEQ) W1 (bool (Z (fl s)))
    cs   : Has (RegE ccCS) W1 (bool (C (fl s)))
    mi   : Has (RegE ccMI) W1 (bool (N (fl s)))
    vs   : Has (RegE ccVS) W1 (bool (V (fl s)))
    hi   : Has (RegE ccHI) W1 (bool (higherC (fl s)))
    isLt : Has (RegE ccLT) W1 (bool (less (fl s)))
    isLe : Has (RegE ccLE) W1 (bool (lessEq (fl s)))

-- | A value and a carry.
record ShHas (e : Shifted) (r : ℕ × Bool) : Set where
  constructor shHas
  field
    val-ok : Has (shVal e) W32 (proj₁ r)
    cy-ok  : Has (shCy e) W1 (bool (proj₂ r))
open ShHas

module _ {s : State} (R : Reads s) {pc : ℕ} (pc< : pc < 2 ^ 32) where
  open Reads R

  readR-ok : ∀ n → Has (readR (+ pc) n) W32 (rd pc s n)
  readR-ok PC  = to (mod2-id 32 pc<) (h-cnst W32 (+ pc))
  readR-ok R0  = regs R0 (λ ())
  readR-ok R1  = regs R1 (λ ())
  readR-ok R2  = regs R2 (λ ())
  readR-ok R3  = regs R3 (λ ())
  readR-ok R4  = regs R4 (λ ())
  readR-ok R5  = regs R5 (λ ())
  readR-ok R6  = regs R6 (λ ())
  readR-ok R7  = regs R7 (λ ())
  readR-ok R8  = regs R8 (λ ())
  readR-ok R9  = regs R9 (λ ())
  readR-ok R10 = regs R10 (λ ())
  readR-ok R11 = regs R11 (λ ())
  readR-ok R12 = regs R12 (λ ())
  readR-ok SP  = regs SP (λ ())
  readR-ok LR  = regs LR (λ ())

  -- -------------------------------------------------------------------------
  -- The shifter

  private
    rot-ok : ∀ {a c d x m} → m < 32 → Has a W32 x → Has c W32 m → Has d W32 (32 ∸ m) → ∀ {e} → e ≡ rotB a c d
           → ShHas (MkShifted e (bitB e (k32 (+ 31)))) (rotr 32 x m , bitOf (rotr 32 x m) 31)
    rot-ok lt ha hc hd refl = shHas r (bitB-ok 1<32 r (count (+ 31) refl (NP.m≤m+n 31 1)))
      where r = rotB-ok lt ha hc hd

  byImm-ok : ∀ k {a x} j → suc j ≤ 32 → Has a W32 x → ShHas (byImm k a (+ suc j)) (shiftC k x (suc j) (C (fl s)))
  byImm-ok Lsl j le ha = shHas (h-sh ha (count (+ suc j) refl le))
    (shlOut-ok 1<32 ha (count (+ 32 ℤ.- + suc j) (minus le) (NP.m∸n≤m 32 (suc j))) (suc j) le refl)
  byImm-ok Lsr j le ha = shHas (h-sh ha (count (+ suc j) refl le))
    (shrOut-ok 1<32 ha (count (+ suc j ℤ.- + 1) (minus (s≤s z≤n)) (NP.≤-trans (NP.n≤1+n j) le)) (suc j) refl)
  byImm-ok Asr j le ha = shHas (h-sh ha (count (+ suc j) refl le))
    (sarOut-ok 1<32 ha (count (+ suc j ℤ.- + 1) (minus (s≤s z≤n)) (NP.≤-trans (NP.n≤1+n j) le)) (suc j) refl)
  byImm-ok Ror j le ha = rot-ok lt ha (count _ md (≤32 lt)) (count _ (trans (cong (λ z → + 32 ℤ.- z) md) (minus (≤32 lt))) (NP.m∸n≤m 32 (suc j % 32))) refl
    where
    open import Anamorph.IR.EvalI.Model using (mod2I-ok)
    lt = m%n<n (suc j) 32
    md = mod2I-ok 5 (+ suc j)

  private
    -- 32 less a count, as words
    from32 : ∀ {c n} → n ≤ 32 → Has c W32 n → Has (Bin Sub (k32 (+ 32)) c) W32 (32 ∸ n)
    from32 {n = n} le h = h-bin (count (+ 32) refl NP.≤-refl) h (cong just (trans (cong (mod2 32) (minus le)) (mod2-id 32 (less32 (NP.m∸n≤m 32 n)))))

    less1 : ∀ {c n} → n ≤ 255 → Has c W32 (suc n) → Has (Bin Sub c (k32 (+ 1))) W32 n
    less1 {n = n} le h = h-bin h (count (+ 1) refl (s≤s z≤n))
      (cong just (trans (cong (mod2 32) (minus {suc n} (s≤s z≤n)))
        (mod2-id 32 (NP.<-≤-trans (s≤s le) (NP.^-monoʳ-≤ 2 (NP.m≤m+n 8 24))))))

    Some : Expr → Set
    Some e = ∃ λ q → Has e W1 (bool q)

    low5 : ∀ {c n} → Has c W32 n → Has (lowB (+ 5) c) W32 (n % 32)
    low5 h = lowB-ok h 5 (NP.≤ᵇ⇒≤ 5 32 tt)

  -- | By a count from a register, up to 255.
  byCount-ok : ∀ k {a c x} n → n ≤ 255 → Has a W32 x → Has c W32 n → ShHas (orKept c (byCount k a c)) (shiftC k x n (C (fl s)))
  byCount-ok k {a} {c} {x} zero le ha hc = shHas (valu k) (carr (some k))
    where
    lx = below ha
    valu : ∀ k → Has (shVal (byCount k a c)) W32 x
    valu Lsl = to (shl-0 x lx) (h-sh ha hc)
    valu Lsr = to (shr-0 x) (h-sh ha hc)
    valu Asr = to (sar-0 x lx) (h-sh ha hc)
    valu Ror = to (trans (cong (λ z → mod2 32 (+ (z + x * 2 ^ 32))) (shift-0 x)) (trans ([m+kn]%n≡m%n x x (2 ^ 32)) (mod2-id 32 lx)))
                (rotB-ok {n = 0} (s≤s z≤n) ha (low5 hc) (from32 z≤n (low5 hc)))
    some : ∀ k → Some (shCy (byCount k a c))
    some Lsl = _ , bitB-ok 1<32 ha (h-bin {o = Sub} (count (+ 32) refl NP.≤-refl) hc refl)
    some Lsr = _ , bitB-ok 1<32 ha (h-bin {o = Sub} hc (count (+ 1) refl (s≤s z≤n)) refl)
    some Asr = _ , asBit-ok 1<32 ha (h-bin {o = Sub} hc (count (+ 1) refl (s≤s z≤n)) refl)
    some Ror = _ , cy-ok (rot-ok {m = 0} (s≤s z≤n) ha (low5 hc) (from32 z≤n (low5 hc)) refl)
    carr : Some (shCy (byCount k a c)) → Has (shCy (orKept c (byCount k a c))) W1 (bool (C (fl s)))
    carr (q , h) = h-sel (zeroB-ok hc) cs h
  byCount-ok k {a} {c} {x} n@(suc j) le ha hc = shHas (val-ok (by k)) (h-sel (zeroB-ok hc) cs (cy-ok (by k)))
    where
    j≤ = NP.≤-trans (NP.n≤1+n j) le
    lt = m%n<n n 32
    by : ∀ k → ShHas (byCount k a c) (shiftC k x n (C (fl s)))
    by Lsl = shHas (h-sh ha hc) (toLeft n 1<32 (NP.≤-trans le (NP.≤ᵇ⇒≤ 255 (2 ^ 32) tt)) ha hc)
    by Lsr = shHas (h-sh ha hc) (shrOut-ok 1<32 ha (less1 j≤ hc) n refl)
    by Asr = shHas (h-sh ha hc) (sarOut-ok 1<32 ha (less1 j≤ hc) n refl)
    by Ror = rot-ok lt ha (low5 hc) (from32 (≤32 lt) (low5 hc)) refl

  op2E-ok : ∀ b → Good2 b → ShHas (op2E (+ pc) b) (op2 pc s b)
  op2E-ok (Imm v HM.Nothing)      _ = shHas (h-cnst W32 v) cs
  op2E-ok (Imm v (HM.Just true))  _ = shHas (h-cnst W32 v) (h-cnst W1 (+ 1))
  op2E-ok (Imm v (HM.Just false)) _ = shHas (h-cnst W32 v) (h-cnst W1 (+ 0))
  op2E-ok (Plain m)               _ = shHas (readR-ok m) cs
  op2E-ok (ByImm m k (+ zero))    _ = shHas (to (sym (none k)) (readR-ok m)) (to (cong bool (sym (none′ k))) cs)
    where none : ∀ k → proj₁ (shiftC k (rd pc s m) 0 (C (fl s))) ≡ rd pc s m
          none Lsl = refl
          none Lsr = refl
          none Asr = refl
          none Ror = refl
          none′ : ∀ k → proj₂ (shiftC k (rd pc s m) 0 (C (fl s))) ≡ C (fl s)
          none′ Lsl = refl
          none′ Lsr = refl
          none′ Asr = refl
          none′ Ror = refl
  op2E-ok (ByImm m k (+ suc j))   (le , _) = byImm-ok k j le (readR-ok m)
  op2E-ok (ByImm m k ℤ.-[1+ j ])  (_ , ())
  op2E-ok (Rrx m)                 _ = shHas
    (h-bin (h-sh (readR-ok m) (count (+ 1) refl (s≤s z≤n))) (h-sh (to (bool-bit′ (C (fl s))) (h-zext 1<32 cs)) (count (+ 31) refl (NP.m≤m+n 31 1))) refl)
    (bitB-ok 1<32 (readR-ok m) (count (+ 0) refl z≤n))
    where bool-bit′ : ∀ b → bool b ≡ bit b
          bool-bit′ true  = refl
          bool-bit′ false = refl
  op2E-ok (ByReg m k r)           _ = byCount-ok k (rd pc s r % 256) (NP.≤-pred (m%n<n (rd pc s r) 256)) (readR-ok m) (lowB-ok (readR-ok r) 8 (NP.≤ᵇ⇒≤ 8 32 tt))

  -- -------------------------------------------------------------------------
  -- Results and flags

  record FlHas (f : FlagsE) (g : Flags) : Set where
    constructor flHas
    field
      eq-ok : Has (feEQ f) W1 (bool (Z g))
      cs-ok : Has (feCS f) W1 (bool (C g))
      mi-ok : Has (feMI f) W1 (bool (N g))
      vs-ok : Has (feVS f) W1 (bool (V g))
      hi-ok : Has (feHI f) W1 (bool (higherC g))
      lt-ok : Has (feLT f) W1 (bool (less g))
      le-ok : Has (feLE f) W1 (bool (lessEq g))
  open FlHas public

  fromZNCV-ok : ∀ {z n c v} g → Has z W1 (bool (Z g)) → Has n W1 (bool (N g)) → Has c W1 (bool (C g)) → Has v W1 (bool (V g))
              → FlHas (fromZNCV z n c v) g
  fromZNCV-ok g hz hn hc hv = flHas hz hc hn hv (h-and hc (h-not hz)) l (h-or hz l)
    where
    ne : ∀ a b → not (bool a ℕ.≡ᵇ bool b) ≡ (a B.xor b)
    ne true  true  = refl
    ne true  false = refl
    ne false true  = refl
    ne false false = refl
    l = to (cong bool (ne (N g) (V g))) (h-rel hn hv refl)

  record ResHas (e : ResE) (r : Res) : Set where
    constructor resHas
    field
      res-ok : Has (reVal e) W32 (val r)
      fl-ok  : FlHas (reFlags e) (flagsOf r)
  open ResHas public

  private
    resTo : ∀ {e r r′} → r ≡ r′ → ResHas e r → ResHas e r′
    resTo refl h = h

    logicE-ok : ∀ {v c x q} → Has v W32 x → Has c W1 (bool q) → ResHas (logicE v c) (logic x q (fl s))
    logicE-ok hv hc = resHas hv (fromZNCV-ok _ (zeroB-ok hv) (negB-ok hv) hc vs)

    addE-ok : ∀ {a b x y} → Has a W32 x → Has b W32 y → ResHas (addE a b) (arith (addWith 32 x y false))
    addE-ok ha hb = resHas r (fromZNCV-ok _ (zeroB-ok r) (negB-ok r) (carryAdd-ok ha hb) (overAdd-ok false ha hb r))
      where r = add-ok ha hb

    adcE-ok : ∀ {a b x y} → Has a W32 x → Has b W32 y → ResHas (adcE a b) (arith (addWith 32 x y (C (fl s))))
    adcE-ok ha hb = resHas r (fromZNCV-ok _ (zeroB-ok r) (negB-ok r) (carryAddC-ok 1<32 ha hb cs r) (overAdd-ok (C (fl s)) ha hb r))
      where r = addC-ok 1<32 ha hb cs

    -- a difference, its carry the opposite of the borrow
    diff : Sum → Res
    diff d = res (value d) (noBorrow d) (over d)

    compl : ∀ x y c → y < 2 ^ 32 → arith (addWith 32 x (inv 32 y) c) ≡ diff (subWith 32 x y (not c))
    compl x y c ly = trans (cong₂ (λ v k → res v k (over (addWith 32 x (inv 32 y) c))) (L.compl-value 32 x y c (s≤s z≤n) ly) (L.compl-carry 32 x y c ly))
                       (cong (res _ _) (L.compl-over 32 x y c (s≤s z≤n) ly))

    subE-ok : ∀ {a b x y} → Has a W32 x → Has b W32 y → ResHas (subE a b) (arith (addWith 32 x (inv 32 y) true))
    subE-ok {x = x} {y} ha hb = resTo (sym (compl x y true (below hb))) (resHas r (flHas (equal-ok ha hb) (unborrowed-ok ha hb) (negB-ok r) (overSub-ok false ha hb r)
        (to (cong bool (dm (carry d) (isZero (value d)))) (above-ok ha hb)) (less-ok ha hb) (lessEq-ok ha hb)))
      where
      r = sub-ok ha hb
      d = subWith 32 x y false
      dm : ∀ a b → not (a ∨ b) ≡ (not a ∧ not b)
      dm true  b = refl
      dm false b = refl

    sbcE-ok : ∀ {a b x y} → Has a W32 x → Has b W32 y → ResHas (sbcE a b) (arith (addWith 32 x (inv 32 y) (C (fl s))))
    sbcE-ok {x = x} {y} ha hb = resTo (sym (compl x y (C (fl s)) (below hb)))
      (resHas r (fromZNCV-ok _ (zeroB-ok r) (negB-ok r) (h-not (borrowC-ok 1<32 ha hb b)) (overSub-ok (not (C (fl s))) ha hb r)))
      where b = h-not cs
            r = subC-ok 1<32 ha hb b

    swap : ∀ x y c → addWith 32 x y c ≡ addWith 32 y x c
    swap x y c = cong₂ (λ n z → record { value = mod2 32 (+ n) ; carry = Word.modulus 32 ℕ.≤ᵇ n ; over = not (fits 32 z) })
      (cong (_+ bit c) (NP.+-comm x y)) (cong (ℤ._+ + bit c) (ℤP.+-comm (Word.signed 32 x) (Word.signed 32 y)))

  aluE-ok : ∀ o {a e x r} → Has a W32 x → ShHas e r → ResHas (aluE o a e) (alu o x (proj₁ r) (proj₂ r) (fl s))
  aluE-ok OAnd ha h = logicE-ok (h-bin ha (val-ok h) refl) (cy-ok h)
  aluE-ok OEor ha h = logicE-ok (h-bin ha (val-ok h) refl) (cy-ok h)
  aluE-ok OOrr ha h = logicE-ok (h-bin ha (val-ok h) refl) (cy-ok h)
  aluE-ok OBic ha h = logicE-ok (h-bin ha (complE-ok (val-ok h)) refl) (cy-ok h)
  aluE-ok OMov ha h = logicE-ok (val-ok h) (cy-ok h)
  aluE-ok OMvn ha h = logicE-ok (complE-ok (val-ok h)) (cy-ok h)
  aluE-ok OAdd ha h = addE-ok ha (val-ok h)
  aluE-ok OAdc ha h = adcE-ok ha (val-ok h)
  aluE-ok OSub ha h = subE-ok ha (val-ok h)
  aluE-ok OSbc ha h = sbcE-ok ha (val-ok h)
  aluE-ok ORsb {x = x} {r} ha h = resTo (cong arith (swap (proj₁ r) (inv 32 x) true)) (subE-ok (val-ok h) ha)
  aluE-ok ORsc {x = x} {r} ha h = resTo (cong arith (swap (proj₁ r) (inv 32 x) (C (fl s)))) (sbcE-ok (val-ok h) ha)

  -- | What an instruction computes.
  result-ok : ∀ o n b → Good2 b → ResHas (aluE o (readR (+ pc) n) (op2E (+ pc) b)) (result pc s o n b)
  result-ok o n b g = aluE-ok o (readR-ok n) (op2E-ok b g)

  -- -------------------------------------------------------------------------
  -- Multiplies, movt and clz

  keptE-ok : ∀ {e v} → Has e W32 v → ResHas (keptE e) (kept v (fl s))
  keptE-ok h = logicE-ok h cs

  private
    plusE-ok : ∀ {e} z a → Has e W32 (mod2 32 z) → Has (plusE (+ pc) e a) W32 (mod2 32 (z ℤ.+ + addend pc s a))
    plusE-ok z HM.Nothing  h = to (cong (mod2 32) (sym (ℤP.+-identityʳ z))) h
    plusE-ok z (HM.Just a) h = h-bin h (readR-ok a) (cong just (mod2-+ˡ 32 z (+ rd pc s a)))

  mulA-ok : ∀ n m a → ResHas (keptE (plusE (+ pc) (Bin Mul (readR (+ pc) n) (readR (+ pc) m)) a))
                             (kept (mod2 32 (+ rd pc s n ℤ.* + rd pc s m ℤ.+ + addend pc s a)) (fl s))
  mulA-ok n m a = keptE-ok (plusE-ok (+ rd pc s n ℤ.* + rd pc s m) a (h-bin (readR-ok n) (readR-ok m) refl))

  mulS-ok : ∀ n m a → ResHas (keptE (Bin Sub (readR (+ pc) a) (Bin Mul (readR (+ pc) n) (readR (+ pc) m))))
                             (kept (mod2 32 (+ rd pc s a ℤ.- + rd pc s n ℤ.* + rd pc s m)) (fl s))
  mulS-ok n m a = keptE-ok (h-bin (readR-ok a) (h-bin {o = Mul} (readR-ok n) (readR-ok m) refl)
    (cong just (mod2--ʳ 32 (+ rd pc s a) (+ rd pc s n ℤ.* + rd pc s m))))

  top-ok : ∀ d v → ResHas (keptE (insertB (+ 16) (+ 16) (k32 v) (readR (+ pc) d))) (kept (insert 16 16 (mod2 32 v) (rd pc s d)) (fl s))
  top-ok d v = keptE-ok (insertB-ok (h-cnst W32 v) (readR-ok d) 16 16 NP.≤-refl)

  link-ok : ResHas (keptE (k32 (subI (+ pc) (+ 4)))) (kept (plus pc (ℤ.- + 4)) (fl s))
  link-ok = keptE-ok (h-cnst W32 (subI (+ pc) (+ 4)))

  zeros-ok : ∀ m → ResHas (keptE (Un Clz (readR (+ pc) m))) (kept (Word.clz 32 (rd pc s m)) (fl s))
  zeros-ok m = keptE-ok (h-un (readR-ok m) refl)

  -- -------------------------------------------------------------------------
  -- Fields

  private
    signed-field : ∀ w o n x → o < w → signBits w n (shr w x o) ≡ mod2 w (Word.signed n (slice o n x))
    signed-field w o n x lt = cong (λ b → mod2 w (Word.signed n (mod2 n (+ (B.if b then shiftRℕ x o else 0))))) (lt-t lt)

  fieldE-ok : ∀ sg {e x} o n → o + suc n ≤ 32 → Has e W32 x → Has (fieldE sg (+ o) (+ suc n) e) W32 (field′ sg o (suc n) x)
  fieldE-ok true {e} {x} o n le h = to (signed-field 32 o (suc n) x lt)
      (signB-ok (h-sh h (to (mod2-id 32 (less32 (NP.<⇒≤ lt))) (h-kOf (+ o) h))) n (NP.≤-trans (NP.m≤n+m (suc n) o) le))
    where lt : o < 32
          lt = NP.<-≤-trans (NP.m<m+n o (s≤s z≤n)) le
  fieldE-ok false o n le h = fieldB-ok h o (suc n) (NP.<-≤-trans (NP.m<m+n o (s≤s z≤n)) le) (NP.≤-trans (NP.m≤n+m (suc n) o) le)

  field-ok : ∀ sg a b {o n} → Inside o n → Good2 b
           → ResHas (keptE (plusE (+ pc) (fieldE sg o n (shVal (op2E (+ pc) b))) a))
                    (kept (mod2 32 (+ field′ sg ∣ o ∣ ∣ n ∣ (proj₁ (op2 pc s b)) ℤ.+ + addend pc s a)) (fl s))
  field-ok sg a b (inside {o} {n} refl refl le) g = keptE-ok (plusE-ok (+ field′ sg o (suc n) (proj₁ (op2 pc s b))) a (to (sym (mod2-id 32 (below hf))) hf))
    where hf = fieldE-ok sg o n le (val-ok (op2E-ok b g))

  addendE-ok : ∀ a → Has (addendE (+ pc) a) W32 (addend pc s a)
  addendE-ok HM.Nothing  = h-cnst W32 (+ 0)
  addendE-ok (HM.Just a) = readR-ok a

  put-in-ok : ∀ d a {o n} → Inside o n
            → ResHas (keptE (insertB o n (addendE (+ pc) a) (readR (+ pc) d))) (kept (insert ∣ o ∣ ∣ n ∣ (addend pc s a) (rd pc s d)) (fl s))
  put-in-ok d a (inside {o} {n} refl refl le) = keptE-ok (insertB-ok (addendE-ok a) (readR-ok d) o (suc n) le)

  -- -------------------------------------------------------------------------
  -- Addresses

  baseE-ok : ∀ n → Has (baseE (+ pc) n) W32 (base pc s n)
  baseE-ok PC  = at (modI (+ pc) (+ 4)) (mod2I-ok 2 (+ pc))
    where
    open import Anamorph.IR.EvalI.Model using (mod2I-ok)
    open import Data.Nat.DivMod using (m%n≤m)
    reach : ∀ r → r ℕ.≤ pc → mod2 32 (+ pc ℤ.- + r) ≡ pc ∸ r
    reach r le = trans (cong (mod2 32) (minus le)) (mod2-id 32 (NP.≤-<-trans (NP.m∸n≤m pc r) pc<))
    at : ∀ z → z ≡ + (pc % 4) → Has (k32 (+ pc ℤ.- z)) W32 (pc ∸ pc % 4)
    at z refl = to (reach (pc % 4) (m%n≤m pc 4)) (h-cnst W32 (+ pc ℤ.- + (pc % 4)))
  baseE-ok R0  = regs R0 (λ ())
  baseE-ok R1  = regs R1 (λ ())
  baseE-ok R2  = regs R2 (λ ())
  baseE-ok R3  = regs R3 (λ ())
  baseE-ok R4  = regs R4 (λ ())
  baseE-ok R5  = regs R5 (λ ())
  baseE-ok R6  = regs R6 (λ ())
  baseE-ok R7  = regs R7 (λ ())
  baseE-ok R8  = regs R8 (λ ())
  baseE-ok R9  = regs R9 (λ ())
  baseE-ok R10 = regs R10 (λ ())
  baseE-ok R11 = regs R11 (λ ())
  baseE-ok R12 = regs R12 (λ ())
  baseE-ok SP  = regs SP (λ ())
  baseE-ok LR  = regs LR (λ ())

  movedE-ok : ∀ n add b → Good2 b → Has (movedE (+ pc) n add b) W32 (moved pc s n add b)
  movedE-ok n true  b g = h-bin (baseE-ok n) (val-ok (op2E-ok b g)) refl
  movedE-ok n false b g = h-bin (baseE-ok n) (val-ok (op2E-ok b g)) refl

  addressE-ok : ∀ a → GoodA a → Has (addressE (+ pc) a) W32 (address pc s a)
  addressE-ok (At n add b Off)  g       = movedE-ok n add b g
  addressE-ok (At n add b Pre)  (_ , g) = movedE-ok n add b g
  addressE-ok (At n add b Post) (_ , g) = baseE-ok n

  atE-ok : ∀ n o → (n ≡ PC → ⊥) → Has (atE n o) W32 (plus (reg s n) o)
  atE-ok n o h = h-bin (regs n h) (h-cnst W32 o) (cong just (mod2-+ʳ 32 (+ reg s n) o))

  private
    product-ok : ∀ sg {a b x y} → Has a W32 x → Has b W32 y → Has (productE sg a b) W64 (mod2 64 (product sg x y))
    product-ok false ha hb = h-bin (h-zext 32<64 ha) (h-zext 32<64 hb) refl
    product-ok true {x = x} {y} ha hb = h-bin (h-sext 32<64 ha) (h-sext 32<64 hb)
      (cong just (trans (mod2-*ˡ 64 (Word.signed 32 x) (+ mod2 64 (Word.signed 32 y))) (mod2-*ʳ 64 (Word.signed 32 x) (Word.signed 32 y))))

    -- the pair, as a number of either kind
    pair-mod : ∀ sg z j → mod2 64 (z ℤ.+ + j) ≡ mod2 64 (z ℤ.+ (B.if sg then Word.signed 64 j else + j))
    pair-mod false z j = refl
    pair-mod true  z j = trans (sym (mod2-+ʳ 64 z (+ j))) (trans (cong (λ v → mod2 64 (z ℤ.+ + v)) (L.same 64 j)) (mod2-+ʳ 64 z (Word.signed 64 j)))

  long-ok : ∀ sg ac {a b l h x y u v} → Has a W32 x → Has b W32 y → Has l W32 u → Has h W32 v
          → Has (longE ac (productE sg a b) l h) W64 (mod2 64 (product sg x y ℤ.+ accumulated sg ac u v))
  long-ok sg false {x = x} {y} ha hb hl hh = to (cong (mod2 64) (sym (ℤP.+-identityʳ (product sg x y)))) (product-ok sg ha hb)
  long-ok sg true {x = x} {y} {u} {v} ha hb hl hh =
    h-bin (product-ok sg ha hb) (joinB-ok 32<64 32<64 NP.≤-refl hh hl)
      (cong just (trans (mod2-+ˡ 64 (product sg x y) (+ join 32 v u)) (pair-mod sg (product sg x y) (join 32 v u))))

  maal-ok : ∀ {a b l h x y u v} → Has a W32 x → Has b W32 y → Has l W32 u → Has h W32 v
          → Has (Bin Add (Bin Add (productE false a b) (ZExt W64 l)) (ZExt W64 h)) W64 (mod2 64 (+ x ℤ.* + y ℤ.+ + u ℤ.+ + v))
  maal-ok {x = x} {y} {u} {v} ha hb hl hh =
    h-bin (h-bin (product-ok false ha hb) (h-zext 32<64 hl) (cong just (mod2-+ˡ 64 (+ x ℤ.* + y) (+ u)))) (h-zext 32<64 hh)
      (cong just (mod2-+ˡ 64 (+ x ℤ.* + y ℤ.+ + u) (+ v)))

  -- | The two halves of 64 bits, and their flags.
  low-ok : ∀ {e v} → Has e W64 v → Has (Trunc W32 e) W32 (slice 0 32 v)
  low-ok {v = v} h = to (sym (slice-0 32 v)) (h-trunc 32<64 h)

  high-ok : ∀ {e v} → Has e W64 v → Has (Trunc W32 (Shift Shr e (k32 (+ 32)))) W32 (slice 32 32 v)
  high-ok h = h-trunc 32<64 (h-sh h (count (+ 32) refl NP.≤-refl))

  wide-flags : ∀ {e v} → Has e W64 v → FlHas (fromZNCV (zeroB e) (negB e) (RegE ccCS) (RegE ccVS)) (flags (isNeg 64 v) (isZero v) (C (fl s)) (V (fl s)))
  wide-flags h = fromZNCV-ok _ (zeroB-ok h) (negB-ok h) cs vs

  -- -------------------------------------------------------------------------
  -- Conditions

  condE-ok : ∀ c → Has (condE c) W1 (bool (holds c (fl s)))
  condE-ok CEq = isEq
  condE-ok CNe = h-not isEq
  condE-ok CCs = cs
  condE-ok CCc = h-not cs
  condE-ok CMi = mi
  condE-ok CPl = h-not mi
  condE-ok CVs = vs
  condE-ok CVc = h-not vs
  condE-ok CHi = hi
  condE-ok CLs = h-not hi
  condE-ok CGe = h-not isLt
  condE-ok CLt = isLt
  condE-ok CGt = to (cong bool (gt (Z (fl s)) (less (fl s)))) (h-not isLe)
    where gt : ∀ z l → not (z ∨ l) ≡ (not l ∧ not z)
          gt true  true  = refl
          gt true  false = refl
          gt false true  = refl
          gt false false = refl
  condE-ok CLe = to (cong bool (le′ (Z (fl s)) (less (fl s)))) isLe
    where le′ : ∀ z l → (z ∨ l) ≡ not (not l ∧ not z)
          le′ true  true  = refl
          le′ true  false = refl
          le′ false true  = refl
          le′ false false = refl
  condE-ok CAl = h-cnst W1 (+ 1)
