-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: Anamorph.C.PrintE is compiled by agda2hs.)
--
-- The expression printer is right (plan 0.16, section 4, C6b): what
-- Anamorph.C.PrintE prints of a typed expression of width n is, where the
-- C variables hold the registers' values, a C expression with no undefined
-- behaviour whose number modulo 2^n is the IR's value, within the bound
-- the printer gives it. Built up piece by piece; first the literals.
module Anamorph.C.PrintE.Sound where

open import Data.Bool.Base using (Bool; true; false; T; _∧_; if_then_else_)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_; _<_; _∸_)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂) renaming (_×_ to _⊗_)
open import Data.Nat.Properties using (<⇒<ᵇ; ≤ᵇ⇒≤; ≤⇒≤ᵇ; ^-monoʳ-≤; <-≤-trans; ≮⇒≥; m<n⇒0<n∸m; ∸-monoʳ-≤; m+n∸m≡n; +-identityʳ; ≤-trans; ≤-reflexive; <⇒≤; ≤-refl; n≤1+n; ≤-antisym)
open import Data.Integer.Properties using (m-n≡m⊖n; ⊖-<)
open import Data.Empty using (⊥-elim)
open import Data.Nat.DivMod using (m<n⇒m%n≡m)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂; subst; sym)
import Haskell.Prelude as HP

open import Anamorph.C.Syntax using (CTy; Ty) renaming (bits to tbits)
open import Anamorph.C.Int using (fits; num; conv; prom; cast; common; CEnv; var; module Sem)
open import Anamorph.Word using (mod2; signed; modulus; andN)
open import Anamorph.Word.BitLaws using (mod2-andN)
open import Anamorph.Word.Laws using (mod2-id; mod2-signed; signed-small; mod2-<; mod2-mod2ℤ)
open import Anamorph.Word.Slice using (slice)
open import Anamorph.Word.Halves using (shift-0)
open import Anamorph.Word.Arith using (mod2-mod2; mod2-+ˡ; mod2-+ʳ; mod2--ˡ; mod2--ʳ; mod2-*ˡ; mod2-*ʳ)
open import Anamorph.C.IntLaws using (num-conv; ∧-l; ∧-r; lt-T; le-T)
open import Anamorph.C.PrintE using (litTy; constP; wBits; cBits; P; MkP; pe; pt; pneg; pw; promote; regP; PCfg; MkPCfg; commonTy; exactP)
open import Anamorph.C.Syntax using (EVar; ECast; EBin; COp; CAnd)
open import Anamorph.IR.Expr using (Reg; MkReg)
open import Anamorph.C.Syntax using (ELit)
open import Anamorph.IR.Expr using (W; W1; W8; W16; W32; W64)
open import Anamorph.IR.Typing using (bits)
open import Anamorph.IR.EvalI.Model using (modI-pos; pow2-pos)
open import Anamorph.Prim using (modI; pow2; leI; eqI)

-- ---------------------------------------------------------------------------
-- Literals

-- (a test that holds, as an equation)
T-true : ∀ b → T b → b ≡ true
T-true true _ = refl

-- (a test that fails cannot hold)
F-T : ∀ {A : Set} b → b ≡ false → T b → A
F-T true () _
F-T false _ ()

-- (a negative number is at most any natural one)
neg-le : ∀ n k → (ℤ.- (+ n) ℤ.≤ᵇ + k) ≡ true
neg-le zero    k = refl
neg-le (suc n) k = refl

-- The type litTy picks holds the number, by litTy's three tests.
litSel : ∀ j k → k < 2 ^ 64 → ∀ b1 b2 b3 →
         (k ℕ.<ᵇ 2 ^ j) ≡ b1 → (k ℕ.<ᵇ 2 ^ suc j) ≡ b2 → (k ℕ.<ᵇ 2 ^ 63) ≡ b3 →
         fits (HP.if b1 then Ty true (+ suc j) else (HP.if b2 then Ty false (+ suc j)
               else (HP.if b3 then Ty true (+ 64) else Ty false (+ 64)))) (+ k) ≡ true
litSel j k h true  b2    b3    e1 e2 e3 = trans (cong (_∧ (k ℕ.<ᵇ 2 ^ j)) (neg-le (2 ^ j) k)) e1
litSel j k h false true  b3    e1 e2 e3 = e2
litSel j k h false false true  e1 e2 e3 = trans (cong (_∧ (k ℕ.<ᵇ 2 ^ 63)) (neg-le (2 ^ 63) k)) e3
litSel j k h false false false e1 e2 e3 = T-true (k ℕ.<ᵇ 2 ^ 64) (<⇒<ᵇ h)

-- So: the literal litTy types holds k (int of suc j bits).
litFits : ∀ j k → k < 2 ^ 64 → fits (litTy (+ suc j) (+ k)) (+ k) ≡ true
litFits j k h = litSel j k h (k ℕ.<ᵇ 2 ^ j) (k ℕ.<ᵇ 2 ^ suc j) (k ℕ.<ᵇ 2 ^ 63) refl refl refl

-- And its number, read back at that type, is k: the literal means k.
litNumSel : ∀ j k → (h : k < 2 ^ 64) → ∀ b1 b2 b3 →
            (e1 : (k ℕ.<ᵇ 2 ^ j) ≡ b1) → (e2 : (k ℕ.<ᵇ 2 ^ suc j) ≡ b2) → (e3 : (k ℕ.<ᵇ 2 ^ 63) ≡ b3) →
            let t = HP.if b1 then Ty true (+ suc j) else (HP.if b2 then Ty false (+ suc j)
                    else (HP.if b3 then Ty true (+ 64) else Ty false (+ 64)))
            in num t (conv t (+ k)) ≡ + k
litNumSel j k h true  b2    b3    e1 e2 e3 = num-conv true  j  (+ k) (litSel j k h true  b2    b3    e1 e2 e3)
litNumSel j k h false true  b3    e1 e2 e3 = num-conv false j  (+ k) (litSel j k h false true  b3    e1 e2 e3)
litNumSel j k h false false true  e1 e2 e3 = num-conv true  63 (+ k) (litSel j k h false false true  e1 e2 e3)
litNumSel j k h false false false e1 e2 e3 = num-conv false 63 (+ k) (litSel j k h false false false e1 e2 e3)

litNum : ∀ j k → k < 2 ^ 64 → num (litTy (+ suc j) (+ k)) (conv (litTy (+ suc j) (+ k)) (+ k)) ≡ + k
litNum j k h = litNumSel j k h (k ℕ.<ᵇ 2 ^ j) (k ℕ.<ᵇ 2 ^ suc j) (k ℕ.<ᵇ 2 ^ 63) refl refl refl

-- ---------------------------------------------------------------------------
-- Constants

wBits-ok : ∀ w → wBits w ≡ + bits w
wBits-ok W1  = refl
wBits-ok W8  = refl
wBits-ok W16 = refl
wBits-ok W32 = refl
wBits-ok W64 = refl

bits-64 : ∀ w → bits w ℕ.≤ 64
bits-64 W1  = ≤ᵇ⇒≤ 1 64 tt
bits-64 W8  = ≤ᵇ⇒≤ 8 64 tt
bits-64 W16 = ≤ᵇ⇒≤ 16 64 tt
bits-64 W32 = ≤ᵇ⇒≤ 32 64 tt
bits-64 W64 = ≤ᵇ⇒≤ 64 64 tt

-- (a value of a width is below 2^64)
below64 : ∀ w n → n < 2 ^ bits w → n < 2 ^ 64
below64 w n h = <-≤-trans h (^-monoʳ-≤ 2 (bits-64 w))

-- A typed constant is reduced already: constP's modI keeps it.
modW : ∀ w n → n < 2 ^ bits w → modI (+ n) (pow2 (wBits w)) ≡ + n
modW w n h = trans (cong (λ b → modI (+ n) (pow2 b)) (wBits-ok w))
                   (trans (modI-pos (+ n) (2 ^ bits w) ⦃ pow2-pos (bits w) ⦄)
                          (cong +_ (m<n⇒m%n≡m ⦃ pow2-pos (bits w) ⦄ h)))

-- So the constant is printed as the literal of n, of litTy's type.
const-pe : ∀ ib w n → n < 2 ^ bits w → pe (constP ib w (+ n)) ≡ ELit (+ n) (litTy ib (+ n))
const-pe ib w n h = cong (λ z → ELit z (litTy ib z)) (modW w n h)

const-pt : ∀ ib w n → n < 2 ^ bits w → pt (constP ib w (+ n)) ≡ litTy ib (+ n)
const-pt ib w n h = cong (litTy ib) (modW w n h)

-- ---------------------------------------------------------------------------
-- Ranges

-- (a value of w bits fits the unsigned type of w bits)
ufits : ∀ w n → n < 2 ^ bits w → fits (Ty false (wBits w)) (+ n) ≡ true
ufits w n h = T-true (n ℕ.<ᵇ 2 ^ ℤ.∣ wBits w ∣) (<⇒<ᵇ (subst (λ b → n < 2 ^ b) (sym (cong ℤ.∣_∣ (wBits-ok w))) h))

-- (a false test, as the order it gives)
F-ge : ∀ x a → (x ℕ.<ᵇ a) ≡ false → a ℕ.≤ x
F-ge x a e = ≮⇒≥ (λ lt → F-T (x ℕ.<ᵇ a) e (<⇒<ᵇ lt))

-- (two negative numbers in the signed range)
negs : ∀ a d → 1 ℕ.≤ d → d ℕ.≤ a →
       ((ℤ.- (+ a)) ℤ.≤ᵇ (ℤ.- (+ d))) ∧ ((ℤ.- (+ d)) ℤ.<ᵇ (+ a)) ≡ true
negs (suc a) (suc d) _ le = cong (_∧ true) (T-true (d ℕ.≤ᵇ a) (≤⇒≤ᵇ (ℕ.s≤s⁻¹ le)))

-- (2^(u+1) - 2^u is 2^u)
dbl : ∀ y → 2 ℕ.* y ∸ y ≡ y
dbl y = trans (m+n∸m≡n y (y ℕ.+ 0)) (+-identityʳ y)

signedSel : ∀ u x → x < 2 ^ suc u → ∀ b → (x ℕ.<ᵇ 2 ^ u) ≡ b →
            fits (Ty true (+ suc u)) (if b then + x else + x ℤ.- + modulus (suc u)) ≡ true
signedSel u x h true  e = trans (cong (_∧ (x ℕ.<ᵇ 2 ^ u)) (neg-le (2 ^ u) x)) e
signedSel u x h false e =
  trans (cong (fits (Ty true (+ suc u))) (trans (m-n≡m⊖n x (2 ^ suc u)) (⊖-< h)))
        (negs (2 ^ u) (2 ^ suc u ∸ x) (m<n⇒0<n∸m h)
              (≤-trans (∸-monoʳ-≤ (2 ^ suc u) (F-ge x (2 ^ u) e)) (≤-reflexive (dbl (2 ^ u)))))

-- A signed number of a width is in the signed type's range.
signed-fits : ∀ u x → x < 2 ^ suc u → fits (Ty true (+ suc u)) (signed (suc u) x) ≡ true
signed-fits u x h = signedSel u x h (x ℕ.<ᵇ 2 ^ u) refl

-- (a negative number in a signed range, both ways)
negle : ∀ a k → suc k ℕ.≤ a → (ℤ.- (+ a) ℤ.≤ᵇ -[1+ k ]) ≡ true
negle (suc a) k h = T-true (k ℕ.≤ᵇ a) (≤⇒≤ᵇ (ℕ.s≤s⁻¹ h))

negle⁻ : ∀ a k → (ℤ.- (+ a) ℤ.≤ᵇ -[1+ k ]) ≡ true → suc k ℕ.≤ a
negle⁻ zero    k ()
negle⁻ (suc a) k h = ℕ.s≤s (le-T k a h)

-- A number that fits a type fits a wider int.
widen : ∀ j s m z → m < j → fits (Ty s (+ suc m)) z ≡ true → fits (Ty true (+ suc j)) z ≡ true
widen j false m (+ n)     lt h = trans (cong (_∧ (n ℕ.<ᵇ 2 ^ j)) (neg-le (2 ^ j) n))
                                       (T-true _ (<⇒<ᵇ (<-≤-trans (lt-T n (2 ^ suc m) h) (^-monoʳ-≤ 2 lt))))
widen j false m -[1+ k ]  lt ()
widen j true  m (+ n)     lt h = trans (cong (_∧ (n ℕ.<ᵇ 2 ^ j)) (neg-le (2 ^ j) n))
                                       (T-true _ (<⇒<ᵇ (<-≤-trans (lt-T n (2 ^ m) (∧-r h)) (^-monoʳ-≤ 2 (<⇒≤ lt)))))
widen j true  m -[1+ k ]  lt h = cong (_∧ true) (negle (2 ^ j) k (≤-trans (negle⁻ (2 ^ m) k (∧-l h)) (^-monoʳ-≤ 2 (<⇒≤ lt))))

promSel : ∀ j s m z → fits (Ty s (+ suc m)) z ≡ true → ∀ b → (m ℕ.<ᵇ j) ≡ b →
          fits (if b then Ty true (+ suc j) else Ty s (+ suc m)) z ≡ true
promSel j s m z h true  e = widen j s m z (lt-T m j e) h
promSel j s m z h false e = h

-- So promotion keeps a number that fits.
prom-fits : ∀ j s m z → fits (Ty s (+ suc m)) z ≡ true → fits (prom (suc j) (Ty s (+ suc m))) z ≡ true
prom-fits j s m z h = promSel j s m z h (m ℕ.<ᵇ j) refl

-- A type's number of a pattern fits the type.
num-fits : ∀ s m x → x < 2 ^ suc m → fits (Ty s (+ suc m)) (num (Ty s (+ suc m)) x) ≡ true
num-fits false m x h = T-true (x ℕ.<ᵇ 2 ^ suc m) (<⇒<ᵇ h)
num-fits true  m x h = signed-fits m x h

-- (the compiled if is the standard one)
hif : ∀ {A : Set} b (x y : A) → (HP.if b then x else y) ≡ (if b then x else y)
hif true  x y = refl
hif false x y = refl

-- The printer's promotion is C's.
promote-eq : ∀ j s m → promote (+ suc j) (Ty s (+ m)) ≡ prom (suc j) (Ty s (+ m))
promote-eq j s m = hif (m ℕ.<ᵇ suc j) (Ty true (+ suc j)) (Ty s (+ m))

promNumSel : ∀ j s m z → fits (Ty s (+ suc m)) z ≡ true → ∀ b → (m ℕ.<ᵇ j) ≡ b →
             num (if b then Ty true (+ suc j) else Ty s (+ suc m)) (conv (if b then Ty true (+ suc j) else Ty s (+ suc m)) z) ≡ z
promNumSel j s m z h true  e = num-conv true j z (widen j s m z (lt-T m j e) h)
promNumSel j s m z h false e = num-conv s m z h

-- A number that fits, converted to its promoted type and read back.
promNum : ∀ j s m z → fits (Ty s (+ suc m)) z ≡ true →
          num (prom (suc j) (Ty s (+ suc m))) (conv (prom (suc j) (Ty s (+ suc m))) z) ≡ z
promNum j s m z h = promNumSel j s m z h (m ℕ.<ᵇ j) refl

-- (a bound on a smaller power)
up : ∀ {u a b} → u < 2 ^ a → a ℕ.≤ b → u < 2 ^ b
up h le = <-≤-trans h (^-monoʳ-≤ 2 le)

-- (the compiled && is the standard ∧)
and-eq : ∀ s t → (s HP.&& t) ≡ (s ∧ t)
and-eq true  t = refl
and-eq false t = refl

-- The printer's usual arithmetic conversions are C's.
commonTy-eq : ∀ s w t v → commonTy (Ty s (+ w)) (Ty t (+ v)) ≡ common (Ty s (+ w)) (Ty t (+ v))
commonTy-eq s w t v =
  trans (hif (w ℕ.<ᵇ v) (Ty t (+ v)) (HP.if v ℕ.<ᵇ w then Ty s (+ w) else Ty (s HP.&& t) (+ w)))
        (cong (λ z → if w ℕ.<ᵇ v then Ty t (+ v) else z)
              (trans (hif (v ℕ.<ᵇ w) (Ty s (+ w)) (Ty (s HP.&& t) (+ w)))
                     (cong (λ b → if v ℕ.<ᵇ w then Ty s (+ w) else Ty b (+ w)) (and-eq s t))))

-- ---------------------------------------------------------------------------
-- Cutting: arithmetic modulo 2^W, cut to n ≤ W bits, is arithmetic modulo 2^n

cutL : ∀ (op : ℤ → ℤ → ℤ) → (∀ n a b → mod2 n (op (+ mod2 n a) b) ≡ mod2 n (op a b)) →
       ∀ {n W} → n ℕ.≤ W → ∀ a b → mod2 n (op (+ mod2 W a) b) ≡ mod2 n (op a b)
cutL op L {n} {W} le a b =
  trans (sym (L n (+ mod2 W a) b)) (trans (cong (λ z → mod2 n (op (+ z) b)) (mod2-mod2ℤ le a)) (L n a b))

cutR : ∀ (op : ℤ → ℤ → ℤ) → (∀ n a b → mod2 n (op a (+ mod2 n b)) ≡ mod2 n (op a b)) →
       ∀ {n W} → n ℕ.≤ W → ∀ a b → mod2 n (op a (+ mod2 W b)) ≡ mod2 n (op a b)
cutR op R {n} {W} le a b =
  trans (sym (R n a (+ mod2 W b))) (trans (cong (λ z → mod2 n (op a (+ z))) (mod2-mod2ℤ le b)) (R n a b))

-- (both operands, then the result)
cut2 : ∀ (op : ℤ → ℤ → ℤ) → (∀ n a b → mod2 n (op (+ mod2 n a) b) ≡ mod2 n (op a b)) →
       (∀ n a b → mod2 n (op a (+ mod2 n b)) ≡ mod2 n (op a b)) →
       ∀ {n W} → n ℕ.≤ W → ∀ a b →
       mod2 n (+ mod2 W (op (+ mod2 W a) (+ mod2 W b))) ≡ mod2 n (op (+ mod2 n a) (+ mod2 n b))
cut2 op L R {n} {W} le a b =
  trans (mod2-mod2ℤ le (op (+ mod2 W a) (+ mod2 W b)))
        (trans (cutL op L le a (+ mod2 W b))
               (trans (cutR op R le a b) (sym (trans (L n a (+ mod2 n b)) (R n a b)))))

-- (the low n bits of a pattern of W bits)
sl0 : ∀ {n W} → n ℕ.≤ W → ∀ z → slice 0 n (mod2 W z) ≡ mod2 n z
sl0 {n} {W} le z = trans (cong (λ v → mod2 n (+ v)) (shift-0 (mod2 W z))) (mod2-mod2ℤ le z)

-- A bitwise operator, cut to n ≤ W bits (from its slice law at offset 0).
bitCut : ∀ (bop : ℕ → ℕ → ℕ) →
         (∀ o w W x y → o ℕ.+ w ℕ.≤ W → slice o w (mod2 W (+ bop x y)) ≡ mod2 w (+ bop (slice o w x) (slice o w y))) →
         ∀ {n W} → n ℕ.≤ W → ∀ za zb →
         mod2 n (+ bop (mod2 W za) (mod2 W zb)) ≡ mod2 n (+ bop (mod2 n za) (mod2 n zb))
bitCut bop S {n} {W} le za zb =
  trans (sym (mod2-mod2ℤ le (+ bop (mod2 W za) (mod2 W zb))))
  (trans (sym (cong (λ v → mod2 n (+ v)) (shift-0 (mod2 W (+ bop (mod2 W za) (mod2 W zb))))))
  (trans (S 0 n W (mod2 W za) (mod2 W zb) le)
         (cong₂ (λ u w → mod2 n (+ bop u w)) (sl0 le za) (sl0 le zb))))

-- ---------------------------------------------------------------------------
-- Non-negative numbers in the usual arithmetic conversions

-- (a non-negative number that fits a type is below 2^its bits)
nn-< : ∀ s m x → fits (Ty s (+ suc m)) (+ x) ≡ true → x < 2 ^ suc m
nn-< false m x h = lt-T x (2 ^ suc m) h
nn-< true  m x h = up (lt-T x (2 ^ m) (∧-r h)) (n≤1+n m)

-- (and fits any type of a bit more)
nn-fits : ∀ t k x → x < 2 ^ k → fits (Ty t (+ suc k)) (+ x) ≡ true
nn-fits false k x h = T-true (x ℕ.<ᵇ 2 ^ suc k) (<⇒<ᵇ (up h (n≤1+n k)))
nn-fits true  k x h = trans (cong (_∧ (x ℕ.<ᵇ 2 ^ k)) (neg-le (2 ^ k) x)) (T-true (x ℕ.<ᵇ 2 ^ k) (<⇒<ᵇ h))

-- (the same width, the signedness of both: unsigned if either is)
nn-and : ∀ s t m x → fits (Ty s (+ suc m)) (+ x) ≡ true → fits (Ty (s ∧ t) (+ suc m)) (+ x) ≡ true
nn-and false t    m x h = h
nn-and true  true m x h = h
nn-and true false m x h = nn-fits false m x (lt-T x (2 ^ m) (∧-r h))

commonSel : ∀ s t m k x → fits (Ty s (+ suc m)) (+ x) ≡ true → ∀ b1 b2 →
            (m ℕ.<ᵇ k) ≡ b1 → (k ℕ.<ᵇ m) ≡ b2 →
            fits (if b1 then Ty t (+ suc k) else (if b2 then Ty s (+ suc m) else Ty (s ∧ t) (+ suc m))) (+ x) ≡ true
commonSel s t m k x h true  b2    e1 e2 = nn-fits t k x (up (nn-< s m x h) (lt-T m k e1))
commonSel s t m k x h false true  e1 e2 = h
commonSel s t m k x h false false e1 e2 = nn-and s t m x h

-- A non-negative number that fits the left operand's type fits the common type.
common-fitsL : ∀ s t m k x → fits (Ty s (+ suc m)) (+ x) ≡ true →
               fits (common (Ty s (+ suc m)) (Ty t (+ suc k))) (+ x) ≡ true
common-fitsL s t m k x h = commonSel s t m k x h (m ℕ.<ᵇ k) (k ℕ.<ᵇ m) refl refl

-- (neither below the other: the same)
same : ∀ m k → (m ℕ.<ᵇ k) ≡ false → (k ℕ.<ᵇ m) ≡ false → m ≡ k
same m k e1 e2 = ≤-antisym (F-ge k m e2) (F-ge m k e1)

-- (the signedness of both, from the right operand's)
nn-andR : ∀ s t k x → fits (Ty t (+ suc k)) (+ x) ≡ true → fits (Ty (s ∧ t) (+ suc k)) (+ x) ≡ true
nn-andR false t k x h = T-true (x ℕ.<ᵇ 2 ^ suc k) (<⇒<ᵇ (nn-< t k x h))
nn-andR true  t k x h = h

commonSelR : ∀ s t m k x → fits (Ty t (+ suc k)) (+ x) ≡ true → ∀ b1 b2 →
             (m ℕ.<ᵇ k) ≡ b1 → (k ℕ.<ᵇ m) ≡ b2 →
             fits (if b1 then Ty t (+ suc k) else (if b2 then Ty s (+ suc m) else Ty (s ∧ t) (+ suc m))) (+ x) ≡ true
commonSelR s t m k x h true  b2    e1 e2 = h
commonSelR s t m k x h false true  e1 e2 = nn-fits s m x (up (nn-< t k x h) (lt-T k m e2))
commonSelR s t m k x h false false e1 e2 =
  subst (λ q → fits (Ty (s ∧ t) (+ suc q)) (+ x) ≡ true) (sym (same m k e1 e2)) (nn-andR s t k x h)

common-fitsR : ∀ s t m k x → fits (Ty t (+ suc k)) (+ x) ≡ true →
               fits (common (Ty s (+ suc m)) (Ty t (+ suc k))) (+ x) ≡ true
common-fitsR s t m k x h = commonSelR s t m k x h (m ℕ.<ᵇ k) (k ℕ.<ᵇ m) refl refl

-- ---------------------------------------------------------------------------
-- Shapes: every type printed has a positive width

Shape : CTy → Set
Shape t = Σ Bool (λ s → Σ ℕ (λ m → t ≡ Ty s (+ suc m)))

promSh : ∀ j s m → ∀ b → Shape (if b then Ty true (+ suc j) else Ty s (+ suc m))
promSh j s m true  = true , j , refl
promSh j s m false = s , m , refl

-- (a promoted type of a positive width)
promote-sh : ∀ j s m → Shape (promote (+ suc j) (Ty s (+ suc m)))
promote-sh j s m = subst Shape (sym (promote-eq j s (suc m))) (promSh j s m (m ℕ.<ᵇ j))

litSh : ∀ j b1 b2 b3 → Shape (HP.if b1 then Ty true (+ suc j) else (HP.if b2 then Ty false (+ suc j)
                              else (HP.if b3 then Ty true (+ 64) else Ty false (+ 64))))
litSh j true  b2    b3    = true , j , refl
litSh j false true  b3    = false , j , refl
litSh j false false true  = true , 63 , refl
litSh j false false false = false , 63 , refl

lit-sh : ∀ j k → Shape (litTy (+ suc j) (+ k))
lit-sh j k = litSh j (k ℕ.<ᵇ 2 ^ j) (k ℕ.<ᵇ 2 ^ suc j) (k ℕ.<ᵇ 2 ^ 63)

-- (1 is below 2^(k+1))
one< : ∀ k → 1 < 2 ^ suc k
one< k = up {1} {1} {suc k} (ℕ.s≤s (ℕ.s≤s ℕ.z≤n)) (ℕ.s≤s ℕ.z≤n)

-- (a type's number of a pattern, converted back, is the pattern)
conv-num : ∀ s m x → x < 2 ^ suc m → conv (Ty s (+ suc m)) (num (Ty s (+ suc m)) x) ≡ x
conv-num false m x h = mod2-id (suc m) h
conv-num true  m x h = trans (mod2-signed {suc m} {suc m} ≤-refl x) (mod2-id (suc m) h)

-- (0 or 1 is itself in a type of two bits or more)
num-small : ∀ s c x → x < 2 → 1 ℕ.≤ c → num (Ty s (+ suc c)) x ≡ + x
num-small false c x h c1 = refl
num-small true  c x h c1 = signed-small (suc c) x (up h c1)

-- The common type of a type and int (suc j bits): a type of at least int's bits.
CommonInt : ℕ → CTy → Set
CommonInt j A = Σ Bool (λ c → Σ ℕ (λ k → (common A (Ty true (+ suc j)) ≡ Ty c (+ suc k)) ⊗ (j ℕ.≤ k)))

commonIntSel : ∀ j s m → ∀ b1 b2 → (m ℕ.<ᵇ j) ≡ b1 → (j ℕ.<ᵇ m) ≡ b2 →
               Σ Bool (λ c → Σ ℕ (λ k → ((if b1 then Ty true (+ suc j) else (if b2 then Ty s (+ suc m) else Ty (s ∧ true) (+ suc m)))
                                          ≡ Ty c (+ suc k)) ⊗ (j ℕ.≤ k)))
commonIntSel j s m true  b2    e1 e2 = true , j , refl , ≤-refl
commonIntSel j s m false true  e1 e2 = s , m , refl , <⇒≤ (lt-T j m e2)
commonIntSel j s m false false e1 e2 = s ∧ true , m , refl , ≤-reflexive (sym (same m j e1 e2))

common-int : ∀ j A → Shape A → CommonInt j A
common-int j .(Ty s (+ suc m)) (s , m , refl) = commonIntSel j s m (m ℕ.<ᵇ j) (j ℕ.<ᵇ m) refl refl

-- (on shaped types)
fitsSh : ∀ U → Shape U → ∀ x → x < 2 ^ ℤ.∣ tbits U ∣ → fits U (num U x) ≡ true
fitsSh .(Ty s (+ suc m)) (s , m , refl) x h = num-fits s m x h

num-conv-sh : ∀ U → Shape U → ∀ z → fits U z ≡ true → num U (conv U z) ≡ z
num-conv-sh .(Ty s (+ suc m)) (s , m , refl) z h = num-conv s m z h

commonShSel : ∀ s t m k → ∀ b1 b2 →
              Shape (if b1 then Ty t (+ suc k) else (if b2 then Ty s (+ suc m) else Ty (s ∧ t) (+ suc m)))
commonShSel s t m k true  b2    = t , k , refl
commonShSel s t m k false true  = s , m , refl
commonShSel s t m k false false = s ∧ t , m , refl

common-sh : ∀ A B → Shape A → Shape B → Shape (common A B)
common-sh .(Ty s (+ suc m)) .(Ty t (+ suc k)) (s , m , refl) (t , k , refl) = commonShSel s t m k (m ℕ.<ᵇ k) (k ℕ.<ᵇ m)

-- An operand whose number is +v keeps it in the common type.
opvalL : ∀ A B → Shape A → Shape B → ∀ x v → num A x ≡ + v → x < 2 ^ ℤ.∣ tbits A ∣ →
         num (common A B) (cast (common A B) A x) ≡ + v
opvalL .(Ty s (+ suc m)) .(Ty t (+ suc k)) (s , m , refl) (t , k , refl) x v e h =
  trans (cong (λ z → num (common (Ty s (+ suc m)) (Ty t (+ suc k))) (conv (common (Ty s (+ suc m)) (Ty t (+ suc k))) z)) e)
        (num-conv-sh (common (Ty s (+ suc m)) (Ty t (+ suc k))) (common-sh _ _ (s , m , refl) (t , k , refl)) (+ v)
                     (common-fitsL s t m k v (subst (λ z → fits (Ty s (+ suc m)) z ≡ true) e (num-fits s m x h))))

opvalR : ∀ A B → Shape A → Shape B → ∀ y v → num B y ≡ + v → y < 2 ^ ℤ.∣ tbits B ∣ →
         num (common A B) (cast (common A B) B y) ≡ + v
opvalR .(Ty s (+ suc m)) .(Ty t (+ suc k)) (s , m , refl) (t , k , refl) y v e h =
  trans (cong (λ z → num (common (Ty s (+ suc m)) (Ty t (+ suc k))) (conv (common (Ty s (+ suc m)) (Ty t (+ suc k))) z)) e)
        (num-conv-sh (common (Ty s (+ suc m)) (Ty t (+ suc k))) (common-sh _ _ (s , m , refl) (t , k , refl)) (+ v)
                     (common-fitsR s t m k v (subst (λ z → fits (Ty t (+ suc k)) z ≡ true) e (num-fits t k y h))))

-- (no number is below itself)
ltb-irr : ∀ m → (m ℕ.<ᵇ m) ≡ false
ltb-irr zero    = refl
ltb-irr (suc m) = ltb-irr m

and-self : ∀ s → (s ∧ s) ≡ s
and-self true  = refl
and-self false = refl

-- (a type's common type with itself is itself)
commonSame : ∀ U → Shape U → common U U ≡ U
commonSame .(Ty s (+ suc m)) (s , m , refl) =
  trans (cong (λ b → if b then Ty s (+ suc m) else (if b then Ty s (+ suc m) else Ty (s ∧ s) (+ suc m))) (ltb-irr m))
        (cong (λ t → Ty t (+ suc m)) (and-self s))

-- ---------------------------------------------------------------------------
-- What a printed expression means (int of suc j bits, the variables ρ)

-- (the bound a printed expression's number is within: not negative and
-- below 2^w, or a signed number of w bits)
Bound : Bool → ℤ → ℤ → Set
Bound b w z = fits (Ty b w) z ≡ true

module Meaning (j : ℕ) (ρ : CEnv) where
  module CS = Sem (suc j) ρ

  -- p prints a value v of n bits: its type is C's, it is defined, its
  -- number is v modulo 2^n, within its bound.
  record Ok (n v : ℕ) (p : P) : Set where
    constructor ok
    field
      okTy  : CS.tyOf (pe p) ≡ pt p
      okX   : ℕ
      okEv  : CS.eval (pe p) ≡ just okX
      okLow : mod2 n (num (pt p) okX) ≡ v
      okBnd : Bound (pneg p) (pw p) (num (pt p) okX)
      okSh  : Shape (pt p)
      okPos : Σ ℕ (λ k → pw p ≡ + k)
      okXlt : okX < 2 ^ ℤ.∣ tbits (pt p) ∣

  -- A literal of a value of w bits.
  lit-ok : ∀ w n → (h : n < 2 ^ bits w) →
           Ok (bits w) n (MkP (ELit (+ n) (litTy (+ suc j) (+ n))) (litTy (+ suc j) (+ n)) false (wBits w))
  lit-ok w n h = ok refl (conv (litTy (+ suc j) (+ n)) (+ n)) refl
                    (trans (cong (mod2 (bits w)) (litNum j n (below64 w n h))) (mod2-id (bits w) h))
                    (trans (cong (fits (Ty false (wBits w))) (litNum j n (below64 w n h))) (ufits w n h))
                    (lit-sh j n) (bits w , wBits-ok w) (mod2-< ℤ.∣ tbits (litTy (+ suc j) (+ n)) ∣ (+ n))

  -- So a typed constant (the IR's value of Const w (+ n) is n).
  const-ok : ∀ w n → (h : n < 2 ^ bits w) → Ok (bits w) n (constP (+ suc j) w (+ n))
  const-ok w n h = subst (λ z → Ok (bits w) n (MkP (ELit z (litTy (+ suc j) z)) (litTy (+ suc j) z) false (wBits w)))
                         (sym (modW w n h)) (lit-ok w n h)

  -- (the variable's pattern at its width is u)
  xeq : ∀ nm m u → var ρ nm ≡ u → u < 2 ^ suc m → mod2 (suc m) (+ var ρ nm) ≡ u
  xeq nm m u e h = trans (cong (λ v → mod2 (suc m) (+ v)) e) (mod2-id (suc m) h)

  -- A variable of a type of suc m bits holding u: read, promoted, it is
  -- the type's number of u.
  var-num : ∀ nm s m u → var ρ nm ≡ u → u < 2 ^ suc m →
            num (prom (suc j) (Ty s (+ suc m))) (cast (prom (suc j) (Ty s (+ suc m))) (Ty s (+ suc m)) (mod2 (suc m) (+ var ρ nm)))
            ≡ num (Ty s (+ suc m)) u
  var-num nm s m u e h =
    trans (promNum j s m (num (Ty s (+ suc m)) (mod2 (suc m) (+ var ρ nm)))
                   (num-fits s m (mod2 (suc m) (+ var ρ nm)) (subst (_< 2 ^ suc m) (sym (xeq nm m u e h)) h)))
          (cong (num (Ty s (+ suc m))) (xeq nm m u e h))

  -- So a variable printed with a value fact and a bound.
  okVar : ∀ nm s m u n u2 neg w2 → var ρ nm ≡ u → u < 2 ^ suc m →
          mod2 n (num (Ty s (+ suc m)) u) ≡ u2 → Bound neg (+ w2) (num (Ty s (+ suc m)) u) →
          Ok n u2 (MkP (EVar nm (Ty s (+ suc m))) (promote (+ suc j) (Ty s (+ suc m))) neg (+ w2))
  okVar nm s m u n u2 neg w2 e h low bnd =
    ok (sym (promote-eq j s (suc m))) (cast (prom (suc j) (Ty s (+ suc m))) (Ty s (+ suc m)) (mod2 (suc m) (+ var ρ nm))) refl
       (trans (cong (λ T → mod2 n (num T (cast (prom (suc j) (Ty s (+ suc m))) (Ty s (+ suc m)) (mod2 (suc m) (+ var ρ nm))))) (promote-eq j s (suc m)))
              (trans (cong (mod2 n) (var-num nm s m u e h)) low))
       (trans (cong (λ T → fits (Ty neg (+ w2)) (num T (cast (prom (suc j) (Ty s (+ suc m))) (Ty s (+ suc m)) (mod2 (suc m) (+ var ρ nm))))) (promote-eq j s (suc m)))
              (trans (cong (fits (Ty neg (+ w2))) (var-num nm s m u e h)) bnd))
       (promote-sh j s m) (w2 , refl)
       (subst (λ U → cast (prom (suc j) (Ty s (+ suc m))) (Ty s (+ suc m)) (mod2 (suc m) (+ var ρ nm)) < 2 ^ ℤ.∣ tbits U ∣)
              (sym (promote-eq j s (suc m)))
              (mod2-< ℤ.∣ tbits (prom (suc j) (Ty s (+ suc m))) ∣ (num (Ty s (+ suc m)) (mod2 (suc m) (+ var ρ nm)))))

  -- (literal orders)
  le : ∀ a b → T (a ℕ.≤ᵇ b) → a ℕ.≤ b
  le a b t = ≤ᵇ⇒≤ a b t

  -- A register, its variable holding its value u: by its sign and width.
  regB : ∀ b w nm u → var ρ nm ≡ u → u < 2 ^ bits w →
         Ok (bits w) u (regP (MkPCfg (+ suc j) (λ _ → b)) (MkReg nm w))
  regB true  W1  nm u e h = okVar nm true 7 u 1 u false 1 e (up h (le 1 8 tt))
                              (trans (cong (mod2 1) (signed-small 8 u (up h (le 1 7 tt)))) (mod2-id 1 h))
                              (trans (cong (fits (Ty false (+ 1))) (signed-small 8 u (up h (le 1 7 tt)))) (ufits W1 u h))
  regB true  W8  nm u e h = okVar nm true 7  u 8  u true 8  e h (trans (mod2-signed {8} {8} ≤-refl u) (mod2-id 8 h))  (signed-fits 7 u h)
  regB true  W16 nm u e h = okVar nm true 15 u 16 u true 16 e h (trans (mod2-signed {16} {16} ≤-refl u) (mod2-id 16 h)) (signed-fits 15 u h)
  regB true  W32 nm u e h = okVar nm true 31 u 32 u true 32 e h (trans (mod2-signed {32} {32} ≤-refl u) (mod2-id 32 h)) (signed-fits 31 u h)
  regB true  W64 nm u e h = okVar nm true 63 u 64 u true 64 e h (trans (mod2-signed {64} {64} ≤-refl u) (mod2-id 64 h)) (signed-fits 63 u h)
  regB false W1  nm u e h = okVar nm false 7  u 1  u false 1  e (up h (le 1 8 tt)) (mod2-id 1 h)  (ufits W1 u h)
  regB false W8  nm u e h = okVar nm false 7  u 8  u false 8  e h (mod2-id 8 h)  (ufits W8 u h)
  regB false W16 nm u e h = okVar nm false 15 u 16 u false 16 e h (mod2-id 16 h) (ufits W16 u h)
  regB false W32 nm u e h = okVar nm false 31 u 32 u false 32 e h (mod2-id 32 h) (ufits W32 u h)
  regB false W64 nm u e h = okVar nm false 63 u 64 u false 64 e h (mod2-id 64 h) (ufits W64 u h)

  -- So any register whose variable holds its value (int of suc j bits).
  reg-ok : ∀ sg nm w u → var ρ nm ≡ u → u < 2 ^ bits w →
           Ok (bits w) u (regP (MkPCfg (+ suc j) sg) (MkReg nm w))
  reg-ok sg nm w u e h = regB (sg nm) w nm u e h

  -- (the value p prints is below 2^n)
  ok-< : ∀ {n v p} → Ok n v p → v < 2 ^ n
  ok-< {n} {v} {p} o = subst (_< 2 ^ n) (Ok.okLow o) (mod2-< n (num (pt p) (Ok.okX o)))

  -- (the unsigned type of suc m bits)
  tU : ℕ → CTy
  tU m = Ty false (+ suc m)

  -- (converting p's value to it gives the value)
  inner : ∀ m v p (o : Ok (suc m) v p) → cast (tU m) (CS.tyOf (pe p)) (Ok.okX o) ≡ v
  inner m v p o = trans (cong (λ T → conv (tU m) (num T (Ok.okX o))) (Ok.okTy o)) (Ok.okLow o)

  castX : ∀ m p {v} → Ok (suc m) v p → ℕ
  castX m p o = cast (prom (suc j) (tU m)) (tU m) (cast (tU m) (CS.tyOf (pe p)) (Ok.okX o))

  numX : ∀ m v p (o : Ok (suc m) v p) → num (promote (+ suc j) (tU m)) (castX m p o) ≡ + v
  numX m v p o =
    trans (cong (λ T → num T (castX m p o)) (promote-eq j false (suc m)))
          (trans (cong (λ y → num (prom (suc j) (tU m)) (conv (prom (suc j) (tU m)) (+ y))) (inner m v p o))
                 (promNum j false m (+ v) (T-true (v ℕ.<ᵇ 2 ^ suc m) (<⇒<ᵇ (ok-< o)))))

  -- Converted to the unsigned type of its width (suc m bits): the value
  -- itself, not negative and below 2^(suc m).
  castU-ok : ∀ m v p → Ok (suc m) v p →
             Ok (suc m) v (MkP (ECast (tU m) (pe p)) (promote (+ suc j) (tU m)) false (+ suc m))
  castU-ok m v p o =
    ok (sym (promote-eq j false (suc m))) (castX m p o)
       (cong (λ q → q >>= λ x → just (cast (prom (suc j) (tU m)) (tU m) (cast (tU m) (CS.tyOf (pe p)) x))) (Ok.okEv o))
       (trans (cong (mod2 (suc m)) (numX m v p o)) (mod2-id (suc m) (ok-< o)))
       (trans (cong (fits (Ty false (+ suc m))) (numX m v p o)) (T-true (v ℕ.<ᵇ 2 ^ suc m) (<⇒<ᵇ (ok-< o))))
       (promote-sh j false m) (suc m , refl)
       (subst (λ U → castX m p o < 2 ^ ℤ.∣ tbits U ∣) (sym (promote-eq j false (suc m)))
              (mod2-< ℤ.∣ tbits (prom (suc j) (tU m)) ∣ (num (tU m) (cast (tU m) (CS.tyOf (pe p)) (Ok.okX o)))))

  -- (an unsigned bound, as the number it gives)
  ubound : ∀ w z → fits (Ty false w) z ≡ true → Σ ℕ (λ k → (z ≡ + k) ⊗ (k < 2 ^ ℤ.∣ w ∣))
  ubound w (+ k)     h = k , refl , lt-T k (2 ^ ℤ.∣ w ∣) h
  ubound w -[1+ k ]  ()

  -- (a bound of fewer bits)
  widenU : ∀ {a n} z → a ℕ.≤ n → Σ ℕ (λ k → (z ≡ + k) ⊗ (k < 2 ^ a)) → Σ ℕ (λ k → (z ≡ + k) ⊗ (k < 2 ^ n))
  widenU z le (k , e , lt) = k , e , up lt le

  -- (that number, below 2^n, is the value)
  uval : ∀ n v z → mod2 n z ≡ v → Σ ℕ (λ k → (z ≡ + k) ⊗ (k < 2 ^ n)) → z ≡ + v
  uval n v z low (k , refl , lt) = cong +_ (trans (sym (mod2-id n lt)) low)

  -- Where p's bound is unsigned and within n bits, its number is its value.
  exact-keep : ∀ {n v p} (o : Ok n v p) → pneg p ≡ false → ℤ.∣ pw p ∣ ℕ.≤ n → num (pt p) (Ok.okX o) ≡ + v
  exact-keep {n} {v} {p} o e lw =
    uval n v (num (pt p) (Ok.okX o)) (Ok.okLow o)
         (widenU (num (pt p) (Ok.okX o)) lw
                 (ubound (pw p) (num (pt p) (Ok.okX o)) (subst (λ b → Bound b (pw p) (num (pt p) (Ok.okX o))) e (Ok.okBnd o))))

  -- An operator computed in the unsigned type T of W bits (not promoted,
  -- its own common type), its result g of the two converted numbers.
  module ModG (cop : COp) (W : ℕ)
              (pT : prom (suc j) (Ty false (+ W)) ≡ Ty false (+ W))
              (cT : common (Ty false (+ W)) (Ty false (+ W)) ≡ Ty false (+ W))
              (eb : ∀ A B → CS.evalBin cop A B ≡ CS.both cop A B)
              (tb : CS.tyBin cop (Ty false (+ W)) (Ty false (+ W)) ≡ Ty false (+ W))
              (g : ℤ → ℤ → ℕ)
              (ar : ∀ x y → CS.arith cop (Ty false (+ W)) x y ≡ just (g x y))
              (wS : Shape (Ty false (+ W))) where

    TW : CTy
    TW = Ty false (+ W)

    yOf : ∀ p {n v} → Ok n v p → ℕ
    yOf p o = cast TW (CS.tyOf (pe p)) (Ok.okX o)

    F : CTy → ℕ → ℕ → Maybe ℕ
    F U ya yb = CS.arith cop (common U U) (num (common U U) (cast (common U U) U (cast U TW ya)))
                                          (num (common U U) (cast (common U U) U (cast U TW yb)))

    H : CTy → ℕ → ℕ → Maybe ℕ
    H C ya yb = CS.arith cop C (num C (cast C TW (cast TW TW ya))) (num C (cast C TW (cast TW TW yb)))

    X : ℕ → ℕ → ℕ
    X ya yb = g (num TW (cast TW TW (cast TW TW ya))) (num TW (cast TW TW (cast TW TW yb)))

    ev : ∀ {n va vb} a b (oa : Ok n va a) (ob : Ok n vb b) →
         CS.eval (EBin cop (ECast TW (pe a)) (ECast TW (pe b))) ≡ just (X (yOf a oa) (yOf b ob))
    ev a b oa ob =
      trans (eb (ECast TW (pe a)) (ECast TW (pe b)))
      (trans (cong₂ (λ ma mb → (ma >>= λ x → just (cast (prom (suc j) TW) TW (cast TW (CS.tyOf (pe a)) x))) >>= λ x2 →
                               (mb >>= λ y → just (cast (prom (suc j) TW) TW (cast TW (CS.tyOf (pe b)) y))) >>= λ y2 →
                               CS.arith cop (common (prom (suc j) TW) (prom (suc j) TW))
                                 (num (common (prom (suc j) TW) (prom (suc j) TW)) (cast (common (prom (suc j) TW) (prom (suc j) TW)) (prom (suc j) TW) x2))
                                 (num (common (prom (suc j) TW) (prom (suc j) TW)) (cast (common (prom (suc j) TW) (prom (suc j) TW)) (prom (suc j) TW) y2)))
                    (Ok.okEv oa) (Ok.okEv ob))
      (trans (cong (λ U → F U (yOf a oa) (yOf b ob)) pT)
      (trans (cong (λ C → H C (yOf a oa) (yOf b ob)) cT)
             (ar _ _))))

    -- (the operand's number, before the conversions, and its value)
    zOf : ∀ p {n v} → Ok n v p → ℤ
    zOf p o = num (CS.tyOf (pe p)) (Ok.okX o)

    zLow : ∀ p {n v} (o : Ok n v p) → mod2 n (zOf p o) ≡ v
    zLow p {n} o = trans (cong (λ U → mod2 n (num U (Ok.okX o))) (Ok.okTy o)) (Ok.okLow o)

    -- (the conversions to T twice are once)
    collapse : ∀ z → mod2 W (+ mod2 W (+ mod2 W z)) ≡ mod2 W z
    collapse z = trans (mod2-mod2 W (+ mod2 W z)) (mod2-mod2 W z)

    -- (+, -, *: g converts op's result)
    ok-op : ∀ (op : ℤ → ℤ → ℤ)
              (L : ∀ n a b → mod2 n (op (+ mod2 n a) b) ≡ mod2 n (op a b))
              (R : ∀ n a b → mod2 n (op a (+ mod2 n b)) ≡ mod2 n (op a b)) →
            (∀ x y → g x y ≡ conv TW (op x y)) →
            ∀ n va vb a b → n ℕ.≤ W → (oa : Ok n va a) (ob : Ok n vb b) →
            Ok n (mod2 n (op (+ va) (+ vb))) (MkP (EBin cop (ECast TW (pe a)) (ECast TW (pe b))) TW false (+ W))
    ok-op op L R gq n va vb a b le oa ob =
      ok (trans (cong (λ U → CS.tyBin cop U U) pT) tb) (X (yOf a oa) (yOf b ob)) (ev a b oa ob)
         (trans (cong (λ z → mod2 n (+ z)) (gq _ _))
         (trans (cong₂ (λ u w → mod2 n (+ mod2 W (op (+ u) (+ w)))) (collapse (zOf a oa)) (collapse (zOf b ob)))
         (trans (cut2 op L R le (zOf a oa) (zOf b ob))
                (cong₂ (λ u w → mod2 n (op (+ u) (+ w))) (zLow a oa) (zLow b ob)))))
         (subst (λ z → fits (Ty false (+ W)) (+ z) ≡ true) (sym (gq _ _))
                (T-true (mod2 W (op (num TW (cast TW TW (cast TW TW (yOf a oa)))) (num TW (cast TW TW (cast TW TW (yOf b ob))))) ℕ.<ᵇ 2 ^ W)
                        (<⇒<ᵇ (mod2-< W (op (num TW (cast TW TW (cast TW TW (yOf a oa)))) (num TW (cast TW TW (cast TW TW (yOf b ob)))))))))
         wS (W , refl)
         (subst (_< 2 ^ W) (sym (gq _ _)) (mod2-< W (op (num TW (cast TW TW (cast TW TW (yOf a oa)))) (num TW (cast TW TW (cast TW TW (yOf b ob)))))))

    -- (four conversions are one)
    collapse4 : ∀ z → mod2 W (+ mod2 W (+ mod2 W (+ mod2 W z))) ≡ mod2 W z
    collapse4 z = trans (mod2-mod2 W (+ mod2 W (+ mod2 W z))) (collapse z)

    -- (&, |, ^: g the operator of the converted patterns)
    ok-bit : ∀ (bop : ℕ → ℕ → ℕ)
               (S : ∀ o w W x y → o ℕ.+ w ℕ.≤ W → slice o w (mod2 W (+ bop x y)) ≡ mod2 w (+ bop (slice o w x) (slice o w y)))
               (Bd : ∀ x y → x < 2 ^ W → y < 2 ^ W → bop x y < 2 ^ W) →
             (∀ x y → g x y ≡ bop (conv TW x) (conv TW y)) →
             ∀ n va vb a b → n ℕ.≤ W → (oa : Ok n va a) (ob : Ok n vb b) →
             Ok n (mod2 n (+ bop va vb)) (MkP (EBin cop (ECast TW (pe a)) (ECast TW (pe b))) TW false (+ W))
    ok-bit bop S Bd gq n va vb a b le oa ob =
      ok (trans (cong (λ U → CS.tyBin cop U U) pT) tb) (X (yOf a oa) (yOf b ob)) (ev a b oa ob)
         (trans (cong (λ z → mod2 n (+ z)) (gq _ _))
         (trans (cong₂ (λ u w → mod2 n (+ bop u w)) (collapse4 (zOf a oa)) (collapse4 (zOf b ob)))
         (trans (bitCut bop S le (zOf a oa) (zOf b ob))
                (cong₂ (λ u w → mod2 n (+ bop u w)) (zLow a oa) (zLow b ob)))))
         (subst (λ z → fits (Ty false (+ W)) (+ z) ≡ true) (sym (gq _ _))
                (T-true _ (<⇒<ᵇ (Bd _ _ (mod2-< W (+ cast TW TW (cast TW TW (yOf a oa)))) (mod2-< W (+ cast TW TW (cast TW TW (yOf b ob))))))))
         wS (W , refl)
         (subst (_< 2 ^ W) (sym (gq _ _)) (Bd _ _ (mod2-< W (+ cast TW TW (cast TW TW (yOf a oa)))) (mod2-< W (+ cast TW TW (cast TW TW (yOf b ob))))))

  -- ---------------------------------------------------------------------------
  -- One bit: the value & 1 (int of two bits or more)

  INT : CTy
  INT = Ty true (+ suc j)

  -- (& 1 in a type C of suc k bits: the low bit of the left operand)
  and1-gen : 1 ℕ.≤ j → ∀ c k U xa →
             andN (conv (Ty c (+ suc k)) (num (Ty c (+ suc k)) (cast (Ty c (+ suc k)) U xa)))
                  (conv (Ty c (+ suc k)) (num (Ty c (+ suc k)) (cast (Ty c (+ suc k)) INT (conv INT (+ 1)))))
             ≡ mod2 1 (num U xa)
  and1-gen j1 c k U xa =
    trans (cong₂ andN (conv-num c k (mod2 (suc k) (num U xa)) (mod2-< (suc k) (num U xa)))
                      (trans (conv-num c k (cast (Ty c (+ suc k)) INT (conv INT (+ 1))) (mod2-< (suc k) (num INT (conv INT (+ 1)))))
                             (trans (cong (λ y → mod2 (suc k) (num INT y)) (mod2-id (suc j) (one< j)))
                                    (trans (cong (mod2 (suc k)) (signed-small (suc j) 1 (up {1} {1} (ℕ.s≤s (ℕ.s≤s ℕ.z≤n)) j1)))
                                           (mod2-id (suc k) (one< k))))))
          (trans (sym (mod2-andN 1 (mod2 (suc k) (num U xa))))
                 (mod2-mod2ℤ {1} {suc k} (ℕ.s≤s ℕ.z≤n) (num U xa)))

  -- (the printer's common type with int is C's)
  ctyEq : ∀ A → Shape A → commonTy A INT ≡ common A INT
  ctyEq .(Ty s (+ suc m)) (s , m , refl) = commonTy-eq s (suc m) true (suc j)

  -- (the operand's type has a shape)
  shTA : ∀ {n v} a (o : Ok n v a) → Shape (CS.tyOf (pe a))
  shTA a o = subst Shape (sym (Ok.okTy o)) (Ok.okSh o)

  AND1 : P → P
  AND1 a = MkP (EBin CAnd (pe a) (ELit (+ 1) INT)) (commonTy (pt a) INT) false (+ 1)

  x1 : ∀ {v} a → Ok 1 v a → ℕ
  x1 a o = andN (conv (common (CS.tyOf (pe a)) INT) (num (common (CS.tyOf (pe a)) INT) (cast (common (CS.tyOf (pe a)) INT) (CS.tyOf (pe a)) (Ok.okX o))))
                (conv (common (CS.tyOf (pe a)) INT) (num (common (CS.tyOf (pe a)) INT) (cast (common (CS.tyOf (pe a)) INT) INT (conv INT (+ 1)))))

  x1-v : 1 ℕ.≤ j → ∀ v a (o : Ok 1 v a) → x1 a o ≡ v
  x1-v j1 v a o =
    trans (subst (λ C → andN (conv C (num C (cast C (CS.tyOf (pe a)) (Ok.okX o)))) (conv C (num C (cast C INT (conv INT (+ 1)))))
                         ≡ mod2 1 (num (CS.tyOf (pe a)) (Ok.okX o)))
                 (sym (proj₁ (proj₂ (proj₂ (common-int j (CS.tyOf (pe a)) (shTA a o))))))
                 (and1-gen j1 (proj₁ (common-int j (CS.tyOf (pe a)) (shTA a o))) (proj₁ (proj₂ (common-int j (CS.tyOf (pe a)) (shTA a o))))
                           (CS.tyOf (pe a)) (Ok.okX o)))
          (trans (cong (λ U → mod2 1 (num U (Ok.okX o))) (Ok.okTy o)) (Ok.okLow o))

  -- (the printed type, of a shape with two bits or more)
  ptEq : ∀ {n v} a (o : Ok n v a) →
         commonTy (pt a) INT ≡ Ty (proj₁ (common-int j (pt a) (Ok.okSh o))) (+ suc (proj₁ (proj₂ (common-int j (pt a) (Ok.okSh o)))))
  ptEq a o = trans (ctyEq (pt a) (Ok.okSh o)) (proj₁ (proj₂ (proj₂ (common-int j (pt a) (Ok.okSh o)))))

  numPT : 1 ℕ.≤ j → ∀ v a (o : Ok 1 v a) → num (commonTy (pt a) INT) (x1 a o) ≡ + x1 a o
  numPT j1 v a o =
    trans (cong (λ U → num U (x1 a o)) (ptEq a o))
          (num-small (proj₁ (common-int j (pt a) (Ok.okSh o))) (proj₁ (proj₂ (common-int j (pt a) (Ok.okSh o)))) (x1 a o)
                     (subst (_< 2) (sym (x1-v j1 v a o)) (ok-< o))
                     (≤-trans j1 (proj₂ (proj₂ (proj₂ (common-int j (pt a) (Ok.okSh o)))))))

  -- The value & 1: its one bit.
  and1-ok : 1 ℕ.≤ j → ∀ v a → (o : Ok 1 v a) → Ok 1 v (AND1 a)
  and1-ok j1 v a o =
    ok (trans (cong (λ U → common U INT) (Ok.okTy o)) (sym (ctyEq (pt a) (Ok.okSh o))))
       (x1 a o)
       (cong (λ m → m >>= λ x → just (andN (conv (common (CS.tyOf (pe a)) INT) (num (common (CS.tyOf (pe a)) INT) (cast (common (CS.tyOf (pe a)) INT) (CS.tyOf (pe a)) x)))
                                          (conv (common (CS.tyOf (pe a)) INT) (num (common (CS.tyOf (pe a)) INT) (cast (common (CS.tyOf (pe a)) INT) INT (conv INT (+ 1)))))))
             (Ok.okEv o))
       (trans (cong (mod2 1) (numPT j1 v a o)) (trans (mod2-id 1 (subst (_< 2) (sym (x1-v j1 v a o)) (ok-< o))) (x1-v j1 v a o)))
       (trans (cong (fits (Ty false (+ 1))) (numPT j1 v a o)) (T-true (x1 a o ℕ.<ᵇ 2) (<⇒<ᵇ (subst (_< 2) (sym (x1-v j1 v a o)) (ok-< o)))))
       (subst Shape (sym (ptEq a o)) (_ , _ , refl))
       (1 , refl)
       (subst (λ U → x1 a o < 2 ^ ℤ.∣ tbits U ∣) (sym (ptEq a o))
              (up {x1 a o} {1} {suc (proj₁ (proj₂ (common-int j (pt a) (Ok.okSh o))))} (subst (_< 2) (sym (x1-v j1 v a o)) (ok-< o)) (ℕ.s≤s ℕ.z≤n)))

  -- ---------------------------------------------------------------------------
  -- exactP: the value itself, not negative

  Exact : ℕ → ℕ → P → Set
  Exact n v q = Σ (Ok n v q) (λ o → num (pt q) (Ok.okX o) ≡ + v)

  andSplit : ∀ x y → (HP.not x HP.&& y) ≡ true → (x ≡ false) ⊗ (y ≡ true)
  andSplit false y e = refl , e

  -- (the bound's width within m + 1 bits, from the printer's test)
  pwLe : ∀ {n v} m a (o : Ok n v a) → leI (pw a) (+ suc m) ≡ true → ℤ.∣ pw a ∣ ℕ.≤ suc m
  pwLe m a o y =
    subst (λ z → ℤ.∣ z ∣ ℕ.≤ suc m) (sym (proj₂ (Ok.okPos o)))
          (le-T (proj₁ (Ok.okPos o)) (suc m) (subst (λ z → leI z (+ suc m) ≡ true) (proj₂ (Ok.okPos o)) y))

  exactSel : 1 ℕ.≤ j → ∀ m v a (o : Ok (suc m) v a) → ∀ b → (HP.not (pneg a) HP.&& leI (pw a) (+ suc m)) ≡ b →
             ∀ b2 → eqI (+ suc m) (+ 1) ≡ b2 →
             Exact (suc m) v (HP.if b then a else (HP.if b2 then AND1 a
                                else MkP (ECast (tU m) (pe a)) (promote (+ suc j) (tU m)) false (+ suc m)))
  exactSel j1 m v a o true e b2 e2 =
    o , exact-keep o (proj₁ (andSplit (pneg a) (leI (pw a) (+ suc m)) e))
                     (pwLe m a o (proj₂ (andSplit (pneg a) (leI (pw a) (+ suc m)) e)))
  exactSel j1 zero    v a o false e true  e2 = and1-ok j1 v a o , trans (numPT j1 v a o) (cong +_ (x1-v j1 v a o))
  exactSel j1 (suc m) v a o false e true  ()
  exactSel j1 m       v a o false e false e2 = castU-ok m v a o , numX m v a o

  -- So exactP prints the value, exactly.
  exact-ok : 1 ℕ.≤ j → ∀ m v a → Ok (suc m) v a → Exact (suc m) v (exactP (+ suc j) (+ suc m) a)
  exact-ok j1 m v a o = exactSel j1 m v a o (HP.not (pneg a) HP.&& leI (pw a) (+ suc m)) refl (eqI (+ suc m) (+ 1)) refl

  -- ---------------------------------------------------------------------------
  -- Comparisons: int, 0 or 1

  -- (C's CS.truth is the IR's bool)
  bool : Bool → ℕ
  bool true  = 1
  bool false = 0

  truth-bool : ∀ b → CS.truth b ≡ bool b
  truth-bool true  = refl
  truth-bool false = refl

  truth-< : ∀ b → CS.truth b < 2
  truth-< true  = ℕ.s≤s (ℕ.s≤s ℕ.z≤n)
  truth-< false = ℕ.s≤s ℕ.z≤n

  -- A comparison rel of the operands' numbers z1, z2 in their common type.
  cmp-ok : 1 ℕ.≤ j → ∀ (cop : COp) (rel : ℤ → ℤ → Bool) →
           (∀ C x y → CS.arith cop C x y ≡ just (CS.truth (rel x y))) →
           (∀ A B → CS.evalBin cop A B ≡ CS.both cop A B) →
           (∀ A B → CS.tyBin cop A B ≡ INT) →
           ∀ p1 p2 x1 x2 → CS.eval (pe p1) ≡ just x1 → CS.eval (pe p2) ≡ just x2 → ∀ z1 z2 →
           num (common (CS.tyOf (pe p1)) (CS.tyOf (pe p2))) (cast (common (CS.tyOf (pe p1)) (CS.tyOf (pe p2))) (CS.tyOf (pe p1)) x1) ≡ z1 →
           num (common (CS.tyOf (pe p1)) (CS.tyOf (pe p2))) (cast (common (CS.tyOf (pe p1)) (CS.tyOf (pe p2))) (CS.tyOf (pe p2)) x2) ≡ z2 →
           Ok 1 (bool (rel z1 z2)) (MkP (EBin cop (pe p1) (pe p2)) INT false (+ 1))
  cmp-ok j1 cop rel arC eb tb p1 p2 x1 x2 ev1 ev2 z1 z2 c1 c2 =
    ok (tb (CS.tyOf (pe p1)) (CS.tyOf (pe p2))) (CS.truth (rel z1 z2))
       (trans (eb (pe p1) (pe p2))
       (trans (cong₂ (λ m1 m2 → m1 >>= λ x → m2 >>= λ y →
                       CS.arith cop (common (CS.tyOf (pe p1)) (CS.tyOf (pe p2)))
                         (num (common (CS.tyOf (pe p1)) (CS.tyOf (pe p2))) (cast (common (CS.tyOf (pe p1)) (CS.tyOf (pe p2))) (CS.tyOf (pe p1)) x))
                         (num (common (CS.tyOf (pe p1)) (CS.tyOf (pe p2))) (cast (common (CS.tyOf (pe p1)) (CS.tyOf (pe p2))) (CS.tyOf (pe p2)) y)))
                     ev1 ev2)
       (trans (arC _ _ _) (cong₂ (λ a b → just (CS.truth (rel a b))) c1 c2))))
       (trans (cong (mod2 1) (num-small true j (CS.truth (rel z1 z2)) (truth-< (rel z1 z2)) j1))
              (trans (mod2-id 1 (truth-< (rel z1 z2))) (truth-bool (rel z1 z2))))
       (trans (cong (fits (Ty false (+ 1))) (num-small true j (CS.truth (rel z1 z2)) (truth-< (rel z1 z2)) j1))
              (T-true (CS.truth (rel z1 z2) ℕ.<ᵇ 2) (<⇒<ᵇ (truth-< (rel z1 z2)))))
       (true , j , refl) (1 , refl)
       (up {CS.truth (rel z1 z2)} {1} {suc j} (truth-< (rel z1 z2)) (ℕ.s≤s ℕ.z≤n))

  -- (an exact operand's number, and its range, at its C type)
  exNum : ∀ {n v} q (x : Exact n v q) → num (CS.tyOf (pe q)) (Ok.okX (proj₁ x)) ≡ + v
  exNum q x = trans (cong (λ U → num U (Ok.okX (proj₁ x))) (Ok.okTy (proj₁ x))) (proj₂ x)

  okLt : ∀ {n v} q (o : Ok n v q) → Ok.okX o < 2 ^ ℤ.∣ tbits (CS.tyOf (pe q)) ∣
  okLt q o = subst (λ U → Ok.okX o < 2 ^ ℤ.∣ tbits U ∣) (sym (Ok.okTy o)) (Ok.okXlt o)

  -- Two exact operands compared: rel of their values.
  relU-ok : 1 ℕ.≤ j → ∀ (cop : COp) (rel : ℤ → ℤ → Bool) →
            (∀ C x y → CS.arith cop C x y ≡ just (CS.truth (rel x y))) →
            (∀ A B → CS.evalBin cop A B ≡ CS.both cop A B) →
            (∀ A B → CS.tyBin cop A B ≡ INT) →
            ∀ {n} va vb ea eb → Exact n va ea → Exact n vb eb →
            Ok 1 (bool (rel (+ va) (+ vb))) (MkP (EBin cop (pe ea) (pe eb)) INT false (+ 1))
  relU-ok j1 cop rel arC eb tb va vb ea eb2 xa xb =
    cmp-ok j1 cop rel arC eb tb ea eb2 (Ok.okX (proj₁ xa)) (Ok.okX (proj₁ xb)) (Ok.okEv (proj₁ xa)) (Ok.okEv (proj₁ xb)) (+ va) (+ vb)
      (opvalL (CS.tyOf (pe ea)) (CS.tyOf (pe eb2)) (shTA ea (proj₁ xa)) (shTA eb2 (proj₁ xb)) (Ok.okX (proj₁ xa)) va (exNum ea xa) (okLt ea (proj₁ xa)))
      (opvalR (CS.tyOf (pe ea)) (CS.tyOf (pe eb2)) (shTA ea (proj₁ xa)) (shTA eb2 (proj₁ xb)) (Ok.okX (proj₁ xb)) vb (exNum eb2 xb) (okLt eb2 (proj₁ xb)))

  -- ---------------------------------------------------------------------------
  -- signedP: the value as a signed number of its width

  tS : ℕ → CTy
  tS m = Ty true (+ suc m)

  innerS : ∀ m v p (o : Ok (suc m) v p) → cast (tS m) (CS.tyOf (pe p)) (Ok.okX o) ≡ v
  innerS m v p o = trans (cong (λ T → conv (tS m) (num T (Ok.okX o))) (Ok.okTy o)) (Ok.okLow o)

  castXS : ∀ m p {v} → Ok (suc m) v p → ℕ
  castXS m p o = cast (prom (suc j) (tS m)) (tS m) (cast (tS m) (CS.tyOf (pe p)) (Ok.okX o))

  numXS : ∀ m v p (o : Ok (suc m) v p) → num (promote (+ suc j) (tS m)) (castXS m p o) ≡ signed (suc m) v
  numXS m v p o =
    trans (cong (λ T → num T (castXS m p o)) (promote-eq j true (suc m)))
          (trans (cong (λ y → num (prom (suc j) (tS m)) (conv (prom (suc j) (tS m)) (num (tS m) y))) (innerS m v p o))
                 (promNum j true m (signed (suc m) v) (signed-fits m v (ok-< o))))

  castS-ok : ∀ m v p → Ok (suc m) v p →
             Ok (suc m) v (MkP (ECast (tS m) (pe p)) (promote (+ suc j) (tS m)) true (+ suc m))
  castS-ok m v p o =
    ok (sym (promote-eq j true (suc m))) (castXS m p o)
       (cong (λ q → q >>= λ x → just (cast (prom (suc j) (tS m)) (tS m) (cast (tS m) (CS.tyOf (pe p)) x))) (Ok.okEv o))
       (trans (cong (mod2 (suc m)) (numXS m v p o)) (trans (mod2-signed {suc m} {suc m} ≤-refl v) (mod2-id (suc m) (ok-< o))))
       (trans (cong (fits (Ty true (+ suc m))) (numXS m v p o)) (signed-fits m v (ok-< o)))
       (promote-sh j true m) (suc m , refl)
       (subst (λ U → castXS m p o < 2 ^ ℤ.∣ tbits U ∣) (sym (promote-eq j true (suc m)))
              (mod2-< ℤ.∣ tbits (prom (suc j) (tS m)) ∣ (num (tS m) (cast (tS m) (CS.tyOf (pe p)) (Ok.okX o)))))

  -- (an operand of a type's own common type keeps its number)
  sameVal : ∀ U → Shape U → ∀ x → x < 2 ^ ℤ.∣ tbits U ∣ → num (common U U) (cast (common U U) U x) ≡ num U x
  sameVal U sh x lt =
    trans (cong (λ C → num C (cast C U x)) (commonSame U sh))
          (num-conv-sh U sh (num U x) (fitsSh U sh x lt))

  -- Two values compared as signed numbers of their width (m + 1 bits).
  relS-ok : 1 ℕ.≤ j → ∀ (cop : COp) (rel : ℤ → ℤ → Bool) →
            (∀ C x y → CS.arith cop C x y ≡ just (CS.truth (rel x y))) →
            (∀ A B → CS.evalBin cop A B ≡ CS.both cop A B) →
            (∀ A B → CS.tyBin cop A B ≡ INT) →
            ∀ m va vb a b → (oa : Ok (suc m) va a) (ob : Ok (suc m) vb b) →
            Ok 1 (bool (rel (signed (suc m) va) (signed (suc m) vb))) (MkP (EBin cop (ECast (tS m) (pe a)) (ECast (tS m) (pe b))) INT false (+ 1))
  relS-ok j1 cop rel arC eb tb m va vb a b oa ob =
    cmp-ok j1 cop rel arC eb tb (MkP (ECast (tS m) (pe a)) (promote (+ suc j) (tS m)) true (+ suc m))
                                (MkP (ECast (tS m) (pe b)) (promote (+ suc j) (tS m)) true (+ suc m))
           (castXS m a oa) (castXS m b ob) (Ok.okEv (castS-ok m va a oa)) (Ok.okEv (castS-ok m vb b ob))
           (signed (suc m) va) (signed (suc m) vb)
           (trans (sameVal (prom (suc j) (tS m)) (promSh j true m (m ℕ.<ᵇ j)) (castXS m a oa) (okLt _ (castS-ok m va a oa)))
                  (trans (cong (λ U → num U (castXS m a oa)) (sym (promote-eq j true (suc m)))) (numXS m va a oa)))
           (trans (sameVal (prom (suc j) (tS m)) (promSh j true m (m ℕ.<ᵇ j)) (castXS m b ob) (okLt _ (castS-ok m vb b ob)))
                  (trans (cong (λ U → num U (castXS m b ob)) (sym (promote-eq j true (suc m)))) (numXS m vb b ob)))
