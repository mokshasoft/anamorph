-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: Anamorph.C.PrintE is compiled by agda2hs.)
--
-- The expression printer is right (plan 0.16, section 4, C6b): what
-- Anamorph.C.PrintE prints of a typed expression of width n is, where the
-- C variables hold the registers' values, a C expression with no undefined
-- behaviour whose number modulo 2^n is the IR's value, within the bound
-- the printer gives it. (Its arithmetic lemmas; the meaning is Sound.)
module Anamorph.C.PrintE.Sound.Base where


open import Data.Bool.Base using (Bool; true; false; T; _∧_; if_then_else_)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_; _<_; _∸_)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂) renaming (_×_ to _⊗_)
open import Data.Nat.Properties using (m^n>0; ≤-<-trans; ≤∧≢⇒<; ≡⇒≡ᵇ; <⇒<ᵇ; ≤ᵇ⇒≤; ≤⇒≤ᵇ; ^-monoʳ-≤; <-≤-trans; ≮⇒≥; m<n⇒0<n∸m; ∸-monoʳ-≤; m+n∸m≡n; +-identityʳ; ≤-trans; ≤-reflexive; <⇒≤; ≤-refl; n≤1+n; ≤-antisym)
open import Data.Integer.Properties using (m-n≡m⊖n; ⊖-<)
open import Data.Empty using (⊥-elim)
open import Data.Nat.DivMod using (m<n⇒m%n≡m; m/n≤m; m/n<m; n/1≡n; _/_; m%n≤m; _%_; m≡m%n+[m/n]*n; m%n<n)
import Data.Nat.Properties as ℕP
open import Relation.Nullary using (¬_)
import Data.Sign.Base as Sign
open import Data.Unit.Base using (tt)
import Data.Integer.Properties as ℤP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂; subst; sym)
import Haskell.Prelude as HP

open import Anamorph.C.Syntax using (CTy; Ty) renaming (bits to tbits)
open import Anamorph.C.Int using (fits; num; conv; prom; cast; common; CEnv; var; module Sem)
open import Anamorph.Word using (mod2; signed; modulus; andN; tdiv; tmod; sdivOf; isMin; bitLen; bitLenF)
open import Anamorph.Word.BitLaws using (mod2-andN)
open import Anamorph.Word.Laws using (mod2-id; mod2-signed; signed-small; mod2-<; mod2-mod2ℤ)
open import Anamorph.Word.Slice using (slice)
open import Anamorph.Word.Halves using (shift-0)
open import Anamorph.Word.Arith using (mod2-mod2; mod2-+ˡ; mod2-+ʳ; mod2--ˡ; mod2--ʳ; mod2-*ˡ; mod2-*ʳ)
open import Anamorph.C.IntLaws using (num-conv; ∧-l; ∧-r; lt-T; le-T; half-<)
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

-- (the second of a conjunction that holds)
hand-r : ∀ a b → (a HP.&& b) ≡ true → b ≡ true
hand-r true  b e = e
hand-r false b ()

-- (litTy's types, by its tests)
LT : ℕ → Bool → Bool → Bool → Bool → Bool → CTy
LT j b1 b2 b3 b4 b5 = HP.if b1 then Ty true (+ suc j) else (HP.if b2 then Ty false (+ suc j)
                      else (HP.if b3 then Ty true (+ 32) else (HP.if b4 then Ty false (+ 32)
                      else (HP.if b5 then Ty true (+ 64) else Ty false (+ 64)))))

-- The type litTy picks holds the number, by litTy's tests.
litSel : ∀ j k → k < 2 ^ 64 → ∀ b1 b2 b3 b4 b5 →
         (k ℕ.<ᵇ 2 ^ j) ≡ b1 → (k ℕ.<ᵇ 2 ^ suc j) ≡ b2 → ((j ℕ.<ᵇ 31) HP.&& (k ℕ.<ᵇ 2 ^ 31)) ≡ b3 →
         ((j ℕ.<ᵇ 31) HP.&& (k ℕ.<ᵇ 2 ^ 32)) ≡ b4 → (k ℕ.<ᵇ 2 ^ 63) ≡ b5 →
         fits (LT j b1 b2 b3 b4 b5) (+ k) ≡ true
litSel j k h true  b2    b3    b4    b5    e1 e2 e3 e4 e5 = trans (cong (_∧ (k ℕ.<ᵇ 2 ^ j)) (neg-le (2 ^ j) k)) e1
litSel j k h false true  b3    b4    b5    e1 e2 e3 e4 e5 = e2
litSel j k h false false true  b4    b5    e1 e2 e3 e4 e5 =
  trans (cong (_∧ (k ℕ.<ᵇ 2 ^ 31)) (neg-le (2 ^ 31) k)) (hand-r (j ℕ.<ᵇ 31) (k ℕ.<ᵇ 2 ^ 31) e3)
litSel j k h false false false true  b5    e1 e2 e3 e4 e5 = hand-r (j ℕ.<ᵇ 31) (k ℕ.<ᵇ 2 ^ 32) e4
litSel j k h false false false false true  e1 e2 e3 e4 e5 = trans (cong (_∧ (k ℕ.<ᵇ 2 ^ 63)) (neg-le (2 ^ 63) k)) e5
litSel j k h false false false false false e1 e2 e3 e4 e5 = T-true (k ℕ.<ᵇ 2 ^ 64) (<⇒<ᵇ h)

-- So: the literal litTy types holds k (int of suc j bits).
litFits : ∀ j k → k < 2 ^ 64 → fits (litTy (+ suc j) (+ k)) (+ k) ≡ true
litFits j k h = litSel j k h (k ℕ.<ᵇ 2 ^ j) (k ℕ.<ᵇ 2 ^ suc j) ((j ℕ.<ᵇ 31) HP.&& (k ℕ.<ᵇ 2 ^ 31)) ((j ℕ.<ᵇ 31) HP.&& (k ℕ.<ᵇ 2 ^ 32)) (k ℕ.<ᵇ 2 ^ 63) refl refl refl refl refl

-- And its number, read back at that type, is k: the literal means k.
litNumSel : ∀ j k → (h : k < 2 ^ 64) → ∀ b1 b2 b3 b4 b5 →
            (e1 : (k ℕ.<ᵇ 2 ^ j) ≡ b1) → (e2 : (k ℕ.<ᵇ 2 ^ suc j) ≡ b2) → (e3 : ((j ℕ.<ᵇ 31) HP.&& (k ℕ.<ᵇ 2 ^ 31)) ≡ b3) →
            (e4 : ((j ℕ.<ᵇ 31) HP.&& (k ℕ.<ᵇ 2 ^ 32)) ≡ b4) → (e5 : (k ℕ.<ᵇ 2 ^ 63) ≡ b5) →
            num (LT j b1 b2 b3 b4 b5) (conv (LT j b1 b2 b3 b4 b5) (+ k)) ≡ + k
litNumSel j k h true  b2    b3    b4    b5    e1 e2 e3 e4 e5 = num-conv true  j  (+ k) (litSel j k h true  b2 b3 b4 b5 e1 e2 e3 e4 e5)
litNumSel j k h false true  b3    b4    b5    e1 e2 e3 e4 e5 = num-conv false j  (+ k) (litSel j k h false true b3 b4 b5 e1 e2 e3 e4 e5)
litNumSel j k h false false true  b4    b5    e1 e2 e3 e4 e5 = num-conv true  31 (+ k) (litSel j k h false false true b4 b5 e1 e2 e3 e4 e5)
litNumSel j k h false false false true  b5    e1 e2 e3 e4 e5 = num-conv false 31 (+ k) (litSel j k h false false false true b5 e1 e2 e3 e4 e5)
litNumSel j k h false false false false true  e1 e2 e3 e4 e5 = num-conv true  63 (+ k) (litSel j k h false false false false true e1 e2 e3 e4 e5)
litNumSel j k h false false false false false e1 e2 e3 e4 e5 = num-conv false 63 (+ k) (litSel j k h false false false false false e1 e2 e3 e4 e5)

litNum : ∀ j k → k < 2 ^ 64 → num (litTy (+ suc j) (+ k)) (conv (litTy (+ suc j) (+ k)) (+ k)) ≡ + k
litNum j k h = litNumSel j k h (k ℕ.<ᵇ 2 ^ j) (k ℕ.<ᵇ 2 ^ suc j) ((j ℕ.<ᵇ 31) HP.&& (k ℕ.<ᵇ 2 ^ 31)) ((j ℕ.<ᵇ 31) HP.&& (k ℕ.<ᵇ 2 ^ 32)) (k ℕ.<ᵇ 2 ^ 63) refl refl refl refl refl

-- ---------------------------------------------------------------------------
-- Bit lengths

-- (n is below 2 to its bit length, the fuel f at least n)
bitLenF-< : ∀ f n → n ℕ.≤ f → n < 2 ^ bitLenF f n
bitLenF-< zero    zero    le = ℕ.s≤s ℕ.z≤n
bitLenF-< (suc f) zero    le = ℕ.s≤s ℕ.z≤n
bitLenF-< (suc f) (suc m) (ℕ.s≤s le) =
  ≤-trans (≤-reflexive (cong suc (trans (m≡m%n+[m/n]*n (suc m) 2) (ℕP.+-comm (suc m % 2) (suc m / 2 ℕ.* 2)))))
    (≤-trans (≤-reflexive (sym (ℕP.+-suc (suc m / 2 ℕ.* 2) (suc m % 2))))
    (≤-trans (ℕP.+-monoʳ-≤ (suc m / 2 ℕ.* 2) (m%n<n (suc m) 2))
      (≤-trans (≤-reflexive (ℕP.+-comm (suc m / 2 ℕ.* 2) 2))
        (≤-trans (ℕP.*-monoˡ-≤ 2 (bitLenF-< f (suc m / 2) (≤-trans (ℕP.≤-pred (m/n<m (suc m) 2 (ℕ.s≤s (ℕ.s≤s ℕ.z≤n)))) le)))
          (≤-reflexive (ℕP.*-comm (2 ^ bitLenF f (suc m / 2)) 2))))))

bitLen-< : ∀ n → n < 2 ^ bitLen n
bitLen-< n = bitLenF-< n n ≤-refl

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

-- (a number below 2^b fits the unsigned type of b bits)
ufitsB : ∀ b n → n < 2 ^ b → fits (Ty false (+ b)) (+ n) ≡ true
ufitsB b n h = T-true (n ℕ.<ᵇ 2 ^ b) (<⇒<ᵇ h)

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

litSh : ∀ j b1 b2 b3 b4 b5 → Shape (LT j b1 b2 b3 b4 b5)
litSh j true  b2    b3    b4    b5    = true , j , refl
litSh j false true  b3    b4    b5    = false , j , refl
litSh j false false true  b4    b5    = true , 31 , refl
litSh j false false false true  b5    = false , 31 , refl
litSh j false false false false true  = true , 63 , refl
litSh j false false false false false = false , 63 , refl

lit-sh : ∀ j k → Shape (litTy (+ suc j) (+ k))
lit-sh j k = litSh j (k ℕ.<ᵇ 2 ^ j) (k ℕ.<ᵇ 2 ^ suc j) ((j ℕ.<ᵇ 31) HP.&& (k ℕ.<ᵇ 2 ^ 31)) ((j ℕ.<ᵇ 31) HP.&& (k ℕ.<ᵇ 2 ^ 32)) (k ℕ.<ᵇ 2 ^ 63)

-- (any literal's type is shaped: a negative number has the last one's)
litTySh : ∀ {j} kz → Shape (litTy (+ suc j) kz)
litTySh {j} (+ k)      = lit-sh j k
litTySh {j} -[1+ k ]   = litSh j true false false false false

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

-- (the printer's common type is C's, on shaped types)
cty2 : ∀ A B → Shape A → Shape B → commonTy A B ≡ common A B
cty2 .(Ty s (+ suc m)) .(Ty t (+ suc k)) (s , m , refl) (t , k , refl) = commonTy-eq s (suc m) t (suc k)

-- (a number that fits the second, not negative, fits the common type)
fitsR-sh : ∀ A B → Shape A → Shape B → ∀ x → fits B (+ x) ≡ true → fits (common A B) (+ x) ≡ true
fitsR-sh .(Ty s (+ suc m)) .(Ty t (+ suc k)) (s , m , refl) (t , k , refl) x h = common-fitsR s t m k x h

fitsL-sh : ∀ A B → Shape A → Shape B → ∀ x → fits A (+ x) ≡ true → fits (common A B) (+ x) ≡ true
fitsL-sh .(Ty s (+ suc m)) .(Ty t (+ suc k)) (s , m , refl) (t , k , refl) x h = common-fitsL s t m k x h

-- (a number that fits a type is below 2^ its bits)
fitsLt : ∀ s m x → fits (Ty s (+ suc m)) (+ x) ≡ true → x < 2 ^ suc m
fitsLt false m x h = lt-T x (2 ^ suc m) (∧-r h)
fitsLt true  m x h = half-< m x (lt-T x (2 ^ m) (∧-r h))

fits-lt-sh : ∀ U → Shape U → ∀ x → fits U (+ x) ≡ true → x < 2 ^ ℤ.∣ tbits U ∣
fits-lt-sh .(Ty s (+ suc m)) (s , m , refl) x h = fitsLt s m x h

-- (a smaller number, not negative, fits too)
fitsMono : ∀ s m x y → fits (Ty s (+ suc m)) (+ x) ≡ true → y ℕ.≤ x → fits (Ty s (+ suc m)) (+ y) ≡ true
fitsMono false m x y h le = T-true (y ℕ.<ᵇ 2 ^ suc m) (<⇒<ᵇ (ℕP.≤-<-trans le (lt-T x (2 ^ suc m) (∧-r h))))
fitsMono true  m x y h le =
  trans (cong (_∧ (y ℕ.<ᵇ 2 ^ m)) (neg-le (2 ^ m) y)) (T-true (y ℕ.<ᵇ 2 ^ m) (<⇒<ᵇ (ℕP.≤-<-trans le (lt-T x (2 ^ m) (∧-r h)))))

fits-mono-sh : ∀ U → Shape U → ∀ x y → fits U (+ x) ≡ true → y ℕ.≤ x → fits U (+ y) ≡ true
fits-mono-sh .(Ty s (+ suc m)) (s , m , refl) x y h le = fitsMono s m x y h le

-- (one less is less)
pred< : ∀ n → 0 < n → n ∸ 1 < n
pred< (suc n) _ = ℕP.n<1+n n

-- (x < y: x at most y less one)
lt-pred : ∀ x y → x < y → x ℕ.≤ y ∸ 1
lt-pred x (suc y) (ℕ.s≤s h) = h

-- (2^a less one below 2^b: a is at most b)
pow-le : ∀ a b → 2 ^ a ∸ 1 < 2 ^ b → a ℕ.≤ b
pow-le a b h = ≮⇒≥ (λ ba → ℕP.<-irrefl refl (ℕP.<-≤-trans h (lt-pred (2 ^ b) (2 ^ a) (ℕP.^-monoʳ-< 2 (ℕ.s≤s (ℕ.s≤s ℕ.z≤n)) ba))))

-- (2^(m+1) less one, as the printer computes it)
mask-eq : ∀ m → (+ (2 ^ suc m) ℤ.- + 1) ≡ + (2 ^ suc m ∸ 1)
mask-eq m = trans (m-n≡m⊖n (2 ^ suc m) 1) (ℤP.⊖-≥ (m^n>0 2 (suc m)))

-- (a pattern of a shaped type, its number converted back)
conv-num-sh : ∀ U → Shape U → ∀ x → x < 2 ^ ℤ.∣ tbits U ∣ → conv U (num U x) ≡ x
conv-num-sh .(Ty s (+ suc m)) (s , m , refl) x h = conv-num s m x h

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
-- A non-negative number's pattern is the number

-- (a negative number is no natural one)
negPos : ∀ n v → 1 ℕ.≤ n → ℤ.- (+ n) ≡ + v → ∀ {A : Set} → A
negPos (suc d) v _ ()

signedPosSel : ∀ m x v → x < 2 ^ suc m → ∀ b → (x ℕ.<ᵇ 2 ^ m) ≡ b →
               (if b then + x else + x ℤ.- + modulus (suc m)) ≡ + v → x ≡ v
signedPosSel m x v h true  e q = cong ℤ.∣_∣ q
signedPosSel m x v h false e q =
  negPos (2 ^ suc m ∸ x) v (m<n⇒0<n∸m h) (trans (sym (trans (m-n≡m⊖n x (2 ^ suc m)) (⊖-< h))) q)

-- (in a signed type: only from the non-negative half)
signedPos : ∀ m x v → x < 2 ^ suc m → signed (suc m) x ≡ + v → x ≡ v
signedPos m x v h q = signedPosSel m x v h (x ℕ.<ᵇ 2 ^ m) refl q

-- A pattern in its type's range whose number is +v is v.
patv : ∀ U → Shape U → ∀ x v → x < 2 ^ ℤ.∣ tbits U ∣ → num U x ≡ + v → x ≡ v
patv .(Ty false (+ suc m)) (false , m , refl) x v h q = cong ℤ.∣_∣ q
patv .(Ty true (+ suc m))  (true  , m , refl) x v h q = signedPos m x v h q

-- ---------------------------------------------------------------------------
-- Unary operators' cuts: -x and ~x (-x - 1) see only the operand's low bits

neg1 : ∀ n a → mod2 n (ℤ.- (+ mod2 n a)) ≡ mod2 n (ℤ.- a)
neg1 n a = trans (cong (mod2 n) (sym (ℤP.+-identityˡ (ℤ.- (+ mod2 n a)))))
                 (trans (mod2--ʳ n (+ 0) a) (cong (mod2 n) (ℤP.+-identityˡ (ℤ.- a))))

inv1 : ∀ n a → mod2 n (ℤ.- (+ mod2 n a) ℤ.- + 1) ≡ mod2 n (ℤ.- a ℤ.- + 1)
inv1 n a = trans (cong (mod2 n) (ℤP.+-comm (ℤ.- (+ mod2 n a)) (-[1+ 0 ])))
                 (trans (mod2--ʳ n (-[1+ 0 ]) a) (cong (mod2 n) (ℤP.+-comm (-[1+ 0 ]) (ℤ.- a))))

-- (the operand converted twice to W bits, the result to W, then n of it)
cut1 : ∀ (op : ℤ → ℤ) → (∀ n a → mod2 n (op (+ mod2 n a)) ≡ mod2 n (op a)) →
       ∀ {n W} → n ℕ.≤ W → ∀ z → mod2 n (+ mod2 W (op (+ mod2 W (+ mod2 W z)))) ≡ mod2 n (op (+ mod2 n z))
cut1 op L {n} {W} le z =
  trans (mod2-mod2ℤ le (op (+ mod2 W (+ mod2 W z))))
        (trans (cong (λ u → mod2 n (op (+ u))) (mod2-mod2 W z))
               (trans (sym (L n (+ mod2 W z))) (cong (λ u → mod2 n (op (+ u))) (mod2-mod2ℤ le z))))

-- (a count below the width is no shift past it)
lebB : ∀ x y → (x ℕ.≤ᵇ y) ≡ (x ℕ.<ᵇ suc y)
lebB zero    y = refl
lebB (suc x) y = refl

leF : ∀ W k → k < W → (W ℕ.≤ᵇ k) ≡ false
leF (suc W) zero    h           = refl
leF (suc W) (suc k) (ℕ.s≤s h) = trans (sym (lebB W k)) (leF W k h)

-- ---------------------------------------------------------------------------
-- A signed quotient fits the width (but the most negative by -1, which the
-- IR leaves undefined)

fitsNeg : ∀ m k → suc k ℕ.≤ 2 ^ m → fits (Ty true (+ suc m)) -[1+ k ] ≡ true
fitsNeg m k h = cong (λ b → b ∧ (-[1+ k ] ℤ.<ᵇ + (2 ^ m))) (negle (2 ^ m) k h)

fitsNegQ : ∀ m q → q ℕ.≤ 2 ^ m → fits (Ty true (+ suc m)) (Sign.- ℤ.◃ q) ≡ true
fitsNegQ m zero    h = nn-fits true m 0 (m^n>0 2 m)
fitsNegQ m (suc k) h = fitsNeg m k h

fitsPosQ : ∀ m q → q < 2 ^ m → fits (Ty true (+ suc m)) (Sign.+ ℤ.◃ q) ≡ true
fitsPosQ m q h = subst (λ z → fits (Ty true (+ suc m)) z ≡ true) (sym (ℤP.+◃n≡+n q)) (nn-fits true m q h)

fitsIn+ : ∀ m n → fits (Ty true (+ suc m)) (+ n) ≡ true → n < 2 ^ m
fitsIn+ m n h = lt-T n (2 ^ m) (∧-r h)

fitsIn- : ∀ m n → fits (Ty true (+ suc m)) -[1+ n ] ≡ true → suc n ℕ.≤ 2 ^ m
fitsIn- m n h = negle⁻ (2 ^ m) n (∧-l h)

≡ᵇF : ∀ a b → (a ℕ.≡ᵇ b) ≡ false → ¬ (a ≡ b)
≡ᵇF a .a e refl = F-T (a ℕ.≡ᵇ a) e (≡⇒≡ᵇ a a refl)

just-inj0 : ∀ {A : Set} {a b : A} → just a ≡ just b → a ≡ b
just-inj0 refl = refl

-- (-[1+ n] / -1: n + 1, which fits where it is not 2^m)
minSel : ∀ m n x → fits (Ty true (+ suc m)) -[1+ n ] ≡ true → ∀ b → (suc n ℕ.≡ᵇ 2 ^ m) ≡ b →
         (if b then nothing else just (mod2 (suc m) (tdiv -[1+ n ] -[1+ 0 ]))) ≡ just x →
         (fits (Ty true (+ suc m)) (tdiv -[1+ n ] -[1+ 0 ]) ≡ true) ⊗ (mod2 (suc m) (tdiv -[1+ n ] -[1+ 0 ]) ≡ x)
minSel m n x ha true  eb ()
minSel m n x ha false eb e =
  fitsPosQ m (suc n / 1) (subst (_< 2 ^ m) (sym (n/1≡n (suc n))) (≤∧≢⇒< (fitsIn- m n ha) (≡ᵇF (suc n) (2 ^ m) eb))) , just-inj0 e

sdivFits : ∀ m sa sb x → fits (Ty true (+ suc m)) sa ≡ true → sdivOf tdiv (suc m) sa sb ≡ just x →
           (fits (Ty true (+ suc m)) (tdiv sa sb) ≡ true) ⊗ (mod2 (suc m) (tdiv sa sb) ≡ x)
sdivFits m sa       (+ zero)       x ha ()
sdivFits m (+ n)    -[1+ zero ]    x ha e =
  fitsNegQ m (n / 1) (<⇒≤ (≤-<-trans (m/n≤m n 1) (fitsIn+ m n ha))) , just-inj0 e
sdivFits m -[1+ n ] -[1+ zero ]    x ha e = minSel m n x ha (suc n ℕ.≡ᵇ 2 ^ m) refl e
sdivFits m (+ n)    (+ suc d)      x ha e = fitsPosQ m (n / suc d) (≤-<-trans (m/n≤m n (suc d)) (fitsIn+ m n ha)) , just-inj0 e
sdivFits m (+ n)    -[1+ suc d ]   x ha e =
  fitsNegQ m (n / suc (suc d)) (<⇒≤ (≤-<-trans (m/n≤m n (suc (suc d))) (fitsIn+ m n ha))) , just-inj0 e
sdivFits m -[1+ n ] (+ suc d)      x ha e = fitsNegQ m (suc n / suc d) (≤-trans (m/n≤m (suc n) (suc d)) (fitsIn- m n ha)) , just-inj0 e
sdivFits m -[1+ n ] -[1+ suc d ]   x ha e =
  fitsPosQ m (suc n / suc (suc d)) (<-≤-trans (m/n<m (suc n) (suc (suc d)) (ℕ.s≤s (ℕ.s≤s ℕ.z≤n))) (fitsIn- m n ha)) , just-inj0 e


-- ---------------------------------------------------------------------------
-- A signed remainder: defined where the quotient is (C's % is defined only
-- where a / b fits), and it fits (|a % b| ≤ |a|)

minMod : ∀ w n x → ∀ b → isMin w -[1+ n ] ≡ b →
         (if b then nothing else just (mod2 w (tmod -[1+ n ] -[1+ 0 ]))) ≡ just x →
         (if isMin w -[1+ n ] then nothing else just (mod2 w (tdiv -[1+ n ] -[1+ 0 ]))) ≡ just (mod2 w (tdiv -[1+ n ] -[1+ 0 ]))
minMod w n x false eb e = cong (λ b → if b then nothing else just (mod2 w (tdiv -[1+ n ] -[1+ 0 ]))) eb

smodDiv : ∀ w sa sb x → sdivOf tmod w sa sb ≡ just x → sdivOf tdiv w sa sb ≡ just (mod2 w (tdiv sa sb))
smodDiv w sa       (+ zero)     x ()
smodDiv w (+ n)    -[1+ zero ]  x e = refl
smodDiv w -[1+ n ] -[1+ zero ]  x e = minMod w n x (isMin w -[1+ n ]) refl e
smodDiv w sa       (+ suc d)    x e = refl
smodDiv w sa       -[1+ suc d ] x e = refl

tmodFits : ∀ m sa sb → fits (Ty true (+ suc m)) sa ≡ true → fits (Ty true (+ suc m)) (tmod sa sb) ≡ true
tmodFits m (+ n)    (+ zero)   ha = fitsPosQ m n (fitsIn+ m n ha)
tmodFits m (+ n)    (+ suc d)  ha = fitsPosQ m (n % suc d) (≤-<-trans (m%n≤m n (suc d)) (fitsIn+ m n ha))
tmodFits m (+ n)    -[1+ d ]   ha = fitsPosQ m (n % suc d) (≤-<-trans (m%n≤m n (suc d)) (fitsIn+ m n ha))
tmodFits m -[1+ n ] (+ zero)   ha = fitsNegQ m (suc n) (fitsIn- m n ha)
tmodFits m -[1+ n ] (+ suc d)  ha = fitsNegQ m (suc n % suc d) (≤-trans (m%n≤m (suc n) (suc d)) (fitsIn- m n ha))
tmodFits m -[1+ n ] -[1+ d ]   ha = fitsNegQ m (suc n % suc d) (≤-trans (m%n≤m (suc n) (suc d)) (fitsIn- m n ha))

-- (the value a signed division gives, where it gives one)
minVal : ∀ (f : ℤ → ℤ → ℤ) w n x → ∀ b → (if b then nothing else just (mod2 w (f -[1+ n ] -[1+ 0 ]))) ≡ just x → mod2 w (f -[1+ n ] -[1+ 0 ]) ≡ x
minVal f w n x false e = just-inj0 e

sdivVal : ∀ (f : ℤ → ℤ → ℤ) w sa sb x → sdivOf f w sa sb ≡ just x → mod2 w (f sa sb) ≡ x
sdivVal f w sa       (+ zero)     x ()
sdivVal f w (+ n)    -[1+ zero ]  x e = just-inj0 e
sdivVal f w -[1+ n ] -[1+ zero ]  x e = minVal f w n x (isMin w -[1+ n ]) e
sdivVal f w sa       (+ suc d)    x e = just-inj0 e
sdivVal f w sa       -[1+ suc d ] x e = just-inj0 e
