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
open import Data.Product.Base using (Σ; _,_) renaming (_×_ to _⊗_)
open import Data.Nat.Properties using (<⇒<ᵇ; ≤ᵇ⇒≤; ≤⇒≤ᵇ; ^-monoʳ-≤; <-≤-trans; ≮⇒≥; m<n⇒0<n∸m; ∸-monoʳ-≤; m+n∸m≡n; +-identityʳ; ≤-trans; ≤-reflexive; <⇒≤; ≤-refl)
open import Data.Integer.Properties using (m-n≡m⊖n; ⊖-<)
open import Data.Empty using (⊥-elim)
open import Data.Nat.DivMod using (m<n⇒m%n≡m)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂; subst; sym)
import Haskell.Prelude as HP

open import Anamorph.C.Syntax using (CTy; Ty)
open import Anamorph.C.Int using (fits; num; conv; prom; cast; common; CEnv; var; module Sem)
open import Anamorph.Word using (mod2; signed; modulus)
open import Anamorph.Word.Laws using (mod2-id; mod2-signed; signed-small; mod2-<; mod2-mod2ℤ)
open import Anamorph.Word.Arith using (mod2-mod2; mod2-+ˡ; mod2-+ʳ; mod2--ˡ; mod2--ʳ; mod2-*ˡ; mod2-*ʳ)
open import Anamorph.C.IntLaws using (num-conv; ∧-l; ∧-r; lt-T; le-T)
open import Anamorph.C.PrintE using (litTy; constP; wBits; cBits; P; MkP; pe; pt; pneg; pw; promote; regP; PCfg; MkPCfg; commonTy)
open import Anamorph.C.Syntax using (EVar; ECast; EBin; COp)
open import Anamorph.IR.Expr using (Reg; MkReg)
open import Anamorph.C.Syntax using (ELit)
open import Anamorph.IR.Expr using (W; W1; W8; W16; W32; W64)
open import Anamorph.IR.Typing using (bits)
open import Anamorph.IR.EvalI.Model using (modI-pos; pow2-pos)
open import Anamorph.Prim using (modI; pow2)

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

  -- A literal of a value of w bits.
  lit-ok : ∀ w n → (h : n < 2 ^ bits w) →
           Ok (bits w) n (MkP (ELit (+ n) (litTy (+ suc j) (+ n))) (litTy (+ suc j) (+ n)) false (wBits w))
  lit-ok w n h = ok refl (conv (litTy (+ suc j) (+ n)) (+ n)) refl
                    (trans (cong (mod2 (bits w)) (litNum j n (below64 w n h))) (mod2-id (bits w) h))
                    (trans (cong (fits (Ty false (wBits w))) (litNum j n (below64 w n h))) (ufits w n h))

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
          mod2 n (num (Ty s (+ suc m)) u) ≡ u2 → Bound neg w2 (num (Ty s (+ suc m)) u) →
          Ok n u2 (MkP (EVar nm (Ty s (+ suc m))) (promote (+ suc j) (Ty s (+ suc m))) neg w2)
  okVar nm s m u n u2 neg w2 e h low bnd =
    ok (sym (promote-eq j s (suc m))) (cast (prom (suc j) (Ty s (+ suc m))) (Ty s (+ suc m)) (mod2 (suc m) (+ var ρ nm))) refl
       (trans (cong (λ T → mod2 n (num T (cast (prom (suc j) (Ty s (+ suc m))) (Ty s (+ suc m)) (mod2 (suc m) (+ var ρ nm))))) (promote-eq j s (suc m)))
              (trans (cong (mod2 n) (var-num nm s m u e h)) low))
       (trans (cong (λ T → fits (Ty neg w2) (num T (cast (prom (suc j) (Ty s (+ suc m))) (Ty s (+ suc m)) (mod2 (suc m) (+ var ρ nm))))) (promote-eq j s (suc m)))
              (trans (cong (fits (Ty neg w2)) (var-num nm s m u e h)) bnd))

  -- (literal orders)
  le : ∀ a b → T (a ℕ.≤ᵇ b) → a ℕ.≤ b
  le a b t = ≤ᵇ⇒≤ a b t

  -- A register, its variable holding its value u: by its sign and width.
  regB : ∀ b w nm u → var ρ nm ≡ u → u < 2 ^ bits w →
         Ok (bits w) u (regP (MkPCfg (+ suc j) (λ _ → b)) (MkReg nm w))
  regB true  W1  nm u e h = okVar nm true 7 u 1 u false (+ 1) e (up h (le 1 8 tt))
                              (trans (cong (mod2 1) (signed-small 8 u (up h (le 1 7 tt)))) (mod2-id 1 h))
                              (trans (cong (fits (Ty false (+ 1))) (signed-small 8 u (up h (le 1 7 tt)))) (ufits W1 u h))
  regB true  W8  nm u e h = okVar nm true 7  u 8  u true (+ 8)  e h (trans (mod2-signed {8} {8} ≤-refl u) (mod2-id 8 h))  (signed-fits 7 u h)
  regB true  W16 nm u e h = okVar nm true 15 u 16 u true (+ 16) e h (trans (mod2-signed {16} {16} ≤-refl u) (mod2-id 16 h)) (signed-fits 15 u h)
  regB true  W32 nm u e h = okVar nm true 31 u 32 u true (+ 32) e h (trans (mod2-signed {32} {32} ≤-refl u) (mod2-id 32 h)) (signed-fits 31 u h)
  regB true  W64 nm u e h = okVar nm true 63 u 64 u true (+ 64) e h (trans (mod2-signed {64} {64} ≤-refl u) (mod2-id 64 h)) (signed-fits 63 u h)
  regB false W1  nm u e h = okVar nm false 7  u 1  u false (+ 1)  e (up h (le 1 8 tt)) (mod2-id 1 h)  (ufits W1 u h)
  regB false W8  nm u e h = okVar nm false 7  u 8  u false (+ 8)  e h (mod2-id 8 h)  (ufits W8 u h)
  regB false W16 nm u e h = okVar nm false 15 u 16 u false (+ 16) e h (mod2-id 16 h) (ufits W16 u h)
  regB false W32 nm u e h = okVar nm false 31 u 32 u false (+ 32) e h (mod2-id 32 h) (ufits W32 u h)
  regB false W64 nm u e h = okVar nm false 63 u 64 u false (+ 64) e h (mod2-id 64 h) (ufits W64 u h)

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
  -- its own common type), cut to n ≤ W bits: the IR's operator of n bits.
  module ModA (cop : COp) (op : ℤ → ℤ → ℤ)
              (L : ∀ n a b → mod2 n (op (+ mod2 n a) b) ≡ mod2 n (op a b))
              (R : ∀ n a b → mod2 n (op a (+ mod2 n b)) ≡ mod2 n (op a b))
              (W : ℕ)
              (pT : prom (suc j) (Ty false (+ W)) ≡ Ty false (+ W))
              (cT : common (Ty false (+ W)) (Ty false (+ W)) ≡ Ty false (+ W))
              (eb : ∀ A B → CS.evalBin cop A B ≡ CS.both cop A B)
              (tb : CS.tyBin cop (Ty false (+ W)) (Ty false (+ W)) ≡ Ty false (+ W))
              (ar : ∀ x y → CS.arith cop (Ty false (+ W)) x y ≡ just (conv (Ty false (+ W)) (op x y))) where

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
    X ya yb = conv TW (op (num TW (cast TW TW (cast TW TW ya))) (num TW (cast TW TW (cast TW TW yb))))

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

    ok-op : ∀ n va vb a b → n ℕ.≤ W → (oa : Ok n va a) (ob : Ok n vb b) →
            Ok n (mod2 n (op (+ va) (+ vb))) (MkP (EBin cop (ECast TW (pe a)) (ECast TW (pe b))) TW false (+ W))
    ok-op n va vb a b le oa ob =
      ok (trans (cong (λ U → CS.tyBin cop U U) pT) tb) (X (yOf a oa) (yOf b ob)) (ev a b oa ob)
         (trans (cong₂ (λ u w → mod2 n (+ mod2 W (op (+ u) (+ w)))) (collapse (zOf a oa)) (collapse (zOf b ob)))
         (trans (cut2 op L R le (zOf a oa) (zOf b ob))
                (cong₂ (λ u w → mod2 n (op (+ u) (+ w))) (zLow a oa) (zLow b ob))))
         (T-true (X (yOf a oa) (yOf b ob) ℕ.<ᵇ 2 ^ W) (<⇒<ᵇ (mod2-< W (op (num TW (cast TW TW (cast TW TW (yOf a oa)))) (num TW (cast TW TW (cast TW TW (yOf b ob))))))))
