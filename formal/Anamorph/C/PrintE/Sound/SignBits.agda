-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Word, compiled by agda2hs.)
--
-- Two's complement bits of numbers in a half range (plan 0.16, section 4,
-- C6b): a number from -2^k to 2^k, as a pattern of V > k bits, is its low
-- k bits and above them its sign, the same in every bit. &, | and ^ keep
-- that shape, so their result read as a signed number is in the same half
-- range, and its pattern at any width V > k is the operator's of theirs.
module Anamorph.C.PrintE.Sound.SignBits where

open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_; _∨_; _xor_)
import Data.Bool.Properties as BP
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_; _<_; _≤_; _∸_; _+_; _*_; z≤n; s≤s)
open import Data.Nat.DivMod using (m<n⇒m%n≡m; m≡m%n+[m/n]*n; [m+kn]%n≡m%n; m*n%n≡0; m*n/n≡m; +-distrib-/; m<n⇒m/n≡0)
import Data.Nat.Properties as ℕP
import Data.Integer.Properties as ℤP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂; subst; subst₂; sym)

open import Anamorph.Word using (mod2; shiftRℕ; signed; andN; orN; xorN)
open import Anamorph.Word.Laws using (mod2-id; mod2-<; signed-small; signed-big)
open import Anamorph.Word.Arith using (mod2--ʳ)
open import Anamorph.Word.Bits using (bitAt; bit-ext; andN-bit; orN-bit; xorN-bit; div-bit; mod-bit)
open import Anamorph.Word.BitLaws using (andN-idem; andN-0; andN-comm; orN-idem; orN-0; orN-comm; xorN-self; xorN-0; xorN-comm;
                                         bitAt-below; andN-<ˡ; orN-<; xorN-<)
open import Anamorph.C.PrintE.Sound.Arith using (SB; SB-sgn; sgnSB)
open import Anamorph.C.PrintE.Sound.Base using (fitsIn-; fitsIn+; fitsNeg; nn-fits)

-- ---------------------------------------------------------------------------
-- Division by 2^k

-- (r + q 2^k, r below 2^k: its low k bits r, the rest q)
modU : ∀ k r q → r < 2 ^ k → mod2 k (+ (r + q * 2 ^ k)) ≡ r
modU k r q h = trans ([m+kn]%n≡m%n r q (2 ^ k) ⦃ ℕP.m^n≢0 2 k ⦄) (m<n⇒m%n≡m ⦃ ℕP.m^n≢0 2 k ⦄ h)

divU : ∀ k r q → r < 2 ^ k → shiftRℕ (r + q * 2 ^ k) k ≡ q
divU k r q h =
  trans (+-distrib-/ r (q * 2 ^ k) ⦃ ℕP.m^n≢0 2 k ⦄
           (subst₂ (λ a b → a + b < 2 ^ k) (sym (m<n⇒m%n≡m ⦃ ℕP.m^n≢0 2 k ⦄ h)) (sym (m*n%n≡0 q (2 ^ k) ⦃ ℕP.m^n≢0 2 k ⦄))
                   (subst (_< 2 ^ k) (sym (ℕP.+-identityʳ r)) h)))
        (cong₂ _+_ (m<n⇒m/n≡0 ⦃ ℕP.m^n≢0 2 k ⦄ h) (m*n/n≡m q (2 ^ k) ⦃ ℕP.m^n≢0 2 k ⦄))

-- (any number: its low k bits, and the rest)
splitK : ∀ k N → N ≡ mod2 k (+ N) + shiftRℕ N k * 2 ^ k
splitK k N = m≡m%n+[m/n]*n N (2 ^ k) ⦃ ℕP.m^n≢0 2 k ⦄

-- ---------------------------------------------------------------------------
-- The ones above bit k: e + 1 of them, or none

Q : ℕ → Bool → ℕ
Q e true  = 2 ^ suc e ∸ 1
Q e false = 0

-- (2^(k+e+1) is 2^(e+1) 2^k, the ones above k all but its low 2^k)
pv : ∀ k e → 2 ^ (k + suc e) ≡ 2 ^ suc e * 2 ^ k
pv k e = trans (ℕP.^-distribˡ-+-* 2 k (suc e)) (ℕP.*-comm (2 ^ k) (2 ^ suc e))

qk : ∀ k e → (2 ^ suc e ∸ 1) * 2 ^ k ≡ 2 ^ (k + suc e) ∸ 2 ^ k
qk k e = trans (ℕP.*-distribʳ-∸ (2 ^ k) (2 ^ suc e) 1) (cong₂ _∸_ (sym (pv k e)) (ℕP.*-identityˡ (2 ^ k)))

kV : ∀ k e → 2 ^ k ≤ 2 ^ (k + suc e)
kV k e = ℕP.^-monoʳ-≤ 2 (ℕP.m≤m+n k (suc e))

-- (a - s and M - a together: M - s)
subs : ∀ s a M → s ≤ a → a ≤ M → (a ∸ s) + (M ∸ a) ≡ M ∸ s
subs s a M sa aM =
  sym (trans (cong (_∸ s) (sym (ℕP.m+[n∸m]≡n aM)))
      (trans (cong (_∸ s) (ℕP.+-comm a (M ∸ a)))
      (trans (ℕP.+-∸-assoc (M ∸ a) sa)
             (ℕP.+-comm (M ∸ a) (a ∸ s)))))

-- (2^V is 0 as a pattern of V bits)
modSelf : ∀ V → mod2 V (+ (2 ^ V)) ≡ 0
modSelf V = trans (cong (λ q → mod2 V (+ q)) (sym (ℕP.*-identityˡ (2 ^ V)))) (m*n%n≡0 1 (2 ^ V) ⦃ ℕP.m^n≢0 2 V ⦄)

-- A negative number -s, 0 < s ≤ 2^V, as a pattern of V bits: 2^V - s.
negEq : ∀ V s → 0 < s → s ≤ 2 ^ V → + (2 ^ V ∸ s) ℤ.- + (2 ^ V) ≡ ℤ.- (+ s)
negEq V s h le =
  trans (ℤP.[+m]-[+n]≡m⊖n (2 ^ V ∸ s) (2 ^ V))
  (trans (ℤP.⊖-< (ℕP.∸-monoʳ-< {o = 0} h le))
         (cong (λ q → ℤ.- (+ q)) (ℕP.m∸[m∸n]≡n le)))

negMod : ∀ V s → 0 < s → s ≤ 2 ^ V → mod2 V (ℤ.- (+ s)) ≡ 2 ^ V ∸ s
negMod V s h le =
  trans (cong (mod2 V) (sym (negEq V s h le)))
  (trans (sym (mod2--ʳ V (+ (2 ^ V ∸ s)) (+ (2 ^ V))))
  (trans (cong (λ q → mod2 V (+ (2 ^ V ∸ s) ℤ.- + q)) (modSelf V))
  (trans (cong (mod2 V) (ℤP.+-identityʳ (+ (2 ^ V ∸ s))))
         (mod2-id V (ℕP.∸-monoʳ-< {o = 0} h le)))))

-- ---------------------------------------------------------------------------
-- A half range's patterns

-- (whether negative)
neg : ℤ → Bool
neg (+ _)    = false
neg -[1+ _ ] = true

-- (the high part, in place)
hiEq : ∀ k e s → s ≤ 2 ^ k → 2 ^ (k + suc e) ∸ s ≡ (2 ^ k ∸ s) + Q e true * 2 ^ k
hiEq k e s le = sym (trans (cong (λ q → (2 ^ k ∸ s) + q) (qk k e)) (subs s (2 ^ k) (2 ^ (k + suc e)) le (kV k e)))

-- (one not negative)
patP : ∀ k e a → a < 2 ^ k → mod2 (k + suc e) (+ a) ≡ mod2 k (+ a) + Q e false * 2 ^ k
patP k e a h = trans (mod2-id (k + suc e) (ℕP.<-≤-trans h (kV k e))) (sym (trans (ℕP.+-identityʳ (mod2 k (+ a))) (mod2-id k h)))

-- (a negative one)
patN : ∀ k e a → suc a ≤ 2 ^ k → mod2 (k + suc e) -[1+ a ] ≡ mod2 k -[1+ a ] + Q e true * 2 ^ k
patN k e a le =
  trans (negMod (k + suc e) (suc a) (s≤s z≤n) (ℕP.≤-trans le (kV k e)))
  (trans (hiEq k e (suc a) le)
         (cong (λ q → q + Q e true * 2 ^ k) (sym (negMod k (suc a) (s≤s z≤n) le))))

-- A number of the half range of k bits as a pattern of k + e + 1: its low
-- k bits, its sign above.
patV : ∀ k e x → SB k x → mod2 (k + suc e) x ≡ mod2 k x + Q e (neg x) * 2 ^ k
patV k e (+ a) s = patP k e a (fitsIn+ k a (SB-sgn (suc k) (+ a) s))
patV k e -[1+ a ] s = patN k e a (fitsIn- k a (SB-sgn (suc k) -[1+ a ] s))

-- (its low k bits below 2^k)
lowLt : ∀ k x → mod2 k x < 2 ^ k
lowLt k x = mod2-< k x

-- ---------------------------------------------------------------------------
-- A bitwise operator on such patterns

-- (a bitwise operator: each bit of the result by those bits)
record BitOp : Set where
  constructor bitOp
  field
    bop  : ℕ → ℕ → ℕ
    f    : Bool → Bool → Bool
    bbit : ∀ m n i → bitAt (bop m n) i ≡ f (bitAt m i) (bitAt n i)
    bd   : ∀ W x y → x < 2 ^ W → y < 2 ^ W → bop x y < 2 ^ W
    qc   : ∀ e c1 c2 → bop (Q e c1) (Q e c2) ≡ Q e (f c1 c2)

module OnPat (B : BitOp) where
  open BitOp B

  -- (the high parts: the operator of theirs)
  hiOp : ∀ k P1 P2 → shiftRℕ (bop P1 P2) k ≡ bop (shiftRℕ P1 k) (shiftRℕ P2 k)
  hiOp k P1 P2 = bit-ext _ _ (λ j →
    trans (div-bit k (bop P1 P2) j)
    (trans (bbit P1 P2 (k + j))
    (trans (cong₂ f (sym (div-bit k P1 j)) (sym (div-bit k P2 j)))
           (sym (bbit (shiftRℕ P1 k) (shiftRℕ P2 k) j)))))

  -- (the low k bits: the operator of theirs)
  loSel : ∀ k P1 P2 i → ∀ c → (i ℕ.<ᵇ k) ≡ c →
          (f (bitAt P1 i) (bitAt P2 i) ∧ c) ≡ bitAt (bop (mod2 k (+ P1)) (mod2 k (+ P2))) i
  loSel k P1 P2 i true  e =
    trans (BP.∧-identityʳ _)
    (trans (cong₂ f (sym (trans (mod-bit k P1 i) (trans (cong (bitAt P1 i ∧_) e) (BP.∧-identityʳ _)))) (sym (trans (mod-bit k P2 i) (trans (cong (bitAt P2 i ∧_) e) (BP.∧-identityʳ _)))))
           (sym (bbit (mod2 k (+ P1)) (mod2 k (+ P2)) i)))
  loSel k P1 P2 i false e =
    trans (BP.∧-zeroʳ _) (sym (bitAt-below k _ i (bd k _ _ (mod2-< k (+ P1)) (mod2-< k (+ P2))) e))

  loOp : ∀ k P1 P2 → mod2 k (+ bop P1 P2) ≡ bop (mod2 k (+ P1)) (mod2 k (+ P2))
  loOp k P1 P2 = bit-ext _ _ (λ i → trans (mod-bit k (bop P1 P2) i) (trans (cong (_∧ (i ℕ.<ᵇ k)) (bbit P1 P2 i)) (loSel k P1 P2 i (i ℕ.<ᵇ k) refl)))

  -- So: of r1 + Q c1 2^k and r2 + Q c2 2^k, the operator of the low parts,
  -- and of the signs above.
  bopV : ∀ k e r1 r2 c1 c2 → r1 < 2 ^ k → r2 < 2 ^ k →
         bop (r1 + Q e c1 * 2 ^ k) (r2 + Q e c2 * 2 ^ k) ≡ bop r1 r2 + Q e (f c1 c2) * 2 ^ k
  bopV k e r1 r2 c1 c2 h1 h2 =
    trans (splitK k (bop (r1 + Q e c1 * 2 ^ k) (r2 + Q e c2 * 2 ^ k)))
          (cong₂ (λ u v → u + v * 2 ^ k)
                 (trans (loOp k _ _) (cong₂ bop (modU k r1 (Q e c1) h1) (modU k r2 (Q e c2) h2)))
                 (trans (hiOp k _ _) (trans (cong₂ bop (divU k r1 (Q e c1) h1) (divU k r2 (Q e c2) h2)) (qc e c1 c2))))

-- ---------------------------------------------------------------------------
-- Read as a signed number

-- (the number of a low part r and a sign c)
zOf : ℕ → ℕ → Bool → ℤ
zOf k r true  = + r ℤ.- + (2 ^ k)
zOf k r false = + r

-- (a + b less b + c is a less c)
cancel : ∀ a b c → (a ℤ.+ b) ℤ.- (b ℤ.+ c) ≡ a ℤ.- c
cancel a b c =
  trans (cong (λ q → (a ℤ.+ b) ℤ.+ q) (ℤP.neg-distrib-+ b c))
  (trans (ℤP.+-assoc a b (ℤ.- b ℤ.+ ℤ.- c))
  (cong (λ q → a ℤ.+ q) (trans (sym (ℤP.+-assoc b (ℤ.- b) (ℤ.- c)))
                        (trans (cong (λ q → q ℤ.+ ℤ.- c) (ℤP.+-inverseʳ b)) (ℤP.+-identityˡ (ℤ.- c))))))

-- (2^(k+e) is at most the ones above k)
halfLe : ∀ k e → 2 ^ (k + e) ≤ Q e true * 2 ^ k
halfLe k e =
  subst (_≤ Q e true * 2 ^ k) (sym (trans (ℕP.^-distribˡ-+-* 2 k e) (ℕP.*-comm (2 ^ k) (2 ^ e))))
        (ℕP.*-monoˡ-≤ (2 ^ k) (subst (2 ^ e ≤_) (sym (ℕP.+-∸-assoc (2 ^ e) {2 ^ e ℕ.+ 0} {1} (ℕP.≤-trans (ℕP.m^n>0 2 e) (ℕP.m≤m+n (2 ^ e) 0))))
                                     (ℕP.m≤m+n (2 ^ e) _)))

sgnRead : ∀ k e r c → r < 2 ^ k → signed (k + suc e) (r + Q e c * 2 ^ k) ≡ zOf k r c
sgnRead k e r false h =
  trans (cong (signed (k + suc e)) (ℕP.+-identityʳ r))
        (signed-small (k + suc e) r (subst (λ q → r < 2 ^ q) (sym (cong (_∸ 1) (ℕP.+-suc k e)))
                                          (ℕP.<-≤-trans h (ℕP.^-monoʳ-≤ 2 (ℕP.m≤m+n k e)))))
sgnRead k e r true h =
  trans (signed-big (k + suc e) (r + Q e true * 2 ^ k)
           (subst (λ q → 2 ^ q ≤ r + Q e true * 2 ^ k) (sym (cong (_∸ 1) (ℕP.+-suc k e)))
                  (ℕP.≤-trans (halfLe k e) (ℕP.m≤n+m (Q e true * 2 ^ k) r))))
  (trans (cong₂ (λ u v → u ℤ.- + v) (ℤP.pos-+ r (Q e true * 2 ^ k))
                (trans (sym (ℕP.m∸n+n≡m (kV k e))) (cong (λ q → q + 2 ^ k) (sym (qk k e)))))
  (trans (cong (λ q → (+ r ℤ.+ + (Q e true * 2 ^ k)) ℤ.- q) (ℤP.pos-+ (Q e true * 2 ^ k) (2 ^ k)))
         (cancel (+ r) (+ (Q e true * 2 ^ k)) (+ (2 ^ k)))))

-- That number, as a pattern of any k + e' + 1 bits: r below the sign.
zPat : ∀ k e r c → r < 2 ^ k → mod2 (k + suc e) (zOf k r c) ≡ r + Q e c * 2 ^ k
zPat k e r false h = trans (mod2-id (k + suc e) (ℕP.<-≤-trans h (kV k e))) (sym (ℕP.+-identityʳ r))
zPat k e r true h =
  trans (cong (mod2 (k + suc e)) (trans (ℤP.[+m]-[+n]≡m⊖n r (2 ^ k)) (ℤP.⊖-< h)))
  (trans (negMod (k + suc e) (2 ^ k ∸ r) (ℕP.m<n⇒0<n∸m h) (ℕP.≤-trans (ℕP.m∸n≤m (2 ^ k) r) (kV k e)))
  (trans (hiEq k e (2 ^ k ∸ r) (ℕP.m∸n≤m (2 ^ k) r))
         (trans (cong (λ q → q + Q e true * 2 ^ k) (ℕP.m∸[m∸n]≡n (ℕP.<⇒≤ h))) refl)))

-- (and in the half range)
negS : ∀ k s → 0 < s → s ≤ 2 ^ k → SB k (ℤ.- (+ s))
negS k (suc s) _ le = sgnSB (suc k) -[1+ s ] (fitsNeg k s le)

zSB : ∀ k r c → r < 2 ^ k → SB k (zOf k r c)
zSB k r false h = sgnSB (suc k) (+ r) (nn-fits true k r h)
zSB k r true  h =
  subst (SB k) (sym (trans (ℤP.[+m]-[+n]≡m⊖n r (2 ^ k)) (ℤP.⊖-< h)))
        (negS k (2 ^ k ∸ r) (ℕP.m<n⇒0<n∸m h) (ℕP.m∸n≤m (2 ^ k) r))
