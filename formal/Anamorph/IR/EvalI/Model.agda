-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it imports Anamorph.IR.EvalI; formal/check.sh refuses what
-- --safe would.)
--
-- The evaluator that runs gives what the model gives (plan 0.16, section
-- 2): on every typed expression, Anamorph.IR.EvalI's evalI, on a machine
-- that answers as the model's machine does, is Anamorph.IR.Eval's eval, the
-- natural numbers read as integers. So what is proved about the model holds
-- of the compiled code, the primitives of Anamorph.Prim being GHC's
-- (formal/agda2hs.yaml, assumed).
--
-- Written without with or rewrite (Once's docs/performance-patterns.md):
-- each case of a Maybe or a Bool is a lemma over a variable.
module Anamorph.IR.EvalI.Model where

open import Data.Bool.Base as B using (Bool; true; false; T; if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
open import Data.Integer.DivMod using (_/ℕ_; _%ℕ_; a≡a%ℕn+[a/ℕn]*n)
import Data.Integer.Properties as ℤP
open import Data.List.Base as L using (List; []; _∷_; upTo; foldr)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; map)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_; _<_; _≤_; _<ᵇ_; _≤ᵇ_; _≡ᵇ_; s≤s; z≤n)
open import Data.Nat.DivMod using (m*n/n≡m)
open import Data.Nat.Properties as ℕP using (m^n≢0; *-comm)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

import Haskell.Prim as H
open import Haskell.Prim using () renaming (if_then_else_ to hif_then_else_)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Bool as HB

open import Anamorph.IR.Expr
open import Anamorph.IR.Typing
open import Anamorph.IR.Eval
open import Anamorph.IR.EvalI
open import Anamorph.IR.Range using (widthOf-sound; range)
open import Anamorph.Prim
open import Anamorph.Word
open import Anamorph.Word.Laws using (mod2-id)

-- ---------------------------------------------------------------------------
-- The model's results, as the compiled code's

hs : Maybe ℕ → HM.Maybe ℤ
hs nothing  = HM.Nothing
hs (just x) = HM.Just (+ x)

hsB : Maybe Bool → HM.Maybe Bool
hsB nothing  = HM.Nothing
hsB (just b) = HM.Just b

-- What it takes of the two machines: they answer alike.
record Corresponds (M : Machine) (MI : MachineI) : Set where
  field
    reg-ok     : ∀ s → regI MI s ≡ Machine.reg M s
    byte-ok    : ∀ n → byteI MI (+ n) ≡ Machine.byte M n
    -- the evaluator's loads are of bytes: a machine of 8-bit cells (the
    -- fold evaluates closed expressions only, which load nothing:
    -- Anamorph.IR.EvalI.Closed compares a machine of any cell with its
    -- twin of bytes)
    cell-8     : Machine.cellP M ≡ 7
    fpArith-ok : ∀ o w x y → fpArithI MI o (+ w) (+ x) (+ y) ≡ hs (Machine.fpArith M o w x y)
    fpRel-ok   : ∀ o w x y → fpRelI MI o (+ w) (+ x) (+ y) ≡ hsB (Machine.fpRel M o w x y)
    fpFun-ok   : ∀ o x → fpFunI MI o (+ x) ≡ hs (Machine.fpFun M o x)

-- ---------------------------------------------------------------------------
-- Booleans

not-same : ∀ b → HB.not b ≡ B.not b
not-same true  = refl
not-same false = refl

-- x < m is not m ≤ x.
<ᵇ-suc : ∀ m x → (m <ᵇ suc x) ≡ (m ≤ᵇ x)
<ᵇ-suc zero    x = refl
<ᵇ-suc (suc m) x = refl

<ᵇ-not : ∀ x m → (x <ᵇ m) ≡ B.not (m ≤ᵇ x)
<ᵇ-not x       zero    = refl
<ᵇ-not zero    (suc m) = refl
<ᵇ-not (suc x) (suc m) = trans (<ᵇ-not x m) (cong B.not (sym (<ᵇ-suc m x)))

-- An agda2hs if on b is a standard one on its opposite.
ifflip : ∀ {A : Set} (a b : Bool) {p q : A} → a ≡ B.not b →
         (hif b then p else q) ≡ (if a then q else p)
ifflip false true  refl = refl
ifflip true  false refl = refl

-- ---------------------------------------------------------------------------
-- Division and reduction by a power of two

pow2-pos : ∀ n → ℕ.NonZero (2 ^ n)
pow2-pos n = m^n≢0 2 n

divI-pos : ∀ z d .⦃ _ : ℕ.NonZero d ⦄ → divI z (+ d) ≡ (z /ℕ d)
divI-pos z (suc d) = refl

-- (r + t) - t is r.
+-−-cancel : ∀ r t → (r ℤ.+ t) ℤ.- t ≡ r
+-−-cancel r t =
  trans (ℤP.+-assoc r t (ℤ.- t))
        (trans (cong (λ s → r ℤ.+ s) (ℤP.+-inverseʳ t)) (ℤP.+-identityʳ r))

modI-pos : ∀ z d .⦃ _ : ℕ.NonZero d ⦄ → modI z (+ d) ≡ + (z %ℕ d)
modI-pos z d =
  trans (cong (λ t → t ℤ.- (+ d) ℤ.* divI z (+ d)) (a≡a%ℕn+[a/ℕn]*n z d))
  (trans (cong (λ t → (+ (z %ℕ d) ℤ.+ (z /ℕ d) ℤ.* + d) ℤ.- (+ d) ℤ.* t) (divI-pos z d))
  (trans (cong (λ t → (+ (z %ℕ d) ℤ.+ (z /ℕ d) ℤ.* + d) ℤ.- t) (ℤP.*-comm (+ d) (z /ℕ d)))
         (+-−-cancel (+ (z %ℕ d)) ((z /ℕ d) ℤ.* + d))))

mod2I-ok : ∀ n z → mod2I (+ n) z ≡ + mod2 n z
mod2I-ok n z = modI-pos z (2 ^ n) ⦃ pow2-pos n ⦄

bitsI-ok : ∀ w → bitsI w ≡ + bits w
bitsI-ok W1  = refl
bitsI-ok W8  = refl
bitsI-ok W16 = refl
bitsI-ok W32 = refl
bitsI-ok W64 = refl

mod2I-okW : ∀ w z → mod2I (bitsI w) z ≡ + mod2 (bits w) z
mod2I-okW w z = trans (cong (λ b → mod2I b z) (bitsI-ok w)) (mod2I-ok (bits w) z)

-- z / 2^n, of Prim and of the model.
divI-pow2 : ∀ z n → divI z (pow2 (+ n)) ≡ shiftRℤ z n
divI-pow2 z n = divI-pos z (2 ^ n) ⦃ pow2-pos n ⦄

-- ---------------------------------------------------------------------------
-- Reading as signed

half : ∀ k → 2 ^ suc k ℕ./ 2 ≡ 2 ^ k
half k = trans (cong (ℕ._/ 2) (*-comm 2 (2 ^ k))) (m*n/n≡m (2 ^ k) 2)

signedOf-ok : ∀ k x → signedOf (+ 2 ^ suc k) (+ x) ≡ signed (suc k) x
signedOf-ok k x =
  trans (cong (λ t → hif (t ≤ᵇ x) then (+ x ℤ.- + 2 ^ suc k) else (+ x)) (half k))
        (ifflip (x <ᵇ 2 ^ k) (2 ^ k ≤ᵇ x) (<ᵇ-not x (2 ^ k)))

signedI-ok : ∀ k x → x < 2 ^ suc k → signedI (+ suc k) (+ x) ≡ signed (suc k) x
signedI-ok k x x< =
  trans (cong (signedOf (+ 2 ^ suc k)) (trans (mod2I-ok (suc k) (+ x)) (cong +_ (mod2-id (suc k) x<))))
        (signedOf-ok k x)

signedI-okW : ∀ w x → x < 2 ^ bits w → signedI (bitsI w) (+ x) ≡ signed (bits w) x
signedI-okW W1  x x< = signedI-ok 0 x x<
signedI-okW W8  x x< = signedI-ok 7 x x<
signedI-okW W16 x x< = signedI-ok 15 x x<
signedI-okW W32 x x< = signedI-ok 31 x x<
signedI-okW W64 x x< = signedI-ok 63 x x<

-- ---------------------------------------------------------------------------
-- Maybe

bind-hs : ∀ (m : Maybe ℕ) (f : ℤ → HM.Maybe ℤ) (g : ℕ → Maybe ℕ) →
          (∀ x → m ≡ just x → f (+ x) ≡ hs (g x)) → bindJ (hs m) f ≡ hs (m >>= g)
bind-hs nothing  f g h = refl
bind-hs (just x) f g h = h x refl

map-hs : ∀ (m : Maybe ℕ) (f : ℤ → ℤ) (g : ℕ → ℕ) →
         (∀ x → m ≡ just x → f (+ x) ≡ + g x) → mapJ f (hs m) ≡ hs (map g m)
map-hs nothing  f g h = refl
map-hs (just x) f g h = cong HM.Just (h x refl)

-- ---------------------------------------------------------------------------
-- The operators

-- Unsigned division (quot and rem of naturals are / and %).
udiv-ok : ∀ w x y → udivI quotI (bitsI w) (+ x) (+ y) ≡ hs (udiv (bits w) x y)
udiv-ok w x zero    = refl
udiv-ok w x (suc y) =
  cong HM.Just (trans (cong (mod2I (bitsI w)) (ℤP.+◃n≡+n (x ℕ./ suc y))) (mod2I-okW w (+ (x ℕ./ suc y))))

umod-ok : ∀ w x y → udivI remI (bitsI w) (+ x) (+ y) ≡ hs (umod (bits w) x y)
umod-ok w x zero    = refl
umod-ok w x (suc y) =
  cong HM.Just (trans (cong (mod2I (bitsI w)) (ℤP.+◃n≡+n (x ℕ.% suc y))) (mod2I-okW w (+ (x ℕ.% suc y))))

-- The most negative value, -2^k: Prim's test and the model's.
isMinD : ℕ → ℤ → Bool
isMinD d (+ _)    = false
isMinD d -[1+ n ] = suc n ≡ᵇ d

isMin-D : ∀ k p → isMin (suc k) p ≡ isMinD (2 ^ k) p
isMin-D k (+ _)    = refl
isMin-D k -[1+ n ] = refl

minEq : ∀ d j → d ≡ suc j → ∀ p → eqI p (negI (+ d)) ≡ isMinD d p
minEq .(suc j) j refl (+ _)    = refl
minEq .(suc j) j refl -[1+ n ] = refl

pow2-suc : ∀ k → 2 ^ k ≡ suc (ℕ.pred (2 ^ k))
pow2-suc k = sym (ℕP.suc-pred (2 ^ k) ⦃ pow2-pos k ⦄)

ifNothing : ∀ (b : Bool) (z : ℤ) (v : ℕ) → z ≡ + v →
            (hif b then HM.Nothing else HM.Just z) ≡ hs (if b then nothing else just v)
ifNothing true  z v eq = refl
ifNothing false z v eq = cong HM.Just eq

sdivOf-ok : ∀ f k p q → sdivOfI f (+ suc k) p q ≡ hs (sdivOf f (suc k) p q)
sdivOf-ok f k p (+ zero)        = refl
sdivOf-ok f k p (+ suc q)       = cong HM.Just (mod2I-ok (suc k) (f p (+ suc q)))
sdivOf-ok f k p -[1+ suc q ]    = cong HM.Just (mod2I-ok (suc k) (f p -[1+ suc q ]))
sdivOf-ok f k p -[1+ zero ]     =
  trans (cong (λ b → hif b then HM.Nothing else HM.Just (mod2I (+ suc k) (f p -[1+ zero ])))
              (trans (minEq (2 ^ k) (ℕ.pred (2 ^ k)) (pow2-suc k) p) (sym (isMin-D k p))))
        (ifNothing (isMin (suc k) p) _ _ (mod2I-ok (suc k) (f p -[1+ zero ])))

sdivOf-okW : ∀ f w p q → sdivOfI f (bitsI w) p q ≡ hs (sdivOf f (bits w) p q)
sdivOf-okW f W1  = sdivOf-ok f 0
sdivOf-okW f W8  = sdivOf-ok f 7
sdivOf-okW f W16 = sdivOf-ok f 15
sdivOf-okW f W32 = sdivOf-ok f 31
sdivOf-okW f W64 = sdivOf-ok f 63

sdiv-ok : ∀ f w x y → x < 2 ^ bits w → y < 2 ^ bits w →
          sdivOfI f (bitsI w) (signedI (bitsI w) (+ x)) (signedI (bitsI w) (+ y)) ≡ hs (sdivBy f (bits w) x y)
sdiv-ok f w x y x< y< =
  trans (cong₂ (sdivOfI f (bitsI w)) (signedI-okW w x x<) (signedI-okW w y y<))
        (sdivOf-okW f w (signed (bits w) x) (signed (bits w) y))

mulhi-ok : ∀ w z → okI (bitsI w) (divI z (pow2 (bitsI w))) ≡ HM.Just (+ mod2 (bits w) (shiftRℤ z (bits w)))
mulhi-ok w z =
  cong HM.Just (trans (cong (λ b → mod2I b (divI z (pow2 b))) (bitsI-ok w))
                      (trans (cong (mod2I (+ bits w)) (divI-pow2 z (bits w))) (mod2I-ok (bits w) (shiftRℤ z (bits w)))))

-- An if over two results that are naturals read as integers.
if-pos : ∀ (b : Bool) {zi zj : ℤ} {v u : ℕ} → zi ≡ + v → zj ≡ + u →
         (if b then zi else zj) ≡ + (if b then v else u)
if-pos true  ei ej = ei
if-pos false ei ej = ej

T⇒≡ : ∀ {b} → T b → b ≡ true
T⇒≡ {true} _ = refl

≡⇒T : ∀ {b} → b ≡ true → T b
≡⇒T refl = tt

-- Prim's min of naturals, and the model's choice of a shift count.
minPick : ∀ k n (a c : Bool) → (k <ᵇ n) ≡ a → (k ≤ᵇ n) ≡ c →
          (if c then + k else + n) ≡ + (if a then k else n)
minPick k n true  true  ea ec = refl
minPick k n true  false ea ec =
  ⊥-elim (subst T ec (ℕP.≤⇒≤ᵇ (ℕP.<⇒≤ (ℕP.<ᵇ⇒< k n (≡⇒T ea)))))
minPick k n false true  ea ec =
  cong +_ (ℕP.≤-antisym (ℕP.≤ᵇ⇒≤ k n (≡⇒T ec))
                         (ℕP.≮⇒≥ (λ k<n → subst T ea (ℕP.<⇒<ᵇ k<n))))
minPick k n false false ea ec = refl

minI-pos : ∀ k n → minI (+ k) (+ n) ≡ + (if k <ᵇ n then k else n)
minI-pos k n = minPick k n (k <ᵇ n) (k ≤ᵇ n) refl refl

-- Prim's min and max are the standard library's.
minPick′ : ∀ a b (c : Bool) → (a ℤ.≤ᵇ b) ≡ c → (if c then a else b) ≡ a ℤ.⊓ b
minPick′ a b true  ec = sym (ℤP.i≤j⇒i⊓j≡i (ℤP.≤ᵇ⇒≤ (≡⇒T ec)))
minPick′ a b false ec =
  sym (ℤP.i≥j⇒i⊓j≡j (ℤP.<⇒≤ (ℤP.≰⇒> (λ a≤b → subst T ec (ℤP.≤⇒≤ᵇ a≤b)))))

maxPick′ : ∀ a b (c : Bool) → (a ℤ.≤ᵇ b) ≡ c → (if c then b else a) ≡ a ℤ.⊔ b
maxPick′ a b true  ec = sym (ℤP.i≤j⇒i⊔j≡j (ℤP.≤ᵇ⇒≤ (≡⇒T ec)))
maxPick′ a b false ec =
  sym (ℤP.i≥j⇒i⊔j≡i (ℤP.<⇒≤ (ℤP.≰⇒> (λ a≤b → subst T ec (ℤP.≤⇒≤ᵇ a≤b)))))

minI-⊓ : ∀ a b → minI a b ≡ a ℤ.⊓ b
minI-⊓ a b = minPick′ a b (a ℤ.≤ᵇ b) refl

maxI-⊔ : ∀ a b → maxI a b ≡ a ℤ.⊔ b
maxI-⊔ a b = maxPick′ a b (a ℤ.≤ᵇ b) refl

shl-ok : ∀ n x k → shOpI Shl (+ n) (+ x) (+ k) ≡ + shl n x k
shl-ok n x k =
  trans (ifflip (k <ᵇ n) (n ≤ᵇ k) (<ᵇ-not k n))
        (if-pos (k <ᵇ n) (trans (cong (mod2I (+ n)) (sym (ℤP.pos-* x (2 ^ k)))) (mod2I-ok n (+ (x ℕ.* 2 ^ k)))) refl)

shr-ok : ∀ n x k → shOpI Shr (+ n) (+ x) (+ k) ≡ + shr n x k
shr-ok n x k =
  trans (ifflip (k <ᵇ n) (n ≤ᵇ k) (<ᵇ-not k n))
        (if-pos (k <ᵇ n) (divI-pow2 (+ x) k) refl)

sar-ok : ∀ w x k → x < 2 ^ bits w → shOpI Sar (bitsI w) (+ x) (+ k) ≡ + sar (bits w) x k
sar-ok w x k x< =
  trans (cong (λ s → mod2I (bitsI w) (divI s (pow2 (minI (+ k) (bitsI w))))) (signedI-okW w x x<))
  (trans (cong (λ b → mod2I b (divI (signed (bits w) x) (pow2 (minI (+ k) b)))) (bitsI-ok w))
  (trans (cong (λ j → mod2I (+ bits w) (divI (signed (bits w) x) (pow2 j))) (minI-pos k (bits w)))
  (trans (cong (mod2I (+ bits w)) (divI-pow2 (signed (bits w) x) (if k <ᵇ bits w then k else bits w)))
         (mod2I-ok (bits w) (shiftRℤ (signed (bits w) x) (if k <ᵇ bits w then k else bits w))))))

-- Saturation to 32 bits (the bounds are the model's own terms).
sat32-ok : ∀ w x → x < 2 ^ bits w →
           mod2I (bitsI w) (maxI (ℤ.- + 2147483648) (minI (+ 2147483647) (signedI (bitsI w) (+ x)))) ≡ + sat32 (bits w) x
sat32-ok w x x< =
  trans (cong (λ t → mod2I (bitsI w) (maxI (ℤ.- + 2147483648) (minI (+ 2147483647) t))) (signedI-okW w x x<))
  (trans (cong (λ t → mod2I (bitsI w) (maxI (ℤ.- + 2147483648) t)) (minI-⊓ (+ 2147483647) (signed (bits w) x)))
  (trans (cong (mod2I (bitsI w)) (maxI-⊔ (ℤ.- + 2147483648) ((+ 2147483647) ℤ.⊓ signed (bits w) x)))
         (mod2I-okW w ((ℤ.- + 2147483648) ℤ.⊔ ((+ 2147483647) ℤ.⊓ signed (bits w) x)))))

module _ (M : Machine) (MI : MachineI) (C : Corresponds M MI) where
  open Machine M
  open Meaning M
  open Corresponds C

  bool-ok : ∀ b → boolI b ≡ + bool b
  bool-ok true  = refl
  bool-ok false = refl

  mapB-hs : ∀ (r : Maybe Bool) {ri : HM.Maybe Bool} → ri ≡ hsB r → mapJ boolI ri ≡ hs (map bool r)
  mapB-hs nothing  refl = refl
  mapB-hs (just b) refl = cong HM.Just (bool-ok b)

  binOp-ok : ∀ o w x y → x < 2 ^ bits w → y < 2 ^ bits w →
             binOpI MI o (bitsI w) (+ x) (+ y) ≡ hs (binOp o (bits w) x y)
  binOp-ok Add    w x y _ _ = cong HM.Just (mod2I-okW w (+ x ℤ.+ + y))
  binOp-ok Sub    w x y _ _ = cong HM.Just (mod2I-okW w (+ x ℤ.- + y))
  binOp-ok Mul    w x y _ _ = cong HM.Just (mod2I-okW w (+ x ℤ.* + y))
  binOp-ok And    w x y _ _ = cong HM.Just (mod2I-okW w (+ andN x y))
  binOp-ok Or     w x y _ _ = cong HM.Just (mod2I-okW w (+ orN x y))
  binOp-ok Xor    w x y _ _ = cong HM.Just (mod2I-okW w (+ xorN x y))
  binOp-ok UDiv   w x y _ _ = udiv-ok w x y
  binOp-ok UMod   w x y _ _ = umod-ok w x y
  binOp-ok SDiv   w x y x< y< = sdiv-ok quotI w x y x< y<
  binOp-ok SMod   w x y x< y< = sdiv-ok remI w x y x< y<
  binOp-ok UMulHi w x y _ _ = mulhi-ok w (+ x ℤ.* + y)
  binOp-ok SMulHi w x y x< y< =
    trans (cong₂ (λ p q → okI (bitsI w) (divI (p ℤ.* q) (pow2 (bitsI w)))) (signedI-okW w x x<) (signedI-okW w y y<))
          (mulhi-ok w (signed (bits w) x ℤ.* signed (bits w) y))
  binOp-ok (Fp o) w x y _ _ = trans (cong (λ b → fpArithI MI o b (+ x) (+ y)) (bitsI-ok w)) (fpArith-ok o (bits w) x y)

  -- The second operand of LAnd, LOr, given the first's value; Not; a choice.
  nz-ok : ∀ y → boolI (nonzeroI (+ y)) ≡ + bool (nonzero y)
  nz-ok zero    = refl
  nz-ok (suc y) = refl

  not-ok : ∀ x → boolI (eqI (+ x) (+ 0)) ≡ + bool (x ≡ᵇ 0)
  not-ok zero    = refl
  not-ok (suc x) = refl

  andThen-ok : ∀ x {b} → evalI MI b ≡ hs (eval b) →
               andThen (+ x) (evalI MI b) ≡ hs (if nonzero x then map (λ y → bool (nonzero y)) (eval b) else just 0)
  andThen-ok zero    ib = refl
  andThen-ok (suc x) {b} ib =
    trans (cong (mapJ (λ y → boolI (nonzeroI y))) ib)
          (map-hs (eval b) (λ y → boolI (nonzeroI y)) (λ y → bool (nonzero y)) (λ y _ → nz-ok y))

  orElse-ok : ∀ x {b} → evalI MI b ≡ hs (eval b) →
              orElse (+ x) (evalI MI b) ≡ hs (if nonzero x then just 1 else map (λ y → bool (nonzero y)) (eval b))
  orElse-ok zero {b} ib =
    trans (cong (mapJ (λ y → boolI (nonzeroI y))) ib)
          (map-hs (eval b) (λ y → boolI (nonzeroI y)) (λ y → bool (nonzero y)) (λ y _ → nz-ok y))
  orElse-ok (suc x) ib = refl

  choose-ok : ∀ v {a b} → evalI MI a ≡ hs (eval a) → evalI MI b ≡ hs (eval b) →
              choose (+ v) (evalI MI a) (evalI MI b) ≡ hs (if nonzero v then eval a else eval b)
  choose-ok zero    ia ib = ib
  choose-ok (suc v) ia ib = ia

  -- ---------------------------------------------------------------------------
  -- Comparisons, unary operators, loads

  shOp-ok : ∀ o w x k → x < 2 ^ bits w → shOpI o (bitsI w) (+ x) (+ k) ≡ + shOp o (bits w) x k
  shOp-ok Shl w x k _  = trans (cong (λ b → shOpI Shl b (+ x) (+ k)) (bitsI-ok w)) (shl-ok (bits w) x k)
  shOp-ok Shr w x k _  = trans (cong (λ b → shOpI Shr b (+ x) (+ k)) (bitsI-ok w)) (shr-ok (bits w) x k)
  shOp-ok Sar w x k x< = sar-ok w x k x<

  relOp-ok : ∀ o w x y → x < 2 ^ bits w → y < 2 ^ bits w →
             relOpI MI o (bitsI w) (+ x) (+ y) ≡ hsB (relOp o (bits w) x y)
  relOp-ok Eq  w x y _ _ = refl
  relOp-ok Ne  w x y _ _ = cong HM.Just (not-same (x ≡ᵇ y))
  relOp-ok Lt  w x y x< y< = cong HM.Just (cong₂ ℤ._<ᵇ_ (signedI-okW w x x<) (signedI-okW w y y<))
  relOp-ok Gt  w x y x< y< = cong HM.Just (cong₂ ℤ._<ᵇ_ (signedI-okW w y y<) (signedI-okW w x x<))
  relOp-ok Le  w x y x< y< = cong HM.Just (cong₂ ℤ._≤ᵇ_ (signedI-okW w x x<) (signedI-okW w y y<))
  relOp-ok Ge  w x y x< y< = cong HM.Just (cong₂ ℤ._≤ᵇ_ (signedI-okW w y y<) (signedI-okW w x x<))
  relOp-ok ULt w x y _ _ = refl
  relOp-ok UGt w x y _ _ = refl
  relOp-ok ULe w x y _ _ = cong HM.Just (sym (<ᵇ-suc x y))
  relOp-ok UGe w x y _ _ = cong HM.Just (sym (<ᵇ-suc y x))
  relOp-ok (FpIs o) w x y _ _ =
    trans (cong (λ b → fpRelI MI o b (+ x) (+ y)) (bitsI-ok w)) (fpRel-ok o (bits w) x y)

  unOp-ok : ∀ o w x → x < 2 ^ bits w → unOpI MI o (bitsI w) (+ x) ≡ hs (unOp o (bits w) x)
  unOp-ok Neg    w x _ = cong HM.Just (mod2I-okW w (ℤ.- + x))
  unOp-ok Inv    w x _ = cong HM.Just (mod2I-okW w (ℤ.- + x ℤ.- + 1))
  unOp-ok Popcnt w x _ = cong (λ b → HM.Just (popcntI b (+ x))) (bitsI-ok w)
  unOp-ok Ctz    w x _ = cong (λ b → HM.Just (ctzI b (+ x))) (bitsI-ok w)
  unOp-ok Clz    w x _ = cong (λ b → HM.Just (clzI b (+ x))) (bitsI-ok w)
  unOp-ok Sat32  w x x< = cong HM.Just (sat32-ok w x x<)
  unOp-ok (FpTo o) W1  x _ = refl
  unOp-ok (FpTo o) W8  x _ = refl
  unOp-ok (FpTo o) W16 x _ = refl
  unOp-ok (FpTo o) W32 x _ = refl
  unOp-ok (FpTo o) W64 x _ = fpFun-ok o x

  loadStep : ∀ x is → loadFrom MI (+ x) (L.map +_ is) ≡
             foldr (λ i s → byte (mod2 64 (+ x ℤ.+ + i)) ℤ.* + (2 ^ (8 ℕ.* i)) ℤ.+ s) (+ 0) is
  loadStep x []       = refl
  loadStep x (i ∷ is) =
    cong₂ ℤ._+_ (cong₂ ℤ._*_ (trans (cong (byteI MI) (mod2I-ok 64 (+ x ℤ.+ + i))) (byte-ok (mod2 64 (+ x ℤ.+ + i))))
                             (cong pow2 (sym (ℤP.pos-* 8 i))))
                (loadStep x is)

  byteIdx-ok : ∀ w → byteIdx w ≡ L.map +_ (upTo (ℕ._⊔_ 1 (bits w ℕ./ 8)))
  byteIdx-ok W1  = refl
  byteIdx-ok W8  = refl
  byteIdx-ok W16 = refl
  byteIdx-ok W32 = refl
  byteIdx-ok W64 = refl

  -- a load, of a machine of cells of c+1 bits
  loadC : ℕ → ℕ → ℕ → ℤ
  loadC c w x = foldr (λ i s → byte (mod2 64 (+ x ℤ.+ + i)) ℤ.* + (2 ^ (suc c ℕ.* i)) ℤ.+ s) (+ 0) (upTo (ℕ._⊔_ 1 (w ℕ./ suc c)))

  loadI-ok : ∀ w x → loadI MI w (+ x) ≡ load (bits w) x
  loadI-ok w x = trans (trans (cong (loadFrom MI (+ x)) (byteIdx-ok w)) (loadStep x (upTo (ℕ._⊔_ 1 (bits w ℕ./ 8)))))
                       (cong (λ c → loadC c (bits w) x) (sym cell-8))

  -- ---------------------------------------------------------------------------
  -- The theorem

  -- An operand's value is a word of the width of the node's first operand.
  wordAt : ∀ {a e w x} → a ∶ w → e ∶ w → eval e ≡ just x → x < 2 ^ bits (widthOf a)
  wordAt {x = x} ta te ee = subst (λ v → x < 2 ^ bits v) (sym (widthOf-sound ta)) (range M te ee)

  agree : ∀ {e w} → e ∶ w → evalI MI e ≡ hs (eval e)
  agree (tConst {w} {n} _) = cong HM.Just (mod2I-okW w (+ n))
  agree (tReg {r}) =
    cong HM.Just (trans (cong (mod2I (bitsI (regW r))) (reg-ok (regName r))) (mod2I-okW (regW r) (reg (regName r))))
  agree (tMem {w} {a} ta) =
    trans (cong (mapJ (λ x → mod2I (bitsI w) (loadI MI w x))) (agree ta))
          (map-hs (eval a) (λ x → mod2I (bitsI w) (loadI MI w x)) (λ x → mod2 (bits w) (load (bits w) x))
                  (λ x _ → trans (cong (mod2I (bitsI w)) (loadI-ok w x)) (mod2I-okW w (load (bits w) x))))
  agree (tBin {o} {a} {b} ta tb) =
    trans (cong (λ t → bindJ t (λ x → bindJ (evalI MI b) (λ y → binOpI MI o (bitsI (widthOf a)) x y))) (agree ta))
          (bind-hs (eval a) (λ x → bindJ (evalI MI b) (λ y → binOpI MI o (bitsI (widthOf a)) x y))
                   (λ x → eval b >>= λ y → binOp o (bits (widthOf a)) x y)
                   (λ x ea → trans (cong (λ t → bindJ t (λ y → binOpI MI o (bitsI (widthOf a)) (+ x) y)) (agree tb))
                     (bind-hs (eval b) (λ y → binOpI MI o (bitsI (widthOf a)) (+ x) y) (λ y → binOp o (bits (widthOf a)) x y)
                       (λ y eb → binOp-ok o (widthOf a) x y (wordAt ta ta ea) (wordAt ta tb eb)))))
  agree (tShift {o} {a} {c} ta tc) =
    trans (cong (λ t → bindJ t (λ x → mapJ (shOpI o (bitsI (widthOf a)) x) (evalI MI c))) (agree ta))
          (bind-hs (eval a) (λ x → mapJ (shOpI o (bitsI (widthOf a)) x) (evalI MI c))
                   (λ x → map (shOp o (bits (widthOf a)) x) (eval c))
                   (λ x ea → trans (cong (mapJ (shOpI o (bitsI (widthOf a)) (+ x))) (agree tc))
                     (map-hs (eval c) (shOpI o (bitsI (widthOf a)) (+ x)) (shOp o (bits (widthOf a)) x)
                       (λ k _ → shOp-ok o (widthOf a) x k (wordAt ta ta ea)))))
  agree (tRel {o} {a} {b} ta tb) =
    trans (cong (λ t → bindJ t (λ x → bindJ (evalI MI b) (λ y → mapJ boolI (relOpI MI o (bitsI (widthOf a)) x y)))) (agree ta))
          (bind-hs (eval a) (λ x → bindJ (evalI MI b) (λ y → mapJ boolI (relOpI MI o (bitsI (widthOf a)) x y)))
                   (λ x → eval b >>= λ y → map bool (relOp o (bits (widthOf a)) x y))
                   (λ x ea → trans (cong (λ t → bindJ t (λ y → mapJ boolI (relOpI MI o (bitsI (widthOf a)) (+ x) y))) (agree tb))
                     (bind-hs (eval b) (λ y → mapJ boolI (relOpI MI o (bitsI (widthOf a)) (+ x) y))
                       (λ y → map bool (relOp o (bits (widthOf a)) x y))
                       (λ y eb → mapB-hs (relOp o (bits (widthOf a)) x y)
                                   (relOp-ok o (widthOf a) x y (wordAt ta ta ea) (wordAt ta tb eb))))))
  agree (tLogic {LAnd} {a} {b} ta tb) =
    trans (cong (λ t → bindJ t (λ x → andThen x (evalI MI b))) (agree ta))
          (bind-hs (eval a) (λ x → andThen x (evalI MI b))
                   (λ x → if nonzero x then map (λ y → bool (nonzero y)) (eval b) else just 0)
                   (λ x _ → andThen-ok x {b} (agree tb)))
  agree (tLogic {LOr} {a} {b} ta tb) =
    trans (cong (λ t → bindJ t (λ x → orElse x (evalI MI b))) (agree ta))
          (bind-hs (eval a) (λ x → orElse x (evalI MI b))
                   (λ x → if nonzero x then just 1 else map (λ y → bool (nonzero y)) (eval b))
                   (λ x _ → orElse-ok x {b} (agree tb)))
  agree (tNot {a} ta) =
    trans (cong (mapJ (λ x → boolI (eqI x (+ 0)))) (agree ta))
          (map-hs (eval a) (λ x → boolI (eqI x (+ 0))) (λ x → bool (x ≡ᵇ 0)) (λ x _ → not-ok x))
  agree (tUn {o} {a} ta) =
    trans (cong (λ t → bindJ t (unOpI MI o (bitsI (widthOf a)))) (agree ta))
          (bind-hs (eval a) (unOpI MI o (bitsI (widthOf a))) (unOp o (bits (widthOf a)))
                   (λ x ea → unOp-ok o (widthOf a) x (wordAt ta ta ea)))
  agree (tZExt _ ta) = agree ta
  agree (tSExt {w} {v} {a} _ ta) =
    trans (cong (mapJ (λ x → mod2I (bitsI w) (signedI (bitsI (widthOf a)) x))) (agree ta))
          (map-hs (eval a) (λ x → mod2I (bitsI w) (signedI (bitsI (widthOf a)) x)) (sext (bits (widthOf a)) (bits w))
                  (λ x ea → trans (cong (mod2I (bitsI w)) (signedI-okW (widthOf a) x (wordAt ta ta ea)))
                                  (mod2I-okW w (signed (bits (widthOf a)) x))))
  agree (tTrunc {w} {v} {a} _ ta) =
    trans (cong (mapJ (mod2I (bitsI w))) (agree ta))
          (map-hs (eval a) (mod2I (bitsI w)) (trunc (bits (widthOf a)) (bits w)) (λ x _ → mod2I-okW w (+ x)))
  agree (tSel {c} {a} {b} tc ta tb) =
    trans (cong (λ t → bindJ t (λ v → choose v (evalI MI a) (evalI MI b))) (agree tc))
          (bind-hs (eval c) (λ v → choose v (evalI MI a) (evalI MI b))
                   (λ v → if nonzero v then eval a else eval b)
                   (λ v _ → choose-ok v {a} {b} (agree ta) (agree tb)))
  agree tUnk = refl
