-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it imports Anamorph.IR.Simplify; formal/check.sh refuses
-- what --safe would.)
--
-- The simplifier's bounds on a value hold (plan 0.16, section 2): the value
-- of e is below 2^(bitsBound e), and has no bit that mayBits e has not.
open import Anamorph.IR.Eval using (Machine)

module Anamorph.IR.Simplify.Value.Bounds (M : Machine) where

open import Agda.Builtin.Equality using (_≡_; refl)
import Data.Bool.Properties as BP
open import Data.Bool.Base using (Bool; true; false; T; _∧_; _∨_; _xor_) renaming (if_then_else_ to bif_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
open import Data.Maybe.Base using (just; nothing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; _^_; _∸_; _+_; _*_; _/_; _%_; _≡ᵇ_; _<ᵇ_; _≤ᵇ_; s≤s; z≤n)
open import Data.Nat.DivMod using (m<n*o⇒m/o<n; m%n≤m; m/n≤m)
open import Data.Nat.Properties as NP using (≤ᵇ⇒≤; ≤⇒≤ᵇ; ≰⇒>; ≤-trans; ≤-refl; <-≤-trans; ≤-<-trans; m^n≢0)
import Data.Integer.Properties as ℤP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; subst; sym; trans)

open import Haskell.Prim using (True; False)
open import Haskell.Prim.Integer using (iNumberInteger)

open import Anamorph.IR.Expr
open import Anamorph.IR.Typing
open import Anamorph.IR.Eval using (module Meaning)
open import Anamorph.IR.EvalI using (bitsI)
open import Anamorph.IR.EvalI.Model using (bitsI-ok; divI-pow2)
open import Anamorph.IR.Range using (widthOf-sound; range)
open import Anamorph.IR.Simplify using (bitsBound; mayBits; bbShr; bbShl; ones; onesW)
open import Anamorph.IR.Simplify.Views
open import Anamorph.Prim
open import Anamorph.Word using (mod2; modulus; shiftRℕ; shiftRℤ; andN; orN; xorN; bitLen; bitLenF; shl; shr; odd)
open import Anamorph.Word.Laws using (mod2-id; widen)
open import Anamorph.Word.Bits
open import Anamorph.Word.BitLaws

open Meaning M
open import Anamorph.IR.Simplify.Value.Base M

-- ---------------------------------------------------------------------------
-- Numbers

-- one evaluation, one value
just-inj : ∀ {x y : ℕ} → just x ≡ just y → x ≡ y
just-inj refl = refl

val : ∀ {e x y} → eval e ≡ just x → eval e ≡ just y → x ≡ y
val p q = just-inj (trans (sym p) q)

bits≤64 : ∀ w → bits w ≤ 64
bits≤64 W1  = s≤s z≤n
bits≤64 W8  = NP.m≤m+n 8 56
bits≤64 W16 = NP.m≤m+n 16 48
bits≤64 W32 = NP.m≤m+n 32 32
bits≤64 W64 = ≤-refl

≤ᵇ-F : ∀ {a b} → (a ≤ᵇ b) ≡ false → b < a
≤ᵇ-F {a} {b} p = ≰⇒> (λ le → subst T p (≤⇒≤ᵇ le))

≤ᵇ-T : ∀ {a b} → (a ≤ᵇ b) ≡ true → a ≤ b
≤ᵇ-T {a} {b} p = ≤ᵇ⇒≤ a b (subst T (sym p) tt)

<ᵇ-F : ∀ {a b} → (a <ᵇ b) ≡ false → b ≤ a
<ᵇ-F {a} {b} p = NP.≮⇒≥ (λ lt → subst T p (NP.<⇒<ᵇ lt))

<ᵇ-T : ∀ {a b} → (a <ᵇ b) ≡ true → a < b
<ᵇ-T {a} {b} p = NP.<ᵇ⇒< a b (subst T (sym p) tt)

-- (cases of a Boolean, with the equation)
bcase : ∀ (P : Bool → Set) b → (b ≡ true → P true) → (b ≡ false → P false) → P b
bcase P true  t _ = t refl
bcase P false _ f = f refl

if-+ : ∀ c a b → (bif c then + a else + b) ≡ + (bif c then a else b)
if-+ true  a b = refl
if-+ false a b = refl

minI-+ : ∀ a b → minI (+ a) (+ b) ≡ + (bif a ≤ᵇ b then a else b)
minI-+ a b = if-+ (a ≤ᵇ b) a b

maxI-+ : ∀ a b → maxI (+ a) (+ b) ≡ + (bif a ≤ᵇ b then b else a)
maxI-+ a b = if-+ (a ≤ᵇ b) b a

-- below both, below the smaller
below-min : ∀ {x} a b → x < 2 ^ a → x < 2 ^ b → x < 2 ^ (bif a ≤ᵇ b then a else b)
below-min a b la lb = bcase (λ c → _ < 2 ^ (bif c then a else b)) (a ≤ᵇ b) (λ _ → la) (λ _ → lb)

-- below the larger, of each
max-l : ∀ {x} a b → x < 2 ^ a → x < 2 ^ (bif a ≤ᵇ b then b else a)
max-l a b la = bcase (λ c → (a ≤ᵇ b) ≡ c → _ < 2 ^ (bif c then b else a)) (a ≤ᵇ b)
  (λ _ p → widen (≤ᵇ-T {a} {b} p) la) (λ _ _ → la) refl

max-r : ∀ {x} a b → x < 2 ^ b → x < 2 ^ (bif a ≤ᵇ b then b else a)
max-r a b lb = bcase (λ c → (a ≤ᵇ b) ≡ c → _ < 2 ^ (bif c then b else a)) (a ≤ᵇ b)
  (λ _ _ → lb) (λ _ p → widen (NP.<⇒≤ (≤ᵇ-F {a} {b} p)) lb) refl

-- 2^n - 1
pow-1 : ∀ n → + (2 ^ n) ℤ.- + 1 ≡ + (2 ^ n ∸ 1)
pow-1 n = subst (λ m → + m ℤ.- + 1 ≡ + (m ∸ 1)) (sym (Anamorph.IR.EvalI.Model.pow2-suc n)) refl

neg-max0 : ∀ n → 0 < n → maxI (+ 0) (ℤ.- (+ n)) ≡ + 0
neg-max0 (suc n) _ = refl

-- a - b, at least 0
max0-sub : ∀ a b → maxI (+ 0) (+ a ℤ.- + b) ≡ + (a ∸ b)
max0-sub a b = trans (cong (maxI (+ 0)) (ℤP.[+m]-[+n]≡m⊖n a b)) (bcase (λ c → (b ≤ᵇ a) ≡ c → maxI (+ 0) (a ℤ.⊖ b) ≡ + (a ∸ b)) (b ≤ᵇ a)
  (λ _ p → trans (cong (maxI (+ 0)) (ℤP.⊖-≥ (≤ᵇ-T {b} {a} p))) refl)
  (λ _ p → trans (cong (maxI (+ 0)) (ℤP.⊖-< (≤ᵇ-F {b} {a} p)))
    (trans (neg-max0 (b ∸ a) (NP.m<n⇒0<n∸m (≤ᵇ-F {b} {a} p))) (sym (cong +_ (NP.m≤n⇒m∸n≡0 (NP.<⇒≤ (≤ᵇ-F {b} {a} p))))))) refl)

-- ---------------------------------------------------------------------------
-- Bounds of operations

-- | bitLen n bits are enough.
bitN≤1 : ∀ b → bitN b ≤ 1
bitN≤1 true  = s≤s z≤n
bitN≤1 false = z≤n

-- a bit, and twice a number below 2^L: below 2^(L+1)
twice< : ∀ b h L → h < 2 ^ L → bitN b + 2 * h < 2 * 2 ^ L
twice< b h L lt = <-≤-trans (s≤s (NP.+-monoˡ-≤ (2 * h) (bitN≤1 b)))
                                 (subst (_≤ 2 * 2 ^ L) (NP.*-suc 2 h) (NP.*-monoʳ-≤ 2 lt))

bitLenF-< : ∀ f n → n ≤ f → n < 2 ^ bitLenF f n
bitLenF-< zero    zero    _  = s≤s z≤n
bitLenF-< (suc f) zero    _  = s≤s z≤n
bitLenF-< (suc f) (suc n) le =
  subst (_< 2 * 2 ^ bitLenF f (suc n / 2)) (sym (split (suc n)))
        (twice< (odd (suc n)) (suc n / 2) (bitLenF f (suc n / 2)) (bitLenF-< f (suc n / 2) (≤-trans (sucHalf n) (NP.≤-pred le))))

bitLen-< : ∀ n → n < 2 ^ bitLen n
bitLen-< n = bitLenF-< n n ≤-refl

≤∸+ : ∀ b k → b ≤ (b ∸ k) + k
≤∸+ zero    k       = z≤n
≤∸+ (suc b) zero    = NP.m≤m+n (suc b) 0
≤∸+ (suc b) (suc k) = subst (suc b ≤_) (sym (NP.+-suc (b ∸ k) k)) (s≤s (≤∸+ b k))

-- x / 2^k
shr-< : ∀ {x b} k → x < 2 ^ b → shiftRℕ x k < 2 ^ (b ∸ k)
shr-< {x} {b} k lt =
  m<n*o⇒m/o<n ⦃ m^n≢0 2 k ⦄ (<-≤-trans lt (subst (2 ^ b ≤_) (NP.^-distribˡ-+-* 2 (b ∸ k) k)
                                             (NP.^-monoʳ-≤ 2 (≤∸+ b k))))

-- x * 2^k, reduced
shl-<′ : ∀ {x b} w k → x < 2 ^ b → mod2 w (+ (x * 2 ^ k)) < 2 ^ (b + k)
shl-<′ {x} {b} w k lt =
  ≤-<-trans (m%n≤m (x * 2 ^ k) (2 ^ w) ⦃ m^n≢0 2 w ⦄)
            (subst (x * 2 ^ k <_) (sym (NP.^-distribˡ-+-* 2 b k)) (NP.*-monoˡ-< (2 ^ k) ⦃ m^n≢0 2 k ⦄ lt))

-- ---------------------------------------------------------------------------
-- Booleans

∧-l : ∀ {a b} → (a ∧ b) ≡ true → a ≡ true
∧-l {true}  _ = refl
∧-l {false} ()

∧-r : ∀ a {b} → (a ∧ b) ≡ true → b ≡ true
∧-r true  p = p
∧-r false ()

or-mono : ∀ a b c d → (a ≡ true → c ≡ true) → (b ≡ true → d ≡ true) → (a ∨ b) ≡ true → (c ∨ d) ≡ true
or-mono true  b     c d f g _ = cong (_∨ d) (f refl)
or-mono false true  c d f g _ = trans (cong (c ∨_) (g refl)) (BP.∨-zeroʳ c)
or-mono false false c d f g ()

xor-or : ∀ a b → (a xor b) ≡ true → (a ∨ b) ≡ true
xor-or true  b _ = refl
xor-or false b p = p

-- (a bit of x * 2^k, kept below w)
shl-sub : ∀ c d X Y → (X ≡ true → Y ≡ true) →
          ((bif c then false else X) ∧ d) ≡ true → ((bif c then false else Y) ∧ d) ≡ true
shl-sub true  d X     Y k ()
shl-sub false d false Y k ()
shl-sub false d true  Y k p = cong₂ _∧_ (k refl) p

-- ---------------------------------------------------------------------------
-- Values of operators

and-v : ∀ w x y {v} → binOp And w x y ≡ just v → x < 2 ^ w → v ≡ andN x y
and-v w x y p lx = trans (sym (just-inj p)) (and-id w x y lx)

or-v : ∀ w x y {v} → binOp Or w x y ≡ just v → x < 2 ^ w → y < 2 ^ w → v ≡ orN x y
or-v w x y p lx ly = trans (sym (just-inj p)) (or-id w x y lx ly)

xor-v : ∀ w x y {v} → binOp Xor w x y ≡ just v → x < 2 ^ w → y < 2 ^ w → v ≡ xorN x y
xor-v w x y p lx ly = trans (sym (just-inj p)) (xor-id w x y lx ly)

udiv-≤ : ∀ w x y {v} → binOp UDiv w x y ≡ just v → v ≤ x
udiv-≤ w x zero    ()
udiv-≤ w x (suc d) p = subst (_≤ x) (just-inj p) (≤-trans (m%n≤m (x / suc d) (2 ^ w) ⦃ m^n≢0 2 w ⦄) (m/n≤m x (suc d)))

umod-≤ : ∀ w x y {v} → binOp UMod w x y ≡ just v → v ≤ x
umod-≤ w x zero    ()
umod-≤ w x (suc d) p = subst (_≤ x) (just-inj p) (≤-trans (m%n≤m (x % suc d) (2 ^ w) ⦃ m^n≢0 2 w ⦄) (m%n≤m x (suc d)))

umod-< : ∀ w x y {v} → binOp UMod w x y ≡ just v → v < y
umod-< w x zero    ()
umod-< w x (suc d) p = subst (_< suc d) (just-inj p) (≤-<-trans (m%n≤m (x % suc d) (2 ^ w) ⦃ m^n≢0 2 w ⦄) (Data.Nat.DivMod.m%n<n x (suc d)))

-- a shift's count, at most 64 (bbShr, bbShl: minI 64 k)
cap : ℕ → ℕ
cap k = bif 64 ≤ᵇ k then 64 else k

minI-cap : ∀ k → minI (+ 64) (+ k) ≡ + cap k
minI-cap k = minI-+ 64 k

cap-< : ∀ {k W} → W ≤ 64 → k < W → cap k ≡ k
cap-< {k} le lt = bcase (λ c → (64 ≤ᵇ k) ≡ c → (bif c then 64 else k) ≡ k) (64 ≤ᵇ k)
  (λ _ p → ⊥-elim (NP.<⇒≱ (<-≤-trans lt le) (≤ᵇ-T {64} {k} p))) (λ _ _ → refl) refl

shr-bound : ∀ W x k n → W ≤ 64 → x < 2 ^ n → shr W x k < 2 ^ (n ∸ cap k)
shr-bound W x k n le lt = bcase (λ c → (k <ᵇ W) ≡ c → (bif c then shiftRℕ x k else 0) < 2 ^ (n ∸ cap k)) (k <ᵇ W)
  (λ _ p → subst (λ m → shiftRℕ x k < 2 ^ (n ∸ m)) (sym (cap-< le (<ᵇ-T {k} {W} p))) (shr-< {x} {n} k lt))
  (λ _ _ → NP.m^n>0 2 (n ∸ cap k)) refl

shl-bound : ∀ W x k n → W ≤ 64 → x < 2 ^ n → shl W x k < 2 ^ (n + cap k)
shl-bound W x k n le lt = bcase (λ c → (k <ᵇ W) ≡ c → (bif c then mod2 W (+ (x * 2 ^ k)) else 0) < 2 ^ (n + cap k)) (k <ᵇ W)
  (λ _ p → subst (λ m → mod2 W (+ (x * 2 ^ k)) < 2 ^ (n + m)) (sym (cap-< le (<ᵇ-T {k} {W} p))) (shl-<′ {x} {n} W k lt))
  (λ _ _ → NP.m^n>0 2 (n + cap k)) refl

-- ---------------------------------------------------------------------------
-- bitsBound

-- | z is a natural n, and the value is below 2^n.
data BBz (z : ℤ) (x : ℕ) : Set where
  bbz : ∀ n → z ≡ + n → x < 2 ^ n → BBz z x

bbAnd2 : ∀ {w a b x y v} → a ∶ w → eval a ≡ just x → binOp And (bits w) x y ≡ just v →
         BBz (bitsBound a) x → BBz (bitsBound b) y → BBz (minI (bitsBound a) (bitsBound b)) v
bbAnd2 {w} {x = x} {y} ta ea op (bbz na qa la) (bbz nb qb lb) =
  bbz _ (trans (cong₂ minI qa qb) (minI-+ na nb))
      (subst (_< _) (sym (and-v (bits w) x y op (range M ta ea))) (below-min {andN x y} na nb (andN-<ˡ na x y la) (andN-<ʳ nb x y lb)))

bbOr2 : ∀ {w a b x y v} → a ∶ w → b ∶ w → eval a ≡ just x → eval b ≡ just y → binOp Or (bits w) x y ≡ just v →
        BBz (bitsBound a) x → BBz (bitsBound b) y → BBz (maxI (bitsBound a) (bitsBound b)) v
bbOr2 {w} {x = x} {y} ta tb ea eb op (bbz na qa la) (bbz nb qb lb) =
  bbz _ (trans (cong₂ maxI qa qb) (maxI-+ na nb))
      (subst (_< _) (sym (or-v (bits w) x y op (range M ta ea) (range M tb eb)))
             (orN-< (bif na ≤ᵇ nb then nb else na) x y (max-l {x} na nb la) (max-r {y} na nb lb)))

bbXor2 : ∀ {w a b x y v} → a ∶ w → b ∶ w → eval a ≡ just x → eval b ≡ just y → binOp Xor (bits w) x y ≡ just v →
         BBz (bitsBound a) x → BBz (bitsBound b) y → BBz (maxI (bitsBound a) (bitsBound b)) v
bbXor2 {w} {x = x} {y} ta tb ea eb op (bbz na qa la) (bbz nb qb lb) =
  bbz _ (trans (cong₂ maxI qa qb) (maxI-+ na nb))
      (subst (_< _) (sym (xor-v (bits w) x y op (range M ta ea) (range M tb eb)))
             (xorN-< (bif na ≤ᵇ nb then nb else na) x y (max-l {x} na nb la) (max-r {y} na nb lb)))

bbUDiv2 : ∀ {w a x y v} → binOp UDiv (bits w) x y ≡ just v → BBz (bitsBound a) x → BBz (bitsBound a) v
bbUDiv2 {w} {x = x} {y} op (bbz na qa la) = bbz na qa (≤-<-trans (udiv-≤ (bits w) x y op) la)

bbUMod2 : ∀ {w a b x y v} → binOp UMod (bits w) x y ≡ just v →
          BBz (bitsBound a) x → BBz (bitsBound b) y → BBz (minI (bitsBound a) (bitsBound b)) v
bbUMod2 {w} {x = x} {y} op (bbz na qa la) (bbz nb qb lb) =
  bbz _ (trans (cong₂ minI qa qb) (minI-+ na nb))
      (below-min na nb (≤-<-trans (umod-≤ (bits w) x y op) la) (NP.<-trans (umod-< (bits w) x y op) lb))

bbShr2 : ∀ {a} w kn x {v} → shr (bits w) x kn ≡ v → BBz (bitsBound a) x → BBz (bbShr (bitsBound a) (+ kn)) v
bbShr2 w kn x refl (bbz na qa la) =
  bbz (na ∸ cap kn)
      (trans (cong (λ z → maxI (+ 0) (subI z (minI (+ 64) (+ kn)))) qa)
             (trans (cong (λ z → maxI (+ 0) (+ na ℤ.- z)) (minI-cap kn)) (max0-sub na (cap kn))))
      (shr-bound (bits w) x kn na (bits≤64 w) la)

bbShl2 : ∀ {a} w kn x {v} → shl (bits w) x kn ≡ v → v < 2 ^ bits w → widthOf a ≡ w →
         BBz (bitsBound a) x → BBz (bbShl (widthOf a) (bitsBound a) (+ kn)) v
bbShl2 w kn x refl lv wa (bbz na qa la) =
  bbz _ (trans (cong₂ (λ u z → minI (bitsI u) (addI z (minI (+ 64) (+ kn)))) wa qa)
               (trans (cong₂ (λ u z → minI u (addI (+ na) z)) (bitsI-ok w) (minI-cap kn)) (minI-+ (bits w) (na + cap kn))))
      (below-min (bits w) (na + cap kn) lv (shl-bound (bits w) x kn na (bits≤64 w) la))

-- (the count of a shift by a constant: the constant)
count≡ : ∀ {o w a w′ kn v} → kn < 2 ^ bits w′ → ShE o w a (Const w′ (+ kn)) v →
         Bind (eval a) (λ x → shOp o (bits w) x kn ≡ v)
count≡ {o} {w} {w′ = w′} {kn} lk (shE x k ea ec op) = got x ea (trans (cong (shOp o (bits w) x) (sym (val {Const w′ (+ kn)} ec (constE {w′} lk)))) op)

mutual
  -- | The value of e is below 2^(bitsBound e).
  bitsBound-ok : ∀ {e w x} → e ∶ w → eval e ≡ just x → BBz (bitsBound e) x
  bitsBound-ok {e} te p = bbV (bitsBound-v e) te p

  bbV : ∀ {e w x} → bitsBound-V e → e ∶ w → eval e ≡ just x → BBz (bitsBound e) x
  bbV (bitsBound-1 w k) (tConst {n = m} lt) p =
    bbz (bitLen m) refl (subst (_< 2 ^ bitLen m) (val {Const w (+ m)} (constE {w} lt) p) (bitLen-< m))
  bbV (bitsBound-2 _ a) (tZExt _ ta) p = bitsBound-ok ta p
  bbV (bitsBound-3 a b) (tBin {w = w} ta tb) p = bbAndK ta (binE↓ {And} {w} {a} {b} ta p) (bitsBound-ok ta) (bitsBound-ok tb)
  bbV (bitsBound-4 a b) (tBin {w = w} ta tb) p = bbOrK ta tb (binE↓ {Or} {w} {a} {b} ta p) (bitsBound-ok ta) (bitsBound-ok tb)
  bbV (bitsBound-5 a b) (tBin {w = w} ta tb) p = bbXorK ta tb (binE↓ {Xor} {w} {a} {b} ta p) (bitsBound-ok ta) (bitsBound-ok tb)
  bbV (bitsBound-6 a b) (tBin {w = w} ta tb) p = bbUDivK (binE↓ {UDiv} {w} {a} {b} ta p) (bitsBound-ok ta)
  bbV (bitsBound-7 a b) (tBin {w = w} ta tb) p = bbUModK (binE↓ {UMod} {w} {a} {b} ta p) (bitsBound-ok ta) (bitsBound-ok tb)
  bbV (bitsBound-8 a w′ _) (tShift {w = w} ta (tConst {n = kn} lk)) p =
    bbShrK {w} {a} kn (count≡ {Shr} {w} {a} {w′} lk (shE↓ {Shr} {w} {a} {Const w′ (+ kn)} ta p)) (bitsBound-ok ta)
  bbV (bitsBound-9 a w′ _) (tShift {w = w} ta (tConst {n = kn} lk)) p =
    bbShlK {w} {a} kn (range M (tShift {Shl} {a} {Const w′ (+ kn)} {w} {w′} ta (tConst {w′} lk)) p) (widthOf-sound ta) (count≡ {Shl} {w} {a} {w′} lk (shE↓ {Shl} {w} {a} {Const w′ (+ kn)} ta p)) (bitsBound-ok ta)
  bbV {w = w} (bitsBound-10 e eq) te p =
    bbz (bits w) (trans eq (trans (cong bitsI (widthOf-sound te)) (bitsI-ok w))) (range M te p)

  bbAndK : ∀ {w a b v} → a ∶ w → BinE And w a b v → (∀ {x} → eval a ≡ just x → BBz (bitsBound a) x) →
           (∀ {y} → eval b ≡ just y → BBz (bitsBound b) y) → BBz (minI (bitsBound a) (bitsBound b)) v
  bbAndK {w} {a} {b} ta (binE x y ea eb op) ka kb = bbAnd2 {w} {a} {b} ta ea op (ka ea) (kb eb)

  bbOrK : ∀ {w a b v} → a ∶ w → b ∶ w → BinE Or w a b v → (∀ {x} → eval a ≡ just x → BBz (bitsBound a) x) →
          (∀ {y} → eval b ≡ just y → BBz (bitsBound b) y) → BBz (maxI (bitsBound a) (bitsBound b)) v
  bbOrK {w} {a} {b} ta tb (binE x y ea eb op) ka kb = bbOr2 {w} {a} {b} ta tb ea eb op (ka ea) (kb eb)

  bbXorK : ∀ {w a b v} → a ∶ w → b ∶ w → BinE Xor w a b v → (∀ {x} → eval a ≡ just x → BBz (bitsBound a) x) →
           (∀ {y} → eval b ≡ just y → BBz (bitsBound b) y) → BBz (maxI (bitsBound a) (bitsBound b)) v
  bbXorK {w} {a} {b} ta tb (binE x y ea eb op) ka kb = bbXor2 {w} {a} {b} ta tb ea eb op (ka ea) (kb eb)

  bbUDivK : ∀ {w a b v} → BinE UDiv w a b v → (∀ {x} → eval a ≡ just x → BBz (bitsBound a) x) → BBz (bitsBound a) v
  bbUDivK {w} {a} (binE x y ea eb op) ka = bbUDiv2 {w} {a} op (ka ea)

  bbUModK : ∀ {w a b v} → BinE UMod w a b v → (∀ {x} → eval a ≡ just x → BBz (bitsBound a) x) →
            (∀ {y} → eval b ≡ just y → BBz (bitsBound b) y) → BBz (minI (bitsBound a) (bitsBound b)) v
  bbUModK {w} {a} {b} (binE x y ea eb op) ka kb = bbUMod2 {w} {a} {b} op (ka ea) (kb eb)

  bbShrK : ∀ {w a v} kn → Bind (eval a) (λ x → shr (bits w) x kn ≡ v) →
           (∀ {x} → eval a ≡ just x → BBz (bitsBound a) x) → BBz (bbShr (bitsBound a) (+ kn)) v
  bbShrK {w} {a} kn (got x ea op) ka = bbShr2 {a} w kn x op (ka ea)

  bbShlK : ∀ {w a v} kn → v < 2 ^ bits w → widthOf a ≡ w → Bind (eval a) (λ x → shl (bits w) x kn ≡ v) →
           (∀ {x} → eval a ≡ just x → BBz (bitsBound a) x) → BBz (bbShl (widthOf a) (bitsBound a) (+ kn)) v
  bbShlK {w} {a} kn lv wa (got x ea op) ka = bbShl2 {a} w kn x op lv wa (ka ea)

-- ---------------------------------------------------------------------------
-- mayBits

-- | Every bit of x is a bit of m.
Bits⊆ : ℕ → ℕ → Set
Bits⊆ x m = ∀ i → bitAt x i ≡ true → bitAt m i ≡ true

sub-≡ : ∀ {x m} → x ≡ m → Bits⊆ x m
sub-≡ refl i b = b

sub0 : ∀ m → Bits⊆ 0 m
sub0 m i b = noTF (trans (sym b) (bitAt-0 i))

sub-ones : ∀ n {x} → x < 2 ^ n → Bits⊆ x (2 ^ n ∸ 1)
sub-ones n {x} lt i b =
  trans (ones-bit n i)
        (bcase (λ c → (i <ᵇ n) ≡ c → c ≡ true) (i <ᵇ n) (λ _ _ → refl)
               (λ _ p → noTF (trans (sym b) (bitAt-below n x i lt p))) refl)

sub-and : ∀ {x y ma mb} → Bits⊆ x ma → Bits⊆ y mb → Bits⊆ (andN x y) (andN ma mb)
sub-and {x} {y} {ma} {mb} sa sb i b =
  trans (andN-bit ma mb i)
        (cong₂ _∧_ (sa i (∧-l (trans (sym (andN-bit x y i)) b))) (sb i (∧-r (bitAt x i) (trans (sym (andN-bit x y i)) b))))

sub-or : ∀ {x y ma mb} → Bits⊆ x ma → Bits⊆ y mb → Bits⊆ (orN x y) (orN ma mb)
sub-or {x} {y} {ma} {mb} sa sb i b =
  trans (orN-bit ma mb i)
        (or-mono (bitAt x i) (bitAt y i) (bitAt ma i) (bitAt mb i) (sa i) (sb i) (trans (sym (orN-bit x y i)) b))

sub-xor : ∀ {x y ma mb} → Bits⊆ x ma → Bits⊆ y mb → Bits⊆ (xorN x y) (orN ma mb)
sub-xor {x} {y} {ma} {mb} sa sb i b =
  trans (orN-bit ma mb i)
        (or-mono (bitAt x i) (bitAt y i) (bitAt ma i) (bitAt mb i) (sa i) (sb i)
                 (xor-or (bitAt x i) (bitAt y i) (trans (sym (xorN-bit x y i)) b)))

shr-sub : ∀ W kn {x m} → Bits⊆ x m → Bits⊆ (shr W x kn) (shiftRℕ m kn)
shr-sub W kn {x} {m} sx = bcase (λ c → Bits⊆ (bif c then shiftRℕ x kn else 0) (shiftRℕ m kn)) (kn <ᵇ W)
  (λ _ i b → trans (div-bit kn m i) (sx (kn + i) (trans (sym (div-bit kn x i)) b))) (λ _ → sub0 _)

shl-sub′ : ∀ W kn {x m} → Bits⊆ x m → Bits⊆ (mod2 W (+ (x * 2 ^ kn))) (andN (m * 2 ^ kn) (2 ^ W ∸ 1))
shl-sub′ W kn {x} {m} sx i b =
  trans (andN-bit (m * 2 ^ kn) (2 ^ W ∸ 1) i)
        (trans (cong₂ _∧_ (mul-bit kn m i) (ones-bit W i))
               (shl-sub (i <ᵇ kn) (i <ᵇ W) (bitAt x (i ∸ kn)) (bitAt m (i ∸ kn)) (sx (i ∸ kn))
                        (trans (cong (_∧ (i <ᵇ W)) (sym (mul-bit kn x i))) (trans (sym (mod-bit W (x * 2 ^ kn) i)) b))))

shl-subs : ∀ W kn {x m} → Bits⊆ x m → Bits⊆ (shl W x kn) (andN (m * 2 ^ kn) (2 ^ W ∸ 1))
shl-subs W kn {x} {m} sx = bcase (λ c → Bits⊆ (bif c then mod2 W (+ (x * 2 ^ kn)) else 0) (andN (m * 2 ^ kn) (2 ^ W ∸ 1)))
  (kn <ᵇ W) (λ _ → shl-sub′ W kn sx) (λ _ → sub0 _)

-- | z is a natural m, and the value has no bit m has not.
data MBz (z : ℤ) (x : ℕ) : Set where
  mbz : ∀ m → z ≡ + m → Bits⊆ x m → MBz z x

-- below 2^n: its bits are bits of 2^n - 1
bound-mb : ∀ {z v} → BBz z v → MBz (subI (pow2 z) (+ 1)) v
bound-mb (bbz n q lt) = mbz (2 ^ n ∸ 1) (trans (cong (λ z → subI (pow2 z) (+ 1)) q) (pow-1 n)) (sub-ones n lt)

onesE : ∀ {a w} → widthOf a ≡ w → ones a ≡ + (2 ^ bits w ∸ 1)
onesE {a} {w} wa = trans (cong (λ u → subI (pow2 (bitsI u)) (+ 1)) wa) (trans (cong (λ z → subI (pow2 z) (+ 1)) (bitsI-ok w)) (pow-1 (bits w)))

mbAnd2 : ∀ {w a b x y v} → a ∶ w → eval a ≡ just x → binOp And (bits w) x y ≡ just v →
         MBz (mayBits a) x → MBz (mayBits b) y → MBz (andI (mayBits a) (mayBits b)) v
mbAnd2 {w} {x = x} {y} ta ea op (mbz ma qa sa) (mbz mb qb sb) =
  mbz (andN ma mb) (cong₂ andI qa qb) (subst (λ v → Bits⊆ v _) (sym (and-v (bits w) x y op (range M ta ea))) (sub-and sa sb))

mbOr2 : ∀ {w a b x y v} → a ∶ w → b ∶ w → eval a ≡ just x → eval b ≡ just y → binOp Or (bits w) x y ≡ just v →
        MBz (mayBits a) x → MBz (mayBits b) y → MBz (orI (mayBits a) (mayBits b)) v
mbOr2 {w} {x = x} {y} ta tb ea eb op (mbz ma qa sa) (mbz mb qb sb) =
  mbz (orN ma mb) (cong₂ orI qa qb)
      (subst (λ v → Bits⊆ v _) (sym (or-v (bits w) x y op (range M ta ea) (range M tb eb))) (sub-or sa sb))

mbXor2 : ∀ {w a b x y v} → a ∶ w → b ∶ w → eval a ≡ just x → eval b ≡ just y → binOp Xor (bits w) x y ≡ just v →
         MBz (mayBits a) x → MBz (mayBits b) y → MBz (orI (mayBits a) (mayBits b)) v
mbXor2 {w} {x = x} {y} ta tb ea eb op (mbz ma qa sa) (mbz mb qb sb) =
  mbz (orN ma mb) (cong₂ orI qa qb)
      (subst (λ v → Bits⊆ v _) (sym (xor-v (bits w) x y op (range M ta ea) (range M tb eb))) (sub-xor sa sb))

mbShr2 : ∀ {z} w kn x {v} → shr (bits w) x kn ≡ v → MBz z x → MBz (divI z (pow2 (+ kn))) v
mbShr2 w kn x refl (mbz m q sx) =
  mbz (shiftRℕ m kn) (trans (cong (λ z → divI z (pow2 (+ kn))) q) (divI-pow2 (+ m) kn)) (shr-sub (bits w) kn sx)

mbShl2 : ∀ {z a} w kn x {v} → widthOf a ≡ w → shl (bits w) x kn ≡ v → MBz z x →
         MBz (andI (mulI z (pow2 (+ kn))) (ones a)) v
mbShl2 {a = a} w kn x wa refl (mbz m q sx) =
  mbz (andN (m * 2 ^ kn) (2 ^ bits w ∸ 1))
      (cong₂ andI (trans (cong (λ z → mulI z (+ (2 ^ kn))) q) (sym (ℤP.pos-* m (2 ^ kn)))) (onesE {a} {w} wa))
      (shl-subs (bits w) kn sx)

mutual
  -- | The value of e has no bit mayBits e has not.
  mayBits-ok : ∀ {e w x} → e ∶ w → eval e ≡ just x → MBz (mayBits e) x
  mayBits-ok {e} te p = mbV (mayBits-v e) te p

  mbV : ∀ {e w x} → mayBits-V e → e ∶ w → eval e ≡ just x → MBz (mayBits e) x
  mbV (mayBits-1 w k) (tConst {n = m} lt) p = mbz m refl (sub-≡ (sym (val {Const w (+ m)} (constE {w} lt) p)))
  mbV (mayBits-2 _ a) (tZExt _ ta) p = mayBits-ok ta p
  mbV (mayBits-3 a b) (tBin {w = w} ta tb) p = mbAndK ta (binE↓ {And} {w} {a} {b} ta p) (mayBits-ok ta) (mayBits-ok tb)
  mbV (mayBits-4 a b) (tBin {w = w} ta tb) p = mbOrK ta tb (binE↓ {Or} {w} {a} {b} ta p) (mayBits-ok ta) (mayBits-ok tb)
  mbV (mayBits-5 a b) (tBin {w = w} ta tb) p = mbXorK ta tb (binE↓ {Xor} {w} {a} {b} ta p) (mayBits-ok ta) (mayBits-ok tb)
  mbV {x = v} (mayBits-6 a w′ _) (tShift {w = w} ta (tConst {n = kn} lk)) p =
    if-elim (λ z → MBz z v) (ltI (+ kn) (+ 64))
      (λ _ → mbShrK {w} {a} {v} kn (count≡ {Shr} {w} {a} {w′} lk (shE↓ {Shr} {w} {a} {Const w′ (+ kn)} ta p)) (mayBits-ok ta))
      (λ _ → bound-mb (bitsBound-ok (tShift {Shr} {a} {Const w′ (+ kn)} {w} {w′} ta (tConst {w′} lk)) p))
  mbV {x = v} (mayBits-7 a w′ _) (tShift {w = w} ta (tConst {n = kn} lk)) p =
    if-elim (λ z → MBz z v) (ltI (+ kn) (+ 64))
      (λ _ → mbShlK {w} {a} {v} kn (widthOf-sound ta) (count≡ {Shl} {w} {a} {w′} lk (shE↓ {Shl} {w} {a} {Const w′ (+ kn)} ta p)) (mayBits-ok ta))
      (λ _ → bound-mb (bitsBound-ok (tShift {Shl} {a} {Const w′ (+ kn)} {w} {w′} ta (tConst {w′} lk)) p))
  mbV {x = v} (mayBits-8 e eq) te p = subst (λ z → MBz z v) (sym eq) (bound-mb (bitsBound-ok te p))

  mbAndK : ∀ {w a b v} → a ∶ w → BinE And w a b v → (∀ {x} → eval a ≡ just x → MBz (mayBits a) x) →
           (∀ {y} → eval b ≡ just y → MBz (mayBits b) y) → MBz (andI (mayBits a) (mayBits b)) v
  mbAndK {w} {a} {b} ta (binE x y ea eb op) ka kb = mbAnd2 {w} {a} {b} ta ea op (ka ea) (kb eb)

  mbOrK : ∀ {w a b v} → a ∶ w → b ∶ w → BinE Or w a b v → (∀ {x} → eval a ≡ just x → MBz (mayBits a) x) →
          (∀ {y} → eval b ≡ just y → MBz (mayBits b) y) → MBz (orI (mayBits a) (mayBits b)) v
  mbOrK {w} {a} {b} ta tb (binE x y ea eb op) ka kb = mbOr2 {w} {a} {b} ta tb ea eb op (ka ea) (kb eb)

  mbXorK : ∀ {w a b v} → a ∶ w → b ∶ w → BinE Xor w a b v → (∀ {x} → eval a ≡ just x → MBz (mayBits a) x) →
           (∀ {y} → eval b ≡ just y → MBz (mayBits b) y) → MBz (orI (mayBits a) (mayBits b)) v
  mbXorK {w} {a} {b} ta tb (binE x y ea eb op) ka kb = mbXor2 {w} {a} {b} ta tb ea eb op (ka ea) (kb eb)

  mbShrK : ∀ {w a v} kn → Bind (eval a) (λ x → shr (bits w) x kn ≡ v) →
           (∀ {x} → eval a ≡ just x → MBz (mayBits a) x) → MBz (divI (mayBits a) (pow2 (+ kn))) v
  mbShrK {w} {a} kn (got x ea op) ka = mbShr2 {mayBits a} w kn x op (ka ea)

  mbShlK : ∀ {w a v} kn → widthOf a ≡ w → Bind (eval a) (λ x → shl (bits w) x kn ≡ v) →
           (∀ {x} → eval a ≡ just x → MBz (mayBits a) x) → MBz (andI (mulI (mayBits a) (pow2 (+ kn))) (ones a)) v
  mbShlK {w} {a} kn wa (got x ea op) ka = mbShl2 {mayBits a} {a} w kn x wa op (ka ea)
