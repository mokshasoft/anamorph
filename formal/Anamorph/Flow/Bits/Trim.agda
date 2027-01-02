-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Bits.Live, which agda2hs compiles.)
--
-- What is needed of no bit, taken out of an expression (Flow.Bits.Live's
-- trim): a value the expression has, what is left of it has too, alike on
-- the bits asked for, and it is typed at the same width. Of a typed
-- expression: the width check holds every one to it.
module Anamorph.Flow.Bits.Trim where

open import Haskell.Prelude hiding (Eq; Left; map; _>>=_; foldr; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; _*_; _^_; ⊥)
import Haskell.Prim.Maybe as HM
open import Data.Bool.Base using (_∧_; _∨_)
import Data.Bool.Properties as BP
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; ∣_∣)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; map)
open import Data.Nat.Base as ℕ using (ℕ; _^_; _∸_; _<ᵇ_; _≡ᵇ_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Product.Base using (Σ; _,_; _×_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (sym; trans; cong; cong₂; subst; subst₂)

open import Anamorph.Flow.Bits
open import Anamorph.Flow.Bits.Live
open import Anamorph.Flow.Bits.Sound using (asked; AskOn; atW-nat; bind-inv; map-inv; maskW-ok; NN)
open import Anamorph.Flow.Sem using (Floats; mach; St)
open import Anamorph.IR.Eval using (module Meaning)
open import Anamorph.IR.EvalI.Model using (mod2I-okW)
open import Anamorph.IR.Expr
open import Anamorph.IR.Range using (range; widthOf-sound)
open import Anamorph.IR.Simplify.Typing using (self)
open import Anamorph.IR.Typing
open import Anamorph.Prim using (andI; eqI)
open import Anamorph.Prim.Names.Laws using (bool; if-F; if-T)
open import Anamorph.Word using (andN; mod2; orN; trunc)
open import Anamorph.Word.BitLaws using (bitAt-below; ones-bit)
open import Anamorph.Word.Bits using (andN-bit; bitAt)
open import Anamorph.Word.Mask
open import Anamorph.Word.Slice using (≡-T)

zero-bit : ∀ i → bitAt 0 i ≡ False
zero-bit i = bitAt-below 0 0 i (s≤s z≤n) refl

-- No bit of m is in v.
Off : ℕ → ℕ → Set
Off m v = ∀ i → bitAt m i ≡ True → bitAt v i ≡ False

and-T : ∀ (a b : Bool) → (a && b) ≡ True → (a ≡ True) × (b ≡ True)
and-T True True _ = refl , refl

or-T : ∀ (a b : Bool) → (a || b) ≡ True → (a ≡ True) ⊎ (b ≡ True)
or-T True  _ _ = inj₁ refl
or-T False _ h = inj₂ h

ℤ-inj : ∀ {a b} → + a ≡ + b → a ≡ b
ℤ-inj refl = refl

eqI-≡ : ∀ a b → eqI a b ≡ True → a ≡ b
eqI-≡ (+ a)    (+ b)    h = cong +_ (NP.≡ᵇ⇒≡ a b (≡-T h))
eqI-≡ -[1+ a ] -[1+ b ] h = cong -[1+_] (NP.≡ᵇ⇒≡ a b (≡-T h))

-- a mask with nothing of k
apart : ∀ m k → eqI (andI (+ m) (+ k)) (+ 0) ≡ True → Off m k
apart m k h i t = trans (sym (cong (_∧ bitAt k i) t))
  (trans (sym (andN-bit m k i)) (trans (cong (λ z → bitAt z i) (ℤ-inj (eqI-≡ (+ andN m k) (+ 0) h))) (zero-bit i)))

-- a mask that is all of k's
within : ∀ m k → eqI (andI (+ m) (+ k)) (+ m) ≡ True → ∀ i → bitAt m i ≡ True → bitAt k i ≡ True
within m k h i t = trans (sym (cong (_∧ bitAt k i) t))
  (trans (sym (andN-bit m k i)) (trans (cong (λ z → bitAt z i) (ℤ-inj (eqI-≡ (+ andN m k) (+ m) h))) t))

module _ {cp : ℕ} (F : Floats cp) (σ : St) where
  private
    M = mach F σ
  open Meaning M using (eval)

  eval-< : ∀ {e v} → e ∶ widthOf e → eval e ≡ just v → v ℕ.< 2 ^ bits (widthOf e)
  eval-< t h = range M t h

  const-at : ∀ b k → constAt b ≡ HM.Just k → Σ ℕ (λ n → (k ≡ + n) × (eval b ≡ just n))
  const-at (Const w k) _ refl = mod2 (bits w) k , mod2I-okW w k , refl

  just-≡ : ∀ {x y : ℕ} → just x ≡ just y → x ≡ y
  just-≡ refl = refl

  -- above its width a value has no bit
  high : ∀ e {v} → e ∶ widthOf e → eval e ≡ just v → ∀ i → (i <ᵇ bits (widthOf e)) ≡ False → bitAt v i ≡ False
  high e {v} te h i l = bitAt-below (bits (widthOf e)) v i (eval-< te h) l

  masked : ∀ b m {v} → maskedBy (constAt b) (+ m) ≡ True → eval b ≡ just v → Off m v
  masked b m {v} h eb = by (constAt b) refl h
    where
    by : ∀ c → constAt b ≡ c → maskedBy c (+ m) ≡ True → Off m v
    by (HM.Just _) e t with const-at b _ e
    ... | k , refl , ek = subst (Off m) (just-≡ (trans (sym ek) eb)) (apart m k t)

  zero-ok : ∀ e m {v w} → e ∶ w → zeroOn e (+ m) ≡ True → eval e ≡ just v → Off m v
  zero-ok (Const w k) m _ z h = masked (Const w k) m z h
  zero-ok (ZExt _ a) m {v} (tZExt _ ta) z h i t = by (i <ᵇ bits (widthOf a)) refl
    where
    cut : andI (+ m) (maskW (widthOf a)) ≡ + andN m (2 ^ bits (widthOf a) ∸ 1)
    cut = cong (andI (+ m)) (maskW-ok (widthOf a))
    by : ∀ b → (i <ᵇ bits (widthOf a)) ≡ b → bitAt v i ≡ False
    by False l = high a (self ta) h i l
    by True  l = zero-ok a (andN m (2 ^ bits (widthOf a) ∸ 1)) ta (subst (λ c → zeroOn a c ≡ True) cut z) h i
                   (trans (andN-bit m _ i) (cong₂ _∧_ t (trans (ones-bit (bits (widthOf a)) i) l)))
  zero-ok (Bin And a b) m (tBin ta tb) z h i t =
    let (x , ea , h1) = bind-inv (eval a) h
        (y , eb , h2) = bind-inv (eval b) h1
        w = bits (widthOf a)
        offˡ : Off m x → bitAt (Anamorph.Word.and w x y) i ≡ False
        offˡ p = trans (and-bit w x y i) (cong (λ c → (c ∧ bitAt y i) ∧ (i <ᵇ w)) (p i t))
        offʳ : Off m y → bitAt (Anamorph.Word.and w x y) i ≡ False
        offʳ p = trans (and-bit w x y i) (cong (_∧ (i <ᵇ w)) (trans (cong (bitAt x i ∧_) (p i t)) (BP.∧-zeroʳ (bitAt x i))))
        by₂ : (zeroOn a (+ m) ≡ True) ⊎ (zeroOn b (+ m) ≡ True) → bitAt (Anamorph.Word.and w x y) i ≡ False
        by₂ = λ { (inj₁ q) → offˡ (zero-ok a m ta q ea) ; (inj₂ q) → offʳ (zero-ok b m tb q eb) }
        by₁ : (maskedBy (constAt b) (+ m) ≡ True) ⊎ ((zeroOn a (+ m) || zeroOn b (+ m)) ≡ True) → bitAt (Anamorph.Word.and w x y) i ≡ False
        by₁ = λ { (inj₁ q) → offʳ (masked b m q eb) ; (inj₂ q) → by₂ (or-T _ _ q) }
    in trans (cong (λ v → bitAt v i) (sym (just-≡ h2))) (by₁ (or-T _ _ z))
  zero-ok (Bin Or a b) m (tBin ta tb) z h i t =
    let (x , ea , h1) = bind-inv (eval a) h
        (y , eb , h2) = bind-inv (eval b) h1
        (za , zb)     = and-T _ _ z
        w = bits (widthOf a)
    in trans (cong (λ v → bitAt v i) (sym (just-≡ h2)))
         (trans (or-bit w x y i) (cong₂ (λ p q → (p ∨ q) ∧ (i <ᵇ w)) (zero-ok a m ta za ea i t) (zero-ok b m tb zb eb i t)))

  -- -------------------------------------------------------------------------
  -- trim

  -- What is left of e, as asked.
  record Left (e : Expr) (ask : Ask) (v : ℕ) (e′ : Expr) : Set where
    constructor left
    field
      val  : ℕ
      runs : eval e′ ≡ just val
      as   : AskOn ask v val
      typ  : e′ ∶ widthOf e
  open Left public

  wide : ∀ {e ask v e′} → Left e ask v e′ → widthOf e′ ≡ widthOf e
  wide l = widthOf-sound (typ l)

  val-< : ∀ {e ask v e′} (l : Left e ask v e′) → val l ℕ.< 2 ^ bits (widthOf e)
  val-< l = range M (typ l) (runs l)

  same : ∀ e ask {v w} → e ∶ w → eval e ≡ just v → Left e ask v e
  same e Every    te h = left _ h refl (self te)
  same e (Only m) te h = left _ h (on-refl ∣ m ∣ _) (self te)

  -- alike on the mask that is asked for at the width, of values of that width
  as-asked : ∀ w ask m {x y} → NN ask → atW w ask ≡ + m → x ℕ.< 2 ^ bits w → y ℕ.< 2 ^ bits w → On m x y → AskOn ask x y
  as-asked w ask m {x} {y} nn em lx ly p =
    subst₂ (AskOn ask) (id′ lx) (id′ ly) (asked w ask {+ x} {+ y} m nn em (subst₂ (On m) (sym (id′ lx)) (sym (id′ ly)) p))
    where
    id′ : ∀ {z} → z ℕ.< 2 ^ bits w → mod2 (bits w) (+ z) ≡ z
    id′ = Anamorph.Word.Laws.mod2-id (bits w)
      where import Anamorph.Word.Laws

  module _ (a b : Expr) (ta : a ∶ widthOf a) (tb : b ∶ widthOf a) (ask : Ask) (nn : NN ask) (m : ℕ) (em : atW (widthOf a) ask ≡ + m)
           {x y : ℕ} (ea : eval a ≡ just x) (eb : eval b ≡ just y)
           (a′ b′ : Expr) (la : Left a (Only (+ m)) x a′) (lb : Left b (Only (+ m)) y b′) where
    private
      w = bits (widthOf a)
      x<  = eval-< ta ea
      y<  = range M tb eb
      xy  = Anamorph.Word.or w x y
      xy< = Anamorph.Word.Laws.mod2-< w (+ orN x y)
        where import Anamorph.Word.Laws
      wa< : val la ℕ.< 2 ^ w
      wa< = val-< la
      tb′ : b′ ∶ widthOf a
      tb′ = subst (b′ ∶_) (widthOf-sound tb) (typ lb)

    -- the right operand idle: the left one
    or-left : Off m y → Left (Bin Or a b) ask xy a′
    or-left off = left (val la) (runs la) (as-asked (widthOf a) ask m nn em xy< wa< on′) (typ la)
      where
      on′ : On m xy (val la)
      on′ i t = trans (or-bit w x y i) (trans (cong (λ c → (bitAt x i ∨ c) ∧ (i <ᵇ w)) (off i t))
        (trans (cong (_∧ (i <ᵇ w)) (BP.∨-identityʳ (bitAt x i))) (trans (by (i <ᵇ w) refl) (as la i t))))
        where by : ∀ c → (i <ᵇ w) ≡ c → (bitAt x i ∧ (i <ᵇ w)) ≡ bitAt x i
              by True  l = trans (cong (bitAt x i ∧_) l) (BP.∧-identityʳ (bitAt x i))
              by False l = trans (cong (bitAt x i ∧_) l) (trans (BP.∧-zeroʳ (bitAt x i)) (sym (bitAt-below w x i x< l)))

    or-right : Off m x → Left (Bin Or a b) ask xy b′
    or-right off = left (val lb) (runs lb) (as-asked (widthOf a) ask m nn em xy< wb< on′) tb′
      where
      wb< : val lb ℕ.< 2 ^ w
      wb< = range M tb′ (runs lb)
      on′ : On m xy (val lb)
      on′ i t = trans (or-bit w x y i) (trans (cong (λ c → (c ∨ bitAt y i) ∧ (i <ᵇ w)) (off i t)) (trans (by (i <ᵇ w) refl) (as lb i t)))
        where by : ∀ c → (i <ᵇ w) ≡ c → (bitAt y i ∧ (i <ᵇ w)) ≡ bitAt y i
              by True  l = trans (cong (bitAt y i ∧_) l) (BP.∧-identityʳ (bitAt y i))
              by False l = trans (cong (bitAt y i ∧_) l) (trans (BP.∧-zeroʳ (bitAt y i)) (sym (bitAt-below w y i y< l)))

    or-both : Left (Bin Or a b) ask xy (Bin Or a′ b′)
    or-both = left (Anamorph.Word.or w (val la) (val lb))
      (trans (cong₂ (λ p q → p >>= λ x → q >>= λ y → just (Anamorph.Word.or (bits (widthOf a′)) x y)) (runs la) (runs lb))
             (cong (λ z → just (Anamorph.Word.or (bits z) (val la) (val lb))) (wide la)))
      (asked (widthOf a) ask {+ orN x y} {+ orN (val la) (val lb)} m nn em (on-or w m (as la) (as lb))) (tBin (typ la) tb′)

    idle-off : ∀ e {v} → e ∶ widthOf a → eval e ≡ just v → idle e (+ m) ≡ True → Off m v
    idle-off e te h t = let (z , _) = and-T _ _ t in zero-ok e m te z h

    or-by : Left (Bin Or a b) ask xy (trimOr (+ m) a b a′ b′)
    or-by = by (bool (idle b (+ m)))
      where
      G : Expr → Set
      G = Left (Bin Or a b) ask xy
      R : Expr
      R = if idle a (+ m) then b′ else Bin Or a′ b′
      by₂ : idle a (+ m) ≡ True ⊎ idle a (+ m) ≡ False → G R
      by₂ (inj₁ t) = subst G (sym (if-T t)) (or-right (idle-off a ta ea t))
      by₂ (inj₂ f) = subst G (sym (if-F f)) or-both
      by : idle b (+ m) ≡ True ⊎ idle b (+ m) ≡ False → G (trimOr (+ m) a b a′ b′)
      by (inj₁ t) = subst G (sym (if-T t)) (or-left (idle-off b tb eb t))
      by (inj₂ f) = subst G (sym (if-F f)) (by₂ (bool _))

  module _ (a b : Expr) (ta : a ∶ widthOf a) (tb : b ∶ widthOf a) (ask : Ask) (nn : NN ask) (m : ℕ) (em : atW (widthOf a) ask ≡ + m)
           {x y : ℕ} (ea : eval a ≡ just x) (eb : eval b ≡ just y)
           (a′ : Expr) (la : Left a (Only (+ m)) x a′) where
    private
      w = bits (widthOf a)
      x<  = eval-< ta ea
      xy  = Anamorph.Word.and w x y
      xy< = Anamorph.Word.Laws.mod2-< w (+ andN x y)
        where import Anamorph.Word.Laws
      wa< : val la ℕ.< 2 ^ w
      wa< = val-< la

    and-both : Left (Bin And a b) ask xy (Bin And a′ b)
    and-both = left (Anamorph.Word.and w (val la) y)
      (trans (cong₂ (λ p q → p >>= λ x → q >>= λ y → just (Anamorph.Word.and (bits (widthOf a′)) x y)) (runs la) eb)
             (cong (λ z → just (Anamorph.Word.and (bits z) (val la) y)) (wide la)))
      (asked (widthOf a) ask {+ andN x y} {+ andN (val la) y} m nn em (on-and w m {x} {val la} {y} {y} (as la) (on-refl m y))) (tBin (typ la) tb)

    and-left : (∀ i → bitAt m i ≡ True → bitAt y i ≡ True) → Left (Bin And a b) ask xy a′
    and-left all′ = left (val la) (runs la) (as-asked (widthOf a) ask m nn em xy< wa< on′) (typ la)
      where
      on′ : On m xy (val la)
      on′ i t = trans (and-bit w x y i) (trans (cong (λ c → (bitAt x i ∧ c) ∧ (i <ᵇ w)) (all′ i t))
        (trans (cong (_∧ (i <ᵇ w)) (BP.∧-identityʳ (bitAt x i))) (trans (by (i <ᵇ w) refl) (as la i t))))
        where by : ∀ c → (i <ᵇ w) ≡ c → (bitAt x i ∧ (i <ᵇ w)) ≡ bitAt x i
              by True  l = trans (cong (bitAt x i ∧_) l) (BP.∧-identityʳ (bitAt x i))
              by False l = trans (cong (bitAt x i ∧_) l) (trans (BP.∧-zeroʳ (bitAt x i)) (sym (bitAt-below w x i x< l)))

    and-by : ∀ c → constAt b ≡ c → Left (Bin And a b) ask xy (trimAnd (+ m) a′ c b)
    and-by HM.Nothing  _ = and-both
    and-by (HM.Just _) e with const-at b _ e
    ... | k , refl , ek = by (bool (eqI (andI (+ m) (+ k)) (+ m)))
      where
      by : eqI (andI (+ m) (+ k)) (+ m) ≡ True ⊎ eqI (andI (+ m) (+ k)) (+ m) ≡ False
         → Left (Bin And a b) ask xy (trimAnd (+ m) a′ (HM.Just (+ k)) b)
      by (inj₁ t) = subst (Left (Bin And a b) ask xy) (sym (if-T t))
                      (and-left (subst (λ z → ∀ i → bitAt m i ≡ True → bitAt z i ≡ True) (just-≡ (trans (sym ek) eb)) (within m k t)))
      by (inj₂ f) = subst (Left (Bin And a b) ask xy) (sym (if-F f)) and-both

  trim-ok : ∀ e ask {v w} → e ∶ w → NN ask → eval e ≡ just v → Left e ask v (trim e ask)
  trim-ok (Bin Or a b) ask (tBin ta tb) nn h =
    let (m , em)      = atW-nat (widthOf a) ask nn
        (x , ea , h1) = bind-inv (eval a) h
        (y , eb , h2) = bind-inv (eval b) h1
    in subst (λ v → Left (Bin Or a b) ask v (trim (Bin Or a b) ask)) (just-≡ h2)
         (subst (λ z → Left (Bin Or a b) ask (Anamorph.Word.or (bits (widthOf a)) x y) (trimOr z a b (trim a (Only z)) (trim b (Only z)))) (sym em)
           (or-by a b (self ta) (subst (b ∶_) (sym (widthOf-sound ta)) tb) ask nn m em ea eb _ _ (trim-ok a (Only (+ m)) ta tt ea) (trim-ok b (Only (+ m)) tb tt eb)))
  trim-ok (Bin And a b) ask (tBin ta tb) nn h =
    let (m , em)      = atW-nat (widthOf a) ask nn
        (x , ea , h1) = bind-inv (eval a) h
        (y , eb , h2) = bind-inv (eval b) h1
    in subst (λ v → Left (Bin And a b) ask v (trim (Bin And a b) ask)) (just-≡ h2)
         (subst (λ z → Left (Bin And a b) ask (Anamorph.Word.and (bits (widthOf a)) x y) (trimAnd z (trim a (Only z)) (constAt b) b)) (sym em)
           (and-by a b (self ta) (subst (b ∶_) (sym (widthOf-sound ta)) tb) ask nn m em ea eb _ (trim-ok a (Only (+ m)) ta tt ea) (constAt b) refl))
  trim-ok (ZExt w a) ask (tZExt lt ta) nn h =
    let l = trim-ok a ask ta nn h
    in left (val l) (runs l) (as l) (tZExt lt (subst (trim a ask ∶_) (widthOf-sound ta) (typ l)))
  trim-ok (Trunc w a) ask (tTrunc lt ta) nn h =
    let (m , em)      = atW-nat w ask nn
        (x , ea , hv) = map-inv (eval a) h
        cut = cong₂ andI em (maskW-ok w)
        l   = trim-ok a (Only (+ andN m (2 ^ bits w ∸ 1))) ta tt ea
    in subst (λ z → Left (Trunc w a) ask _ (Trunc w (trim a (Only z)))) (sym cut)
         (left (mod2 (bits w) (+ val l)) (cong (map (trunc (bits (widthOf (trim a (Only (+ andN m (2 ^ bits w ∸ 1)))))) (bits w))) (runs l))
           (subst (λ v → AskOn ask v (mod2 (bits w) (+ val l))) hv (asked w ask {+ x} {+ val l} m nn em (on-trunc (bits w) m (as l))))
           (tTrunc lt (subst (trim a (Only (+ andN m (2 ^ bits w ∸ 1))) ∶_) (widthOf-sound ta) (typ l))))
  trim-ok (Bin Xor a b)    ask te nn h = same (Bin Xor a b) ask te h
  trim-ok (Bin Add a b)    ask te nn h = same (Bin Add a b) ask te h
  trim-ok (Bin Sub a b)    ask te nn h = same (Bin Sub a b) ask te h
  trim-ok (Bin Mul a b)    ask te nn h = same (Bin Mul a b) ask te h
  trim-ok (Bin UDiv a b)   ask te nn h = same (Bin UDiv a b) ask te h
  trim-ok (Bin UMod a b)   ask te nn h = same (Bin UMod a b) ask te h
  trim-ok (Bin SDiv a b)   ask te nn h = same (Bin SDiv a b) ask te h
  trim-ok (Bin SMod a b)   ask te nn h = same (Bin SMod a b) ask te h
  trim-ok (Bin UMulHi a b) ask te nn h = same (Bin UMulHi a b) ask te h
  trim-ok (Bin SMulHi a b) ask te nn h = same (Bin SMulHi a b) ask te h
  trim-ok (Bin (Fp o) a b) ask te nn h = same (Bin (Fp o) a b) ask te h
  trim-ok (Const w k)      ask te nn h = same (Const w k) ask te h
  trim-ok (RegE r)         ask te nn h = same (RegE r) ask te h
  trim-ok (MemE w a)       ask te nn h = same (MemE w a) ask te h
  trim-ok (Shift o a b)    ask te nn h = same (Shift o a b) ask te h
  trim-ok (Rel o a b)      ask te nn h = same (Rel o a b) ask te h
  trim-ok (Logic o a b)    ask te nn h = same (Logic o a b) ask te h
  trim-ok (Not a)          ask te nn h = same (Not a) ask te h
  trim-ok (Un o a)         ask te nn h = same (Un o a) ask te h
  trim-ok (SExt w a)       ask te nn h = same (SExt w a) ask te h
  trim-ok (Sel c a b)      ask te nn h = same (Sel c a b) ask te h
  trim-ok (Unk w t)        ask te nn h = same (Unk w t) ask te h
