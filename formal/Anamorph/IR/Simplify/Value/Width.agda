-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- The rules of the comparisons and the widths keep every value:
-- a comparison of a value with itself or with 0,
-- ZExt, SExt and Trunc of one another, a narrowed value widened back as
-- masks, Inv of a choice of two constants, and resize at every pair of
-- widths.

open import Anamorph.IR.Eval using (Machine)
open import Anamorph.IR.Simplify.Value.Laws using (FloatLaws)

module Anamorph.IR.Simplify.Value.Width (M : Machine) (L : FloatLaws M) where

open import Agda.Builtin.Equality using (_≡_; refl)
import Data.Bool.Base
open import Data.Bool.Base using (T; _∧_) renaming (if_then_else_ to bif_then_else_)
open import Data.Integer.Base as ℤ using (+_; -[1+_])
import Data.Integer.Properties as ℤP
import Data.Maybe.Base as DM
open import Data.Maybe.Base using (just)
open import Data.Nat.Base as ℕ using (ℕ; _<_; _≤_; _^_; _∸_; _≡ᵇ_)
import Data.Nat.Properties as NP
open import Data.Product.Base using (_×_; _,_; proj₁)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (cong; subst; sym; trans)

open import Haskell.Prim using (Bool; True; False; if_then_else_)
open import Haskell.Prim.Maybe using (Maybe; Just; Nothing)
open import Haskell.Prim.Bool using (_&&_)
open import Haskell.Prim.Integer using (iNumberInteger)

open import Anamorph.IR.Expr
open import Anamorph.IR.Typing
open import Anamorph.IR.Eval using (module Meaning)
open import Anamorph.IR.Equal using (eqE)
open import Anamorph.IR.EvalI using (bitsI)
open import Anamorph.IR.EvalI.Model using (bitsI-ok)
open import Anamorph.IR.Range using (widthOf-sound; range)
open import Anamorph.IR.Simplify
open import Anamorph.Fuel
open import Anamorph.IR.Simplify.Views
open import Anamorph.IR.Simplify.Typing using (&&-l; TM; R; SR; cnst-t; eqW-sound; unnarrowed-T)
open import Anamorph.Prim using (subI; negI; pow2)
open import Anamorph.Word using (andN; orN; mod2; and; or; inv; signed; ule; ult; sext; trunc)
open import Anamorph.Word.Laws using (mod2-id; mod2-mod2; mod2-mod2ℤ; mod2-signed; signed-small; signed-sext)
open import Anamorph.Word.Bits using (bitAt; bit-ext; andN-bit; mod-bit)
open import Anamorph.Word.BitLaws using (ones-bit; and-id; or-id)
open import Anamorph.Word.Ring using (jinj)
import Anamorph.Word.Shift as WS

open Meaning M
open import Anamorph.IR.Simplify.Value.Base M
open import Anamorph.IR.Simplify.Value.BinSem M using (binV; cv; selE; SelV; selv; sel↓)
open import Anamorph.IR.Simplify.Value.Bounds M using (pow-1)
open import Anamorph.IR.Simplify.Value.Logic M L using (rel↓; RelV; relv)
open import Anamorph.IR.Simplify.Value.Bin M L using (bin-ok)

-- ---------------------------------------------------------------------------
-- Widths as numbers

bits< : ∀ {u w} → u <W w → bits u < bits w
bits< 1<8   = NP.<ᵇ⇒< 1 8 tt
bits< 1<16  = NP.<ᵇ⇒< 1 16 tt
bits< 1<32  = NP.<ᵇ⇒< 1 32 tt
bits< 1<64  = NP.<ᵇ⇒< 1 64 tt
bits< 8<16  = NP.<ᵇ⇒< 8 16 tt
bits< 8<32  = NP.<ᵇ⇒< 8 32 tt
bits< 8<64  = NP.<ᵇ⇒< 8 64 tt
bits< 16<32 = NP.<ᵇ⇒< 16 32 tt
bits< 16<64 = NP.<ᵇ⇒< 16 64 tt
bits< 32<64 = NP.<ᵇ⇒< 32 64 tt

bits≤ : ∀ {u w} → u <W w → bits u ≤ bits w
bits≤ lt = NP.<⇒≤ (bits< lt)

lift : ∀ {u w x} → bits u ≤ bits w → x < 2 ^ bits u → x < 2 ^ bits w
lift le lt = NP.<-≤-trans lt (NP.^-monoʳ-≤ 2 le)

pred<ᵇ : ∀ m → 0 < m → ((m ∸ 1) ℕ.<ᵇ m) ≡ True
pred<ᵇ (ℕ.suc m) _ = WS.<ᵇ-true (NP.n<1+n m)

ones< : ∀ n → 2 ^ n ∸ 1 < 2 ^ n
ones< n = WS.<ᵇ-T (2 ^ n ∸ 1) (2 ^ n) (pred<ᵇ (2 ^ n) (NP.m^n>0 2 n))

-- x mod 2^v: its low v bits
modAnd : ∀ v x → mod2 v (+ x) ≡ andN x (2 ^ v ∸ 1)
modAnd v x =
  bit-ext (mod2 v (+ x)) (andN x (2 ^ v ∸ 1))
    (λ i → trans (mod-bit v x i) (sym (trans (andN-bit x (2 ^ v ∸ 1) i) (cong (bitAt x i ∧_) (ones-bit v i)))))

onesWE : ∀ v → onesW v ≡ + (2 ^ bits v ∸ 1)
onesWE v = trans (cong (λ z → subI (pow2 z) (+ 1)) (bitsI-ok v)) (pow-1 (bits v))

-- ---------------------------------------------------------------------------
-- A maybe-expression that keeps the values of e, when it is one

KE : Expr → Maybe Expr → Set
KE e (Just e') = e ⊑ e'
KE e Nothing   = ⊤

orElse-ok : ∀ {e} r d → KE e r → e ⊑ d → e ⊑ orElseM r d
orElse-ok (Just _) _ k _  = k
orElse-ok Nothing  _ _ kd = kd

KE-pre : ∀ {e e1} r → e ⊑ e1 → KE e1 r → KE e r
KE-pre (Just _) k k1 = ⊑-trans k k1
KE-pre Nothing  _ _  = tt

-- ---------------------------------------------------------------------------
-- Comparisons

relK′ : ∀ {o a b k c0 z} → (∀ x y → eval a ≡ just x → eval b ≡ just y → relOp o (bits (widthOf a)) x y ≡ just c0) →
        eval (cnst W1 k) ≡ just (bool c0) → RelV o a b z → eval (cnst W1 k) ≡ just z
relK′ h ek (relv x y c ex ey ec bc) = trans ek (cong just (trans (cong bool (jinj (trans (sym (h x y ex ey)) ec))) bc))

relK : ∀ o a b k c0 → (∀ x y → eval a ≡ just x → eval b ≡ just y → relOp o (bits (widthOf a)) x y ≡ just c0) →
       eval (cnst W1 k) ≡ just (bool c0) → Rel o a b ⊑ cnst W1 k
relK o a b k c0 h ek = refines (λ p → relK′ {o} {a} {b} {k} {c0} h ek (rel↓ o a b p))

≡ᵇ-same : ∀ x y → x ≡ y → (x ≡ᵇ y) ≡ True
≡ᵇ-same x _ refl = WS.T⇒≡ (NP.≡⇒≡ᵇ x x refl)

same-xy : ∀ {a b x y} → eval a ≡ eval b → eval a ≡ just x → eval b ≡ just y → x ≡ y
same-xy s ex ey = jinj (trans (sym ex) (trans s ey))

zero-y : ∀ {b y} → eval b ≡ just 0 → eval b ≡ just y → y ≡ 0
zero-y e0 ey = jinj (trans (sym ey) e0)

rel-ok : ∀ {w o a b} → rel-V o a b → a ∶ w → b ∶ w → Rel o a b ⊑ rel o a b
rel-ok (rel-1 a b) ta tb =
  if-elim (λ z → Rel Eq a b ⊑ z) (eqE a b && stable a)
    (λ g → relK Eq a b (+ 1) True
             (λ x y ex ey → cong just (≡ᵇ-same x y (same-xy {a} {b} (proj₁ (eqE-ok a b (&&-l (eqE a b) _ g))) ex ey))) refl)
    (λ _ → ⊑-refl)
rel-ok (rel-2 a b) ta tb =
  if-elim (λ z → Rel Ne a b ⊑ z) (eqE a b && stable a)
    (λ g → relK Ne a b (+ 0) False
             (λ x y ex ey → cong (λ t → just (Data.Bool.Base.not t))
                                 (≡ᵇ-same x y (same-xy {a} {b} (proj₁ (eqE-ok a b (&&-l (eqE a b) _ g))) ex ey))) refl)
    (λ _ → ⊑-refl)
rel-ok (rel-3 a b) ta tb =
  if-elim (λ z → Rel UGe a b ⊑ z) (isK (+ 0) b && stable a)
    (λ g → relK UGe a b (+ 1) True
             (λ x y ex ey → cong (λ t → just (ule t x)) (zero-y {b} (isK-E 0 tb (&&-l (isK (+ 0) b) _ g)) ey)) refl)
    (λ _ → ⊑-refl)
rel-ok (rel-4 a b) ta tb =
  if-elim (λ z → Rel ULt a b ⊑ z) (isK (+ 0) b && stable a)
    (λ g → relK ULt a b (+ 0) False
             (λ x y ex ey → cong (λ t → just (ult x t)) (zero-y {b} (isK-E 0 tb (&&-l (isK (+ 0) b) _ g)) ey)) refl)
    (λ _ → ⊑-refl)
rel-ok (rel-5 _ _ _ eq) _ _ = ⊑-≡ eq ⊑-refl

-- ---------------------------------------------------------------------------
-- A narrowed value widened back: masks of the whole value

truncUn′ : ∀ {w v x val} → v <W w → x ∶ w →
           Bind (eval x) (λ xv → mod2 (bits v) (+ xv) ≡ val) → eval (Bin And x (cnst w (onesW v))) ≡ just val
truncUn′ {w} {v} {x} lt tx (got xv ex r) =
  trans (binV And (cnst w (onesW v)) tx ex (cnstE w (onesW v)))
    (cong just (trans (cong (λ z → and (bits w) xv (mod2 (bits w) z)) (onesWE v))
      (trans (cong (and (bits w) xv) (mod2-id (bits w) (lift (bits≤ lt) (ones< (bits v)))))
        (trans (and-id (bits w) xv _ (range M tx ex)) (trans (sym (modAnd (bits v) xv)) r)))))

truncUn : ∀ {w v x} → v <W w → x ∶ w → ZExt w (Trunc v x) ⊑ Bin And x (cnst w (onesW v))
truncUn {w} {v} {x} lt tx = refines (λ p → truncUn′ {w} {v} {x} lt tx (map↓ (trunc (bits (widthOf x)) (bits v)) (eval x) p))

andUn′ : ∀ {u w a a'' kn val} → a ∶ u → a'' ∶ w → kn < 2 ^ bits u → bits u ≤ bits w → ZExt w a ⊑ a'' →
         BinE And u a (Const u (+ kn)) val → eval (Bin And a'' (cnst w (+ kn))) ≡ just val
andUn′ {u} {w} {kn = kn} ta ta'' lk le k (binE xv kv ex ek op) =
  trans (binV And (cnst w (+ kn)) ta'' (run k ex) (cnstE w (+ kn)))
    (cong just (trans (cong (and (bits w) xv) (mod2-id (bits w) (lift le lk)))
      (trans (and-id (bits w) xv kn (lift le (range M ta ex)))
        (trans (cong (andN xv) (sym (cv {u} ek lk))) (trans (sym (and-id (bits u) xv kv (range M ta ex))) (jinj op))))))

orUn′ : ∀ {u w a a'' kn val} → a ∶ u → a'' ∶ w → kn < 2 ^ bits u → bits u ≤ bits w → ZExt w a ⊑ a'' →
        BinE Or u a (Const u (+ kn)) val → eval (Bin Or a'' (cnst w (+ kn))) ≡ just val
orUn′ {u} {w} {kn = kn} ta ta'' lk le k (binE xv kv ex ek op) =
  trans (binV Or (cnst w (+ kn)) ta'' (run k ex) (cnstE w (+ kn)))
    (cong just (trans (cong (or (bits w) xv) (mod2-id (bits w) (lift le lk)))
      (trans (or-id (bits w) xv kn (lift le (range M ta ex)) (lift le lk))
        (trans (cong (orN xv) (sym (cv {u} ek lk)))
          (trans (sym (or-id (bits u) xv kv (range M ta ex) (subst (_< 2 ^ bits u) (sym (cv {u} ek lk)) lk))) (jinj op))))))

mapAnd : ∀ {u w a kn} r → a ∶ u → kn < 2 ^ bits u → bits u ≤ bits w → TM w r → KE (ZExt w a) r →
         KE (ZExt w (Bin And a (Const u (+ kn)))) (mapE (λ a' → bin deep And a' (cnst w (+ kn))) r)
mapAnd {u} {w} {a} {kn} (Just a'') ta lk le ta'' k =
  ⊑-trans (refines (λ p → andUn′ ta ta'' lk le k (binE↓ {And} {u} {a} {Const u (+ kn)} ta p)))
          (bin-ok deep And a'' (cnst w (+ kn)) ta'' (cnst-t w (+ kn)))
mapAnd Nothing _ _ _ _ _ = tt

mapOr : ∀ {u w a kn} r → a ∶ u → kn < 2 ^ bits u → bits u ≤ bits w → TM w r → KE (ZExt w a) r →
        KE (ZExt w (Bin Or a (Const u (+ kn)))) (mapE (λ a' → bin deep Or a' (cnst w (+ kn))) r)
mapOr {u} {w} {a} {kn} (Just a'') ta lk le ta'' k =
  ⊑-trans (refines (λ p → orUn′ ta ta'' lk le k (binE↓ {Or} {u} {a} {Const u (+ kn)} ta p)))
          (bin-ok deep Or a'' (cnst w (+ kn)) ta'' (cnst-t w (+ kn)))
mapOr Nothing _ _ _ _ _ = tt

truncCase : ∀ {v u w x} → v <W u → x ∶ u → u ≡ w → ZExt w (Trunc v x) ⊑ bin deep And x (cnst w (onesW v))
truncCase {v} {u} {x = x} lt tx refl =
  ⊑-trans (truncUn lt tx) (bin-ok deep And x (cnst u (onesW v)) tx (cnst-t u (onesW v)))

unnarrowed-ok : ∀ {u w e} → unnarrowed-V w e → e ∶ u → bits u ≤ bits w → KE (ZExt w e) (unnarrowed w e)
unnarrowed-ok {w = w} (unnarrowed-1 _ v x) (tTrunc lt tx) _ =
  if-elim (λ z → KE (ZExt w (Trunc v x)) z) (eqW w (widthOf x))
    (λ p → truncCase lt tx (trans (sym (widthOf-sound tx)) (sym (eqW-sound w (widthOf x) p))))
    (λ _ → tt)
unnarrowed-ok {w = w} (unnarrowed-2 _ a _ _) (tBin ta (tConst {n = kn} lk)) le =
  mapAnd (unnarrowed w a) ta lk le (unnarrowed-T (unnarrowed-v w a) ta) (unnarrowed-ok (unnarrowed-v w a) ta le)
unnarrowed-ok {w = w} (unnarrowed-3 _ a _ _) (tBin ta (tConst {n = kn} lk)) le =
  mapOr (unnarrowed w a) ta lk le (unnarrowed-T (unnarrowed-v w a) ta) (unnarrowed-ok (unnarrowed-v w a) ta le)
unnarrowed-ok {w = w} {e} (unnarrowed-4 _ _ eq) _ _ = subst (KE (ZExt w e)) (sym eq) tt

-- ---------------------------------------------------------------------------
-- Widened, narrowed: to a width, the value at that width

zextTo-ok : ∀ w x → KE (ZExt w x) (zextTo w x)
zextTo-ok w x =
  if-elim (KE (ZExt w x)) (eqW (widthOf x) w) (λ _ → refines (λ p → p))
    (λ _ → if-elim (KE (ZExt w x)) (ltW (widthOf x) w) (λ _ → ⊑-refl) (λ _ → tt))

sextSelf : ∀ {u w x xv} → x ∶ u → widthOf x ≡ w → xv < 2 ^ bits u → sext (bits (widthOf x)) (bits w) xv ≡ xv
sextSelf {u} {w} {x} {xv} tx e lx =
  trans (cong (λ z → mod2 (bits w) (signed (bits z) xv)) e)
    (trans (mod2-signed {bits w} {bits w} NP.≤-refl xv)
      (mod2-id (bits w) (subst (λ z → xv < 2 ^ bits z) (trans (sym (widthOf-sound tx)) e) lx)))

sextEq : ∀ {u w x val} → x ∶ u → widthOf x ≡ w →
         Bind (eval x) (λ xv → sext (bits (widthOf x)) (bits w) xv ≡ val) → eval x ≡ just val
sextEq tx e (got xv ex r) = trans ex (cong just (trans (sym (sextSelf tx e (range M tx ex))) r))

sextTo-ok : ∀ {u} w x → x ∶ u → KE (SExt w x) (sextTo w x)
sextTo-ok w x tx =
  if-elim (KE (SExt w x)) (eqW (widthOf x) w)
    (λ g → refines (λ p → sextEq {w = w} {x} tx (eqW-sound (widthOf x) w g) (map↓ (sext (bits (widthOf x)) (bits w)) (eval x) p)))
    (λ _ → if-elim (KE (SExt w x)) (ltW (widthOf x) w) (λ _ → ⊑-refl) (λ _ → tt))

truncEq : ∀ {u w x val} → x ∶ u → widthOf x ≡ w →
          Bind (eval x) (λ xv → trunc (bits (widthOf x)) (bits w) xv ≡ val) → eval x ≡ just val
truncEq {u} {w} tx e (got xv ex r) =
  trans ex (cong just (trans (sym (mod2-id (bits w) (subst (λ z → xv < 2 ^ bits z) (trans (sym (widthOf-sound tx)) e) (range M tx ex)))) r))

truncTo-ok : ∀ {u} w x → x ∶ u → KE (Trunc w x) (truncTo w x)
truncTo-ok w x tx =
  if-elim (KE (Trunc w x)) (eqW (widthOf x) w)
    (λ g → refines (λ p → truncEq {w = w} {x} tx (eqW-sound (widthOf x) w g) (map↓ (trunc (bits (widthOf x)) (bits w)) (eval x) p)))
    (λ _ → if-elim (KE (Trunc w x)) (ltW w (widthOf x)) (λ _ → ⊑-refl) (λ _ → tt))

-- ---------------------------------------------------------------------------
-- ZExt, SExt of one another

sextSext″ : ∀ {u v w x s val} → u <W v → x ∶ u → sext (bits v) (bits w) s ≡ val →
            Bind (eval x) (λ xv → sext (bits (widthOf x)) (bits v) xv ≡ s) → eval (SExt w x) ≡ just val
sextSext″ {u} {v} {w} {x} lt tx r (got xv ex r2) =
  trans (map≡ ex (sext (bits (widthOf x)) (bits w)))
    (cong just (trans (sym (cong (mod2 (bits w))
                         (signed-sext {bits (widthOf x)} {bits v} {xv}
                           (subst (λ z → bits z < bits v) (sym (widthOf-sound tx)) (bits< lt))
                           (subst (λ z → xv < 2 ^ bits z) (sym (widthOf-sound tx)) (range M tx ex)))))
      (trans (cong (λ z → mod2 (bits w) (signed (bits v) z)) r2) r)))

sextSext′ : ∀ {u v w x val} → u <W v → x ∶ u →
            Bind (eval (SExt v x)) (λ s → sext (bits v) (bits w) s ≡ val) → eval (SExt w x) ≡ just val
sextSext′ {u} {v} {w} {x} lt tx (got s es r) = sextSext″ {u} {v} {w} {x} lt tx r (map↓ (sext (bits (widthOf x)) (bits v)) (eval x) es)

sextSext : ∀ {u v w x} → u <W v → x ∶ u → SExt w (SExt v x) ⊑ SExt w x
sextSext {u} {v} {w} {x} lt tx = refines (λ p → sextSext′ {u} {v} {w} {x} lt tx (map↓ (sext (bits v) (bits w)) (eval (SExt v x)) p))

sextZext′ : ∀ {u v w x val} → u <W v → v <W w → x ∶ u →
            Bind (eval x) (λ xv → sext (bits v) (bits w) xv ≡ val) → eval x ≡ just val
sextZext′ {u} {v} {w} lt lt2 tx (got xv ex r) =
  trans ex (cong just (sym (trans (sym r)
    (trans (cong (mod2 (bits w)) (signed-small (bits v) xv (NP.<-≤-trans (range M tx ex) (NP.^-monoʳ-≤ 2 (NP.∸-monoˡ-≤ 1 (bits< lt))))))
      (mod2-id (bits w) (lift (NP.≤-trans (bits≤ lt) (bits≤ lt2)) (range M tx ex)))))))

sextZext : ∀ {u v w x} → u <W v → v <W w → x ∶ u → SExt w (ZExt v x) ⊑ ZExt w x
sextZext {u} {v} {w} {x} lt lt2 tx = refines (λ p → sextZext′ {u} {v} {w} {x} lt lt2 tx (map↓ (sext (bits v) (bits w)) (eval x) p))

zextOf-ok : ∀ {v w a a'} → zextOf-V w a a' → v <W w → a ∶ v → a ≡ a' → ZExt w a ⊑ zextOf w a a'
zextOf-ok (zextOf-1 w a _ x) lt ta refl =
  orElse-ok (zextTo w x) (ZExt w a) (KE-pre (zextTo w x) (refines (λ p → p)) (zextTo-ok w x)) ⊑-refl
zextOf-ok (zextOf-2 w a _ _ _) lt ta _ =
  orElse-ok (unnarrowed w a) (ZExt w a) (unnarrowed-ok (unnarrowed-v w a) ta (bits≤ lt)) ⊑-refl
zextOf-ok (zextOf-3 _ _ _ eq) _ _ _ = ⊑-≡ eq ⊑-refl

sextOf-ok : ∀ {v w a a'} → sextOf-V w a a' → v <W w → a ∶ v → a ≡ a' → SExt w a ⊑ sextOf w a a'
sextOf-ok (sextOf-1 w a _ x) lt (tSExt lt′ tx) refl =
  orElse-ok (sextTo w x) (SExt w a) (KE-pre (sextTo w x) (sextSext lt′ tx) (sextTo-ok w x tx)) ⊑-refl
sextOf-ok (sextOf-2 w a _ x) lt (tZExt lt′ tx) refl =
  orElse-ok (zextTo w x) (SExt w a) (KE-pre (zextTo w x) (sextZext lt′ lt tx) (zextTo-ok w x)) ⊑-refl
sextOf-ok (sextOf-3 _ _ _ eq) _ _ _ = ⊑-≡ eq ⊑-refl

-- ---------------------------------------------------------------------------
-- Inv of a choice of two constants

invK : ∀ W n → mod2 W (subI (negI (+ 1)) (+ n)) ≡ inv W n
invK W n = cong (mod2 W) (ℤP.+-comm (-[1+ 0 ]) (ℤ.- (+ n)))

invIf : ∀ t {w pn qn s v} → pn < 2 ^ bits w → qn < 2 ^ bits w →
        (bif t then eval (Const w (+ pn)) else eval (Const w (+ qn))) ≡ just s → inv (bits w) s ≡ v →
        (bif t then eval (cnst w (subI (negI (+ 1)) (+ pn))) else eval (cnst w (subI (negI (+ 1)) (+ qn)))) ≡ just v
invIf True  {w} {pn} {qn} lp lq r e =
  trans (cnstE w (subI (negI (+ 1)) (+ pn))) (cong just (trans (invK (bits w) pn) (trans (cong (inv (bits w)) (sym (cv {w} r lp))) e)))
invIf False {w} {pn} {qn} lp lq r e =
  trans (cnstE w (subI (negI (+ 1)) (+ qn))) (cong just (trans (invK (bits w) qn) (trans (cong (inv (bits w)) (sym (cv {w} r lq))) e)))

invSel″ : ∀ {c w pn qn s v} → pn < 2 ^ bits w → qn < 2 ^ bits w →
          SelV c (Const w (+ pn)) (Const w (+ qn)) s → inv (bits w) s ≡ v →
          eval (Sel c (cnst w (subI (negI (+ 1)) (+ pn))) (cnst w (subI (negI (+ 1)) (+ qn)))) ≡ just v
invSel″ {c} {w} {pn} {qn} lp lq (selv n ec r) e =
  trans (selE c (cnst w (subI (negI (+ 1)) (+ pn))) (cnst w (subI (negI (+ 1)) (+ qn))) ec) (invIf (nonzero n) {w} {pn} {qn} lp lq r e)

invSel′ : ∀ {c w pn qn v} → pn < 2 ^ bits w → qn < 2 ^ bits w →
          Bind (eval (Sel c (Const w (+ pn)) (Const w (+ qn)))) (λ s → just (inv (bits w) s) ≡ just v) →
          eval (Sel c (cnst w (subI (negI (+ 1)) (+ pn))) (cnst w (subI (negI (+ 1)) (+ qn)))) ≡ just v
invSel′ {c} {w} {pn} {qn} lp lq (got s es r) = invSel″ {c} {w} {pn} {qn} lp lq (sel↓ c (Const w (+ pn)) (Const w (+ qn)) es) (jinj r)

unOf-ok : ∀ {w o a} → unOf-V o a → a ∶ w → Un o a ⊑ unOf o a
unOf-ok (unOf-1 c w _ _ _) (tSel tc (tConst {n = pn} lp) (tConst {n = qn} lq)) =
  refines (λ p → invSel′ {c} {w} {pn} {qn} lp lq (bind↓ (eval (Sel c (Const w (+ pn)) (Const w (+ qn)))) (unOp Inv (bits w)) p))
unOf-ok (unOf-2 _ _ eq) _ = ⊑-≡ eq ⊑-refl

-- ---------------------------------------------------------------------------
-- resize, sresize: at every pair of widths

rEq : ∀ {w x xv} → x ∶ w → eval x ≡ just xv → eval x ≡ just (mod2 (bits w) (+ xv))
rEq {w} tx ex = trans ex (cong just (sym (mod2-id (bits w) (range M tx ex))))

rLt : ∀ {u w x xv} → u <W w → x ∶ u → eval x ≡ just xv → eval (ZExt w x) ≡ just (mod2 (bits w) (+ xv))
rLt {w = w} lt tx ex = trans ex (cong just (sym (mod2-id (bits w) (lift (bits≤ lt) (range M tx ex)))))

rGt : ∀ {w x xv} → eval x ≡ just xv → eval (Trunc w x) ≡ just (mod2 (bits w) (+ xv))
rGt {w} {x} ex = map≡ ex (trunc (bits (widthOf x)) (bits w))

sEq : ∀ {w x xv} → x ∶ w → eval x ≡ just xv → eval x ≡ just (mod2 (bits w) (signed (bits w) xv))
sEq {w} {xv = xv} tx ex =
  trans ex (cong just (sym (trans (mod2-signed {bits w} {bits w} NP.≤-refl xv) (mod2-id (bits w) (range M tx ex)))))

sLt : ∀ {u w x xv} → x ∶ u → eval x ≡ just xv → eval (SExt w x) ≡ just (mod2 (bits w) (signed (bits u) xv))
sLt {w = w} {x} {xv} tx ex =
  trans (map≡ ex (sext (bits (widthOf x)) (bits w))) (cong (λ z → just (mod2 (bits w) (signed (bits z) xv))) (widthOf-sound tx))

sGt : ∀ {u w x xv} → w <W u → eval x ≡ just xv → eval (Trunc w x) ≡ just (mod2 (bits w) (signed (bits u) xv))
sGt {u} {w} {x} {xv} lt ex = trans (rGt {w} {x} ex) (cong just (sym (mod2-signed {bits w} {bits u} (bits≤ lt) xv)))

Rsem : ∀ u w x {xv} → x ∶ u → eval x ≡ just xv → eval (R u w x) ≡ just (mod2 (bits w) (+ xv))
Rsem W1  W1  x tx ex = rEq {W1} {x} tx ex
Rsem W1  W8  x tx ex = rLt {W1} {W8} {x} 1<8 tx ex
Rsem W1  W16 x tx ex = rLt {W1} {W16} {x} 1<16 tx ex
Rsem W1  W32 x tx ex = rLt {W1} {W32} {x} 1<32 tx ex
Rsem W1  W64 x tx ex = rLt {W1} {W64} {x} 1<64 tx ex
Rsem W8  W1  x tx ex = rGt {W1} {x} ex
Rsem W8  W8  x tx ex = rEq {W8} {x} tx ex
Rsem W8  W16 x tx ex = rLt {W8} {W16} {x} 8<16 tx ex
Rsem W8  W32 x tx ex = rLt {W8} {W32} {x} 8<32 tx ex
Rsem W8  W64 x tx ex = rLt {W8} {W64} {x} 8<64 tx ex
Rsem W16 W1  x tx ex = rGt {W1} {x} ex
Rsem W16 W8  x tx ex = rGt {W8} {x} ex
Rsem W16 W16 x tx ex = rEq {W16} {x} tx ex
Rsem W16 W32 x tx ex = rLt {W16} {W32} {x} 16<32 tx ex
Rsem W16 W64 x tx ex = rLt {W16} {W64} {x} 16<64 tx ex
Rsem W32 W1  x tx ex = rGt {W1} {x} ex
Rsem W32 W8  x tx ex = rGt {W8} {x} ex
Rsem W32 W16 x tx ex = rGt {W16} {x} ex
Rsem W32 W32 x tx ex = rEq {W32} {x} tx ex
Rsem W32 W64 x tx ex = rLt {W32} {W64} {x} 32<64 tx ex
Rsem W64 W1  x tx ex = rGt {W1} {x} ex
Rsem W64 W8  x tx ex = rGt {W8} {x} ex
Rsem W64 W16 x tx ex = rGt {W16} {x} ex
Rsem W64 W32 x tx ex = rGt {W32} {x} ex
Rsem W64 W64 x tx ex = rEq {W64} {x} tx ex

SRsem : ∀ u w x {xv} → x ∶ u → eval x ≡ just xv → eval (SR u w x) ≡ just (mod2 (bits w) (signed (bits u) xv))
SRsem W1  W1  x tx ex = sEq {W1} {x} tx ex
SRsem W1  W8  x tx ex = sLt {W1} {W8} {x} tx ex
SRsem W1  W16 x tx ex = sLt {W1} {W16} {x} tx ex
SRsem W1  W32 x tx ex = sLt {W1} {W32} {x} tx ex
SRsem W1  W64 x tx ex = sLt {W1} {W64} {x} tx ex
SRsem W8  W1  x tx ex = sGt {W8} {W1} {x} 1<8 ex
SRsem W8  W8  x tx ex = sEq {W8} {x} tx ex
SRsem W8  W16 x tx ex = sLt {W8} {W16} {x} tx ex
SRsem W8  W32 x tx ex = sLt {W8} {W32} {x} tx ex
SRsem W8  W64 x tx ex = sLt {W8} {W64} {x} tx ex
SRsem W16 W1  x tx ex = sGt {W16} {W1} {x} 1<16 ex
SRsem W16 W8  x tx ex = sGt {W16} {W8} {x} 8<16 ex
SRsem W16 W16 x tx ex = sEq {W16} {x} tx ex
SRsem W16 W32 x tx ex = sLt {W16} {W32} {x} tx ex
SRsem W16 W64 x tx ex = sLt {W16} {W64} {x} tx ex
SRsem W32 W1  x tx ex = sGt {W32} {W1} {x} 1<32 ex
SRsem W32 W8  x tx ex = sGt {W32} {W8} {x} 8<32 ex
SRsem W32 W16 x tx ex = sGt {W32} {W16} {x} 16<32 ex
SRsem W32 W32 x tx ex = sEq {W32} {x} tx ex
SRsem W32 W64 x tx ex = sLt {W32} {W64} {x} tx ex
SRsem W64 W1  x tx ex = sGt {W64} {W1} {x} 1<64 ex
SRsem W64 W8  x tx ex = sGt {W64} {W8} {x} 8<64 ex
SRsem W64 W16 x tx ex = sGt {W64} {W16} {x} 16<64 ex
SRsem W64 W32 x tx ex = sGt {W64} {W32} {x} 32<64 ex
SRsem W64 W64 x tx ex = sEq {W64} {x} tx ex

resize-ok : ∀ {u xv} w x → x ∶ u → eval x ≡ just xv → eval (resize w x) ≡ just (mod2 (bits w) (+ xv))
resize-ok {u} {xv} w x tx ex =
  subst (λ z → eval (R z w x) ≡ just (mod2 (bits w) (+ xv))) (sym (widthOf-sound tx)) (Rsem u w x tx ex)

sresize-ok : ∀ {u xv} w x → x ∶ u → eval x ≡ just xv → eval (sresize w x) ≡ just (mod2 (bits w) (signed (bits u) xv))
sresize-ok {u} {xv} w x tx ex =
  subst (λ z → eval (SR z w x) ≡ just (mod2 (bits w) (signed (bits u) xv))) (sym (widthOf-sound tx)) (SRsem u w x tx ex)

-- ---------------------------------------------------------------------------
-- Trunc of a widened, narrowed or chosen value

truncZ′ : ∀ {u v w x val} → x ∶ u → Bind (eval x) (λ xv → trunc (bits v) (bits w) xv ≡ val) → eval (resize w x) ≡ just val
truncZ′ {w = w} {x} tx (got xv ex r) = trans (resize-ok w x tx ex) (cong just r)

truncZ : ∀ {u v w x} → x ∶ u → Trunc w (ZExt v x) ⊑ resize w x
truncZ {u} {v} {w} {x} tx = refines (λ p → truncZ′ {u} {v} {w} {x} tx (map↓ (trunc (bits v) (bits w)) (eval x) p))

truncS″ : ∀ {u v w x s val} → w <W v → x ∶ u → trunc (bits v) (bits w) s ≡ val →
          Bind (eval x) (λ xv → sext (bits (widthOf x)) (bits v) xv ≡ s) → eval (sresize w x) ≡ just val
truncS″ {u} {v} {w} {x} lt tx r (got xv ex r2) =
  trans (sresize-ok w x tx ex)
    (cong just (trans (cong (λ z → mod2 (bits w) (signed (bits z) xv)) (sym (widthOf-sound tx)))
      (trans (sym (mod2-mod2ℤ {bits w} {bits v} (bits≤ lt) (signed (bits (widthOf x)) xv)))
        (trans (cong (λ z → mod2 (bits w) (+ z)) r2) r))))

truncS′ : ∀ {u v w x val} → w <W v → x ∶ u →
          Bind (eval (SExt v x)) (λ s → trunc (bits v) (bits w) s ≡ val) → eval (sresize w x) ≡ just val
truncS′ {u} {v} {w} {x} lt tx (got s es r) = truncS″ {u} {v} {w} {x} lt tx r (map↓ (sext (bits (widthOf x)) (bits v)) (eval x) es)

truncS : ∀ {u v w x} → w <W v → x ∶ u → Trunc w (SExt v x) ⊑ sresize w x
truncS {u} {v} {w} {x} lt tx = refines (λ p → truncS′ {u} {v} {w} {x} lt tx (map↓ (trunc (bits v) (bits w)) (eval (SExt v x)) p))

truncT″ : ∀ {v w x s val} → w <W v → trunc (bits v) (bits w) s ≡ val →
          Bind (eval x) (λ xv → trunc (bits (widthOf x)) (bits v) xv ≡ s) → eval (Trunc w x) ≡ just val
truncT″ {v} {w} {x} lt r (got xv ex r2) =
  trans (rGt {w} {x} ex) (cong just (trans (sym (mod2-mod2 {bits w} {bits v} (bits≤ lt) xv)) (trans (cong (λ z → mod2 (bits w) (+ z)) r2) r)))

truncT′ : ∀ {v w x val} → w <W v → Bind (eval (Trunc v x)) (λ s → trunc (bits v) (bits w) s ≡ val) → eval (Trunc w x) ≡ just val
truncT′ {v} {w} {x} lt (got s es r) = truncT″ {v} {w} {x} lt r (map↓ (trunc (bits (widthOf x)) (bits v)) (eval x) es)

truncT : ∀ {v w x} → w <W v → Trunc w (Trunc v x) ⊑ Trunc w x
truncT {v} {w} {x} lt = refines (λ p → truncT′ {v} {w} {x} lt (map↓ (trunc (bits v) (bits w)) (eval (Trunc v x)) p))

truncSelK : ∀ t {w x y x' y' s val} → Trunc w x ⊑ x' → Trunc w y ⊑ y' →
            (bif t then eval x else eval y) ≡ just s → mod2 (bits w) (+ s) ≡ val → (bif t then eval x' else eval y') ≡ just val
truncSelK True  {w} {x} kx ky r e = run kx (trans (map≡ r (trunc (bits (widthOf x)) (bits w))) (cong just e))
truncSelK False {w} {y = y} kx ky r e = run ky (trans (map≡ r (trunc (bits (widthOf y)) (bits w))) (cong just e))

truncSelV″ : ∀ {w c x y x' y' s val} → Trunc w x ⊑ x' → Trunc w y ⊑ y' → SelV c x y s → mod2 (bits w) (+ s) ≡ val →
             eval (Sel c x' y') ≡ just val
truncSelV″ {w} {c} {x} {y} {x'} {y'} kx ky (selv n ec r) e =
  trans (selE c x' y' ec) (truncSelK (nonzero n) {w} {x} {y} {x'} {y'} kx ky r e)

truncSelV′ : ∀ {w c x y x' y' val} → Trunc w x ⊑ x' → Trunc w y ⊑ y' →
             Bind (eval (Sel c x y)) (λ s → trunc (bits (widthOf x)) (bits w) s ≡ val) → eval (Sel c x' y') ≡ just val
truncSelV′ {w} {c} {x} {y} {x'} {y'} kx ky (got s es r) = truncSelV″ {w} {c} {x} {y} {x'} {y'} kx ky (sel↓ c x y es) r

truncSelV : ∀ {w c x y x' y'} → Trunc w x ⊑ x' → Trunc w y ⊑ y' → Trunc w (Sel c x y) ⊑ Sel c x' y'
truncSelV {w} {c} {x} {y} {x'} {y'} kx ky =
  refines (λ p → truncSelV′ {w} {c} {x} {y} {x'} {y'} kx ky (map↓ (trunc (bits (widthOf x)) (bits w)) (eval (Sel c x y)) p))
