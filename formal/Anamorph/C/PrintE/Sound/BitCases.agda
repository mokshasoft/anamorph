-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: Anamorph.C.PrintE is compiled by agda2hs.)
--
-- &, | and ^ of numbers not negative (plan 0.16, section 4, C6b): the
-- operator in the operands' common type, its result a number below the
-- printed bound, its low n bits the IR's; & where only one operand is not
-- negative, too (the other's pattern then only masked).
module Anamorph.C.PrintE.Sound.BitCases where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_; _<_; _≤_; _∸_)
open import Data.Maybe.Base using (just; _>>=_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂) renaming (_×_ to _⊗_)
import Data.Nat.Properties as ℕP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂; subst; subst₂; sym)
import Haskell.Prelude as HP

open import Anamorph.C.Syntax using (CTy; Ty; COp; CAnd; EBin; ELit) renaming (bits to tbits)
open import Anamorph.C.Int using (fits; num; conv; cast; common; CEnv)
open import Anamorph.C.IntLaws using (lt-T; le-T; ∧-r)
open import Anamorph.Word using (mod2; andN)
open import Anamorph.Word.Laws using (mod2-id; mod2-<; mod2-mod2ℤ)
open import Anamorph.Word.BitLaws using (andN-comm; andN-assoc; andN-ones; mod2-andN; andN-<ˡ; andN-<ʳ)
open import Anamorph.Word.Slice using (slice; and-slice)
open import Anamorph.C.PrintE using (P; MkP; pe; pt; pneg; pw; commonTy; natP; wAnd; litKeep)
open import Anamorph.C.PrintE.Sound using (Bound; module Meaning)
open import Anamorph.C.PrintE.Sound.Base using (F-T; Shape; ufitsB; nn-fits; nn-<; fitsIn+; num-conv-sh; conv-num-sh; num-fits; fitsL-sh; fitsR-sh; fits-lt-sh; bitCut; F-ge; up; pow-le)
open import Anamorph.C.PrintE.Sound.Nat using (module NatM)
open import Anamorph.C.PrintE.Sound.NatCases using (module NC; maxP)
open import Anamorph.Prim using (maxI; minI; leI; eqI; subI; addI; pow2; bitLenI)
open import Anamorph.Word using (bitLen)
open import Anamorph.C.PrintE.Sound.Widen using (module WU; hand-l; handR)
open import Anamorph.C.PrintE.Sound.Arith using (bT)

-- ---------------------------------------------------------------------------
-- Numbers

-- (masking x, below 2^W, by a pattern of M ≥ W bits or of W bits: the same)
andM : ∀ x W M z → x < 2 ^ W → W ≤ M → andN x (mod2 M z) ≡ andN x (mod2 W z)
andM x W M z h le =
  sym (trans (cong (andN x) (trans (sym (mod2-mod2ℤ le z)) (mod2-andN W (mod2 M z))))
      (trans (sym (andN-assoc x (mod2 M z) (2 ^ W ∸ 1)))
      (trans (cong (λ q → andN q (2 ^ W ∸ 1)) (andN-comm x (mod2 M z)))
      (trans (andN-assoc (mod2 M z) x (2 ^ W ∸ 1))
      (trans (cong (andN (mod2 M z)) (andN-ones W x h))
             (andN-comm (mod2 M z) x))))))

-- (a false test, as the order it gives)
leF : ∀ n W → (n ℕ.≤ᵇ W) ≡ false → W ≤ n
leF n W e = ℕP.≰⇒≥ (λ le → F-T (n ℕ.≤ᵇ W) e (ℕP.≤⇒≤ᵇ le))

-- (a number below 2^W is its own pattern of W bits)
patId : ∀ W z x → z ≡ + x → x < 2 ^ W → mod2 W z ≡ x
patId W z x e h = trans (cong (mod2 W) e) (mod2-id W h)

-- The low n bits of x & (z as a pattern of W bits), x below 2^W: those of
-- the low n bits of both.
andLowSel : ∀ n W x zx z → zx ≡ + x → x < 2 ^ W → ∀ c → (n ℕ.≤ᵇ W) ≡ c →
            mod2 n (+ andN x (mod2 W z)) ≡ mod2 n (+ andN (mod2 n zx) (mod2 n z))
andLowSel n W x zx z e h true  c =
  trans (cong (λ q → mod2 n (+ andN q (mod2 W z))) (sym (patId W zx x e h)))
        (bitCut andN and-slice (le-T n W c) zx z)
andLowSel n W x zx z e h false c =
  cong (λ q → mod2 n (+ q))
    (trans (sym (andM x W n z h (leF n W c)))
           (cong (λ q → andN q (mod2 n z)) (sym (patId n zx x e (up h (leF n W c))))))

andLow : ∀ n W x zx z → zx ≡ + x → x < 2 ^ W →
         mod2 n (+ andN x (mod2 W z)) ≡ mod2 n (+ andN (mod2 n zx) (mod2 n z))
andLow n W x zx z e h = andLowSel n W x zx z e h (n ℕ.≤ᵇ W) refl

-- Both below 2^W, any bitwise operator with a slice law: the low n bits
-- of the result are those of the low n bits.
bitLowSel : ∀ (bop : ℕ → ℕ → ℕ) →
            (∀ o w W x y → o ℕ.+ w ℕ.≤ W → slice o w (mod2 W (+ bop x y)) ≡ mod2 w (+ bop (slice o w x) (slice o w y))) →
            ∀ n W x y zx zy → zx ≡ + x → zy ≡ + y → x < 2 ^ W → y < 2 ^ W → ∀ c → (n ℕ.≤ᵇ W) ≡ c →
            mod2 n (+ bop x y) ≡ mod2 n (+ bop (mod2 n zx) (mod2 n zy))
bitLowSel bop S n W x y zx zy ex ey hx hy true c =
  trans (cong₂ (λ u v → mod2 n (+ bop u v)) (sym (patId W zx x ex hx)) (sym (patId W zy y ey hy)))
        (bitCut bop S (le-T n W c) zx zy)
bitLowSel bop S n W x y zx zy ex ey hx hy false c =
  cong₂ (λ u v → mod2 n (+ bop u v)) (sym (patId n zx x ex (up hx (leF n W c)))) (sym (patId n zy y ey (up hy (leF n W c))))

bitLow : ∀ (bop : ℕ → ℕ → ℕ) →
         (∀ o w W x y → o ℕ.+ w ℕ.≤ W → slice o w (mod2 W (+ bop x y)) ≡ mod2 w (+ bop (slice o w x) (slice o w y))) →
         ∀ n W x y zx zy → zx ≡ + x → zy ≡ + y → x < 2 ^ W → y < 2 ^ W →
         mod2 n (+ bop x y) ≡ mod2 n (+ bop (mod2 n zx) (mod2 n zy))
bitLow bop S n W x y zx zy ex ey hx hy = bitLowSel bop S n W x y zx zy ex ey hx hy (n ℕ.≤ᵇ W) refl

-- (one less, of a positive number)
sub1 : ∀ m → 0 < m → subI (+ m) (+ 1) ≡ + (m ∸ 1)
sub1 (suc m) _ = refl

-- (a number of a type fits it)
ownSel : ∀ U → Shape U → ∀ x → x < 2 ^ ℤ.∣ tbits U ∣ → fits U (num U x) ≡ true
ownSel .(Ty s (+ suc m)) (s , m , refl) x h = num-fits s m x h

-- (an operator whose result is below 2^W where both are: in a type both fit)
fitsBop : ∀ (bop : ℕ → ℕ → ℕ) → (∀ W x y → x < 2 ^ W → y < 2 ^ W → bop x y < 2 ^ W) →
          ∀ U → Shape U → ∀ x y → fits U (+ x) ≡ true → fits U (+ y) ≡ true → fits U (+ bop x y) ≡ true
fitsBop bop Bd .(Ty false (+ suc m)) (false , m , refl) x y fx fy =
  ufitsB (suc m) (bop x y) (Bd (suc m) x y (nn-< false m x fx) (nn-< false m y fy))
fitsBop bop Bd .(Ty true (+ suc m)) (true , m , refl) x y fx fy =
  nn-fits true m (bop x y) (Bd m x y (fitsIn+ m x fx) (fitsIn+ m y fy))

-- (x & anything, x in a type: in it)
fitsAnd : ∀ U → Shape U → ∀ x y → fits U (+ x) ≡ true → fits U (+ andN x y) ≡ true
fitsAnd .(Ty false (+ suc m)) (false , m , refl) x y fx = ufitsB (suc m) (andN x y) (andN-<ˡ (suc m) x y (nn-< false m x fx))
fitsAnd .(Ty true (+ suc m)) (true , m , refl) x y fx = nn-fits true m (andN x y) (andN-<ˡ m x y (fitsIn+ m x fx))

module BC (j : ℕ) (ρ : CEnv) where
  open Meaning j ρ
  open NatM j ρ

  -- (the operands in their common type: a bitwise operator of their patterns)
  evB : ∀ cop (bop : ℕ → ℕ → ℕ) → (∀ X Y → CS.evalBin cop X Y ≡ CS.both cop X Y) →
        (∀ U x y → CS.arith cop U x y ≡ just (bop (conv U x) (conv U y))) →
        ∀ {n va vb} a b (oa : Ok n va a) (ob : Ok n vb b) →
        CS.eval (EBin cop (pe a) (pe b)) ≡ just (bop (conv (TC a b) (zOf a oa)) (conv (TC a b) (zOf b ob)))
  evB cop bop eb ar a b oa ob =
    trans (eb (pe a) (pe b))
    (trans (bothEq cop (pe a) (pe b) (Ok.okX oa) (Ok.okX ob) (Ok.okEv oa) (Ok.okEv ob))
    (trans (ar (TC a b) _ _)
           (cong₂ (λ u v → just (bop u v))
                  (conv-num-sh (TC a b) (tcSh a b oa ob) (conv (TC a b) (zOf a oa)) (mod2-< ℤ.∣ tbits (TC a b) ∣ (zOf a oa)))
                  (conv-num-sh (TC a b) (tcSh a b oa ob) (conv (TC a b) (zOf b ob)) (mod2-< ℤ.∣ tbits (TC a b) ∣ (zOf b ob))))))

  -- (a pattern that fits as a number: that number)
  numR : ∀ {n va vb} a b (oa : Ok n va a) (ob : Ok n vb b) R → R < 2 ^ ℤ.∣ tbits (TC a b) ∣ → fits (TC a b) (+ R) ≡ true →
         num (TC a b) R ≡ + R
  numR a b oa ob R hR fR = trans (cong (num (TC a b)) (sym (mod2-id ℤ.∣ tbits (TC a b) ∣ hR))) (num-conv-sh (TC a b) (tcSh a b oa ob) (+ R) fR)

  -- A result R, below 2^W, that fits the common type: the printed operator.
  okB : ∀ cop (bop : ℕ → ℕ → ℕ) → (∀ A B → CS.tyBin cop A B ≡ common A B) →
        ∀ {n va vb} a b (oa : Ok n va a) (ob : Ok n vb b) neg k R v →
        CS.eval (EBin cop (pe a) (pe b)) ≡ just R → R < 2 ^ ℤ.∣ tbits (TC a b) ∣ → fits (TC a b) (+ R) ≡ true →
        mod2 n (+ R) ≡ v → Bound neg (+ k) (+ R) → Ok n v (natP cop a b neg (+ k))
  okB cop bop ty {n} a b oa ob neg k R v ev hR fR low bd =
    ok (trans (ty (CS.tyOf (pe a)) (CS.tyOf (pe b))) (tcEq a b oa ob)) R ev
       (subst (λ U → mod2 n (num U R) ≡ v) (tcEq a b oa ob) (trans (cong (mod2 n) (numR a b oa ob R hR fR)) low))
       (subst (λ U → Bound neg (+ k) (num U R)) (tcEq a b oa ob) (subst (Bound neg (+ k)) (sym (numR a b oa ob R hR fR)) bd))
       (subst Shape (tcEq a b oa ob) (tcSh a b oa ob))
       (k , refl)
       (subst (λ U → R < 2 ^ ℤ.∣ tbits U ∣) (tcEq a b oa ob) hR)

  open NC j ρ using (kOf; kEq; natOf)
  open WU j ρ using (module KL)

  -- (an operand's number fits its own printed type)
  ownFits : ∀ p {n v} (o : Ok n v p) → fits (pt p) (zOf p o) ≡ true
  ownFits p o = subst (λ U → fits (pt p) (num U (Ok.okX o)) ≡ true) (sym (Ok.okTy o)) (ownSel (pt p) (Ok.okSh o) (Ok.okX o) (Ok.okXlt o))

  -- (not negative: it fits the common type)
  tcC : ∀ {n va vb} a b (oa : Ok n va a) (ob : Ok n vb b) → TC a b ≡ common (pt a) (pt b)
  tcC a b oa ob = cong₂ common (Ok.okTy oa) (Ok.okTy ob)

  fitsA : ∀ {n va vb} a b (oa : Ok n va a) (ob : Ok n vb b) x → zOf a oa ≡ + x → fits (TC a b) (+ x) ≡ true
  fitsA a b oa ob x e = subst (λ U → fits U (+ x) ≡ true) (sym (tcC a b oa ob))
                          (fitsL-sh (pt a) (pt b) (Ok.okSh oa) (Ok.okSh ob) x (subst (λ z → fits (pt a) z ≡ true) e (ownFits a oa)))

  fitsB : ∀ {n va vb} a b (oa : Ok n va a) (ob : Ok n vb b) x → zOf b ob ≡ + x → fits (TC a b) (+ x) ≡ true
  fitsB a b oa ob x e = subst (λ U → fits U (+ x) ≡ true) (sym (tcC a b oa ob))
                          (fitsR-sh (pt a) (pt b) (Ok.okSh oa) (Ok.okSh ob) x (subst (λ z → fits (pt b) z ≡ true) e (ownFits b ob)))

  -- Both not negative: |, ^ (and & where neither is), their bound the wider.
  module OrN (cop : COp) (bop : ℕ → ℕ → ℕ)
             (eb : ∀ X Y → CS.evalBin cop X Y ≡ CS.both cop X Y)
             (ty : ∀ A B → CS.tyBin cop A B ≡ common A B)
             (ar : ∀ U x y → CS.arith cop U x y ≡ just (bop (conv U x) (conv U y)))
             (S : ∀ o w W x y → o ℕ.+ w ℕ.≤ W → slice o w (mod2 W (+ bop x y)) ≡ mod2 w (+ bop (slice o w x) (slice o w y)))
             (Bd : ∀ W x y → x < 2 ^ W → y < 2 ^ W → bop x y < 2 ^ W)
             {n va vb} (a b : P) (oa : Ok n va a) (ob : Ok n vb b) (ea : pneg a ≡ false) (eb' : pneg b ≡ false) where
    xa xb W : ℕ
    xa = proj₁ (natOf a oa ea)
    xb = proj₁ (natOf b ob eb')
    W = ℤ.∣ tbits (TC a b) ∣
    za : zOf a oa ≡ + xa
    za = proj₁ (proj₂ (natOf a oa ea))
    zb : zOf b ob ≡ + xb
    zb = proj₁ (proj₂ (natOf b ob eb'))
    ha : xa < 2 ^ kOf a oa
    ha = proj₂ (proj₂ (natOf a oa ea))
    hb : xb < 2 ^ kOf b ob
    hb = proj₂ (proj₂ (natOf b ob eb'))
    sh : Shape (TC a b)
    sh = tcSh a b oa ob
    fxa : fits (TC a b) (+ xa) ≡ true
    fxa = fitsA a b oa ob xa za
    fxb : fits (TC a b) (+ xb) ≡ true
    fxb = fitsB a b oa ob xb zb
    pa : conv (TC a b) (zOf a oa) ≡ xa
    pa = patId W (zOf a oa) xa za (fits-lt-sh (TC a b) sh xa fxa)
    pb : conv (TC a b) (zOf b ob) ≡ xb
    pb = patId W (zOf b ob) xb zb (fits-lt-sh (TC a b) sh xb fxb)
    c : ℕ
    c = proj₁ (maxP (kOf a oa) (kOf b ob))
    lac : kOf a oa ≤ c
    lac = proj₁ (proj₂ (proj₂ (maxP (kOf a oa) (kOf b ob))))
    lbc : kOf b ob ≤ c
    lbc = proj₂ (proj₂ (proj₂ (maxP (kOf a oa) (kOf b ob))))
    mEq : maxI (pw a) (pw b) ≡ + c
    mEq = trans (cong₂ maxI (kEq a oa) (kEq b ob)) (proj₁ (proj₂ (maxP (kOf a oa) (kOf b ob))))
    res : Ok n (mod2 n (+ bop va vb)) (natP cop a b false (maxI (pw a) (pw b)))
    res = subst (λ q → Ok n (mod2 n (+ bop va vb)) (natP cop a b false q)) (sym mEq)
            (okB cop bop ty a b oa ob false c (bop xa xb) _
                 (trans (evB cop bop eb ar a b oa ob) (cong₂ (λ u v → just (bop u v)) pa pb))
                 (Bd W xa xb (fits-lt-sh (TC a b) sh xa fxa) (fits-lt-sh (TC a b) sh xb fxb))
                 (fitsBop bop Bd (TC a b) sh xa xb fxa fxb)
                 (trans (bitLow bop S n c xa xb (zOf a oa) (zOf b ob) za zb (up ha lac) (up hb lbc))
                        (cong₂ (λ u v → mod2 n (+ bop u v)) (zLow a oa) (zLow b ob)))
                 (ufitsB c (bop xa xb) (Bd c xa xb (up ha lac) (up hb lbc))))

  -- & (the slice law, the semantics)
  andAr : ∀ U x y → CS.arith CAnd U x y ≡ just (andN (conv U x) (conv U y))
  andAr U x y = refl

  -- (the narrower of two bounds, as minI picks it, for a result below both)
  minB : ∀ ka kb R → R < 2 ^ ka → R < 2 ^ kb → ∀ d → (ka ℕ.≤ᵇ kb) ≡ d →
         Σ ℕ (λ k → ((if d then + ka else + kb) ≡ + k) ⊗ (R < 2 ^ k))
  minB ka kb R ha hb true  e = ka , refl , ha
  minB ka kb R ha hb false e = kb , refl , hb

  -- The left not negative: x & (the right's pattern), below the left's
  -- bound (and the right's, where it is not negative either).
  module AndL {n va vb} (a b : P) (oa : Ok n va a) (ob : Ok n vb b) (ea : pneg a ≡ false) where
    xa W : ℕ
    xa = proj₁ (natOf a oa ea)
    W = ℤ.∣ tbits (TC a b) ∣
    za : zOf a oa ≡ + xa
    za = proj₁ (proj₂ (natOf a oa ea))
    ha : xa < 2 ^ kOf a oa
    ha = proj₂ (proj₂ (natOf a oa ea))
    sh : Shape (TC a b)
    sh = tcSh a b oa ob
    fxa : fits (TC a b) (+ xa) ≡ true
    fxa = fitsA a b oa ob xa za
    pa : conv (TC a b) (zOf a oa) ≡ xa
    pa = patId W (zOf a oa) xa za (fits-lt-sh (TC a b) sh xa fxa)
    Y R : ℕ
    Y = conv (TC a b) (zOf b ob)
    R = andN xa Y
    -- (the right not negative too: below its bound)
    yb : pneg b ≡ false → Y < 2 ^ kOf b ob
    yb e = subst (_< 2 ^ kOf b ob)
             (sym (patId W (zOf b ob) (proj₁ (natOf b ob e)) (proj₁ (proj₂ (natOf b ob e)))
                     (fits-lt-sh (TC a b) sh _ (fitsB a b oa ob _ (proj₁ (proj₂ (natOf b ob e)))))))
             (proj₂ (proj₂ (natOf b ob e)))
    mbF : pneg b ≡ false → Σ ℕ (λ k → ((if (kOf a oa ℕ.≤ᵇ kOf b ob) then + kOf a oa else + kOf b ob) ≡ + k) ⊗ (R < 2 ^ k))
    mbF e = minB (kOf a oa) (kOf b ob) R (andN-<ˡ (kOf a oa) xa Y ha) (andN-<ʳ (kOf b ob) xa Y (yb e)) (kOf a oa ℕ.≤ᵇ kOf b ob) refl
    -- (the bound, by whether the right is negative)
    bSel : ∀ c → pneg b ≡ c →
           Σ ℕ (λ k → ((HP.if c then pw a else minI (pw a) (pw b)) ≡ + k) ⊗ (R < 2 ^ k))
    bSel true  e = kOf a oa , kEq a oa , andN-<ˡ (kOf a oa) xa Y ha
    bSel false e = proj₁ (mbF e) , trans (cong₂ minI (kEq a oa) (kEq b ob)) (proj₁ (proj₂ (mbF e))) , proj₂ (proj₂ (mbF e))
    kR : ℕ
    kR = proj₁ (bSel (pneg b) refl)
    wEq : wAnd a b ≡ + kR
    wEq = trans (cong (λ c → HP.if c then pw b else (HP.if pneg b then pw a else minI (pw a) (pw b))) ea) (proj₁ (proj₂ (bSel (pneg b) refl)))
    res : Ok n (mod2 n (+ andN va vb)) (natP CAnd a b false (wAnd a b))
    res = subst (λ q → Ok n (mod2 n (+ andN va vb)) (natP CAnd a b false q)) (sym wEq)
            (okB CAnd andN (λ A B → refl) a b oa ob false kR R _
                 (trans (evB CAnd andN (λ X Y → refl) andAr a b oa ob) (cong (λ u → just (andN u Y)) pa))
                 (andN-<ˡ W xa Y (fits-lt-sh (TC a b) sh xa fxa))
                 (fitsAnd (TC a b) sh xa Y fxa)
                 (trans (andLow n W xa (zOf a oa) (zOf b ob) za (fits-lt-sh (TC a b) sh xa fxa))
                        (cong₂ (λ u v → mod2 n (+ andN u v)) (zLow a oa) (zLow b ob)))
                 (ufitsB kR R (proj₂ (proj₂ (bSel (pneg b) refl)))))

  -- The left negative, the right not: (the left's pattern) & y, below the
  -- right's bound.
  module AndR {n va vb} (a b : P) (oa : Ok n va a) (ob : Ok n vb b) (ea : pneg a ≡ true) (eb' : pneg b ≡ false) where
    xb W : ℕ
    xb = proj₁ (natOf b ob eb')
    W = ℤ.∣ tbits (TC a b) ∣
    zb : zOf b ob ≡ + xb
    zb = proj₁ (proj₂ (natOf b ob eb'))
    hb : xb < 2 ^ kOf b ob
    hb = proj₂ (proj₂ (natOf b ob eb'))
    sh : Shape (TC a b)
    sh = tcSh a b oa ob
    fxb : fits (TC a b) (+ xb) ≡ true
    fxb = fitsB a b oa ob xb zb
    pb : conv (TC a b) (zOf b ob) ≡ xb
    pb = patId W (zOf b ob) xb zb (fits-lt-sh (TC a b) sh xb fxb)
    X R : ℕ
    X = conv (TC a b) (zOf a oa)
    R = andN X xb
    wEq : wAnd a b ≡ + kOf b ob
    wEq = trans (cong (λ c → HP.if c then pw b else (HP.if pneg b then pw a else minI (pw a) (pw b))) ea) (kEq b ob)
    res : Ok n (mod2 n (+ andN va vb)) (natP CAnd a b false (wAnd a b))
    res = subst (λ q → Ok n (mod2 n (+ andN va vb)) (natP CAnd a b false q)) (sym wEq)
            (okB CAnd andN (λ A B → refl) a b oa ob false (kOf b ob) R _
                 (trans (evB CAnd andN (λ X Y → refl) andAr a b oa ob) (cong (λ v → just (andN X v)) pb))
                 (andN-<ʳ W X xb (fits-lt-sh (TC a b) sh xb fxb))
                 (subst (λ r → fits (TC a b) (+ r) ≡ true) (andN-comm xb X) (fitsAnd (TC a b) sh xb X fxb))
                 (trans (cong (λ r → mod2 n (+ r)) (andN-comm X xb))
                 (trans (andLow n W xb (zOf b ob) (zOf a oa) zb (fits-lt-sh (TC a b) sh xb fxb))
                 (trans (cong (λ r → mod2 n (+ r)) (andN-comm (mod2 n (zOf b ob)) (mod2 n (zOf a oa))))
                        (cong₂ (λ u v → mod2 n (+ andN u v)) (zLow a oa) (zLow b ob)))))
                 (ufitsB (kOf b ob) R (andN-<ʳ (kOf b ob) X xb hb)))

  -- x & k, k all ones over x's bits (maskNoop): x itself.
  module MaskN {n va vb} (a b : P) (oa : Ok n va a) (ob : Ok n vb b) (ea : pneg a ≡ false) (kz : ℤ) (t : CTy) (ep : pe b ≡ ELit kz t)
               (c : (litKeep b kz HP.&& (leI (subI (pow2 (pw a)) (+ 1)) kz HP.&& eqI (addI kz (+ 1)) (pow2 (bitLenI kz)))) ≡ true) where
    lk : litKeep b kz ≡ true
    lk = hand-l (litKeep b kz) _ c
    k L : ℕ
    k = KL.k b ob kz t ep lk
    L = bitLen k
    ek : kz ≡ + k
    ek = KL.ek b ob kz t ep lk
    c2 : (leI (subI (pow2 (pw a)) (+ 1)) kz HP.&& eqI (addI kz (+ 1)) (pow2 (bitLenI kz))) ≡ true
    c2 = handR (litKeep b kz) _ c
    kL : k ℕ.+ 1 ≡ 2 ^ L
    kL = ℕP.≡ᵇ⇒≡ (k ℕ.+ 1) (2 ^ L)
           (bT _ (subst (λ z → eqI (addI z (+ 1)) (pow2 (bitLenI z)) ≡ true) ek (handR (leI (subI (pow2 (pw a)) (+ 1)) kz) _ c2)))
    k< : k < 2 ^ L
    k< = subst (k <_) kL (ℕP.m<m+n k (ℕ.s≤s ℕ.z≤n))
    kOnes : k ≡ 2 ^ L ∸ 1
    kOnes = trans (sym (ℕP.m+n∸n≡m k 1)) (cong (_∸ 1) kL)
    ka : ℕ
    ka = kOf a oa
    kaL : ka ≤ L
    kaL = pow-le ka L (ℕP.≤-<-trans
            (le-T (2 ^ ka ∸ 1) k (subst₂ (λ q z → leI q z ≡ true) (trans (cong (λ q → subI (pow2 q) (+ 1)) (kEq a oa)) (sub1 (2 ^ ka) (ℕP.m^n>0 2 ka))) ek
                                   (hand-l (leI (subI (pow2 (pw a)) (+ 1)) kz) _ c2)))
            k<)
    xa : ℕ
    xa = proj₁ (natOf a oa ea)
    za : zOf a oa ≡ + xa
    za = proj₁ (proj₂ (natOf a oa ea))
    hxa : xa < 2 ^ L
    hxa = up (proj₂ (proj₂ (natOf a oa ea))) kaL
    chain : mod2 n (+ andN va vb) ≡ va
    chain =
      trans (cong₂ (λ u v → mod2 n (+ andN u v)) (sym (zLow a oa)) (sym (KL.low b ob kz t ep lk)))
      (trans (sym (bitLow andN and-slice n L xa k (zOf a oa) (+ k) za refl hxa k<))
      (trans (cong (λ r → mod2 n (+ r)) (trans (cong (andN xa) kOnes) (andN-ones L xa hxa)))
      (trans (cong (mod2 n) (sym za)) (zLow a oa))))
    res : Ok n (mod2 n (+ andN va vb)) a
    res = subst (λ v → Ok n v a) (sym chain) oa
