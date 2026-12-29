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

open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_; _∨_; _xor_)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_; _<_; _≤_; _∸_)
open import Data.Maybe.Base using (just; _>>=_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂) renaming (_×_ to _⊗_)
import Data.Nat.Properties as ℕP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂; subst; subst₂; sym)
import Haskell.Prelude as HP

open import Anamorph.C.Syntax using (CTy; Ty; COp; CAnd; EBin; ELit; sgn) renaming (bits to tbits)
open import Anamorph.C.Int using (fits; num; conv; cast; common; CEnv)
open import Anamorph.C.IntLaws using (lt-T; le-T; ∧-r)
open import Anamorph.Word using (mod2; andN; orN; xorN; signed)
open import Anamorph.Word.Laws using (mod2-id; mod2-<; mod2-mod2ℤ)
open import Anamorph.Word.BitLaws using (andN-comm; andN-assoc; andN-ones; mod2-andN; andN-<ˡ; andN-<ʳ; andN-idem; andN-0; orN-idem; orN-0; orN-comm; xorN-self; xorN-0; xorN-comm; orN-<; xorN-<)
open import Anamorph.Word.Bits using (andN-bit; orN-bit; xorN-bit)
open import Anamorph.C.PrintE.Sound.SignBits using (BitOp; bitOp; Q; module OnPat; neg; patV; bopV; sgnRead; zPat; zSB; modU) renaming (zOf to zS)
open import Anamorph.Word.Slice using (slice; and-slice)
open import Anamorph.C.PrintE using (P; MkP; pe; pt; pneg; pw; commonTy; natP; wAnd; litKeep; swP)
open import Anamorph.C.PrintE.Sound using (Bound; module Meaning)
open import Anamorph.C.PrintE.Sound.Base using (F-T; Shape; ufitsB; nn-fits; nn-<; fitsIn+; num-conv-sh; conv-num-sh; num-fits; fitsL-sh; fitsR-sh; fits-lt-sh; bitCut; F-ge; up; pow-le; widen; same; lt-pred)
open import Anamorph.C.PrintE.Sound.Nat using (module NatM)
open import Anamorph.C.PrintE.Sound.NatCases using (module NC; maxP)
open import Anamorph.Prim using (maxI; minI; leI; eqI; subI; addI; pow2; bitLenI)
open import Anamorph.Word using (bitLen)
open import Anamorph.C.PrintE.Sound.Widen using (module WU; hand-l; handR)
open import Anamorph.C.PrintE.Sound.Arith using (bT; SB; SB-sgn; sgnSB; SB-mono)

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

-- ---------------------------------------------------------------------------
-- Signed: the common type signed, the operands maybe negative

-- (a signed common type holds either operand's number)
fitsSgnL : ∀ s t m k z → fits (Ty s (+ suc m)) z ≡ true → ∀ b1 b2 → (m ℕ.<ᵇ k) ≡ b1 → (k ℕ.<ᵇ m) ≡ b2 →
           sgn (if b1 then Ty t (+ suc k) else (if b2 then Ty s (+ suc m) else Ty (s ∧ t) (+ suc m))) ≡ true →
           fits (if b1 then Ty t (+ suc k) else (if b2 then Ty s (+ suc m) else Ty (s ∧ t) (+ suc m))) z ≡ true
fitsSgnL s true  m k z h true  b2    e1 e2 sg = widen k s m z (lt-T m k e1) h
fitsSgnL s false m k z h true  b2    e1 e2 ()
fitsSgnL s t     m k z h false true  e1 e2 sg = h
fitsSgnL true  true  m k z h false false e1 e2 sg = h
fitsSgnL true  false m k z h false false e1 e2 ()
fitsSgnL false t     m k z h false false e1 e2 ()

fitsSgnR : ∀ s t m k z → fits (Ty t (+ suc k)) z ≡ true → ∀ b1 b2 → (m ℕ.<ᵇ k) ≡ b1 → (k ℕ.<ᵇ m) ≡ b2 →
           sgn (if b1 then Ty t (+ suc k) else (if b2 then Ty s (+ suc m) else Ty (s ∧ t) (+ suc m))) ≡ true →
           fits (if b1 then Ty t (+ suc k) else (if b2 then Ty s (+ suc m) else Ty (s ∧ t) (+ suc m))) z ≡ true
fitsSgnR s     t     m k z h true  b2    e1 e2 sg = h
fitsSgnR true  t     m k z h false true  e1 e2 sg = widen m t k z (lt-T k m e2) h
fitsSgnR false t     m k z h false true  e1 e2 ()
fitsSgnR true  true  m k z h false false e1 e2 sg = subst (λ q → fits (Ty true (+ suc q)) z ≡ true) (sym (same m k e1 e2)) h
fitsSgnR true  false m k z h false false e1 e2 ()
fitsSgnR false t     m k z h false false e1 e2 ()

fitsSgnC : ∀ A B → Shape A → Shape B → ∀ z → fits A z ≡ true → sgn (common A B) ≡ true → fits (common A B) z ≡ true
fitsSgnC .(Ty s (+ suc m)) .(Ty t (+ suc k)) (s , m , refl) (t , k , refl) z h sg = fitsSgnL s t m k z h (m ℕ.<ᵇ k) (k ℕ.<ᵇ m) refl refl sg

fitsSgnCR : ∀ A B → Shape A → Shape B → ∀ z → fits B z ≡ true → sgn (common A B) ≡ true → fits (common A B) z ≡ true
fitsSgnCR .(Ty s (+ suc m)) .(Ty t (+ suc k)) (s , m , refl) (t , k , refl) z h sg = fitsSgnR s t m k z h (m ℕ.<ᵇ k) (k ℕ.<ᵇ m) refl refl sg

-- &, |, ^ as bitwise operators (the ones above bit k: closed under them)
qcAnd : ∀ e c1 c2 → andN (Q e c1) (Q e c2) ≡ Q e (c1 ∧ c2)
qcAnd e true  true  = andN-idem (Q e true)
qcAnd e true  false = andN-0 (Q e true)
qcAnd e false true  = trans (andN-comm 0 (Q e true)) (andN-0 (Q e true))
qcAnd e false false = andN-0 0

qcOr : ∀ e c1 c2 → orN (Q e c1) (Q e c2) ≡ Q e (c1 ∨ c2)
qcOr e true  true  = orN-idem (Q e true)
qcOr e true  false = orN-0 (Q e true)
qcOr e false true  = trans (orN-comm 0 (Q e true)) (orN-0 (Q e true))
qcOr e false false = orN-0 0

qcXor : ∀ e c1 c2 → xorN (Q e c1) (Q e c2) ≡ Q e (c1 xor c2)
qcXor e true  true  = xorN-self (Q e true)
qcXor e true  false = xorN-0 (Q e true)
qcXor e false true  = trans (xorN-comm 0 (Q e true)) (xorN-0 (Q e true))
qcXor e false false = xorN-0 0

andB orB xorB : BitOp
andB = bitOp andN _∧_ andN-bit (λ W x y hx hy → andN-<ˡ W x y hx) qcAnd
orB  = bitOp orN _∨_ orN-bit orN-< qcOr
xorB = bitOp xorN _xor_ xorN-bit xorN-< qcXor

-- (a half range no wider than two others that both hold a number)
pickK : ∀ K m c → (K ℕ.≤ᵇ m) ≡ c → Σ ℕ (λ kk → (kk ≤ K) ⊗ ((kk ≤ m) ⊗ (∀ z → SB K z → SB m z → SB kk z)))
pickK K m true  e = K , ℕP.≤-refl , le-T K m e , (λ z h1 h2 → h1)
pickK K m false e = m , leF K m e , ℕP.≤-refl , (λ z h1 h2 → h2)

-- (below or not)
gtF : ∀ n k → (n ℕ.≤ᵇ k) ≡ false → k < n
gtF n k e = ℕP.≰⇒> (λ le → F-T (n ℕ.≤ᵇ k) e (ℕP.≤⇒≤ᵇ le))

module BS (j : ℕ) (ρ : CEnv) where
  open Meaning j ρ
  open NatM j ρ
  open NC j ρ using (ixOf; sbOf; swOf; tcP)
  open BC j ρ using (evB; ownFits; tcC)

  module SgnB (B : BitOp) (cop : COp)
              (eb : ∀ X Y → CS.evalBin cop X Y ≡ CS.both cop X Y)
              (ty : ∀ A B → CS.tyBin cop A B ≡ common A B)
              (ar : ∀ U x y → CS.arith cop U x y ≡ just (BitOp.bop B (conv U x) (conv U y)))
              {n va vb} (a b : P) (oa : Ok n va a) (ob : Ok n vb b) (sgC : sgn (commonTy (pt a) (pt b)) ≡ true) where
    open BitOp B
    open OnPat B
    sh : Shape (TC a b)
    sh = tcSh a b oa ob
    m : ℕ
    m = proj₁ (proj₂ sh)
    tEq : TC a b ≡ Ty (proj₁ sh) (+ suc m)
    tEq = proj₂ (proj₂ sh)
    sgTC : sgn (TC a b) ≡ true
    sgTC = subst (λ U → sgn U ≡ true) (tcP a b oa ob) sgC
    tT : TC a b ≡ Ty true (+ suc m)
    tT = trans tEq (cong (λ s → Ty s (+ suc m)) (trans (cong sgn (sym tEq)) sgTC))
    sgP : sgn (common (pt a) (pt b)) ≡ true
    sgP = subst (λ U → sgn U ≡ true) (tcC a b oa ob) sgTC
    -- (both operands in the type's half range)
    fa : fits (TC a b) (zOf a oa) ≡ true
    fa = subst (λ U → fits U (zOf a oa) ≡ true) (sym (tcC a b oa ob))
           (fitsSgnC (pt a) (pt b) (Ok.okSh oa) (Ok.okSh ob) (zOf a oa) (ownFits a oa) sgP)
    fb : fits (TC a b) (zOf b ob) ≡ true
    fb = subst (λ U → fits U (zOf b ob) ≡ true) (sym (tcC a b oa ob))
           (fitsSgnCR (pt a) (pt b) (Ok.okSh oa) (Ok.okSh ob) (zOf b ob) (ownFits b ob) sgP)
    smA : SB m (zOf a oa)
    smA = sgnSB (suc m) _ (subst (λ U → fits U (zOf a oa) ≡ true) tT fa)
    smB : SB m (zOf b ob)
    smB = sgnSB (suc m) _ (subst (λ U → fits U (zOf b ob) ≡ true) tT fb)
    -- (the printed bound: one sign bit more than the wider half range)
    ia ib c' K : ℕ
    ia = ixOf a oa
    ib = ixOf b ob
    c' = proj₁ (maxP (suc ia) (suc ib))
    K = c' ∸ 1
    iaK : ia ≤ K
    iaK = lt-pred ia c' (proj₁ (proj₂ (proj₂ (maxP (suc ia) (suc ib)))))
    ibK : ib ≤ K
    ibK = lt-pred ib c' (proj₂ (proj₂ (proj₂ (maxP (suc ia) (suc ib)))))
    wEq : maxI (swP a) (swP b) ≡ + c'
    wEq = trans (cong₂ maxI (swOf a oa) (swOf b ob)) (proj₁ (proj₂ (maxP (suc ia) (suc ib))))
    -- (a half range of kk bits below the type's, holding both)
    pk : Σ ℕ (λ kk → (kk ≤ K) ⊗ ((kk ≤ m) ⊗ (∀ z → SB K z → SB m z → SB kk z)))
    pk = pickK K m (K ℕ.≤ᵇ m) refl
    kk d : ℕ
    kk = proj₁ pk
    d = m ∸ kk
    kkK : kk ≤ K
    kkK = proj₁ (proj₂ pk)
    kkm : kk ≤ m
    kkm = proj₁ (proj₂ (proj₂ pk))
    skA : SB kk (zOf a oa)
    skA = proj₂ (proj₂ (proj₂ pk)) _ (SB-mono iaK (sbOf a oa)) smA
    skB : SB kk (zOf b ob)
    skB = proj₂ (proj₂ (proj₂ pk)) _ (SB-mono ibK (sbOf b ob)) smB
    mEq : suc m ≡ kk ℕ.+ suc d
    mEq = trans (cong suc (sym (ℕP.m+[n∸m]≡n kkm))) (sym (ℕP.+-suc kk d))
    -- (the operands' patterns, their low kk bits under their signs)
    r1 r2 : ℕ
    r1 = mod2 kk (zOf a oa)
    r2 = mod2 kk (zOf b ob)
    pA : conv (TC a b) (zOf a oa) ≡ r1 ℕ.+ Q d (neg (zOf a oa)) ℕ.* 2 ^ kk
    pA = trans (cong (λ U → conv U (zOf a oa)) tT) (trans (cong (λ q → mod2 q (zOf a oa)) mEq) (patV kk d (zOf a oa) skA))
    pB : conv (TC a b) (zOf b ob) ≡ r2 ℕ.+ Q d (neg (zOf b ob)) ℕ.* 2 ^ kk
    pB = trans (cong (λ U → conv U (zOf b ob)) tT) (trans (cong (λ q → mod2 q (zOf b ob)) mEq) (patV kk d (zOf b ob) skB))
    r : ℕ
    r = bop r1 r2
    c : Bool
    c = f (neg (zOf a oa)) (neg (zOf b ob))
    hr : r < 2 ^ kk
    hr = bd kk r1 r2 (mod2-< kk (zOf a oa)) (mod2-< kk (zOf b ob))
    R : ℕ
    R = bop (conv (TC a b) (zOf a oa)) (conv (TC a b) (zOf b ob))
    rEq : R ≡ r ℕ.+ Q d c ℕ.* 2 ^ kk
    rEq = trans (cong₂ bop pA pB) (bopV kk d r1 r2 (neg (zOf a oa)) (neg (zOf b ob)) (mod2-< kk (zOf a oa)) (mod2-< kk (zOf b ob)))
    zR : ℤ
    zR = zS kk r c
    numR : num (TC a b) R ≡ zR
    numR = trans (cong (λ U → num U R) tT) (trans (cong (λ q → signed q R) mEq) (trans (cong (signed (kk ℕ.+ suc d)) rEq) (sgnRead kk d r c hr)))
    -- (n past kk)
    ee : ℕ
    ee = n ∸ suc kk
    nEqF : (n ℕ.≤ᵇ kk) ≡ false → n ≡ kk ℕ.+ suc ee
    nEqF e = sym (trans (ℕP.+-suc kk ee) (ℕP.m+[n∸m]≡n (gtF n kk e)))
    -- (its low n bits: the operator's of theirs)
    lowSel : ∀ c0 → (n ℕ.≤ᵇ kk) ≡ c0 → mod2 n zR ≡ bop (mod2 n (zOf a oa)) (mod2 n (zOf b ob))
    lowSel true e =
      trans (sym (mod2-mod2ℤ (ℕP.≤-trans (le-T n kk e) (ℕP.n≤1+n kk)) zR))
      (trans (cong (λ q → mod2 n (+ q)) (trans (cong (λ q → mod2 q zR) (sym (ℕP.+-comm kk 1))) (zPat kk 0 r c hr)))
      (trans (sym (mod2-mod2ℤ (le-T n kk e) (+ (r ℕ.+ Q 0 c ℕ.* 2 ^ kk))))
      (trans (cong (λ q → mod2 n (+ q)) (modU kk r (Q 0 c) hr))
      (trans (loOp n r1 r2)
             (cong₂ bop (mod2-mod2ℤ (le-T n kk e) (zOf a oa)) (mod2-mod2ℤ (le-T n kk e) (zOf b ob)))))))
    lowSel false e =
      trans (cong (λ q → mod2 q zR) (nEqF e))
      (trans (zPat kk ee r c hr)
      (sym (trans (cong₂ (λ u v → bop (mod2 u (zOf a oa)) (mod2 v (zOf b ob))) (nEqF e) (nEqF e))
           (trans (cong₂ bop (patV kk ee (zOf a oa) skA) (patV kk ee (zOf b ob) skB))
                  (bopV kk ee r1 r2 (neg (zOf a oa)) (neg (zOf b ob)) (mod2-< kk (zOf a oa)) (mod2-< kk (zOf b ob)))))))
    -- The result.
    vLt : va < 2 ^ n
    vLt = subst (_< 2 ^ n) (zLow a oa) (mod2-< n (zOf a oa))
    wLt : vb < 2 ^ n
    wLt = subst (_< 2 ^ n) (zLow b ob) (mod2-< n (zOf b ob))
    low : mod2 n zR ≡ mod2 n (+ bop va vb)
    low = trans (lowSel (n ℕ.≤ᵇ kk) refl)
                (trans (cong₂ bop (zLow a oa) (zLow b ob)) (sym (mod2-id n (bd n va vb vLt wLt))))
    sbR : SB kk zR
    sbR = zSB kk r c hr
    hR : R < 2 ^ ℤ.∣ tbits (TC a b) ∣
    hR = bd ℤ.∣ tbits (TC a b) ∣ _ _ (mod2-< ℤ.∣ tbits (TC a b) ∣ (zOf a oa)) (mod2-< ℤ.∣ tbits (TC a b) ∣ (zOf b ob))
    res : Ok n (mod2 n (+ bop va vb)) (natP cop a b true (maxI (swP a) (swP b)))
    res = subst (λ q → Ok n (mod2 n (+ bop va vb)) (natP cop a b true q)) (sym wEq)
            (ok (trans (ty (CS.tyOf (pe a)) (CS.tyOf (pe b))) (tcEq a b oa ob)) R (evB cop bop eb ar a b oa ob)
                (subst (λ U → mod2 n (num U R) ≡ mod2 n (+ bop va vb)) (tcEq a b oa ob) (trans (cong (mod2 n) numR) low))
                (subst (λ U → Bound true (+ c') (num U R)) (tcEq a b oa ob)
                       (subst (Bound true (+ c')) (sym numR) (SB-sgn c' zR (SB-mono kkK sbR))))
                (subst Shape (tcEq a b oa ob) sh) (c' , refl)
                (subst (λ U → R < 2 ^ ℤ.∣ tbits U ∣) (tcEq a b oa ob) hR))
