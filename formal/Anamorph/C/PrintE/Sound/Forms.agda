-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: Anamorph.C.PrintE is compiled by agda2hs.)
--
-- The printer's other forms of plan 0.16's port (section 4, C6b): x >> k
-- of an exact operand in its own type (shrK), x >> k of a signed operand
-- kept where it already is one (asSigned), division in the operands'
-- common type, signed comparisons of operands kept where both fit.
module Anamorph.C.PrintE.Sound.Forms where

open import Data.Bool.Base using (Bool; true; false; if_then_else_; not; T; _∧_)
open import Data.Empty using (⊥-elim)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_; _<_; _≤_; _∸_; _/_)
open import Data.Nat.DivMod using (m<n⇒m/n≡0; m<n*o⇒m/o<n; m/n≤m; m%n≤m; _%_)
open import Data.Integer.Properties using (+◃n≡+n)
open import Data.Integer.Base using (_◃_)
import Data.Sign.Base as Sign
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂) renaming (_×_ to _⊗_)
import Data.Nat.Properties as ℕP
import Data.Integer.Properties as ℤP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂; subst; subst₂; sym)
import Haskell.Prelude as HP
open import Haskell.Prim.Integer using (iNumberInteger)

open import Anamorph.C.Syntax using (CTy; Ty; CE; COp; CShr; CDiv; CMod; EBin; ECast; ELit; EVar; ELoad; EGlob; EPVar; EPAt; EUnk; EPIx; EIx; EUn; ESel; sgn) renaming (bits to tbits)
open import Anamorph.C.Int using (fits; num; conv; cast; common; prom; result; CEnv)
open import Anamorph.C.IntLaws using (le-T; lt-T; ft; result-fits)
open import Anamorph.Prim using (leI; ltI; subI; minI; eqI; pow2)
open import Anamorph.Word using (mod2; signed; sext; shiftRℕ; shiftRℤ)
open import Anamorph.Word.Laws using (mod2-id; mod2-<; signed-small; signed-neg)
open import Anamorph.IR.Expr using (W32)
open import Anamorph.C.PrintE using (P; MkP; pe; pt; pneg; pw; constP; shrK; widenP; widenU; castWP; litKeep; litOf; sameTy; u64; exactP; intT)
import Anamorph.C.PrintE as PE
open import Anamorph.C.PrintE.Sound using (module Meaning)
open import Anamorph.C.PrintE.Sound.Base using (Shape; ufitsB; nn-fits; fitsLt; leF; up; F-ge; lit-sh; litNum; promote-eq; fitsSh; num-conv-sh; modW)
open import Anamorph.C.PrintE.Sound.BitCases using (gtF; fitsSgnC; fitsSgnCR)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Data.Bool.Properties as BP
open import Anamorph.C.PrintE using (litTy)
open import Anamorph.Prim using (bitLenI)
open import Anamorph.Word.Laws using (mod2-0; mod2-signed; mod2-mod2ℤ)
open import Anamorph.C.PrintE.Sound.Base using (signed-fits; promote-sh; cty2; common-sh; fitsL-sh; fitsR-sh)
open import Anamorph.C.PrintE using (commonTy)
open import Anamorph.C.PrintE using (promote)
open import Anamorph.C.PrintE.Sound.Arith using (SB-mono)
open import Anamorph.C.PrintE.Sound.Arith using (SB; SB-abs; sgnSB; bT)
open import Anamorph.C.PrintE.Sound.NatCases using (module NC)
open import Anamorph.C.PrintE.Sound.Widen using (module WU; hand-l; handR; notF)
open import Anamorph.C.PrintE.Sound.Unary using (widenU-ty; sameU64)
open import Anamorph.C.PrintE.Sound.Ops using (subN)

-- ---------------------------------------------------------------------------
-- Numbers

-- (a number in a half range: read back from its low bits)
sgnBack : ∀ k z → SB k z → signed (suc k) (mod2 (suc k) z) ≡ z
sgnBack k (+ x)    h =
  trans (cong (signed (suc k)) (mod2-id (suc k) (ℕP.<-≤-trans (ℤP.drop‿+<+ (proj₂ h)) (ℕP.^-monoʳ-≤ 2 (ℕP.n≤1+n k)))))
        (signed-small (suc k) x (ℤP.drop‿+<+ (proj₂ h)))
sgnBack k -[1+ i ] h = signed-neg k i (SB-abs k -[1+ i ] h)

-- (a smaller number, not negative, fits too)
fitsDown : ∀ s m a b → b ≤ a → fits (Ty s (+ suc m)) (+ a) ≡ true → fits (Ty s (+ suc m)) (+ b) ≡ true
fitsDown false m a b le h = ufitsB (suc m) b (ℕP.≤-<-trans le (fitsLt false m a h))
fitsDown true  m a b le h = nn-fits true m b (ℕP.≤-<-trans le (ℤP.drop‿+<+ (proj₂ (sgnSB (suc m) (+ a) h))))

-- (x >> k: below 2^(P - k))
shrLe : ∀ v k → shiftRℕ v k ≤ v
shrLe v k = m/n≤m v (2 ^ k) ⦃ ℕP.m^n≢0 2 k ⦄

shrBound : ∀ P k v → k ≤ P → v < 2 ^ P → shiftRℕ v k < 2 ^ (P ∸ k)
shrBound P k v le h =
  m<n*o⇒m/o<n ⦃ ℕP.m^n≢0 2 k ⦄
    (subst (v <_) (trans (cong (2 ^_) (sym (ℕP.m∸n+n≡m le))) (ℕP.^-distribˡ-+-* 2 (P ∸ k) k)) h)

shrZero : ∀ P k v → P ≤ k → v < 2 ^ P → shiftRℕ v k ≡ 0
shrZero P k v le h = m<n⇒m/n≡0 ⦃ ℕP.m^n≢0 2 k ⦄ (ℕP.<-≤-trans h (ℕP.^-monoʳ-≤ 2 le))

-- (the smaller of two widths)
minSelL : ∀ a b → b ≤ a → ∀ c → (a ℕ.≤ᵇ b) ≡ c → (if c then + a else + b) ≡ + b
minSelL a b le true  e = cong +_ (ℕP.≤-antisym (le-T a b e) le)
minSelL a b le false e = refl

minLe : ∀ a b → b ≤ a → minI (+ a) (+ b) ≡ + b
minLe a b le = minSelL a b le (a ℕ.≤ᵇ b) refl


-- (widenP: not negative, and of an operand's width where that is not)
pwC : ∀ w Pb p → pneg p ≡ false → pw p ≡ + Pb → Pb ≤ w → pw (castWP (+ w) p) ≡ + Pb
pwC w Pb p en eP le = trans (cong (λ b → HP.if b then + w else minI (+ w) (pw p)) en) (trans (cong (minI (+ w)) eP) (minLe w Pb le))

pwSel : ∀ w Pb p k → pneg p ≡ false → pw p ≡ + Pb → Pb ≤ w → ∀ c →
        pw (HP.if c then MkP (ELit k (Ty false (+ w))) (Ty false (+ w)) false (pw p) else castWP (+ w) p) ≡ + Pb
pwSel w Pb p k en eP le true  = eP
pwSel w Pb p k en eP le false = pwC w Pb p en eP le

pwU : ∀ w chk Pb p → pneg p ≡ false → pw p ≡ + Pb → Pb ≤ w → ∀ e →
      pw (HP.maybe (castWP (+ w) p) (λ k → HP.if litKeep p k HP.&& (leI (pw p) (+ w) HP.&& chk) then MkP (ELit k (Ty false (+ w))) (Ty false (+ w)) false (pw p) else castWP (+ w) p) (litOf e))
      ≡ + Pb
pwU w chk Pb p en eP le (ELit k t)   = pwSel w Pb p k en eP le (litKeep p k HP.&& (leI (pw p) (+ w) HP.&& chk))
pwU w chk Pb p en eP le (EVar _ _)   = pwC w Pb p en eP le
pwU w chk Pb p en eP le (ELoad _ _)  = pwC w Pb p en eP le
pwU w chk Pb p en eP le (EGlob _ _)  = pwC w Pb p en eP le
pwU w chk Pb p en eP le (EPVar _ _)  = pwC w Pb p en eP le
pwU w chk Pb p en eP le (EPAt _ _ _ _ _)  = pwC w Pb p en eP le
pwU w chk Pb p en eP le (EUnk _ _)  = pwC w Pb p en eP le
pwU w chk Pb p en eP le (EPIx _ _ _ _ _)  = pwC w Pb p en eP le
pwU w chk Pb p en eP le (EIx _ _ _ _ _ _ _)  = pwC w Pb p en eP le
pwU w chk Pb p en eP le (ECast _ _)  = pwC w Pb p en eP le
pwU w chk Pb p en eP le (EBin _ _ _) = pwC w Pb p en eP le
pwU w chk Pb p en eP le (EUn _ _)    = pwC w Pb p en eP le
pwU w chk Pb p en eP le (ESel _ _ _) = pwC w Pb p en eP le

pwWSel : ∀ Pb p → pneg p ≡ false → pw p ≡ + Pb → Pb ≤ 64 → ∀ c → pw (HP.if c then p else widenU (+ 64) true p) ≡ + Pb
pwWSel Pb p en eP le true  = eP
pwWSel Pb p en eP le false = pwU 64 true Pb p en eP le (pe p)

pwW : ∀ Pb p → pneg p ≡ false → pw p ≡ + Pb → Pb ≤ 64 → pw (widenP p) ≡ + Pb
pwW Pb p en eP le = pwWSel Pb p en eP le (sameTy (pt p) u64)

pnSel : ∀ w p k → ∀ c → pneg (HP.if c then MkP (ELit k (Ty false w)) (Ty false w) false (pw p) else castWP w p) ≡ false
pnSel w p k true  = refl
pnSel w p k false = refl

pnU : ∀ w chk p e →
      pneg (HP.maybe (castWP w p) (λ k → HP.if litKeep p k HP.&& (leI (pw p) w HP.&& chk) then MkP (ELit k (Ty false w)) (Ty false w) false (pw p) else castWP w p) (litOf e))
      ≡ false
pnU w chk p (ELit k t)   = pnSel w p k (litKeep p k HP.&& (leI (pw p) w HP.&& chk))
pnU w chk p (EVar _ _)   = refl
pnU w chk p (ELoad _ _)  = refl
pnU w chk p (EGlob _ _)  = refl
pnU w chk p (EPVar _ _)  = refl
pnU w chk p (EPAt _ _ _ _ _)  = refl
pnU w chk p (EUnk _ _)  = refl
pnU w chk p (EPIx _ _ _ _ _)  = refl
pnU w chk p (EIx _ _ _ _ _ _ _)  = refl
pnU w chk p (ECast _ _)  = refl
pnU w chk p (EBin _ _ _) = refl
pnU w chk p (EUn _ _)    = refl
pnU w chk p (ESel _ _ _) = refl

pnWSel : ∀ p → pneg p ≡ false → ∀ c → pneg (HP.if c then p else widenU (+ 64) true p) ≡ false
pnWSel p en true  = en
pnWSel p en false = pnU (+ 64) true p (pe p)

pnW : ∀ p → pneg p ≡ false → pneg (widenP p) ≡ false
pnW p en = pnWSel p en (sameTy (pt p) u64)

ptWSel : ∀ p → Shape (pt p) → ∀ c → sameTy (pt p) u64 ≡ c → pt (HP.if c then p else widenU (+ 64) true p) ≡ Ty false (+ 64)
ptWSel p sh true  e = sameU64 (pt p) sh e
ptWSel p sh false e = widenU-ty (+ 64) true p

ptW : ∀ p → Shape (pt p) → pt (widenP p) ≡ Ty false (+ 64)
ptW p sh = ptWSel p sh (sameTy (pt p) u64) refl

-- (the same type: it)
sameSel : ∀ s t a b → (HP.if s then t else HP.not t) ≡ true → a ≡ b → Ty s (+ suc a) ≡ Ty t (+ suc b)
sameSel true  true  a b e refl = refl
sameSel false false a b e refl = refl
sameSel true  false a b () q
sameSel false true  a b () q

sameEq : ∀ U V → Shape U → Shape V → sameTy U V ≡ true → U ≡ V
sameEq .(Ty s (+ suc a)) .(Ty t (+ suc b)) (s , a , refl) (t , b , refl) e =
  sameSel s t a b (handR (eqI (+ suc a) (+ suc b)) _ e) (ℕP.suc-injective (ℕP.≡ᵇ⇒≡ (suc a) (suc b) (bT _ (hand-l (eqI (+ suc a) (+ suc b)) _ e))))

-- (a number that fits: result's conversion)
resultSh : ∀ U → Shape U → ∀ z → fits U z ≡ true → result U z ≡ just (conv U z)
resultSh .(Ty s (+ suc m)) (s , m , refl) z h = result-fits s m z h

-- (a quotient or remainder of numbers not negative: not more than the dividend)
fitsLe : ∀ U → Shape U → ∀ a b → b ≤ a → fits U (+ a) ≡ true → fits U (+ b) ≡ true
fitsLe .(Ty s (+ suc m)) (s , m , refl) a b le h = fitsDown s m a b le h

-- (the common type's sign: the same both ways)
sgnSel : ∀ s t m k b1 b2 → (m ℕ.<ᵇ k) ≡ b1 → (k ℕ.<ᵇ m) ≡ b2 →
         sgn (if b1 then Ty t (+ suc k) else (if b2 then Ty s (+ suc m) else Ty (s ∧ t) (+ suc m)))
         ≡ sgn (if b2 then Ty s (+ suc m) else (if b1 then Ty t (+ suc k) else Ty (t ∧ s) (+ suc k)))
sgnSel s t m k true  true  e1 e2 = ⊥-elim (ℕP.<-asym (ℕP.<ᵇ⇒< m k (bT _ e1)) (ℕP.<ᵇ⇒< k m (bT _ e2)))
sgnSel s t m k true  false e1 e2 = refl
sgnSel s t m k false true  e1 e2 = refl
sgnSel s t m k false false e1 e2 = BP.∧-comm s t

sgnSym : ∀ A B → Shape A → Shape B → sgn (common A B) ≡ sgn (common B A)
sgnSym .(Ty s (+ suc m)) .(Ty t (+ suc k)) (s , m , refl) (t , k , refl) = sgnSel s t m k (m ℕ.<ᵇ k) (k ℕ.<ᵇ m) refl refl

sgnSymT : ∀ A B → Shape A → Shape B → sgn (commonTy A B) ≡ sgn (commonTy B A)
sgnSymT A B sa sb = trans (cong sgn (cty2 A B sa sb)) (trans (sgnSym A B sa sb) (cong sgn (sym (cty2 B A sb sa))))

-- (Haskell's && and ||, swapped)
andC : ∀ x y → (x HP.&& y) ≡ (y HP.&& x)
andC true  true  = refl
andC true  false = refl
andC false true  = refl
andC false false = refl

swap3 : ∀ x y r → (x HP.&& (y HP.&& r)) ≡ (y HP.&& (x HP.&& r))
swap3 true  true  r = refl
swap3 true  false r = refl
swap3 false true  r = refl
swap3 false false r = refl

orT : ∀ x y → (x HP.|| y) ≡ true → ∀ c → x ≡ c → (c ≡ true) ⊎ (y ≡ true)
orT x y h true  e = inj₁ refl
orT x y h false e = inj₂ (subst (λ q → (q HP.|| y) ≡ true) e h)

-- (the literal 0 as compiled)
czero : ∀ ib w → constP ib w (HP.Number.fromNat iNumberInteger 0) ≡ constP ib w (+ 0)
czero ib w = refl

-- ---------------------------------------------------------------------------
-- The forms

module FM (j : ℕ) (ρ : CEnv) (j6 : 6 ≤ j)
          (pT32 : prom (suc j) (Ty false (+ 32)) ≡ Ty false (+ 32))
          (pT64 : prom (suc j) (Ty false (+ 64)) ≡ Ty false (+ 64)) where
  open Meaning j ρ
  open NC j ρ using (kOf; natOf)
  open WU j ρ using (module Wd)
  open Wd pT32 pT64 using (widenP-ok)

  -- An operand not negative, of at most n bits: exact.
  exX : ∀ {n v} q (o : Ok n v q) → pneg q ≡ false → ℕ
  exX q o en = proj₁ (natOf q o en)

  exNumF : ∀ {n v} q (o : Ok n v q) (en : pneg q ≡ false) → num (pt q) (Ok.okX o) ≡ + exX q o en
  exNumF q o en = trans (cong (λ U → num U (Ok.okX o)) (sym (Ok.okTy o))) (proj₁ (proj₂ (natOf q o en)))

  exLt : ∀ {n v} q (o : Ok n v q) (en : pneg q ≡ false) → exX q o en < 2 ^ kOf q o
  exLt q o en = proj₂ (proj₂ (natOf q o en))

  exactFrom : ∀ {n v} q (o : Ok n v q) → pneg q ≡ false → kOf q o ≤ n → Exact n v q
  exactFrom {n} {v} q o en le =
    o , trans (exNumF q o en)
              (cong +_ (trans (sym (mod2-id n (up (exLt q o en) le))) (trans (cong (mod2 n) (sym (exNumF q o en))) (Ok.okLow o))))

  -- (an exact operand: its value below 2^k)
  exBound : ∀ {n v} q (x : Exact n v q) (en : pneg q ≡ false) → v < 2 ^ kOf q (proj₁ x)
  exBound q x en = subst (_< 2 ^ kOf q (proj₁ x)) (ℤP.+-injective (trans (sym (exNumF q (proj₁ x) en)) (proj₂ x))) (exLt q (proj₁ x) en)

  -- x >> k of an exact operand q of at most P bits, in q's own type, k
  -- below its width: below 2^(P - k).
  module ShrC {n va} (q : P) (x : Exact n va q) (Pb : ℕ) (vl : va < 2 ^ Pb) (Pn : Pb ≤ n)
              (s : Bool) (m : ℕ) (eT : pt q ≡ Ty s (+ suc m)) (k : ℕ) (kP : k ≤ Pb) (km : k < suc m) (kj : k < 2 ^ j) where
    o : Ok n va q
    o = proj₁ x
    X R : ℕ
    X = Ok.okX o
    R = shiftRℕ va k
    Y : ℕ
    Y = conv (pt q) (+ R)
    ev : CS.eval (EBin CShr (pe q) (ELit (+ k) INT)) ≡ just Y
    ev = trans (cong (λ mm → mm >>= λ x1 → CS.shiftR (CS.tyOf (pe q)) (num (CS.tyOf (pe q)) x1) (num INT (conv INT (+ k)))) (Ok.okEv o))
         (trans (cong (CS.shiftR (CS.tyOf (pe q)) (num (CS.tyOf (pe q)) X)) (cntN k kj))
         (trans (cong (λ U → CS.shiftR U (num U X) (+ k)) (Ok.okTy o))
         (trans (cong (λ z → CS.shiftR (pt q) z (+ k)) (proj₂ x))
         (trans (cong (λ U → CS.shiftR U (+ va) (+ k)) eT)
         (trans (cong (λ b → if b then nothing else just (conv (Ty s (+ suc m)) (+ R))) (leF (suc m) k km))
                (cong (λ U → just (conv U (+ R))) (sym eT)))))))
    fq : fits (pt q) (+ va) ≡ true
    fq = subst (λ z → fits (pt q) z ≡ true) (proj₂ x) (fitsSh (pt q) (Ok.okSh o) X (Ok.okXlt o))
    fR : fits (pt q) (+ R) ≡ true
    fR = subst (λ U → fits U (+ R) ≡ true) (sym eT) (fitsDown s m va R (shrLe va k) (subst (λ U → fits U (+ va) ≡ true) eT fq))
    numY : num (pt q) Y ≡ + R
    numY = num-conv-sh (pt q) (Ok.okSh o) (+ R) fR
    rB : R < 2 ^ (Pb ∸ k)
    rB = shrBound Pb k va kP vl
    res : Ok n R (MkP (EBin CShr (pe q) (ELit (+ k) INT)) (pt q) false (+ (Pb ∸ k)))
    res = ok (Ok.okTy o) Y ev
             (trans (cong (mod2 n) numY) (mod2-id n (ℕP.≤-<-trans (shrLe va k) (ok-< o))))
             (trans (cong (fits (Ty false (+ (Pb ∸ k)))) numY) (ufitsB (Pb ∸ k) R rB))
             (Ok.okSh o) (Pb ∸ k , refl) (mod2-< ℤ.∣ tbits (pt q) ∣ (+ R))

  -- (the constant 0, at any demand)
  zeroOk : ∀ n → Ok n 0 (constP (+ suc j) W32 (+ 0))
  zeroOk n =
    subst (λ z → Ok n 0 (MkP (ELit z (litTy (+ suc j) z)) (litTy (+ suc j) z) false (bitLenI z))) (sym (modW W32 0 (ℕP.m^n>0 2 32)))
          (retarget (lit-ok W32 0 (ℕP.m^n>0 2 32)) n 0 (trans (cong (mod2 n) (litNum j 0 (ℕP.m^n>0 2 64))) (mod2-0 n)))

  -- x >> k (shrK), of an exact operand not negative of Pb ≤ n bits.
  module ShrK {n va} (a : P) (x : Exact n va a) (en : pneg a ≡ false) (Pb : ℕ) (eP : pw a ≡ + Pb) (Pn : Pb ≤ n) (n64 : n ≤ 64)
              (k : ℕ) (kn : k < n) where
    kO : kOf a (proj₁ x) ≡ Pb
    kO = ℤP.+-injective (trans (sym (proj₂ (Ok.okPos (proj₁ x)))) eP)
    vl : va < 2 ^ Pb
    vl = subst (λ q → va < 2 ^ q) kO (exBound a x en)
    kj : k < 2 ^ j
    kj = ℕP.<-≤-trans (ℕP.<-≤-trans kn n64) (ℕP.^-monoʳ-≤ 2 j6)
    R : ℕ
    R = shiftRℕ va k
    subE : k ≤ Pb → subI (pw a) (+ k) ≡ + (Pb ∸ k)
    subE le = trans (cong (λ w → subI w (+ k)) eP) (subN Pb k le)
    sh : Shape (pt a)
    sh = Ok.okSh (proj₁ x)
    -- (in its own type)
    own : k < Pb → ∀ s m → pt a ≡ Ty s (+ suc m) → ltI (+ k) (tbits (pt a)) ≡ true →
          Ok n R (MkP (EBin CShr (pe a) (ELit (+ k) (intT (+ suc j)))) (pt a) false (subI (pw a) (+ k)))
    own kP s m eT lt =
      subst (λ w → Ok n R (MkP (EBin CShr (pe a) (ELit (+ k) INT)) (pt a) false w)) (sym (subE (ℕP.<⇒≤ kP)))
            (ShrC.res a x Pb vl Pn s m eT k (ℕP.<⇒≤ kP) (ℕP.<ᵇ⇒< k (suc m) (bT _ (subst (λ U → ltI (+ k) (tbits U) ≡ true) eT lt))) kj)
    -- (else as uint64_t)
    wo : Ok n va (widenP a)
    wo = widenP-ok a (proj₁ x) n64
    wx : Exact n va (widenP a)
    wx = exactFrom (widenP a) wo (pnW a en)
                   (subst (_≤ n) (sym (ℤP.+-injective (trans (sym (proj₂ (Ok.okPos wo))) (pwW Pb a en eP (ℕP.≤-trans Pn n64))))) Pn)
    wide : k < Pb → Ok n R (MkP (EBin CShr (pe (widenP a)) (ELit (+ k) (intT (+ suc j)))) u64 false (subI (pw a) (+ k)))
    wide kP =
      subst₂ (λ U w → Ok n R (MkP (EBin CShr (pe (widenP a)) (ELit (+ k) INT)) U false w)) (ptW a sh) (sym (subE (ℕP.<⇒≤ kP)))
             (ShrC.res (widenP a) wx Pb vl Pn false 63 (ptW a sh) k (ℕP.<⇒≤ kP) (ℕP.<-≤-trans kn n64) kj)
    sel2 : k < Pb → ∀ c → ltI (+ k) (tbits (pt a)) ≡ c →
           Ok n R (HP.if c then MkP (EBin CShr (pe a) (ELit (+ k) (intT (+ suc j)))) (pt a) false (subI (pw a) (+ k))
                   else MkP (EBin CShr (pe (widenP a)) (ELit (+ k) (intT (+ suc j)))) u64 false (subI (pw a) (+ k)))
    sel2 kP true  e = own kP (proj₁ sh) (proj₁ (proj₂ sh)) (proj₂ (proj₂ sh)) e
    sel2 kP false e = wide kP
    sel1 : ∀ c → leI (pw a) (+ k) ≡ c →
           Ok n R (HP.if c then constP (+ suc j) W32 (HP.Number.fromNat iNumberInteger 0)
                   else (HP.if ltI (+ k) (tbits (pt a)) then MkP (EBin CShr (pe a) (ELit (+ k) (intT (+ suc j)))) (pt a) false (subI (pw a) (+ k))
                         else MkP (EBin CShr (pe (widenP a)) (ELit (+ k) (intT (+ suc j)))) u64 false (subI (pw a) (+ k))))
    sel1 true  e = subst₂ (Ok n) (sym (shrZero Pb k va (le-T Pb k (subst (λ w → leI w (+ k) ≡ true) eP e)) vl)) (sym (czero (+ suc j) W32)) (zeroOk n)
    sel1 false e = sel2 (gtF Pb k (subst (λ w → leI w (+ k) ≡ false) eP e)) _ refl
    res : Ok n R (shrK (+ suc j) (+ k) a)
    res = sel1 _ refl

  -- ---------------------------------------------------------------------------
  -- x >> k as a signed number (asSigned): an operand kept where it is of the
  -- promoted signed type already, its number in the half range

  open NC j ρ using (ixOf; sbOf; swOf)

  -- (its number: the value read as signed)
  sbM : ∀ m {v} p (o : Ok (suc m) v p) → leI (PE.swP p) (+ suc m) ≡ true → SB m (num (pt p) (Ok.okX o))
  sbM m p o h =
    subst (λ U → SB m (num U (Ok.okX o))) (Ok.okTy o)
          (SB-mono (ℕ.s≤s⁻¹ (le-T (suc (ixOf p o)) (suc m) (subst (λ w → leI w (+ suc m) ≡ true) (swOf p o) h))) (sbOf p o))

  numSigned : ∀ m {v} p (o : Ok (suc m) v p) → leI (PE.swP p) (+ suc m) ≡ true → num (pt p) (Ok.okX o) ≡ signed (suc m) v
  numSigned m p o h = trans (sym (sgnBack m _ (sbM m p o h))) (cong (signed (suc m)) (Ok.okLow o))

  -- (C's >> of it: in its own type)
  module SarK {m v} (p : P) (o : Ok (suc m) v p) (w2 : ℕ) (eT : pt p ≡ Ty true (+ suc w2)) (le : suc m ≤ suc w2)
              (nS : num (pt p) (Ok.okX o) ≡ signed (suc m) v) (k : ℕ) (km : k < suc m) (kj : k < 2 ^ j) where
    Z : ℤ
    Z = shiftRℤ (signed (suc m) v) k
    X' : ℕ
    X' = mod2 (suc w2) Z
    ev : CS.eval (EBin CShr (pe p) (ELit (+ k) INT)) ≡ just X'
    ev = trans (cong (λ mm → mm >>= λ x1 → CS.shiftR (CS.tyOf (pe p)) (num (CS.tyOf (pe p)) x1) (num INT (conv INT (+ k)))) (Ok.okEv o))
         (trans (cong (CS.shiftR (CS.tyOf (pe p)) (num (CS.tyOf (pe p)) (Ok.okX o))) (cntN k kj))
         (trans (cong (λ U → CS.shiftR U (num U (Ok.okX o)) (+ k)) (Ok.okTy o))
         (trans (cong (λ z → CS.shiftR (pt p) z (+ k)) nS)
         (trans (cong (λ U → CS.shiftR U (signed (suc m) v) (+ k)) eT)
                (cong (λ b → if b then nothing else just X') (leF (suc w2) k (ℕP.<-≤-trans km le)))))))
    res : Ok (suc m) (mod2 (suc m) Z) (MkP (EBin CShr (pe p) (ELit (+ k) INT)) (Ty true (+ suc w2)) true (+ suc w2))
    res = ok (trans (Ok.okTy o) eT) X' ev
             (trans (mod2-signed le X') (mod2-mod2ℤ le Z))
             (signed-fits w2 X' (mod2-< (suc w2) Z))
             (true , w2 , refl) (suc w2 , refl) (mod2-< (suc w2) Z)

  -- (the promoted signed type of m + 1 bits)
  promS : ∀ m → ∀ b → (m ℕ.<ᵇ j) ≡ b → Σ ℕ (λ w2 → (promote (+ suc j) (tS m) ≡ Ty true (+ suc w2)) ⊗ (suc m ≤ suc w2))
  promS m true  e = j , trans (promote-eq j true (suc m)) (cong (λ b → if b then Ty true (+ suc j) else Ty true (+ suc m)) e) , ℕ.s≤s (ℕP.<⇒≤ (ℕP.<ᵇ⇒< m j (bT _ e)))
  promS m false e = m , trans (promote-eq j true (suc m)) (cong (λ b → if b then Ty true (+ suc j) else Ty true (+ suc m)) e) , ℕP.≤-refl

  psOf : ∀ m → Σ ℕ (λ w2 → (promote (+ suc j) (tS m) ≡ Ty true (+ suc w2)) ⊗ (suc m ≤ suc w2))
  psOf m = promS m (m ℕ.<ᵇ j) refl

  -- So: asSigned, then >> k.
  sarSel : ∀ m {v} p (o : Ok (suc m) v p) k → k < suc m → k < 2 ^ j → ∀ c →
           (leI (PE.swP p) (+ suc m) HP.&& sameTy (pt p) (promote (+ suc j) (Ty true (+ suc m)))) ≡ c →
           Ok (suc m) (mod2 (suc m) (shiftRℤ (signed (suc m) v) k))
              (MkP (EBin CShr (pe (HP.if c then p else MkP (ECast (Ty true (+ suc m)) (pe p)) (promote (+ suc j) (Ty true (+ suc m))) true (+ suc m)))
                         (ELit (+ k) INT))
                   (promote (+ suc j) (tS m)) true (tbits (promote (+ suc j) (tS m))))
  sarSel m p o k km kj true  e =
    subst (λ U → Ok (suc m) _ (MkP (EBin CShr (pe p) (ELit (+ k) INT)) U true (tbits U))) (sym (proj₁ (proj₂ (psOf m))))
          (SarK.res p o (proj₁ (psOf m)) (trans (sameEq (pt p) _ (Ok.okSh o) (promote-sh j true m) (handR (leI (PE.swP p) (+ suc m)) _ e)) (proj₁ (proj₂ (psOf m))))
                    (proj₂ (proj₂ (psOf m))) (numSigned m p o (hand-l (leI (PE.swP p) (+ suc m)) _ e)) k km kj)
  sarSel m p o k km kj false e = sar-ok m _ p k km kj o

  -- A sign extension: the value as a signed number of the width, cast only
  -- where it is not one already.
  sextSel : ∀ m {v} p (o : Ok (suc m) v p) n → ∀ c →
            (leI (PE.swP p) (+ suc m) HP.&& sameTy (pt p) (promote (+ suc j) (Ty true (+ suc m)))) ≡ c →
            Ok n (sext (suc m) n v) (HP.if c then p else MkP (ECast (Ty true (+ suc m)) (pe p)) (promote (+ suc j) (Ty true (+ suc m))) true (+ suc m))
  sextSel m p o n true  e = retarget o n _ (cong (mod2 n) (numSigned m p o (hand-l (leI (PE.swP p) (+ suc m)) _ e)))
  sextSel m p o n false e = sext-ok m _ p o n

  sextAs-ok : ∀ m {v} p (o : Ok (suc m) v p) n → Ok n (sext (suc m) n v) (PE.asSigned (+ suc j) (+ suc m) p)
  sextAs-ok m p o n = sextSel m p o n _ refl

  sarAs-ok : ∀ m {v} p (o : Ok (suc m) v p) k → k < suc m → k < 2 ^ j →
             Ok (suc m) (mod2 (suc m) (shiftRℤ (signed (suc m) v) k))
                (MkP (EBin CShr (pe (PE.asSigned (+ suc j) (+ suc m) p)) (ELit (+ k) INT)) (promote (+ suc j) (tS m)) true (tbits (promote (+ suc j) (tS m))))
  sarAs-ok m p o k km kj = sarSel m p o k km kj _ refl

  -- ---------------------------------------------------------------------------
  -- Division of two exact operands, in their common type (divP)

  module DivC {n va vb} (qa qb : P) (xa : Exact n va qa) (xb : Exact n (suc vb) qb) where
    oa : Ok n va qa
    oa = proj₁ xa
    ob : Ok n (suc vb) qb
    ob = proj₁ xb
    Ta Tb U : CTy
    Ta = CS.tyOf (pe qa)
    Tb = CS.tyOf (pe qb)
    U = common Ta Tb
    shU : Shape U
    shU = subst Shape (sym (cong₂ common (Ok.okTy oa) (Ok.okTy ob))) (common-sh (pt qa) (pt qb) (Ok.okSh oa) (Ok.okSh ob))
    tEq : commonTy (pt qa) (pt qb) ≡ U
    tEq = trans (cty2 (pt qa) (pt qb) (Ok.okSh oa) (Ok.okSh ob)) (sym (cong₂ common (Ok.okTy oa) (Ok.okTy ob)))
    -- (each operand's number: its value, which fits the common type)
    fA : fits (pt qa) (+ va) ≡ true
    fA = subst (λ z → fits (pt qa) z ≡ true) (proj₂ xa) (fitsSh (pt qa) (Ok.okSh oa) (Ok.okX oa) (Ok.okXlt oa))
    fB : fits (pt qb) (+ suc vb) ≡ true
    fB = subst (λ z → fits (pt qb) z ≡ true) (proj₂ xb) (fitsSh (pt qb) (Ok.okSh ob) (Ok.okX ob) (Ok.okXlt ob))
    fUA : fits U (+ va) ≡ true
    fUA = subst (λ V → fits V (+ va) ≡ true) (sym (cong₂ common (Ok.okTy oa) (Ok.okTy ob))) (fitsL-sh (pt qa) (pt qb) (Ok.okSh oa) (Ok.okSh ob) va fA)
    fUB : fits U (+ suc vb) ≡ true
    fUB = subst (λ V → fits V (+ suc vb) ≡ true) (sym (cong₂ common (Ok.okTy oa) (Ok.okTy ob))) (fitsR-sh (pt qa) (pt qb) (Ok.okSh oa) (Ok.okSh ob) (suc vb) fB)
    nA : num U (cast U Ta (Ok.okX oa)) ≡ + va
    nA = trans (cong (λ z → num U (conv U z)) (trans (cong (λ V → num V (Ok.okX oa)) (Ok.okTy oa)) (proj₂ xa))) (num-conv-sh U shU (+ va) fUA)
    nB : num U (cast U Tb (Ok.okX ob)) ≡ + suc vb
    nB = trans (cong (λ z → num U (conv U z)) (trans (cong (λ V → num V (Ok.okX ob)) (Ok.okTy ob)) (proj₂ xb))) (num-conv-sh U shU (+ suc vb) fUB)
    -- (both operands, in the common type)
    evC : ∀ cop → CS.evalBin cop (pe qa) (pe qb) ≡ CS.both cop (pe qa) (pe qb) → CS.eval (EBin cop (pe qa) (pe qb)) ≡ CS.arith cop U (+ va) (+ suc vb)
    evC cop eb =
      trans eb (trans (cong₂ (λ ma mb → ma >>= λ x1 → mb >>= λ y1 → CS.arith cop U (num U (cast U Ta x1)) (num U (cast U Tb y1))) (Ok.okEv oa) (Ok.okEv ob))
                      (cong₂ (CS.arith cop U) nA nB))
    -- (a quotient or remainder q ≤ va: below 2^n, its own pattern)
    qlF : ∀ q → q ≤ va → q < 2 ^ n
    qlF q le = ℕP.≤-<-trans le (ok-< oa)
    nqF : ∀ q → q ≤ va → num U (conv U (+ q)) ≡ + q
    nqF q le = num-conv-sh U shU (+ q) (fitsLe U shU va q le fUA)
    okQ : ∀ cop q → CS.tyBin cop Ta Tb ≡ U → q ≤ va → CS.eval (EBin cop (pe qa) (pe qb)) ≡ just (conv U (+ q)) →
          Ok n q (MkP (EBin cop (pe qa) (pe qb)) (commonTy (pt qa) (pt qb)) false (+ n))
    okQ cop q ty le ev =
      ok (trans ty (sym tEq)) (conv U (+ q)) ev
         (trans (cong (λ V → mod2 n (num V (conv U (+ q)))) tEq) (trans (cong (mod2 n) (nqF q le)) (mod2-id n (qlF q le))))
         (trans (cong (λ V → fits (Ty false (+ n)) (num V (conv U (+ q)))) tEq) (trans (cong (fits (Ty false (+ n))) (nqF q le)) (ufitsB n q (qlF q le))))
         (subst Shape (sym tEq) shU) (n , refl)
         (subst (λ V → conv U (+ q) < 2 ^ ℤ.∣ tbits V ∣) (sym tEq) (mod2-< ℤ.∣ tbits U ∣ (+ q)))

    -- /: the quotient, va / (vb + 1)
    qd : ℕ
    qd = va / suc vb
    qdLe : qd ≤ va
    qdLe = m/n≤m va (suc vb)
    resDiv : Ok n qd (MkP (EBin CDiv (pe qa) (pe qb)) (commonTy (pt qa) (pt qb)) false (+ n))
    resDiv = okQ CDiv qd refl qdLe
               (trans (evC CDiv refl) (trans (cong (result U) (+◃n≡+n qd)) (resultSh U shU (+ qd) (fitsLe U shU va qd qdLe fUA))))
    -- %: the remainder (C checks the quotient fits)
    qm : ℕ
    qm = va % suc vb
    resMod : Ok n qm (MkP (EBin CMod (pe qa) (pe qb)) (commonTy (pt qa) (pt qb)) false (+ n))
    resMod = okQ CMod qm refl (m%n≤m va (suc vb))
               (trans (evC CMod refl)
               (trans (cong (λ z → if fits U z then just (conv U (Sign.+ ◃ qm)) else nothing) (+◃n≡+n qd))
               (trans (cong (λ t → if t then just (conv U (Sign.+ ◃ qm)) else nothing) (fitsLe U shU va qd qdLe fUA))
                      (cong (λ z → just (conv U z)) (+◃n≡+n qm)))))

  -- ---------------------------------------------------------------------------
  -- Signed comparisons (sRelL): both operands kept where both read as signed
  -- numbers of n bits and fit their common type, else both cast

  j1 : 1 ≤ j
  j1 = ℕP.≤-trans (ℕ.s≤s ℕ.z≤n) j6

  -- (the test, for either operand)
  TestR : ℕ → P → P → Bool
  TestR m a b = PE.sNum a (+ suc m) HP.&& (PE.sNum b (+ suc m) HP.&& ((HP.not (pneg a) HP.&& HP.not (pneg b)) HP.|| sgn (commonTy (pt a) (pt b))))

  testSym : ∀ m a b → Shape (pt a) → Shape (pt b) → TestR m a b ≡ TestR m b a
  testSym m a b sa sb =
    trans (cong (λ r → PE.sNum a (+ suc m) HP.&& (PE.sNum b (+ suc m) HP.&& r))
                (cong₂ HP._||_ (andC (HP.not (pneg a)) (HP.not (pneg b))) (sgnSymT (pt a) (pt b) sa sb)))
          (swap3 (PE.sNum a (+ suc m)) (PE.sNum b (+ suc m)) _)

  -- (a kept operand's number fits the common type)
  module Kept {m va vb} (a b : P) (oa : Ok (suc m) va a) (ob : Ok (suc m) vb b) (t : TestR m a b ≡ true) where
    A B : CTy
    A = pt a
    B = pt b
    shA = Ok.okSh oa
    shB = Ok.okSh ob
    rT : ((HP.not (pneg a) HP.&& HP.not (pneg b)) HP.|| sgn (commonTy A B)) ≡ true
    rT = handR (PE.sNum b (+ suc m)) _ (handR (PE.sNum a (+ suc m)) _ t)
    xT : Bool
    xT = HP.not (pneg a) HP.&& HP.not (pneg b)
    fitASel : (xT ≡ true) ⊎ (sgn (commonTy A B) ≡ true) → fits (common A B) (num A (Ok.okX oa)) ≡ true
    fitASel (inj₁ h) =
      subst (λ z → fits (common A B) z ≡ true) (sym (exNumF a oa (notF (pneg a) (hand-l (HP.not (pneg a)) _ h))))
            (fitsL-sh A B shA shB _ (subst (λ z → fits A z ≡ true) (exNumF a oa (notF (pneg a) (hand-l (HP.not (pneg a)) _ h)))
                                           (fitsSh A shA (Ok.okX oa) (Ok.okXlt oa))))
    fitASel (inj₂ h) = fitsSgnC A B shA shB _ (fitsSh A shA (Ok.okX oa) (Ok.okXlt oa)) (trans (cong sgn (sym (cty2 A B shA shB))) h)
    fitBSel : (xT ≡ true) ⊎ (sgn (commonTy A B) ≡ true) → fits (common A B) (num B (Ok.okX ob)) ≡ true
    fitBSel (inj₁ h) =
      subst (λ z → fits (common A B) z ≡ true) (sym (exNumF b ob (notF (pneg b) (handR (HP.not (pneg a)) _ h))))
            (fitsR-sh A B shA shB _ (subst (λ z → fits B z ≡ true) (exNumF b ob (notF (pneg b) (handR (HP.not (pneg a)) _ h)))
                                           (fitsSh B shB (Ok.okX ob) (Ok.okXlt ob))))
    fitBSel (inj₂ h) = fitsSgnCR A B shA shB _ (fitsSh B shB (Ok.okX ob) (Ok.okXlt ob)) (trans (cong sgn (sym (cty2 A B shA shB))) h)
    sm : (xT ≡ true) ⊎ (sgn (commonTy A B) ≡ true)
    sm = orT xT (sgn (commonTy A B)) rT xT refl
    sA : leI (PE.swP a) (+ suc m) ≡ true
    sA = hand-l (PE.sNum a (+ suc m)) _ t
    sB : leI (PE.swP b) (+ suc m) ≡ true
    sB = hand-l (PE.sNum b (+ suc m)) _ (handR (PE.sNum a (+ suc m)) _ t)
    cA : num (common A B) (conv (common A B) (num A (Ok.okX oa))) ≡ signed (suc m) va
    cA = trans (num-conv-sh (common A B) (common-sh A B shA shB) _ (fitASel sm)) (numSigned m a oa sA)
    cB : num (common A B) (conv (common A B) (num B (Ok.okX ob))) ≡ signed (suc m) vb
    cB = trans (num-conv-sh (common A B) (common-sh A B shA shB) _ (fitBSel sm)) (numSigned m b ob sB)
    relK : ∀ (cop : COp) (rel : ℤ → ℤ → Bool) →
           (∀ C x y → CS.arith cop C x y ≡ just (CS.truth (rel x y))) →
           (∀ X Y → CS.evalBin cop X Y ≡ CS.both cop X Y) →
           (∀ X Y → CS.tyBin cop X Y ≡ INT) →
           Ok 1 (bool (rel (signed (suc m) va) (signed (suc m) vb))) (MkP (EBin cop (pe a) (pe b)) INT false (+ 1))
    relK cop rel arC eb tb =
      cmp-ok j1 cop rel arC eb tb a b (Ok.okX oa) (Ok.okX ob) (Ok.okEv oa) (Ok.okEv ob) _ _
        (subst₂ (λ U V → num (common U V) (cast (common U V) U (Ok.okX oa)) ≡ signed (suc m) va) (sym (Ok.okTy oa)) (sym (Ok.okTy ob)) cA)
        (subst₂ (λ U V → num (common U V) (cast (common U V) V (Ok.okX ob)) ≡ signed (suc m) vb) (sym (Ok.okTy oa)) (sym (Ok.okTy ob)) cB)

  -- (by the test: both kept, or both cast)
  relSel : ∀ (cop : COp) (rel : ℤ → ℤ → Bool) →
           (∀ C x y → CS.arith cop C x y ≡ just (CS.truth (rel x y))) →
           (∀ X Y → CS.evalBin cop X Y ≡ CS.both cop X Y) →
           (∀ X Y → CS.tyBin cop X Y ≡ INT) →
           ∀ m va vb a b (oa : Ok (suc m) va a) (ob : Ok (suc m) vb b) → ∀ c → TestR m a b ≡ c → ∀ c' → TestR m b a ≡ c' →
           Ok 1 (bool (rel (signed (suc m) va) (signed (suc m) vb)))
              (PE.truthP (+ suc j) (EBin cop (pe (HP.if c then a else PE.signedP (+ suc j) (+ suc m) a)) (pe (HP.if c' then b else PE.signedP (+ suc j) (+ suc m) b))))
  relSel cop rel arC eb tb m va vb a b oa ob true  e true  e' = Kept.relK a b oa ob e cop rel arC eb tb
  relSel cop rel arC eb tb m va vb a b oa ob false e false e' = relS-ok j1 cop rel arC eb tb m va vb a b oa ob
  relSel cop rel arC eb tb m va vb a b oa ob true  e false e' = ⊥-elim (ft (trans (sym e') (trans (sym (testSym m a b (Ok.okSh oa) (Ok.okSh ob))) e)))
  relSel cop rel arC eb tb m va vb a b oa ob false e true  e' = ⊥-elim (ft (trans (sym e) (trans (testSym m a b (Ok.okSh oa) (Ok.okSh ob)) e')))

  relSgn-ok : ∀ (cop : COp) (rel : ℤ → ℤ → Bool) →
              (∀ C x y → CS.arith cop C x y ≡ just (CS.truth (rel x y))) →
              (∀ X Y → CS.evalBin cop X Y ≡ CS.both cop X Y) →
              (∀ X Y → CS.tyBin cop X Y ≡ INT) →
              ∀ m va vb a b (oa : Ok (suc m) va a) (ob : Ok (suc m) vb b) →
              Ok 1 (bool (rel (signed (suc m) va) (signed (suc m) vb)))
                 (PE.truthP (+ suc j) (EBin cop (pe (PE.sRelL (+ suc j) (+ suc m) a b)) (pe (PE.sRelL (+ suc j) (+ suc m) b a))))
  relSgn-ok cop rel arC eb tb m va vb a b oa ob = relSel cop rel arC eb tb m va vb a b oa ob _ refl _ refl

  -- Each operand cast only where it is not a signed number of n bits (sOp)
  keepSel : ∀ m va a → Ok (suc m) va a → ∀ c → PE.sNum a (+ suc m) ≡ c →
            Ok (suc m) va (HP.if c then a else PE.signedP (+ suc j) (+ suc m) a)
  keepSel m va a oa true  e = oa
  keepSel m va a oa false e = castS-ok m va a oa

  keepOk : ∀ m va a → Ok (suc m) va a → Ok (suc m) va (PE.sKeep (+ suc j) (+ suc m) a)
  keepOk m va a oa = keepSel m va a oa (PE.sNum a (+ suc m)) refl

  relSel2 : ∀ (cop : COp) (rel : ℤ → ℤ → Bool) →
            (∀ C x y → CS.arith cop C x y ≡ just (CS.truth (rel x y))) →
            (∀ X Y → CS.evalBin cop X Y ≡ CS.both cop X Y) →
            (∀ X Y → CS.tyBin cop X Y ≡ INT) →
            ∀ m va vb a b (oa : Ok (suc m) va a) (ob : Ok (suc m) vb b) →
            ∀ c → TestR m (PE.sKeep (+ suc j) (+ suc m) a) (PE.sKeep (+ suc j) (+ suc m) b) ≡ c →
            ∀ c' → TestR m (PE.sKeep (+ suc j) (+ suc m) b) (PE.sKeep (+ suc j) (+ suc m) a) ≡ c' →
            Ok 1 (bool (rel (signed (suc m) va) (signed (suc m) vb)))
               (PE.truthP (+ suc j) (EBin cop (pe (HP.if c then PE.sKeep (+ suc j) (+ suc m) a else PE.sRelL (+ suc j) (+ suc m) a b))
                                              (pe (HP.if c' then PE.sKeep (+ suc j) (+ suc m) b else PE.sRelL (+ suc j) (+ suc m) b a))))
  relSel2 cop rel arC eb tb m va vb a b oa ob true  e true  e' =
    Kept.relK (PE.sKeep (+ suc j) (+ suc m) a) (PE.sKeep (+ suc j) (+ suc m) b) (keepOk m va a oa) (keepOk m vb b ob) e cop rel arC eb tb
  relSel2 cop rel arC eb tb m va vb a b oa ob false e false e' = relSgn-ok cop rel arC eb tb m va vb a b oa ob
  relSel2 cop rel arC eb tb m va vb a b oa ob true  e false e' =
    ⊥-elim (ft (trans (sym e') (trans (sym (testSym m (PE.sKeep (+ suc j) (+ suc m) a) (PE.sKeep (+ suc j) (+ suc m) b) (Ok.okSh (keepOk m va a oa)) (Ok.okSh (keepOk m vb b ob)))) e)))
  relSel2 cop rel arC eb tb m va vb a b oa ob false e true  e' =
    ⊥-elim (ft (trans (sym e) (trans (testSym m (PE.sKeep (+ suc j) (+ suc m) a) (PE.sKeep (+ suc j) (+ suc m) b) (Ok.okSh (keepOk m va a oa)) (Ok.okSh (keepOk m vb b ob))) e')))

  relSgn2-ok : ∀ (cop : COp) (rel : ℤ → ℤ → Bool) →
               (∀ C x y → CS.arith cop C x y ≡ just (CS.truth (rel x y))) →
               (∀ X Y → CS.evalBin cop X Y ≡ CS.both cop X Y) →
               (∀ X Y → CS.tyBin cop X Y ≡ INT) →
               ∀ m va vb a b (oa : Ok (suc m) va a) (ob : Ok (suc m) vb b) →
               Ok 1 (bool (rel (signed (suc m) va) (signed (suc m) vb)))
                  (PE.truthP (+ suc j) (EBin cop (pe (PE.sOp (+ suc j) (+ suc m) a b)) (pe (PE.sOp (+ suc j) (+ suc m) b a))))
  relSgn2-ok cop rel arC eb tb m va vb a b oa ob = relSel2 cop rel arC eb tb m va vb a b oa ob _ refl _ refl
