-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: Anamorph.C.PrintE is compiled by agda2hs.)
--
-- Widening (plan 0.16, section 4, C6b, Print.hs's choices in PrintE): a
-- printed value converted to an unsigned type of the wanted bits or more
-- keeps those bits; where its number is not negative and fits, the
-- number itself; a tighter bound where the number has one.
module Anamorph.C.PrintE.Sound.Widen where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
open import Data.Nat.Base as ℕ using (ℕ; suc; _^_; _<_)
open import Data.Maybe.Base using (Maybe; just; _>>=_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂) renaming (_×_ to _⊗_)
open import Data.Nat.Properties using (<⇒<ᵇ; ≤-trans; m<n⇒0<n∸m; n≤1+n)
open import Data.Integer.Properties using (m-n≡m⊖n; ⊖-<)
open import Data.Bool.Base using (if_then_else_)
open import Data.Nat.Base using (_∸_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂; subst; subst₂; sym)

open import Anamorph.C.Syntax using (CTy; Ty; CE; ECast; ELit; EVar; ELoad; EGlob; EPVar; EPAt; EUnk; EPIx; EIx; EBin; EUn; ESel; sgn) renaming (bits to tbits)
open import Anamorph.C.Int using (fits; num; conv; cast; prom; CEnv; module Sem)
open import Anamorph.Word using (mod2)
open import Anamorph.Word.Laws using (mod2-<; mod2-id; mod2-mod2ℤ)
open import Anamorph.C.IntLaws using (lt-T; le-T; ∧-r; ∧-l)
open import Anamorph.C.PrintE using (P; MkP; pe; pt; pneg; pw; castWP; litKeep; litOf)
open import Anamorph.Prim using (minI; leI; ltI; pow2; eqI)
import Haskell.Prelude as HP
import Anamorph.C.PrintE as PE
open import Anamorph.C.PrintE.Sound using (Bound; module Meaning)
open import Anamorph.C.PrintE.Sound.Base using (Shape; T-true; up; ufitsB; F-ge)

module WidenM (j : ℕ) (ρ : CEnv) where
  open Meaning j ρ

  -- (an operand's number, before the conversion)
  zOf : ∀ p {n v} → Ok n v p → ℤ
  zOf p o = num (CS.tyOf (pe p)) (Ok.okX o)

  zLow : ∀ p {n v} (o : Ok n v p) → mod2 n (zOf p o) ≡ v
  zLow p {n} o = trans (cong (λ U → mod2 n (num U (Ok.okX o))) (Ok.okTy o)) (Ok.okLow o)

  -- Converted to the unsigned type of suc w bits (its own promotion), n
  -- of them wanted: those bits, the number below 2^(suc w).
  module CastW (w : ℕ) (pT : prom (suc j) (Ty false (+ suc w)) ≡ Ty false (+ suc w)) {n v} (p : P) (o : Ok n v p) where
    TW : CTy
    TW = Ty false (+ suc w)

    -- (what C computes, and its pattern)
    X0 : ℕ
    X0 = cast (prom (suc j) TW) TW (cast TW (CS.tyOf (pe p)) (Ok.okX o))

    x-eq : X0 ≡ mod2 (suc w) (zOf p o)
    x-eq = trans (cong (λ U → cast U TW (cast TW (CS.tyOf (pe p)) (Ok.okX o))) pT)
                 (mod2-id (suc w) (mod2-< (suc w) (zOf p o)))

    ev : CS.eval (ECast TW (pe p)) ≡ just X0
    ev = cong (λ q → q >>= λ x → just (cast (prom (suc j) TW) TW (cast TW (CS.tyOf (pe p)) x))) (Ok.okEv o)

    -- (any bound the number has)
    castB : n ℕ.≤ suc w → ∀ b → Bound false (+ b) (+ X0) →
            Ok n v (MkP (ECast TW (pe p)) TW false (+ b))
    castB le b bd =
      ok pT X0 ev
         (trans (cong (λ x → mod2 n (+ x)) x-eq) (trans (mod2-mod2ℤ le (zOf p o)) (zLow p o)))
         bd (false , w , refl) (b , refl)
         (subst (_< 2 ^ suc w) (sym x-eq) (mod2-< (suc w) (zOf p o)))

    -- With the bound of the type's bits.
    cast-ok : n ℕ.≤ suc w → Ok n v (MkP (ECast TW (pe p)) TW false (+ suc w))
    cast-ok le = castB le (suc w) (T-true (X0 ℕ.<ᵇ 2 ^ suc w) (<⇒<ᵇ (subst (_< 2 ^ suc w) (sym x-eq) (mod2-< (suc w) (zOf p o)))))

    -- Where p's number is not negative, below 2^b, b at most suc w: the
    -- number itself, with that bound.
    -- (the bound p has, as the one asked)
    bndAs : ∀ b → pneg p ≡ false → pw p ≡ + b → Bound false (+ b) (zOf p o)
    bndAs b e1 e2 = subst (λ U → Bound false (+ b) (num U (Ok.okX o))) (sym (Ok.okTy o))
                      (subst (λ c → Bound c (+ b) (num (pt p) (Ok.okX o))) e1
                             (subst (λ q → Bound (pneg p) q (num (pt p) (Ok.okX o))) e2 (Ok.okBnd o)))

    -- (a number not negative below 2^b, b at most suc w: the pattern is it)
    keepB : ∀ b → b ℕ.≤ suc w → ∀ z → z ≡ zOf p o → Bound false (+ b) z → Bound false (+ b) (+ X0)
    keepB b lb (+ k) e h = subst (λ x → Bound false (+ b) (+ x)) (sym (trans x-eq (trans (cong (mod2 (suc w)) (sym e)) (mod2-id (suc w) (up (lt-T k (2 ^ b) (∧-r h)) lb))))) h
    keepB b lb -[1+ k ] e ()

    -- Where p's number is not negative, below 2^b, b at most suc w: the
    -- number itself, with that bound.
    cast-keep : n ℕ.≤ suc w → ∀ b → pneg p ≡ false → pw p ≡ + b → b ℕ.≤ suc w →
                Ok n v (MkP (ECast TW (pe p)) TW false (+ b))
    cast-keep le b e eb lb = castB le b (keepB b lb (zOf p o) refl (bndAs b e eb))

-- (a number of a type that is not negative is the pattern itself)
neg-pos : ∀ d → 0 < d → ∀ {A : Set} → (+ 0 ℤ.≤ᵇ ℤ.- (+ d)) ≡ true → A
neg-pos (suc d) _ ()

numPosSel : ∀ m x → x < 2 ^ suc m → ∀ b → (x ℕ.<ᵇ 2 ^ m) ≡ b → ∀ c →
            fits (Ty false c) (if b then + x else + x ℤ.- + (2 ^ suc m)) ≡ true →
            (if b then + x else + x ℤ.- + (2 ^ suc m)) ≡ + x
numPosSel m x h true  e c f = refl
numPosSel m x h false e c f =
  neg-pos (2 ^ suc m ∸ x) (m<n⇒0<n∸m h)
          (subst (λ z → (+ 0 ℤ.≤ᵇ z) ≡ true) (trans (m-n≡m⊖n x (2 ^ suc m)) (⊖-< h)) (∧-l f))

numPos : ∀ s m x → x < 2 ^ suc m → ∀ c → fits (Ty false c) (num (Ty s (+ suc m)) x) ≡ true → num (Ty s (+ suc m)) x ≡ + x
numPos false m x h c f = refl
numPos true  m x h c f = numPosSel m x h (x ℕ.<ᵇ 2 ^ m) refl c f

just-inj : ∀ {A : Set} {a b : A} → just a ≡ just b → a ≡ b
just-inj refl = refl

module LitM (j : ℕ) (ρ : CEnv) where
  open Meaning j ρ

  -- A literal k of type t, not negative and below 2^b (b at most t's
  -- bits): retyped to the unsigned type of suc u bits (b at most those),
  -- the same number.
  module Re {n v} (p : P) (o : Ok n v p) (k : ℕ) (t : CTy) (ep : pe p ≡ ELit (+ k) t) (b : ℕ)
            (en : pneg p ≡ false) (eb : pw p ≡ + b) (kb : k < 2 ^ b) (bt : b ℕ.≤ ℤ.∣ tbits t ∣) where
    tyEq : t ≡ pt p
    tyEq = trans (cong CS.tyOf (sym ep)) (Ok.okTy o)

    shT : Shape t
    shT = subst Shape (sym tyEq) (Ok.okSh o)

    xEq : Ok.okX o ≡ conv t (+ k)
    xEq = sym (just-inj (trans (sym (cong CS.eval ep)) (Ok.okEv o)))

    kT : k < 2 ^ ℤ.∣ tbits t ∣
    kT = up kb bt

    xk : Ok.okX o ≡ k
    xk = trans xEq (mod2-id ℤ.∣ tbits t ∣ kT)

    bnd : Bound false (+ b) (num t k)
    bnd = subst (λ U → Bound false (+ b) (num U k)) (sym tyEq)
            (subst (λ x → Bound false (+ b) (num (pt p) x)) xk
              (subst (λ c → Bound c (+ b) (num (pt p) (Ok.okX o))) en
                (subst (λ q → Bound (pneg p) q (num (pt p) (Ok.okX o))) eb (Ok.okBnd o))))

    numK : ∀ U → Shape U → k < 2 ^ ℤ.∣ tbits U ∣ → Bound false (+ b) (num U k) → num U k ≡ + k
    numK .(Ty s (+ suc m)) (s , m , refl) h bd = numPos s m k h (+ b) bd

    zk : num (pt p) (Ok.okX o) ≡ + k
    zk = trans (cong₂ num (sym tyEq) xk) (numK t shT kT bnd)

    lowK : mod2 n (+ k) ≡ v
    lowK = trans (cong (mod2 n) (sym zk)) (Ok.okLow o)

    re-ok : ∀ u → b ℕ.≤ suc u → Ok n v (MkP (ELit (+ k) (Ty false (+ suc u))) (Ty false (+ suc u)) false (+ b))
    re-ok u bu =
      ok refl (conv (Ty false (+ suc u)) (+ k)) refl
         (trans (cong (λ x → mod2 n (+ x)) (mod2-id (suc u) (up kb bu))) lowK)
         (subst (λ x → fits (Ty false (+ b)) (+ x) ≡ true) (sym (mod2-id (suc u) (up kb bu))) (ufitsB b k kb))
         (false , u , refl) (b , refl) (mod2-< (suc u) (+ k))

-- (the parts of a conjunction that holds)
hand-l : ∀ a b → (a HP.&& b) ≡ true → a ≡ true
hand-l true  b e = refl
hand-l false b ()

handR : ∀ a b → (a HP.&& b) ≡ true → b ≡ true
handR true  b e = e
handR false b ()

notF : ∀ a → HP.not a ≡ true → a ≡ false
notF false e = refl
notF true  ()

-- (0 at most a number: it is not negative)
le0 : ∀ z → leI (+ 0) z ≡ true → Σ ℕ (λ k → z ≡ + k)
le0 (+ k)      e = k , refl
le0 -[1+ k ]   ()

module WU (j : ℕ) (ρ : CEnv) where
  open Meaning j ρ
  open WidenM j ρ
  open LitM j ρ

  -- The conversion, bounded by the number's own bound where it has one.
  minSel : ∀ w (pT : prom (suc j) (Ty false (+ suc w)) ≡ Ty false (+ suc w)) {n v} p (o : Ok n v p) → n ℕ.≤ suc w →
           pneg p ≡ false → ∀ b → pw p ≡ + b → ∀ c → (w ℕ.<ᵇ b) ≡ c →
           Ok n v (MkP (ECast (Ty false (+ suc w)) (pe p)) (Ty false (+ suc w)) false (if c then + suc w else + b))
  minSel w pT p o le en b eb true  ec = CastW.cast-ok w pT p o le
  minSel w pT p o le en b eb false ec = CastW.cast-keep w pT p o le b en eb (≤-trans (F-ge w b ec) (n≤1+n w))

  castWP-sel : ∀ w (pT : prom (suc j) (Ty false (+ suc w)) ≡ Ty false (+ suc w)) {n v} p (o : Ok n v p) → n ℕ.≤ suc w →
               ∀ b → pneg p ≡ b →
               Ok n v (MkP (ECast (Ty false (+ suc w)) (pe p)) (Ty false (+ suc w)) false
                        (HP.if b then + suc w else minI (+ suc w) (pw p)))
  castWP-sel w pT p o le true  e = CastW.cast-ok w pT p o le
  castWP-sel w pT p o le false e =
    subst (λ q → Ok _ _ (MkP (ECast (Ty false (+ suc w)) (pe p)) (Ty false (+ suc w)) false (minI (+ suc w) q)))
          (sym (proj₂ (Ok.okPos o)))
          (minSel w pT p o le e (proj₁ (Ok.okPos o)) (proj₂ (Ok.okPos o)) (w ℕ.<ᵇ proj₁ (Ok.okPos o)) refl)

  castWP-ok : ∀ w (pT : prom (suc j) (Ty false (+ suc w)) ≡ Ty false (+ suc w)) {n v} p (o : Ok n v p) → n ℕ.≤ suc w →
              Ok n v (castWP (+ suc w) p)
  castWP-ok w pT p o le = castWP-sel w pT p o le (pneg p) refl

  -- (a bound within a shaped type's bits)
  leShape : ∀ U → Shape U → ∀ b → leI (+ b) (tbits U) ≡ true → b ℕ.≤ ℤ.∣ tbits U ∣
  leShape .(Ty s (+ suc m)) (s , m , refl) b e = le-T b (suc m) e

  -- A literal, retyped where the printer's tests hold.
  module WL (w : ℕ) (chk : Bool) {n v} (p : P) (o : Ok n v p) (kz : ℤ) (t : CTy) (ep : pe p ≡ ELit kz t)
            (ec : (litKeep p kz HP.&& (leI (pw p) (+ suc w) HP.&& chk)) ≡ true) where
    b : ℕ
    b = proj₁ (Ok.okPos o)
    eb : pw p ≡ + b
    eb = proj₂ (Ok.okPos o)
    lk : litKeep p kz ≡ true
    lk = hand-l (litKeep p kz) (leI (pw p) (+ suc w) HP.&& chk) ec
    en : pneg p ≡ false
    en = notF (pneg p) (hand-l (HP.not (pneg p)) _ lk)
    r1 : (leI (+ 0) kz HP.&& (ltI kz (pow2 (pw p)) HP.&& leI (pw p) (tbits (pt p)))) ≡ true
    r1 = handR (HP.not (pneg p)) _ lk
    k : ℕ
    k = proj₁ (le0 kz (hand-l (leI (+ 0) kz) _ r1))
    ek : kz ≡ + k
    ek = proj₂ (le0 kz (hand-l (leI (+ 0) kz) _ r1))
    r2 : (ltI kz (pow2 (pw p)) HP.&& leI (pw p) (tbits (pt p))) ≡ true
    r2 = handR (leI (+ 0) kz) _ r1
    kb : k < 2 ^ b
    kb = lt-T k (2 ^ b) (subst₂ (λ z q → ltI z (pow2 q) ≡ true) ek eb (hand-l (ltI kz (pow2 (pw p))) _ r2))
    tyEq : t ≡ pt p
    tyEq = trans (cong CS.tyOf (sym ep)) (Ok.okTy o)
    bt : b ℕ.≤ ℤ.∣ tbits t ∣
    bt = subst (λ U → b ℕ.≤ ℤ.∣ tbits U ∣) (sym tyEq)
           (leShape (pt p) (Ok.okSh o) b (subst (λ q → leI q (tbits (pt p)) ≡ true) eb (handR (ltI kz (pow2 (pw p))) _ r2)))
    bw : b ℕ.≤ suc w
    bw = le-T b (suc w) (subst (λ q → leI q (+ suc w) ≡ true) eb (hand-l (leI (pw p) (+ suc w)) chk (handR (litKeep p kz) _ ec)))
    res : Ok n v (MkP (ELit kz (Ty false (+ suc w))) (Ty false (+ suc w)) false (pw p))
    res = subst (λ q → Ok n v (MkP (ELit kz (Ty false (+ suc w))) (Ty false (+ suc w)) false q)) (sym eb)
            (subst (λ z → Ok n v (MkP (ELit z (Ty false (+ suc w))) (Ty false (+ suc w)) false (+ b))) (sym ek)
              (Re.re-ok p o k t (trans ep (cong (λ z → ELit z t) ek)) b en eb kb bt w bw))

  widenU-lit : ∀ w (pT : prom (suc j) (Ty false (+ suc w)) ≡ Ty false (+ suc w)) chk {n v} p (o : Ok n v p) → n ℕ.≤ suc w →
               ∀ kz t → pe p ≡ ELit kz t → ∀ c → (litKeep p kz HP.&& (leI (pw p) (+ suc w) HP.&& chk)) ≡ c →
               Ok n v (HP.if c then MkP (ELit kz (Ty false (+ suc w))) (Ty false (+ suc w)) false (pw p) else castWP (+ suc w) p)
  widenU-lit w pT chk p o le kz t ep false ec = castWP-ok w pT p o le
  widenU-lit w pT chk p o le kz t ep true  ec = WL.res w chk p o kz t ep ec

  -- (by what p prints: a literal, or not)
  widenU-at : ∀ w (pT : prom (suc j) (Ty false (+ suc w)) ≡ Ty false (+ suc w)) chk {n v} p (o : Ok n v p) → n ℕ.≤ suc w →
              ∀ e → pe p ≡ e →
              Ok n v (HP.maybe (castWP (+ suc w) p)
                        (λ k → HP.if litKeep p k HP.&& (leI (pw p) (+ suc w) HP.&& chk)
                               then MkP (ELit k (Ty false (+ suc w))) (Ty false (+ suc w)) false (pw p) else castWP (+ suc w) p)
                        (litOf e))
  widenU-at w pT chk p o le (ELit kz t)   ep = widenU-lit w pT chk p o le kz t ep _ refl
  widenU-at w pT chk p o le (EVar _ _)    ep = castWP-ok w pT p o le
  widenU-at w pT chk p o le (ELoad _ _)   ep = castWP-ok w pT p o le
  widenU-at w pT chk p o le (EGlob _ _)   ep = castWP-ok w pT p o le
  widenU-at w pT chk p o le (EPVar _ _)   ep = castWP-ok w pT p o le
  widenU-at w pT chk p o le (EPAt _ _ _ _ _)   ep = castWP-ok w pT p o le
  widenU-at w pT chk p o le (EUnk _ _)   ep = castWP-ok w pT p o le
  widenU-at w pT chk p o le (EPIx _ _ _ _ _)   ep = castWP-ok w pT p o le
  widenU-at w pT chk p o le (EIx _ _ _ _ _ _ _)   ep = castWP-ok w pT p o le
  widenU-at w pT chk p o le (ECast _ _)   ep = castWP-ok w pT p o le
  widenU-at w pT chk p o le (EBin _ _ _)  ep = castWP-ok w pT p o le
  widenU-at w pT chk p o le (EUn _ _)     ep = castWP-ok w pT p o le
  widenU-at w pT chk p o le (ESel _ _ _)  ep = castWP-ok w pT p o le

  widenU-ok : ∀ w (pT : prom (suc j) (Ty false (+ suc w)) ≡ Ty false (+ suc w)) chk {n v} p (o : Ok n v p) → n ℕ.≤ suc w →
              Ok n v (PE.widenU (+ suc w) chk p)
  widenU-ok w pT chk p o le = widenU-at w pT chk p o le (pe p) refl

  module Wd (pT32 : prom (suc j) (Ty false (+ 32)) ≡ Ty false (+ 32)) (pT64 : prom (suc j) (Ty false (+ 64)) ≡ Ty false (+ 64)) where
    widenP-sel : ∀ {n v} p (o : Ok n v p) → n ℕ.≤ 64 → ∀ b →
                 Ok n v (HP.if b then p else PE.widenU (+ 64) true p)
    widenP-sel p o le true  = o
    widenP-sel p o le false = widenU-ok 63 pT64 true p o le

    widenP-ok : ∀ {n v} p (o : Ok n v p) → n ℕ.≤ 64 → Ok n v (PE.widenP p)
    widenP-ok p o le = widenP-sel p o le (PE.sameTy (pt p) PE.u64)

    widenTo-sel2 : ∀ {n v} p (o : Ok n v p) → n ℕ.≤ 32 → ∀ b →
                   Ok n v (HP.if b then p else PE.widenU (+ 32) (eqI (tbits (pt p)) (+ 32)) p)
    widenTo-sel2 p o le true  = o
    widenTo-sel2 p o le false = widenU-ok 31 pT32 (eqI (tbits (pt p)) (+ 32)) p o le

    widenTo-sel : ∀ {n v} p (o : Ok n v p) → n ℕ.≤ 64 → ∀ b → (32 ℕ.<ᵇ n) ≡ b →
                  Ok n v (HP.if b then PE.widenP p
                          else (HP.if HP.not (sgn (pt p)) HP.&& leI (+ 32) (tbits (pt p)) then p
                                else PE.widenU (+ 32) (eqI (tbits (pt p)) (+ 32)) p))
    widenTo-sel p o le true  e = widenP-ok p o le
    widenTo-sel {n} p o le false e = widenTo-sel2 p o (F-ge 32 n e) (HP.not (sgn (pt p)) HP.&& leI (+ 32) (tbits (pt p)))

    -- So: for a demand of n bits (at most 64), widened, the same value.
    widenTo-ok : ∀ {n v} p (o : Ok n v p) → n ℕ.≤ 64 → Ok n v (PE.widenTo (+ n) p)
    widenTo-ok {n} p o le = widenTo-sel p o le (32 ℕ.<ᵇ n) refl

  -- A literal the printer can retype (litKeep): its number, not negative,
  -- and that number's low n bits the value.
  module KL {n v} (p : P) (o : Ok n v p) (kz : ℤ) (t : CTy) (ep : pe p ≡ ELit kz t) (lk : litKeep p kz ≡ true) where
    b : ℕ
    b = proj₁ (Ok.okPos o)
    eb : pw p ≡ + b
    eb = proj₂ (Ok.okPos o)
    en : pneg p ≡ false
    en = notF (pneg p) (hand-l (HP.not (pneg p)) _ lk)
    r1 : (leI (+ 0) kz HP.&& (ltI kz (pow2 (pw p)) HP.&& leI (pw p) (tbits (pt p)))) ≡ true
    r1 = handR (HP.not (pneg p)) _ lk
    k : ℕ
    k = proj₁ (le0 kz (hand-l (leI (+ 0) kz) _ r1))
    ek : kz ≡ + k
    ek = proj₂ (le0 kz (hand-l (leI (+ 0) kz) _ r1))
    r2 : (ltI kz (pow2 (pw p)) HP.&& leI (pw p) (tbits (pt p))) ≡ true
    r2 = handR (leI (+ 0) kz) _ r1
    kb : k < 2 ^ b
    kb = lt-T k (2 ^ b) (subst₂ (λ z q → ltI z (pow2 q) ≡ true) ek eb (hand-l (ltI kz (pow2 (pw p))) _ r2))
    tyEq : t ≡ pt p
    tyEq = trans (cong CS.tyOf (sym ep)) (Ok.okTy o)
    bt : b ℕ.≤ ℤ.∣ tbits t ∣
    bt = subst (λ U → b ℕ.≤ ℤ.∣ tbits U ∣) (sym tyEq)
           (leShape (pt p) (Ok.okSh o) b (subst (λ q → leI q (tbits (pt p)) ≡ true) eb (handR (ltI kz (pow2 (pw p))) _ r2)))
    low : mod2 n (+ k) ≡ v
    low = Re.lowK p o k t (trans ep (cong (λ z → ELit z t) ek)) b en eb kb bt
