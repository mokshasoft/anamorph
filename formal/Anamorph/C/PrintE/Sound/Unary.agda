-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: Anamorph.C.PrintE is compiled by agda2hs.)
--
-- - and ~ (plan 0.16, section 4, C6b): of a signed operand whose result
-- fits its type, the numbers' result; else of the operand widened to an
-- unsigned type of the demand's bits or more, its low bits.
module Anamorph.C.PrintE.Sound.Unary where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Unit.Base using (tt)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_; _<_; _≤_; _∸_)
open import Data.Maybe.Base using (just; nothing; _>>=_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂) renaming (_×_ to _⊗_)
import Data.Nat.Properties as ℕP
import Data.Integer.Properties as ℤP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂; subst; subst₂; sym)
import Haskell.Prelude as HP

open import Anamorph.C.Syntax using (CTy; Ty; CE; ELit; EVar; ELoad; EGlob; EPVar; EPAt; EUnk; EPIx; EIx; ECast; EBin; EUn; ESel; CNeg; CInv; sgn) renaming (bits to tbits)
open import Anamorph.C.Int using (fits; num; conv; result; prom; CEnv)
open import Anamorph.C.IntLaws using (lt-T; le-T; ∧-l; ∧-r; ft)
open import Anamorph.Prim using (leI; ltI; eqI; addI)
open import Anamorph.Word using (mod2; inv)
open import Anamorph.Word.Laws using (mod2-id; mod2-<; mod2-mod2ℤ)
open import Anamorph.C.PrintE using (P; MkP; pe; pt; pneg; pw; sameTy; u64; castWP; litKeep; litOf; swP; negP; invP)
import Anamorph.C.PrintE as PE
open import Anamorph.C.PrintE.Sound using (Bound; module Meaning)
open import Anamorph.C.PrintE.Sound.Base using (Shape; T-true; F-ge; up; ufitsB; nn-fits; fitsNeg; fitsIn-; num-fits; num-conv-sh; conv-num-sh; neg1; inv1)
open import Anamorph.C.PrintE.Sound.Nat using (module NatM)
open import Anamorph.C.PrintE.Sound.NatCases using (module NC; plus1)
open import Anamorph.C.PrintE.Sound.Widen using (hand-l; handR; notF; module WU)
open import Anamorph.C.PrintE.Sound.Arith using (SB; SB-sgn; sgnSB; SB-mono; SB-abs; abs-SB; bT)

-- ---------------------------------------------------------------------------
-- Widened: an unsigned type of the demand's bits or more

WideU : ℕ → CTy → Set
WideU n U = Σ ℕ (λ m → (U ≡ Ty false (+ suc m)) ⊗ (n ≤ suc m))

-- (widenU's type is the one asked)
wUsel : ∀ w p k (c : Bool) → pt (HP.if c then MkP (ELit k (Ty false w)) (Ty false w) false (pw p) else castWP w p) ≡ Ty false w
wUsel w p k true  = refl
wUsel w p k false = refl

wUty : ∀ w chk p e →
       pt (HP.maybe (castWP w p) (λ k → HP.if litKeep p k HP.&& (leI (pw p) w HP.&& chk) then MkP (ELit k (Ty false w)) (Ty false w) false (pw p) else castWP w p) (litOf e))
       ≡ Ty false w
wUty w chk p (ELit k t)   = wUsel w p k (litKeep p k HP.&& (leI (pw p) w HP.&& chk))
wUty w chk p (EVar _ _)   = refl
wUty w chk p (ELoad _ _)  = refl
wUty w chk p (EGlob _ _)  = refl
wUty w chk p (EPVar _ _)  = refl
wUty w chk p (EPAt _ _ _ _ _)  = refl
wUty w chk p (EUnk _ _)  = refl
wUty w chk p (EPIx _ _ _ _ _)  = refl
wUty w chk p (EIx _ _ _ _ _ _ _)  = refl
wUty w chk p (ECast _ _)  = refl
wUty w chk p (EBin _ _ _) = refl
wUty w chk p (EUn _ _)    = refl
wUty w chk p (ESel _ _ _) = refl

widenU-ty : ∀ w chk p → pt (PE.widenU w chk p) ≡ Ty false w
widenU-ty w chk p = wUty w chk p (pe p)

-- (the same type as uint64_t: it)
sameU64 : ∀ U → Shape U → sameTy U u64 ≡ true → U ≡ Ty false (+ 64)
sameU64 .(Ty false (+ suc m)) (false , m , refl) e = cong (λ q → Ty false (+ q)) (ℕP.≡ᵇ⇒≡ (suc m) 64 (bT _ (hand-l (eqI (+ suc m) (+ 64)) _ e)))
sameU64 .(Ty true (+ suc m))  (true  , m , refl) e = ft (handR (eqI (+ suc m) (+ 64)) false e)

-- widenP: uint64_t.
widenP-sel : ∀ p → Shape (pt p) → ∀ n → n ≤ 64 → ∀ c → sameTy (pt p) u64 ≡ c → WideU n (pt (HP.if c then p else PE.widenU (+ 64) true p))
widenP-sel p sh n le true  e = 63 , sameU64 (pt p) sh e , le
widenP-sel p sh n le false e = 63 , widenU-ty (+ 64) true p , le

widenP-wide : ∀ p → Shape (pt p) → ∀ n → n ≤ 64 → WideU n (pt (PE.widenP p))
widenP-wide p sh n le = widenP-sel p sh n le (sameTy (pt p) u64) refl

-- widenTo: uint64_t past 32 bits; else the operand where it is unsigned of
-- 32 bits or more, else uint32_t.
wkeep : ∀ U → Shape U → ∀ n → n ≤ 32 → (HP.not (sgn U) HP.&& leI (+ 32) (tbits U)) ≡ true → WideU n U
wkeep .(Ty false (+ suc m)) (false , m , refl) n le e = m , refl , ℕP.≤-trans le (le-T 32 (suc m) e)
wkeep .(Ty true (+ suc m))  (true  , m , refl) n le ()

widenTo-sel2 : ∀ p → Shape (pt p) → ∀ n → n ≤ 32 → ∀ c → (HP.not (sgn (pt p)) HP.&& leI (+ 32) (tbits (pt p))) ≡ c →
               WideU n (pt (HP.if c then p else PE.widenU (+ 32) (eqI (tbits (pt p)) (+ 32)) p))
widenTo-sel2 p sh n le true  e = wkeep (pt p) sh n le e
widenTo-sel2 p sh n le false e = 31 , widenU-ty (+ 32) (eqI (tbits (pt p)) (+ 32)) p , le

widenTo-sel : ∀ p → Shape (pt p) → ∀ n → n ≤ 64 → ∀ c → (32 ℕ.<ᵇ n) ≡ c →
              WideU n (pt (HP.if c then PE.widenP p
                           else (HP.if HP.not (sgn (pt p)) HP.&& leI (+ 32) (tbits (pt p)) then p
                                 else PE.widenU (+ 32) (eqI (tbits (pt p)) (+ 32)) p)))
widenTo-sel p sh n le true  e = widenP-wide p sh n le
widenTo-sel p sh n le false e = widenTo-sel2 p sh n (F-ge 32 n e) (HP.not (sgn (pt p)) HP.&& leI (+ 32) (tbits (pt p))) refl

widenTo-wide : ∀ p → Shape (pt p) → ∀ n → n ≤ 64 → WideU n (pt (PE.widenTo (+ n) p))
widenTo-wide p sh n le = widenTo-sel p sh n le (32 ℕ.<ᵇ n) refl

-- ---------------------------------------------------------------------------
-- Half ranges of - and ~

negSB : ∀ k z → SB k z → SB (suc k) (ℤ.- z)
negSB k z s = abs-SB (suc k) (ℤ.- z)
                (subst (ℕ._< 2 ^ suc k) (sym (ℤP.∣-i∣≡∣i∣ z))
                   (ℕP.≤-<-trans (SB-abs k z s) (ℕP.^-monoʳ-< 2 (ℕ.s≤s (ℕ.s≤s ℕ.z≤n)) (ℕP.n<1+n k))))

negInc : ∀ x → ℤ.- (+ x) ℤ.- + 1 ≡ -[1+ x ]
negInc zero    = refl
negInc (suc y) = cong (λ q → -[1+ suc q ]) (ℕP.+-identityʳ y)

invSB : ∀ k z → SB k z → SB k (ℤ.- z ℤ.- + 1)
invSB k (+ x) (l , ℤ.+<+ h) = subst (SB k) (sym (negInc x)) (sgnSB (suc k) -[1+ x ] (fitsNeg k x h))
invSB k -[1+ x ] s = sgnSB (suc k) (+ x) (nn-fits true k x (fitsIn- k x (SB-sgn (suc k) -[1+ x ] s)))

-- ---------------------------------------------------------------------------
-- The printed operators

module UM (j : ℕ) (ρ : CEnv) where
  open Meaning j ρ
  open NatM j ρ
  open NC j ρ using (ixOf; sbOf; swOf)

  -- In an unsigned type of suc m ≥ n bits: -x and ~x wrap around there.
  module UnU {n v} (p : P) (o : Ok n v p) (m : ℕ) (eq : pt p ≡ Ty false (+ suc m)) (le : n ≤ suc m) where
    T : CTy
    T = Ty false (+ suc m)
    tyE : CS.tyOf (pe p) ≡ T
    tyE = trans (Ok.okTy o) eq
    lowX : mod2 n (+ Ok.okX o) ≡ v
    lowX = subst (λ U → mod2 n (num U (Ok.okX o)) ≡ v) eq (Ok.okLow o)

    -- (an operator op of the pattern, the result as a pattern of suc m bits)
    okOp : ∀ (op : ℤ → ℤ) → (∀ n a → mod2 n (op (+ mod2 n a)) ≡ mod2 n (op a)) → ∀ (e : CE) →
           CS.tyOf e ≡ T → CS.eval e ≡ just (mod2 (suc m) (op (+ Ok.okX o))) →
           Ok n (mod2 n (op (+ v))) (MkP e (pt p) false (tbits (pt p)))
    okOp op L e ty ev =
      subst (λ U → Ok n (mod2 n (op (+ v))) (MkP e U false (tbits U))) (sym eq)
        (ok ty (mod2 (suc m) (op (+ Ok.okX o))) ev
            (trans (mod2-mod2ℤ le (op (+ Ok.okX o)))
                   (trans (sym (L n (+ Ok.okX o))) (cong (λ u → mod2 n (op (+ u))) lowX)))
            (ufitsB (suc m) _ (mod2-< (suc m) (op (+ Ok.okX o))))
            (false , m , refl) (suc m , refl) (mod2-< (suc m) (op (+ Ok.okX o))))

    neg-ok : Ok n (mod2 n (ℤ.- (+ v))) (MkP (EUn CNeg (pe p)) (pt p) false (tbits (pt p)))
    neg-ok = okOp ℤ.-_ neg1 (EUn CNeg (pe p)) tyE
               (trans (cong (λ mx → mx >>= λ x → result (CS.tyOf (pe p)) (ℤ.- num (CS.tyOf (pe p)) x)) (Ok.okEv o))
                      (cong (λ U → result U (ℤ.- num U (Ok.okX o))) tyE))

    inv-ok : Ok n (mod2 n (ℤ.- (+ v) ℤ.- + 1)) (MkP (EUn CInv (pe p)) (pt p) false (tbits (pt p)))
    inv-ok = okOp (λ x → ℤ.- x ℤ.- + 1) inv1 (EUn CInv (pe p)) tyE
               (trans (cong (λ mx → mx >>= λ x → just (inv ℤ.∣ tbits (CS.tyOf (pe p)) ∣ x)) (Ok.okEv o))
                      (cong (λ U → just (inv ℤ.∣ tbits U ∣ (Ok.okX o))) tyE))

  -- (a signed operand: its type and number)
  module SgnA {n v} (a : P) (oa : Ok n v a) (sg : sgn (pt a) ≡ true) where
    s m : _
    s = proj₁ (Ok.okSh oa)
    m = proj₁ (proj₂ (Ok.okSh oa))
    eqS : pt a ≡ Ty s (+ suc m)
    eqS = proj₂ (proj₂ (Ok.okSh oa))
    T : CTy
    T = Ty true (+ suc m)
    eqT : pt a ≡ T
    eqT = trans eqS (cong (λ b → Ty b (+ suc m)) (trans (cong sgn (sym eqS)) sg))
    tyE : CS.tyOf (pe a) ≡ T
    tyE = trans (Ok.okTy oa) eqT
    zT : ℤ
    zT = num T (Ok.okX oa)
    lowT : mod2 n zT ≡ v
    lowT = subst (λ U → mod2 n (num U (Ok.okX oa)) ≡ v) eqT (Ok.okLow oa)
    ia : ℕ
    ia = ixOf a oa
    sb : SB ia zT
    sb = subst (SB ia) (cong (λ U → num U (Ok.okX oa)) tyE) (sbOf a oa)
    xlt : Ok.okX oa < 2 ^ suc m
    xlt = subst (λ U → Ok.okX oa < 2 ^ ℤ.∣ tbits U ∣) eqT (Ok.okXlt oa)
    -- (its number in the type's half range)
    own : SB m zT
    own = sgnSB (suc m) zT (num-fits true m (Ok.okX oa) xlt)

  -- -x of a signed x whose result fits: the number's negation.
  module NegS {n v} (a : P) (oa : Ok n v a) (t : (sgn (pt a) HP.&& ltI (swP a) (tbits (pt a))) ≡ true) where
    open SgnA a oa (hand-l (sgn (pt a)) _ t)
    lt : suc ia < suc m
    lt = lt-T (suc ia) (suc m) (subst₂ (λ q U → ltI q (tbits U) ≡ true) (swOf a oa) eqT (handR (sgn (pt a)) _ t))
    nb : SB (suc ia) (ℤ.- zT)
    nb = negSB ia zT sb
    fN : fits T (ℤ.- zT) ≡ true
    fN = SB-sgn (suc m) (ℤ.- zT) (SB-mono (ℕP.≤-pred lt) nb)
    numR : num T (conv T (ℤ.- zT)) ≡ ℤ.- zT
    numR = num-conv-sh T (true , m , refl) (ℤ.- zT) fN
    res : Ok n (mod2 n (ℤ.- (+ v))) (MkP (EUn CNeg (pe a)) (pt a) true (addI (swP a) (+ 1)))
    res = subst₂ (λ U q → Ok n (mod2 n (ℤ.- (+ v))) (MkP (EUn CNeg (pe a)) U true q)) (sym eqT)
                 (sym (trans (cong (λ q → addI q (+ 1)) (swOf a oa)) (plus1 (suc ia))))
            (ok tyE (conv T (ℤ.- zT))
                (trans (cong (λ mx → mx >>= λ x → result (CS.tyOf (pe a)) (ℤ.- num (CS.tyOf (pe a)) x)) (Ok.okEv oa))
                (trans (cong (λ U → result U (ℤ.- num U (Ok.okX oa))) tyE)
                       (cong (λ f → if f then just (conv T (ℤ.- zT)) else nothing) fN)))
                (trans (cong (mod2 n) numR) (trans (sym (neg1 n zT)) (cong (λ u → mod2 n (ℤ.- (+ u))) lowT)))
                (subst (Bound true (+ suc (suc ia))) (sym numR) (SB-sgn (suc (suc ia)) (ℤ.- zT) nb))
                (true , m , refl) (suc (suc ia) , refl) (mod2-< (suc m) (ℤ.- zT)))

  -- ~x of a signed x: -x - 1, in x's half range.
  module InvS {n v} (a : P) (oa : Ok n v a) (sg : sgn (pt a) ≡ true) where
    open SgnA a oa sg
    op : ℤ → ℤ
    op x = ℤ.- x ℤ.- + 1
    fI : fits T (op zT) ≡ true
    fI = SB-sgn (suc m) (op zT) (invSB m zT own)
    xE : Ok.okX oa ≡ mod2 (suc m) zT
    xE = sym (conv-num-sh T (true , m , refl) (Ok.okX oa) xlt)
    numR : num T (inv (suc m) (Ok.okX oa)) ≡ op zT
    numR = trans (cong (num T) (trans (cong (λ x → mod2 (suc m) (op (+ x))) xE) (inv1 (suc m) zT)))
                 (num-conv-sh T (true , m , refl) (op zT) fI)
    res : Ok n (mod2 n (op (+ v))) (MkP (EUn CInv (pe a)) (pt a) true (swP a))
    res = subst₂ (λ U q → Ok n (mod2 n (op (+ v))) (MkP (EUn CInv (pe a)) U true q)) (sym eqT) (sym (swOf a oa))
            (ok tyE (inv (suc m) (Ok.okX oa))
                (trans (cong (λ mx → mx >>= λ x → just (inv ℤ.∣ tbits (CS.tyOf (pe a)) ∣ x)) (Ok.okEv oa))
                       (cong (λ U → just (inv ℤ.∣ tbits U ∣ (Ok.okX oa))) tyE))
                (trans (cong (mod2 n) numR) (trans (sym (inv1 n zT)) (cong (λ u → mod2 n (op (+ u))) lowT)))
                (subst (Bound true (+ suc ia)) (sym numR) (SB-sgn (suc ia) (op zT) (invSB ia zT sb)))
                (true , m , refl) (suc ia , refl) (mod2-< (suc m) (op (+ Ok.okX oa))))

  module NP (pT32 : prom (suc j) (Ty false (+ 32)) ≡ Ty false (+ 32)) (pT64 : prom (suc j) (Ty false (+ 64)) ≡ Ty false (+ 64)) where
    open WU j ρ using (module Wd)
    open Wd pT32 pT64 using (widenTo-ok)

    -- (widened: unsigned, of n bits or more)
    wd : ∀ {n v} a (oa : Ok n v a) → n ≤ 64 → WideU n (pt (PE.widenTo (+ n) a))
    wd {n} a oa le = widenTo-wide a (Ok.okSh oa) n le

    negSel : ∀ {n v} a (oa : Ok n v a) → n ≤ 64 → ∀ c → (sgn (pt a) HP.&& ltI (swP a) (tbits (pt a))) ≡ c →
             Ok n (mod2 n (ℤ.- (+ v)))
               (HP.if c then MkP (EUn CNeg (pe a)) (pt a) true (addI (swP a) (+ 1))
                else MkP (EUn CNeg (pe (PE.widenTo (+ n) a))) (pt (PE.widenTo (+ n) a)) false (tbits (pt (PE.widenTo (+ n) a))))
    negSel a oa le true  e = NegS.res a oa e
    negSel {n} a oa le false e =
      UnU.neg-ok (PE.widenTo (+ n) a) (widenTo-ok a oa le) (proj₁ (wd a oa le)) (proj₁ (proj₂ (wd a oa le))) (proj₂ (proj₂ (wd a oa le)))

    negP-ok : ∀ {n v} a (oa : Ok n v a) → n ≤ 64 → Ok n (mod2 n (ℤ.- (+ v))) (negP (+ n) a)
    negP-ok a oa le = negSel a oa le (sgn (pt a) HP.&& ltI (swP a) (tbits (pt a))) refl

    invSel : ∀ {n v} a (oa : Ok n v a) → n ≤ 64 → ∀ c → sgn (pt a) ≡ c →
             Ok n (mod2 n (ℤ.- (+ v) ℤ.- + 1))
               (HP.if c then MkP (EUn CInv (pe a)) (pt a) true (swP a)
                else MkP (EUn CInv (pe (PE.widenTo (+ n) a))) (pt (PE.widenTo (+ n) a)) false (tbits (pt (PE.widenTo (+ n) a))))
    invSel a oa le true  e = InvS.res a oa e
    invSel {n} a oa le false e =
      UnU.inv-ok (PE.widenTo (+ n) a) (widenTo-ok a oa le) (proj₁ (wd a oa le)) (proj₁ (proj₂ (wd a oa le))) (proj₂ (proj₂ (wd a oa le)))

    invP-ok : ∀ {n v} a (oa : Ok n v a) → n ≤ 64 → Ok n (mod2 n (ℤ.- (+ v) ℤ.- + 1)) (invP (+ n) a)
    invP-ok a oa le = invSel a oa le (sgn (pt a)) refl
