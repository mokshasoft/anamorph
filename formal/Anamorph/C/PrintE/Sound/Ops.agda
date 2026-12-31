-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: Anamorph.C.PrintE is compiled by agda2hs.)
--
-- The printer's modular operators (plan 0.16, section 4, C6b): +, -, *,
-- &, |, ^ at a demand of n bits, each of Print.hs's forms (the numbers
-- themselves where they fit, the operands in an unsigned type of 32 or 64
-- bits, x - k for x + a large k, ~x for x ^ ones, x for x & ones), the
-- low n bits right.
module Anamorph.C.PrintE.Sound.Ops where

open import Data.Bool.Base using (Bool; true; false; if_then_else_; not; _∧_; _xor_)
import Data.Bool.Properties as BP
open import Data.Empty using (⊥-elim)
import Data.Empty
import Data.Unit
import Data.Bool.Base
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_; _<_; _≤_; _∸_; NonZero)
open import Data.Nat.DivMod using (_%_; n%n≡0)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂) renaming (_×_ to _⊗_)
import Data.Nat.Properties as ℕP
import Data.Integer.Properties as ℤP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂; subst; subst₂; sym)
import Haskell.Prelude as HP
open import Haskell.Prim.Integer using (iNumberInteger)

open import Anamorph.C.Syntax using (CTy; Ty; COp; CAdd; CSub; CMul; CAnd; COr; CXor; EBin; ECast; sgn) renaming (bits to tbits)
open import Anamorph.C.Int using (fits; num; conv; result; common; prom; CEnv)
open import Anamorph.C.IntLaws using (lt-T; le-T; ft)
open import Anamorph.Prim using (leI; modI; pow2)
open import Anamorph.Word using (mod2; andN; orN; xorN; inv)
open import Anamorph.Word.Laws using (mod2-id; mod2-<)
open import Anamorph.Word.Arith using (mod2-+ˡ; mod2-+ʳ; mod2--ˡ; mod2--ʳ; mod2-*ˡ; mod2-*ʳ)
open import Anamorph.Word.Ring using (core; minus-solve)
open import Anamorph.Word.Bits using (bitAt; bit-ext; xorN-bit)
open import Anamorph.Word.BitLaws using (ones-bit; bitAt-below; andN-<ˡ; orN-<; xorN-<)
open import Anamorph.Word.Slice using (and-slice; or-slice; xor-slice; inv-bit)
open import Anamorph.C.PrintE using (P; MkP; pe; pt; pneg; pw; commonTy; natP; modP; wideTy; u64; inW; addP; subP; mulP; andP; orP; arithP; nonnegP; w1P; sgn1P; capT; swP; wAnd; maskNoop; litKeep; litOf; negLit; constP; invP)
open import Anamorph.Prim using (subI; eqI; bitLenI; maxI)
open import Anamorph.C.Syntax using (CE; ELit; EVar; ELoad; EGlob; EPVar; EPAt; EUnk; EPIx; EIx; EUn; ESel)
open import Anamorph.IR.Expr using (W64)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Anamorph.Prim using (addI)
import Anamorph.C.PrintE as PE
open import Anamorph.C.PrintE.Sound using (module Meaning)
open import Anamorph.C.PrintE.Sound.Base using (Shape; commonSame)
open import Anamorph.C.PrintE.Sound.Nat using (module NatM)
open import Anamorph.C.PrintE.Sound.InW using (module InWM)
open import Anamorph.C.PrintE.Sound.NatCases using (module NC)
open import Anamorph.C.PrintE.Sound.BitCases using (module BC; module BS; andB; orB; xorB)
open import Anamorph.C.PrintE.Sound.SignBits using (BitOp)
open import Anamorph.C.PrintE.Sound.Widen using (module WU; hand-l; handR; notF)
open import Anamorph.C.PrintE.Sound.Unary using (module UM)
open import Anamorph.Word using (trunc)
open import Anamorph.Word.Arith using (mod2-mod2)
open import Anamorph.C.PrintE.Sound.Base using (commonSame)
open import Anamorph.Word.Slice using (slice)

-- ---------------------------------------------------------------------------
-- Numbers

-- (Haskell's mod by a positive number, of one not negative: %)
modH : ∀ K M .⦃ _ : NonZero M ⦄ → modI (+ K) (+ M) ≡ + (K % M)
modH K (suc m) = minus-solve (+ K) (+ suc m ℤ.* + (K ℕ./ suc m)) (+ (K % suc m)) (core K (suc m))

modI2 : ∀ K n → modI (+ K) (pow2 (+ n)) ≡ + mod2 n (+ K)
modI2 K n = modH K (2 ^ n) ⦃ ℕP.m^n≢0 2 n ⦄

-- (x ^ ones: ~x)
xorT : ∀ b → (b xor true) ≡ not b
xorT true  = refl
xorT false = refl

xorF : ∀ b → (b xor false) ≡ b
xorF true  = refl
xorF false = refl

xorInvSel : ∀ n x i → x < 2 ^ n → ∀ c → (i ℕ.<ᵇ n) ≡ c →
            (bitAt x i xor c) ≡ (not (bitAt x i) ∧ c)
xorInvSel n x i h true  e = trans (xorT (bitAt x i)) (sym (BP.∧-identityʳ _))
xorInvSel n x i h false e = trans (xorF (bitAt x i)) (trans (bitAt-below n x i h e) (sym (BP.∧-zeroʳ _)))

xorInv : ∀ n x → x < 2 ^ n → xorN x (2 ^ n ∸ 1) ≡ inv n x
xorInv n x h = bit-ext _ _ (λ i →
  trans (xorN-bit x (2 ^ n ∸ 1) i)
  (trans (cong (bitAt x i xor_) (ones-bit n i))
  (trans (xorInvSel n x i h (i ℕ.<ᵇ n) refl) (sym (inv-bit n x i h)))))

-- (a - (b - c) is (a + c) - b)
subSub : ∀ a b c → a ℤ.- (b ℤ.- c) ≡ (a ℤ.+ c) ℤ.- b
subSub a b c =
  trans (cong (λ q → a ℤ.+ q) (trans (ℤP.neg-distrib-+ b (ℤ.- c)) (cong (λ q → ℤ.- b ℤ.+ q) (ℤP.neg-involutive c))))
  (trans (cong (λ q → a ℤ.+ q) (ℤP.+-comm (ℤ.- b) c)) (sym (ℤP.+-assoc a c (ℤ.- b))))

fT : false ≡ true → Data.Empty.⊥
fT ()

tOf : ∀ b → b ≡ true → Data.Bool.Base.T b
tOf true e = Data.Unit.tt

-- (negLit, unfolded: stated once in general, refl at a variable demand
-- runs out of memory)
nlDef : ∀ ib n b → negLit ib n b ≡ constP ib W64 (subI (pow2 n) (modI (HP.maybe (HP.Number.fromNat iNumberInteger 0) HP.id (litOf (pe b))) (pow2 n)))
nlDef ib n b = refl

-- (a multiple of 2^n dropped)
powZ : ∀ n → mod2 n (+ 2 ^ n) ≡ 0
powZ n = n%n≡0 (2 ^ n) ⦃ ℕP.m^n≢0 2 n ⦄

dropPow : ∀ n z → mod2 n (z ℤ.- + 2 ^ n) ≡ mod2 n z
dropPow n z = trans (sym (mod2--ʳ n z (+ 2 ^ n))) (trans (cong (λ q → mod2 n (z ℤ.- + q)) (powZ n)) (cong (mod2 n) (ℤP.+-identityʳ z)))

-- (a difference of naturals, not negative)
subN : ∀ m k → k ≤ m → + m ℤ.- + k ≡ + (m ∸ k)
subN m k le = trans (ℤP.m-n≡m⊖n m k) (ℤP.⊖-≥ le)

-- (all ones in the low n bits: r + 1 a multiple of 2^n)
onesC : ∀ n r → mod2 n (+ suc r) ≡ 0 → (suc r < 2 ^ n) ⊎ (suc r ≡ 2 ^ n) → r ≡ 2 ^ n ∸ 1
onesC n r z (inj₁ h) = ⊥-elim (ℕP.1+n≢0 (trans (sym (mod2-id n h)) z))
onesC n r z (inj₂ e) = cong (_∸ 1) e

onesR : ∀ n r → r < 2 ^ n → mod2 n (+ (r ℕ.+ 1)) ≡ 0 → r ≡ 2 ^ n ∸ 1
onesR n r lt z = onesC n r (subst (λ q → mod2 n (+ q) ≡ 0) (ℕP.+-comm r 1) z) (ℕP.m≤n⇒m<n∨m≡n lt)

-- ---------------------------------------------------------------------------
-- The operators

module OpsM (j : ℕ) (ρ : CEnv)
            (pT32 : prom (suc j) (Ty false (+ 32)) ≡ Ty false (+ 32))
            (pT64 : prom (suc j) (Ty false (+ 64)) ≡ Ty false (+ 64)) where
  open Meaning j ρ
  open NatM j ρ
  open InWM j ρ pT32 pT64
  open NC j ρ

  TS : ℕ → CTy
  TS m = Ty false (+ suc m)

  cS : ∀ m → common (TS m) (TS m) ≡ TS m
  cS m = commonSame (TS m) (false , m , refl)

  -- (the wide type: 32 bits up to 32, else 64)
  wideSel : ∀ n → n ℕ.≤ 64 → ∀ (Q : CTy → Set) → (n ℕ.≤ 32 → Q (TS 31)) → Q (TS 63) → ∀ c → (n ℕ.≤ᵇ 32) ≡ c →
            Q (HP.if c then Ty false (+ 32) else u64)
  wideSel n le Q q32 q64 true  e = q32 (le-T n 32 e)
  wideSel n le Q q32 q64 false e = q64

  -- The fallback of an arithmetic operator: modP.
  module FOp (cop : COp) (op : ℤ → ℤ → ℤ)
             (eb : ∀ X Y → CS.evalBin cop X Y ≡ CS.both cop X Y)
             (ty : ∀ A B → CS.tyBin cop A B ≡ common A B)
             (ar : ∀ U x y → CS.arith cop U x y ≡ result U (op x y))
             (L : ∀ n x y → mod2 n (op (+ mod2 n x) y) ≡ mod2 n (op x y))
             (R : ∀ n x y → mod2 n (op x (+ mod2 n y)) ≡ mod2 n (op x y)) where
    V : ℕ → ℕ → ℕ → ℕ
    V n va vb = mod2 n (op (+ va) (+ vb))

    atM : ∀ n va vb a b (oa : Ok n va a) (ob : Ok n vb b) m → prom (suc j) (TS m) ≡ TS m → n ℕ.≤ suc m →
          Ok n (V n va vb) (MkP (EBin cop (ECast (TS m) (pe a)) (ECast (TS m) (pe b))) (TS m) false (+ suc m))
    atM n va vb a b oa ob m pT le =
      ModG.ok-op cop (suc m) pT (cS m) eb (trans (ty (TS m) (TS m)) (cS m)) (λ x y → conv (TS m) (op x y)) (λ x y → ar (TS m) x y)
                 (false , m , refl) op L R (λ x y → refl) n va vb a b le oa ob

    fall : Fall cop V
    fall n va vb a b oa ob le =
      wideSel n le (λ W → Ok n (V n va vb) (MkP (EBin cop (ECast W (pe a)) (ECast W (pe b))) W false (tbits W)))
              (atM n va vb a b oa ob 31 pT32) (atM n va vb a b oa ob 63 pT64 le) (n ℕ.≤ᵇ 32) refl

    gen : Gen cop V
    gen = wideGen cop op eb ty ar L R

    inW-op : ∀ n va vb a b (oa : Ok n va a) (ob : Ok n vb b) → n ℕ.≤ 64 → Ok n (V n va vb) (inW (+ n) cop a b)
    inW-op = inW-ok cop V gen fall

  -- The fallback of a bitwise operator.
  module FBit (cop : COp) (bop : ℕ → ℕ → ℕ)
              (eb : ∀ X Y → CS.evalBin cop X Y ≡ CS.both cop X Y)
              (ty : ∀ A B → CS.tyBin cop A B ≡ common A B)
              (ar : ∀ U x y → CS.arith cop U x y ≡ just (bop (conv U x) (conv U y)))
              (S : ∀ o w W x y → o ℕ.+ w ℕ.≤ W → slice o w (mod2 W (+ bop x y)) ≡ mod2 w (+ bop (slice o w x) (slice o w y)))
              (Bd : ∀ W x y → x < 2 ^ W → y < 2 ^ W → bop x y < 2 ^ W) where
    V : ℕ → ℕ → ℕ → ℕ
    V n va vb = mod2 n (+ bop va vb)

    atM : ∀ n va vb a b (oa : Ok n va a) (ob : Ok n vb b) m → prom (suc j) (TS m) ≡ TS m → n ℕ.≤ suc m →
          Ok n (V n va vb) (MkP (EBin cop (ECast (TS m) (pe a)) (ECast (TS m) (pe b))) (TS m) false (+ suc m))
    atM n va vb a b oa ob m pT le =
      ModG.ok-bit cop (suc m) pT (cS m) eb (trans (ty (TS m) (TS m)) (cS m)) (λ x y → bop (conv (TS m) x) (conv (TS m) y)) (λ x y → ar (TS m) x y)
                  (false , m , refl) bop S (Bd (suc m)) (λ x y → refl) n va vb a b le oa ob

    fall : Fall cop V
    fall n va vb a b oa ob le =
      wideSel n le (λ W → Ok n (V n va vb) (MkP (EBin cop (ECast W (pe a)) (ECast W (pe b))) W false (tbits W)))
              (atM n va vb a b oa ob 31 pT32) (atM n va vb a b oa ob 63 pT64 le) (n ℕ.≤ᵇ 32) refl

    gen : Gen cop V
    gen = wideBit cop bop eb ty ar S Bd

    inW-op : ∀ n va vb a b (oa : Ok n va a) (ob : Ok n vb b) → n ℕ.≤ 64 → Ok n (V n va vb) (inW (+ n) cop a b)
    inW-op = inW-ok cop V gen fall

  module FAdd = FOp CAdd ℤ._+_ (λ X Y → refl) (λ A B → refl) (λ U x y → refl) mod2-+ˡ mod2-+ʳ
  module FSub = FOp CSub ℤ._-_ (λ X Y → refl) (λ A B → refl) (λ U x y → refl) mod2--ˡ mod2--ʳ
  module FMul = FOp CMul ℤ._*_ (λ X Y → refl) (λ A B → refl) (λ U x y → refl) mod2-*ˡ mod2-*ʳ

  -- + : the sum where it fits, not negative or signed; else in the wide type
  addSel2 : ∀ n va vb a b (oa : Ok n va a) (ob : Ok n vb b) → n ℕ.≤ 64 → ∀ c →
            (sgn (commonTy (pt a) (pt b)) HP.&& leI (sgn1P a b) (tbits (commonTy (pt a) (pt b)))) ≡ c →
            Ok n (mod2 n (+ va ℤ.+ + vb)) (HP.if c then natP CAdd a b true (sgn1P a b) else inW (+ n) CAdd a b)
  addSel2 n va vb a b oa ob le true  e = AddS.resAdd a b oa ob e
  addSel2 n va vb a b oa ob le false e = FAdd.inW-op n va vb a b oa ob le

  addSel : ∀ n va vb a b (oa : Ok n va a) (ob : Ok n vb b) → n ℕ.≤ 64 → ∀ c →
           (nonnegP a b HP.&& leI (w1P a b) (capT (commonTy (pt a) (pt b)))) ≡ c →
           Ok n (mod2 n (+ va ℤ.+ + vb))
              (HP.if c then natP CAdd a b false (w1P a b)
               else (HP.if sgn (commonTy (pt a) (pt b)) HP.&& leI (sgn1P a b) (tbits (commonTy (pt a) (pt b)))
                     then natP CAdd a b true (sgn1P a b) else inW (+ n) CAdd a b))
  addSel n va vb a b oa ob le true  e = AddN.res a b oa ob e
  addSel n va vb a b oa ob le false e = addSel2 n va vb a b oa ob le _ refl

  addP-ok : ∀ n va vb a b (oa : Ok n va a) (ob : Ok n vb b) → n ℕ.≤ 64 → Ok n (mod2 n (+ va ℤ.+ + vb)) (addP (+ n) a b)
  addP-ok n va vb a b oa ob le = addSel n va vb a b oa ob le _ refl

  -- -
  subSel : ∀ n va vb a b (oa : Ok n va a) (ob : Ok n vb b) → n ℕ.≤ 64 → ∀ c →
           (sgn (commonTy (pt a) (pt b)) HP.&& leI (sgn1P a b) (tbits (commonTy (pt a) (pt b)))) ≡ c →
           Ok n (mod2 n (+ va ℤ.- + vb)) (HP.if c then natP CSub a b true (sgn1P a b) else inW (+ n) CSub a b)
  subSel n va vb a b oa ob le true  e = AddS.resSub a b oa ob e
  subSel n va vb a b oa ob le false e = FSub.inW-op n va vb a b oa ob le

  subP-ok : ∀ n va vb a b (oa : Ok n va a) (ob : Ok n vb b) → n ℕ.≤ 64 → Ok n (mod2 n (+ va ℤ.- + vb)) (subP (+ n) a b)
  subP-ok n va vb a b oa ob le = subSel n va vb a b oa ob le _ refl

  -- *
  mulSel2 : ∀ n va vb a b (oa : Ok n va a) (ob : Ok n vb b) → n ℕ.≤ 64 → ∀ c →
            (sgn (commonTy (pt a) (pt b)) HP.&& leI (addI (swP a) (swP b)) (tbits (commonTy (pt a) (pt b)))) ≡ c →
            Ok n (mod2 n (+ va ℤ.* + vb)) (HP.if c then natP CMul a b true (addI (swP a) (swP b)) else inW (+ n) CMul a b)
  mulSel2 n va vb a b oa ob le true  e = MulS.res a b oa ob e
  mulSel2 n va vb a b oa ob le false e = FMul.inW-op n va vb a b oa ob le

  mulSel : ∀ n va vb a b (oa : Ok n va a) (ob : Ok n vb b) → n ℕ.≤ 64 → ∀ c →
           (nonnegP a b HP.&& leI (addI (pw a) (pw b)) (capT (commonTy (pt a) (pt b)))) ≡ c →
           Ok n (mod2 n (+ va ℤ.* + vb))
              (HP.if c then natP CMul a b false (addI (pw a) (pw b))
               else (HP.if sgn (commonTy (pt a) (pt b)) HP.&& leI (addI (swP a) (swP b)) (tbits (commonTy (pt a) (pt b)))
                     then natP CMul a b true (addI (swP a) (swP b)) else inW (+ n) CMul a b))
  mulSel n va vb a b oa ob le true  e = MulN.res a b oa ob e
  mulSel n va vb a b oa ob le false e = mulSel2 n va vb a b oa ob le _ refl

  mulP-ok : ∀ n va vb a b (oa : Ok n va a) (ob : Ok n vb b) → n ℕ.≤ 64 → Ok n (mod2 n (+ va ℤ.* + vb)) (mulP (+ n) a b)
  mulP-ok n va vb a b oa ob le = mulSel n va vb a b oa ob le _ refl

  -- ---------------------------------------------------------------------------
  -- &
  open BC j ρ using (module OrN; module AndL; module AndR; module MaskN)
  open BS j ρ using (module SgnB)
  open WU j ρ using (module KL)

  module FAnd = FBit CAnd andN (λ X Y → refl) (λ A B → refl) (λ U x y → refl) and-slice (λ W x y lx ly → andN-<ˡ W x y lx)
  module FOr  = FBit COr orN (λ X Y → refl) (λ A B → refl) (λ U x y → refl) or-slice orN-<
  module FXor = FBit CXor xorN (λ X Y → refl) (λ A B → refl) (λ U x y → refl) xor-slice xorN-<

  -- (one operand not negative: by which)
  andNat : ∀ n va vb a b (oa : Ok n va a) (ob : Ok n vb b) → ∀ c → pneg a ≡ c → (HP.not c HP.|| HP.not (pneg b)) ≡ true →
           Ok n (mod2 n (+ andN va vb)) (natP CAnd a b false (wAnd a b))
  andNat n va vb a b oa ob false e t = AndL.res a b oa ob e
  andNat n va vb a b oa ob true  e t = AndR.res a b oa ob e (notF (pneg b) t)

  -- (the mask a no-op: a literal of ones, a's bits within it)
  mf : P → P → ℤ → Bool
  mf a b k = litKeep b k HP.&& (leI (subI (pow2 (pw a)) (+ 1)) k HP.&& eqI (addI k (+ 1)) (pow2 (bitLenI k)))

  maskAt : ∀ n va vb a b (oa : Ok n va a) (ob : Ok n vb b) → (HP.not (pneg a) HP.|| HP.not (pneg b)) ≡ true →
           ∀ e → pe b ≡ e → ∀ c → (HP.not (pneg a) HP.&& HP.maybe false (mf a b) (litOf e)) ≡ c →
           Ok n (mod2 n (+ andN va vb)) (HP.if c then a else natP CAnd a b false (wAnd a b))
  maskAt n va vb a b oa ob t (ELit kz u) ep true  ec =
    MaskN.res a b oa ob (notF (pneg a) (hand-l (HP.not (pneg a)) _ ec)) kz u ep (handR (HP.not (pneg a)) _ ec)
  maskAt n va vb a b oa ob t e ep false ec = andNat n va vb a b oa ob (pneg a) refl t
  maskAt n va vb a b oa ob t (EVar _ _)   ep true ec = ⊥-elim (fT (handR (HP.not (pneg a)) _ ec))
  maskAt n va vb a b oa ob t (ELoad _ _)  ep true ec = ⊥-elim (fT (handR (HP.not (pneg a)) _ ec))
  maskAt n va vb a b oa ob t (EGlob _ _)  ep true ec = ⊥-elim (fT (handR (HP.not (pneg a)) _ ec))
  maskAt n va vb a b oa ob t (EPVar _ _)  ep true ec = ⊥-elim (fT (handR (HP.not (pneg a)) _ ec))
  maskAt n va vb a b oa ob t (EPAt _ _ _ _ _)  ep true ec = ⊥-elim (fT (handR (HP.not (pneg a)) _ ec))
  maskAt n va vb a b oa ob t (EUnk _ _)  ep true ec = ⊥-elim (fT (handR (HP.not (pneg a)) _ ec))
  maskAt n va vb a b oa ob t (EPIx _ _ _ _ _)  ep true ec = ⊥-elim (fT (handR (HP.not (pneg a)) _ ec))
  maskAt n va vb a b oa ob t (EIx _ _ _ _ _ _ _)  ep true ec = ⊥-elim (fT (handR (HP.not (pneg a)) _ ec))
  maskAt n va vb a b oa ob t (ECast _ _)  ep true ec = ⊥-elim (fT (handR (HP.not (pneg a)) _ ec))
  maskAt n va vb a b oa ob t (EBin _ _ _) ep true ec = ⊥-elim (fT (handR (HP.not (pneg a)) _ ec))
  maskAt n va vb a b oa ob t (EUn _ _)    ep true ec = ⊥-elim (fT (handR (HP.not (pneg a)) _ ec))
  maskAt n va vb a b oa ob t (ESel _ _ _) ep true ec = ⊥-elim (fT (handR (HP.not (pneg a)) _ ec))

  andSel2 : ∀ n va vb a b (oa : Ok n va a) (ob : Ok n vb b) → n ℕ.≤ 64 → ∀ c → sgn (commonTy (pt a) (pt b)) ≡ c →
            Ok n (mod2 n (+ andN va vb)) (HP.if c then natP CAnd a b true (maxI (swP a) (swP b)) else inW (+ n) CAnd a b)
  andSel2 n va vb a b oa ob le true  e = SgnB.res andB CAnd (λ X Y → refl) (λ A B → refl) (λ U x y → refl) a b oa ob e
  andSel2 n va vb a b oa ob le false e = FAnd.inW-op n va vb a b oa ob le

  andSel : ∀ n va vb a b (oa : Ok n va a) (ob : Ok n vb b) → n ℕ.≤ 64 → ∀ c → (HP.not (pneg a) HP.|| HP.not (pneg b)) ≡ c →
           Ok n (mod2 n (+ andN va vb))
              (HP.if c then (HP.if maskNoop a b then a else natP CAnd a b false (wAnd a b))
               else (HP.if sgn (commonTy (pt a) (pt b)) then natP CAnd a b true (maxI (swP a) (swP b)) else inW (+ n) CAnd a b))
  andSel n va vb a b oa ob le true  e = maskAt n va vb a b oa ob e (pe b) refl _ refl
  andSel n va vb a b oa ob le false e = andSel2 n va vb a b oa ob le _ refl

  andP-ok : ∀ n va vb a b (oa : Ok n va a) (ob : Ok n vb b) → n ℕ.≤ 64 → Ok n (mod2 n (+ andN va vb)) (andP (+ n) a b)
  andP-ok n va vb a b oa ob le = andSel n va vb a b oa ob le _ refl

  -- ---------------------------------------------------------------------------
  -- | and ^
  module OrM (B : BitOp) (cop : COp)
             (eb : ∀ X Y → CS.evalBin cop X Y ≡ CS.both cop X Y)
             (ty : ∀ A B → CS.tyBin cop A B ≡ common A B)
             (ar : ∀ U x y → CS.arith cop U x y ≡ just (BitOp.bop B (conv U x) (conv U y)))
             (S : ∀ o w W x y → o ℕ.+ w ℕ.≤ W → slice o w (mod2 W (+ BitOp.bop B x y)) ≡ mod2 w (+ BitOp.bop B (slice o w x) (slice o w y))) where
    open BitOp B using (bop; bd)
    module F = FBit cop bop eb ty ar S bd

    sel2 : ∀ n va vb a b (oa : Ok n va a) (ob : Ok n vb b) → n ℕ.≤ 64 → ∀ c → sgn (commonTy (pt a) (pt b)) ≡ c →
           Ok n (mod2 n (+ bop va vb)) (HP.if c then natP cop a b true (maxI (swP a) (swP b)) else inW (+ n) cop a b)
    sel2 n va vb a b oa ob le true  e = SgnB.res B cop eb ty ar a b oa ob e
    sel2 n va vb a b oa ob le false e = F.inW-op n va vb a b oa ob le

    sel : ∀ n va vb a b (oa : Ok n va a) (ob : Ok n vb b) → n ℕ.≤ 64 → ∀ c → nonnegP a b ≡ c →
          Ok n (mod2 n (+ bop va vb))
             (HP.if c then natP cop a b false (maxI (pw a) (pw b))
              else (HP.if sgn (commonTy (pt a) (pt b)) then natP cop a b true (maxI (swP a) (swP b)) else inW (+ n) cop a b))
    sel n va vb a b oa ob le true  e =
      OrN.res cop bop eb ty ar S bd a b oa ob (notF (pneg a) (hand-l (HP.not (pneg a)) _ e)) (notF (pneg b) (handR (HP.not (pneg a)) _ e))
    sel n va vb a b oa ob le false e = sel2 n va vb a b oa ob le _ refl

    orP-ok : ∀ n va vb a b (oa : Ok n va a) (ob : Ok n vb b) → n ℕ.≤ 64 → Ok n (mod2 n (+ bop va vb)) (orP cop (+ n) a b)
    orP-ok n va vb a b oa ob le = sel n va vb a b oa ob le _ refl

  module OrO = OrM orB COr (λ X Y → refl) (λ A B → refl) (λ U x y → refl) or-slice
  module OrX = OrM xorB CXor (λ X Y → refl) (λ A B → refl) (λ U x y → refl) xor-slice

  -- ---------------------------------------------------------------------------
  -- x + k for a large literal k: x - (2^n - k)
  open UM j ρ using (module NP)
  open NP pT32 pT64 using (invP-ok)

  module Big {n va vb} (a b : P) (oa : Ok n va a) (ob : Ok n vb b) (le : n ℕ.≤ 64) (kz : ℤ) (u : CTy) (ep : pe b ≡ ELit kz u)
             (t : (leI (+ 8) (+ n) HP.&& (litKeep b kz HP.&& leI (pow2 (subI (+ n) (+ 1))) (modI kz (pow2 (+ n))))) ≡ true) where
    open KL b ob kz u ep (hand-l (litKeep b kz) _ (handR (leI (+ 8) (+ n)) _ t)) using (k; ek; low)
    r K : ℕ
    r = mod2 n (+ k)
    K = 2 ^ n ∸ r
    rVb : r ≡ vb
    rVb = low
    n8 : 8 ℕ.≤ n
    n8 = le-T 8 n (hand-l (leI (+ 8) (+ n)) _ t)
    n1 : ℕ
    n1 = n ∸ 1
    nEq : n ≡ suc n1
    nEq = sym (ℕP.m+[n∸m]≡n (ℕP.≤-trans (ℕ.s≤s ℕ.z≤n) n8))
    -- (2^(n-1) ≤ r: so r is not 0)
    thr : leI (pow2 (subI (+ n) (+ 1))) (+ r) ≡ true
    thr = trans (cong (λ q → leI (pow2 (subI (+ n) (+ 1))) q) (sym (trans (cong (λ q → modI q (pow2 (+ n))) ek) (modI2 k n))))
                (handR (litKeep b kz) _ (handR (leI (+ 8) (+ n)) _ t))
    sub1 : subI (+ n) (+ 1) ≡ + n1
    sub1 = subN n 1 (ℕP.≤-trans (ℕ.s≤s ℕ.z≤n) n8)
    r1 : 2 ^ n1 ℕ.≤ r
    r1 = le-T (2 ^ n1) r (subst (λ q → leI (pow2 q) (+ r) ≡ true) sub1 thr)
    rPos : 0 < r
    rPos = ℕP.<-≤-trans (ℕP.m^n>0 2 n1) r1
    rLe : r ℕ.≤ 2 ^ n
    rLe = ℕP.<⇒≤ (mod2-< n (+ k))
    kLt : K < 2 ^ 64
    kLt = ℕP.<-≤-trans (ℕP.∸-monoʳ-< rPos rLe) (ℕP.^-monoʳ-≤ 2 le)
    -- (the literal printed)
    argEq : subI (pow2 (+ n)) (modI (HP.maybe (HP.Number.fromNat iNumberInteger 0) HP.id (litOf (pe b))) (pow2 (+ n))) ≡ + K
    argEq = trans (cong (λ e → subI (pow2 (+ n)) (modI (HP.maybe (HP.Number.fromNat iNumberInteger 0) HP.id (litOf e)) (pow2 (+ n)))) ep)
              (trans (cong (λ q → subI (pow2 (+ n)) (modI q (pow2 (+ n)))) ek)
              (trans (cong (λ q → subI (+ 2 ^ n) q) (modI2 k n)) (subN (2 ^ n) r rLe)))
    litDef : negLit (+ suc j) (+ n) b ≡ constP (+ suc j) W64 (subI (pow2 (+ n)) (modI (HP.maybe (HP.Number.fromNat iNumberInteger 0) HP.id (litOf (pe b))) (pow2 (+ n))))
    litDef = nlDef (+ suc j) (+ n) b
    litEq : negLit (+ suc j) (+ n) b ≡ constP (+ suc j) W64 (+ K)
    litEq = trans litDef (cong (constP (+ suc j) W64) argEq)
    oK : Ok n (trunc 64 n K) (negLit (+ suc j) (+ n) b)
    oK = subst (Ok n (trunc 64 n K)) (sym litEq) (trunc-ok (const-ok W64 K kLt) n le)
    -- (its value: x + k modulo 2^n)
    vEq : mod2 n (+ va ℤ.- + trunc 64 n K) ≡ mod2 n (+ va ℤ.+ + vb)
    vEq = trans (mod2--ʳ n (+ va) (+ K))
          (trans (cong (λ q → mod2 n (+ va ℤ.- q)) (sym (subN (2 ^ n) r rLe)))
          (trans (cong (mod2 n) (subSub (+ va) (+ 2 ^ n) (+ r)))
          (trans (dropPow n (+ va ℤ.+ + r))
                 (cong (λ q → mod2 n (+ va ℤ.+ + q)) rVb))))
    res : Ok n (mod2 n (+ va ℤ.+ + vb)) (subP (+ n) a (negLit (+ suc j) (+ n) b))
    res = subst (λ q → Ok n q (subP (+ n) a (negLit (+ suc j) (+ n) b))) vEq (subP-ok n va (trunc 64 n K) a _ oa oK le)

  bigAt : ∀ n va vb a b (oa : Ok n va a) (ob : Ok n vb b) → n ℕ.≤ 64 → ∀ e → pe b ≡ e → ∀ c →
          (leI (+ 8) (+ n) HP.&& HP.maybe false (λ k → litKeep b k HP.&& leI (pow2 (subI (+ n) (+ 1))) (modI k (pow2 (+ n)))) (litOf e)) ≡ c →
          Ok n (mod2 n (+ va ℤ.+ + vb)) (HP.if c then subP (+ n) a (negLit (+ suc j) (+ n) b) else addP (+ n) a b)
  bigAt n va vb a b oa ob le (ELit kz u)  ep true ec = Big.res a b oa ob le kz u ep ec
  bigAt n va vb a b oa ob le e            ep false ec = addP-ok n va vb a b oa ob le
  bigAt n va vb a b oa ob le (EVar _ _)   ep true ec = ⊥-elim (fT (handR (leI (+ 8) (+ n)) _ ec))
  bigAt n va vb a b oa ob le (ELoad _ _)  ep true ec = ⊥-elim (fT (handR (leI (+ 8) (+ n)) _ ec))
  bigAt n va vb a b oa ob le (EGlob _ _)  ep true ec = ⊥-elim (fT (handR (leI (+ 8) (+ n)) _ ec))
  bigAt n va vb a b oa ob le (EPVar _ _)  ep true ec = ⊥-elim (fT (handR (leI (+ 8) (+ n)) _ ec))
  bigAt n va vb a b oa ob le (EPAt _ _ _ _ _)  ep true ec = ⊥-elim (fT (handR (leI (+ 8) (+ n)) _ ec))
  bigAt n va vb a b oa ob le (EUnk _ _)  ep true ec = ⊥-elim (fT (handR (leI (+ 8) (+ n)) _ ec))
  bigAt n va vb a b oa ob le (EPIx _ _ _ _ _)  ep true ec = ⊥-elim (fT (handR (leI (+ 8) (+ n)) _ ec))
  bigAt n va vb a b oa ob le (EIx _ _ _ _ _ _ _)  ep true ec = ⊥-elim (fT (handR (leI (+ 8) (+ n)) _ ec))
  bigAt n va vb a b oa ob le (ECast _ _)  ep true ec = ⊥-elim (fT (handR (leI (+ 8) (+ n)) _ ec))
  bigAt n va vb a b oa ob le (EBin _ _ _) ep true ec = ⊥-elim (fT (handR (leI (+ 8) (+ n)) _ ec))
  bigAt n va vb a b oa ob le (EUn _ _)    ep true ec = ⊥-elim (fT (handR (leI (+ 8) (+ n)) _ ec))
  bigAt n va vb a b oa ob le (ESel _ _ _) ep true ec = ⊥-elim (fT (handR (leI (+ 8) (+ n)) _ ec))

  arithAdd-ok : ∀ n va vb a b (oa : Ok n va a) (ob : Ok n vb b) → n ℕ.≤ 64 →
                Ok n (mod2 n (+ va ℤ.+ + vb)) (arithP (+ suc j) CAdd (+ n) a b)
  arithAdd-ok n va vb a b oa ob le = bigAt n va vb a b oa ob le (pe b) refl _ refl

  -- ---------------------------------------------------------------------------
  -- x ^ ones: ~x
  module Ones {n va vb} (a b : P) (oa : Ok n va a) (ob : Ok n vb b) (le : n ℕ.≤ 64) (kz : ℤ) (u : CTy) (ep : pe b ≡ ELit kz u)
              (t : (litKeep b kz HP.&& eqI (modI (addI kz (+ 1)) (pow2 (+ n))) (+ 0)) ≡ true) where
    open KL b ob kz u ep (hand-l (litKeep b kz) _ t) using (k; ek; low)
    z0 : mod2 n (+ (k ℕ.+ 1)) ≡ 0
    z0 = ℕP.≡ᵇ⇒≡ (mod2 n (+ (k ℕ.+ 1))) 0
           (tOf _ (trans (cong (λ q → eqI q (+ 0)) (sym (modI2 (k ℕ.+ 1) n)))
                  (trans (cong (λ q → eqI (modI (addI q (+ 1)) (pow2 (+ n))) (+ 0)) (sym ek)) (handR (litKeep b kz) _ t))))
    vbLt : vb < 2 ^ n
    vbLt = subst (_< 2 ^ n) low (mod2-< n (+ k))
    vaLt : va < 2 ^ n
    vaLt = subst (_< 2 ^ n) (Ok.okLow oa) (mod2-< n (num (pt a) (Ok.okX oa)))
    ones : vb ≡ 2 ^ n ∸ 1
    ones = onesR n vb vbLt (trans (cong (λ q → mod2 n (+ q ℤ.+ + 1)) (sym low)) (trans (mod2-+ˡ n (+ k) (+ 1)) z0))
    vEq : mod2 n (ℤ.- (+ va) ℤ.- + 1) ≡ mod2 n (+ xorN va vb)
    vEq = sym (trans (cong (λ q → mod2 n (+ xorN va q)) ones)
              (trans (cong (λ q → mod2 n (+ q)) (xorInv n va vaLt)) (mod2-mod2 n (ℤ.- (+ va) ℤ.- + 1))))
    res : Ok n (mod2 n (+ xorN va vb)) (invP (+ n) a)
    res = subst (λ q → Ok n q (invP (+ n) a)) vEq (invP-ok a oa le)

  onesAt : ∀ n va vb a b (oa : Ok n va a) (ob : Ok n vb b) → n ℕ.≤ 64 → ∀ e → pe b ≡ e → ∀ c →
           HP.maybe false (λ k → litKeep b k HP.&& eqI (modI (addI k (+ 1)) (pow2 (+ n))) (+ 0)) (litOf e) ≡ c →
           Ok n (mod2 n (+ xorN va vb)) (HP.if c then invP (+ n) a else orP CXor (+ n) a b)
  onesAt n va vb a b oa ob le (ELit kz u)  ep true ec = Ones.res a b oa ob le kz u ep ec
  onesAt n va vb a b oa ob le e            ep false ec = OrX.orP-ok n va vb a b oa ob le
  onesAt n va vb a b oa ob le (EVar _ _)   ep true ()
  onesAt n va vb a b oa ob le (ELoad _ _)  ep true ()
  onesAt n va vb a b oa ob le (EGlob _ _)  ep true ()
  onesAt n va vb a b oa ob le (EPVar _ _)  ep true ()
  onesAt n va vb a b oa ob le (EPAt _ _ _ _ _)  ep true ()
  onesAt n va vb a b oa ob le (EUnk _ _)  ep true ()
  onesAt n va vb a b oa ob le (EPIx _ _ _ _ _)  ep true ()
  onesAt n va vb a b oa ob le (EIx _ _ _ _ _ _ _)  ep true ()
  onesAt n va vb a b oa ob le (ECast _ _)  ep true ()
  onesAt n va vb a b oa ob le (EBin _ _ _) ep true ()
  onesAt n va vb a b oa ob le (EUn _ _)    ep true ()
  onesAt n va vb a b oa ob le (ESel _ _ _) ep true ()

  arithXor-ok : ∀ n va vb a b (oa : Ok n va a) (ob : Ok n vb b) → n ℕ.≤ 64 →
                Ok n (mod2 n (+ xorN va vb)) (arithP (+ suc j) CXor (+ n) a b)
  arithXor-ok n va vb a b oa ob le = onesAt n va vb a b oa ob le (pe b) refl _ refl
