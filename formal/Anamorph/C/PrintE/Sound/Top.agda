-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: Anamorph.C.PrintE is compiled by agda2hs.)
--
-- The expression printer is right, assembled (plan 0.16, section 4, C6b):
-- where the C variables hold the registers' values and int has 2 to 32
-- bits, what prD prints of a typed expression the IR evaluates to x, where
-- its low n bits are wanted, means x modulo 2^n (Anamorph.C.PrintE.Sound's
-- Ok); prE, all of its bits, means x. One lemma per form, then the
-- induction on the typing.
module Anamorph.C.PrintE.Sound.Top where

open import Data.Bool.Base using (Bool; true; false; if_then_else_; not; T; _∧_)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; map)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _^_; _<_; _≤_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂) renaming (_×_ to _⊗_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong; cong₂; subst; subst₂; sym)
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

open import Anamorph.C.Int using (CEnv; var; load; addr)
open import Anamorph.C.Syntax using () renaming (bits to tbits)
open import Anamorph.C.PrintE renaming (shK to shKC) using (P; MkP; bitP; satP; hiP; shvQ; selP; shlP; sameTy; ixWhole; ixTry; andIn; andNest; andFold; dLeft; asSigned; prP; castPE; stepP; stepJ; normOff; globM; Ix; MkIx; ixSub; memIx; ixAt; ixP; ixSc; mulK; atM; atR; atP; ptrReg; ptrOff; regOf; pe; pt; commonTy; promote; PCfg; MkPCfg; prE; constP; regP; binC; binP; divP; memP; cntOf; shiftP; maskOf; isAnd; shiftB; shiftVP; shiftE; wideTy; wBits; relC; relP; relQ; eqS; truthP; exactP; signedP)
open import Anamorph.Prim using (eqI; ltI; leI; pow2; subI; modI; divI)
open import Anamorph.C.Syntax using (CUop; CClz; CCtz; CPop; CE; PE; PVar; PStep; PCast; ELit; EGlob; EPAt; EIx; AtS; CTy; Ty; COp; CAdd; CSub; CMul; CAnd; COr; CXor; CEq; CNe; CLt; CGt; CLe; CGe; CLAnd; CLOr; CNot; CNeg; CInv; CShl; CShr; CDiv; CMod; EBin; EUn; ECast; ESel)
open import Anamorph.C.Int using (conv; prom; common; num; cast)
open import Anamorph.C.PrintE.Sound using (Bound) renaming (module Meaning to CMeaning)
open import Anamorph.C.PrintE.Sound.Helpers using (module HelpersM)
open import Anamorph.C.Int using (shvOf)
open import Anamorph.C.PrintE.Sound.Base using (commonSame; promote-eq; promote-sh; common-sh; Shape)
open import Anamorph.IR.Expr using (Expr; Const; RegE; Reg; MkReg; regName; regW; W; W1; W8; W16; W32; W64; _<W_; BinOp; Add; Sub; Mul; And; Or; Xor; UDiv; UMod; SDiv; SMod; UMulHi; SMulHi; Fp; Bin; widthOf; RelOp; Eq; Ne; Lt; Gt; Le; Ge; ULt; UGt; ULe; UGe; FpIs; Rel; MemE; Shift; Un; Unk; Logic; LAnd; LOr; Not; ZExt; SExt; Trunc; Sel; ShOp; Shl; Shr; Sar; UnOp; Neg; Inv; Popcnt; Ctz; Clz; Sat32; FpTo)
open import Anamorph.IR.Typing using (bits; _∶_; tConst; tReg; tMem; tBin; tShift; tRel; tLogic; tNot; tUn; tZExt; tSExt; tTrunc; tSel; tUnk)
open import Anamorph.IR.Eval using (Machine) renaming (module Meaning to IMeaning)
open import Anamorph.Word using (mod2; modulus; andN; orN; xorN; sext; trunc; neg; inv; shl; shr; sar; shiftRℕ; shiftRℤ; signed)
import Data.Integer.Properties as ℤP
import Data.Nat.Properties as ℕP
open import Data.Nat.Properties using (^-monoʳ-≤; <-≤-trans; ≤-<-trans; m^n≢0)
open import Anamorph.Word.Residue using (%ℕ-+ℤkd)
open import Data.Nat.DivMod using (m/n≤m; m%n≤m; _%_)
open import Data.Nat.Base using (_/_)
open import Anamorph.Word.Arith using (mod2-+ˡ; mod2-+ʳ; mod2--ˡ; mod2--ʳ; mod2-*ˡ; mod2-*ʳ)
open import Anamorph.Word.BitLaws using (andN-<ˡ; andN-<ʳ; mod2-andN; orN-<; xorN-<)
open import Anamorph.Word.Slice using (slice; and-slice; or-slice; xor-slice)
open import Anamorph.IR.Range using (bind-just; map-just; widthOf-sound; <W-bits)
open import Data.Nat.Properties using (≤ᵇ⇒≤; <⇒<ᵇ; <ᵇ⇒<; <⇒≱; ≤-trans; <⇒≤)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (tt; ⊤)
open import Anamorph.Word.Laws using (mod2-id; mod2-<)

open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Anamorph.C.PrintE using (prD; dLeft; wB; arithP; shrK; asSigned; sOp; negP; invP; sdivP; pneg; pw; pib)
import Anamorph.C.PrintE as PE
open import Anamorph.Prim using (minI; maxI; bitLenI; andI)
open import Anamorph.C.PrintE.Sound.Static using (module ST)
open import Anamorph.C.PrintE.Sound.Ops using (module OpsM)
open import Anamorph.C.PrintE.Sound.Forms using (module FM; sameEq)
open import Anamorph.C.PrintE.Sound.Unary using (module UM)
open import Anamorph.C.PrintE.Sound.Base using (bitCut; T-true)
open import Anamorph.C.PrintE.Sound.BitCases using (gtF)
open import Anamorph.C.IntLaws using (le-T; lt-T; ∧-r)
open import Anamorph.C.PrintE.Sound.Widen using (hand-l; handR; notF)
open import Anamorph.IR.Range using (range)
open import Anamorph.IR.Simplify.Value.Bounds using (bitLen-<)
open import Anamorph.Word using (bitLen; bitLenF; clz; ctz; popcnt)
open import Anamorph.C.PrintE.Sound.Arith using (clz-≤; ctz-≤; popcnt-≤)
open import Anamorph.Word.BitLaws using (andN-assoc; andN-comm; andN-ones; and-id)
open import Anamorph.Word.Laws using (mod2-mod2ℤ; mod2-signed)
open import Anamorph.Word.Arith using (mod2-+ˡ; mod2-+ʳ; mod2--ˡ; mod2--ʳ; mod2-*ˡ; mod2-*ʳ)
open import Data.Nat.Properties using (≤-refl; ≤⇒≤ᵇ)

-- ---------------------------------------------------------------------------
-- agda2hs's Maybe

hbind : ∀ {A B : Set} (m : HM.Maybe A) (f : A → HM.Maybe B) {r} → (m HP.>>= f) ≡ HM.Just r →
        Σ A (λ a → (m ≡ HM.Just a) ⊗ (f a ≡ HM.Just r))
hbind (HM.Just a) f e = a , refl , e
hbind HM.Nothing  f ()

hjust : ∀ {A : Set} {a b : A} → HM.Just a ≡ HM.Just b → a ≡ b
hjust refl = refl

just-inj : ∀ {A : Set} {a b : A} → just a ≡ just b → a ≡ b
just-inj refl = refl

-- (the IR's comparisons as C's)
leb : ∀ x y → (x ℕ.≤ᵇ y) ≡ (x ℕ.<ᵇ suc y)
leb zero    y = refl
leb (suc x) y = refl

eqb : ∀ x y → ((x ℕ.≤ᵇ y) ∧ (y ℕ.≤ᵇ x)) ≡ (x ℕ.≡ᵇ y)
eqb zero    zero    = refl
eqb zero    (suc y) = refl
eqb (suc x) zero    = refl
eqb (suc x) (suc y) = trans (cong₂ _∧_ (sym (leb x y)) (sym (leb y x))) (eqb x y)

-- (equal signed numbers of n bits: equal patterns)
andT1 : ∀ a b → (a ∧ b) ≡ true → a ≡ true
andT1 true  b e = refl
andT1 false b ()

andT2 : ∀ a b → (a ∧ b) ≡ true → b ≡ true
andT2 true  b e = e
andT2 false b ()

eqZ : ∀ x y → ((x ℤ.≤ᵇ y) ∧ (y ℤ.≤ᵇ x)) ≡ true → x ≡ y
eqZ x y e = ℤP.≤-antisym (ℤP.≤ᵇ⇒≤ (subst T (sym (andT1 _ _ e)) tt)) (ℤP.≤ᵇ⇒≤ (subst T (sym (andT2 _ _ e)) tt))

eqZr : ∀ z → ((z ℤ.≤ᵇ z) ∧ (z ℤ.≤ᵇ z)) ≡ true
eqZr z = cong₂ _∧_ (T-true (z ℤ.≤ᵇ z) (ℤP.≤⇒≤ᵇ (ℤP.≤-refl {z}))) (T-true (z ℤ.≤ᵇ z) (ℤP.≤⇒≤ᵇ (ℤP.≤-refl {z})))

sgnInj : ∀ n x y → x < 2 ^ n → y < 2 ^ n → signed n x ≡ signed n y → x ≡ y
sgnInj n x y hx hy e =
  trans (sym (mod2-id n hx)) (trans (sym (mod2-signed {n} {n} ℕP.≤-refl x))
        (trans (cong (mod2 n) e) (trans (mod2-signed {n} {n} ℕP.≤-refl y) (mod2-id n hy))))

sgnEqR : ∀ n x y → x ≡ y → ((signed n x ℤ.≤ᵇ signed n y) ∧ (signed n y ℤ.≤ᵇ signed n x)) ≡ true
sgnEqR n x .x refl = eqZr (signed n x)

sgnEqC : ∀ n x y → x < 2 ^ n → y < 2 ^ n → ∀ s t → ((signed n x ℤ.≤ᵇ signed n y) ∧ (signed n y ℤ.≤ᵇ signed n x)) ≡ s →
         (x ℕ.≡ᵇ y) ≡ t → s ≡ t
sgnEqC n x y hx hy true  true  e1 e2 = refl
sgnEqC n x y hx hy false false e1 e2 = refl
sgnEqC n x y hx hy true  false e1 e2 =
  trans (sym (T-true _ (ℕP.≡⇒≡ᵇ x y (sgnInj n x y hx hy (eqZ _ _ e1))))) e2
sgnEqC n x y hx hy false true e1 e2 = trans (sym e1) (sgnEqR n x y (ℕP.≡ᵇ⇒≡ x y (subst T (sym e2) tt)))

sgnEq : ∀ n x y → x < 2 ^ n → y < 2 ^ n → ((signed n x ℤ.≤ᵇ signed n y) ∧ (signed n y ℤ.≤ᵇ signed n x)) ≡ (x ℕ.≡ᵇ y)
sgnEq n x y hx hy = sgnEqC n x y hx hy _ _ refl refl

-- (the IR's truths as the printer's)
selEv : ∀ b (m n : Maybe ℕ) {u v} → m ≡ just u → n ≡ just v → (if b then m else n) ≡ just (if b then u else v)
selEv true  m n eu ev = eu
selEv false m n eu ev = ev

ifNot : ∀ b (u v : ℕ) → (if not b then u else v) ≡ (if b then v else u)
ifNot true  u v = refl
ifNot false u v = refl

-- (a test that cannot hold is false)
Fb : ∀ b → (T b → ⊥) → b ≡ false
Fb true  f = ⊥-elim (f tt)
Fb false f = refl


-- ---------------------------------------------------------------------------
-- Demands not below 1

Pos : ℤ → Set
Pos d = Σ ℕ (λ m → d ≡ + suc m)

posIf : ∀ {x y : ℤ} c → Pos x → Pos y → Pos (if c then x else y)
posIf true  px py = px
posIf false px py = py

minPos : ∀ x y → Pos x → Pos y → Pos (minI x y)
minPos x y px py = posIf (x ℤ.≤ᵇ y) px py

posMaybe : ∀ {d : ℤ} (f : ℤ → ℤ) (mk : HM.Maybe ℤ) → Pos d → (∀ k → Pos (f k)) → Pos (HP.maybe d f mk)
posMaybe f HM.Nothing  pd pf = pd
posMaybe f (HM.Just k) pd pf = pf k

posHifT : ∀ {x y : ℤ} b → (b ≡ true → Pos x) → Pos y → Pos (HP.if b then x else y)
posHifT true  px py = px refl
posHifT false px py = py

bitPos : ∀ k → (+ 0 ℤ.<ᵇ k) ≡ true → Pos (bitLenI k)
bitPos (+ zero)  ()
bitPos (+ suc n) e = bitLenF n (suc n / 2) , refl
bitPos -[1+ n ]  ()

TbT : ∀ {t} → T t → t ≡ true
TbT {true} _ = refl

minLeL : ∀ a b → a ≤ b → minI (+ a) (+ b) ≡ + a
minLeL a b le = cong (λ t → if t then + a else + b) (TbT (≤⇒≤ᵇ le))

-- (the low bits of an operator modulo 2^W: of the operands' low bits)
cutA : ∀ (op : ℤ → ℤ → ℤ) → (∀ n a b → mod2 n (op (+ mod2 n a) b) ≡ mod2 n (op a b)) →
       (∀ n a b → mod2 n (op a (+ mod2 n b)) ≡ mod2 n (op a b)) →
       ∀ {n W} → n ≤ W → ∀ va vb → mod2 n (op (+ mod2 n (+ va)) (+ mod2 n (+ vb))) ≡ mod2 n (+ mod2 W (op (+ va) (+ vb)))
cutA op L R {n} {W} le va vb = trans (L n (+ va) (+ mod2 n (+ vb))) (trans (R n (+ va) (+ vb)) (sym (mod2-mod2ℤ le (op (+ va) (+ vb)))))

cutB : ∀ (bop : ℕ → ℕ → ℕ) →
       (∀ o w W x y → o ℕ.+ w ≤ W → slice o w (mod2 W (+ bop x y)) ≡ mod2 w (+ bop (slice o w x) (slice o w y))) →
       ∀ {n W} → n ≤ W → ∀ {va vb} → va < 2 ^ W → vb < 2 ^ W →
       mod2 n (+ bop (mod2 n (+ va)) (mod2 n (+ vb))) ≡ mod2 n (+ mod2 W (+ bop va vb))
cutB bop S {n} {W} le {va} {vb} la lb =
  trans (sym (bitCut bop S le (+ va) (+ vb)))
        (trans (cong₂ (λ u v → mod2 n (+ bop u v)) (mod2-id W la) (mod2-id W lb)) (sym (mod2-mod2ℤ le (+ bop va vb))))

-- (an & with k below 2^d: of the low d bits)
andLow : ∀ d x k → k < 2 ^ d → andN x k ≡ andN (mod2 d (+ x)) k
andLow d x k kl =
  sym (trans (cong (λ t → andN t k) (mod2-andN d x))
             (trans (andN-assoc x (2 ^ d ℕ.∸ 1) k) (cong (andN x) (trans (andN-comm (2 ^ d ℕ.∸ 1) k) (andN-ones d k kl)))))

andKV : ∀ {sm sm' W} → sm' ≤ sm → sm ≤ W → ∀ (z : ℤ) va k → k < 2 ^ sm' → mod2 sm' z ≡ mod2 sm' (+ va) → mod2 sm (+ k) ≡ k →
        mod2 sm (+ andN (mod2 sm z) (mod2 sm (+ k))) ≡ mod2 sm (+ mod2 W (+ andN va k))
andKV {sm} {sm'} {W} le' le z va k kl low kk =
  trans (cong (λ t → mod2 sm (+ andN (mod2 sm z) t)) kk)
  (trans (cong (λ t → mod2 sm (+ t)) (andLow sm' (mod2 sm z) k kl))
  (trans (cong (λ t → mod2 sm (+ andN t k)) (trans (mod2-mod2ℤ le' z) low))
  (trans (cong (λ t → mod2 sm (+ t)) (sym (andLow sm' va k kl)))
         (sym (mod2-mod2ℤ le (+ andN va k))))))

-- (-x and ~x modulo 2^n: of x's low n bits)
negCut : ∀ n v → mod2 n (ℤ.- (+ mod2 n (+ v))) ≡ mod2 n (ℤ.- (+ v))
negCut n v =
  trans (cong (mod2 n) (sym (ℤP.+-identityˡ (ℤ.- (+ mod2 n (+ v))))))
        (trans (mod2--ʳ n (+ 0) (+ v)) (cong (mod2 n) (ℤP.+-identityˡ (ℤ.- (+ v)))))

invCut : ∀ n v → mod2 n (ℤ.- (+ mod2 n (+ v)) ℤ.- + 1) ≡ mod2 n (ℤ.- (+ v) ℤ.- + 1)
invCut n v =
  trans (sym (mod2-+ˡ n (ℤ.- (+ mod2 n (+ v))) (ℤ.- + 1)))
        (trans (cong (λ t → mod2 n (+ t ℤ.- + 1)) (negCut n v)) (mod2-+ˡ n (ℤ.- (+ v)) (ℤ.- + 1)))

hAnd : ∀ x y → (x HP.&& y) ≡ true → (x ≡ true) ⊗ (y ≡ true)
hAnd true  y e = refl , e
hAnd false y ()

notT : ∀ x → HP.not x ≡ true → x ≡ false
notT false e = refl
notT true  ()

module Top (M : Machine) (j : ℕ) (ρ : CEnv) (sg : HP.String → Bool) (sy : ℤ → ℤ → HM.Maybe HP.String) (isPtr : HP.String → Bool)
           (sa : HP.String → ℤ → ℤ → HM.Maybe AtS) (sas : HP.String → ℤ → ℤ → Bool)
           (si : ℤ → ℤ → ℤ → HM.Maybe Ix) (sis : ℤ → ℤ → ℤ → Bool)
           (same : HP.String → HP.String → Bool) (elm : HP.String → HM.Maybe ℤ) (pty : HP.String → HP.String)
           (j6 : 6 ≤ j) (j31 : j < 32)
           (regs : ∀ r → var ρ (regName r) ≡ mod2 (bits (regW r)) (Machine.reg M (regName r)))
           (mem : ∀ w2 x → mod2 w2 (+ load ρ w2 x) ≡ mod2 w2 (IMeaning.load M w2 x))
           (syms : ∀ k n nm → sy (+ k) n ≡ HM.Just nm → addr ρ nm ≡ k)
           (ixs : ∀ k sc n nm o s → si k sc n ≡ HM.Just (MkIx nm o s) → + addr ρ nm ℤ.+ o ≡ k) where
  open CMeaning j ρ
  module IM = IMeaning M

  c : PCfg
  c = MkPCfg (+ suc j) sg sy isPtr sa sas si sis same elm pty

  j1 : 1 ≤ j
  j1 = ≤-trans (ℕ.s≤s ℕ.z≤n) j6

  -- ---------------------------------------------------------------------------
  -- Constants and registers

  caseConst : ∀ w n x p → n < 2 ^ bits w → IM.eval (Const w (+ n)) ≡ just x → prE c (Const w (+ n)) ≡ HM.Just p →
              Ok (bits w) x p
  caseConst w n x p lt he hp =
    subst₂ (Ok (bits w)) (trans (sym (mod2-id (bits w) lt)) (just-inj he)) (hjust hp) (const-ok w n lt)

  caseReg : ∀ nm w x p → IM.eval (RegE (MkReg nm w)) ≡ just x → prE c (RegE (MkReg nm w)) ≡ HM.Just p →
            Ok (bits w) x p
  caseReg nm w x p he hp =
    subst₂ (Ok (bits w)) (just-inj he) (hjust hp)
           (reg-ok sg sy isPtr sa sas si sis same elm pty nm w (mod2 (bits w) (Machine.reg M nm)) (regs (MkReg nm w)) (mod2-< (bits w) (Machine.reg M nm)))

  -- ---------------------------------------------------------------------------
  -- Operators modulo 2^32 or 2^64

  -- (int of at most 32 bits: unsigned and its 64-bit type are not promoted)
  ltF : ∀ k → j < suc k → (k ℕ.<ᵇ j) ≡ false
  ltF k h = Fb (k ℕ.<ᵇ j) (λ t → <⇒≱ (<ᵇ⇒< k j t) (ℕ.s≤s⁻¹ h))

  pT32 : prom (suc j) (Ty false (+ 32)) ≡ Ty false (+ 32)
  pT32 = cong (λ b → if b then Ty true (+ suc j) else Ty false (+ 32)) (ltF 31 j31)

  pT64 : prom (suc j) (Ty false (+ 64)) ≡ Ty false (+ 64)
  pT64 = cong (λ b → if b then Ty true (+ suc j) else Ty false (+ 64)) (ltF 63 (≤-trans j31 (≤ᵇ⇒≤ 32 64 tt)))

  TS : ℕ → CTy
  TS m = Ty false (+ suc m)

  cS : ∀ m → common (TS m) (TS m) ≡ TS m
  cS m = commonSame (TS m) (false , m , refl)

  open ST j ρ pT32 pT64 using (arithSt; constSt; divPSt; shrKSt; sarSt; negPSt; invPSt)
  open OpsM j ρ pT32 pT64 using (arithAdd-ok; subP-ok; mulP-ok; andP-ok; arithXor-ok; module OrO)
  open FM j ρ j6 pT32 pT64 using (module DivC; module ShrK; sarAs-ok; sextAs-ok; relSgn2-ok; exNumF; exX)
  open UM j ρ using (module NP)
  open HelpersM j ρ using (satW; hiW; shvQW)
  open NP pT32 pT64 using (negP-ok; invP-ok)

  -- ---------------------------------------------------------------------------
  -- Widths, and the induction's two forms

  wS : ∀ w → Σ ℕ (λ m → (wBits w ≡ + suc m) ⊗ (bits w ≡ suc m))
  wS W1  = 0 , refl , refl
  wS W8  = 7 , refl , refl
  wS W16 = 15 , refl , refl
  wS W32 = 31 , refl , refl
  wS W64 = 63 , refl , refl

  wEq : ∀ w → wBits w ≡ + bits w
  wEq W1  = refl
  wEq W8  = refl
  wEq W16 = refl
  wEq W32 = refl
  wEq W64 = refl

  wPosS : ∀ w → Pos (wBits w)
  wPosS w = proj₁ (wS w) , proj₁ (proj₂ (wS w))

  bits≤64 : ∀ w → bits w ≤ 64
  bits≤64 W1  = ≤ᵇ⇒≤ 1 64 tt
  bits≤64 W8  = ≤ᵇ⇒≤ 8 64 tt
  bits≤64 W16 = ≤ᵇ⇒≤ 16 64 tt
  bits≤64 W32 = ≤ᵇ⇒≤ 32 64 tt
  bits≤64 W64 = ≤ᵇ⇒≤ 64 64 tt

  -- (where its low m + 1 bits are wanted; all of them)
  IHD : Expr → W → Set
  IHD a w = ∀ m → suc m ≤ bits w → ∀ x p → IM.eval a ≡ just x → prD c (+ suc m) a ≡ HM.Just p → Ok (suc m) (mod2 (suc m) (+ x)) p

  IHF : Expr → W → Set
  IHF a w = ∀ x p → IM.eval a ≡ just x → prE c a ≡ HM.Just p → Ok (bits w) x p

  fullW : ∀ w a → a ∶ w → IHD a w → ∀ x p → IM.eval a ≡ just x → prD c (wBits w) a ≡ HM.Just p → Ok (bits w) x p
  fullW W1  a ha ih x p ea hp = subst (λ v → Ok 1 v p) (mod2-id 1 (range M ha ea)) (ih 0 ≤-refl x p ea hp)
  fullW W8  a ha ih x p ea hp = subst (λ v → Ok 8 v p) (mod2-id 8 (range M ha ea)) (ih 7 ≤-refl x p ea hp)
  fullW W16 a ha ih x p ea hp = subst (λ v → Ok 16 v p) (mod2-id 16 (range M ha ea)) (ih 15 ≤-refl x p ea hp)
  fullW W32 a ha ih x p ea hp = subst (λ v → Ok 32 v p) (mod2-id 32 (range M ha ea)) (ih 31 ≤-refl x p ea hp)
  fullW W64 a ha ih x p ea hp = subst (λ v → Ok 64 v p) (mod2-id 64 (range M ha ea)) (ih 63 ≤-refl x p ea hp)

  full : ∀ {a w} → a ∶ w → IHD a w → IHF a w
  full {a} {w} ha ih x p ea hp = fullW w a ha ih x p ea (subst (λ u → prD c (wBits u) a ≡ HM.Just p) (widthOf-sound ha) hp)

  -- (an exact value of a width)
  -- The hypotheses for an indexed load's index term: of the term, and of
  -- its left operand (the index of x * c).
  SubIH : Expr → W → Set
  SubIH (Bin o x b) u = IHF (Bin o x b) u ⊗ IHF x u
  SubIH (Const w k) u = IHF (Const w k) u
  SubIH (RegE r) u = IHF (RegE r) u
  SubIH (MemE w a) u = IHF (MemE w a) u
  SubIH (Shift o a b) u = IHF (Shift o a b) u
  SubIH (Rel o a b) u = IHF (Rel o a b) u
  SubIH (Logic o a b) u = IHF (Logic o a b) u
  SubIH (Not a) u = IHF (Not a) u
  SubIH (Un o a) u = IHF (Un o a) u
  SubIH (ZExt w a) u = IHF (ZExt w a) u
  SubIH (SExt w a) u = IHF (SExt w a) u
  SubIH (Trunc w a) u = IHF (Trunc w a) u
  SubIH (Sel x a b) u = IHF (Sel x a b) u
  SubIH (Unk w s) u = IHF (Unk w s) u

  IxIH : Expr → W → Set
  IxIH (Bin o t b) u = SubIH t u
  IxIH (Const w k) u = ⊤
  IxIH (RegE r) u = ⊤
  IxIH (MemE w a) u = ⊤
  IxIH (Shift o a b) u = ⊤
  IxIH (Rel o a b) u = ⊤
  IxIH (Logic o a b) u = ⊤
  IxIH (Not a) u = ⊤
  IxIH (Un o a) u = ⊤
  IxIH (ZExt w a) u = ⊤
  IxIH (SExt w a) u = ⊤
  IxIH (Trunc w a) u = ⊤
  IxIH (Sel x a b) u = ⊤
  IxIH (Unk w s) u = ⊤

  -- The hypothesis for x in (x & m1) & m2.
  AndIH : Expr → W → Set
  AndIH (Bin o x b) u = IHD x u
  AndIH (Const w k) u = ⊤
  AndIH (RegE r) u = ⊤
  AndIH (MemE w a) u = ⊤
  AndIH (Shift o a b) u = ⊤
  AndIH (Rel o a b) u = ⊤
  AndIH (Logic o a b) u = ⊤
  AndIH (Not a) u = ⊤
  AndIH (Un o a) u = ⊤
  AndIH (ZExt w a) u = ⊤
  AndIH (SExt w a) u = ⊤
  AndIH (Trunc w a) u = ⊤
  AndIH (Sel x a b) u = ⊤
  AndIH (Unk w s) u = ⊤

  exAt : ∀ u va pa → Ok (bits u) va pa → Exact (bits u) va (exactP (+ suc j) (wBits u) pa)
  exAt W1  va pa o = exact-ok j1 0 va pa o
  exAt W8  va pa o = exact-ok j1 7 va pa o
  exAt W16 va pa o = exact-ok j1 15 va pa o
  exAt W32 va pa o = exact-ok j1 31 va pa o
  exAt W64 va pa o = exact-ok j1 63 va pa o

  -- (exactP's result: not negative, of at most its width's bits)
  exSel : ∀ (q : P) n {X Y : CE} {TX TY : CTy} b b2 → (b ≡ true → (pneg q ≡ false) ⊗ Σ ℕ (λ K → (pw q ≡ + K) ⊗ (K ≤ n))) →
          (pneg (HP.if b then q else (HP.if b2 then MkP X TX false (+ n) else MkP Y TY false (+ n))) ≡ false) ⊗
          Σ ℕ (λ K → (pw (HP.if b then q else (HP.if b2 then MkP X TX false (+ n) else MkP Y TY false (+ n))) ≡ + K) ⊗ (K ≤ n))
  exSel q n true  b2    h = h refl
  exSel q n false true  h = refl , n , refl , ≤-refl
  exSel q n false false h = refl , n , refl , ≤-refl

  exTrue : ∀ n a → Static a → (HP.not (pneg a) HP.&& leI (pw a) (+ n)) ≡ true → (pneg a ≡ false) ⊗ Σ ℕ (λ K → (pw a ≡ + K) ⊗ (K ≤ n))
  exTrue n a sa e =
    notT (pneg a) (proj₁ (hAnd _ _ e)) ,
    proj₁ (Static.stPos sa) , proj₂ (Static.stPos sa) ,
    le-T (proj₁ (Static.stPos sa)) n (subst (λ w → leI w (+ n) ≡ true) (proj₂ (Static.stPos sa)) (proj₂ (hAnd _ _ e)))

  exNF : ∀ n a → Static a → (pneg (exactP (+ suc j) (+ n) a) ≡ false) ⊗ Σ ℕ (λ K → (pw (exactP (+ suc j) (+ n) a) ≡ + K) ⊗ (K ≤ n))
  exNF n a sa = exSel a n (HP.not (pneg a) HP.&& leI (pw a) (+ n)) (ltI (+ n) (+ 64)) (exTrue n a sa)

  -- Division: of the exact values, in their common type
  divW : ∀ w va b pa pb → Ok (bits w) va pa → Ok (bits w) (suc b) pb → Ok (bits w) (va / suc b) (divP CDiv (+ suc j) (wBits w) pa pb)
  divW W1  va b pa pb oa ob = DivC.resDiv _ _ (exAt W1 va pa oa) (exAt W1 (suc b) pb ob)
  divW W8  va b pa pb oa ob = DivC.resDiv _ _ (exAt W8 va pa oa) (exAt W8 (suc b) pb ob)
  divW W16 va b pa pb oa ob = DivC.resDiv _ _ (exAt W16 va pa oa) (exAt W16 (suc b) pb ob)
  divW W32 va b pa pb oa ob = DivC.resDiv _ _ (exAt W32 va pa oa) (exAt W32 (suc b) pb ob)
  divW W64 va b pa pb oa ob = DivC.resDiv _ _ (exAt W64 va pa oa) (exAt W64 (suc b) pb ob)

  modW : ∀ w va b pa pb → Ok (bits w) va pa → Ok (bits w) (suc b) pb → Ok (bits w) (va % suc b) (divP CMod (+ suc j) (wBits w) pa pb)
  modW W1  va b pa pb oa ob = DivC.resMod _ _ (exAt W1 va pa oa) (exAt W1 (suc b) pb ob)
  modW W8  va b pa pb oa ob = DivC.resMod _ _ (exAt W8 va pa oa) (exAt W8 (suc b) pb ob)
  modW W16 va b pa pb oa ob = DivC.resMod _ _ (exAt W16 va pa oa) (exAt W16 (suc b) pb ob)
  modW W32 va b pa pb oa ob = DivC.resMod _ _ (exAt W32 va pa oa) (exAt W32 (suc b) pb ob)
  modW W64 va b pa pb oa ob = DivC.resMod _ _ (exAt W64 va pa oa) (exAt W64 (suc b) pb ob)

  divAt : ∀ o co → binC o ≡ HM.Just (co HT., (true HT., false)) → ∀ w va vb pa pb → Ok (bits w) va pa → Ok (bits w) vb pb →
          ∀ x → IM.binOp o (bits w) va vb ≡ just x → Ok (bits w) x (divP co (+ suc j) (wBits w) pa pb)
  divAt UDiv co refl w va zero    pa pb oa ob x ()
  divAt UDiv co refl w va (suc b) pa pb oa ob _ refl =
    subst (λ y → Ok (bits w) y _) (sym (mod2-id (bits w) (≤-<-trans (m/n≤m va (suc b)) (ok-< oa)))) (divW w va b pa pb oa ob)
  divAt UMod co refl w va zero    pa pb oa ob x ()
  divAt UMod co refl w va (suc b) pa pb oa ob _ refl =
    subst (λ y → Ok (bits w) y _) (sym (mod2-id (bits w) (≤-<-trans (m%n≤m va (suc b)) (ok-< oa)))) (modW w va b pa pb oa ob)
  divAt Add    co () w va vb pa pb oa ob x q
  divAt Sub    co () w va vb pa pb oa ob x q
  divAt Mul    co () w va vb pa pb oa ob x q
  divAt And    co () w va vb pa pb oa ob x q
  divAt Or     co () w va vb pa pb oa ob x q
  divAt Xor    co () w va vb pa pb oa ob x q
  divAt SDiv   co () w va vb pa pb oa ob x q
  divAt SMod   co () w va vb pa pb oa ob x q
  divAt UMulHi co () w va vb pa pb oa ob x q
  divAt SMulHi co () w va vb pa pb oa ob x q
  divAt (Fp _) co () w va vb pa pb oa ob x q

  ftAbs : ∀ o co {A : Set} → binC o ≡ HM.Just (co HT., (false HT., true)) → A
  ftAbs Add co ()
  ftAbs Sub co ()
  ftAbs Mul co ()
  ftAbs And co ()
  ftAbs Or co ()
  ftAbs Xor co ()
  ftAbs UDiv co ()
  ftAbs UMod co ()
  ftAbs SDiv co ()
  ftAbs SMod co ()
  ftAbs UMulHi co ()
  ftAbs SMulHi co ()
  ftAbs (Fp _) co ()

  -- Signed division: of the values as signed numbers, in the promoted type
  sdAt : ∀ o co → binC o ≡ HM.Just (co HT., (true HT., true)) → ∀ w va vb pa pb → Ok (bits w) va pa → Ok (bits w) vb pb →
         ∀ x → IM.binOp o (bits w) va vb ≡ just x → ∀ p → binP (+ suc j) (co HT., (true HT., true)) (wBits w) pa pb ≡ HM.Just p → Ok (bits w) x p
  sdAt SDiv co refl W1  va vb pa pb oa ob x q p ()
  sdAt SDiv co refl W8  va vb pa pb oa ob x q p hp = subst (Ok 8 x) (hjust hp) (sdiv-ok 7 va vb pa pb x oa ob q)
  sdAt SDiv co refl W16 va vb pa pb oa ob x q p hp = subst (Ok 16 x) (hjust hp) (sdiv-ok 15 va vb pa pb x oa ob q)
  sdAt SDiv co refl W32 va vb pa pb oa ob x q p hp = subst (Ok 32 x) (hjust hp) (sdiv-ok 31 va vb pa pb x oa ob q)
  sdAt SDiv co refl W64 va vb pa pb oa ob x q p hp = subst (Ok 64 x) (hjust hp) (sdiv-ok 63 va vb pa pb x oa ob q)
  sdAt Add co () w va vb pa pb oa ob x q p hp
  sdAt Sub co () w va vb pa pb oa ob x q p hp
  sdAt Mul co () w va vb pa pb oa ob x q p hp
  sdAt And co () w va vb pa pb oa ob x q p hp
  sdAt Or co () w va vb pa pb oa ob x q p hp
  sdAt Xor co () w va vb pa pb oa ob x q p hp
  sdAt UDiv co () w va vb pa pb oa ob x q p hp
  sdAt UMod co () w va vb pa pb oa ob x q p hp
  sdAt SMod co refl W1  va vb pa pb oa ob x q p ()
  sdAt SMod co refl W8  va vb pa pb oa ob x q p hp = subst (Ok 8 x) (hjust hp) (smod-ok 7 va vb pa pb x oa ob q)
  sdAt SMod co refl W16 va vb pa pb oa ob x q p hp = subst (Ok 16 x) (hjust hp) (smod-ok 15 va vb pa pb x oa ob q)
  sdAt SMod co refl W32 va vb pa pb oa ob x q p hp = subst (Ok 32 x) (hjust hp) (smod-ok 31 va vb pa pb x oa ob q)
  sdAt SMod co refl W64 va vb pa pb oa ob x q p hp = subst (Ok 64 x) (hjust hp) (smod-ok 63 va vb pa pb x oa ob q)
  sdAt UMulHi co () w va vb pa pb oa ob x q p hp
  sdAt SMulHi co () w va vb pa pb oa ob x q p hp
  sdAt (Fp _) co () w va vb pa pb oa ob x q p hp

  binDispD : ∀ o co s → binC o ≡ HM.Just (co HT., (true HT., s)) → ∀ w va vb pa pb → Ok (bits w) va pa → Ok (bits w) vb pb →
             ∀ x → IM.binOp o (bits w) va vb ≡ just x → ∀ p → binP (+ suc j) (co HT., (true HT., s)) (wBits w) pa pb ≡ HM.Just p → Ok (bits w) x p
  binDispD o co false e w va vb pa pb oa ob x q p hp = subst (Ok (bits w) x) (hjust hp) (divAt o co e w va vb pa pb oa ob x q)
  binDispD o co true  e w va vb pa pb oa ob x q p hp = sdAt o co e w va vb pa pb oa ob x q p hp

  -- An operator modulo 2^n, at the demand n: of the operands' low n bits
  binVal : ∀ o co → binC o ≡ HM.Just (co HT., (false HT., false)) → ∀ m W va vb pa pb → suc m ≤ W → suc m ≤ 64 →
           va < 2 ^ W → vb < 2 ^ W → Ok (suc m) (mod2 (suc m) (+ va)) pa → Ok (suc m) (mod2 (suc m) (+ vb)) pb →
           ∀ x → IM.binOp o W va vb ≡ just x → Ok (suc m) (mod2 (suc m) (+ x)) (arithP (+ suc j) co (+ suc m) pa pb)
  binVal Add co refl m W va vb pa pb le l64 la lb oa ob _ refl =
    subst (λ v → Ok (suc m) v _) (cutA ℤ._+_ mod2-+ˡ mod2-+ʳ le va vb) (arithAdd-ok (suc m) _ _ pa pb oa ob l64)
  binVal Sub co refl m W va vb pa pb le l64 la lb oa ob _ refl =
    subst (λ v → Ok (suc m) v _) (cutA ℤ._-_ mod2--ˡ mod2--ʳ le va vb) (subP-ok (suc m) _ _ pa pb oa ob l64)
  binVal Mul co refl m W va vb pa pb le l64 la lb oa ob _ refl =
    subst (λ v → Ok (suc m) v _) (cutA ℤ._*_ mod2-*ˡ mod2-*ʳ le va vb) (mulP-ok (suc m) _ _ pa pb oa ob l64)
  binVal And co refl m W va vb pa pb le l64 la lb oa ob _ refl =
    subst (λ v → Ok (suc m) v _) (cutB andN and-slice le la lb) (andP-ok (suc m) _ _ pa pb oa ob l64)
  binVal Or  co refl m W va vb pa pb le l64 la lb oa ob _ refl =
    subst (λ v → Ok (suc m) v _) (cutB orN or-slice le la lb) (OrO.orP-ok (suc m) _ _ pa pb oa ob l64)
  binVal Xor co refl m W va vb pa pb le l64 la lb oa ob _ refl =
    subst (λ v → Ok (suc m) v _) (cutB xorN xor-slice le la lb) (arithXor-ok (suc m) _ _ pa pb oa ob l64)
  binVal UDiv   co () m W va vb pa pb le l64 la lb oa ob x q
  binVal UMod   co () m W va vb pa pb le l64 la lb oa ob x q
  binVal SDiv   co () m W va vb pa pb le l64 la lb oa ob x q
  binVal SMod   co () m W va vb pa pb le l64 la lb oa ob x q
  binVal UMulHi co () m W va vb pa pb le l64 la lb oa ob x q
  binVal SMulHi co () m W va vb pa pb le l64 la lb oa ob x q
  binVal (Fp _) co () m W va vb pa pb le l64 la lb oa ob x q

  -- (an & with a constant k of m' + 1 bits: its left operand wanted to them)
  andK : ∀ m m' W va k pa pb → suc m' ≤ suc m → suc m ≤ W → suc m ≤ 64 → k < 2 ^ suc m' →
         Ok (suc m') (mod2 (suc m') (+ va)) pa → Ok (suc m) (mod2 (suc m) (+ k)) pb →
         Ok (suc m) (mod2 (suc m) (+ mod2 W (+ andN va k))) (PE.andP (+ suc m) pa pb)
  andK m m' W va k pa pb le' le l64 kl oa ob =
    subst (λ v → Ok (suc m) v _)
          (andKV le' le (num (pt pa) (Ok.okX oa)) va k kl (Ok.okLow oa) (mod2-id (suc m) (<-≤-trans kl (^-monoʳ-≤ 2 le'))))
          (andP-ok (suc m) (mod2 (suc m) (num (pt pa) (Ok.okX oa))) (mod2 (suc m) (+ k)) pa pb
                   (retarget oa (suc m) (mod2 (suc m) (num (pt pa) (Ok.okX oa))) refl) ob l64)

  andA : ∀ co → binC And ≡ HM.Just (co HT., (false HT., false)) → ∀ w m m' va vb x pa pb → suc m' ≤ suc m → suc m ≤ bits w → vb < 2 ^ suc m' →
         Ok (suc m') (mod2 (suc m') (+ va)) pa → Ok (suc m) (mod2 (suc m) (+ vb)) pb → IM.binOp And (bits w) va vb ≡ just x →
         Ok (suc m) (mod2 (suc m) (+ x)) (arithP (+ suc j) co (+ suc m) pa pb)
  andA .CAnd refl w m m' va vb _ pa pb le' le kl oa ob refl = andK m m' (bits w) va vb pa pb le' le (≤-trans le (bits≤64 w)) kl oa ob

  -- (the demand on an operator's left operand: the same, or that of an & mask)
  DLg : ℤ → BinOp → ℕ → Expr → Set
  DLg d o m b = (d ≡ + suc m) ⊎ Σ ℕ (λ m' → Σ ℕ (λ k → (o ≡ And) ⊗ ((IM.eval b ≡ just k) ⊗ ((d ≡ + suc m') ⊗ ((suc m' ≤ suc m) ⊗ (k < 2 ^ suc m'))))))

  dlS : ∀ m w n → IM.eval (Const w (+ suc n)) ≡ just (suc n) → ∀ cc → (suc m ℕ.≤ᵇ bitLen (suc n)) ≡ cc →
        DLg (if cc then + suc m else + bitLen (suc n)) And m (Const w (+ suc n))
  dlS m w n eb true  e = inj₁ refl
  dlS m w n eb false e = inj₂ (bitLenF n (suc n / 2) , suc n , refl , eb , refl , <⇒≤ (gtF (suc m) (bitLen (suc n)) e) , bitLen-< M (suc n))

  dlK : ∀ m w n → n < 2 ^ bits w → DLg (dLeft And (+ suc m) (Const w (+ n))) And m (Const w (+ n))
  dlK m w zero    lt = inj₁ refl
  dlK m w (suc n) lt = dlS m w n (cong just (mod2-id (bits w) lt)) (suc m ℕ.≤ᵇ bitLen (suc n)) refl

  dlAnd : ∀ m {b u} → b ∶ u → DLg (dLeft And (+ suc m) b) And m b
  dlAnd m (tConst {w} {n} lt) = dlK m w n lt
  dlAnd m tReg = inj₁ refl
  dlAnd m (tMem h) = inj₁ refl
  dlAnd m (tBin ha hb) = inj₁ refl
  dlAnd m (tShift ha hc) = inj₁ refl
  dlAnd m (tRel ha hb) = inj₁ refl
  dlAnd m (tLogic ha hb) = inj₁ refl
  dlAnd m (tNot ha) = inj₁ refl
  dlAnd m (tUn ha) = inj₁ refl
  dlAnd m (tZExt lt ha) = inj₁ refl
  dlAnd m (tSExt lt ha) = inj₁ refl
  dlAnd m (tTrunc lt ha) = inj₁ refl
  dlAnd m (tSel hc ha hb) = inj₁ refl
  dlAnd m tUnk = inj₁ refl

  dlv : ∀ o m {b u} → b ∶ u → DLg (dLeft o (+ suc m) b) o m b
  dlv And    m hb = dlAnd m hb
  dlv Add    m hb = inj₁ refl
  dlv Sub    m hb = inj₁ refl
  dlv Mul    m hb = inj₁ refl
  dlv Or     m hb = inj₁ refl
  dlv Xor    m hb = inj₁ refl
  dlv UDiv   m hb = inj₁ refl
  dlv UMod   m hb = inj₁ refl
  dlv SDiv   m hb = inj₁ refl
  dlv SMod   m hb = inj₁ refl
  dlv UMulHi m hb = inj₁ refl
  dlv SMulHi m hb = inj₁ refl
  dlv (Fp _) m hb = inj₁ refl

  dLeftPos : ∀ o d → Pos d → ∀ b → Pos (dLeft o d b)
  dLeftPos And    .(+ suc m) (m , refl) b =
    posMaybe _ (cntOf b) (m , refl) (λ k → posHifT (+ 0 ℤ.<ᵇ k) (λ t → minPos (+ suc m) (bitLenI k) (m , refl) (bitPos k t)) (m , refl))
  dLeftPos Add    d pd b = pd
  dLeftPos Sub    d pd b = pd
  dLeftPos Mul    d pd b = pd
  dLeftPos Or     d pd b = pd
  dLeftPos Xor    d pd b = pd
  dLeftPos UDiv   d pd b = pd
  dLeftPos UMod   d pd b = pd
  dLeftPos SDiv   d pd b = pd
  dLeftPos SMod   d pd b = pd
  dLeftPos UMulHi d pd b = pd
  dLeftPos SMulHi d pd b = pd
  dLeftPos (Fp _) d pd b = pd

  binA : ∀ o co → binC o ≡ HM.Just (co HT., (false HT., false)) → ∀ a b w m va vb x pa pb → suc m ≤ bits w →
         va < 2 ^ bits w → vb < 2 ^ bits w → IHD a w → IM.eval a ≡ just va → IM.eval b ≡ just vb →
         prD c (dLeft o (+ suc m) b) a ≡ HM.Just pa → Ok (suc m) (mod2 (suc m) (+ vb)) pb → IM.binOp o (bits w) va vb ≡ just x →
         DLg (dLeft o (+ suc m) b) o m b → Ok (suc m) (mod2 (suc m) (+ x)) (arithP (+ suc j) co (+ suc m) pa pb)
  binA o co ec a b w m va vb x pa pb le la lb iha ea eb epa ob r (inj₁ e) =
    binVal o co ec m (bits w) va vb pa pb le (≤-trans le (bits≤64 w)) la lb (iha m le va pa ea (subst (λ d → prD c d a ≡ HM.Just pa) e epa)) ob x r
  binA o co ec a b w m va vb x pa pb le la lb iha ea eb epa ob r (inj₂ (m' , k , refl , ebk , e , le' , kl)) =
    andA co ec w m m' va vb x pa pb le' le (subst (λ t → t < 2 ^ suc m') (just-inj (trans (sym ebk) eb)) kl)
         (iha m' (≤-trans le' le) va pa ea (subst (λ d → prD c d a ≡ HM.Just pa) e epa)) ob r

  -- (prD's operator, past binC)
  BinBody : BinOp → Expr → Expr → ℤ → (COp HT.× (Bool HT.× Bool)) → HM.Maybe P
  BinBody o a b nd cb =
    HP.if HP.fst (HP.snd cb)
    then (prD c (wB a) a HP.>>= λ pa → prD c (wB a) b HP.>>= λ pb → binP (pib c) cb (wB a) pa pb)
    else (prD c (dLeft o (minI nd (wB a)) b) a HP.>>= λ pa → prD c (minI nd (wB a)) b HP.>>= λ pb →
            HM.Just (arithP (pib c) (HP.fst cb) (minI nd (wB a)) pa pb))

  binK : ∀ o cb → binC o ≡ HM.Just cb → ∀ a b w m x p → a ∶ w → b ∶ w → suc m ≤ bits w → IHD a w → IHD b w →
         IM.eval (Bin o a b) ≡ just x → BinBody o a b (+ suc m) cb ≡ HM.Just p → Ok (suc m) (mod2 (suc m) (+ x)) p
  binK o (co HT., (true HT., s)) ec a b w m x p ha hb le iha ihb he q1 =
    let (pa , epa , q2) = hbind (prD c (wB a) a) _ q1
        (pb , epb , q3) = hbind (prD c (wB a) b) _ q2
        (va , ea , r1) = bind-just (IM.eval a) _ he
        (vb , eb , r2) = bind-just (IM.eval b) _ r1
    in trunc-ok (binDispD o co s ec w va vb pa pb (full ha iha va pa ea epa)
                          (full hb ihb vb pb eb (subst (λ d → prD c d b ≡ HM.Just pb) (trans (cong wBits (widthOf-sound ha)) (sym (cong wBits (widthOf-sound hb)))) epb)) x
                          (subst (λ u → IM.binOp o (bits u) va vb ≡ just x) (widthOf-sound ha) r2) p
                          (subst (λ u → binP (+ suc j) (co HT., (true HT., s)) (wBits u) pa pb ≡ HM.Just p) (widthOf-sound ha) q3))
                (suc m) le
  binK o (co HT., (false HT., true)) ec a b w m x p ha hb le iha ihb he q1 = ftAbs o co ec
  binK o (co HT., (false HT., false)) ec a b w m x p ha hb le iha ihb he q1 =
    let dEq = trans (cong (λ u → minI (+ suc m) (wBits u)) (widthOf-sound ha)) (trans (cong (minI (+ suc m)) (wEq w)) (minLeL (suc m) (bits w) le))
        q1' = subst (λ d → (prD c (dLeft o d b) a HP.>>= λ pa → prD c d b HP.>>= λ pb → HM.Just (arithP (+ suc j) co d pa pb)) ≡ HM.Just p) dEq q1
        (pa , epa , q2) = hbind (prD c (dLeft o (+ suc m) b) a) _ q1'
        (pb , epb , q3) = hbind (prD c (+ suc m) b) _ q2
        (va , ea , r1) = bind-just (IM.eval a) _ he
        (vb , eb , r2) = bind-just (IM.eval b) _ r1
    in subst (Ok (suc m) (mod2 (suc m) (+ x))) (hjust q3)
             (binA o co ec a b w m va vb x pa pb le (range M ha ea) (range M hb eb) iha ea eb epa (ihb m le vb pb eb epb)
                   (subst (λ u → IM.binOp o (bits u) va vb ≡ just x) (widthOf-sound ha) r2) (dlv o m hb))

  -- (a count the printer reads is a typed constant: its value)
  cntConst : ∀ {e u} k → e ∶ u → cntOf e ≡ HM.Just k → Σ ℕ (λ n → (k ≡ + n) ⊗ (IM.eval e ≡ just n))
  cntConst k (tConst {w} {n} lt) ek = n , sym (hjust ek) , cong just (mod2-id (bits w) lt)
  cntConst k tReg ()
  cntConst k (tMem h) ()
  cntConst k (tBin ha hb) ()
  cntConst k (tShift ha hc) ()
  cntConst k (tRel ha hb) ()
  cntConst k (tLogic ha hb) ()
  cntConst k (tNot ha) ()
  cntConst k (tUn ha) ()
  cntConst k (tZExt lt ha) ()
  cntConst k (tSExt lt ha) ()
  cntConst k (tTrunc lt ha) ()
  cntConst k (tSel hc ha hb) ()
  cntConst k tUnk ()

  -- (x & m1) & m2, printed as x & (m1 & m2)
  andAssocV : ∀ w xv n1 n2 → xv < 2 ^ bits w → IM.binOp And (bits w) (mod2 (bits w) (+ andN xv n1)) n2 ≡ IM.binOp And (bits w) xv (andN n1 n2)
  andAssocV w xv n1 n2 lt = cong (λ z → just (mod2 (bits w) (+ z)))
    (trans (cong (λ z → andN z n2) (and-id (bits w) xv n1 lt)) (andN-assoc xv n1 n2))

  andKOk : ∀ x w m xv n1 n2 q → x ∶ w → suc m ≤ bits w → IHD x w → IM.eval x ≡ just xv → n1 < 2 ^ bits w →
           andFold c (+ suc m) x (+ andN n1 n2) w ≡ HM.Just q →
           Ok (suc m) (mod2 (suc m) (+ mod2 (bits w) (+ andN (mod2 (bits w) (+ andN xv n1)) n2))) q
  andKOk x w m xv n1 n2 q hx le ihx ex l1 hq =
    let lk = andN-<ˡ (bits w) n1 n2 l1
        lx = range M hx ex
        (pa , epa , q2) = hbind (prD c (dLeft And (+ suc m) (Const w (+ andN n1 n2))) x) _ hq
        ob = trunc-ok (const-ok w (andN n1 n2) lk) (suc m) le
        r = binA And CAnd refl x (Const w (+ andN n1 n2)) w m xv (andN n1 n2) _ pa (constP (+ suc j) w (+ andN n1 n2)) le lx lk ihx ex
                 (cong just (mod2-id (bits w) lk)) epa ob refl (dlK m w (andN n1 n2) lk)
    in subst₂ (λ v q2' → Ok (suc m) (mod2 (suc m) (+ v)) q2') (just-inj (sym (andAssocV w xv n1 n2 lx))) (hjust q2) r

  -- (the value of x & m1, from what x and m1 are)
  andX1 : ∀ u w → u ≡ w → ∀ xv n1 x0 → IM.binOp And (bits u) xv n1 ≡ just x0 → x0 ≡ mod2 (bits w) (+ andN xv n1)
  andX1 u .u refl xv n1 x0 r = sym (just-inj r)

  andX0 : ∀ x w → x ∶ w → ∀ b2 xv n1 x0 → IM.eval b2 ≡ just n1 →
          (IM.eval b2 >>= λ y → IM.binOp And (bits (widthOf x)) xv y) ≡ just x0 → x0 ≡ mod2 (bits w) (+ andN xv n1)
  andX0 x w hx b2 xv n1 x0 eb r =
    andX1 (widthOf x) w (widthOf-sound hx) xv n1 x0 (trans (sym (cong (λ mm → mm >>= λ y → IM.binOp And (bits (widthOf x)) xv y) eb)) r)

  andNB3 : ∀ {x b2 w} m → x ∶ w → b2 ∶ w → suc m ≤ bits w → IHD x w → ∀ n1 n2 x0 q xv → IM.eval x ≡ just xv →
           (IM.eval b2 >>= λ y → IM.binOp And (bits (widthOf x)) xv y) ≡ just x0 → IM.eval b2 ≡ just n1 →
           andFold c (+ suc m) x (+ andN n1 n2) w ≡ HM.Just q → Ok (suc m) (mod2 (suc m) (+ mod2 (bits w) (+ andN x0 n2))) q
  andNB3 {x} {b2} {w} m hx hb2 le ihx n1 n2 x0 q xv ex r1 eb hq =
    subst (λ v → Ok (suc m) (mod2 (suc m) (+ mod2 (bits w) (+ andN v n2))) q) (sym (andX0 x w hx b2 xv n1 x0 eb r1))
          (andKOk x w m xv n1 n2 q hx le ihx ex (range M hb2 eb) hq)

  andNB2 : ∀ {x b2 w} m → x ∶ w → b2 ∶ w → suc m ≤ bits w → IHD x w → ∀ n1 n2 x0 q → IM.eval b2 ≡ just n1 →
           IM.eval (Bin And x b2) ≡ just x0 → andFold c (+ suc m) x (+ andN n1 n2) w ≡ HM.Just q →
           Ok (suc m) (mod2 (suc m) (+ mod2 (bits w) (+ andN x0 n2))) q
  andNB2 {x} {b2} {w} m hx hb2 le ihx n1 n2 x0 q eb he hq =
    let (xv , ex , r1) = bind-just (IM.eval x) (λ v → IM.eval b2 >>= λ y → IM.binOp And (bits (widthOf x)) v y) he
    in andNB3 m hx hb2 le ihx n1 n2 x0 q xv ex r1 eb hq

  andNC : ∀ {x b2 w} m → x ∶ w → b2 ∶ w → suc m ≤ bits w → IHD x w → ∀ n2 x0 q → IM.eval (Bin And x b2) ≡ just x0 →
          ∀ m1 → andFold c (+ suc m) x (andI m1 (+ n2)) w ≡ HM.Just q → Σ ℕ (λ n → (m1 ≡ + n) ⊗ (IM.eval b2 ≡ just n)) →
          Ok (suc m) (mod2 (suc m) (+ mod2 (bits w) (+ andN x0 n2))) q
  andNC m hx hb2 le ihx n2 x0 q he .(+ n1) hq (n1 , refl , eb) = andNB2 m hx hb2 le ihx n1 n2 x0 q eb he hq

  andNB : ∀ {x b2 w} m o2 → x ∶ w → b2 ∶ w → suc m ≤ bits w → IHD x w → ∀ n2 x0 q → IM.eval (Bin o2 x b2) ≡ just x0 →
          ∀ mk → cntOf b2 ≡ mk → HP.maybe HM.Nothing (λ m1 → andFold c (+ suc m) x (andI m1 (+ n2)) w) mk ≡ HM.Just q →
          o2 ≡ And → Ok (suc m) (mod2 (suc m) (+ mod2 (bits w) (+ andN x0 n2))) q
  andNB m o2 hx hb2 le ihx n2 x0 q he HM.Nothing ek () eo
  andNB m .And hx hb2 le ihx n2 x0 q he (HM.Just m1) ek hq refl = andNC m hx hb2 le ihx n2 x0 q he m1 hq (cntConst m1 hb2 ek)

  andNestOk : ∀ {a w} m → a ∶ w → suc m ≤ bits w → AndIH a w → ∀ n2 x0 q → IM.eval a ≡ just x0 →
              andNest c (+ suc m) a (+ n2) w ≡ HM.Just q → Ok (suc m) (mod2 (suc m) (+ mod2 (bits w) (+ andN x0 n2))) q
  andNestOk m (tBin {And} {x} {b2} hx hb2) le ihx n2 x0 q he hq = andNB m And hx hb2 le ihx n2 x0 q he (cntOf b2) refl hq refl
  andNestOk m (tBin {Add} hx hb2) le ihx n2 x0 q he ()
  andNestOk m (tBin {Sub} hx hb2) le ihx n2 x0 q he ()
  andNestOk m (tBin {Mul} hx hb2) le ihx n2 x0 q he ()
  andNestOk m (tBin {Or} hx hb2) le ihx n2 x0 q he ()
  andNestOk m (tBin {Xor} hx hb2) le ihx n2 x0 q he ()
  andNestOk m (tBin {UDiv} hx hb2) le ihx n2 x0 q he ()
  andNestOk m (tBin {UMod} hx hb2) le ihx n2 x0 q he ()
  andNestOk m (tBin {SDiv} hx hb2) le ihx n2 x0 q he ()
  andNestOk m (tBin {SMod} hx hb2) le ihx n2 x0 q he ()
  andNestOk m (tBin {UMulHi} hx hb2) le ihx n2 x0 q he ()
  andNestOk m (tBin {SMulHi} hx hb2) le ihx n2 x0 q he ()
  andNestOk m (tBin {(Fp _)} hx hb2) le ihx n2 x0 q he ()
  andNestOk m (tConst lt) le ihx n2 x0 q he ()
  andNestOk m (tReg) le ihx n2 x0 q he ()
  andNestOk m (tMem h) le ihx n2 x0 q he ()
  andNestOk m (tShift ha hc) le ihx n2 x0 q he ()
  andNestOk m (tRel ha hb) le ihx n2 x0 q he ()
  andNestOk m (tLogic ha hb) le ihx n2 x0 q he ()
  andNestOk m (tNot ha) le ihx n2 x0 q he ()
  andNestOk m (tUn ha) le ihx n2 x0 q he ()
  andNestOk m (tZExt lt ha) le ihx n2 x0 q he ()
  andNestOk m (tSExt lt ha) le ihx n2 x0 q he ()
  andNestOk m (tTrunc lt ha) le ihx n2 x0 q he ()
  andNestOk m (tSel hc ha hb) le ihx n2 x0 q he ()
  andNestOk m (tUnk) le ihx n2 x0 q he ()

  andInK : ∀ a b w m x q → a ∶ w → b ∶ w → suc m ≤ bits w → AndIH a w → IM.eval (Bin And a b) ≡ just x →
           ∀ mk → cntOf b ≡ mk → HP.maybe HM.Nothing (λ m2 → andNest c (+ suc m) a m2 (widthOf b)) mk ≡ HM.Just q → Ok (suc m) (mod2 (suc m) (+ x)) q
  andInK a b w m x q ha hb le aih he HM.Nothing ek ()
  andInK a b w m x q ha hb le aih he (HM.Just m2) ek hq =
    let (n2 , kn , eb) = cntConst m2 hb ek
        (x0 , ea , r1) = bind-just (IM.eval a) _ he
        r2 = trans (sym (cong (λ mm → mm >>= λ y → IM.binOp And (bits (widthOf a)) x0 y) eb)) r1
        xe = trans (sym (just-inj r2)) (cong (λ B → mod2 B (+ andN x0 n2)) (cong bits (widthOf-sound ha)))
    in subst (λ v → Ok (suc m) (mod2 (suc m) (+ v)) q) (sym xe)
             (andNestOk m ha le aih n2 x0 q ea
                (subst₂ (λ z v → andNest c (+ suc m) a z v ≡ HM.Just q) kn (widthOf-sound hb) hq))

  -- (the high half of a product, by its helper: of the exact values)
  hiCase : ∀ s o → (∀ W x y → IM.binOp o W x y ≡ just (hiOf s W x y)) → ∀ a b w m x q → a ∶ w → b ∶ w → suc m ≤ bits w →
           IHD a w → IHD b w → IM.eval (Bin o a b) ≡ just x →
           (prD c (wB a) a HP.>>= λ pa → prD c (wB a) b HP.>>= λ pb → HM.Just (hiP (+ suc j) s (wB a) pa pb)) ≡ HM.Just q →
           Ok (suc m) (mod2 (suc m) (+ x)) q
  hiCase s o hE a b w m x q ha hb le iha ihb he hq =
    let (pa , epa , q2) = hbind (prD c (wB a) a) _ hq
        (pb , epb , q3) = hbind (prD c (wB a) b) _ q2
        (va , ea , r1) = bind-just (IM.eval a) _ he
        (vb , eb , r2) = bind-just (IM.eval b) _ r1
    in trunc-ok (subst₂ (Ok (bits w))
                   (just-inj (trans (sym (hE (bits w) va vb)) (subst (λ u → IM.binOp o (bits u) va vb ≡ just x) (widthOf-sound ha) r2)))
                   (subst (λ u → hiP (+ suc j) s (wBits u) pa pb ≡ q) (widthOf-sound ha) (hjust q3))
                   (hiW j1 s w va vb pa pb (full ha iha va pa ea epa)
                        (full hb ihb vb pb eb (subst (λ d → prD c d b ≡ HM.Just pb) (trans (cong wBits (widthOf-sound ha)) (sym (cong wBits (widthOf-sound hb)))) epb))))
                (suc m) le

  andInOk : ∀ o a b w m x q → a ∶ w → b ∶ w → suc m ≤ bits w → AndIH a w → IHD a w → IHD b w → IM.eval (Bin o a b) ≡ just x →
            andIn c (+ suc m) o a b ≡ HM.Just q → Ok (suc m) (mod2 (suc m) (+ x)) q
  andInOk And a b w m x q ha hb le aih iha ihb he hq = andInK a b w m x q ha hb le aih he (cntOf b) refl hq
  andInOk Add a b w m x q ha hb le aih iha ihb he ()
  andInOk Sub a b w m x q ha hb le aih iha ihb he ()
  andInOk Mul a b w m x q ha hb le aih iha ihb he ()
  andInOk Or a b w m x q ha hb le aih iha ihb he ()
  andInOk Xor a b w m x q ha hb le aih iha ihb he ()
  andInOk UDiv a b w m x q ha hb le aih iha ihb he ()
  andInOk UMod a b w m x q ha hb le aih iha ihb he ()
  andInOk SDiv a b w m x q ha hb le aih iha ihb he ()
  andInOk SMod a b w m x q ha hb le aih iha ihb he ()
  andInOk UMulHi a b w m x q ha hb le aih iha ihb he hq = hiCase false UMulHi (λ W x y → refl) a b w m x q ha hb le iha ihb he hq
  andInOk SMulHi a b w m x q ha hb le aih iha ihb he hq = hiCase true SMulHi (λ W x y → refl) a b w m x q ha hb le iha ihb he hq
  andInOk (Fp _) a b w m x q ha hb le aih iha ihb he ()

  caseBinM : ∀ o a b w m x p → a ∶ w → b ∶ w → suc m ≤ bits w → IHD a w → IHD b w → AndIH a w →
             IM.eval (Bin o a b) ≡ just x → ∀ mq → andIn c (minI (+ suc m) (wB a)) o a b ≡ mq →
             HP.maybe (binC o HP.>>= BinBody o a b (+ suc m)) HM.Just mq ≡ HM.Just p → Ok (suc m) (mod2 (suc m) (+ x)) p
  caseBinM o a b w m x p ha hb le iha ihb aih he HM.Nothing eq hp =
    let (cb , ec , q1) = hbind (binC o) _ hp
    in binK o cb ec a b w m x p ha hb le iha ihb he q1
  caseBinM o a b w m x p ha hb le iha ihb aih he (HM.Just q) eq hp =
    subst (λ q2 → Ok (suc m) (mod2 (suc m) (+ x)) q2) (hjust hp)
      (andInOk o a b w m x q ha hb le aih iha ihb he
         (trans (cong (λ d → andIn c d o a b) (sym (trans (cong (λ u → minI (+ suc m) (wBits u)) (widthOf-sound ha)) (trans (cong (minI (+ suc m)) (wEq w)) (minLeL (suc m) (bits w) le))))) eq))

  caseBin : ∀ o a b w m x p → a ∶ w → b ∶ w → suc m ≤ bits w → IHD a w → IHD b w → AndIH a w →
            IM.eval (Bin o a b) ≡ just x → prD c (+ suc m) (Bin o a b) ≡ HM.Just p → Ok (suc m) (mod2 (suc m) (+ x)) p
  caseBin o a b w m x p ha hb le iha ihb aih he hp =
    caseBinM o a b w m x p ha hb le iha ihb aih he (andIn c (minI (+ suc m) (wB a)) o a b) refl hp


  -- ---------------------------------------------------------------------------
  -- Comparisons

  -- (unsigned: of the exact values)
  okLt2 : ∀ m va pa → Ok (suc m) va pa → va < 2 ^ suc m
  okLt2 m va pa oa = subst (λ v → v < 2 ^ suc m) (Ok.okLow oa) (mod2-< (suc m) (num (pt pa) (Ok.okX oa)))

  -- (an equality: of the signed numbers where both are, else of the exact values)
  relEq : ∀ m va vb pa pb → Ok (suc m) va pa → Ok (suc m) vb pb → ∀ s →
          Ok 1 (bool (va ℕ.≡ᵇ vb)) (relQ (+ suc j) (+ suc m) CEq s pa pb)
  relEq m va vb pa pb oa ob false =
    subst (λ b → Ok 1 (bool b) _) (eqb va vb)
          (relU-ok j1 CEq (λ x y → (x ℤ.≤ᵇ y) ∧ (y ℤ.≤ᵇ x)) (λ C x y → refl) (λ A B → refl) (λ A B → refl)
                   va vb _ _ (exact-ok j1 m va pa oa) (exact-ok j1 m vb pb ob))
  relEq m va vb pa pb oa ob true =
    subst (λ b → Ok 1 (bool b) _) (sgnEq (suc m) va vb (okLt2 m va pa oa) (okLt2 m vb pb ob))
          (relSgn2-ok CEq (λ x y → (x ℤ.≤ᵇ y) ∧ (y ℤ.≤ᵇ x)) (λ C x y → refl) (λ A B → refl) (λ A B → refl) m va vb pa pb oa ob)

  relNe : ∀ m va vb pa pb → Ok (suc m) va pa → Ok (suc m) vb pb → ∀ s →
          Ok 1 (bool (not (va ℕ.≡ᵇ vb))) (relQ (+ suc j) (+ suc m) CNe s pa pb)
  relNe m va vb pa pb oa ob false =
    subst (λ b → Ok 1 (bool (not b)) _) (eqb va vb)
          (relU-ok j1 CNe (λ x y → not ((x ℤ.≤ᵇ y) ∧ (y ℤ.≤ᵇ x))) (λ C x y → refl) (λ A B → refl) (λ A B → refl)
                   va vb _ _ (exact-ok j1 m va pa oa) (exact-ok j1 m vb pb ob))
  relNe m va vb pa pb oa ob true =
    subst (λ b → Ok 1 (bool (not b)) _) (sgnEq (suc m) va vb (okLt2 m va pa oa) (okLt2 m vb pb ob))
          (relSgn2-ok CNe (λ x y → not ((x ℤ.≤ᵇ y) ∧ (y ℤ.≤ᵇ x))) (λ C x y → refl) (λ A B → refl) (λ A B → refl) m va vb pa pb oa ob)

  relU : ∀ o cop → relC o ≡ HM.Just (cop HT., false) → ∀ m va vb pa pb → Ok (suc m) va pa → Ok (suc m) vb pb →
         ∀ r → IM.relOp o (suc m) va vb ≡ just r →
         Ok 1 (bool r) (relQ (+ suc j) (+ suc m) cop (eqS cop (+ suc m) pa pb) pa pb)
  relU Eq cop refl m va vb pa pb oa ob _ refl = relEq m va vb pa pb oa ob (eqS CEq (+ suc m) pa pb)
  relU Ne cop refl m va vb pa pb oa ob _ refl = relNe m va vb pa pb oa ob (eqS CNe (+ suc m) pa pb)
  relU ULt cop refl m va vb pa pb oa ob _ refl =
    relU-ok j1 CLt ℤ._<ᵇ_ (λ C x y → refl) (λ A B → refl) (λ A B → refl)
            va vb _ _ (exact-ok j1 m va pa oa) (exact-ok j1 m vb pb ob)
  relU UGt cop refl m va vb pa pb oa ob _ refl =
    relU-ok j1 CGt (λ x y → y ℤ.<ᵇ x) (λ C x y → refl) (λ A B → refl) (λ A B → refl)
            va vb _ _ (exact-ok j1 m va pa oa) (exact-ok j1 m vb pb ob)
  relU ULe cop refl m va vb pa pb oa ob _ refl =
    subst (λ b → Ok 1 (bool b) _) (leb va vb)
          (relU-ok j1 CLe ℤ._≤ᵇ_ (λ C x y → refl) (λ A B → refl) (λ A B → refl)
                   va vb _ _ (exact-ok j1 m va pa oa) (exact-ok j1 m vb pb ob))
  relU UGe cop refl m va vb pa pb oa ob _ refl =
    subst (λ b → Ok 1 (bool b) _) (leb vb va)
          (relU-ok j1 CGe (λ x y → y ℤ.≤ᵇ x) (λ C x y → refl) (λ A B → refl) (λ A B → refl)
                   va vb _ _ (exact-ok j1 m va pa oa) (exact-ok j1 m vb pb ob))
  relU Lt       cop () m va vb pa pb oa ob r q
  relU Gt       cop () m va vb pa pb oa ob r q
  relU Le       cop () m va vb pa pb oa ob r q
  relU Ge       cop () m va vb pa pb oa ob r q
  relU (FpIs _) cop () m va vb pa pb oa ob r q

  -- (signed: of the values as signed numbers of the width)
  relS : ∀ o cop → relC o ≡ HM.Just (cop HT., true) → ∀ m va vb pa pb → Ok (suc m) va pa → Ok (suc m) vb pb →
         ∀ r → IM.relOp o (suc m) va vb ≡ just r →
         Ok 1 (bool r) (truthP (+ suc j) (EBin cop (pe (sOp (+ suc j) (+ suc m) pa pb)) (pe (sOp (+ suc j) (+ suc m) pb pa))))
  relS Lt cop refl m va vb pa pb oa ob _ refl =
    relSgn2-ok CLt ℤ._<ᵇ_ (λ C x y → refl) (λ A B → refl) (λ A B → refl) m va vb pa pb oa ob
  relS Gt cop refl m va vb pa pb oa ob _ refl =
    relSgn2-ok CGt (λ x y → y ℤ.<ᵇ x) (λ C x y → refl) (λ A B → refl) (λ A B → refl) m va vb pa pb oa ob
  relS Le cop refl m va vb pa pb oa ob _ refl =
    relSgn2-ok CLe ℤ._≤ᵇ_ (λ C x y → refl) (λ A B → refl) (λ A B → refl) m va vb pa pb oa ob
  relS Ge cop refl m va vb pa pb oa ob _ refl =
    relSgn2-ok CGe (λ x y → y ℤ.≤ᵇ x) (λ C x y → refl) (λ A B → refl) (λ A B → refl) m va vb pa pb oa ob
  relS Eq       cop () m va vb pa pb oa ob r q
  relS Ne       cop () m va vb pa pb oa ob r q
  relS ULt      cop () m va vb pa pb oa ob r q
  relS UGt      cop () m va vb pa pb oa ob r q
  relS ULe      cop () m va vb pa pb oa ob r q
  relS UGe      cop () m va vb pa pb oa ob r q
  relS (FpIs _) cop () m va vb pa pb oa ob r q

  boolEq : ∀ b → bool b ≡ IM.bool b
  boolEq true  = refl
  boolEq false = refl

  -- (the IR's truths as the printer's)
  landEqB : ∀ b d → (if not b then just (IM.bool (not d)) else just 0) ≡ just (bool (if b then false else not d))
  landEqB true  d     = refl
  landEqB false true  = refl
  landEqB false false = refl

  lorEqB : ∀ b d → (if not b then just 1 else just (IM.bool (not d))) ≡ just (bool (if b then not d else true))
  lorEqB true  true  = refl
  lorEqB true  false = refl
  lorEqB false d     = refl

  -- (the printer's choice, by the sign and the width; no signed one-bit comparison)
  RelTail : (COp HT.× Bool) → W → P → P → HM.Maybe P
  RelTail os w pa pb = HP.if_then_else_ (HP.snd os HP.&& eqI (wBits w) (+ 1)) HM.Nothing
                                        (HM.Just (relP (+ suc j) (wBits w) (HP.fst os) (HP.snd os) pa pb))

  relAt : ∀ o os → relC o ≡ HM.Just os → ∀ w va vb pa pb → Ok (bits w) va pa → Ok (bits w) vb pb →
          ∀ r → IM.relOp o (bits w) va vb ≡ just r → ∀ p → RelTail os w pa pb ≡ HM.Just p → Ok 1 (bool r) p
  relAt o (cop HT., false) e W1  va vb pa pb oa ob r q p hp = subst (Ok 1 (bool r)) (hjust hp) (relU o cop e 0 va vb pa pb oa ob r q)
  relAt o (cop HT., false) e W8  va vb pa pb oa ob r q p hp = subst (Ok 1 (bool r)) (hjust hp) (relU o cop e 7 va vb pa pb oa ob r q)
  relAt o (cop HT., false) e W16 va vb pa pb oa ob r q p hp = subst (Ok 1 (bool r)) (hjust hp) (relU o cop e 15 va vb pa pb oa ob r q)
  relAt o (cop HT., false) e W32 va vb pa pb oa ob r q p hp = subst (Ok 1 (bool r)) (hjust hp) (relU o cop e 31 va vb pa pb oa ob r q)
  relAt o (cop HT., false) e W64 va vb pa pb oa ob r q p hp = subst (Ok 1 (bool r)) (hjust hp) (relU o cop e 63 va vb pa pb oa ob r q)
  relAt o (cop HT., true)  e W1  va vb pa pb oa ob r q p ()
  relAt o (cop HT., true)  e W8  va vb pa pb oa ob r q p hp = subst (Ok 1 (bool r)) (hjust hp) (relS o cop e 7 va vb pa pb oa ob r q)
  relAt o (cop HT., true)  e W16 va vb pa pb oa ob r q p hp = subst (Ok 1 (bool r)) (hjust hp) (relS o cop e 15 va vb pa pb oa ob r q)
  relAt o (cop HT., true)  e W32 va vb pa pb oa ob r q p hp = subst (Ok 1 (bool r)) (hjust hp) (relS o cop e 31 va vb pa pb oa ob r q)
  relAt o (cop HT., true)  e W64 va vb pa pb oa ob r q p hp = subst (Ok 1 (bool r)) (hjust hp) (relS o cop e 63 va vb pa pb oa ob r q)

  caseRel : ∀ o a b w x p → a ∶ w → b ∶ w →
            (∀ x p → IM.eval a ≡ just x → prE c a ≡ HM.Just p → Ok (bits w) x p) →
            (∀ x p → IM.eval b ≡ just x → prE c b ≡ HM.Just p → Ok (bits w) x p) →
            IM.eval (Rel o a b) ≡ just x → prE c (Rel o a b) ≡ HM.Just p → Ok 1 x p
  caseRel o a b w x p ha hb iha ihb he hp =
    let (va , ea , r1) = bind-just (IM.eval a) _ he
        (vb , eb , r2) = bind-just (IM.eval b) _ r1
        (r , er , br) = map-just IM.bool (IM.relOp o (bits (widthOf a)) va vb) r2
        (os , eo , q1) = hbind (relC o) _ hp
        (pa , epa , q2) = hbind (prE c a) _ q1
        (pb , epb , q3) = hbind (prD c (wB a) b) _ q2
    in subst (λ v → Ok 1 v p) (trans (boolEq r) br)
             (relAt o os eo w va vb pa pb (iha va pa ea epa) (ihb vb pb eb (subst (λ d → prD c d b ≡ HM.Just pb) (trans (cong wBits (widthOf-sound ha)) (sym (cong wBits (widthOf-sound hb)))) epb)) r
                    (subst (λ u → IM.relOp o (bits u) va vb ≡ just r) (widthOf-sound ha) er) p
                    (subst (λ u → RelTail os u pa pb ≡ HM.Just p) (widthOf-sound ha) q3))

  -- ---------------------------------------------------------------------------
  -- A shift's count


  -- ---------------------------------------------------------------------------
  -- Truths, widths and choices

  andV : ∀ b x pa pb va → Ok 1 va pa →
         (∀ x p → IM.eval b ≡ just x → prE c b ≡ HM.Just p → Ok 1 x p) → prE c b ≡ HM.Just pb →
         (if IM.nonzero va then map (λ y → IM.bool (IM.nonzero y)) (IM.eval b) else just 0) ≡ just x →
         Ok 1 x (truthP (+ suc j) (EBin CLAnd (pe (exactP (+ suc j) (+ 1) pa)) (pe (exactP (+ suc j) (+ 1) pb))))
  andV b x pa pb zero oa ihb epb r = subst (λ y → Ok 1 y _) (just-inj r) (land-0 j1 (exactP (+ suc j) (+ 1) pa) (exactP (+ suc j) (+ 1) pb) (exact-ok j1 0 0 pa oa))
  andV b x pa pb (suc a1) oa ihb epb r =
    let (vb , eb , ex) = map-just (λ y → IM.bool (IM.nonzero y)) (IM.eval b) r
    in subst (λ y → Ok 1 y _) (trans (boolEq _) ex)
             (land-s j1 a1 vb _ _ (exact-ok j1 0 (suc a1) pa oa) (exact-ok j1 0 vb pb (ihb vb pb eb epb)))

  orV : ∀ b x pa pb va → Ok 1 va pa →
        (∀ x p → IM.eval b ≡ just x → prE c b ≡ HM.Just p → Ok 1 x p) → prE c b ≡ HM.Just pb →
        (if IM.nonzero va then just 1 else map (λ y → IM.bool (IM.nonzero y)) (IM.eval b)) ≡ just x →
        Ok 1 x (truthP (+ suc j) (EBin CLOr (pe (exactP (+ suc j) (+ 1) pa)) (pe (exactP (+ suc j) (+ 1) pb))))
  orV b x pa pb zero oa ihb epb r =
    let (vb , eb , ex) = map-just (λ y → IM.bool (IM.nonzero y)) (IM.eval b) r
    in subst (λ y → Ok 1 y _) (trans (boolEq _) ex)
             (lor-0 j1 vb _ _ (exact-ok j1 0 0 pa oa) (exact-ok j1 0 vb pb (ihb vb pb eb epb)))
  orV b x pa pb (suc a1) oa ihb epb r = subst (λ y → Ok 1 y _) (just-inj r) (lor-s j1 a1 (exactP (+ suc j) (+ 1) pa) (exactP (+ suc j) (+ 1) pb) (exact-ok j1 0 (suc a1) pa oa))

  caseAnd : ∀ a b x p → a ∶ W1 → b ∶ W1 →
            (∀ x p → IM.eval a ≡ just x → prE c a ≡ HM.Just p → Ok 1 x p) →
            (∀ x p → IM.eval b ≡ just x → prE c b ≡ HM.Just p → Ok 1 x p) →
            IM.eval (Logic LAnd a b) ≡ just x → prE c (Logic LAnd a b) ≡ HM.Just p → Ok 1 x p
  caseAnd a b x p ha hb iha ihb he hp =
    let (pa , epa , q1) = hbind (prE c a) _ hp
        (pb , epb , q2) = hbind (prE c b) _ q1
        (va , ea , r1) = bind-just (IM.eval a) _ he
    in subst (Ok 1 x)
             (trans (cong₂ (λ u v → truthP (+ suc j) (EBin CLAnd (pe (exactP (+ suc j) (wBits u) pa)) (pe (exactP (+ suc j) (wBits v) pb))))
                           (sym (widthOf-sound ha)) (sym (widthOf-sound hb))) (hjust q2))
             (andV b x pa pb va (iha va pa ea epa) ihb epb r1)

  caseOr : ∀ a b x p → a ∶ W1 → b ∶ W1 →
           (∀ x p → IM.eval a ≡ just x → prE c a ≡ HM.Just p → Ok 1 x p) →
           (∀ x p → IM.eval b ≡ just x → prE c b ≡ HM.Just p → Ok 1 x p) →
           IM.eval (Logic LOr a b) ≡ just x → prE c (Logic LOr a b) ≡ HM.Just p → Ok 1 x p
  caseOr a b x p ha hb iha ihb he hp =
    let (pa , epa , q1) = hbind (prE c a) _ hp
        (pb , epb , q2) = hbind (prE c b) _ q1
        (va , ea , r1) = bind-just (IM.eval a) _ he
    in subst (Ok 1 x)
             (trans (cong₂ (λ u v → truthP (+ suc j) (EBin CLOr (pe (exactP (+ suc j) (wBits u) pa)) (pe (exactP (+ suc j) (wBits v) pb))))
                           (sym (widthOf-sound ha)) (sym (widthOf-sound hb))) (hjust q2))
             (orV b x pa pb va (iha va pa ea epa) ihb epb r1)

  caseNot : ∀ a x p → a ∶ W1 →
            (∀ x p → IM.eval a ≡ just x → prE c a ≡ HM.Just p → Ok 1 x p) →
            IM.eval (Not a) ≡ just x → prE c (Not a) ≡ HM.Just p → Ok 1 x p
  caseNot a x p ha iha he hp =
    let (pa , epa , q1) = hbind (prE c a) _ hp
        (va , ea , ex) = map-just (λ x → IM.bool (x ℕ.≡ᵇ 0)) (IM.eval a) he
    in subst₂ (Ok 1) (trans (boolEq (va ℕ.≡ᵇ 0)) ex)
              (trans (cong (λ u → truthP (+ suc j) (EUn CNot (pe (exactP (+ suc j) (wBits u) pa)))) (sym (widthOf-sound ha))) (hjust q1))
              (not-ok j1 va _ (exact-ok j1 0 va pa (iha va pa ea epa)))

  -- (a count over the n bits of a value: fw_clz and the others)
  bitCore : ∀ (f : ℤ → CUop) (g : ℕ → ℕ → ℕ) → (∀ w x → g w x ℕ.≤ w) →
            (∀ n e → CS.tyOf (EUn (f n) e) ≡ Ty false (+ 64)) →
            (∀ n e → CS.eval (EUn (f n) e) ≡ (CS.eval e >>= λ x → just (g ℤ.∣ n ∣ (cast (Ty false (+ 64)) (CS.tyOf e) x)))) →
            ∀ m va pa → suc m ≤ 64 → Ok (suc m) va pa → Ok (suc m) (g (suc m) va) (bitP f (+ suc j) (+ suc m) pa)
  bitCore f g gle tyE evE m va pa l64 oa =
    bit-ok f g gle tyE evE (+ suc m) (suc m) va (exactP (+ suc j) (+ suc m) pa) refl l64 (exact-ok j1 m va pa oa)

  bitW : ∀ (f : ℤ → CUop) (g : ℕ → ℕ → ℕ) → (∀ w x → g w x ℕ.≤ w) →
         (∀ n e → CS.tyOf (EUn (f n) e) ≡ Ty false (+ 64)) →
         (∀ n e → CS.eval (EUn (f n) e) ≡ (CS.eval e >>= λ x → just (g ℤ.∣ n ∣ (cast (Ty false (+ 64)) (CS.tyOf e) x)))) →
         ∀ w va pa → Ok (bits w) va pa → Ok (bits w) (g (bits w) va) (bitP f (+ suc j) (wBits w) pa)
  bitW f g gle tyE evE W1  va pa oa = bitCore f g gle tyE evE 0 va pa (≤ᵇ⇒≤ 1 64 tt) oa
  bitW f g gle tyE evE W8  va pa oa = bitCore f g gle tyE evE 7 va pa (≤ᵇ⇒≤ 8 64 tt) oa
  bitW f g gle tyE evE W16 va pa oa = bitCore f g gle tyE evE 15 va pa (≤ᵇ⇒≤ 16 64 tt) oa
  bitW f g gle tyE evE W32 va pa oa = bitCore f g gle tyE evE 31 va pa (≤ᵇ⇒≤ 32 64 tt) oa
  bitW f g gle tyE evE W64 va pa oa = bitCore f g gle tyE evE 63 va pa (≤ᵇ⇒≤ 64 64 tt) oa

  caseBitG : ∀ (f : ℤ → CUop) (g : ℕ → ℕ → ℕ) → (∀ w x → g w x ℕ.≤ w) →
             (∀ n e → CS.tyOf (EUn (f n) e) ≡ Ty false (+ 64)) →
             (∀ n e → CS.eval (EUn (f n) e) ≡ (CS.eval e >>= λ x → just (g ℤ.∣ n ∣ (cast (Ty false (+ 64)) (CS.tyOf e) x)))) →
             ∀ o a u w x p → (∀ n v → IM.unOp o n v ≡ just (g n v)) →
             (∀ x p → IM.eval a ≡ just x → prD c (wBits u) a ≡ HM.Just p → Ok (bits w) x p) → u ≡ w →
             (IM.eval a >>= IM.unOp o (bits u)) ≡ just x →
             (prD c (wBits u) a HP.>>= λ pa → HM.Just (bitP f (+ suc j) (wBits u) pa)) ≡ HM.Just p → Ok (bits w) x p
  caseBitG f g gle tyE evE o a u .u x p unE iha refl he hp =
    let (pa , epa , q1) = hbind (prD c (wBits u) a) _ hp
        (va , ea , ex) = bind-just (IM.eval a) (IM.unOp o (bits u)) he
    in subst₂ (Ok (bits u)) (just-inj (trans (sym (unE (bits u) va)) ex)) (hjust q1)
              (bitW f g gle tyE evE u va pa (iha va pa ea epa))

  -- (Sat32, by its helper: of the exact value)
  caseSat : ∀ a u w x p → (∀ x p → IM.eval a ≡ just x → prD c (wBits u) a ≡ HM.Just p → Ok (bits w) x p) → u ≡ w →
            (IM.eval a >>= IM.unOp Sat32 (bits u)) ≡ just x →
            (prD c (wBits u) a HP.>>= λ pa → HM.Just (satP (+ suc j) (wBits u) pa)) ≡ HM.Just p → Ok (bits w) x p
  caseSat a u .u x p iha refl he hp =
    let (pa , epa , q1) = hbind (prD c (wBits u) a) _ hp
        (va , ea , ex) = bind-just (IM.eval a) (IM.unOp Sat32 (bits u)) he
    in subst₂ (Ok (bits u)) (just-inj ex) (hjust q1) (satW j1 u va pa (iha va pa ea epa))

  -- (a zero extension, by the narrower width)
  zextAt : ∀ v w va pa → Ok (bits v) va pa → bits v ≤ bits w → Ok (bits w) va (exactP (+ suc j) (wBits v) pa)
  zextAt W1  w va pa o le = zext-ok (exact-ok j1 0 va pa o) (bits w) le
  zextAt W8  w va pa o le = zext-ok (exact-ok j1 7 va pa o) (bits w) le
  zextAt W16 w va pa o le = zext-ok (exact-ok j1 15 va pa o) (bits w) le
  zextAt W32 w va pa o le = zext-ok (exact-ok j1 31 va pa o) (bits w) le
  zextAt W64 w va pa o le = zext-ok (exact-ok j1 63 va pa o) (bits w) le

  -- (a sign extension: none of one bit)
  SExtTail : W → P → HM.Maybe P
  SExtTail v pa = HP.if_then_else_ (eqI (wBits v) (+ 1)) HM.Nothing (HM.Just (asSigned (+ suc j) (wBits v) pa))

  sextAt : ∀ v w va pa p → Ok (bits v) va pa → SExtTail v pa ≡ HM.Just p → Ok (bits w) (sext (bits v) (bits w) va) p
  sextAt W1  w va pa p o ()
  sextAt W8  w va pa p o hp = subst (Ok (bits w) _) (hjust hp) (sextAs-ok 7 pa o (bits w))
  sextAt W16 w va pa p o hp = subst (Ok (bits w) _) (hjust hp) (sextAs-ok 15 pa o (bits w))
  sextAt W32 w va pa p o hp = subst (Ok (bits w) _) (hjust hp) (sextAs-ok 31 pa o (bits w))
  sextAt W64 w va pa p o hp = subst (Ok (bits w) _) (hjust hp) (sextAs-ok 63 pa o (bits w))


  wPos : ∀ w → Σ ℕ (λ k → wBits w ≡ + k)
  wPos W1  = 1 , refl
  wPos W8  = 8 , refl
  wPos W16 = 16 , refl
  wPos W32 = 32 , refl
  wPos W64 = 64 , refl


  -- ---------------------------------------------------------------------------
  -- Widths at a demand

  leW : ∀ {a v} → a ∶ v → ∀ m → leI (+ suc m) (wB a) ≡ true → suc m ≤ bits v
  leW {a} {v} ha m e = le-T (suc m) (bits v) (subst (λ d → leI (+ suc m) d ≡ true) (trans (cong wBits (widthOf-sound ha)) (wEq v)) e)

  zV : ∀ v w a m x p → v <W w → a ∶ v → suc m ≤ bits w → IHD a v → IHF a v → IM.eval a ≡ just x →
       ∀ bb → leI (+ suc m) (wB a) ≡ bb →
       (HP.if bb then prD c (+ suc m) a else (prD c (wB a) a HP.>>= λ pa → HM.Just (exactP (+ suc j) (wB a) pa))) ≡ HM.Just p →
       Ok (suc m) (mod2 (suc m) (+ x)) p
  zV v w a m x p lt ha le iha ihf he true  e hp = iha m (leW ha m e) x p he hp
  zV v w a m x p lt ha le iha ihf he false e hp =
    let (pa , epa , q1) = hbind (prD c (wB a) a) _ hp
    in trunc-ok (subst (Ok (bits w) x) (trans (cong (λ u → exactP (+ suc j) (wBits u) pa) (sym (widthOf-sound ha))) (hjust q1))
                       (zextAt v w x pa (ihf x pa he epa) (<⇒≤ (<W-bits lt))))
                (suc m) le

  caseZExt : ∀ v w a m x p → v <W w → a ∶ v → suc m ≤ bits w → IHD a v → IHF a v →
             IM.eval (ZExt w a) ≡ just x → prD c (+ suc m) (ZExt w a) ≡ HM.Just p → Ok (suc m) (mod2 (suc m) (+ x)) p
  caseZExt v w a m x p lt ha le iha ihf he hp = zV v w a m x p lt ha le iha ihf he (leI (+ suc m) (wB a)) refl hp

  caseTrunc : ∀ v w a m x p → w <W v → a ∶ v → suc m ≤ bits w → IHD a v →
              IM.eval (Trunc w a) ≡ just x → prD c (+ suc m) (Trunc w a) ≡ HM.Just p → Ok (suc m) (mod2 (suc m) (+ x)) p
  caseTrunc v w a m x p lt ha le iha he hp =
    let (va , ea , ex) = map-just (trunc (bits (widthOf a)) (bits w)) (IM.eval a) he
    in subst (λ y → Ok (suc m) y p) (trans (sym (mod2-mod2ℤ le (+ va))) (cong (λ t → mod2 (suc m) (+ t)) ex))
             (iha m (≤-trans le (<⇒≤ (<W-bits lt))) va p ea hp)

  sV : ∀ v w a m va x p → a ∶ v → suc m ≤ bits w → IHD a v → IHF a v → IM.eval a ≡ just va → sext (bits v) (bits w) va ≡ x →
       ∀ bb → leI (+ suc m) (wB a) ≡ bb →
       (HP.if bb then prD c (+ suc m) a
        else (prD c (wB a) a HP.>>= λ pa → HP.if eqI (wB a) (+ 1) then HM.Nothing else HM.Just (asSigned (+ suc j) (wB a) pa))) ≡ HM.Just p →
       Ok (suc m) (mod2 (suc m) (+ x)) p
  sV v w a m va x p ha le iha ihf ea ex true  e hp =
    subst (λ y → Ok (suc m) y p)
          (trans (sym (mod2-signed (leW ha m e) va)) (trans (sym (mod2-mod2ℤ le (signed (bits v) va))) (cong (λ t → mod2 (suc m) (+ t)) ex)))
          (iha m (leW ha m e) va p ea hp)
  sV v w a m va x p ha le iha ihf ea ex false e hp =
    let (pa , epa , q1) = hbind (prD c (wB a) a) _ hp
    in trunc-ok (subst (λ y → Ok (bits w) y p) ex
                       (sextAt v w va pa p (ihf va pa ea epa) (subst (λ u → SExtTail u pa ≡ HM.Just p) (widthOf-sound ha) q1)))
                (suc m) le

  caseSExt : ∀ v w a m x p → a ∶ v → suc m ≤ bits w → IHD a v → IHF a v →
             IM.eval (SExt w a) ≡ just x → prD c (+ suc m) (SExt w a) ≡ HM.Just p → Ok (suc m) (mod2 (suc m) (+ x)) p
  caseSExt v w a m x p ha le iha ihf he hp =
    let (va , ea , ex) = map-just (sext (bits (widthOf a)) (bits w)) (IM.eval a) he
    in sV v w a m va x p ha le iha ihf ea (trans (cong (λ u → sext (bits u) (bits w) va) (sym (widthOf-sound ha))) ex)
          (leI (+ suc m) (wB a)) refl hp

  -- ---------------------------------------------------------------------------
  -- -x and ~x at a demand

  negV : ∀ m W va x → suc m ≤ W → just (neg W va) ≡ just x → mod2 (suc m) (ℤ.- (+ mod2 (suc m) (+ va))) ≡ mod2 (suc m) (+ x)
  negV m W va _ le refl = trans (negCut (suc m) va) (sym (mod2-mod2ℤ le (ℤ.- (+ va))))

  invV : ∀ m W va x → suc m ≤ W → just (inv W va) ≡ just x → mod2 (suc m) (ℤ.- (+ mod2 (suc m) (+ va)) ℤ.- + 1) ≡ mod2 (suc m) (+ x)
  invV m W va _ le refl = trans (invCut (suc m) va) (sym (mod2-mod2ℤ le (ℤ.- (+ va) ℤ.- + 1)))

  caseNeg : ∀ a w m x p → a ∶ w → suc m ≤ bits w → IHD a w →
            IM.eval (Un Neg a) ≡ just x → prD c (+ suc m) (Un Neg a) ≡ HM.Just p → Ok (suc m) (mod2 (suc m) (+ x)) p
  caseNeg a w m x p ha le iha he hp =
    let (va , ea , r1) = bind-just (IM.eval a) _ he
        (pa , epa , q1) = hbind (prD c (+ suc m) a) _ hp
    in subst₂ (Ok (suc m)) (negV m (bits w) va x le (subst (λ u → IM.unOp Neg (bits u) va ≡ just x) (widthOf-sound ha) r1)) (hjust q1)
              (negP-ok pa (iha m le va pa ea epa) (≤-trans le (bits≤64 w)))

  caseInv : ∀ a w m x p → a ∶ w → suc m ≤ bits w → IHD a w →
            IM.eval (Un Inv a) ≡ just x → prD c (+ suc m) (Un Inv a) ≡ HM.Just p → Ok (suc m) (mod2 (suc m) (+ x)) p
  caseInv a w m x p ha le iha he hp =
    let (va , ea , r1) = bind-just (IM.eval a) _ he
        (pa , epa , q1) = hbind (prD c (+ suc m) a) _ hp
    in subst₂ (Ok (suc m)) (invV m (bits w) va x le (subst (λ u → IM.unOp Inv (bits u) va ≡ just x) (widthOf-sound ha) r1)) (hjust q1)
              (invP-ok pa (iha m le va pa ea epa) (≤-trans le (bits≤64 w)))

  -- (a choice, by the condition's width, at the demand nd)
  SelP : W → ℤ → P → P → P → P
  SelP u nd px pa pb = selP (+ suc j) nd (wBits u) px pa pb

  -- (a value below 2^a or 2^b is below 2^ of the larger)
  bmL : ∀ ka kb u → Bound false (+ ka) (+ u) → ∀ t → (+ ka ℤ.≤ᵇ + kb) ≡ t → Bound false (if t then + kb else + ka) (+ u)
  bmL ka kb u h true  e = T-true (u ℕ.<ᵇ 2 ^ kb) (<⇒<ᵇ (<-≤-trans (lt-T u (2 ^ ka) (∧-r h)) (^-monoʳ-≤ 2 (≤ᵇ⇒≤ ka kb (subst T (sym e) tt)))))
  bmL ka kb u h false e = h

  bmR : ∀ ka kb u → Bound false (+ kb) (+ u) → ∀ t → (+ ka ℤ.≤ᵇ + kb) ≡ t → Bound false (if t then + kb else + ka) (+ u)
  bmR ka kb u h true  e = h
  bmR ka kb u h false e = T-true (u ℕ.<ᵇ 2 ^ ka) (<⇒<ᵇ (<-≤-trans (lt-T u (2 ^ kb) (∧-r h)) (^-monoʳ-≤ 2 (<⇒≤ (gtF ka kb e)))))

  mpos : ∀ ka kb t → (+ ka ℤ.≤ᵇ + kb) ≡ t → Σ ℕ (λ k → (if t then + kb else + ka) ≡ + k)
  mpos ka kb true  e = kb , refl
  mpos ka kb false e = ka , refl

  mposP : ∀ X Y → Σ ℕ (λ k → X ≡ + k) → Σ ℕ (λ k → Y ≡ + k) → Σ ℕ (λ k → maxI X Y ≡ + k)
  mposP .(+ ka) .(+ kb) (ka , refl) (kb , refl) = mpos ka kb _ refl

  -- (the larger bound of two printed operands, as the type says)
  maxB : ∀ X Y u → Σ ℕ (λ k → X ≡ + k) → Σ ℕ (λ k → Y ≡ + k) → (Bound false X (+ u) ⊎ Bound false Y (+ u)) →
         Bound false (maxI X Y) (+ u) ⊗ Σ ℕ (λ k → maxI X Y ≡ + k)
  maxB .(+ ka) .(+ kb) u (ka , refl) (kb , refl) (inj₁ h) = bmL ka kb u h _ refl , mpos ka kb _ refl
  maxB .(+ ka) .(+ kb) u (ka , refl) (kb , refl) (inj₂ h) = bmR ka kb u h _ refl , mpos ka kb _ refl

  -- ---------------------------------------------------------------------------
  -- Shifts by a constant count below the width

  hifJ : ∀ {A : Set} b (x : A) p → HP.if_then_else_ b (HM.Just x) HM.Nothing ≡ HM.Just p → (b ≡ true) ⊗ (x ≡ p)
  hifJ true  x p e = refl , hjust e
  hifJ false x p ()

  hifM : ∀ {A : Set} b (m : HM.Maybe A) p → HP.if_then_else_ b m HM.Nothing ≡ HM.Just p → (b ≡ true) ⊗ (m ≡ HM.Just p)
  hifM true  m p e = refl , e
  hifM false m p ()

  ltW : ∀ w n → ltI (+ n) (wBits w) ≡ (n ℕ.<ᵇ bits w)
  ltW W1  n = refl
  ltW W8  n = refl
  ltW W16 n = refl
  ltW W32 n = refl
  ltW W64 n = refl

  Tt : ∀ {b} → T b → b ≡ true
  Tt {true} _ = refl


  SHLP : W → ℕ → P → P
  SHLP w n pa = shlP (+ suc j) (wBits w) (+ n) pa


  cnt< : ∀ w n → ltI (+ n) (wBits w) ≡ true → n < bits w
  cnt< w n e = <ᵇ⇒< n (bits w) (T≡ _ (trans (sym (ltW w n)) e))

  -- (the count's literal fits int: below 64, int of 7 bits or more)
  cntJ : ∀ w n → n < bits w → n < 2 ^ j
  cntJ w n h = <-≤-trans (<-≤-trans h (bits≤64 w)) (^-monoʳ-≤ 2 j6)

  shlV : ∀ w2 v n → n < w2 → shl w2 v n ≡ mod2 w2 (+ v ℤ.* + (2 ^ n))
  shlV w2 v n h = trans (cong (λ b → if b then mod2 w2 (+ (v ℕ.* 2 ^ n)) else 0) (Tt (<⇒<ᵇ h)))
                        (cong (mod2 w2) (ℤP.pos-* v (2 ^ n)))

  shrV : ∀ w2 v n → n < w2 → shr w2 v n ≡ shiftRℕ v n
  shrV w2 v n h = cong (λ b → if b then shiftRℕ v n else 0) (Tt (<⇒<ᵇ h))

  sarV : ∀ w2 v n → n < w2 → sar w2 v n ≡ mod2 w2 (shiftRℤ (signed w2 v) n)
  sarV w2 v n h = cong (λ kk → mod2 w2 (shiftRℤ (signed w2 v) kk)) (cong (λ b → if b then n else w2) (Tt (<⇒<ᵇ h)))

  -- (converted to the type of the shift, unless the operand has it)
  shlT : ∀ w n va pa → n < bits w → Ok (bits w) va pa → ∀ t → sameTy (pt pa) (wideTy (wBits w)) ≡ t →
         Ok (bits w) (mod2 (bits w) (+ va ℤ.* + (2 ^ n)))
            (HP.if t then MkP (EBin CShl (pe pa) (ELit (+ n) (Ty true (+ suc j)))) (wideTy (wBits w)) false (tbits (wideTy (wBits w)))
             else MkP (EBin CShl (ECast (wideTy (wBits w)) (pe pa)) (ELit (+ n) (Ty true (+ suc j)))) (wideTy (wBits w)) false (tbits (wideTy (wBits w))))
  shlT W1  n va pa h o false e = ModU.shl-ok 32 pT32 (false , 31 , refl) (bits W1) va pa n (≤ᵇ⇒≤ 1 32 tt) h (cntJ W1 n h) o
  shlT W8  n va pa h o false e = ModU.shl-ok 32 pT32 (false , 31 , refl) (bits W8) va pa n (≤ᵇ⇒≤ 8 32 tt) h (cntJ W8 n h) o
  shlT W16 n va pa h o false e = ModU.shl-ok 32 pT32 (false , 31 , refl) (bits W16) va pa n (≤ᵇ⇒≤ 16 32 tt) h (cntJ W16 n h) o
  shlT W32 n va pa h o false e = ModU.shl-ok 32 pT32 (false , 31 , refl) (bits W32) va pa n (≤ᵇ⇒≤ 32 32 tt) h (cntJ W32 n h) o
  shlT W64 n va pa h o false e = ModU.shl-ok 64 pT64 (false , 63 , refl) (bits W64) va pa n (≤ᵇ⇒≤ 64 64 tt) h (cntJ W64 n h) o
  shlT W1  n va pa h o true e = ModU.shl-okS 32 pT32 (false , 31 , refl) (bits W1) va pa n (≤ᵇ⇒≤ 1 32 tt) h (cntJ W1 n h) o (sameEq (pt pa) _ (Ok.okSh o) (false , 31 , refl) e)
  shlT W8  n va pa h o true e = ModU.shl-okS 32 pT32 (false , 31 , refl) (bits W8) va pa n (≤ᵇ⇒≤ 8 32 tt) h (cntJ W8 n h) o (sameEq (pt pa) _ (Ok.okSh o) (false , 31 , refl) e)
  shlT W16 n va pa h o true e = ModU.shl-okS 32 pT32 (false , 31 , refl) (bits W16) va pa n (≤ᵇ⇒≤ 16 32 tt) h (cntJ W16 n h) o (sameEq (pt pa) _ (Ok.okSh o) (false , 31 , refl) e)
  shlT W32 n va pa h o true e = ModU.shl-okS 32 pT32 (false , 31 , refl) (bits W32) va pa n (≤ᵇ⇒≤ 32 32 tt) h (cntJ W32 n h) o (sameEq (pt pa) _ (Ok.okSh o) (false , 31 , refl) e)
  shlT W64 n va pa h o true e = ModU.shl-okS 64 pT64 (false , 63 , refl) (bits W64) va pa n (≤ᵇ⇒≤ 64 64 tt) h (cntJ W64 n h) o (sameEq (pt pa) _ (Ok.okSh o) (false , 63 , refl) e)

  shlAt : ∀ w n va pa → n < bits w → Ok (bits w) va pa →
          Ok (bits w) (mod2 (bits w) (+ va ℤ.* + (2 ^ n))) (SHLP w n pa)
  shlAt w n va pa h o = shlT w n va pa h o _ refl

  shrW : ∀ m va pa n → n < suc m → suc m ≤ 64 → Ok (suc m) va pa → Ok (suc m) (shiftRℕ va n) (shrK (+ suc j) (+ n) (exactP (+ suc j) (+ suc m) pa))
  shrW m va pa n h l64 o =
    ShrK.res (exactP (+ suc j) (+ suc m) pa) (exact-ok j1 m va pa o) (proj₁ (exNF (suc m) pa (okSt o)))
             (proj₁ (proj₂ (exNF (suc m) pa (okSt o)))) (proj₁ (proj₂ (proj₂ (exNF (suc m) pa (okSt o))))) (proj₂ (proj₂ (proj₂ (exNF (suc m) pa (okSt o)))))
             l64 n h

  shiftAt : ∀ o w n va pa p → Ok (bits w) va pa → shiftP (+ suc j) o (wBits w) (+ n) pa ≡ HM.Just p →
            Ok (bits w) (IM.shOp o (bits w) va n) p
  shiftAt Shl w n va pa p o hp =
    let (b , xp) = hifJ _ _ p hp
        h = cnt< w n b
    in subst₂ (Ok (bits w)) (sym (shlV (bits w) va n h)) xp (shlAt w n va pa h o)
  shiftAt Shr W1 n va pa p o hp =
    let (b , xp) = hifJ (leI (+ 0) (+ n) HP.&& ltI (+ n) (wBits W1)) _ p hp
    in subst₂ (Ok 1) (sym (shrV 1 va n (cnt< W1 n b))) xp (shrW 0 va pa n (cnt< W1 n b) (bits≤64 W1) o)
  shiftAt Shr W8 n va pa p o hp =
    let (b , xp) = hifJ (leI (+ 0) (+ n) HP.&& ltI (+ n) (wBits W8)) _ p hp
    in subst₂ (Ok 8) (sym (shrV 8 va n (cnt< W8 n b))) xp (shrW 7 va pa n (cnt< W8 n b) (bits≤64 W8) o)
  shiftAt Shr W16 n va pa p o hp =
    let (b , xp) = hifJ (leI (+ 0) (+ n) HP.&& ltI (+ n) (wBits W16)) _ p hp
    in subst₂ (Ok 16) (sym (shrV 16 va n (cnt< W16 n b))) xp (shrW 15 va pa n (cnt< W16 n b) (bits≤64 W16) o)
  shiftAt Shr W32 n va pa p o hp =
    let (b , xp) = hifJ (leI (+ 0) (+ n) HP.&& ltI (+ n) (wBits W32)) _ p hp
    in subst₂ (Ok 32) (sym (shrV 32 va n (cnt< W32 n b))) xp (shrW 31 va pa n (cnt< W32 n b) (bits≤64 W32) o)
  shiftAt Shr W64 n va pa p o hp =
    let (b , xp) = hifJ (leI (+ 0) (+ n) HP.&& ltI (+ n) (wBits W64)) _ p hp
    in subst₂ (Ok 64) (sym (shrV 64 va n (cnt< W64 n b))) xp (shrW 63 va pa n (cnt< W64 n b) (bits≤64 W64) o)
  shiftAt Sar W1  n va pa p o ()
  shiftAt Sar W8 n va pa p o hp =
    let (b , xp) = hifJ (HP.not (eqI (wBits W8) (+ 1)) HP.&& (leI (+ 0) (+ n) HP.&& ltI (+ n) (wBits W8))) _ p hp
        h = cnt< W8 n b
    in subst₂ (Ok 8) (sym (sarV 8 va n h)) xp (sarAs-ok 7 pa o n h (cntJ W8 n h))
  shiftAt Sar W16 n va pa p o hp =
    let (b , xp) = hifJ (HP.not (eqI (wBits W16) (+ 1)) HP.&& (leI (+ 0) (+ n) HP.&& ltI (+ n) (wBits W16))) _ p hp
        h = cnt< W16 n b
    in subst₂ (Ok 16) (sym (sarV 16 va n h)) xp (sarAs-ok 15 pa o n h (cntJ W16 n h))
  shiftAt Sar W32 n va pa p o hp =
    let (b , xp) = hifJ (HP.not (eqI (wBits W32) (+ 1)) HP.&& (leI (+ 0) (+ n) HP.&& ltI (+ n) (wBits W32))) _ p hp
        h = cnt< W32 n b
    in subst₂ (Ok 32) (sym (sarV 32 va n h)) xp (sarAs-ok 31 pa o n h (cntJ W32 n h))
  shiftAt Sar W64 n va pa p o hp =
    let (b , xp) = hifJ (HP.not (eqI (wBits W64) (+ 1)) HP.&& (leI (+ 0) (+ n) HP.&& ltI (+ n) (wBits W64))) _ p hp
        h = cnt< W64 n b
    in subst₂ (Ok 64) (sym (sarV 64 va n h)) xp (sarAs-ok 63 pa o n h (cntJ W64 n h))

  -- ---------------------------------------------------------------------------
  -- What the printer prints has its type, shape and width (no run needed)

  divTyB : ∀ o co → binC o ≡ HM.Just (co HT., (true HT., false)) → ∀ A B → CS.tyBin co A B ≡ common A B
  divTyB UDiv co refl A B = refl
  divTyB UMod co refl A B = refl
  divTyB Add    co () A B
  divTyB Sub    co () A B
  divTyB Mul    co () A B
  divTyB And    co () A B
  divTyB Or     co () A B
  divTyB Xor    co () A B
  divTyB SDiv   co () A B
  divTyB SMod   co () A B
  divTyB UMulHi co () A B
  divTyB SMulHi co () A B
  divTyB (Fp _) co () A B

  divSt : ∀ o co → binC o ≡ HM.Just (co HT., (true HT., false)) → ∀ w pa pb → Static pa → Static pb → Static (divP co (+ suc j) (wBits w) pa pb)
  divSt o co e w pa pb sa sb =
    subst (λ d → Static (divP co (+ suc j) d pa pb)) (sym (proj₁ (proj₂ (wS w)))) (divPSt co (divTyB o co e) (proj₁ (wS w)) pa pb sa sb)

  sdivStM : ∀ co → (∀ A B → CS.tyBin co A B ≡ common A B) → ∀ m (ea eb : CE) →
            Static (MkP (EBin co (ECast (Ty true (+ suc m)) ea) (ECast (Ty true (+ suc m)) eb))
                        (promote (+ suc j) (Ty true (+ suc m))) true (tbits (promote (+ suc j) (Ty true (+ suc m)))))
  sdivStM co tb m ea eb =
    st (trans (tb _ _) (trans (commonSame (prom (suc j) (Ty true (+ suc m))) (subst Shape (promote-eq j true (suc m)) (promote-sh j true m)))
              (sym (promote-eq j true (suc m)))))
       (promote-sh j true m)
       (suc (proj₁ (proj₂ (promote-sh j true m))) , cong tbits (proj₂ (proj₂ (promote-sh j true m))))

  sdSt : ∀ o co → binC o ≡ HM.Just (co HT., (true HT., true)) → ∀ w pa pb p → binP (+ suc j) (co HT., (true HT., true)) (wBits w) pa pb ≡ HM.Just p → Static p
  sdSt SDiv co refl W1  pa pb p ()
  sdSt SDiv co refl W8  pa pb p hp = subst Static (hjust hp) (sdivStM CDiv (λ A B → refl) 7 (pe pa) (pe pb))
  sdSt SDiv co refl W16 pa pb p hp = subst Static (hjust hp) (sdivStM CDiv (λ A B → refl) 15 (pe pa) (pe pb))
  sdSt SDiv co refl W32 pa pb p hp = subst Static (hjust hp) (sdivStM CDiv (λ A B → refl) 31 (pe pa) (pe pb))
  sdSt SDiv co refl W64 pa pb p hp = subst Static (hjust hp) (sdivStM CDiv (λ A B → refl) 63 (pe pa) (pe pb))
  sdSt Add co () w pa pb p hp
  sdSt Sub co () w pa pb p hp
  sdSt Mul co () w pa pb p hp
  sdSt And co () w pa pb p hp
  sdSt Or co () w pa pb p hp
  sdSt Xor co () w pa pb p hp
  sdSt UDiv co () w pa pb p hp
  sdSt UMod co () w pa pb p hp
  sdSt SMod co refl W1  pa pb p ()
  sdSt SMod co refl W8  pa pb p hp = subst Static (hjust hp) (sdivStM CMod (λ A B → refl) 7 (pe pa) (pe pb))
  sdSt SMod co refl W16 pa pb p hp = subst Static (hjust hp) (sdivStM CMod (λ A B → refl) 15 (pe pa) (pe pb))
  sdSt SMod co refl W32 pa pb p hp = subst Static (hjust hp) (sdivStM CMod (λ A B → refl) 31 (pe pa) (pe pb))
  sdSt SMod co refl W64 pa pb p hp = subst Static (hjust hp) (sdivStM CMod (λ A B → refl) 63 (pe pa) (pe pb))
  sdSt UMulHi co () w pa pb p hp
  sdSt SMulHi co () w pa pb p hp
  sdSt (Fp _) co () w pa pb p hp

  -- (a truth: int)
  intSt : ∀ (e : CE) → CS.tyOf e ≡ INT → Static (truthP (+ suc j) e)
  intSt e ty = st ty (true , j , refl) (1 , refl)

  cmpTy : ∀ o cop sg → relC o ≡ HM.Just (cop HT., sg) → ∀ A B → CS.tyBin cop A B ≡ INT
  cmpTy Eq  cop sg refl A B = refl
  cmpTy Ne  cop sg refl A B = refl
  cmpTy Lt  cop sg refl A B = refl
  cmpTy Gt  cop sg refl A B = refl
  cmpTy Le  cop sg refl A B = refl
  cmpTy Ge  cop sg refl A B = refl
  cmpTy ULt cop sg refl A B = refl
  cmpTy UGt cop sg refl A B = refl
  cmpTy ULe cop sg refl A B = refl
  cmpTy UGe cop sg refl A B = refl
  cmpTy (FpIs _) cop sg () A B

  relSt : ∀ o os → relC o ≡ HM.Just os → ∀ w pa pb p → RelTail os w pa pb ≡ HM.Just p → Static p
  relSt o (cop HT., false) e w   pa pb p hp = subst Static (hjust hp) (intSt _ (cmpTy o cop false e _ _))
  relSt o (cop HT., true)  e W1  pa pb p ()
  relSt o (cop HT., true)  e W8  pa pb p hp = subst Static (hjust hp) (intSt _ (cmpTy o cop true e _ _))
  relSt o (cop HT., true)  e W16 pa pb p hp = subst Static (hjust hp) (intSt _ (cmpTy o cop true e _ _))
  relSt o (cop HT., true)  e W32 pa pb p hp = subst Static (hjust hp) (intSt _ (cmpTy o cop true e _ _))
  relSt o (cop HT., true)  e W64 pa pb p hp = subst Static (hjust hp) (intSt _ (cmpTy o cop true e _ _))

  -- (a shift: the left operand's type)
  shStM : ∀ co m (ea eb : CE) k → (∀ A B → CS.tyBin co A B ≡ A) → prom (suc j) (TS m) ≡ TS m → k ≤ suc m →
          Static (MkP (EBin co (ECast (TS m) ea) eb) (TS m) false (+ k))
  shStM co m ea eb k tb pT le = st (trans (tb _ _) pT) (false , m , refl) (k , refl)

  -- (x << k, x converted unless of the type already)
  shlStT : ∀ m pa (eb : CE) k → prom (suc j) (TS m) ≡ TS m → k ≤ suc m → Static pa → ∀ t → sameTy (pt pa) (TS m) ≡ t →
           Static (HP.if t then MkP (EBin CShl (pe pa) eb) (TS m) false (+ k) else MkP (EBin CShl (ECast (TS m) (pe pa)) eb) (TS m) false (+ k))
  shlStT m pa eb k pT le sa false e = shStM CShl m (pe pa) eb k (λ A B → refl) pT le
  shlStT m pa eb k pT le sa true  e =
    st (trans (Static.stTy sa) (sameEq (pt pa) (TS m) (Static.stSh sa) (false , m , refl) e)) (false , m , refl) (k , refl)

  -- (an exact value of a width)
  exSt : ∀ v pa → Static pa → Static (exactP (+ suc j) (wBits v) pa)
  exSt W1  pa sa = exactSt 0 pa sa
  exSt W8  pa sa = exactSt 7 pa sa
  exSt W16 pa sa = exactSt 15 pa sa
  exSt W32 pa sa = exactSt 31 pa sa
  exSt W64 pa sa = exactSt 63 pa sa

  shiftSt : ∀ o w k pa p → Static pa → shiftP (+ suc j) o (wBits w) k pa ≡ HM.Just p → Static p
  shiftSt Shl W1  k pa p sa hp = subst Static (proj₂ (hifJ (leI (+ 0) k HP.&& ltI k (wBits W1)) _ p hp)) (shlStT 31 pa (ELit k (Ty true (+ suc j))) 32 pT32 (≤ᵇ⇒≤ 32 32 tt) sa _ refl)
  shiftSt Shl W8  k pa p sa hp = subst Static (proj₂ (hifJ (leI (+ 0) k HP.&& ltI k (wBits W8)) _ p hp)) (shlStT 31 pa (ELit k (Ty true (+ suc j))) 32 pT32 (≤ᵇ⇒≤ 32 32 tt) sa _ refl)
  shiftSt Shl W16 k pa p sa hp = subst Static (proj₂ (hifJ (leI (+ 0) k HP.&& ltI k (wBits W16)) _ p hp)) (shlStT 31 pa (ELit k (Ty true (+ suc j))) 32 pT32 (≤ᵇ⇒≤ 32 32 tt) sa _ refl)
  shiftSt Shl W32 k pa p sa hp = subst Static (proj₂ (hifJ (leI (+ 0) k HP.&& ltI k (wBits W32)) _ p hp)) (shlStT 31 pa (ELit k (Ty true (+ suc j))) 32 pT32 (≤ᵇ⇒≤ 32 32 tt) sa _ refl)
  shiftSt Shl W64 k pa p sa hp = subst Static (proj₂ (hifJ (leI (+ 0) k HP.&& ltI k (wBits W64)) _ p hp)) (shlStT 63 pa (ELit k (Ty true (+ suc j))) 64 pT64 (≤ᵇ⇒≤ 64 64 tt) sa _ refl)
  shiftSt Shr w (+ K) pa p sa hp = subst Static (proj₂ (hifJ (leI (+ 0) (+ K) HP.&& ltI (+ K) (wBits w)) _ p hp)) (shrKSt K (exactP (+ suc j) (wBits w) pa) (exSt w pa sa))
  shiftSt Shr W1  -[1+ K ] pa p sa ()
  shiftSt Shr W8  -[1+ K ] pa p sa ()
  shiftSt Shr W16 -[1+ K ] pa p sa ()
  shiftSt Shr W32 -[1+ K ] pa p sa ()
  shiftSt Shr W64 -[1+ K ] pa p sa ()
  shiftSt Sar W1  k pa p sa ()
  shiftSt Sar W8  (+ K) pa p sa hp = subst Static (proj₂ (hifJ (HP.not (eqI (wBits W8) (+ 1)) HP.&& (leI (+ 0) (+ K) HP.&& ltI (+ K) (wBits W8))) _ p hp)) (sarSt 7 K pa sa)
  shiftSt Sar W16 (+ K) pa p sa hp = subst Static (proj₂ (hifJ (HP.not (eqI (wBits W16) (+ 1)) HP.&& (leI (+ 0) (+ K) HP.&& ltI (+ K) (wBits W16))) _ p hp)) (sarSt 15 K pa sa)
  shiftSt Sar W32 (+ K) pa p sa hp = subst Static (proj₂ (hifJ (HP.not (eqI (wBits W32) (+ 1)) HP.&& (leI (+ 0) (+ K) HP.&& ltI (+ K) (wBits W32))) _ p hp)) (sarSt 31 K pa sa)
  shiftSt Sar W64 (+ K) pa p sa hp = subst Static (proj₂ (hifJ (HP.not (eqI (wBits W64) (+ 1)) HP.&& (leI (+ 0) (+ K) HP.&& ltI (+ K) (wBits W64))) _ p hp)) (sarSt 63 K pa sa)
  shiftSt Sar W8  -[1+ K ] pa p sa ()
  shiftSt Sar W16 -[1+ K ] pa p sa ()
  shiftSt Sar W32 -[1+ K ] pa p sa ()
  shiftSt Sar W64 -[1+ K ] pa p sa ()


  sarStB : ∀ m (e B : CE) →
           Static (MkP (EBin CShr (ECast (Ty true (+ suc m)) e) B)
                       (promote (+ suc j) (Ty true (+ suc m))) true (tbits (promote (+ suc j) (Ty true (+ suc m)))))
  sarStB m e B = st (sym (promote-eq j true (suc m))) (promote-sh j true m)
                    (suc (proj₁ (proj₂ (promote-sh j true m))) , cong tbits (proj₂ (proj₂ (promote-sh j true m))))

  varSt : ∀ o w B pa p → shiftB (+ suc j) o (wBits w) B pa ≡ HM.Just p → Static p
  varSt Shl W1 B pa p hp = subst Static (hjust hp) (shStM CShl 31 (pe pa) B 32 (λ A B2 → refl) pT32 (≤ᵇ⇒≤ 32 32 tt))
  varSt Shl W8 B pa p hp = subst Static (hjust hp) (shStM CShl 31 (pe pa) B 32 (λ A B2 → refl) pT32 (≤ᵇ⇒≤ 32 32 tt))
  varSt Shl W16 B pa p hp = subst Static (hjust hp) (shStM CShl 31 (pe pa) B 32 (λ A B2 → refl) pT32 (≤ᵇ⇒≤ 32 32 tt))
  varSt Shl W32 B pa p hp = subst Static (hjust hp) (shStM CShl 31 (pe pa) B 32 (λ A B2 → refl) pT32 (≤ᵇ⇒≤ 32 32 tt))
  varSt Shl W64 B pa p hp = subst Static (hjust hp) (shStM CShl 63 (pe pa) B 64 (λ A B2 → refl) pT64 (≤ᵇ⇒≤ 64 64 tt))
  varSt Shr W1 B pa p hp = subst Static (hjust hp) (shStM CShr 31 (pe (exactP (+ suc j) (wBits W1) pa)) B 1 (λ A B2 → refl) pT32 (≤ᵇ⇒≤ 1 32 tt))
  varSt Shr W8 B pa p hp = subst Static (hjust hp) (shStM CShr 31 (pe (exactP (+ suc j) (wBits W8) pa)) B 8 (λ A B2 → refl) pT32 (≤ᵇ⇒≤ 8 32 tt))
  varSt Shr W16 B pa p hp = subst Static (hjust hp) (shStM CShr 31 (pe (exactP (+ suc j) (wBits W16) pa)) B 16 (λ A B2 → refl) pT32 (≤ᵇ⇒≤ 16 32 tt))
  varSt Shr W32 B pa p hp = subst Static (hjust hp) (shStM CShr 31 (pe (exactP (+ suc j) (wBits W32) pa)) B 32 (λ A B2 → refl) pT32 (≤ᵇ⇒≤ 32 32 tt))
  varSt Shr W64 B pa p hp = subst Static (hjust hp) (shStM CShr 63 (pe (exactP (+ suc j) (wBits W64) pa)) B 64 (λ A B2 → refl) pT64 (≤ᵇ⇒≤ 64 64 tt))
  varSt Sar W1  B pa p ()
  varSt Sar W8 B pa p hp = subst Static (hjust hp) (sarStB 7 (pe pa) B)
  varSt Sar W16 B pa p hp = subst Static (hjust hp) (sarStB 15 (pe pa) B)
  varSt Sar W32 B pa p hp = subst Static (hjust hp) (sarStB 31 (pe pa) B)
  varSt Sar W64 B pa p hp = subst Static (hjust hp) (sarStB 63 (pe pa) B)

  asSt : ∀ m pa → Static pa → ∀ cc → (leI (PE.swP pa) (+ suc m) HP.&& PE.sameTy (pt pa) (promote (+ suc j) (Ty true (+ suc m)))) ≡ cc →
         Static (HP.if cc then pa else MkP (ECast (Ty true (+ suc m)) (pe pa)) (promote (+ suc j) (Ty true (+ suc m))) true (+ suc m))
  asSt m pa sp true  e = sp
  asSt m pa sp false e = st (sym (promote-eq j true (suc m))) (promote-sh j true m) (suc m , refl)

  sextSt : ∀ v pa p → Static pa → SExtTail v pa ≡ HM.Just p → Static p
  sextSt W1  pa p sp ()
  sextSt W8  pa p sp hp = subst Static (hjust hp) (asSt 7 pa sp _ refl)
  sextSt W16 pa p sp hp = subst Static (hjust hp) (asSt 15 pa sp _ refl)
  sextSt W32 pa p sp hp = subst Static (hjust hp) (asSt 31 pa sp _ refl)
  sextSt W64 pa p sp hp = subst Static (hjust hp) (asSt 63 pa sp _ refl)

  memSt : ∀ w u pa p → memP (+ suc j) (wBits w) (wBits u) pa ≡ HM.Just p → Static p
  memSt W1  u pa p ()
  memSt W8  u pa p hp = subst Static (hjust hp) (st (sym (promote-eq j false 8)) (promote-sh j false 7) (8 , refl))
  memSt W16 u pa p hp = subst Static (hjust hp) (st (sym (promote-eq j false 16)) (promote-sh j false 15) (16 , refl))
  memSt W32 u pa p hp = subst Static (hjust hp) (st (sym (promote-eq j false 32)) (promote-sh j false 31) (32 , refl))
  memSt W64 u pa p hp = subst Static (hjust hp) (st (sym (promote-eq j false 64)) (promote-sh j false 63) (64 , refl))

  selSt : ∀ (ec : CE) m pa pb → Static (exactP (+ suc j) (+ suc m) pa) → Static (exactP (+ suc j) (+ suc m) pb) →
          Static (MkP (ESel ec (pe (exactP (+ suc j) (+ suc m) pa)) (pe (exactP (+ suc j) (+ suc m) pb)))
                      (commonTy (pt (exactP (+ suc j) (+ suc m) pa)) (pt (exactP (+ suc j) (+ suc m) pb))) false (+ suc m))
  selSt ec m pa pb sa sb =
    st (trans (cong₂ common (Static.stTy sa) (Static.stTy sb)) (sym (ctyEq2 _ _ (Static.stSh sa) (Static.stSh sb))))
       (subst Shape (sym (ctyEq2 _ _ (Static.stSh sa) (Static.stSh sb))) (common-sh _ _ (Static.stSh sa) (Static.stSh sb)))
       (suc m , refl)

  selSt2 : ∀ (ec : CE) qa qb (W : ℤ) → Static qa → Static qb → Σ ℕ (λ k → W ≡ + k) →
           Static (MkP (ESel ec (pe qa) (pe qb)) (commonTy (pt qa) (pt qb)) false W)
  selSt2 ec qa qb W sa sb pw2 =
    st (trans (cong₂ common (Static.stTy sa) (Static.stTy sb)) (sym (ctyEq2 _ _ (Static.stSh sa) (Static.stSh sb))))
       (subst Shape (sym (ctyEq2 _ _ (Static.stSh sa) (Static.stSh sb))) (common-sh _ _ (Static.stSh sa) (Static.stSh sb)))
       pw2

  selStT : ∀ (ec : CE) m pa pb → Static pa → Static pb → ∀ t →
           Static (HP.if t then MkP (ESel ec (pe pa) (pe pb)) (commonTy (pt pa) (pt pb)) false (maxI (pw pa) (pw pb))
                   else MkP (ESel ec (pe (exactP (+ suc j) (+ suc m) pa)) (pe (exactP (+ suc j) (+ suc m) pb)))
                            (commonTy (pt (exactP (+ suc j) (+ suc m) pa)) (pt (exactP (+ suc j) (+ suc m) pb))) false (+ suc m))
  selStT ec m pa pb sa sb true  = selSt2 ec pa pb (maxI (pw pa) (pw pb)) sa sb (mposP (pw pa) (pw pb) (Static.stPos sa) (Static.stPos sb))
  selStT ec m pa pb sa sb false = selSt ec m pa pb (exactSt m pa sa) (exactSt m pb sb)

  exactStD : ∀ d → Pos d → ∀ pa → Static pa → Static (exactP (+ suc j) d pa)
  exactStD .(+ suc m) (m , refl) pa sa = exactSt m pa sa

  RecSt : Expr → Set
  RecSt a = ∀ d → Pos d → ∀ p → prD c d a ≡ HM.Just p → Static p

  -- x of (x & m1) & m2, for the folded mask
  AndRS : Expr → Set
  AndRS (Bin o x b) = RecSt x
  AndRS (Const w k) = ⊤
  AndRS (RegE r) = ⊤
  AndRS (MemE w a) = ⊤
  AndRS (Shift o a b) = ⊤
  AndRS (Rel o a b) = ⊤
  AndRS (Logic o a b) = ⊤
  AndRS (Not a) = ⊤
  AndRS (Un o a) = ⊤
  AndRS (ZExt w a) = ⊤
  AndRS (SExt w a) = ⊤
  AndRS (Trunc w a) = ⊤
  AndRS (Sel x a b) = ⊤
  AndRS (Unk w s) = ⊤

  andKSt : ∀ d → Pos d → ∀ x k w q → RecSt x → andFold c d x k w ≡ HM.Just q → Static q
  andKSt d pd x k w q rx hq =
    let (px , epx , q2) = hbind (prD c (dLeft And d (Const w k)) x) _ hq
    in subst Static (hjust q2) (arithSt And CAnd refl d px (constP (+ suc j) w k) (rx _ (dLeftPos And d pd (Const w k)) px epx) (constSt w k))

  andNSt : ∀ d → Pos d → ∀ x → RecSt x → ∀ m2 w q mk → HP.maybe HM.Nothing (λ m1 → andFold c d x (andI m1 m2) w) mk ≡ HM.Just q → Static q
  andNSt d pd x rx m2 w q HM.Nothing ()
  andNSt d pd x rx m2 w q (HM.Just m1) hq = andKSt d pd x (andI m1 m2) w q rx hq

  andNestSt : ∀ d → Pos d → ∀ {a u} → a ∶ u → AndRS a → ∀ m2 w q → andNest c d a m2 w ≡ HM.Just q → Static q
  andNestSt d pd (tBin {And} {x} {b2} hx hb2) rx m2 w q hq = andNSt d pd x rx m2 w q (cntOf b2) hq
  andNestSt d pd (tBin {Add} hx hb2) rx m2 w q ()
  andNestSt d pd (tBin {Sub} hx hb2) rx m2 w q ()
  andNestSt d pd (tBin {Mul} hx hb2) rx m2 w q ()
  andNestSt d pd (tBin {Or} hx hb2) rx m2 w q ()
  andNestSt d pd (tBin {Xor} hx hb2) rx m2 w q ()
  andNestSt d pd (tBin {UDiv} hx hb2) rx m2 w q ()
  andNestSt d pd (tBin {UMod} hx hb2) rx m2 w q ()
  andNestSt d pd (tBin {SDiv} hx hb2) rx m2 w q ()
  andNestSt d pd (tBin {SMod} hx hb2) rx m2 w q ()
  andNestSt d pd (tBin {UMulHi} hx hb2) rx m2 w q ()
  andNestSt d pd (tBin {SMulHi} hx hb2) rx m2 w q ()
  andNestSt d pd (tBin {(Fp _)} hx hb2) rx m2 w q ()
  andNestSt d pd (tConst lt) rx m2 w q ()
  andNestSt d pd (tReg) rx m2 w q ()
  andNestSt d pd (tMem h) rx m2 w q ()
  andNestSt d pd (tShift ha hc) rx m2 w q ()
  andNestSt d pd (tRel ha hb) rx m2 w q ()
  andNestSt d pd (tLogic ha hb) rx m2 w q ()
  andNestSt d pd (tNot ha) rx m2 w q ()
  andNestSt d pd (tUn ha) rx m2 w q ()
  andNestSt d pd (tZExt lt ha) rx m2 w q ()
  andNestSt d pd (tSExt lt ha) rx m2 w q ()
  andNestSt d pd (tTrunc lt ha) rx m2 w q ()
  andNestSt d pd (tSel hc ha hb) rx m2 w q ()
  andNestSt d pd (tUnk) rx m2 w q ()

  andInSK : ∀ d → Pos d → ∀ {a u} b → a ∶ u → AndRS a → ∀ q mk → HP.maybe HM.Nothing (λ m2 → andNest c d a m2 (widthOf b)) mk ≡ HM.Just q → Static q
  andInSK d pd b ha ra q HM.Nothing ()
  andInSK d pd b ha ra q (HM.Just m2) hq = andNestSt d pd ha ra m2 (widthOf b) q hq

  hiSt : ∀ s a b q → (prD c (wB a) a HP.>>= λ pa → prD c (wB a) b HP.>>= λ pb → HM.Just (hiP (+ suc j) s (wB a) pa pb)) ≡ HM.Just q → Static q
  hiSt s a b q hq =
    let (pa , epa , q2) = hbind (prD c (wB a) a) _ hq
        (pb , epb , q3) = hbind (prD c (wB a) b) _ q2
    in subst Static (hjust q3) (st refl (false , 63 , refl) (suc (proj₁ (wPosS (widthOf a))) , proj₂ (wPosS (widthOf a))))

  andInSt : ∀ d → Pos d → ∀ o {a u} b → a ∶ u → AndRS a → ∀ q → andIn c d o a b ≡ HM.Just q → Static q
  andInSt d pd And b ha ra q hq = andInSK d pd b ha ra q (cntOf b) hq
  andInSt d pd Add b ha ra q ()
  andInSt d pd Sub b ha ra q ()
  andInSt d pd Mul b ha ra q ()
  andInSt d pd Or b ha ra q ()
  andInSt d pd Xor b ha ra q ()
  andInSt d pd UDiv b ha ra q ()
  andInSt d pd UMod b ha ra q ()
  andInSt d pd SDiv b ha ra q ()
  andInSt d pd SMod b ha ra q ()
  andInSt d pd UMulHi {a} b ha ra q hq = hiSt false a b q hq
  andInSt d pd SMulHi {a} b ha ra q hq = hiSt true a b q hq
  andInSt d pd (Fp _) b ha ra q ()

  binS : ∀ o cb → binC o ≡ HM.Just cb → ∀ a b m p → RecSt a → RecSt b → BinBody o a b (+ suc m) cb ≡ HM.Just p → Static p
  binS o (co HT., (true HT., false)) ec a b m p ra rb q1 =
    let (pa , epa , q2) = hbind (prD c (wB a) a) _ q1
        (pb , epb , q3) = hbind (prD c (wB a) b) _ q2
    in subst Static (hjust q3) (divSt o co ec (widthOf a) pa pb (ra _ (wPosS (widthOf a)) pa epa) (rb _ (wPosS (widthOf a)) pb epb))
  binS o (co HT., (true HT., true)) ec a b m p ra rb q1 =
    let (pa , epa , q2) = hbind (prD c (wB a) a) _ q1
        (pb , epb , q3) = hbind (prD c (wB a) b) _ q2
    in sdSt o co ec (widthOf a) pa pb p q3
  binS o (co HT., (false HT., true)) ec a b m p ra rb q1 = ftAbs o co ec
  binS o (co HT., (false HT., false)) ec a b m p ra rb q1 =
    let pD = minPos (+ suc m) (wB a) (m , refl) (wPosS (widthOf a))
        (pa , epa , q2) = hbind (prD c (dLeft o (minI (+ suc m) (wB a)) b) a) _ q1
        (pb , epb , q3) = hbind (prD c (minI (+ suc m) (wB a)) b) _ q2
    in subst Static (hjust q3)
             (arithSt o co ec (minI (+ suc m) (wB a)) pa pb (ra _ (dLeftPos o _ pD b) pa epa) (rb _ pD pb epb))

  binSM : ∀ o a b m p {u} → a ∶ u → RecSt a → RecSt b → AndRS a → ∀ mq → andIn c (minI (+ suc m) (wB a)) o a b ≡ mq →
          HP.maybe (binC o HP.>>= BinBody o a b (+ suc m)) HM.Just mq ≡ HM.Just p → Static p
  binSM o a b m p ha ra rb aa HM.Nothing eq hp =
    let (cb , ec , q1) = hbind (binC o) _ hp
    in binS o cb ec a b m p ra rb q1
  binSM o a b m p ha ra rb aa (HM.Just q) eq hp =
    subst Static (hjust hp) (andInSt _ (minPos (+ suc m) (wB a) (m , refl) (wPosS (widthOf a))) o b ha aa q eq)

  shvW-St : ∀ o v u pa pc → Static pa → Static (shvQ (+ suc j) o (wBits v) (wBits u) pa pc)
  shvW-St Shl v u pa pc sa = st refl (false , 63 , refl) (suc (proj₁ (wPosS v)) , proj₂ (wPosS v))
  shvW-St Shr v u pa pc sa = st refl (false , 63 , refl) (suc (proj₁ (wPosS v)) , proj₂ (wPosS v))
  shvW-St Sar W1 u pa pc sa = exSt W1 pa sa
  shvW-St Sar W8 u pa pc sa = st refl (false , 63 , refl) (8 , refl)
  shvW-St Sar W16 u pa pc sa = st refl (false , 63 , refl) (16 , refl)
  shvW-St Sar W32 u pa pc sa = st refl (false , 63 , refl) (32 , refl)
  shvW-St Sar W64 u pa pc sa = st refl (false , 63 , refl) (64 , refl)

  shvSt : ∀ o a e pa pc → Static pa → Static (shvQ (+ suc j) o (wB a) (wB e) pa pc)
  shvSt o a e pa pc sa = shvW-St o (widthOf a) (widthOf e) pa pc sa

  shVSt : ∀ o a e k pa pc p → Static pa → ∀ r → shiftVP (+ suc j) o (wB a) (wB e) k pc pa ≡ r →
          HP.maybe (HM.Just (shvQ (+ suc j) o (wB a) (wB e) pa pc)) HM.Just r ≡ HM.Just p → Static p
  shVSt o a e k pa pc p sa (HM.Just p2) er q =
    let (b , xp) = hifM (leI (+ 0) k HP.&& ltI k (wB a)) _ p (trans er q)
    in varSt o (widthOf a) (pe (exactP (+ suc j) (wB e) pc)) pa p xp
  shVSt o a e k pa pc p sa HM.Nothing er q = subst Static (hjust q) (shvSt o a e pa pc sa)

  shK : ∀ o a e p mk mm → (∀ pa → prD c (wB a) a ≡ HM.Just pa → Static pa) →
        shiftE (+ suc j) o (wB a) (wB e) mk mm (prD c (wB a) a) (prD c (wB e) e) ≡ HM.Just p → Static p
  shK o a e p (HM.Just k) mm sa hp =
    let (pa , epa , q2) = hbind (prD c (wB a) a) _ hp
    in shiftSt o (widthOf a) k pa p (sa pa epa) q2
  shK o a e p HM.Nothing (HM.Just k) sa hp =
    let (pa , epa , q1) = hbind (prD c (wB a) a) _ hp
        (pc , epc , q2) = hbind (prD c (wB e) e) _ q1
    in shVSt o a e k pa pc p (sa pa epa) (shiftVP (+ suc j) o (wB a) (wB e) k pc pa) refl q2
  shK o a e p HM.Nothing HM.Nothing sa hp =
    let (pa , epa , q1) = hbind (prD c (wB a) a) _ hp
        (pc , epc , q2) = hbind (prD c (wB e) e) _ q1
    in subst Static (hjust q2) (shvSt o a e pa pc (sa pa epa))

  zSt : ∀ a m p → RecSt a → ∀ bb →
        (HP.if bb then prD c (+ suc m) a else (prD c (wB a) a HP.>>= λ pa → HM.Just (exactP (+ suc j) (wB a) pa))) ≡ HM.Just p → Static p
  zSt a m p ra true  hp = ra _ (m , refl) p hp
  zSt a m p ra false hp =
    let (pa , epa , q1) = hbind (prD c (wB a) a) _ hp
    in subst Static (hjust q1) (exactStD (wB a) (wPosS (widthOf a)) pa (ra _ (wPosS (widthOf a)) pa epa))

  sSt : ∀ a m p → RecSt a → ∀ bb →
        (HP.if bb then prD c (+ suc m) a
         else (prD c (wB a) a HP.>>= λ pa → HP.if eqI (wB a) (+ 1) then HM.Nothing else HM.Just (asSigned (+ suc j) (wB a) pa))) ≡ HM.Just p → Static p
  sSt a m p ra true  hp = ra _ (m , refl) p hp
  sSt a m p ra false hp =
    let (pa , epa , q1) = hbind (prD c (wB a) a) _ hp
    in sextSt (widthOf a) pa p (ra (wB a) (wPosS (widthOf a)) pa epa) q1

  ifNo : ∀ {A : Set} (b : Bool) {X : HM.Maybe A} {q : A} → (HP.if b then HM.Nothing else X) ≡ HM.Just q → X ≡ HM.Just q
  ifNo true  ()
  ifNo false e = e

  aSt : ∀ b nm aw o s m → Static (HP.if b then MkP (EPAt nm aw o s (Ty true (+ suc m))) (promote (+ suc j) (Ty true (+ suc m))) true (+ suc m)
                                 else MkP (EPAt nm aw o s (Ty false (+ suc m))) (promote (+ suc j) (Ty false (+ suc m))) false (+ suc m))
  aSt true  nm aw o s m = st (sym (promote-eq j true (suc m))) (promote-sh j true m) (suc m , refl)
  aSt false nm aw o s m = st (sym (promote-eq j false (suc m))) (promote-sh j false m) (suc m , refl)

  atPSt : ∀ w r o s → Static (atP c r o s w)
  atPSt W1  r o s = aSt (sas (regName r) o (+ 1))  (regName r) (wBits (regW r)) o s 0
  atPSt W8  r o s = aSt (sas (regName r) o (+ 8))  (regName r) (wBits (regW r)) o s 7
  atPSt W16 r o s = aSt (sas (regName r) o (+ 16)) (regName r) (wBits (regW r)) o s 15
  atPSt W32 r o s = aSt (sas (regName r) o (+ 32)) (regName r) (wBits (regW r)) o s 31
  atPSt W64 r o s = aSt (sas (regName r) o (+ 64)) (regName r) (wBits (regW r)) o s 63

  atRSt : ∀ w r o q (b : Bool) (ms : HM.Maybe AtS) → (HP.if b then HP.maybe HM.Nothing (λ s → HM.Just (atP c r o s w)) ms else HM.Nothing) ≡ HM.Just q → Static q
  atRSt w r o q false ms ()
  atRSt w r o q true HM.Nothing ()
  atRSt w r o q true (HM.Just s) e = subst Static (hjust e) (atPSt w r o s)

  atMSt : ∀ w a q (mr : HM.Maybe Reg) → HP.maybe HM.Nothing (atR c w (ptrOff a)) mr ≡ HM.Just q → Static q
  atMSt w a q HM.Nothing ()
  atMSt w a q (HM.Just r) e = atRSt w r (ptrOff a) q (isPtr (regName r)) (sa (regName r) (ptrOff a) (wBits w)) e

  iSt : ∀ b nm aw i sc o s m → Static (HP.if b then MkP (EIx nm aw i sc o s (Ty true (+ suc m))) (promote (+ suc j) (Ty true (+ suc m))) true (+ suc m)
                                       else MkP (EIx nm aw i sc o s (Ty false (+ suc m))) (promote (+ suc j) (Ty false (+ suc m))) false (+ suc m))
  iSt true  nm aw i sc o s m = st (sym (promote-eq j true (suc m))) (promote-sh j true m) (suc m , refl)
  iSt false nm aw i sc o s m = st (sym (promote-eq j false (suc m))) (promote-sh j false m) (suc m , refl)

  ixPSt : ∀ w k aw sc nm i o s → Static (ixP c w k aw sc nm i o s)
  ixPSt W1 k aw sc nm i o s = iSt (sis k sc (+ 1)) nm aw (pe i) sc o s 0
  ixPSt W8 k aw sc nm i o s = iSt (sis k sc (+ 8)) nm aw (pe i) sc o s 7
  ixPSt W16 k aw sc nm i o s = iSt (sis k sc (+ 16)) nm aw (pe i) sc o s 15
  ixPSt W32 k aw sc nm i o s = iSt (sis k sc (+ 32)) nm aw (pe i) sc o s 31
  ixPSt W64 k aw sc nm i o s = iSt (sis k sc (+ 64)) nm aw (pe i) sc o s 63

  ifYesS : ∀ {A : Set} (b : Bool) {X : HM.Maybe A} {q : A} → (HP.if b then X else HM.Nothing) ≡ HM.Just q → X ≡ HM.Just q
  ifYesS true  e = e
  ifYesS false ()

  ixNmSt : ∀ w k aw t p (mi : HM.Maybe Ix) → HP.maybe HM.Nothing (ixAt c w k aw t) mi ≡ HM.Just p → Static p
  ixNmSt w k aw t p HM.Nothing ()
  ixNmSt w k aw t p (HM.Just (MkIx nm o s)) hp =
    let (q , hq , hp2) = hbind (ixSub c t) _ hp
    in subst Static (hjust hp2) (ixPSt w k aw (ixSc t) nm (exactP (+ suc j) aw q) o s)

  ixWhSt : ∀ w k aw t p (mi : HM.Maybe Ix) → HP.maybe HM.Nothing (ixWhole c w k aw t) mi ≡ HM.Just p → Static p
  ixWhSt w k aw t p HM.Nothing ()
  ixWhSt w k aw t p (HM.Just (MkIx nm o s)) hp =
    let (q , hq , hp2) = hbind (prE c t) _ hp
    in subst Static (hjust hp2) (ixPSt w k aw (+ 1) nm (exactP (+ suc j) aw q) o s)

  ixTrySt : ∀ w k aw t p (mi : HM.Maybe Ix) →
            HP.maybe (HP.maybe HM.Nothing (ixWhole c w k aw t) (si k (+ 1) (wBits w))) (ixAt c w k aw t) mi ≡ HM.Just p → Static p
  ixTrySt w k aw t p HM.Nothing hp = ixWhSt w k aw t p (si k (+ 1) (wBits w)) hp
  ixTrySt w k aw t p (HM.Just ix) hp = ixNmSt w k aw t p (HM.Just ix) hp

  ixCntSt : ∀ w t p (mk : HM.Maybe ℤ) →
            HP.maybe HM.Nothing (λ k → ixTry c w k t) mk ≡ HM.Just p → Static p
  ixCntSt w t p HM.Nothing ()
  ixCntSt w t p (HM.Just k) hp = ixTrySt w k (wB t) t p (si k (ixSc t) (wBits w)) hp

  memIxSt : ∀ w a p → memIx c w a ≡ HM.Just p → Static p
  memIxSt w (Bin Add t b) p hp = ixCntSt w t p (cntOf b) (ifYesS (HP.not (eqI (wBits w) (+ 1))) hp)
  memIxSt w (Bin Sub t b) p ()
  memIxSt w (Bin Mul t b) p ()
  memIxSt w (Bin And t b) p ()
  memIxSt w (Bin Or t b) p ()
  memIxSt w (Bin Xor t b) p ()
  memIxSt w (Bin UDiv t b) p ()
  memIxSt w (Bin UMod t b) p ()
  memIxSt w (Bin SDiv t b) p ()
  memIxSt w (Bin SMod t b) p ()
  memIxSt w (Bin UMulHi t b) p ()
  memIxSt w (Bin SMulHi t b) p ()
  memIxSt w (Bin (Fp _) t b) p ()
  memIxSt w (Const _ _) p ()
  memIxSt w (RegE _) p ()
  memIxSt w (MemE _ _) p ()
  memIxSt w (Shift _ _ _) p ()
  memIxSt w (Rel _ _ _) p ()
  memIxSt w (Logic _ _ _) p ()
  memIxSt w (Not _) p ()
  memIxSt w (Un _ _) p ()
  memIxSt w (ZExt _ _) p ()
  memIxSt w (SExt _ _) p ()
  memIxSt w (Trunc _ _) p ()
  memIxSt w (Sel _ _ _) p ()
  memIxSt w (Unk _ _) p ()

  memIxNS : ∀ w a p (mq : HM.Maybe P) → memIx c w a ≡ mq → HP.maybe (prD c (wB a) a HP.>>= λ pa → memP (+ suc j) (wBits w) (wB a) pa) HM.Just mq ≡ HM.Just p → Static p
  memIxNS w a p HM.Nothing eq hp =
    let (pa , epa , q1) = hbind (prD c (wB a) a) _ hp
    in memSt w (widthOf a) pa p q1
  memIxNS w a p (HM.Just q) eq hp = subst Static (hjust hp) (memIxSt w a q eq)

  memNS : ∀ w a p (mq : HM.Maybe P) → atM c w a ≡ mq → HP.maybe (HP.maybe (prD c (wB a) a HP.>>= λ pa → memP (+ suc j) (wBits w) (wB a) pa) HM.Just (memIx c w a)) HM.Just mq ≡ HM.Just p → Static p
  memNS w a p HM.Nothing eq hp = memIxNS w a p (memIx c w a) refl hp
  memNS w a p (HM.Just q) eq hp = subst Static (hjust hp) (atMSt w a q (ptrReg a) (ifNo (eqI (wBits w) (+ 1)) eq))

  gSt : ∀ b m nm → Static (HP.if b HP.&& true
                            then MkP (EGlob nm (Ty true (+ suc m))) (promote (+ suc j) (Ty true (+ suc m))) true (+ suc m)
                            else MkP (EGlob nm (Ty b (+ suc m))) (promote (+ suc j) (Ty b (+ suc m))) false (+ suc m))
  gSt true  m nm = st (sym (promote-eq j true (suc m))) (promote-sh j true m) (suc m , refl)
  gSt false m nm = st (sym (promote-eq j false (suc m))) (promote-sh j false m) (suc m , refl)

  globSt : ∀ w nm p → globM c nm w ≡ HM.Just p → Static p
  globSt W1  nm p ()
  globSt W8  nm p hp = subst Static (hjust hp) (gSt (sg nm) 7 nm)
  globSt W16 nm p hp = subst Static (hjust hp) (gSt (sg nm) 15 nm)
  globSt W32 nm p hp = subst Static (hjust hp) (gSt (sg nm) 31 nm)
  globSt W64 nm p hp = subst Static (hjust hp) (gSt (sg nm) 63 nm)

  memMS : ∀ w a p (mn : HM.Maybe HP.String) →
          HP.maybe (HP.maybe (HP.maybe (prD c (wB a) a HP.>>= λ pa → memP (+ suc j) (wBits w) (wB a) pa) HM.Just (memIx c w a)) HM.Just (atM c w a)) (λ nm → globM c nm w) mn ≡ HM.Just p → Static p
  memMS w a p HM.Nothing hp = memNS w a p (atM c w a) refl hp
  memMS w a p (HM.Just nm) hp = globSt w nm p hp

  memKS : ∀ w a p (mk : HM.Maybe ℤ) →
          HP.maybe (HP.maybe (HP.maybe (prD c (wB a) a HP.>>= λ pa → memP (+ suc j) (wBits w) (wB a) pa) HM.Just (memIx c w a)) HM.Just (atM c w a)) (λ nm → globM c nm w)
                   (mk HP.>>= λ k → sy k (wBits w)) ≡ HM.Just p → Static p
  memKS w a p HM.Nothing  hp = memMS w a p HM.Nothing hp
  memKS w a p (HM.Just k) hp = memMS w a p (sy k (wBits w)) hp

  prD-static : ∀ {e w} → e ∶ w → RecSt e
  andRS : ∀ {a u} → a ∶ u → AndRS a
  andRS (tBin hx hb) = prD-static hx
  andRS (tConst lt) = tt
  andRS (tReg) = tt
  andRS (tMem h) = tt
  andRS (tShift ha hc) = tt
  andRS (tRel ha hb) = tt
  andRS (tLogic ha hb) = tt
  andRS (tNot ha) = tt
  andRS (tUn ha) = tt
  andRS (tZExt lt ha) = tt
  andRS (tSExt lt ha) = tt
  andRS (tTrunc lt ha) = tt
  andRS (tSel hc ha hb) = tt
  andRS (tUnk) = tt

  prD-static (tConst {w} {n} lt) d pd p hp = okSt (caseConst w n _ p lt refl hp)
  prD-static (tReg {MkReg nm w}) d pd p hp = okSt (caseReg nm w _ p refl hp)
  prD-static (tMem {w} {a} h) d pd p hp = memKS w a p (cntOf a) hp
  prD-static (tBin {o} {a} {b} ha hb) .(+ suc m) (m , refl) p hp =
    binSM o a b m p ha (prD-static ha) (prD-static hb) (andRS ha) (andIn c (minI (+ suc m) (wB a)) o a b) refl hp
  prD-static (tShift {o} {a} {e} ha hc) d pd p hp =
    shK o a e p (cntOf e) (maskOf e) (λ pa epa → prD-static ha (wB a) (wPosS (widthOf a)) pa epa) hp
  prD-static (tRel {o} {a} {b} ha hb) d pd p hp =
    let (os , eo , q1) = hbind (relC o) _ hp
        (pa , epa , q2) = hbind (prD c (wB a) a) _ q1
        (pb , epb , q3) = hbind (prD c (wB a) b) _ q2
    in relSt o os eo (widthOf a) pa pb p q3
  prD-static (tLogic {LAnd} {a} {b} ha hb) d pd p hp =
    let (pa , epa , q1) = hbind (prD c (wB a) a) _ hp
        (pb , epb , q2) = hbind (prD c (wB b) b) _ q1
    in subst Static (hjust q2) (intSt _ refl)
  prD-static (tLogic {LOr} {a} {b} ha hb) d pd p hp =
    let (pa , epa , q1) = hbind (prD c (wB a) a) _ hp
        (pb , epb , q2) = hbind (prD c (wB b) b) _ q1
    in subst Static (hjust q2) (intSt _ refl)
  prD-static (tNot {a} ha) d pd p hp =
    let (pa , epa , q1) = hbind (prD c (wB a) a) _ hp
    in subst Static (hjust q1) (intSt _ refl)
  prD-static (tUn {Neg} {a} ha) .(+ suc m) (m , refl) p hp =
    let (pa , epa , q1) = hbind (prD c (+ suc m) a) _ hp
    in subst Static (hjust q1) (negPSt (+ suc m) pa (prD-static ha _ (m , refl) pa epa))
  prD-static (tUn {Inv} {a} ha) .(+ suc m) (m , refl) p hp =
    let (pa , epa , q1) = hbind (prD c (+ suc m) a) _ hp
    in subst Static (hjust q1) (invPSt (+ suc m) pa (prD-static ha _ (m , refl) pa epa))
  prD-static (tUn {Popcnt} {a} ha) d pd p hp =
    let (pa , epa , q1) = hbind (prD c (wB a) a) _ hp in subst Static (hjust q1) (st refl (false , 63 , refl) (7 , refl))
  prD-static (tUn {Ctz} {a} ha) d pd p hp =
    let (pa , epa , q1) = hbind (prD c (wB a) a) _ hp in subst Static (hjust q1) (st refl (false , 63 , refl) (7 , refl))
  prD-static (tUn {Clz} {a} ha) d pd p hp =
    let (pa , epa , q1) = hbind (prD c (wB a) a) _ hp in subst Static (hjust q1) (st refl (false , 63 , refl) (7 , refl))
  prD-static (tUn {Sat32} {a} ha) d pd p hp =
    let (pa , epa , q1) = hbind (prD c (wB a) a) _ hp
    in subst Static (hjust q1) (st refl (false , 63 , refl) (suc (proj₁ (wPosS (widthOf a))) , proj₂ (wPosS (widthOf a))))
  prD-static (tUn {FpTo _} ha) d pd p ()
  prD-static (tZExt {a = a} lt ha) .(+ suc m) (m , refl) p hp = zSt a m p (prD-static ha) (leI (+ suc m) (wB a)) hp
  prD-static (tSExt {a = a} lt ha) .(+ suc m) (m , refl) p hp = sSt a m p (prD-static ha) (leI (+ suc m) (wB a)) hp
  prD-static (tTrunc lt ha) d pd p hp = prD-static ha d pd p hp
  prD-static (tSel {x0} {a} {b} hc ha hb) .(+ suc m) (m , refl) p hp =
    let (px , epx , q1) = hbind (prD c (wB x0) x0) _ hp
        (pa , epa , q2) = hbind (prD c (+ suc m) a) _ q1
        (pb , epb , q3) = hbind (prD c (+ suc m) b) _ q2
    in subst Static (hjust q3) (selStT (pe (exactP (+ suc j) (wB x0) px)) m pa pb (prD-static ha _ (m , refl) pa epa) (prD-static hb _ (m , refl) pb epb) (HP.not (pneg pa) HP.&& HP.not (pneg pb)))
  prD-static tUnk d pd p ()

  -- (a branch that is not negative: its number and its bound)
  nnB : ∀ {n v} q (o : Ok n v q) (en : pneg q ≡ false) → Bound false (pw q) (+ exX q o en)
  nnB q o en = subst (λ b → Bound b (pw q) (+ exX q o en)) en (subst (Bound (pneg q) (pw q)) (exNumF q o en) (Ok.okBnd o))

  selT : ∀ a b w m x px pa pb vc → Ok 1 vc px → a ∶ w → b ∶ w → suc m ≤ bits w →
         prD c (+ suc m) a ≡ HM.Just pa → prD c (+ suc m) b ≡ HM.Just pb → IHD a w → IHD b w →
         (if IM.nonzero vc then IM.eval a else IM.eval b) ≡ just x → ∀ t → (HP.not (pneg pa) HP.&& HP.not (pneg pb)) ≡ t →
         Ok (suc m) (mod2 (suc m) (+ x))
            (HP.if t then MkP (ESel (pe (exactP (+ suc j) (wBits W1) px)) (pe pa) (pe pb)) (commonTy (pt pa) (pt pb)) false (maxI (pw pa) (pw pb))
             else MkP (ESel (pe (exactP (+ suc j) (wBits W1) px)) (pe (exactP (+ suc j) (+ suc m) pa)) (pe (exactP (+ suc j) (+ suc m) pb)))
                      (commonTy (pt (exactP (+ suc j) (+ suc m) pa)) (pt (exactP (+ suc j) (+ suc m) pb))) false (+ suc m))
  selT a b w m x px pa pb zero oc ha hb le epa epb iha ihb r false e =
    sel-b (suc m) _ _ _ _ (exAt W1 0 px oc) (exactSt m pa (prD-static ha _ (m , refl) pa epa)) (exact-ok j1 m _ pb (ihb m le x pb r epb))
  selT a b w m x px pa pb (suc c1) oc ha hb le epa epb iha ihb r false e =
    sel-a (suc m) c1 _ _ _ _ (exAt W1 (suc c1) px oc) (exact-ok j1 m _ pa (iha m le x pa r epa)) (exactSt m pb (prD-static hb _ (m , refl) pb epb))
  selT a b w m x px pa pb zero oc ha hb le epa epb iha ihb r true e =
    let ob = ihb m le x pb r epb
        enb = notF (pneg pb) (handR (HP.not (pneg pa)) _ e)
        sa = prD-static ha _ (m , refl) pa epa
        (bw , pw2) = maxB (pw pa) (pw pb) (exX pb ob enb) (Static.stPos sa) (Ok.okPos ob) (inj₂ (nnB pb ob enb))
    in selL-b (suc m) _ (exX pb ob enb) _ pa pb (maxI (pw pa) (pw pb)) (exAt W1 0 px oc) sa ob (exNumF pb ob enb) bw pw2
  selT a b w m x px pa pb (suc c1) oc ha hb le epa epb iha ihb r true e =
    let oa = iha m le x pa r epa
        ena = notF (pneg pa) (hand-l (HP.not (pneg pa)) _ e)
        sb = prD-static hb _ (m , refl) pb epb
        (bw , pw2) = maxB (pw pa) (pw pb) (exX pa oa ena) (Ok.okPos oa) (Static.stPos sb) (inj₁ (nnB pa oa ena))
    in selL-a (suc m) c1 _ (exX pa oa ena) _ pa pb (maxI (pw pa) (pw pb)) (exAt W1 (suc c1) px oc) oa sb (exNumF pa oa ena) bw pw2

  selV : ∀ a b w m x px pa pb vc → Ok 1 vc px → a ∶ w → b ∶ w → suc m ≤ bits w →
         prD c (+ suc m) a ≡ HM.Just pa → prD c (+ suc m) b ≡ HM.Just pb → IHD a w → IHD b w →
         (if IM.nonzero vc then IM.eval a else IM.eval b) ≡ just x → Ok (suc m) (mod2 (suc m) (+ x)) (SelP W1 (+ suc m) px pa pb)
  selV a b w m x px pa pb vc oc ha hb le epa epb iha ihb r = selT a b w m x px pa pb vc oc ha hb le epa epb iha ihb r _ refl

  caseSel : ∀ x0 a b w m x p → x0 ∶ W1 → a ∶ w → b ∶ w → suc m ≤ bits w → IHF x0 W1 → IHD a w → IHD b w →
            IM.eval (Sel x0 a b) ≡ just x → prD c (+ suc m) (Sel x0 a b) ≡ HM.Just p → Ok (suc m) (mod2 (suc m) (+ x)) p
  caseSel x0 a b w m x p hc ha hb le ihc iha ihb he hp =
    let (px , epx , q1) = hbind (prD c (wB x0) x0) _ hp
        (pa , epa , q2) = hbind (prD c (+ suc m) a) _ q1
        (pb , epb , q3) = hbind (prD c (+ suc m) b) _ q2
        (vc , ec , r1) = bind-just (IM.eval x0) _ he
    in subst (Ok (suc m) (mod2 (suc m) (+ x)))
             (trans (cong (λ u → SelP u (+ suc m) px pa pb) (sym (widthOf-sound hc))) (hjust q3))
             (selV a b w m x px pa pb vc (ihc vc px ec epx) ha hb le epa epb iha ihb r1)

  -- ---------------------------------------------------------------------------
  -- Loads

  memAt : ∀ w u va pa p r → Exact (bits u) va (exactP (+ suc j) (wBits u) pa) →
          mod2 (bits w) (+ load ρ (bits w) va) ≡ r → memP (+ suc j) (wBits w) (wBits u) pa ≡ HM.Just p → Ok (bits w) r p
  memAt W1  u va pa p r xa e ()
  memAt W8  u va pa p r xa e hp = subst (Ok 8 r) (hjust hp) (load-ok 7 va _ r xa e)
  memAt W16 u va pa p r xa e hp = subst (Ok 16 r) (hjust hp) (load-ok 15 va _ r xa e)
  memAt W32 u va pa p r xa e hp = subst (Ok 32 r) (hjust hp) (load-ok 31 va _ r xa e)
  memAt W64 u va pa p r xa e hp = subst (Ok 64 r) (hjust hp) (load-ok 63 va _ r xa e)

  -- (an object in memory by its name: of its signed type, or unsigned)
  gB : ∀ b m nm x → mod2 (suc m) (+ load ρ (suc m) (addr ρ nm)) ≡ x → x < 2 ^ suc m →
       Ok (suc m) x (HP.if b HP.&& true
                     then MkP (EGlob nm (Ty true (+ suc m))) (promote (+ suc j) (Ty true (+ suc m))) true (+ suc m)
                     else MkP (EGlob nm (Ty b (+ suc m))) (promote (+ suc j) (Ty b (+ suc m))) false (+ suc m))
  gB true  m nm x X h = globS nm m x X h
  gB false m nm x X h = globU nm m x X h

  globAt : ∀ w nm x p → mod2 (bits w) (+ load ρ (bits w) (addr ρ nm)) ≡ x → globM c nm w ≡ HM.Just p → Ok (bits w) x p
  globAt W1  nm x p X ()
  globAt W8  nm x p X hp = subst (Ok 8 x) (hjust hp) (gB (sg nm) 7 nm x X (subst (_< 2 ^ 8) X (mod2-< 8 (+ load ρ 8 (addr ρ nm)))))
  globAt W16 nm x p X hp = subst (Ok 16 x) (hjust hp) (gB (sg nm) 15 nm x X (subst (_< 2 ^ 16) X (mod2-< 16 (+ load ρ 16 (addr ρ nm)))))
  globAt W32 nm x p X hp = subst (Ok 32 x) (hjust hp) (gB (sg nm) 31 nm x X (subst (_< 2 ^ 32) X (mod2-< 32 (+ load ρ 32 (addr ρ nm)))))
  globAt W64 nm x p X hp = subst (Ok 64 x) (hjust hp) (gB (sg nm) 63 nm x X (subst (_< 2 ^ 64) X (mod2-< 64 (+ load ρ 64 (addr ρ nm)))))

  -- (a load at the address's exact value)
  memOld : ∀ w a u x p → a ∶ u → IHF a u → IM.eval (MemE w a) ≡ just x →
           (prD c (wB a) a HP.>>= λ pa → memP (+ suc j) (wBits w) (wB a) pa) ≡ HM.Just p → Ok (bits w) x p
  memOld w a u x p ha iha he hp =
    let (pa , epa , q1) = hbind (prE c a) _ hp
        (va , ea , ex) = map-just (λ y → mod2 (bits w) (IM.load (bits w) y)) (IM.eval a) he
    in memAt w u va pa p x (exAt u va pa (iha va pa ea epa)) (trans (mem (bits w) va) ex)
             (subst (λ v → memP (+ suc j) (wBits w) (wBits v) pa ≡ HM.Just p) (widthOf-sound ha) q1)

  -- A load through a pointer variable: its address is the variable plus the
  -- offset, at the variable's width.
  wAbs : ∀ w → ℤ.∣ wBits w ∣ ≡ bits w
  wAbs W1  = refl
  wAbs W8  = refl
  wAbs W16 = refl
  wAbs W32 = refl
  wAbs W64 = refl

  regOfE : ∀ {a u} r → a ∶ u → regOf a ≡ HM.Just r → (IM.eval a ≡ just (var ρ (regName r))) ⊗ (widthOf a ≡ regW r)
  regOfE r (tConst lt) ()
  regOfE r (tReg {MkReg nm w}) e =
    subst (λ r2 → (IM.eval (RegE (MkReg nm w)) ≡ just (var ρ (regName r2))) ⊗ (w ≡ regW r2)) (hjust e)
          (cong just (sym (regs (MkReg nm w))) , refl)
  regOfE r (tMem h) ()
  regOfE r (tBin ha hb) ()
  regOfE r (tShift ha hc) ()
  regOfE r (tRel ha hb) ()
  regOfE r (tLogic ha hb) ()
  regOfE r (tNot ha) ()
  regOfE r (tUn ha) ()
  regOfE r (tZExt lt ha) ()
  regOfE r (tSExt lt ha) ()
  regOfE r (tTrunc lt ha) ()
  regOfE r (tSel hc ha hb) ()
  regOfE r tUnk ()

  regAddr : ∀ nm w y → IM.eval (RegE (MkReg nm w)) ≡ just y → y ≡ mod2 ℤ.∣ wBits w ∣ (+ var ρ nm ℤ.+ + 0)
  regAddr nm w y ey =
    trans (trans (sym (just-inj ey)) (sym (regs (MkReg nm w))))
          (trans (sym (mod2-id (bits w) (subst (_< 2 ^ bits w) (sym (regs (MkReg nm w))) (mod2-< (bits w) (Machine.reg M nm)))))
                 (cong₂ mod2 (sym (wAbs w)) (sym (ℤP.+-identityʳ (+ var ρ nm)))))

  addK : ∀ {a1 b1 w} r → a1 ∶ w → b1 ∶ w → ∀ mk → cntOf b1 ≡ mk → HP.maybe HM.Nothing (λ _ → regOf a1) mk ≡ HM.Just r →
         ∀ y → IM.eval (Bin Add a1 b1) ≡ just y → y ≡ mod2 ℤ.∣ wBits (regW r) ∣ (+ var ρ (regName r) ℤ.+ ptrOff (Bin Add a1 b1))
  addK r ha hb HM.Nothing  ek () y ey
  addK {a1} {b1} r ha hb (HM.Just k) ek e y ey =
    let (ea , wa) = regOfE r ha e
        (n , kn , eb) = cntConst k hb ek
        ey2 = trans (sym (cong (λ m → m >>= λ x → IM.eval b1 >>= λ y2 → IM.binOp Add (bits (widthOf a1)) x y2) ea)) ey
        ey3 = trans (sym (cong (λ m → m >>= λ y2 → IM.binOp Add (bits (widthOf a1)) (var ρ (regName r)) y2) eb)) ey2
    in trans (sym (just-inj ey3))
             (cong₂ (λ W K → mod2 W (+ var ρ (regName r) ℤ.+ K))
                    (trans (cong bits wa) (sym (wAbs (regW r))))
                    (trans (sym kn) (sym (cong (HP.maybe (+ 0) HP.id) ek))))

  subK : ∀ {a1 b1 w} r → a1 ∶ w → b1 ∶ w → ∀ mk → cntOf b1 ≡ mk → HP.maybe HM.Nothing (λ _ → regOf a1) mk ≡ HM.Just r →
         ∀ y → IM.eval (Bin Sub a1 b1) ≡ just y → y ≡ mod2 ℤ.∣ wBits (regW r) ∣ (+ var ρ (regName r) ℤ.+ ptrOff (Bin Sub a1 b1))
  subK r ha hb HM.Nothing  ek () y ey
  subK {a1} {b1} r ha hb (HM.Just k) ek e y ey =
    let (ea , wa) = regOfE r ha e
        (n , kn , eb) = cntConst k hb ek
        ey2 = trans (sym (cong (λ m → m >>= λ x → IM.eval b1 >>= λ y2 → IM.binOp Sub (bits (widthOf a1)) x y2) ea)) ey
        ey3 = trans (sym (cong (λ m → m >>= λ y2 → IM.binOp Sub (bits (widthOf a1)) (var ρ (regName r)) y2) eb)) ey2
    in trans (sym (just-inj ey3))
             (cong₂ (λ W K → mod2 W (+ var ρ (regName r) ℤ.+ K))
                    (trans (cong bits wa) (sym (wAbs (regW r))))
                    (cong ℤ.-_ (trans (sym kn) (sym (cong (HP.maybe (+ 0) HP.id) ek)))))

  addrR : ∀ {a u} r → a ∶ u → ptrReg a ≡ HM.Just r → ∀ y → IM.eval a ≡ just y →
          y ≡ mod2 ℤ.∣ wBits (regW r) ∣ (+ var ρ (regName r) ℤ.+ ptrOff a)
  addrR r (tConst lt) ()
  addrR r (tReg {MkReg nm w}) e y ey =
    subst (λ r2 → y ≡ mod2 ℤ.∣ wBits (regW r2) ∣ (+ var ρ (regName r2) ℤ.+ + 0)) (hjust e) (regAddr nm w y ey)
  addrR r (tMem h) ()
  addrR r (tBin {Add} {a1} {b1} ha hb) e y ey = addK r ha hb (cntOf b1) refl e y ey
  addrR r (tBin {Sub} {a1} {b1} ha hb) e y ey = subK r ha hb (cntOf b1) refl e y ey
  addrR r (tBin {Mul} ha hb) ()
  addrR r (tBin {And} ha hb) ()
  addrR r (tBin {Or} ha hb) ()
  addrR r (tBin {Xor} ha hb) ()
  addrR r (tBin {UDiv} ha hb) ()
  addrR r (tBin {UMod} ha hb) ()
  addrR r (tBin {SDiv} ha hb) ()
  addrR r (tBin {SMod} ha hb) ()
  addrR r (tBin {UMulHi} ha hb) ()
  addrR r (tBin {SMulHi} ha hb) ()
  addrR r (tBin {Fp _} ha hb) ()
  addrR r (tShift ha hc) ()
  addrR r (tRel ha hb) ()
  addrR r (tLogic ha hb) ()
  addrR r (tNot ha) ()
  addrR r (tUn ha) ()
  addrR r (tZExt lt ha) ()
  addrR r (tSExt lt ha) ()
  addrR r (tTrunc lt ha) ()
  addrR r (tSel hc ha hb) ()
  addrR r tUnk ()

  -- (what it points at there, of the load's width)
  atPOk : ∀ w r o s x → mod2 (bits w) (+ load ρ (bits w) (mod2 ℤ.∣ wBits (regW r) ∣ (+ var ρ (regName r) ℤ.+ o))) ≡ x →
          Ok (bits w) x (atP c r o s w)
  atPOk W1  r o s x X = atV (sas (regName r) o (+ 1))  (regName r) (wBits (regW r)) o s 0  x X (subst (_< 2 ^ 1) X (mod2-< 1 (+ load ρ 1 (mod2 ℤ.∣ wBits (regW r) ∣ (+ var ρ (regName r) ℤ.+ o)))))
  atPOk W8  r o s x X = atV (sas (regName r) o (+ 8))  (regName r) (wBits (regW r)) o s 7  x X (subst (_< 2 ^ 8) X (mod2-< 8 (+ load ρ 8 (mod2 ℤ.∣ wBits (regW r) ∣ (+ var ρ (regName r) ℤ.+ o)))))
  atPOk W16 r o s x X = atV (sas (regName r) o (+ 16)) (regName r) (wBits (regW r)) o s 15 x X (subst (_< 2 ^ 16) X (mod2-< 16 (+ load ρ 16 (mod2 ℤ.∣ wBits (regW r) ∣ (+ var ρ (regName r) ℤ.+ o)))))
  atPOk W32 r o s x X = atV (sas (regName r) o (+ 32)) (regName r) (wBits (regW r)) o s 31 x X (subst (_< 2 ^ 32) X (mod2-< 32 (+ load ρ 32 (mod2 ℤ.∣ wBits (regW r) ∣ (+ var ρ (regName r) ℤ.+ o)))))
  atPOk W64 r o s x X = atV (sas (regName r) o (+ 64)) (regName r) (wBits (regW r)) o s 63 x X (subst (_< 2 ^ 64) X (mod2-< 64 (+ load ρ 64 (mod2 ℤ.∣ wBits (regW r) ∣ (+ var ρ (regName r) ℤ.+ o)))))

  atRb : ∀ w r o q x → mod2 (bits w) (+ load ρ (bits w) (mod2 ℤ.∣ wBits (regW r) ∣ (+ var ρ (regName r) ℤ.+ o))) ≡ x →
         ∀ (b : Bool) (ms : HM.Maybe AtS) → (HP.if b then HP.maybe HM.Nothing (λ s → HM.Just (atP c r o s w)) ms else HM.Nothing) ≡ HM.Just q →
         Ok (bits w) x q
  atRb w r o q x X false ms        ()
  atRb w r o q x X true  HM.Nothing ()
  atRb w r o q x X true  (HM.Just s) e = subst (Ok (bits w) x) (hjust e) (atPOk w r o s x X)

  atMb : ∀ w a u x q → a ∶ u → IM.eval (MemE w a) ≡ just x → ∀ mr → ptrReg a ≡ mr →
         HP.maybe HM.Nothing (atR c w (ptrOff a)) mr ≡ HM.Just q → Ok (bits w) x q
  atMb w a u x q ha he HM.Nothing  er ()
  atMb w a u x q ha he (HM.Just r) er e =
    let (va , ea , ex) = map-just (λ y → mod2 (bits w) (IM.load (bits w) y)) (IM.eval a) he
    in atRb w r (ptrOff a) q x
            (trans (cong (λ z → mod2 (bits w) (+ load ρ (bits w) z)) (sym (addrR r ha er va ea))) (trans (mem (bits w) va) ex))
            (isPtr (regName r)) (sa (regName r) (ptrOff a) (wBits w)) e

  atOk : ∀ w a u x q → a ∶ u → IM.eval (MemE w a) ≡ just x → atM c w a ≡ HM.Just q → Ok (bits w) x q
  atOk w a u x q ha he e = atMb w a u x q ha he (ptrReg a) refl (ifNo (eqI (wBits w) (+ 1)) e)

  -- ---------------------------------------------------------------------------
  -- An indexed load at a fixed address

  -- (the index term's value: the index's, times the scale)
  ixDef : ∀ {t u} → t ∶ u → IHF t u → ∀ q tv → prE c t ≡ HM.Just q → IM.eval t ≡ just tv →
          Σ ℕ (λ xv → Ok (bits u) xv q ⊗ (tv ≡ mod2 (bits u) (+ xv ℤ.* + 1)))
  ixDef {t} {u} ht ih q tv hq et =
    tv , ih tv q et hq , sym (trans (cong (mod2 (bits u)) (ℤP.*-identityʳ (+ tv))) (mod2-id (bits u) (range M ht et)))

  ixMul : ∀ {x b u} k → x ∶ u → b ∶ u → IHF x u → cntOf b ≡ HM.Just k → ∀ q tv → prE c x ≡ HM.Just q → IM.eval (Bin Mul x b) ≡ just tv →
          Σ ℕ (λ xv → Ok (bits u) xv q ⊗ (tv ≡ mod2 (bits u) (+ xv ℤ.* k)))
  ixMul {x} {b} {u} k hx hb ihx ek q tv hq et =
    let (n , kn , eb) = cntConst k hb ek
        (xv , ex , r1) = bind-just (IM.eval x) _ et
        r2 = trans (sym (cong (λ m → m >>= λ y → IM.binOp Mul (bits (widthOf x)) xv y) eb)) r1
    in xv , ihx xv q ex hq ,
       trans (sym (just-inj r2)) (cong₂ (λ B K → mod2 B (+ xv ℤ.* K)) (cong bits (widthOf-sound hx)) (sym kn))

  ixBin : ∀ o x b u → x ∶ u → b ∶ u → IHF (Bin o x b) u → IHF x u → ∀ mk → mulK (Bin o x b) ≡ mk → ∀ q tv →
          HP.maybe (prE c (Bin o x b)) (λ _ → prE c x) mk ≡ HM.Just q → IM.eval (Bin o x b) ≡ just tv →
          Σ ℕ (λ xv → Ok (bits u) xv q ⊗ (tv ≡ mod2 (bits u) (+ xv ℤ.* HP.maybe (+ 1) HP.id mk)))
  ixBin o x b u hx hb iht ihx HM.Nothing ek q tv hq et = ixDef {Bin o x b} {u} (tBin hx hb) iht q tv hq et
  ixBin Mul x b u hx hb iht ihx (HM.Just k) ek q tv hq et = ixMul k hx hb ihx ek q tv hq et
  ixBin Add x b u hx hb iht ihx (HM.Just k) () q tv hq et
  ixBin Sub x b u hx hb iht ihx (HM.Just k) () q tv hq et
  ixBin And x b u hx hb iht ihx (HM.Just k) () q tv hq et
  ixBin Or x b u hx hb iht ihx (HM.Just k) () q tv hq et
  ixBin Xor x b u hx hb iht ihx (HM.Just k) () q tv hq et
  ixBin UDiv x b u hx hb iht ihx (HM.Just k) () q tv hq et
  ixBin UMod x b u hx hb iht ihx (HM.Just k) () q tv hq et
  ixBin SDiv x b u hx hb iht ihx (HM.Just k) () q tv hq et
  ixBin SMod x b u hx hb iht ihx (HM.Just k) () q tv hq et
  ixBin UMulHi x b u hx hb iht ihx (HM.Just k) () q tv hq et
  ixBin SMulHi x b u hx hb iht ihx (HM.Just k) () q tv hq et
  ixBin (Fp _) x b u hx hb iht ihx (HM.Just k) () q tv hq et

  ixSubOk : ∀ {t u} → t ∶ u → SubIH t u → ∀ q tv → ixSub c t ≡ HM.Just q → IM.eval t ≡ just tv →
            Σ ℕ (λ xv → Ok (bits u) xv q ⊗ (tv ≡ mod2 (bits u) (+ xv ℤ.* ixSc t)))
  ixSubOk (tBin {o} {x} {b} hx hb) (iht , ihx) q tv hq et = ixBin o x b _ hx hb iht ihx (mulK (Bin o x b)) refl q tv hq et
  ixSubOk hh@(tConst lt) ih q tv hq et = ixDef hh ih q tv hq et
  ixSubOk hh@(tReg) ih q tv hq et = ixDef hh ih q tv hq et
  ixSubOk hh@(tMem h) ih q tv hq et = ixDef hh ih q tv hq et
  ixSubOk hh@(tShift ha hc) ih q tv hq et = ixDef hh ih q tv hq et
  ixSubOk hh@(tRel ha hb) ih q tv hq et = ixDef hh ih q tv hq et
  ixSubOk hh@(tLogic ha hb) ih q tv hq et = ixDef hh ih q tv hq et
  ixSubOk hh@(tNot ha) ih q tv hq et = ixDef hh ih q tv hq et
  ixSubOk hh@(tUn ha) ih q tv hq et = ixDef hh ih q tv hq et
  ixSubOk hh@(tZExt lt ha) ih q tv hq et = ixDef hh ih q tv hq et
  ixSubOk hh@(tSExt lt ha) ih q tv hq et = ixDef hh ih q tv hq et
  ixSubOk hh@(tTrunc lt ha) ih q tv hq et = ixDef hh ih q tv hq et
  ixSubOk hh@(tSel hc ha hb) ih q tv hq et = ixDef hh ih q tv hq et
  ixSubOk hh@(tUnk) ih q tv hq et = ixDef hh ih q tv hq et

  -- (the address: the object's plus the index times the scale)
  ixAddr : ∀ B A o k sc xv n tv N → A ℤ.+ o ≡ k → k ≡ + n → tv ≡ mod2 B (+ xv ℤ.* sc) → N ≡ + xv →
           mod2 B ((A ℤ.+ o) ℤ.+ sc ℤ.* N) ≡ mod2 B (+ tv ℤ.+ + n)
  ixAddr B A o k sc xv n tv N ak kn te nx =
    trans (cong₂ (λ K N2 → mod2 B (K ℤ.+ sc ℤ.* N2)) ak nx)
      (trans (cong (mod2 B) (trans (ℤP.+-comm k (sc ℤ.* + xv)) (cong (ℤ._+ k) (ℤP.*-comm sc (+ xv)))))
        (trans (sym (mod2-+ˡ B (+ xv ℤ.* sc) k))
          (cong₂ (λ T K → mod2 B (+ T ℤ.+ K)) (sym te) kn)))

  ixPOk : ∀ w k aw sc nm i o s x vi → CS.eval (pe i) ≡ just vi →
          mod2 (bits w) (+ load ρ (bits w) (mod2 ℤ.∣ aw ∣ ((+ addr ρ nm ℤ.+ o) ℤ.+ sc ℤ.* num (CS.tyOf (pe i)) vi))) ≡ x →
          Ok (bits w) x (ixP c w k aw sc nm i o s)
  ixPOk W1 k aw sc nm i o s x vi ei X = ixV (sis k sc (+ 1)) nm aw (pe i) sc o s 0 x vi ei X (subst (_< 2 ^ 1) X (mod2-< 1 (+ load ρ 1 (mod2 ℤ.∣ aw ∣ ((+ addr ρ nm ℤ.+ o) ℤ.+ sc ℤ.* num (CS.tyOf (pe i)) vi)))))
  ixPOk W8 k aw sc nm i o s x vi ei X = ixV (sis k sc (+ 8)) nm aw (pe i) sc o s 7 x vi ei X (subst (_< 2 ^ 8) X (mod2-< 8 (+ load ρ 8 (mod2 ℤ.∣ aw ∣ ((+ addr ρ nm ℤ.+ o) ℤ.+ sc ℤ.* num (CS.tyOf (pe i)) vi)))))
  ixPOk W16 k aw sc nm i o s x vi ei X = ixV (sis k sc (+ 16)) nm aw (pe i) sc o s 15 x vi ei X (subst (_< 2 ^ 16) X (mod2-< 16 (+ load ρ 16 (mod2 ℤ.∣ aw ∣ ((+ addr ρ nm ℤ.+ o) ℤ.+ sc ℤ.* num (CS.tyOf (pe i)) vi)))))
  ixPOk W32 k aw sc nm i o s x vi ei X = ixV (sis k sc (+ 32)) nm aw (pe i) sc o s 31 x vi ei X (subst (_< 2 ^ 32) X (mod2-< 32 (+ load ρ 32 (mod2 ℤ.∣ aw ∣ ((+ addr ρ nm ℤ.+ o) ℤ.+ sc ℤ.* num (CS.tyOf (pe i)) vi)))))
  ixPOk W64 k aw sc nm i o s x vi ei X = ixV (sis k sc (+ 64)) nm aw (pe i) sc o s 63 x vi ei X (subst (_< 2 ^ 64) X (mod2-< 64 (+ load ρ 64 (mod2 ℤ.∣ aw ∣ ((+ addr ρ nm ℤ.+ o) ℤ.+ sc ℤ.* num (CS.tyOf (pe i)) vi)))))

  ifYes : ∀ {A : Set} (b : Bool) {X : HM.Maybe A} {q : A} → (HP.if b then X else HM.Nothing) ≡ HM.Just q → X ≡ HM.Just q
  ifYes true  e = e
  ifYes false ()

  -- (the object found, the index printed)
  -- An indexed load found, from the index's value: scaled by sc, as q prints it.
  ixFoundG : ∀ w t b u x p k n nm o s sc q → t ∶ u → IM.eval (MemE w (Bin Add t b)) ≡ just x →
             k ≡ + n → IM.eval b ≡ just n → si k sc (wBits w) ≡ HM.Just (MkIx nm o s) →
             (∀ tv → IM.eval t ≡ just tv → Σ ℕ (λ xv → Ok (bits u) xv q ⊗ (tv ≡ mod2 (bits u) (+ xv ℤ.* sc)))) →
             HM.Just (ixP c w k (wBits u) sc nm (exactP (+ suc j) (wBits u) q) o s) ≡ HM.Just p → Ok (bits w) x p
  ixFoundG w t b u x p k n nm o s sc q ht he kn eb eix fact hp2 =
    let (va , ea , ex) = map-just (λ y → mod2 (bits w) (IM.load (bits w) y)) (IM.eval (Bin Add t b)) he
        (tv , et , r1) = bind-just (IM.eval t) _ ea
        r2 = trans (sym (cong (λ m → m >>= λ y → IM.binOp Add (bits (widthOf t)) tv y) eb)) r1
        (xv , oq , te) = fact tv et
        (oi , ni) = exAt u xv q oq
        nx = trans (cong (λ T → num T (Ok.okX oi)) (Ok.okTy oi)) ni
        va2 = trans (sym (just-inj r2)) (cong (λ B → mod2 B (+ tv ℤ.+ + n)) (cong bits (widthOf-sound ht)))
        ad = trans (cong (λ B → mod2 B ((+ addr ρ nm ℤ.+ o) ℤ.+ sc ℤ.* num (CS.tyOf (pe (exactP (+ suc j) (wBits u) q))) (Ok.okX oi))) (wAbs u))
                   (trans (ixAddr (bits u) (+ addr ρ nm) o k sc xv n tv _ (ixs k sc (wBits w) nm o s eix) kn te nx) (sym va2))
    in subst (Ok (bits w) x) (hjust hp2)
         (ixPOk w k (wBits u) sc nm (exactP (+ suc j) (wBits u) q) o s x (Ok.okX oi) (Ok.okEv oi)
                (trans (cong (λ z → mod2 (bits w) (+ load ρ (bits w) z)) ad) (trans (mem (bits w) va) ex)))

  ixFound : ∀ w t b u x p k n nm o s → t ∶ u → b ∶ u → SubIH t u → IM.eval (MemE w (Bin Add t b)) ≡ just x →
            k ≡ + n → IM.eval b ≡ just n → si k (ixSc t) (wBits w) ≡ HM.Just (MkIx nm o s) →
            ixAt c w k (wBits u) t (MkIx nm o s) ≡ HM.Just p → Ok (bits w) x p
  ixFound w t b u x p k n nm o s ht hb sih he kn eb eix hp =
    let (q , hq , hp2) = hbind (ixSub c t) _ hp
    in ixFoundG w t b u x p k n nm o s (ixSc t) q ht he kn eb eix (λ tv et → ixSubOk ht sih q tv hq et) hp2

  -- (the hypothesis for the whole index term)
  subF : ∀ {t u} → t ∶ u → SubIH t u → IHF t u
  subF (tBin hx hb) (iht , ihx) = iht
  subF (tConst lt) ih = ih
  subF tReg ih = ih
  subF (tMem h) ih = ih
  subF (tShift ha hc) ih = ih
  subF (tRel ha hb) ih = ih
  subF (tLogic ha hb) ih = ih
  subF (tNot ha) ih = ih
  subF (tUn ha) ih = ih
  subF (tZExt lt ha) ih = ih
  subF (tSExt lt ha) ih = ih
  subF (tTrunc lt ha) ih = ih
  subF (tSel hc ha hb) ih = ih
  subF tUnk ih = ih

  ixWhFound : ∀ w t b u x p k n nm o s → t ∶ u → SubIH t u → IM.eval (MemE w (Bin Add t b)) ≡ just x →
              k ≡ + n → IM.eval b ≡ just n → si k (+ 1) (wBits w) ≡ HM.Just (MkIx nm o s) →
              ixWhole c w k (wBits u) t (MkIx nm o s) ≡ HM.Just p → Ok (bits w) x p
  ixWhFound w t b u x p k n nm o s ht sih he kn eb eix hp =
    let (q , hq , hp2) = hbind (prE c t) _ hp
    in ixFoundG w t b u x p k n nm o s (+ 1) q ht he kn eb eix (λ tv et → ixDef ht (subF ht sih) q tv hq et) hp2

  ixWhN : ∀ w t b u x p k n → t ∶ u → SubIH t u → IM.eval (MemE w (Bin Add t b)) ≡ just x → k ≡ + n → IM.eval b ≡ just n →
          ∀ mi → si k (+ 1) (wBits w) ≡ mi → HP.maybe HM.Nothing (ixWhole c w k (wBits u) t) mi ≡ HM.Just p → Ok (bits w) x p
  ixWhN w t b u x p k n ht sih he kn eb HM.Nothing ei ()
  ixWhN w t b u x p k n ht sih he kn eb (HM.Just (MkIx nm o s)) ei hp = ixWhFound w t b u x p k n nm o s ht sih he kn eb ei hp

  ixNm : ∀ w t b u x p k n → t ∶ u → b ∶ u → SubIH t u → IM.eval (MemE w (Bin Add t b)) ≡ just x → k ≡ + n → IM.eval b ≡ just n →
         ∀ mi → si k (ixSc t) (wBits w) ≡ mi →
         HP.maybe (HP.maybe HM.Nothing (ixWhole c w k (wBits u) t) (si k (+ 1) (wBits w))) (ixAt c w k (wBits u) t) mi ≡ HM.Just p → Ok (bits w) x p
  ixNm w t b u x p k n ht hb sih he kn eb HM.Nothing ei hp = ixWhN w t b u x p k n ht sih he kn eb (si k (+ 1) (wBits w)) refl hp
  ixNm w t b u x p k n ht hb sih he kn eb (HM.Just (MkIx nm o s)) ei hp = ixFound w t b u x p k n nm o s ht hb sih he kn eb ei hp

  ixCnt : ∀ w t b u x p → t ∶ u → b ∶ u → SubIH t u → IM.eval (MemE w (Bin Add t b)) ≡ just x → ∀ mk → cntOf b ≡ mk →
          HP.maybe HM.Nothing (λ k → ixTry c w k t) mk ≡ HM.Just p → Ok (bits w) x p
  ixCnt w t b u x p ht hb sih he HM.Nothing ek ()
  ixCnt w t b u x p ht hb sih he (HM.Just k) ek hp =
    let (n , kn , eb) = cntConst k hb ek
    in ixNm w t b u x p k n ht hb sih he kn eb (si k (ixSc t) (wBits w)) refl
            (subst (λ v → HP.maybe (HP.maybe HM.Nothing (ixWhole c w k (wBits v) t) (si k (+ 1) (wBits w))) (ixAt c w k (wBits v) t) (si k (ixSc t) (wBits w)) ≡ HM.Just p) (widthOf-sound ht) hp)

  memIxOk : ∀ w a u x p → a ∶ u → IxIH a u → IM.eval (MemE w a) ≡ just x → memIx c w a ≡ HM.Just p → Ok (bits w) x p
  memIxOk w a u x p (tBin {Add} {t} {b} ht hb) sih he hp =
    ixCnt w t b u x p ht hb sih he (cntOf b) refl (ifYes (HP.not (eqI (wBits w) (+ 1))) hp)
  memIxOk w a u x p (tBin {Sub} ht hb) sih he ()
  memIxOk w a u x p (tBin {Mul} ht hb) sih he ()
  memIxOk w a u x p (tBin {And} ht hb) sih he ()
  memIxOk w a u x p (tBin {Or} ht hb) sih he ()
  memIxOk w a u x p (tBin {Xor} ht hb) sih he ()
  memIxOk w a u x p (tBin {UDiv} ht hb) sih he ()
  memIxOk w a u x p (tBin {UMod} ht hb) sih he ()
  memIxOk w a u x p (tBin {SDiv} ht hb) sih he ()
  memIxOk w a u x p (tBin {SMod} ht hb) sih he ()
  memIxOk w a u x p (tBin {UMulHi} ht hb) sih he ()
  memIxOk w a u x p (tBin {SMulHi} ht hb) sih he ()
  memIxOk w a u x p (tBin {(Fp _)} ht hb) sih he ()
  memIxOk w a u x p (tConst lt) sih he ()
  memIxOk w a u x p (tReg) sih he ()
  memIxOk w a u x p (tMem h) sih he ()
  memIxOk w a u x p (tShift ha hc) sih he ()
  memIxOk w a u x p (tRel ha hb) sih he ()
  memIxOk w a u x p (tLogic ha hb) sih he ()
  memIxOk w a u x p (tNot ha) sih he ()
  memIxOk w a u x p (tUn ha) sih he ()
  memIxOk w a u x p (tZExt lt ha) sih he ()
  memIxOk w a u x p (tSExt lt ha) sih he ()
  memIxOk w a u x p (tTrunc lt ha) sih he ()
  memIxOk w a u x p (tSel hc ha hb) sih he ()
  memIxOk w a u x p (tUnk) sih he ()

  memIxNo : ∀ w a u x p → a ∶ u → IHF a u → IxIH a u → IM.eval (MemE w a) ≡ just x → ∀ mq → memIx c w a ≡ mq →
            HP.maybe (prD c (wB a) a HP.>>= λ pa → memP (+ suc j) (wBits w) (wB a) pa) HM.Just mq ≡ HM.Just p → Ok (bits w) x p
  memIxNo w a u x p ha iha ixa he HM.Nothing  eq hp = memOld w a u x p ha iha he hp
  memIxNo w a u x p ha iha ixa he (HM.Just q) eq hp = subst (Ok (bits w) x) (hjust hp) (memIxOk w a u x q ha ixa he eq)

  memNo : ∀ w a u x p → a ∶ u → IHF a u → IxIH a u → IM.eval (MemE w a) ≡ just x → ∀ mq → atM c w a ≡ mq →
          HP.maybe (HP.maybe (prD c (wB a) a HP.>>= λ pa → memP (+ suc j) (wBits w) (wB a) pa) HM.Just (memIx c w a)) HM.Just mq ≡ HM.Just p → Ok (bits w) x p
  memNo w a u x p ha iha ixa he HM.Nothing  eq hp = memIxNo w a u x p ha iha ixa he (memIx c w a) refl hp
  memNo w a u x p ha iha ixa he (HM.Just q) eq hp = subst (Ok (bits w) x) (hjust hp) (atOk w a u x q ha he eq)

  memJ : ∀ w a u x p n → a ∶ u → IHF a u → IxIH a u → IM.eval (MemE w a) ≡ just x → IM.eval a ≡ just n → ∀ mn → sy (+ n) (wBits w) ≡ mn →
         HP.maybe (HP.maybe (HP.maybe (prD c (wB a) a HP.>>= λ pa → memP (+ suc j) (wBits w) (wB a) pa) HM.Just (memIx c w a)) HM.Just (atM c w a)) (λ nm → globM c nm w) mn ≡ HM.Just p → Ok (bits w) x p
  memJ w a u x p n ha iha ixa he ea HM.Nothing    e hp = memNo w a u x p ha iha ixa he (atM c w a) refl hp
  memJ w a u x p n ha iha ixa he ea (HM.Just nm) e hp =
    globAt w nm x p
      (trans (cong (λ z → mod2 (bits w) (+ load ρ (bits w) z)) (syms n (wBits w) nm e))
             (trans (mem (bits w) n)
                    (just-inj (trans (sym (cong (map (λ y → mod2 (bits w) (IM.load (bits w) y))) ea)) he))))
      hp

  memK : ∀ w a u x p → a ∶ u → IHF a u → IxIH a u → IM.eval (MemE w a) ≡ just x → ∀ mk → cntOf a ≡ mk →
         HP.maybe (HP.maybe (HP.maybe (prD c (wB a) a HP.>>= λ pa → memP (+ suc j) (wBits w) (wB a) pa) HM.Just (memIx c w a)) HM.Just (atM c w a)) (λ nm → globM c nm w)
                  (mk HP.>>= λ k → sy k (wBits w)) ≡ HM.Just p → Ok (bits w) x p
  memK w a u x p ha iha ixa he HM.Nothing  ek hp = memNo w a u x p ha iha ixa he (atM c w a) refl hp
  memK w a u x p ha iha ixa he (HM.Just k) ek hp =
    let (n , kn , ea) = cntConst k ha ek
    in memJ w a u x p n ha iha ixa he ea (sy (+ n) (wBits w)) refl
            (subst (λ z → HP.maybe (HP.maybe (HP.maybe (prD c (wB a) a HP.>>= λ pa → memP (+ suc j) (wBits w) (wB a) pa) HM.Just (memIx c w a)) HM.Just (atM c w a)) (λ nm → globM c nm w) (sy z (wBits w)) ≡ HM.Just p) kn hp)

  caseMem : ∀ w a u x p → a ∶ u → IHF a u → IxIH a u →
            IM.eval (MemE w a) ≡ just x → prE c (MemE w a) ≡ HM.Just p → Ok (bits w) x p
  caseMem w a u x p ha iha ixa he hp = memK w a u x p ha iha ixa he (cntOf a) refl hp

  -- ---------------------------------------------------------------------------
  -- A shift by a count masked by a constant k below the width: the count is
  -- below it (c & k ≤ k; each width is a power of two)

  andCase : ∀ o b k → HP.if_then_else_ (isAnd o) (cntOf b) HM.Nothing ≡ HM.Just k → (o ≡ And) ⊗ (cntOf b ≡ HM.Just k)
  andCase And b k h = refl , h
  andCase Add b k ()
  andCase Sub b k ()
  andCase Mul b k ()
  andCase Or b k ()
  andCase Xor b k ()
  andCase UDiv b k ()
  andCase UMod b k ()
  andCase SDiv b k ()
  andCase SMod b k ()
  andCase UMulHi b k ()
  andCase SMulHi b k ()
  andCase (Fp _) b k ()

  lg : W → ℕ
  lg W1  = 0
  lg W8  = 3
  lg W16 = 4
  lg W32 = 5
  lg W64 = 6

  powW : ∀ w → bits w ≡ 2 ^ lg w
  powW W1  = refl
  powW W8  = refl
  powW W16 = refl
  powW W32 = refl
  powW W64 = refl

  andLt : ∀ w wd x n → n < bits w → mod2 wd (+ andN x n) < bits w
  andLt w wd x n h =
    subst (mod2 wd (+ andN x n) <_) (sym (powW w))
      (subst (_< 2 ^ lg w) (sym (mod2-andN wd (andN x n)))
             (andN-<ˡ (lg w) (andN x n) _ (andN-<ʳ (lg w) x n (subst (n <_) (powW w) h))))

  maskBin : ∀ d b n vc w → IM.eval b ≡ just n → IM.eval (Bin And d b) ≡ just vc → n < bits w → vc < bits w
  maskBin d b n vc w eb ev h =
    let (x , ed , r) = bind-just (IM.eval d) _ ev
    in subst (_< bits w) (just-inj (trans (sym (cong (λ m → m >>= λ y → IM.binOp And (bits (widthOf d)) x y) eb)) r))
             (andLt w (bits (widthOf d)) x n h)

  maskCnt : ∀ {e u} k vc → e ∶ u → maskOf e ≡ HM.Just k → IM.eval e ≡ just vc →
            Σ ℕ (λ n → (k ≡ + n) ⊗ (∀ w → n < bits w → vc < bits w))
  maskCnt k vc (tBin {o} {d} {b} hd hb) mk ev =
    let (oe , cb) = andCase o b k mk
        (n , kn , eb) = cntConst k hb cb
    in n , kn , λ w h → maskBin d b n vc w eb (subst (λ o2 → IM.eval (Bin o2 d b) ≡ just vc) oe ev) h
  maskCnt k vc (tConst lt) () ev
  maskCnt k vc tReg () ev
  maskCnt k vc (tMem h) () ev
  maskCnt k vc (tShift ha hc) () ev
  maskCnt k vc (tRel ha hb) () ev
  maskCnt k vc (tLogic ha hb) () ev
  maskCnt k vc (tNot ha) () ev
  maskCnt k vc (tUn ha) () ev
  maskCnt k vc (tZExt lt ha) () ev
  maskCnt k vc (tSExt lt ha) () ev
  maskCnt k vc (tTrunc lt ha) () ev
  maskCnt k vc (tSel hc ha hb) () ev
  maskCnt k vc tUnk () ev

  -- (the shift by a printed count of value vc)
  varAt : ∀ o w va vc pa B y p → Ok (bits w) va pa → CS.eval B ≡ just y → num (CS.tyOf B) y ≡ + vc → vc < bits w →
          shiftB (+ suc j) o (wBits w) B pa ≡ HM.Just p → Ok (bits w) (IM.shOp o (bits w) va vc) p
  varAt Shl W1 va vc pa B y p o eB nB h hp = subst₂ (Ok (bits W1)) (sym (shlV (bits W1) va vc h)) (hjust hp) (ModU.shl-okB 32 pT32 (false , 31 , refl) (bits W1) va pa vc B y (≤ᵇ⇒≤ 1 32 tt) h eB nB o)
  varAt Shl W8 va vc pa B y p o eB nB h hp = subst₂ (Ok (bits W8)) (sym (shlV (bits W8) va vc h)) (hjust hp) (ModU.shl-okB 32 pT32 (false , 31 , refl) (bits W8) va pa vc B y (≤ᵇ⇒≤ 8 32 tt) h eB nB o)
  varAt Shl W16 va vc pa B y p o eB nB h hp = subst₂ (Ok (bits W16)) (sym (shlV (bits W16) va vc h)) (hjust hp) (ModU.shl-okB 32 pT32 (false , 31 , refl) (bits W16) va pa vc B y (≤ᵇ⇒≤ 16 32 tt) h eB nB o)
  varAt Shl W32 va vc pa B y p o eB nB h hp = subst₂ (Ok (bits W32)) (sym (shlV (bits W32) va vc h)) (hjust hp) (ModU.shl-okB 32 pT32 (false , 31 , refl) (bits W32) va pa vc B y (≤ᵇ⇒≤ 32 32 tt) h eB nB o)
  varAt Shl W64 va vc pa B y p o eB nB h hp = subst₂ (Ok (bits W64)) (sym (shlV (bits W64) va vc h)) (hjust hp) (ModU.shl-okB 64 pT64 (false , 63 , refl) (bits W64) va pa vc B y (≤ᵇ⇒≤ 64 64 tt) h eB nB o)
  varAt Shr W1 va vc pa B y p o eB nB h hp = subst₂ (Ok (bits W1)) (sym (shrV (bits W1) va vc h)) (hjust hp) (ModU.shr-okB 32 pT32 (false , 31 , refl) (bits W1) va _ vc B y (≤ᵇ⇒≤ 1 32 tt) h eB nB (exact-ok j1 0 va pa o))
  varAt Shr W8 va vc pa B y p o eB nB h hp = subst₂ (Ok (bits W8)) (sym (shrV (bits W8) va vc h)) (hjust hp) (ModU.shr-okB 32 pT32 (false , 31 , refl) (bits W8) va _ vc B y (≤ᵇ⇒≤ 8 32 tt) h eB nB (exact-ok j1 7 va pa o))
  varAt Shr W16 va vc pa B y p o eB nB h hp = subst₂ (Ok (bits W16)) (sym (shrV (bits W16) va vc h)) (hjust hp) (ModU.shr-okB 32 pT32 (false , 31 , refl) (bits W16) va _ vc B y (≤ᵇ⇒≤ 16 32 tt) h eB nB (exact-ok j1 15 va pa o))
  varAt Shr W32 va vc pa B y p o eB nB h hp = subst₂ (Ok (bits W32)) (sym (shrV (bits W32) va vc h)) (hjust hp) (ModU.shr-okB 32 pT32 (false , 31 , refl) (bits W32) va _ vc B y (≤ᵇ⇒≤ 32 32 tt) h eB nB (exact-ok j1 31 va pa o))
  varAt Shr W64 va vc pa B y p o eB nB h hp = subst₂ (Ok (bits W64)) (sym (shrV (bits W64) va vc h)) (hjust hp) (ModU.shr-okB 64 pT64 (false , 63 , refl) (bits W64) va _ vc B y (≤ᵇ⇒≤ 64 64 tt) h eB nB (exact-ok j1 63 va pa o))
  varAt Sar W1  va vc pa B y p o eB nB h ()
  varAt Sar W8 va vc pa B y p o eB nB h hp = subst₂ (Ok (bits W8)) (sym (sarV (bits W8) va vc h)) (hjust hp) (sar-okB 7 va pa vc B y h eB nB o)
  varAt Sar W16 va vc pa B y p o eB nB h hp = subst₂ (Ok (bits W16)) (sym (sarV (bits W16) va vc h)) (hjust hp) (sar-okB 15 va pa vc B y h eB nB o)
  varAt Sar W32 va vc pa B y p o eB nB h hp = subst₂ (Ok (bits W32)) (sym (sarV (bits W32) va vc h)) (hjust hp) (sar-okB 31 va pa vc B y h eB nB o)
  varAt Sar W64 va vc pa B y p o eB nB h hp = subst₂ (Ok (bits W64)) (sym (sarV (bits W64) va vc h)) (hjust hp) (sar-okB 63 va pa vc B y h eB nB o)

  caseShiftV : ∀ o a e w x p k → a ∶ w → ∀ {u} → e ∶ u →
               (∀ x p → IM.eval a ≡ just x → prE c a ≡ HM.Just p → Ok (bits w) x p) →
               (∀ x p → IM.eval e ≡ just x → prE c e ≡ HM.Just p → Ok (bits u) x p) →
               IM.eval (Shift o a e) ≡ just x → maskOf e ≡ HM.Just k →
               (prE c a HP.>>= λ pa → prE c e HP.>>= λ pc → shiftVP (+ suc j) o (wBits (widthOf a)) (wBits (widthOf e)) k pc pa) ≡ HM.Just p →
               Ok (bits w) x p
  caseShiftV o a e w x p k ha {u} hc iha ihe he mk hp =
    let (pa , epa , q1) = hbind (prE c a) _ hp
        (pc , epc , q2) = hbind (prE c e) _ q1
        (va , ea , r1) = bind-just (IM.eval a) _ he
        (vc , ec , ex) = map-just (IM.shOp o (bits w) va) (IM.eval e)
                                  (subst (λ u2 → map (IM.shOp o (bits u2) va) (IM.eval e) ≡ just x) (widthOf-sound ha) r1)
        (n , kn , bnd) = maskCnt k vc hc mk ec
        q3 = subst (λ kk → shiftVP (+ suc j) o (wBits w) (wBits u) kk pc pa ≡ HM.Just p) kn
               (subst (λ u2 → shiftVP (+ suc j) o (wBits w) (wBits u2) k pc pa ≡ HM.Just p) (widthOf-sound hc)
                 (subst (λ u2 → shiftVP (+ suc j) o (wBits u2) (wBits (widthOf e)) k pc pa ≡ HM.Just p) (widthOf-sound ha) q2))
        (b , xp) = hifM (leI (+ 0) (+ n) HP.&& ltI (+ n) (wBits w)) _ p q3
        xc = exAt u vc pc (ihe vc pc ec epc)
    in subst (λ y → Ok (bits w) y p) ex
             (varAt o w va vc pa (pe (exactP (+ suc j) (wBits u) pc)) (Ok.okX (proj₁ xc)) p (iha va pa ea epa) (Ok.okEv (proj₁ xc))
                    (trans (cong (λ U → num U (Ok.okX (proj₁ xc))) (Ok.okTy (proj₁ xc))) (proj₂ xc))
                    (bnd w (cnt< w n b)) xp)

  -- (a shift a helper prints: the IR's shift, cut to the width it is below)
  shKeq : ∀ o W x y → shvOf (shKC o) W x y ≡ IM.shOp o W x y
  shKeq Shl W x y = refl
  shKeq Shr W x y = refl
  shKeq Sar W x y = refl

  shvCase : ∀ o a e w x p pa pc → a ∶ w → ∀ {u} → e ∶ u →
            (∀ x p → IM.eval a ≡ just x → prE c a ≡ HM.Just p → Ok (bits w) x p) →
            (∀ x p → IM.eval e ≡ just x → prE c e ≡ HM.Just p → Ok (bits u) x p) →
            IM.eval (Shift o a e) ≡ just x → prE c a ≡ HM.Just pa → prE c e ≡ HM.Just pc →
            shvQ (+ suc j) o (wBits (widthOf a)) (wBits (widthOf e)) pa pc ≡ p → Ok (bits w) x p
  shvCase o a e w x p pa pc ha {u} hc iha ihe he epa epc hs =
    let (va , ea , r1) = bind-just (IM.eval a) _ he
        (vc , ec , ex) = map-just (IM.shOp o (bits w) va) (IM.eval e)
                                  (subst (λ u2 → map (IM.shOp o (bits u2) va) (IM.eval e) ≡ just x) (widthOf-sound ha) r1)
    in subst₂ (Ok (bits w))
              (trans (cong (λ v → mod2 (bits w) (+ v)) (shKeq o (bits w) va vc))
                     (trans (cong (λ v → mod2 (bits w) (+ v)) ex) (mod2-id (bits w) (range M (tShift {o} {a} {e} {w} ha hc) he))))
              (subst₂ (λ U V → shvQ (+ suc j) o (wBits U) (wBits V) pa pc ≡ p) (widthOf-sound ha) (widthOf-sound hc) hs)
              (shvQW j1 o w u va vc pa pc (iha va pa ea epa) (ihe vc pc ec epc) (range M ha ea))

  caseShiftR : ∀ o a e w x p k pa pc → a ∶ w → ∀ {u} → e ∶ u →
               (∀ x p → IM.eval a ≡ just x → prE c a ≡ HM.Just p → Ok (bits w) x p) →
               (∀ x p → IM.eval e ≡ just x → prE c e ≡ HM.Just p → Ok (bits u) x p) →
               IM.eval (Shift o a e) ≡ just x → maskOf e ≡ HM.Just k → prE c a ≡ HM.Just pa → prE c e ≡ HM.Just pc →
               ∀ r → shiftVP (+ suc j) o (wBits (widthOf a)) (wBits (widthOf e)) k pc pa ≡ r →
               HP.maybe (HM.Just (shvQ (+ suc j) o (wBits (widthOf a)) (wBits (widthOf e)) pa pc)) HM.Just r ≡ HM.Just p → Ok (bits w) x p
  caseShiftR o a e w x p k pa pc ha hc iha ihe he mk epa epc (HM.Just p2) er q =
    caseShiftV o a e w x p k ha hc iha ihe he mk
      (trans (cong (λ m → m HP.>>= λ qa → prE c e HP.>>= λ qc → shiftVP (+ suc j) o (wBits (widthOf a)) (wBits (widthOf e)) k qc qa) epa)
             (trans (cong (λ m → m HP.>>= λ qc → shiftVP (+ suc j) o (wBits (widthOf a)) (wBits (widthOf e)) k qc pa) epc)
                    (trans er q)))
  caseShiftR o a e w x p k pa pc ha hc iha ihe he mk epa epc HM.Nothing er q =
    shvCase o a e w x p pa pc ha hc iha ihe he epa epc (hjust q)

  caseShiftM : ∀ o a e w x p → a ∶ w → ∀ {u} → e ∶ u →
               (∀ x p → IM.eval a ≡ just x → prE c a ≡ HM.Just p → Ok (bits w) x p) →
               (∀ x p → IM.eval e ≡ just x → prE c e ≡ HM.Just p → Ok (bits u) x p) →
               IM.eval (Shift o a e) ≡ just x → ∀ mm → maskOf e ≡ mm →
               shiftE (+ suc j) o (wBits (widthOf a)) (wBits (widthOf e)) HM.Nothing mm (prE c a) (prE c e) ≡ HM.Just p →
               Ok (bits w) x p
  caseShiftM o a e w x p ha hc iha ihe he (HM.Just k) mk hp =
    let (pa , epa , q1) = hbind (prE c a) _ hp
        (pc , epc , q2) = hbind (prE c e) _ q1
    in caseShiftR o a e w x p k pa pc ha hc iha ihe he mk epa epc
                  (shiftVP (+ suc j) o (wBits (widthOf a)) (wBits (widthOf e)) k pc pa) refl q2
  caseShiftM o a e w x p ha hc iha ihe he HM.Nothing mk hp =
    let (pa , epa , q1) = hbind (prE c a) _ hp
        (pc , epc , q2) = hbind (prE c e) _ q1
    in shvCase o a e w x p pa pc ha hc iha ihe he epa epc (hjust q2)

  caseShiftK : ∀ o a e w x p → a ∶ w → ∀ {u} → e ∶ u →
               (∀ x p → IM.eval a ≡ just x → prE c a ≡ HM.Just p → Ok (bits w) x p) →
               (∀ x p → IM.eval e ≡ just x → prE c e ≡ HM.Just p → Ok (bits u) x p) →
               IM.eval (Shift o a e) ≡ just x → ∀ mk → cntOf e ≡ mk →
               shiftE (+ suc j) o (wBits (widthOf a)) (wBits (widthOf e)) mk (maskOf e) (prE c a) (prE c e) ≡ HM.Just p →
               Ok (bits w) x p
  caseShiftK o a e w x p ha hc iha ihe he HM.Nothing ek hp = caseShiftM o a e w x p ha hc iha ihe he (maskOf e) refl hp
  caseShiftK o a e w x p ha hc iha ihe he (HM.Just k) ek hp =
    let (pa , epa , q2) = hbind (prE c a) _ hp
        (n , kn , ec) = cntConst k hc ek
        (va , ea , r1) = bind-just (IM.eval a) _ he
    in subst (λ y → Ok (bits w) y p)
             (just-inj (trans (sym (cong (map (IM.shOp o (bits w) va)) ec))
                              (subst (λ u → map (IM.shOp o (bits u) va) (IM.eval e) ≡ just x) (widthOf-sound ha) r1)))
             (shiftAt o w n va pa p (iha va pa ea epa)
                      (subst (λ u → shiftP (+ suc j) o (wBits u) (+ n) pa ≡ HM.Just p) (widthOf-sound ha)
                             (subst (λ kk → shiftP (+ suc j) o (wBits (widthOf a)) kk pa ≡ HM.Just p) kn q2)))

  caseShift : ∀ o a e w x p → a ∶ w → ∀ {u} → e ∶ u →
              (∀ x p → IM.eval a ≡ just x → prE c a ≡ HM.Just p → Ok (bits w) x p) →
              (∀ x p → IM.eval e ≡ just x → prE c e ≡ HM.Just p → Ok (bits u) x p) →
              IM.eval (Shift o a e) ≡ just x → prE c (Shift o a e) ≡ HM.Just p → Ok (bits w) x p
  caseShift o a e w x p ha hc iha ihe he hp = caseShiftK o a e w x p ha hc iha ihe he (cntOf e) refl hp


  -- ---------------------------------------------------------------------------
  -- The printer is right

  subIH : ∀ {t u} → t ∶ u → SubIH t u
  andIH : ∀ {a u} → a ∶ u → AndIH a u
  ixIH : ∀ {a u} → a ∶ u → IxIH a u

  prD-ok : ∀ {e w} → e ∶ w → IHD e w
  prD-ok (tConst {w} {n} lt) m le x p he hp = trunc-ok (caseConst w n x p lt he hp) (suc m) le
  prD-ok (tReg {MkReg nm w}) m le x p he hp = trunc-ok (caseReg nm w x p he hp) (suc m) le
  prD-ok (tMem {w} {a} {u} h) m le x p he hp = trunc-ok (caseMem w a u x p h (full h (prD-ok h)) (ixIH h) he hp) (suc m) le
  prD-ok (tBin {o} {a} {b} {w} ha hb) m le x p he hp = caseBin o a b w m x p ha hb le (prD-ok ha) (prD-ok hb) (andIH ha) he hp
  prD-ok (tShift {o} {a} {e} {w} ha hc) m le x p he hp = trunc-ok (caseShift o a e w x p ha hc (full ha (prD-ok ha)) (full hc (prD-ok hc)) he hp) (suc m) le
  prD-ok (tRel {o} {a} {b} {w} ha hb) m le x p he hp = trunc-ok (caseRel o a b w x p ha hb (full ha (prD-ok ha)) (full hb (prD-ok hb)) he hp) (suc m) le
  prD-ok (tLogic {LAnd} {a} {b} ha hb) m le x p he hp = trunc-ok (caseAnd a b x p ha hb (full ha (prD-ok ha)) (full hb (prD-ok hb)) he hp) (suc m) le
  prD-ok (tLogic {LOr} {a} {b} ha hb) m le x p he hp = trunc-ok (caseOr a b x p ha hb (full ha (prD-ok ha)) (full hb (prD-ok hb)) he hp) (suc m) le
  prD-ok (tNot {a} ha) m le x p he hp = trunc-ok (caseNot a x p ha (full ha (prD-ok ha)) he hp) (suc m) le
  prD-ok (tUn {Neg} {a} {w} ha) m le x p he hp = caseNeg a w m x p ha le (prD-ok ha) he hp
  prD-ok (tUn {Inv} {a} {w} ha) m le x p he hp = caseInv a w m x p ha le (prD-ok ha) he hp
  prD-ok (tUn {Popcnt} {a} {w} ha) m le x p he hp =
    trunc-ok (caseBitG CPop popcnt popcnt-≤ (λ n e → refl) (λ n e → refl) Popcnt a (widthOf a) w x p (λ n v → refl)
                       (full ha (prD-ok ha)) (widthOf-sound ha) he hp) (suc m) le
  prD-ok (tUn {Ctz} {a} {w} ha) m le x p he hp =
    trunc-ok (caseBitG CCtz ctz ctz-≤ (λ n e → refl) (λ n e → refl) Ctz a (widthOf a) w x p (λ n v → refl)
                       (full ha (prD-ok ha)) (widthOf-sound ha) he hp) (suc m) le
  prD-ok (tUn {Clz} {a} {w} ha) m le x p he hp =
    trunc-ok (caseBitG CClz clz clz-≤ (λ n e → refl) (λ n e → refl) Clz a (widthOf a) w x p (λ n v → refl)
                       (full ha (prD-ok ha)) (widthOf-sound ha) he hp) (suc m) le
  prD-ok (tUn {Sat32} {a} {w} ha) m le x p he hp = trunc-ok (caseSat a (widthOf a) w x p (full ha (prD-ok ha)) (widthOf-sound ha) he hp) (suc m) le
  prD-ok (tUn {FpTo _} ha) m le x p he ()
  prD-ok (tZExt {w} {v} {a} lt ha) m le x p he hp = caseZExt v w a m x p lt ha le (prD-ok ha) (full ha (prD-ok ha)) he hp
  prD-ok (tSExt {w} {v} {a} lt ha) m le x p he hp = caseSExt v w a m x p ha le (prD-ok ha) (full ha (prD-ok ha)) he hp
  prD-ok (tTrunc {w} {v} {a} lt ha) m le x p he hp = caseTrunc v w a m x p lt ha le (prD-ok ha) he hp
  prD-ok (tSel {x0} {a} {b} {w} hc ha hb) m le x p he hp = caseSel x0 a b w m x p hc ha hb le (full hc (prD-ok hc)) (prD-ok ha) (prD-ok hb) he hp
  prD-ok tUnk m le x p he ()

  subIH hh@(tBin hx hb) = full hh (prD-ok hh) , full hx (prD-ok hx)
  subIH hh@(tConst lt) = full hh (prD-ok hh)
  subIH hh@(tReg) = full hh (prD-ok hh)
  subIH hh@(tMem h) = full hh (prD-ok hh)
  subIH hh@(tShift ha hc) = full hh (prD-ok hh)
  subIH hh@(tRel ha hb) = full hh (prD-ok hh)
  subIH hh@(tLogic ha hb) = full hh (prD-ok hh)
  subIH hh@(tNot ha) = full hh (prD-ok hh)
  subIH hh@(tUn ha) = full hh (prD-ok hh)
  subIH hh@(tZExt lt ha) = full hh (prD-ok hh)
  subIH hh@(tSExt lt ha) = full hh (prD-ok hh)
  subIH hh@(tTrunc lt ha) = full hh (prD-ok hh)
  subIH hh@(tSel hc ha hb) = full hh (prD-ok hh)
  subIH hh@(tUnk) = full hh (prD-ok hh)

  ixIH (tBin ht hb) = subIH ht
  ixIH (tConst lt) = tt
  ixIH (tReg) = tt
  ixIH (tMem h) = tt
  ixIH (tShift ha hc) = tt
  ixIH (tRel ha hb) = tt
  ixIH (tLogic ha hb) = tt
  ixIH (tNot ha) = tt
  ixIH (tUn ha) = tt
  ixIH (tZExt lt ha) = tt
  ixIH (tSExt lt ha) = tt
  ixIH (tTrunc lt ha) = tt
  ixIH (tSel hc ha hb) = tt
  ixIH (tUnk) = tt

  andIH (tBin hx hb) = prD-ok hx
  andIH (tConst lt) = tt
  andIH (tReg) = tt
  andIH (tMem h) = tt
  andIH (tShift ha hc) = tt
  andIH (tRel ha hb) = tt
  andIH (tLogic ha hb) = tt
  andIH (tNot ha) = tt
  andIH (tUn ha) = tt
  andIH (tZExt lt ha) = tt
  andIH (tSExt lt ha) = tt
  andIH (tTrunc lt ha) = tt
  andIH (tSel hc ha hb) = tt
  andIH (tUnk) = tt

  -- All of its bits: x itself
  prE-ok : ∀ {e w} → e ∶ w → ∀ x p → IM.eval e ≡ just x → prE c e ≡ HM.Just p → Ok (bits w) x p
  prE-ok h = full h (prD-ok h)

  prE-static : ∀ {e w} p → e ∶ w → prE c e ≡ HM.Just p → Static p
  prE-static {e} p h hp = prD-static h (wB e) (wPosS (widthOf e)) p hp

  -- ---------------------------------------------------------------------------
  -- What a pointer variable is given: the address the expression is

  -- (an offset one back of all the addresses is the same)
  dropM : ∀ w z → mod2 w (z ℤ.- + modulus w) ≡ mod2 w z
  dropM w z = trans (cong (λ v → mod2 w (z ℤ.+ v)) (sym (ℤP.-1*i≡-i (+ modulus w)))) (%ℕ-+ℤkd z (ℤ.- + 1) (modulus w) ⦃ m^n≢0 2 w ⦄)

  pw2 : ∀ w → pow2 (wBits w) ≡ + modulus (bits w)
  pw2 W1  = refl
  pw2 W8  = refl
  pw2 W16 = refl
  pw2 W32 = refl
  pw2 W64 = refl

  normB : ∀ w z k (b : Bool) → mod2 (bits w) (z ℤ.+ (HP.if b then subI k (pow2 (wBits w)) else k)) ≡ mod2 (bits w) (z ℤ.+ k)
  normB w z k false = refl
  normB w z k true  =
    trans (cong (λ v → mod2 (bits w) (z ℤ.+ (k ℤ.- v))) (pw2 w))
          (trans (cong (mod2 (bits w)) (sym (ℤP.+-assoc z k (ℤ.- + modulus (bits w))))) (dropM (bits w) (z ℤ.+ k)))

  eq0 : ∀ z → eqI z (+ 0) ≡ true → z ≡ + 0
  eq0 (+ zero)  e = refl
  eq0 (+ suc m) ()
  eq0 -[1+ m ]  ()

  andIf : ∀ {A : Set} (b1 b2 : Bool) {X : HM.Maybe A} {q : A} → (HP.if (b1 HP.&& b2) then X else HM.Nothing) ≡ HM.Just q → (b2 ≡ true) ⊗ (X ≡ HM.Just q)
  andIf true  true  e = refl , e
  andIf true  false ()
  andIf false b2    ()

  -- (whole elements on)
  stepJOk : ∀ q aw k sz pe → stepJ q aw k sz ≡ HM.Just pe → (pe ≡ PStep q aw (divI k sz) sz) ⊗ (divI k sz ℤ.* sz ≡ k)
  stepJOk q aw k sz pe e =
    let (m0 , e2) = andIf (ltI (+ 0) sz) (eqI (modI k sz) (+ 0)) e
    in sym (hjust e2) , trans (ℤP.*-comm (divI k sz) sz) (sym (ℤP.i-j≡0⇒i≡j k (sz ℤ.* divI k sz) (eq0 (modI k sz) m0)))

  -- (the size of p's elements)
  stepE : ∀ nm w k x pe → x ≡ mod2 ℤ.∣ wBits w ∣ (+ var ρ nm ℤ.+ k) → ∀ (ms : HM.Maybe ℤ) →
          HP.maybe HM.Nothing (stepJ nm (wBits w) (normOff (wBits w) k)) ms ≡ HM.Just pe → CS.evalP pe ≡ just x
  stepE nm w k x pe X HM.Nothing ()
  stepE nm w k x pe X (HM.Just sz) hp =
    let (epe , dk) = stepJOk nm (wBits w) (normOff (wBits w) k) sz pe hp
    in trans (cong (λ q → CS.evalP q) epe)
             (cong just (sym (trans X (trans (cong (λ B → mod2 B (+ var ρ nm ℤ.+ k)) (wAbs w))
                  (sym (trans (cong (λ B → mod2 B (+ var ρ nm ℤ.+ divI (normOff (wBits w) k) sz ℤ.* sz)) (wAbs w))
                              (trans (cong (λ K → mod2 (bits w) (+ var ρ nm ℤ.+ K)) dk)
                                     (normB w (+ var ρ nm) k (leI (pow2 (subI (wBits w) (+ 1))) k)))))))))

  stepOk : ∀ p r k x pe → x ≡ mod2 ℤ.∣ wBits (regW r) ∣ (+ var ρ (regName r) ℤ.+ k) → ∀ (b : Bool) → eqI k (+ 0) ≡ b →
           (HP.if b then HM.Just (PVar (regName r))
            else HP.maybe HM.Nothing (stepJ (regName r) (wBits (regW r)) (normOff (wBits (regW r)) k)) (elm p)) ≡ HM.Just pe →
           CS.evalP pe ≡ just x
  stepOk p (MkReg nm w) k x pe X true eb hp =
    trans (cong (λ q → CS.evalP q) (sym (hjust hp)))
          (cong just (sym (trans X (trans (cong (λ K → mod2 ℤ.∣ wBits w ∣ (+ var ρ nm ℤ.+ K)) (eq0 k eb))
                                          (sym (regAddr nm w (var ρ nm) (cong just (sym (regs (MkReg nm w))))))))))
  stepOk p (MkReg nm w) k x pe X false eb hp = stepE nm w k x pe X (elm p) hp


  -- (else the number, converted)
  castOk : ∀ {e w} p → e ∶ w → ∀ x pq → IM.eval e ≡ just x → castPE c p e ≡ HM.Just pq → CS.evalP pq ≡ just x
  castOk {e} {w} p h x pq ex hp =
    let (a , ea , hp2) = hbind (prE c e) _ hp
        o = subst (λ v → Ok (bits v) x a) (sym (widthOf-sound h)) (prE-ok h x a ex ea)
        (oi , ni) = exAt (widthOf e) x a o
        nx = trans (cong (λ T → num T (Ok.okX oi)) (Ok.okTy oi)) ni
        lt = subst (λ v → x < 2 ^ bits v) (sym (widthOf-sound h)) (range M h ex)
    in trans (cong (λ q → CS.evalP q) (sym (hjust hp2)))
             (trans (cong (λ m → m >>= λ v → just (mod2 ℤ.∣ wBits (widthOf e) ∣ (num (CS.tyOf (pe (exactP (+ suc j) (wBits (widthOf e)) a))) v))) (Ok.okEv oi))
                    (cong just (trans (cong₂ mod2 (wAbs (widthOf e)) nx) (mod2-id (bits (widthOf e)) lt))))

  ptrSm : ∀ {e w} p → e ∶ w → ∀ x pe → IM.eval e ≡ just x → ∀ r → ptrReg e ≡ HM.Just r → ∀ (b : Bool) (ms : HM.Maybe PE) → stepP c p r (ptrOff e) ≡ ms →
         HP.maybe (castPE c p e) HM.Just (HP.if b then ms else HM.Nothing) ≡ HM.Just pe → CS.evalP pe ≡ just x
  ptrSm p h x pe ex r er false ms es hp = castOk p h x pe ex hp
  ptrSm p h x pe ex r er true HM.Nothing es hp = castOk p h x pe ex hp
  ptrSm {e} p h x pe ex r er true (HM.Just q) es hp =
    trans (cong (λ z → CS.evalP z) (sym (hjust hp)))
          (stepOk p r (ptrOff e) x q (addrR r h er x ex) (eqI (ptrOff e) (+ 0)) refl es)

  ptrOk : ∀ {e w} p → e ∶ w → ∀ x pe → IM.eval e ≡ just x → ∀ (mr : HM.Maybe Reg) → ptrReg e ≡ mr →
          HP.maybe (castPE c p e) HM.Just (mr HP.>>= λ q → HP.if same p (regName q) then stepP c p q (ptrOff e) else HM.Nothing) ≡ HM.Just pe →
          CS.evalP pe ≡ just x
  ptrOk p h x pe ex HM.Nothing er hp = castOk p h x pe ex hp
  ptrOk {e} p h x pe ex (HM.Just r) er hp = ptrSm p h x pe ex r er (same p (regName r)) (stepP c p r (ptrOff e)) refl hp


  -- So what a pointer variable is given gives the expression's address.
  prP-ok : ∀ {e w} p → e ∶ w → ∀ x pe → IM.eval e ≡ just x → prP c p e ≡ HM.Just pe → CS.evalP pe ≡ just x
  prP-ok {e} p h x pe ex hp = ptrOk p h x pe ex (ptrReg e) refl hp
