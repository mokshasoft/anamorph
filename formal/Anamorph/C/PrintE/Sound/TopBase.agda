-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: Anamorph.C.PrintE is compiled by agda2hs.)
--
-- The expression printer is right (plan 0.16, section 4, C6b): the lemmas
-- of the forms that Anamorph.C.PrintE.Sound.Top assembles, under the same
-- parameters (constants and registers, operators, comparisons, truths and
-- widths, shifts by a constant count). Its own module, so that Top is
-- checked within its memory cap.
module Anamorph.C.PrintE.Sound.TopBase where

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
open import Anamorph.C.PrintE renaming (shK to shKC) using (P; MkP; Flt; MkFlt; IxB; MkIxB; fltP; fltE; prBin; prRel; prMem; bitP; satP; hiP; hiU; hiH; shvQ; selP; shlP; sameTy; ixWhole; ixTry; andIn; andNest; andFold; dLeft; asSigned; prP; castPE; stepP; stepJ; normOff; globM; Ix; MkIx; ixSub; memIx; ixAt; ixP; ixSc; mulK; atM; atR; atP; ptrReg; ptrOff; regOf; pe; pt; commonTy; promote; PCfg; MkPCfg; prE; constP; regP; binC; binP; divP; memP; cntOf; shiftP; maskOf; isAnd; shiftB; shiftVP; shiftE; wideTy; wBits; relC; relP; relQ; eqS; truthP; exactP; signedP)
open import Anamorph.Prim using (eqI; ltI; leI; pow2; subI; modI; divI)
open import Anamorph.C.Syntax using (CUop; CClz; CCtz; CPop; CE; EVar; PE; PVar; PStep; PCast; ELit; EGlob; EPAt; EIx; AtS; CTy; Ty; COp; CAdd; CSub; CMul; CAnd; COr; CXor; CEq; CNe; CLt; CGt; CLe; CGe; CLAnd; CLOr; CNot; CNeg; CInv; CShl; CShr; CDiv; CMod; EBin; EUn; ECast; ESel)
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
open import Anamorph.C.PrintE using (prD; dLeft; wB; arithP; shrK; asSigned; sOp; negP; invP; sdivP; pneg; pw; pib; cTyW)
import Anamorph.C.PrintE as PE
open import Anamorph.Prim using (minI; maxI; bitLenI; andI)
open import Anamorph.C.PrintE.Sound.Static using (module ST)
open import Anamorph.C.PrintE.Sound.Ops using (module OpsM)
open import Anamorph.C.PrintE.Sound.Forms using (module FM; sameEq)
open import Anamorph.C.PrintE.Sound.Unary using (module UM)
open import Anamorph.C.PrintE.Sound.Base using (bitCut; T-true)
open import Anamorph.C.PrintE.Sound.BitCases using (gtF)
open import Anamorph.C.IntLaws using (le-T; lt-T; ∧-r)
open import Anamorph.C.PrintE.Sound.Widen using (hand-l; handR; notF; module WU)
open import Anamorph.C.PrintE.Sound.Arith using (mul-nat)
open import Anamorph.Word using (umulhi)
import Data.Nat.Properties as NatP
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

-- (eqI's meaning)
eqI≡ : ∀ a b → eqI a b ≡ true → a ≡ b
eqI≡ (+ m) (+ n) e = cong +_ (ℕP.≡ᵇ⇒≡ m n (subst T (sym e) tt))
eqI≡ -[1+ m ] -[1+ n ] e = cong -[1+_] (ℕP.≡ᵇ⇒≡ m n (subst T (sym e) tt))
eqI≡ (+ m) -[1+ n ] ()
eqI≡ -[1+ m ] (+ n) ()

module TopB (M : Machine) (j : ℕ) (ρ : CEnv) (sg : HP.String → Bool) (sy : ℤ → ℤ → HM.Maybe HP.String) (isPtr : HP.String → Bool)
           (sa : HP.String → ℤ → ℤ → HM.Maybe AtS) (sas : HP.String → ℤ → ℤ → Bool)
           (si : ℤ → ℤ → ℤ → HM.Maybe Ix) (sis : ℤ → ℤ → ℤ → Bool)
           (same : HP.String → HP.String → Bool) (elm : HP.String → HM.Maybe ℤ) (pty : HP.String → HP.String)
           (vw : HP.String → ℤ)
           (j6 : 6 ≤ j) (j31 : j < 32)
           (regs : ∀ r → wBits (regW r) ≡ vw (regName r) → var ρ (regName r) ≡ mod2 (bits (regW r)) (Machine.reg M (regName r)))
           (mem : ∀ w2 x → mod2 w2 (+ load ρ w2 x) ≡ mod2 w2 (IMeaning.load M w2 x))
           (syms : ∀ k n nm → sy (+ k) n ≡ HM.Just nm → addr ρ nm ≡ k)
           (ixs : ∀ k sc n nm o s → si k sc n ≡ HM.Just (MkIx nm o s) → + addr ρ nm ℤ.+ o ≡ k)
           (fl : Expr → HM.Maybe Flt)
           (flts : ∀ e s b x → fl e ≡ HM.Just (MkFlt s b) → IMeaning.eval M e ≡ just x → var ρ s ≡ x)
           (ixb : ℤ → ℤ → HM.Maybe IxB) where
  open CMeaning j ρ
  module IM = IMeaning M

  c : PCfg
  c = MkPCfg (+ suc j) sg sy isPtr sa sas si sis same elm pty fl ixb vw

  j1 : 1 ≤ j
  j1 = ≤-trans (ℕ.s≤s ℕ.z≤n) j6

  -- ---------------------------------------------------------------------------
  -- Constants and registers

  -- ---------------------------------------------------------------------------
  -- What the float printer prints: the premise says its text holds the value

  fltV : ∀ e w x b s → e ∶ w → IM.eval e ≡ just x → fl e ≡ HM.Just (MkFlt s b) → Ok (bits w) x (fltP c (MkFlt s b) (widthOf e))
  fltV e w x b s ht he hf =
    subst (λ v → Ok (bits w) x (fltP c (MkFlt s b) v)) (sym (widthOf-sound ht))
      (reg-ok (λ _ → b) (λ _ _ → HM.Nothing) (λ _ → false) (λ _ _ _ → HM.Nothing) (λ _ _ _ → false) (λ _ _ _ → HM.Nothing) (λ _ _ _ → false)
              (λ _ _ → false) (λ _ → HM.Nothing) (λ v → v) (λ _ → HM.Nothing) (λ _ _ → HM.Nothing) (λ _ → wBits (widthOf e)) s w x (flts e s b x hf he) (range M ht he))

  fltF : ∀ e w x p (f : Flt) → e ∶ w → IM.eval e ≡ just x → fl e ≡ HM.Just f → HM.Just (fltP c f (widthOf e)) ≡ HM.Just p → Ok (bits w) x p
  fltF e w x p (MkFlt s b) ht he hf hp = subst (Ok (bits w) x) (hjust hp) (fltV e w x b s ht he hf)

  fltOk : ∀ e w x p → e ∶ w → IM.eval e ≡ just x → fltE c e ≡ HM.Just p → Ok (bits w) x p
  fltOk e w x p ht he hp =
    let (f , hf , hp2) = hbind (fl e) _ hp
    in fltF e w x p f ht he hf hp2

  vSt : ∀ s b m neg k → Static (MkP (EVar s (Ty b (+ suc m))) (promote (+ suc j) (Ty b (+ suc m))) neg (+ k))
  vSt s b m neg k = st (sym (promote-eq j b (suc m))) (promote-sh j b m) (k , refl)

  fltS : ∀ b w s → Static (fltP c (MkFlt s b) w)
  fltS true  W1  s = vSt s true 7 false 1
  fltS true  W8  s = vSt s true 7 true 8
  fltS true  W16 s = vSt s true 15 true 16
  fltS true  W32 s = vSt s true 31 true 32
  fltS true  W64 s = vSt s true 63 true 64
  fltS false W1  s = vSt s false 7 false 1
  fltS false W8  s = vSt s false 7 false 8
  fltS false W16 s = vSt s false 15 false 16
  fltS false W32 s = vSt s false 31 false 32
  fltS false W64 s = vSt s false 63 false 64

  fltFS : ∀ e p (f : Flt) → HM.Just (fltP c f (widthOf e)) ≡ HM.Just p → Static p
  fltFS e p (MkFlt s b) hp = subst Static (hjust hp) (fltS b (widthOf e) s)

  fltSt : ∀ e p → fltE c e ≡ HM.Just p → Static p
  fltSt e p hp =
    let (f , _ , hp2) = hbind (fl e) _ hp
    in fltFS e p f hp2

  -- (one of two printings: the first where it prints)
  orE : ∀ {A : Set} (m : HM.Maybe P) X p → (m ≡ HM.Just p → A) → (X ≡ HM.Just p → A) → HP.maybe X HM.Just m ≡ HM.Just p → A
  orE (HM.Just q) X p k1 k2 hp = k1 hp
  orE HM.Nothing X p k1 k2 hp = k2 hp

  caseConst : ∀ w n x p → n < 2 ^ bits w → IM.eval (Const w (+ n)) ≡ just x → prE c (Const w (+ n)) ≡ HM.Just p →
              Ok (bits w) x p
  caseConst w n x p lt he hp =
    subst₂ (Ok (bits w)) (trans (sym (mod2-id (bits w) lt)) (just-inj he)) (hjust hp) (const-ok w n lt)

  -- (a register read at its variable's width, regAt's test)
  caseRegB : ∀ nm w x p b → eqI (wBits w) (vw nm) ≡ b → IM.eval (RegE (MkReg nm w)) ≡ just x →
             HP.maybe HM.Nothing (λ q → HM.Just (regP c q)) (HP.if b then HM.Just (MkReg nm w) else HM.Nothing) ≡ HM.Just p →
             Ok (bits w) x p
  caseRegB nm w x p true eb he hp =
    subst₂ (Ok (bits w)) (just-inj he) (hjust hp)
           (reg-ok sg sy isPtr sa sas si sis same elm pty fl ixb vw nm w (mod2 (bits w) (Machine.reg M nm))
                   (regs (MkReg nm w) (eqI≡ (wBits w) (vw nm) eb)) (mod2-< (bits w) (Machine.reg M nm)))
  caseRegB nm w x p false eb he ()

  caseReg : ∀ nm w x p → IM.eval (RegE (MkReg nm w)) ≡ just x →
            HP.maybe HM.Nothing (λ q → HM.Just (regP c q)) (PE.regAt c (MkReg nm w)) ≡ HM.Just p →
            Ok (bits w) x p
  caseReg nm w x p he hp = caseRegB nm w x p (eqI (wBits w) (vw nm)) refl he hp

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
  open WU j ρ using (castWP-ok)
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
  SubIH (Shift o a b) u = IHF (Shift o a b) u ⊗ IHF a u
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
  IxIH (Bin o t b) u = SubIH t u ⊗ SubIH b u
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
  exNF n a sa = exSel a n (HP.not (pneg a) HP.&& leI (pw a) (+ n)) (ltI (+ n) (+ 64) HP.&& HP.not (cTyW (+ n))) (exTrue n a sa)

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
  shrW : ∀ m va pa n → n < suc m → suc m ≤ 64 → Ok (suc m) va pa → Ok (suc m) (shiftRℕ va n) (shrK (+ suc j) (+ n) (exactP (+ suc j) (+ suc m) pa))
  shrW m va pa n h l64 o =
    ShrK.res (exactP (+ suc j) (+ suc m) pa) (exact-ok j1 m va pa o) (proj₁ (exNF (suc m) pa (okSt o)))
             (proj₁ (proj₂ (exNF (suc m) pa (okSt o)))) (proj₁ (proj₂ (proj₂ (exNF (suc m) pa (okSt o))))) (proj₂ (proj₂ (proj₂ (exNF (suc m) pa (okSt o)))))
             l64 n h

  -- (the high half, unsigned, of two numbers of 32 bits or fewer: their
  -- product in 64 bits, shifted)
  hiU-okM : ∀ m va vb pa pb → suc m ℕ.+ suc m ≤ 64 → Ok (suc m) va pa → Ok (suc m) vb pb →
            Ok (suc m) (umulhi (suc m) va vb) (hiU (+ suc j) (+ suc m) pa pb)
  hiU-okM m va vb pa pb l oa ob =
    let m64 = ≤-trans (NatP.m≤m+n (suc m) (suc m)) l
        m63 = <-≤-trans (NatP.m<m+n (suc m) (ℕ.s≤s ℕ.z≤n)) l
        ca = castWP-ok 63 pT64 (exactP (+ suc j) (+ suc m) pa) (zext-ok (exact-ok j1 m va pa oa) 64 m64) NatP.≤-refl
        cb = zext-ok (exact-ok j1 m vb pb ob) 64 m64
        om = mulP-ok 64 va vb _ _ ca cb NatP.≤-refl
        lt = <-≤-trans (mul-nat (suc m) (suc m) va vb (ok-< oa) (ok-< ob)) (^-monoʳ-≤ 2 l)
        eX = trans (cong (mod2 64) (ℤP.pos-distrib-* va vb)) (mod2-id 64 lt)
        ot = trunc-ok (shrW 63 _ _ (suc m) m63 NatP.≤-refl om) (suc m) m64
    in subst (λ v → Ok (suc m) v (hiU (+ suc j) (+ suc m) pa pb))
             (trans (cong (λ z → mod2 (suc m) (+ shiftRℕ z (suc m))) eX)
                    (cong (λ z → mod2 (suc m) (shiftRℤ z (suc m))) (sym (ℤP.pos-distrib-* va vb))))
             ot

  hiU-ok : ∀ m va vb pa pb → suc m ℕ.+ suc m ≤ 64 → Ok (suc m) va pa → Ok (suc m) vb pb → ∀ n → + suc m ≡ n →
           Ok (suc m) (umulhi (suc m) va vb) (hiU (+ suc j) n pa pb)
  hiU-ok m va vb pa pb l oa ob n en = subst (λ N → Ok (suc m) (umulhi (suc m) va vb) (hiU (+ suc j) N pa pb)) en (hiU-okM m va vb pa pb l oa ob)

  -- (hiP's two forms, by its test, for any widths: no unfolding of either)
  hiPB : ∀ n w v pa pb b → leI n (+ 32) ≡ b →
         (b ≡ true → Ok w v (hiU (+ suc j) n pa pb)) → (b ≡ false → Ok w v (hiH (+ suc j) false n pa pb)) →
         Ok w v (hiP (+ suc j) false n pa pb)
  hiPB n w v pa pb true  e ku kh = subst (λ b → Ok w v (HP.if b then hiU (+ suc j) n pa pb else hiH (+ suc j) false n pa pb)) (sym e) (ku refl)
  hiPB n w v pa pb false e ku kh = subst (λ b → Ok w v (HP.if b then hiU (+ suc j) n pa pb else hiH (+ suc j) false n pa pb)) (sym e) (kh refl)

  hiPW : ∀ s w va vb pa pb → Ok (bits w) va pa → Ok (bits w) vb pb →
         Ok (bits w) (hiOf s (bits w) va vb) (hiP (+ suc j) s (wBits w) pa pb)
  hiPW true  w   va vb pa pb oa ob = hiW j1 true w va vb pa pb oa ob
  hiPW false W1  va vb pa pb oa ob = hiPB (wBits W1) _ _ pa pb true refl (λ _ → hiU-ok 0 va vb pa pb (≤ᵇ⇒≤ 2 64 tt) oa ob (wBits W1) refl) (λ ())
  hiPW false W8  va vb pa pb oa ob = hiPB (wBits W8) _ _ pa pb true refl (λ _ → hiU-ok 7 va vb pa pb (≤ᵇ⇒≤ 16 64 tt) oa ob (wBits W8) refl) (λ ())
  hiPW false W16 va vb pa pb oa ob = hiPB (wBits W16) _ _ pa pb true refl (λ _ → hiU-ok 15 va vb pa pb (≤ᵇ⇒≤ 32 64 tt) oa ob (wBits W16) refl) (λ ())
  hiPW false W32 va vb pa pb oa ob = hiPB (wBits W32) _ _ pa pb true refl (λ _ → hiU-ok 31 va vb pa pb (≤ᵇ⇒≤ 64 64 tt) oa ob (wBits W32) refl) (λ ())
  hiPW false W64 va vb pa pb oa ob = hiPB (wBits W64) _ _ pa pb false refl (λ ()) (λ _ → hiW j1 false W64 va vb pa pb oa ob)

  -- (the printed width a variable: hiP is never unfolded)
  hiAt : ∀ s w n ib va vb pa pb q → wBits w ≡ n → + suc j ≡ ib → hiP ib s n pa pb ≡ q → Ok (bits w) va pa → Ok (bits w) vb pb →
         Ok (bits w) (hiOf s (bits w) va vb) q
  hiAt s w n ib va vb pa pb q en ei eq oa ob =
    subst (Ok (bits w) (hiOf s (bits w) va vb)) eq
      (subst (λ I → Ok (bits w) (hiOf s (bits w) va vb) (hiP I s n pa pb)) ei
        (subst (λ N → Ok (bits w) (hiOf s (bits w) va vb) (hiP (+ suc j) s N pa pb)) en (hiPW s w va vb pa pb oa ob)))

  hiCase : ∀ s o → (∀ W x y → IM.binOp o W x y ≡ just (hiOf s W x y)) → ∀ a b w m x q → a ∶ w → b ∶ w → suc m ≤ bits w →
           IHD a w → IHD b w → IM.eval (Bin o a b) ≡ just x →
           (prD c (wB a) a HP.>>= λ pa → prD c (wB a) b HP.>>= λ pb → HM.Just (hiP (pib c) s (wB a) pa pb)) ≡ HM.Just q →
           Ok (suc m) (mod2 (suc m) (+ x)) q
  hiCase s o hE a b w m x q ha hb le iha ihb he hq =
    let (pa , epa , q2) = hbind (prD c (wB a) a) _ hq
        (pb , epb , q3) = hbind (prD c (wB a) b) _ q2
        (va , ea , r1) = bind-just (IM.eval a) _ he
        (vb , eb , r2) = bind-just (IM.eval b) _ r1
    in trunc-ok (subst₂ (Ok (bits w))
                   (just-inj (trans (sym (hE (bits w) va vb)) (subst (λ u → IM.binOp o (bits u) va vb ≡ just x) (widthOf-sound ha) r2)))
                   refl
                   (hiAt s w (wB a) (pib c) va vb pa pb q (sym (cong wBits (widthOf-sound ha))) refl (hjust q3) (full ha iha va pa ea epa)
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
            IM.eval (Bin o a b) ≡ just x → prBin c (+ suc m) o a b ≡ HM.Just p → Ok (suc m) (mod2 (suc m) (+ x)) p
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
            IM.eval (Rel o a b) ≡ just x → prRel c o a b ≡ HM.Just p → Ok 1 x p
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
              IM.eval (Trunc w a) ≡ just x → prD c (+ suc m) a ≡ HM.Just p → Ok (suc m) (mod2 (suc m) (+ x)) p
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
