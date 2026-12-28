-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: Anamorph.C.PrintE is compiled by agda2hs.)
--
-- The expression printer is right, assembled (plan 0.16, section 4, C6b):
-- where the C variables hold the registers' values and int has 2 to 32
-- bits, what prE prints of a typed expression the IR evaluates to x
-- means x (Anamorph.C.PrintE.Sound's Ok). One lemma per form, then the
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

open import Anamorph.C.Int using (CEnv; var; load)
open import Anamorph.C.Syntax using () renaming (bits to tbits)
open import Anamorph.C.PrintE using (P; MkP; pe; pt; commonTy; promote; PCfg; MkPCfg; prE; constP; regP; binC; binP; divP; modP; memP; unP; cntOf; shiftP; maskOf; isAnd; shiftB; shiftVP; shiftE; wideTy; wBits; relC; relP; truthP; exactP; signedP)
open import Anamorph.Prim using (eqI; ltI; leI)
open import Anamorph.C.Syntax using (CE; ELit; CTy; Ty; COp; CAdd; CSub; CMul; CAnd; COr; CXor; CEq; CNe; CLt; CGt; CLe; CGe; CLAnd; CLOr; CNot; CNeg; CInv; CShl; CShr; CDiv; CMod; EBin; EUn; ECast; ESel)
open import Anamorph.C.Int using (conv; prom; common; num)
open import Anamorph.C.PrintE.Sound using () renaming (module Meaning to CMeaning)
open import Anamorph.C.PrintE.Sound.Base using (commonSame; promote-eq; promote-sh; common-sh; Shape)
open import Anamorph.IR.Expr using (Expr; Const; RegE; Reg; MkReg; regName; regW; W; W1; W8; W16; W32; W64; _<W_; BinOp; Add; Sub; Mul; And; Or; Xor; UDiv; UMod; SDiv; SMod; UMulHi; SMulHi; Fp; Bin; widthOf; RelOp; Eq; Ne; Lt; Gt; Le; Ge; ULt; UGt; ULe; UGe; FpIs; Rel; MemE; Shift; Un; Unk; Logic; LAnd; LOr; Not; ZExt; SExt; Trunc; Sel; ShOp; Shl; Shr; Sar; UnOp; Neg; Inv; Popcnt; Ctz; Clz; Sat32; FpTo)
open import Anamorph.IR.Typing using (bits; _∶_; tConst; tReg; tMem; tBin; tShift; tRel; tLogic; tNot; tUn; tZExt; tSExt; tTrunc; tSel; tUnk)
open import Anamorph.IR.Eval using (Machine) renaming (module Meaning to IMeaning)
open import Anamorph.Word using (mod2; andN; orN; xorN; sext; trunc; neg; inv; shl; shr; sar; shiftRℕ; shiftRℤ; signed)
import Data.Integer.Properties as ℤP
open import Data.Nat.Properties using (^-monoʳ-≤; <-≤-trans; ≤-<-trans)
open import Data.Nat.DivMod using (m/n≤m; m%n≤m; _%_)
open import Data.Nat.Base using (_/_)
open import Anamorph.Word.Arith using (mod2-+ˡ; mod2-+ʳ; mod2--ˡ; mod2--ʳ; mod2-*ˡ; mod2-*ʳ)
open import Anamorph.Word.BitLaws using (andN-<ˡ; andN-<ʳ; mod2-andN; orN-<; xorN-<)
open import Anamorph.Word.Slice using (and-slice; or-slice; xor-slice)
open import Anamorph.IR.Range using (bind-just; map-just; widthOf-sound; <W-bits)
open import Data.Nat.Properties using (≤ᵇ⇒≤; <⇒<ᵇ; <ᵇ⇒<; <⇒≱; ≤-trans; <⇒≤)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (tt)
open import Anamorph.Word.Laws using (mod2-id; mod2-<)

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

module Top (M : Machine) (j : ℕ) (ρ : CEnv) (sg : HP.String → Bool)
           (j6 : 6 ≤ j) (j31 : j < 32)
           (regs : ∀ r → var ρ (regName r) ≡ mod2 (bits (regW r)) (Machine.reg M (regName r)))
           (mem : ∀ w2 x → mod2 w2 (+ load ρ w2 x) ≡ mod2 w2 (IMeaning.load M w2 x)) where
  open CMeaning j ρ
  module IM = IMeaning M

  c : PCfg
  c = MkPCfg (+ suc j) sg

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
           (reg-ok sg nm w (mod2 (bits w) (Machine.reg M nm)) (regs (MkReg nm w)) (mod2-< (bits w) (Machine.reg M nm)))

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

  -- An operator the printer computes in an unsigned type of m + 1 bits.
  binW : ∀ o co → binC o ≡ HM.Just (co HT., (false HT., false)) → ∀ m → prom (suc j) (TS m) ≡ TS m →
         ∀ n va vb a b → n ≤ suc m → Ok n va a → Ok n vb b → ∀ x → IM.binOp o n va vb ≡ just x →
         Ok n x (MkP (EBin co (ECast (TS m) (pe a)) (ECast (TS m) (pe b))) (TS m) false (+ suc m))
  binW Add co refl m pT n va vb a b le oa ob _ refl =
    ModG.ok-op CAdd (suc m) pT (cS m) (λ A B → refl) (cS m) (λ x y → conv (TS m) (x ℤ.+ y)) (λ x y → refl) (false , m , refl)
               ℤ._+_ mod2-+ˡ mod2-+ʳ (λ x y → refl) n va vb a b le oa ob
  binW Sub co refl m pT n va vb a b le oa ob _ refl =
    ModG.ok-op CSub (suc m) pT (cS m) (λ A B → refl) (cS m) (λ x y → conv (TS m) (x ℤ.- y)) (λ x y → refl) (false , m , refl)
               ℤ._-_ mod2--ˡ mod2--ʳ (λ x y → refl) n va vb a b le oa ob
  binW Mul co refl m pT n va vb a b le oa ob _ refl =
    ModG.ok-op CMul (suc m) pT (cS m) (λ A B → refl) (cS m) (λ x y → conv (TS m) (x ℤ.* y)) (λ x y → refl) (false , m , refl)
               ℤ._*_ mod2-*ˡ mod2-*ʳ (λ x y → refl) n va vb a b le oa ob
  binW And co refl m pT n va vb a b le oa ob _ refl =
    ModG.ok-bit CAnd (suc m) pT (cS m) (λ A B → refl) (cS m) (λ x y → andN (conv (TS m) x) (conv (TS m) y)) (λ x y → refl) (false , m , refl)
                andN and-slice (λ x y lx ly → andN-<ˡ (suc m) x y lx) (λ x y → refl) n va vb a b le oa ob
  binW Or co refl m pT n va vb a b le oa ob _ refl =
    ModG.ok-bit COr (suc m) pT (cS m) (λ A B → refl) (cS m) (λ x y → orN (conv (TS m) x) (conv (TS m) y)) (λ x y → refl) (false , m , refl)
                orN or-slice (orN-< (suc m)) (λ x y → refl) n va vb a b le oa ob
  binW Xor co refl m pT n va vb a b le oa ob _ refl =
    ModG.ok-bit CXor (suc m) pT (cS m) (λ A B → refl) (cS m) (λ x y → xorN (conv (TS m) x) (conv (TS m) y)) (λ x y → refl) (false , m , refl)
                xorN xor-slice (xorN-< (suc m)) (λ x y → refl) n va vb a b le oa ob
  binW UDiv   co () m pT n va vb a b le oa ob x q
  binW UMod   co () m pT n va vb a b le oa ob x q
  binW SDiv   co () m pT n va vb a b le oa ob x q
  binW SMod   co () m pT n va vb a b le oa ob x q
  binW UMulHi co () m pT n va vb a b le oa ob x q
  binW SMulHi co () m pT n va vb a b le oa ob x q
  binW (Fp _) co () m pT n va vb a b le oa ob x q

  -- (by the width: 32 bits up to 32, else 64)
  binAt : ∀ o co → binC o ≡ HM.Just (co HT., (false HT., false)) → ∀ w va vb pa pb → Ok (bits w) va pa → Ok (bits w) vb pb →
          ∀ x → IM.binOp o (bits w) va vb ≡ just x → Ok (bits w) x (modP co (wBits w) pa pb)
  binAt o co e W1  va vb pa pb = binW o co e 31 pT32 (bits W1) va vb pa pb (≤ᵇ⇒≤ 1 32 tt)
  binAt o co e W8  va vb pa pb = binW o co e 31 pT32 (bits W8) va vb pa pb (≤ᵇ⇒≤ 8 32 tt)
  binAt o co e W16 va vb pa pb = binW o co e 31 pT32 (bits W16) va vb pa pb (≤ᵇ⇒≤ 16 32 tt)
  binAt o co e W32 va vb pa pb = binW o co e 31 pT32 (bits W32) va vb pa pb (≤ᵇ⇒≤ 32 32 tt)
  binAt o co e W64 va vb pa pb = binW o co e 63 pT64 (bits W64) va vb pa pb (≤ᵇ⇒≤ 64 64 tt)

  -- Division: of the exact values, in the unsigned type of 32 or 64 bits
  divW : ∀ w va b pa pb → Ok (bits w) va pa → Ok (bits w) (suc b) pb → Ok (bits w) (va / suc b) (divP CDiv (+ suc j) (wBits w) pa pb)
  divW W1  va b pa pb oa ob = ModU.div-ok 32 pT32 (false , 31 , refl) (bits W1) va b _ _ (≤ᵇ⇒≤ 1 32 tt) (exact-ok j1 0 va pa oa) (exact-ok j1 0 (suc b) pb ob)
  divW W8  va b pa pb oa ob = ModU.div-ok 32 pT32 (false , 31 , refl) (bits W8) va b _ _ (≤ᵇ⇒≤ 8 32 tt) (exact-ok j1 7 va pa oa) (exact-ok j1 7 (suc b) pb ob)
  divW W16 va b pa pb oa ob = ModU.div-ok 32 pT32 (false , 31 , refl) (bits W16) va b _ _ (≤ᵇ⇒≤ 16 32 tt) (exact-ok j1 15 va pa oa) (exact-ok j1 15 (suc b) pb ob)
  divW W32 va b pa pb oa ob = ModU.div-ok 32 pT32 (false , 31 , refl) (bits W32) va b _ _ (≤ᵇ⇒≤ 32 32 tt) (exact-ok j1 31 va pa oa) (exact-ok j1 31 (suc b) pb ob)
  divW W64 va b pa pb oa ob = ModU.div-ok 64 pT64 (false , 63 , refl) (bits W64) va b _ _ (≤ᵇ⇒≤ 64 64 tt) (exact-ok j1 63 va pa oa) (exact-ok j1 63 (suc b) pb ob)

  modW : ∀ w va b pa pb → Ok (bits w) va pa → Ok (bits w) (suc b) pb → Ok (bits w) (va % suc b) (divP CMod (+ suc j) (wBits w) pa pb)
  modW W1  va b pa pb oa ob = ModU.mod-ok 32 pT32 (false , 31 , refl) (bits W1) va b _ _ (≤ᵇ⇒≤ 1 32 tt) (exact-ok j1 0 va pa oa) (exact-ok j1 0 (suc b) pb ob)
  modW W8  va b pa pb oa ob = ModU.mod-ok 32 pT32 (false , 31 , refl) (bits W8) va b _ _ (≤ᵇ⇒≤ 8 32 tt) (exact-ok j1 7 va pa oa) (exact-ok j1 7 (suc b) pb ob)
  modW W16 va b pa pb oa ob = ModU.mod-ok 32 pT32 (false , 31 , refl) (bits W16) va b _ _ (≤ᵇ⇒≤ 16 32 tt) (exact-ok j1 15 va pa oa) (exact-ok j1 15 (suc b) pb ob)
  modW W32 va b pa pb oa ob = ModU.mod-ok 32 pT32 (false , 31 , refl) (bits W32) va b _ _ (≤ᵇ⇒≤ 32 32 tt) (exact-ok j1 31 va pa oa) (exact-ok j1 31 (suc b) pb ob)
  modW W64 va b pa pb oa ob = ModU.mod-ok 64 pT64 (false , 63 , refl) (bits W64) va b _ _ (≤ᵇ⇒≤ 64 64 tt) (exact-ok j1 63 va pa oa) (exact-ok j1 63 (suc b) pb ob)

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

  binDisp : ∀ o cb → binC o ≡ HM.Just cb → ∀ w va vb pa pb → Ok (bits w) va pa → Ok (bits w) vb pb →
            ∀ x → IM.binOp o (bits w) va vb ≡ just x → ∀ p → binP (+ suc j) cb (wBits w) pa pb ≡ HM.Just p → Ok (bits w) x p
  binDisp o (co HT., (false HT., false)) e w va vb pa pb oa ob x q p hp = subst (Ok (bits w) x) (hjust hp) (binAt o co e w va vb pa pb oa ob x q)
  binDisp o (co HT., (false HT., true))  e w va vb pa pb oa ob x q p hp = ftAbs o co e
  binDisp o (co HT., (true HT., false))  e w va vb pa pb oa ob x q p hp = subst (Ok (bits w) x) (hjust hp) (divAt o co e w va vb pa pb oa ob x q)
  binDisp o (co HT., (true HT., true))   e w va vb pa pb oa ob x q p hp = sdAt o co e w va vb pa pb oa ob x q p hp

  caseBin : ∀ o a b w x p → a ∶ w →
            (∀ x p → IM.eval a ≡ just x → prE c a ≡ HM.Just p → Ok (bits w) x p) →
            (∀ x p → IM.eval b ≡ just x → prE c b ≡ HM.Just p → Ok (bits w) x p) →
            IM.eval (Bin o a b) ≡ just x → prE c (Bin o a b) ≡ HM.Just p → Ok (bits w) x p
  caseBin o a b w x p ha iha ihb he hp =
    let (va , ea , r1) = bind-just (IM.eval a) _ he
        (vb , eb , r2) = bind-just (IM.eval b) _ r1
        (cb , ec , q1) = hbind (binC o) _ hp
        (pa , epa , q2) = hbind (prE c a) _ q1
        (pb , epb , q3) = hbind (prE c b) _ q2
    in binDisp o cb ec w va vb pa pb (iha va pa ea epa) (ihb vb pb eb epb) x
               (subst (λ u → IM.binOp o (bits u) va vb ≡ just x) (widthOf-sound ha) r2) p
               (subst (λ u → binP (+ suc j) cb (wBits u) pa pb ≡ HM.Just p) (widthOf-sound ha) q3)

  -- ---------------------------------------------------------------------------
  -- Comparisons

  -- (unsigned: of the exact values)
  relU : ∀ o cop → relC o ≡ HM.Just (cop HT., false) → ∀ m va vb pa pb → Ok (suc m) va pa → Ok (suc m) vb pb →
         ∀ r → IM.relOp o (suc m) va vb ≡ just r →
         Ok 1 (bool r) (truthP (+ suc j) (EBin cop (pe (exactP (+ suc j) (+ suc m) pa)) (pe (exactP (+ suc j) (+ suc m) pb))))
  relU Eq cop refl m va vb pa pb oa ob _ refl =
    subst (λ b → Ok 1 (bool b) _) (eqb va vb)
          (relU-ok j1 CEq (λ x y → (x ℤ.≤ᵇ y) ∧ (y ℤ.≤ᵇ x)) (λ C x y → refl) (λ A B → refl) (λ A B → refl)
                   va vb _ _ (exact-ok j1 m va pa oa) (exact-ok j1 m vb pb ob))
  relU Ne cop refl m va vb pa pb oa ob _ refl =
    subst (λ b → Ok 1 (bool (not b)) _) (eqb va vb)
          (relU-ok j1 CNe (λ x y → not ((x ℤ.≤ᵇ y) ∧ (y ℤ.≤ᵇ x))) (λ C x y → refl) (λ A B → refl) (λ A B → refl)
                   va vb _ _ (exact-ok j1 m va pa oa) (exact-ok j1 m vb pb ob))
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
         Ok 1 (bool r) (truthP (+ suc j) (EBin cop (pe (signedP (+ suc j) (+ suc m) pa)) (pe (signedP (+ suc j) (+ suc m) pb))))
  relS Lt cop refl m va vb pa pb oa ob _ refl =
    relS-ok j1 CLt ℤ._<ᵇ_ (λ C x y → refl) (λ A B → refl) (λ A B → refl) m va vb pa pb oa ob
  relS Gt cop refl m va vb pa pb oa ob _ refl =
    relS-ok j1 CGt (λ x y → y ℤ.<ᵇ x) (λ C x y → refl) (λ A B → refl) (λ A B → refl) m va vb pa pb oa ob
  relS Le cop refl m va vb pa pb oa ob _ refl =
    relS-ok j1 CLe ℤ._≤ᵇ_ (λ C x y → refl) (λ A B → refl) (λ A B → refl) m va vb pa pb oa ob
  relS Ge cop refl m va vb pa pb oa ob _ refl =
    relS-ok j1 CGe (λ x y → y ℤ.≤ᵇ x) (λ C x y → refl) (λ A B → refl) (λ A B → refl) m va vb pa pb oa ob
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

  caseRel : ∀ o a b w x p → a ∶ w →
            (∀ x p → IM.eval a ≡ just x → prE c a ≡ HM.Just p → Ok (bits w) x p) →
            (∀ x p → IM.eval b ≡ just x → prE c b ≡ HM.Just p → Ok (bits w) x p) →
            IM.eval (Rel o a b) ≡ just x → prE c (Rel o a b) ≡ HM.Just p → Ok 1 x p
  caseRel o a b w x p ha iha ihb he hp =
    let (va , ea , r1) = bind-just (IM.eval a) _ he
        (vb , eb , r2) = bind-just (IM.eval b) _ r1
        (r , er , br) = map-just IM.bool (IM.relOp o (bits (widthOf a)) va vb) r2
        (os , eo , q1) = hbind (relC o) _ hp
        (pa , epa , q2) = hbind (prE c a) _ q1
        (pb , epb , q3) = hbind (prE c b) _ q2
    in subst (λ v → Ok 1 v p) (trans (boolEq r) br)
             (relAt o os eo w va vb pa pb (iha va pa ea epa) (ihb vb pb eb epb) r
                    (subst (λ u → IM.relOp o (bits u) va vb ≡ just r) (widthOf-sound ha) er) p
                    (subst (λ u → RelTail os u pa pb ≡ HM.Just p) (widthOf-sound ha) q3))

  -- ---------------------------------------------------------------------------
  -- A shift's count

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

  -- (a zero extension, by the narrower width)
  zextAt : ∀ v w va pa → Ok (bits v) va pa → bits v ≤ bits w → Ok (bits w) va (exactP (+ suc j) (wBits v) pa)
  zextAt W1  w va pa o le = zext-ok (exact-ok j1 0 va pa o) (bits w) le
  zextAt W8  w va pa o le = zext-ok (exact-ok j1 7 va pa o) (bits w) le
  zextAt W16 w va pa o le = zext-ok (exact-ok j1 15 va pa o) (bits w) le
  zextAt W32 w va pa o le = zext-ok (exact-ok j1 31 va pa o) (bits w) le
  zextAt W64 w va pa o le = zext-ok (exact-ok j1 63 va pa o) (bits w) le

  caseZExt : ∀ v w a x p → v <W w → a ∶ v →
             (∀ x p → IM.eval a ≡ just x → prE c a ≡ HM.Just p → Ok (bits v) x p) →
             IM.eval (ZExt w a) ≡ just x → prE c (ZExt w a) ≡ HM.Just p → Ok (bits w) x p
  caseZExt v w a x p lt ha iha he hp =
    let (pa , epa , q1) = hbind (prE c a) _ hp
    in subst (Ok (bits w) x) (trans (cong (λ u → exactP (+ suc j) (wBits u) pa) (sym (widthOf-sound ha))) (hjust q1))
             (zextAt v w x pa (iha x pa he epa) (<⇒≤ (<W-bits lt)))

  caseTrunc : ∀ v w a x p → w <W v → a ∶ v →
              (∀ x p → IM.eval a ≡ just x → prE c a ≡ HM.Just p → Ok (bits v) x p) →
              IM.eval (Trunc w a) ≡ just x → prE c (Trunc w a) ≡ HM.Just p → Ok (bits w) x p
  caseTrunc v w a x p lt ha iha he hp =
    let (va , ea , ex) = map-just (trunc (bits (widthOf a)) (bits w)) (IM.eval a) he
    in subst (λ y → Ok (bits w) y p) (trans (cong (λ u → trunc (bits u) (bits w) va) (sym (widthOf-sound ha))) ex)
             (trunc-ok (iha va p ea hp) (bits w) (<⇒≤ (<W-bits lt)))

  -- (a sign extension: none of one bit)
  SExtTail : W → P → HM.Maybe P
  SExtTail v pa = HP.if_then_else_ (eqI (wBits v) (+ 1)) HM.Nothing (HM.Just (signedP (+ suc j) (wBits v) pa))

  sextAt : ∀ v w va pa p → Ok (bits v) va pa → SExtTail v pa ≡ HM.Just p → Ok (bits w) (sext (bits v) (bits w) va) p
  sextAt W1  w va pa p o ()
  sextAt W8  w va pa p o hp = subst (Ok (bits w) _) (hjust hp) (sext-ok 7 va pa o (bits w))
  sextAt W16 w va pa p o hp = subst (Ok (bits w) _) (hjust hp) (sext-ok 15 va pa o (bits w))
  sextAt W32 w va pa p o hp = subst (Ok (bits w) _) (hjust hp) (sext-ok 31 va pa o (bits w))
  sextAt W64 w va pa p o hp = subst (Ok (bits w) _) (hjust hp) (sext-ok 63 va pa o (bits w))

  caseSExt : ∀ v w a x p → a ∶ v →
             (∀ x p → IM.eval a ≡ just x → prE c a ≡ HM.Just p → Ok (bits v) x p) →
             IM.eval (SExt w a) ≡ just x → prE c (SExt w a) ≡ HM.Just p → Ok (bits w) x p
  caseSExt v w a x p ha iha he hp =
    let (va , ea , ex) = map-just (sext (bits (widthOf a)) (bits w)) (IM.eval a) he
        (pa , epa , q1) = hbind (prE c a) _ hp
    in subst (λ y → Ok (bits w) y p) (trans (cong (λ u → sext (bits u) (bits w) va) (sym (widthOf-sound ha))) ex)
             (sextAt v w va pa p (iha va pa ea epa) (subst (λ u → SExtTail u pa ≡ HM.Just p) (widthOf-sound ha) q1))

  wPos : ∀ w → Σ ℕ (λ k → wBits w ≡ + k)
  wPos W1  = 1 , refl
  wPos W8  = 8 , refl
  wPos W16 = 16 , refl
  wPos W32 = 32 , refl
  wPos W64 = 64 , refl

  -- (a choice, by the branches' width)
  SelP : W → W → P → P → P → P
  SelP u w px pa pb =
    MkP (ESel (pe (exactP (+ suc j) (wBits u) px)) (pe (exactP (+ suc j) (wBits w) pa)) (pe (exactP (+ suc j) (wBits w) pb)))
        (commonTy (pt (exactP (+ suc j) (wBits w) pa)) (pt (exactP (+ suc j) (wBits w) pb))) false (wBits w)

  -- ---------------------------------------------------------------------------
  -- -x and ~x, in the unsigned type of 32 bits up to 32, else 64

  negAt : ∀ w va pa → Ok (bits w) va pa → Ok (bits w) (neg (bits w) va) (unP CNeg (wBits w) pa)
  negAt W1  va pa o = ModU.neg-ok 32 pT32 (false , 31 , refl) (bits W1) va pa (≤ᵇ⇒≤ 1 32 tt) o
  negAt W8  va pa o = ModU.neg-ok 32 pT32 (false , 31 , refl) (bits W8) va pa (≤ᵇ⇒≤ 8 32 tt) o
  negAt W16 va pa o = ModU.neg-ok 32 pT32 (false , 31 , refl) (bits W16) va pa (≤ᵇ⇒≤ 16 32 tt) o
  negAt W32 va pa o = ModU.neg-ok 32 pT32 (false , 31 , refl) (bits W32) va pa (≤ᵇ⇒≤ 32 32 tt) o
  negAt W64 va pa o = ModU.neg-ok 64 pT64 (false , 63 , refl) (bits W64) va pa (≤ᵇ⇒≤ 64 64 tt) o

  invAt : ∀ w va pa → Ok (bits w) va pa → Ok (bits w) (inv (bits w) va) (unP CInv (wBits w) pa)
  invAt W1  va pa o = ModU.inv-ok 32 pT32 (false , 31 , refl) (bits W1) va pa (≤ᵇ⇒≤ 1 32 tt) o
  invAt W8  va pa o = ModU.inv-ok 32 pT32 (false , 31 , refl) (bits W8) va pa (≤ᵇ⇒≤ 8 32 tt) o
  invAt W16 va pa o = ModU.inv-ok 32 pT32 (false , 31 , refl) (bits W16) va pa (≤ᵇ⇒≤ 16 32 tt) o
  invAt W32 va pa o = ModU.inv-ok 32 pT32 (false , 31 , refl) (bits W32) va pa (≤ᵇ⇒≤ 32 32 tt) o
  invAt W64 va pa o = ModU.inv-ok 64 pT64 (false , 63 , refl) (bits W64) va pa (≤ᵇ⇒≤ 64 64 tt) o

  caseNeg : ∀ a w x p → a ∶ w →
            (∀ x p → IM.eval a ≡ just x → prE c a ≡ HM.Just p → Ok (bits w) x p) →
            IM.eval (Un Neg a) ≡ just x → prE c (Un Neg a) ≡ HM.Just p → Ok (bits w) x p
  caseNeg a w x p ha iha he hp =
    let (va , ea , r1) = bind-just (IM.eval a) _ he
        (pa , epa , q1) = hbind (prE c a) _ hp
    in subst₂ (Ok (bits w)) (trans (cong (λ u → neg (bits u) va) (sym (widthOf-sound ha))) (just-inj r1))
              (trans (cong (λ u → unP CNeg (wBits u) pa) (sym (widthOf-sound ha))) (hjust q1))
              (negAt w va pa (iha va pa ea epa))

  caseInv : ∀ a w x p → a ∶ w →
            (∀ x p → IM.eval a ≡ just x → prE c a ≡ HM.Just p → Ok (bits w) x p) →
            IM.eval (Un Inv a) ≡ just x → prE c (Un Inv a) ≡ HM.Just p → Ok (bits w) x p
  caseInv a w x p ha iha he hp =
    let (va , ea , r1) = bind-just (IM.eval a) _ he
        (pa , epa , q1) = hbind (prE c a) _ hp
    in subst₂ (Ok (bits w)) (trans (cong (λ u → inv (bits u) va) (sym (widthOf-sound ha))) (just-inj r1))
              (trans (cong (λ u → unP CInv (wBits u) pa) (sym (widthOf-sound ha))) (hjust q1))
              (invAt w va pa (iha va pa ea epa))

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

  bits≤64 : ∀ w → bits w ≤ 64
  bits≤64 W1  = ≤ᵇ⇒≤ 1 64 tt
  bits≤64 W8  = ≤ᵇ⇒≤ 8 64 tt
  bits≤64 W16 = ≤ᵇ⇒≤ 16 64 tt
  bits≤64 W32 = ≤ᵇ⇒≤ 32 64 tt
  bits≤64 W64 = ≤ᵇ⇒≤ 64 64 tt

  SHLP SHRP : W → ℕ → P → P
  SHLP w n pa = MkP (EBin CShl (ECast (wideTy (wBits w)) (pe pa)) (ELit (+ n) (Ty true (+ suc j)))) (wideTy (wBits w)) false (tbits (wideTy (wBits w)))
  SHRP w n pa = MkP (EBin CShr (ECast (wideTy (wBits w)) (pe (exactP (+ suc j) (wBits w) pa))) (ELit (+ n) (Ty true (+ suc j)))) (wideTy (wBits w)) false (wBits w)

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

  shlAt : ∀ w n va pa → n < bits w → Ok (bits w) va pa →
          Ok (bits w) (mod2 (bits w) (+ va ℤ.* + (2 ^ n))) (SHLP w n pa)
  shlAt W1  n va pa h o = ModU.shl-ok 32 pT32 (false , 31 , refl) (bits W1) va pa n (≤ᵇ⇒≤ 1 32 tt) h (cntJ W1 n h) o
  shlAt W8  n va pa h o = ModU.shl-ok 32 pT32 (false , 31 , refl) (bits W8) va pa n (≤ᵇ⇒≤ 8 32 tt) h (cntJ W8 n h) o
  shlAt W16 n va pa h o = ModU.shl-ok 32 pT32 (false , 31 , refl) (bits W16) va pa n (≤ᵇ⇒≤ 16 32 tt) h (cntJ W16 n h) o
  shlAt W32 n va pa h o = ModU.shl-ok 32 pT32 (false , 31 , refl) (bits W32) va pa n (≤ᵇ⇒≤ 32 32 tt) h (cntJ W32 n h) o
  shlAt W64 n va pa h o = ModU.shl-ok 64 pT64 (false , 63 , refl) (bits W64) va pa n (≤ᵇ⇒≤ 64 64 tt) h (cntJ W64 n h) o

  shrAt : ∀ w n va pa → n < bits w → Ok (bits w) va pa →
          Ok (bits w) (shiftRℕ va n) (SHRP w n pa)
  shrAt W1  n va pa h o = ModU.shr-ok 32 pT32 (false , 31 , refl) (bits W1) va _ n (≤ᵇ⇒≤ 1 32 tt) h (cntJ W1 n h) (exact-ok j1 0 va pa o)
  shrAt W8  n va pa h o = ModU.shr-ok 32 pT32 (false , 31 , refl) (bits W8) va _ n (≤ᵇ⇒≤ 8 32 tt) h (cntJ W8 n h) (exact-ok j1 7 va pa o)
  shrAt W16 n va pa h o = ModU.shr-ok 32 pT32 (false , 31 , refl) (bits W16) va _ n (≤ᵇ⇒≤ 16 32 tt) h (cntJ W16 n h) (exact-ok j1 15 va pa o)
  shrAt W32 n va pa h o = ModU.shr-ok 32 pT32 (false , 31 , refl) (bits W32) va _ n (≤ᵇ⇒≤ 32 32 tt) h (cntJ W32 n h) (exact-ok j1 31 va pa o)
  shrAt W64 n va pa h o = ModU.shr-ok 64 pT64 (false , 63 , refl) (bits W64) va _ n (≤ᵇ⇒≤ 64 64 tt) h (cntJ W64 n h) (exact-ok j1 63 va pa o)

  shiftAt : ∀ o w n va pa p → Ok (bits w) va pa → shiftP (+ suc j) o (wBits w) (+ n) pa ≡ HM.Just p →
            Ok (bits w) (IM.shOp o (bits w) va n) p
  shiftAt Shl w n va pa p o hp =
    let (b , xp) = hifJ _ _ p hp
        h = cnt< w n b
    in subst₂ (Ok (bits w)) (sym (shlV (bits w) va n h)) xp (shlAt w n va pa h o)
  shiftAt Shr w n va pa p o hp =
    let (b , xp) = hifJ _ _ p hp
        h = cnt< w n b
    in subst₂ (Ok (bits w)) (sym (shrV (bits w) va n h)) xp (shrAt w n va pa h o)
  shiftAt Sar W1  n va pa p o ()
  shiftAt Sar W8 n va pa p o hp =
    let (b , xp) = hifJ (leI (+ 0) (+ n) HP.&& ltI (+ n) (wBits W8)) _ p hp
        h = cnt< W8 n b
    in subst₂ (Ok (bits W8)) (sym (sarV (bits W8) va n h)) xp (sar-ok 7 va pa n h (cntJ W8 n h) o)
  shiftAt Sar W16 n va pa p o hp =
    let (b , xp) = hifJ (leI (+ 0) (+ n) HP.&& ltI (+ n) (wBits W16)) _ p hp
        h = cnt< W16 n b
    in subst₂ (Ok (bits W16)) (sym (sarV (bits W16) va n h)) xp (sar-ok 15 va pa n h (cntJ W16 n h) o)
  shiftAt Sar W32 n va pa p o hp =
    let (b , xp) = hifJ (leI (+ 0) (+ n) HP.&& ltI (+ n) (wBits W32)) _ p hp
        h = cnt< W32 n b
    in subst₂ (Ok (bits W32)) (sym (sarV (bits W32) va n h)) xp (sar-ok 31 va pa n h (cntJ W32 n h) o)
  shiftAt Sar W64 n va pa p o hp =
    let (b , xp) = hifJ (leI (+ 0) (+ n) HP.&& ltI (+ n) (wBits W64)) _ p hp
        h = cnt< W64 n b
    in subst₂ (Ok (bits W64)) (sym (sarV (bits W64) va n h)) xp (sar-ok 63 va pa n h (cntJ W64 n h) o)

  -- ---------------------------------------------------------------------------
  -- What the printer prints has its type, shape and width (no run needed)

  modTy : ∀ o co → binC o ≡ HM.Just (co HT., (false HT., false)) → ∀ A B → CS.tyBin co A B ≡ common A B
  modTy Add co refl A B = refl
  modTy Sub co refl A B = refl
  modTy Mul co refl A B = refl
  modTy And co refl A B = refl
  modTy Or  co refl A B = refl
  modTy Xor co refl A B = refl
  modTy UDiv   co () A B
  modTy UMod   co () A B
  modTy SDiv   co () A B
  modTy SMod   co () A B
  modTy UMulHi co () A B
  modTy SMulHi co () A B
  modTy (Fp _) co () A B

  binStM : ∀ co m → (∀ A B → CS.tyBin co A B ≡ common A B) → prom (suc j) (TS m) ≡ TS m → ∀ (ea eb : CE) →
           Static (MkP (EBin co (ECast (TS m) ea) (ECast (TS m) eb)) (TS m) false (+ suc m))
  binStM co m tb pT ea eb = st (trans (tb _ _) (trans (cong (λ U → common U U) pT) (cS m))) (false , m , refl) (suc m , refl)

  binSt : ∀ o co → binC o ≡ HM.Just (co HT., (false HT., false)) → ∀ w pa pb → Static (modP co (wBits w) pa pb)
  binSt o co e W1  pa pb = binStM co 31 (modTy o co e) pT32 (pe pa) (pe pb)
  binSt o co e W8  pa pb = binStM co 31 (modTy o co e) pT32 (pe pa) (pe pb)
  binSt o co e W16 pa pb = binStM co 31 (modTy o co e) pT32 (pe pa) (pe pb)
  binSt o co e W32 pa pb = binStM co 31 (modTy o co e) pT32 (pe pa) (pe pb)
  binSt o co e W64 pa pb = binStM co 63 (modTy o co e) pT64 (pe pa) (pe pb)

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

  divSt : ∀ o co → binC o ≡ HM.Just (co HT., (true HT., false)) → ∀ w pa pb → Static (divP co (+ suc j) (wBits w) pa pb)
  divSt o co e W1  pa pb = st (ModU.divTy 32 pT32 (false , 31 , refl) co (divTyB o co e) (exactP (+ suc j) (wBits W1) pa) (exactP (+ suc j) (wBits W1) pb)) (false , 31 , refl) (1 , refl)
  divSt o co e W8  pa pb = st (ModU.divTy 32 pT32 (false , 31 , refl) co (divTyB o co e) (exactP (+ suc j) (wBits W8) pa) (exactP (+ suc j) (wBits W8) pb)) (false , 31 , refl) (8 , refl)
  divSt o co e W16 pa pb = st (ModU.divTy 32 pT32 (false , 31 , refl) co (divTyB o co e) (exactP (+ suc j) (wBits W16) pa) (exactP (+ suc j) (wBits W16) pb)) (false , 31 , refl) (16 , refl)
  divSt o co e W32 pa pb = st (ModU.divTy 32 pT32 (false , 31 , refl) co (divTyB o co e) (exactP (+ suc j) (wBits W32) pa) (exactP (+ suc j) (wBits W32) pb)) (false , 31 , refl) (32 , refl)
  divSt o co e W64 pa pb = st (ModU.divTy 64 pT64 (false , 63 , refl) co (divTyB o co e) (exactP (+ suc j) (wBits W64) pa) (exactP (+ suc j) (wBits W64) pb)) (false , 63 , refl) (64 , refl)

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

  binStD : ∀ o cb → binC o ≡ HM.Just cb → ∀ w pa pb p → binP (+ suc j) cb (wBits w) pa pb ≡ HM.Just p → Static p
  binStD o (co HT., (false HT., false)) e w pa pb p hp = subst Static (hjust hp) (binSt o co e w pa pb)
  binStD o (co HT., (false HT., true))  e w pa pb p hp = ftAbs o co e
  binStD o (co HT., (true HT., false))  e w pa pb p hp = subst Static (hjust hp) (divSt o co e w pa pb)
  binStD o (co HT., (true HT., true))   e w pa pb p hp = sdSt o co e w pa pb p hp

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

  unSt : ∀ u w pa → (∀ x → CS.tyOf (EUn u x) ≡ CS.tyOf x) → Static (unP u (wBits w) pa)
  unSt u W1  pa ty = st (trans (ty _) pT32) (false , 31 , refl) (32 , refl)
  unSt u W8  pa ty = st (trans (ty _) pT32) (false , 31 , refl) (32 , refl)
  unSt u W16 pa ty = st (trans (ty _) pT32) (false , 31 , refl) (32 , refl)
  unSt u W32 pa ty = st (trans (ty _) pT32) (false , 31 , refl) (32 , refl)
  unSt u W64 pa ty = st (trans (ty _) pT64) (false , 63 , refl) (64 , refl)

  -- (a shift: the left operand's type)
  shStM : ∀ co m (ea eb : CE) k → (∀ A B → CS.tyBin co A B ≡ A) → prom (suc j) (TS m) ≡ TS m → k ≤ suc m →
          Static (MkP (EBin co (ECast (TS m) ea) eb) (TS m) false (+ k))
  shStM co m ea eb k tb pT le = st (trans (tb _ _) pT) (false , m , refl) (k , refl)

  sarStM : ∀ m (e : CE) k →
           Static (MkP (EBin CShr (ECast (Ty true (+ suc m)) e) (ELit k (Ty true (+ suc j))))
                       (promote (+ suc j) (Ty true (+ suc m))) true (tbits (promote (+ suc j) (Ty true (+ suc m)))))
  sarStM m e k = st (sym (promote-eq j true (suc m))) (promote-sh j true m)
                    (suc (proj₁ (proj₂ (promote-sh j true m))) , cong tbits (proj₂ (proj₂ (promote-sh j true m))))

  shiftSt : ∀ o w k pa p → shiftP (+ suc j) o (wBits w) k pa ≡ HM.Just p → Static p
  shiftSt Shl W1  k pa p hp = subst Static (proj₂ (hifJ (leI (+ 0) k HP.&& ltI k (wBits W1)) _ p hp)) (shStM CShl 31 (pe pa) (ELit k (Ty true (+ suc j))) 32 (λ A B → refl) pT32 (≤ᵇ⇒≤ 32 32 tt))
  shiftSt Shl W8  k pa p hp = subst Static (proj₂ (hifJ (leI (+ 0) k HP.&& ltI k (wBits W8)) _ p hp)) (shStM CShl 31 (pe pa) (ELit k (Ty true (+ suc j))) 32 (λ A B → refl) pT32 (≤ᵇ⇒≤ 32 32 tt))
  shiftSt Shl W16 k pa p hp = subst Static (proj₂ (hifJ (leI (+ 0) k HP.&& ltI k (wBits W16)) _ p hp)) (shStM CShl 31 (pe pa) (ELit k (Ty true (+ suc j))) 32 (λ A B → refl) pT32 (≤ᵇ⇒≤ 32 32 tt))
  shiftSt Shl W32 k pa p hp = subst Static (proj₂ (hifJ (leI (+ 0) k HP.&& ltI k (wBits W32)) _ p hp)) (shStM CShl 31 (pe pa) (ELit k (Ty true (+ suc j))) 32 (λ A B → refl) pT32 (≤ᵇ⇒≤ 32 32 tt))
  shiftSt Shl W64 k pa p hp = subst Static (proj₂ (hifJ (leI (+ 0) k HP.&& ltI k (wBits W64)) _ p hp)) (shStM CShl 63 (pe pa) (ELit k (Ty true (+ suc j))) 64 (λ A B → refl) pT64 (≤ᵇ⇒≤ 64 64 tt))
  shiftSt Shr W1  k pa p hp = subst Static (proj₂ (hifJ (leI (+ 0) k HP.&& ltI k (wBits W1)) _ p hp)) (shStM CShr 31 (pe (exactP (+ suc j) (wBits W1) pa)) (ELit k (Ty true (+ suc j))) 1 (λ A B → refl) pT32 (≤ᵇ⇒≤ 1 32 tt))
  shiftSt Shr W8  k pa p hp = subst Static (proj₂ (hifJ (leI (+ 0) k HP.&& ltI k (wBits W8)) _ p hp)) (shStM CShr 31 (pe (exactP (+ suc j) (wBits W8) pa)) (ELit k (Ty true (+ suc j))) 8 (λ A B → refl) pT32 (≤ᵇ⇒≤ 8 32 tt))
  shiftSt Shr W16 k pa p hp = subst Static (proj₂ (hifJ (leI (+ 0) k HP.&& ltI k (wBits W16)) _ p hp)) (shStM CShr 31 (pe (exactP (+ suc j) (wBits W16) pa)) (ELit k (Ty true (+ suc j))) 16 (λ A B → refl) pT32 (≤ᵇ⇒≤ 16 32 tt))
  shiftSt Shr W32 k pa p hp = subst Static (proj₂ (hifJ (leI (+ 0) k HP.&& ltI k (wBits W32)) _ p hp)) (shStM CShr 31 (pe (exactP (+ suc j) (wBits W32) pa)) (ELit k (Ty true (+ suc j))) 32 (λ A B → refl) pT32 (≤ᵇ⇒≤ 32 32 tt))
  shiftSt Shr W64 k pa p hp = subst Static (proj₂ (hifJ (leI (+ 0) k HP.&& ltI k (wBits W64)) _ p hp)) (shStM CShr 63 (pe (exactP (+ suc j) (wBits W64) pa)) (ELit k (Ty true (+ suc j))) 64 (λ A B → refl) pT64 (≤ᵇ⇒≤ 64 64 tt))
  shiftSt Sar W1  k pa p ()
  shiftSt Sar W8 k pa p hp = subst Static (proj₂ (hifJ (leI (+ 0) k HP.&& ltI k (wBits W8)) _ p hp)) (sarStM 7 (pe pa) k)
  shiftSt Sar W16 k pa p hp = subst Static (proj₂ (hifJ (leI (+ 0) k HP.&& ltI k (wBits W16)) _ p hp)) (sarStM 15 (pe pa) k)
  shiftSt Sar W32 k pa p hp = subst Static (proj₂ (hifJ (leI (+ 0) k HP.&& ltI k (wBits W32)) _ p hp)) (sarStM 31 (pe pa) k)
  shiftSt Sar W64 k pa p hp = subst Static (proj₂ (hifJ (leI (+ 0) k HP.&& ltI k (wBits W64)) _ p hp)) (sarStM 63 (pe pa) k)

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

  shiftStK : ∀ o a e p → ∀ mk mm →
             shiftE (+ suc j) o (wBits (widthOf a)) (wBits (widthOf e)) mk mm (prE c a) (prE c e) ≡ HM.Just p → Static p
  shiftStK o a e p (HM.Just k) mm hp =
    let (pa , epa , q2) = hbind (prE c a) _ hp
    in shiftSt o (widthOf a) k pa p q2
  shiftStK o a e p HM.Nothing (HM.Just k) hp =
    let (pa , epa , q1) = hbind (prE c a) _ hp
        (pc , epc , q2) = hbind (prE c e) _ q1
        (b , xp) = hifM (leI (+ 0) k HP.&& ltI k (wBits (widthOf a))) _ p q2
    in varSt o (widthOf a) (pe (exactP (+ suc j) (wBits (widthOf e)) pc)) pa p xp
  shiftStK o a e p HM.Nothing HM.Nothing ()

  -- (an exact value of a width)
  exSt : ∀ v pa → Static pa → Static (exactP (+ suc j) (wBits v) pa)
  exSt W1  pa sa = exactSt 0 pa sa
  exSt W8  pa sa = exactSt 7 pa sa
  exSt W16 pa sa = exactSt 15 pa sa
  exSt W32 pa sa = exactSt 31 pa sa
  exSt W64 pa sa = exactSt 63 pa sa

  sextSt : ∀ v pa p → SExtTail v pa ≡ HM.Just p → Static p
  sextSt W1  pa p ()
  sextSt W8  pa p hp = subst Static (hjust hp) (st (sym (promote-eq j true 8)) (promote-sh j true 7) (8 , refl))
  sextSt W16 pa p hp = subst Static (hjust hp) (st (sym (promote-eq j true 16)) (promote-sh j true 15) (16 , refl))
  sextSt W32 pa p hp = subst Static (hjust hp) (st (sym (promote-eq j true 32)) (promote-sh j true 31) (32 , refl))
  sextSt W64 pa p hp = subst Static (hjust hp) (st (sym (promote-eq j true 64)) (promote-sh j true 63) (64 , refl))

  selStW : ∀ u w px pa pb → Static (exactP (+ suc j) (wBits w) pa) → Static (exactP (+ suc j) (wBits w) pb) → Static (SelP u w px pa pb)
  selStW u w px pa pb sa sb =
    st (trans (cong₂ common (Static.stTy sa) (Static.stTy sb)) (sym (ctyEq2 _ _ (Static.stSh sa) (Static.stSh sb))))
       (subst Shape (sym (ctyEq2 _ _ (Static.stSh sa) (Static.stSh sb))) (common-sh _ _ (Static.stSh sa) (Static.stSh sb)))
       (wPos w)

  memSt : ∀ w u pa p → memP (+ suc j) (wBits w) (wBits u) pa ≡ HM.Just p → Static p
  memSt W1  u pa p ()
  memSt W8  u pa p hp = subst Static (hjust hp) (st (sym (promote-eq j false 8)) (promote-sh j false 7) (8 , refl))
  memSt W16 u pa p hp = subst Static (hjust hp) (st (sym (promote-eq j false 16)) (promote-sh j false 15) (16 , refl))
  memSt W32 u pa p hp = subst Static (hjust hp) (st (sym (promote-eq j false 32)) (promote-sh j false 31) (32 , refl))
  memSt W64 u pa p hp = subst Static (hjust hp) (st (sym (promote-eq j false 64)) (promote-sh j false 63) (64 , refl))

  prE-static : ∀ {e w} p → e ∶ w → prE c e ≡ HM.Just p → Static p
  prE-static p (tConst {w} {n} lt) hp = okSt (caseConst w n _ p lt refl hp)
  prE-static p (tReg {MkReg nm w}) hp = okSt (caseReg nm w _ p refl hp)
  prE-static p (tMem {w} {a} h) hp =
    let (pa , epa , q1) = hbind (prE c a) _ hp
    in memSt w (widthOf a) pa p q1
  prE-static p (tBin {o} {a} {b} ha hb) hp =
    let (cb , ec , q1) = hbind (binC o) _ hp
        (pa , epa , q2) = hbind (prE c a) _ q1
        (pb , epb , q3) = hbind (prE c b) _ q2
    in binStD o cb ec (widthOf a) pa pb p q3
  prE-static p (tShift {o} {a} {e} ha hc) hp = shiftStK o a e p (cntOf e) (maskOf e) hp
  prE-static p (tRel {o} {a} {b} ha hb) hp =
    let (os , eo , q1) = hbind (relC o) _ hp
        (pa , epa , q2) = hbind (prE c a) _ q1
        (pb , epb , q3) = hbind (prE c b) _ q2
    in relSt o os eo (widthOf a) pa pb p q3
  prE-static p (tLogic {LAnd} {a} {b} ha hb) hp =
    let (pa , epa , q1) = hbind (prE c a) _ hp
        (pb , epb , q2) = hbind (prE c b) _ q1
    in subst Static (hjust q2) (intSt _ refl)
  prE-static p (tLogic {LOr} {a} {b} ha hb) hp =
    let (pa , epa , q1) = hbind (prE c a) _ hp
        (pb , epb , q2) = hbind (prE c b) _ q1
    in subst Static (hjust q2) (intSt _ refl)
  prE-static p (tNot {a} ha) hp =
    let (pa , epa , q1) = hbind (prE c a) _ hp
    in subst Static (hjust q1) (intSt _ refl)
  prE-static p (tUn {Neg} {a} ha) hp =
    let (pa , epa , q1) = hbind (prE c a) _ hp
    in subst Static (hjust q1) (unSt CNeg (widthOf a) pa (λ x → refl))
  prE-static p (tUn {Inv} {a} ha) hp =
    let (pa , epa , q1) = hbind (prE c a) _ hp
    in subst Static (hjust q1) (unSt CInv (widthOf a) pa (λ x → refl))
  prE-static p (tUn {Popcnt} ha) ()
  prE-static p (tUn {Ctz} ha) ()
  prE-static p (tUn {Clz} ha) ()
  prE-static p (tUn {Sat32} ha) ()
  prE-static p (tUn {FpTo _} ha) ()
  prE-static p (tZExt {a = a} lt ha) hp =
    let (pa , epa , q1) = hbind (prE c a) _ hp
    in subst Static (hjust q1) (exSt (widthOf a) pa (prE-static pa ha epa))
  prE-static p (tSExt {a = a} lt ha) hp =
    let (pa , epa , q1) = hbind (prE c a) _ hp
    in sextSt (widthOf a) pa p q1
  prE-static p (tTrunc lt ha) hp = prE-static p ha hp
  prE-static p (tSel {x0} {a} {b} hc ha hb) hp =
    let (px , epx , q1) = hbind (prE c x0) _ hp
        (pa , epa , q2) = hbind (prE c a) _ q1
        (pb , epb , q3) = hbind (prE c b) _ q2
    in subst Static (hjust q3) (selStW (widthOf x0) (widthOf a) px pa pb
                                  (exSt (widthOf a) pa (prE-static pa ha epa)) (exSt (widthOf a) pb (prE-static pb hb epb)))
  prE-static p tUnk ()

  selAtA : ∀ w c1 va px pa pb → Ok 1 (suc c1) px → Ok (bits w) va pa → Static pb → Ok (bits w) va (SelP W1 w px pa pb)
  selAtA W1  c1 va px pa pb oc oa sb = sel-a 1 c1 va _ _ _ (exact-ok j1 0 (suc c1) px oc) (exact-ok j1 0 va pa oa) (exSt W1 pb sb)
  selAtA W8  c1 va px pa pb oc oa sb = sel-a 8 c1 va _ _ _ (exact-ok j1 0 (suc c1) px oc) (exact-ok j1 7 va pa oa) (exSt W8 pb sb)
  selAtA W16 c1 va px pa pb oc oa sb = sel-a 16 c1 va _ _ _ (exact-ok j1 0 (suc c1) px oc) (exact-ok j1 15 va pa oa) (exSt W16 pb sb)
  selAtA W32 c1 va px pa pb oc oa sb = sel-a 32 c1 va _ _ _ (exact-ok j1 0 (suc c1) px oc) (exact-ok j1 31 va pa oa) (exSt W32 pb sb)
  selAtA W64 c1 va px pa pb oc oa sb = sel-a 64 c1 va _ _ _ (exact-ok j1 0 (suc c1) px oc) (exact-ok j1 63 va pa oa) (exSt W64 pb sb)

  selAtB : ∀ w vb px pa pb → Ok 1 0 px → Static pa → Ok (bits w) vb pb → Ok (bits w) vb (SelP W1 w px pa pb)
  selAtB W1  vb px pa pb oc sa ob = sel-b 1 vb _ _ _ (exact-ok j1 0 0 px oc) (exSt W1 pa sa) (exact-ok j1 0 vb pb ob)
  selAtB W8  vb px pa pb oc sa ob = sel-b 8 vb _ _ _ (exact-ok j1 0 0 px oc) (exSt W8 pa sa) (exact-ok j1 7 vb pb ob)
  selAtB W16 vb px pa pb oc sa ob = sel-b 16 vb _ _ _ (exact-ok j1 0 0 px oc) (exSt W16 pa sa) (exact-ok j1 15 vb pb ob)
  selAtB W32 vb px pa pb oc sa ob = sel-b 32 vb _ _ _ (exact-ok j1 0 0 px oc) (exSt W32 pa sa) (exact-ok j1 31 vb pb ob)
  selAtB W64 vb px pa pb oc sa ob = sel-b 64 vb _ _ _ (exact-ok j1 0 0 px oc) (exSt W64 pa sa) (exact-ok j1 63 vb pb ob)

  selV : ∀ a b w x px pa pb vc → Ok 1 vc px → a ∶ w → b ∶ w → prE c a ≡ HM.Just pa → prE c b ≡ HM.Just pb →
         (∀ x p → IM.eval a ≡ just x → prE c a ≡ HM.Just p → Ok (bits w) x p) →
         (∀ x p → IM.eval b ≡ just x → prE c b ≡ HM.Just p → Ok (bits w) x p) →
         (if IM.nonzero vc then IM.eval a else IM.eval b) ≡ just x → Ok (bits w) x (SelP W1 w px pa pb)
  selV a b w x px pa pb zero     oc ha hb epa epb iha ihb r = selAtB w x px pa pb oc (prE-static pa ha epa) (ihb x pb r epb)
  selV a b w x px pa pb (suc c1) oc ha hb epa epb iha ihb r = selAtA w c1 x px pa pb oc (iha x pa r epa) (prE-static pb hb epb)

  caseSel : ∀ x0 a b w x p → x0 ∶ W1 → a ∶ w → b ∶ w →
            (∀ x p → IM.eval x0 ≡ just x → prE c x0 ≡ HM.Just p → Ok 1 x p) →
            (∀ x p → IM.eval a ≡ just x → prE c a ≡ HM.Just p → Ok (bits w) x p) →
            (∀ x p → IM.eval b ≡ just x → prE c b ≡ HM.Just p → Ok (bits w) x p) →
            IM.eval (Sel x0 a b) ≡ just x → prE c (Sel x0 a b) ≡ HM.Just p → Ok (bits w) x p
  caseSel x0 a b w x p hc ha hb ihc iha ihb he hp =
    let (px , epx , q1) = hbind (prE c x0) _ hp
        (pa , epa , q2) = hbind (prE c a) _ q1
        (pb , epb , q3) = hbind (prE c b) _ q2
        (vc , ec , r1) = bind-just (IM.eval x0) _ he
    in subst (Ok (bits w) x)
             (trans (cong₂ (λ u v → SelP u v px pa pb) (sym (widthOf-sound hc)) (sym (widthOf-sound ha))) (hjust q3))
             (selV a b w x px pa pb vc (ihc vc px ec epx) ha hb epa epb iha ihb r1)

  -- ---------------------------------------------------------------------------
  -- Loads

  exAt : ∀ u va pa → Ok (bits u) va pa → Exact (bits u) va (exactP (+ suc j) (wBits u) pa)
  exAt W1  va pa o = exact-ok j1 0 va pa o
  exAt W8  va pa o = exact-ok j1 7 va pa o
  exAt W16 va pa o = exact-ok j1 15 va pa o
  exAt W32 va pa o = exact-ok j1 31 va pa o
  exAt W64 va pa o = exact-ok j1 63 va pa o

  memAt : ∀ w u va pa p r → Exact (bits u) va (exactP (+ suc j) (wBits u) pa) →
          mod2 (bits w) (+ load ρ (bits w) va) ≡ r → memP (+ suc j) (wBits w) (wBits u) pa ≡ HM.Just p → Ok (bits w) r p
  memAt W1  u va pa p r xa e ()
  memAt W8  u va pa p r xa e hp = subst (Ok 8 r) (hjust hp) (load-ok 7 va _ r xa e)
  memAt W16 u va pa p r xa e hp = subst (Ok 16 r) (hjust hp) (load-ok 15 va _ r xa e)
  memAt W32 u va pa p r xa e hp = subst (Ok 32 r) (hjust hp) (load-ok 31 va _ r xa e)
  memAt W64 u va pa p r xa e hp = subst (Ok 64 r) (hjust hp) (load-ok 63 va _ r xa e)

  caseMem : ∀ w a u x p → a ∶ u →
            (∀ x p → IM.eval a ≡ just x → prE c a ≡ HM.Just p → Ok (bits u) x p) →
            IM.eval (MemE w a) ≡ just x → prE c (MemE w a) ≡ HM.Just p → Ok (bits w) x p
  caseMem w a u x p ha iha he hp =
    let (pa , epa , q1) = hbind (prE c a) _ hp
        (va , ea , ex) = map-just (λ y → mod2 (bits w) (IM.load (bits w) y)) (IM.eval a) he
    in memAt w u va pa p x (exAt u va pa (iha va pa ea epa)) (trans (mem (bits w) va) ex)
             (subst (λ v → memP (+ suc j) (wBits w) (wBits v) pa ≡ HM.Just p) (widthOf-sound ha) q1)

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

  caseShiftM : ∀ o a e w x p → a ∶ w → ∀ {u} → e ∶ u →
               (∀ x p → IM.eval a ≡ just x → prE c a ≡ HM.Just p → Ok (bits w) x p) →
               (∀ x p → IM.eval e ≡ just x → prE c e ≡ HM.Just p → Ok (bits u) x p) →
               IM.eval (Shift o a e) ≡ just x → ∀ mm → maskOf e ≡ mm →
               shiftE (+ suc j) o (wBits (widthOf a)) (wBits (widthOf e)) HM.Nothing mm (prE c a) (prE c e) ≡ HM.Just p →
               Ok (bits w) x p
  caseShiftM o a e w x p ha hc iha ihe he (HM.Just k) mk hp = caseShiftV o a e w x p k ha hc iha ihe he mk hp
  caseShiftM o a e w x p ha hc iha ihe he HM.Nothing mk ()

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

  prE-ok : ∀ {e w} → e ∶ w → ∀ x p → IM.eval e ≡ just x → prE c e ≡ HM.Just p → Ok (bits w) x p
  prE-ok (tConst {w} {n} lt) x p he hp = caseConst w n x p lt he hp
  prE-ok (tReg {MkReg nm w}) x p he hp = caseReg nm w x p he hp
  prE-ok (tMem {w} {a} {u} h) x p he hp = caseMem w a u x p h (prE-ok h) he hp
  prE-ok (tBin {o} {a} {b} {w} ha hb) x p he hp = caseBin o a b w x p ha (prE-ok ha) (prE-ok hb) he hp
  prE-ok (tShift {o} {a} {e} {w} ha hc) x p he hp = caseShift o a e w x p ha hc (prE-ok ha) (prE-ok hc) he hp
  prE-ok (tRel {o} {a} {b} {w} ha hb) x p he hp = caseRel o a b w x p ha (prE-ok ha) (prE-ok hb) he hp
  prE-ok (tLogic {LAnd} {a} {b} ha hb) x p he hp = caseAnd a b x p ha hb (prE-ok ha) (prE-ok hb) he hp
  prE-ok (tLogic {LOr} {a} {b} ha hb) x p he hp = caseOr a b x p ha hb (prE-ok ha) (prE-ok hb) he hp
  prE-ok (tNot {a} ha) x p he hp = caseNot a x p ha (prE-ok ha) he hp
  prE-ok (tUn {Neg} {a} {w} ha) x p he hp = caseNeg a w x p ha (prE-ok ha) he hp
  prE-ok (tUn {Inv} {a} {w} ha) x p he hp = caseInv a w x p ha (prE-ok ha) he hp
  prE-ok (tUn {Popcnt} ha) x p he ()
  prE-ok (tUn {Ctz} ha) x p he ()
  prE-ok (tUn {Clz} ha) x p he ()
  prE-ok (tUn {Sat32} ha) x p he ()
  prE-ok (tUn {FpTo _} ha) x p he ()
  prE-ok (tZExt {w} {v} {a} lt ha) x p he hp = caseZExt v w a x p lt ha (prE-ok ha) he hp
  prE-ok (tSExt {w} {v} {a} lt ha) x p he hp = caseSExt v w a x p ha (prE-ok ha) he hp
  prE-ok (tTrunc {w} {v} {a} lt ha) x p he hp = caseTrunc v w a x p lt ha (prE-ok ha) he hp
  prE-ok (tSel {x0} {a} {b} {w} hc ha hb) x p he hp = caseSel x0 a b w x p hc ha hb (prE-ok hc) (prE-ok ha) (prE-ok hb) he hp
  prE-ok tUnk x p he ()
