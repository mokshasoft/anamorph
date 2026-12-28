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

open import Anamorph.C.Int using (CEnv; var)
open import Anamorph.C.Syntax using () renaming (bits to tbits)
open import Anamorph.C.PrintE using (P; MkP; pe; pt; commonTy; PCfg; MkPCfg; prE; constP; regP; modC; modP; unP; cntOf; shiftP; wideTy; wBits; relC; relP; truthP; exactP; signedP)
open import Anamorph.Prim using (eqI; ltI; leI)
open import Anamorph.C.Syntax using (ELit; CTy; Ty; COp; CAdd; CSub; CMul; CAnd; COr; CXor; CEq; CNe; CLt; CGt; CLe; CGe; CLAnd; CLOr; CNot; CNeg; CInv; CShl; CShr; EBin; EUn; ECast; ESel)
open import Anamorph.C.Int using (conv; prom; common)
open import Anamorph.C.PrintE.Sound using () renaming (module Meaning to CMeaning)
open import Anamorph.C.PrintE.Sound.Base using (commonSame)
open import Anamorph.IR.Expr using (Expr; Const; RegE; Reg; MkReg; regName; regW; W; W1; W8; W16; W32; W64; _<W_; BinOp; Add; Sub; Mul; And; Or; Xor; UDiv; UMod; SDiv; SMod; UMulHi; SMulHi; Fp; Bin; widthOf; RelOp; Eq; Ne; Lt; Gt; Le; Ge; ULt; UGt; ULe; UGe; FpIs; Rel; MemE; Shift; Un; Unk; Logic; LAnd; LOr; Not; ZExt; SExt; Trunc; Sel; ShOp; Shl; Shr; Sar; UnOp; Neg; Inv; Popcnt; Ctz; Clz; Sat32; FpTo)
open import Anamorph.IR.Typing using (bits; _∶_; tConst; tReg; tMem; tBin; tShift; tRel; tLogic; tNot; tUn; tZExt; tSExt; tTrunc; tSel; tUnk)
open import Anamorph.IR.Eval using (Machine) renaming (module Meaning to IMeaning)
open import Anamorph.Word using (mod2; andN; orN; xorN; sext; trunc; neg; inv; shl; shr; shiftRℕ)
import Data.Integer.Properties as ℤP
open import Data.Nat.Properties using (^-monoʳ-≤; <-≤-trans)
open import Anamorph.Word.Arith using (mod2-+ˡ; mod2-+ʳ; mod2--ˡ; mod2--ʳ; mod2-*ˡ; mod2-*ʳ)
open import Anamorph.Word.BitLaws using (andN-<ˡ; orN-<; xorN-<)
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
           (regs : ∀ r → var ρ (regName r) ≡ mod2 (bits (regW r)) (Machine.reg M (regName r))) where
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
  binW : ∀ o co → modC o ≡ HM.Just co → ∀ m → prom (suc j) (TS m) ≡ TS m →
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
  binAt : ∀ o co → modC o ≡ HM.Just co → ∀ w va vb pa pb → Ok (bits w) va pa → Ok (bits w) vb pb →
          ∀ x → IM.binOp o (bits w) va vb ≡ just x → Ok (bits w) x (modP co (wBits w) pa pb)
  binAt o co e W1  va vb pa pb = binW o co e 31 pT32 (bits W1) va vb pa pb (≤ᵇ⇒≤ 1 32 tt)
  binAt o co e W8  va vb pa pb = binW o co e 31 pT32 (bits W8) va vb pa pb (≤ᵇ⇒≤ 8 32 tt)
  binAt o co e W16 va vb pa pb = binW o co e 31 pT32 (bits W16) va vb pa pb (≤ᵇ⇒≤ 16 32 tt)
  binAt o co e W32 va vb pa pb = binW o co e 31 pT32 (bits W32) va vb pa pb (≤ᵇ⇒≤ 32 32 tt)
  binAt o co e W64 va vb pa pb = binW o co e 63 pT64 (bits W64) va vb pa pb (≤ᵇ⇒≤ 64 64 tt)

  caseBin : ∀ o a b w x p → a ∶ w →
            (∀ x p → IM.eval a ≡ just x → prE c a ≡ HM.Just p → Ok (bits w) x p) →
            (∀ x p → IM.eval b ≡ just x → prE c b ≡ HM.Just p → Ok (bits w) x p) →
            IM.eval (Bin o a b) ≡ just x → prE c (Bin o a b) ≡ HM.Just p → Ok (bits w) x p
  caseBin o a b w x p ha iha ihb he hp =
    let (va , ea , r1) = bind-just (IM.eval a) _ he
        (vb , eb , r2) = bind-just (IM.eval b) _ r1
        (co , ec , q1) = hbind (modC o) _ hp
        (pa , epa , q2) = hbind (prE c a) _ q1
        (pb , epb , q3) = hbind (prE c b) _ q2
    in subst (Ok (bits w) x) (trans (cong (λ u → modP co (wBits u) pa pb) (sym (widthOf-sound ha))) (hjust q3))
             (binAt o co ec w va vb pa pb (iha va pa ea epa) (ihb vb pb eb epb) x
                    (subst (λ u → IM.binOp o (bits u) va vb ≡ just x) (widthOf-sound ha) r2))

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
  -- What the printer prints, the IR evaluates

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

  binTot : ∀ o co → modC o ≡ HM.Just co → ∀ w x y → Σ ℕ (λ r → IM.binOp o w x y ≡ just r)
  binTot Add co refl w x y = _ , refl
  binTot Sub co refl w x y = _ , refl
  binTot Mul co refl w x y = _ , refl
  binTot And co refl w x y = _ , refl
  binTot Or  co refl w x y = _ , refl
  binTot Xor co refl w x y = _ , refl
  binTot UDiv   co () w x y
  binTot UMod   co () w x y
  binTot SDiv   co () w x y
  binTot SMod   co () w x y
  binTot UMulHi co () w x y
  binTot SMulHi co () w x y
  binTot (Fp _) co () w x y

  relTot : ∀ o os → relC o ≡ HM.Just os → ∀ w x y → Σ Bool (λ r → IM.relOp o w x y ≡ just r)
  relTot Eq  os refl w x y = _ , refl
  relTot Ne  os refl w x y = _ , refl
  relTot Lt  os refl w x y = _ , refl
  relTot Gt  os refl w x y = _ , refl
  relTot Le  os refl w x y = _ , refl
  relTot Ge  os refl w x y = _ , refl
  relTot ULt os refl w x y = _ , refl
  relTot UGt os refl w x y = _ , refl
  relTot ULe os refl w x y = _ , refl
  relTot UGe os refl w x y = _ , refl
  relTot (FpIs _) os () w x y

  -- (both branches evaluate: so does the choice)
  selTot : ∀ b (m n : Maybe ℕ) {u v} → m ≡ just u → n ≡ just v → Σ ℕ (λ r → (if b then m else n) ≡ just r)
  selTot true  m n eu ev = _ , eu
  selTot false m n eu ev = _ , ev

  tot : ∀ {e w} p → e ∶ w → prE c e ≡ HM.Just p → Σ ℕ (λ x → IM.eval e ≡ just x)
  tot p (tConst lt) hp = _ , refl
  tot p tReg hp = _ , refl
  tot p (tMem h) ()
  tot p (tBin {o} {a} {b} ha hb) hp =
    let (co , ec , q1) = hbind (modC o) _ hp
        (pa , epa , q2) = hbind (prE c a) _ q1
        (pb , epb , q3) = hbind (prE c b) _ q2
        (va , ea) = tot pa ha epa
        (vb , eb) = tot pb hb epb
        (r , er) = binTot o co ec (bits (widthOf a)) va vb
    in r , trans (cong₂ (λ m n → m >>= λ x → n >>= λ y → IM.binOp o (bits (widthOf a)) x y) ea eb) er
  tot p (tShift {o} {a} {e} ha hc) hp =
    let (k , ek , q1) = hbind (cntOf e) _ hp
        (pa , epa , q2) = hbind (prE c a) _ q1
        (va , ea) = tot pa ha epa
        (n , kn , ec) = cntConst k hc ek
    in _ , cong₂ (λ m m2 → m >>= λ x → map (IM.shOp o (bits (widthOf a)) x) m2) ea ec
  tot p (tRel {o} {a} {b} ha hb) hp =
    let (os , eo , q1) = hbind (relC o) _ hp
        (pa , epa , q2) = hbind (prE c a) _ q1
        (pb , epb , q3) = hbind (prE c b) _ q2
        (va , ea) = tot pa ha epa
        (vb , eb) = tot pb hb epb
        (r , er) = relTot o os eo (bits (widthOf a)) va vb
    in IM.bool r , trans (cong₂ (λ m n → m >>= λ x → n >>= λ y → map IM.bool (IM.relOp o (bits (widthOf a)) x y)) ea eb)
                         (cong (map IM.bool) er)
  tot p (tLogic {LAnd} {a} {b} ha hb) hp =
    let (pa , epa , q1) = hbind (prE c a) _ hp
        (pb , epb , q2) = hbind (prE c b) _ q1
        (va , ea) = tot pa ha epa
        (vb , eb) = tot pb hb epb
        (r , er) = selTot (IM.nonzero va) (map (λ y → IM.bool (IM.nonzero y)) (IM.eval b)) (just 0) (cong (map _) eb) refl
    in r , trans (cong (λ m → m >>= λ x → if IM.nonzero x then map (λ y → IM.bool (IM.nonzero y)) (IM.eval b) else just 0) ea) er
  tot p (tLogic {LOr} {a} {b} ha hb) hp =
    let (pa , epa , q1) = hbind (prE c a) _ hp
        (pb , epb , q2) = hbind (prE c b) _ q1
        (va , ea) = tot pa ha epa
        (vb , eb) = tot pb hb epb
        (r , er) = selTot (IM.nonzero va) (just 1) (map (λ y → IM.bool (IM.nonzero y)) (IM.eval b)) refl (cong (map _) eb)
    in r , trans (cong (λ m → m >>= λ x → if IM.nonzero x then just 1 else map (λ y → IM.bool (IM.nonzero y)) (IM.eval b)) ea) er
  tot p (tNot {a} ha) hp =
    let (pa , epa , q1) = hbind (prE c a) _ hp
        (va , ea) = tot pa ha epa
    in _ , cong (map (λ x → IM.bool (x ℕ.≡ᵇ 0))) ea
  tot p (tUn {Neg} {a} ha) hp =
    let (pa , epa , q1) = hbind (prE c a) _ hp
        (va , ea) = tot pa ha epa
    in _ , cong (λ m → m >>= IM.unOp Neg (bits (widthOf a))) ea
  tot p (tUn {Inv} {a} ha) hp =
    let (pa , epa , q1) = hbind (prE c a) _ hp
        (va , ea) = tot pa ha epa
    in _ , cong (λ m → m >>= IM.unOp Inv (bits (widthOf a))) ea
  tot p (tUn {Popcnt} ha) ()
  tot p (tUn {Ctz} ha) ()
  tot p (tUn {Clz} ha) ()
  tot p (tUn {Sat32} ha) ()
  tot p (tUn {FpTo _} ha) ()
  tot p (tZExt {a = a} lt ha) hp =
    let (pa , epa , q1) = hbind (prE c a) _ hp
    in tot pa ha epa
  tot p (tSExt {w} {a = a} lt ha) hp =
    let (pa , epa , q1) = hbind (prE c a) _ hp
        (va , ea) = tot pa ha epa
    in _ , cong (map (sext (bits (widthOf a)) (bits w))) ea
  tot p (tTrunc {w} {a = a} lt ha) hp =
    let (va , ea) = tot p ha hp
    in _ , cong (map (trunc (bits (widthOf a)) (bits w))) ea
  tot p (tSel {x0} {a} {b} hc ha hb) hp =
    let (px , epx , q1) = hbind (prE c x0) _ hp
        (pa , epa , q2) = hbind (prE c a) _ q1
        (pb , epb , q3) = hbind (prE c b) _ q2
        (vc , ec) = tot px hc epx
        (va , ea) = tot pa ha epa
        (vb , eb) = tot pb hb epb
        (r , er) = selTot (IM.nonzero vc) (IM.eval a) (IM.eval b) ea eb
    in r , trans (cong (λ m → m >>= λ v → if IM.nonzero v then IM.eval a else IM.eval b) ec) er
  tot p tUnk ()

  -- ---------------------------------------------------------------------------
  -- Truths, widths and choices

  caseAnd : ∀ a b x p → a ∶ W1 → b ∶ W1 →
            (∀ x p → IM.eval a ≡ just x → prE c a ≡ HM.Just p → Ok 1 x p) →
            (∀ x p → IM.eval b ≡ just x → prE c b ≡ HM.Just p → Ok 1 x p) →
            IM.eval (Logic LAnd a b) ≡ just x → prE c (Logic LAnd a b) ≡ HM.Just p → Ok 1 x p
  caseAnd a b x p ha hb iha ihb he hp =
    let (pa , epa , q1) = hbind (prE c a) _ hp
        (pb , epb , q2) = hbind (prE c b) _ q1
        (va , ea) = tot pa ha epa
        (vb , eb) = tot pb hb epb
        ev = trans (cong₂ (λ m n → m >>= λ x → if IM.nonzero x then map (λ y → IM.bool (IM.nonzero y)) n else just 0) ea eb)
                   (landEqB (va ℕ.≡ᵇ 0) (vb ℕ.≡ᵇ 0))
    in subst₂ (Ok 1) (just-inj (trans (sym ev) he))
              (trans (cong₂ (λ u v → truthP (+ suc j) (EBin CLAnd (pe (exactP (+ suc j) (wBits u) pa)) (pe (exactP (+ suc j) (wBits v) pb))))
                            (sym (widthOf-sound ha)) (sym (widthOf-sound hb))) (hjust q2))
              (land-ok j1 va vb _ _ (exact-ok j1 0 va pa (iha va pa ea epa)) (exact-ok j1 0 vb pb (ihb vb pb eb epb)))

  caseOr : ∀ a b x p → a ∶ W1 → b ∶ W1 →
           (∀ x p → IM.eval a ≡ just x → prE c a ≡ HM.Just p → Ok 1 x p) →
           (∀ x p → IM.eval b ≡ just x → prE c b ≡ HM.Just p → Ok 1 x p) →
           IM.eval (Logic LOr a b) ≡ just x → prE c (Logic LOr a b) ≡ HM.Just p → Ok 1 x p
  caseOr a b x p ha hb iha ihb he hp =
    let (pa , epa , q1) = hbind (prE c a) _ hp
        (pb , epb , q2) = hbind (prE c b) _ q1
        (va , ea) = tot pa ha epa
        (vb , eb) = tot pb hb epb
        ev = trans (cong₂ (λ m n → m >>= λ x → if IM.nonzero x then just 1 else map (λ y → IM.bool (IM.nonzero y)) n) ea eb)
                   (lorEqB (va ℕ.≡ᵇ 0) (vb ℕ.≡ᵇ 0))
    in subst₂ (Ok 1) (just-inj (trans (sym ev) he))
              (trans (cong₂ (λ u v → truthP (+ suc j) (EBin CLOr (pe (exactP (+ suc j) (wBits u) pa)) (pe (exactP (+ suc j) (wBits v) pb))))
                            (sym (widthOf-sound ha)) (sym (widthOf-sound hb))) (hjust q2))
              (lor-ok j1 va vb _ _ (exact-ok j1 0 va pa (iha va pa ea epa)) (exact-ok j1 0 vb pb (ihb vb pb eb epb)))

  caseNot : ∀ a x p → a ∶ W1 →
            (∀ x p → IM.eval a ≡ just x → prE c a ≡ HM.Just p → Ok 1 x p) →
            IM.eval (Not a) ≡ just x → prE c (Not a) ≡ HM.Just p → Ok 1 x p
  caseNot a x p ha iha he hp =
    let (pa , epa , q1) = hbind (prE c a) _ hp
        (va , ea) = tot pa ha epa
    in subst₂ (Ok 1) (trans (boolEq (va ℕ.≡ᵇ 0)) (just-inj (trans (sym (cong (map (λ x → IM.bool (x ℕ.≡ᵇ 0))) ea)) he)))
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

  -- (a choice, by the branches' width)
  SelP : W → W → P → P → P → P
  SelP u w px pa pb =
    MkP (ESel (pe (exactP (+ suc j) (wBits u) px)) (pe (exactP (+ suc j) (wBits w) pa)) (pe (exactP (+ suc j) (wBits w) pb)))
        (commonTy (pt (exactP (+ suc j) (wBits w) pa)) (pt (exactP (+ suc j) (wBits w) pb))) false (wBits w)

  selAt : ∀ w vc va vb px pa pb → Ok 1 vc px → Ok (bits w) va pa → Ok (bits w) vb pb →
          Ok (bits w) (if vc ℕ.≡ᵇ 0 then vb else va) (SelP W1 w px pa pb)
  selAt W1  vc va vb px pa pb oc oa ob = sel-ok 1 vc va vb _ _ _ (exact-ok j1 0 vc px oc) (exact-ok j1 0 va pa oa) (exact-ok j1 0 vb pb ob)
  selAt W8  vc va vb px pa pb oc oa ob = sel-ok 8 vc va vb _ _ _ (exact-ok j1 0 vc px oc) (exact-ok j1 7 va pa oa) (exact-ok j1 7 vb pb ob)
  selAt W16 vc va vb px pa pb oc oa ob = sel-ok 16 vc va vb _ _ _ (exact-ok j1 0 vc px oc) (exact-ok j1 15 va pa oa) (exact-ok j1 15 vb pb ob)
  selAt W32 vc va vb px pa pb oc oa ob = sel-ok 32 vc va vb _ _ _ (exact-ok j1 0 vc px oc) (exact-ok j1 31 va pa oa) (exact-ok j1 31 vb pb ob)
  selAt W64 vc va vb px pa pb oc oa ob = sel-ok 64 vc va vb _ _ _ (exact-ok j1 0 vc px oc) (exact-ok j1 63 va pa oa) (exact-ok j1 63 vb pb ob)

  caseSel : ∀ x0 a b w x p → x0 ∶ W1 → a ∶ w → b ∶ w →
            (∀ x p → IM.eval x0 ≡ just x → prE c x0 ≡ HM.Just p → Ok 1 x p) →
            (∀ x p → IM.eval a ≡ just x → prE c a ≡ HM.Just p → Ok (bits w) x p) →
            (∀ x p → IM.eval b ≡ just x → prE c b ≡ HM.Just p → Ok (bits w) x p) →
            IM.eval (Sel x0 a b) ≡ just x → prE c (Sel x0 a b) ≡ HM.Just p → Ok (bits w) x p
  caseSel x0 a b w x p hc ha hb ihc iha ihb he hp =
    let (px , epx , q1) = hbind (prE c x0) _ hp
        (pa , epa , q2) = hbind (prE c a) _ q1
        (pb , epb , q3) = hbind (prE c b) _ q2
        (vc , ec) = tot px hc epx
        (va , ea) = tot pa ha epa
        (vb , eb) = tot pb hb epb
        ev = trans (cong (λ m → m >>= λ v → if IM.nonzero v then IM.eval a else IM.eval b) ec)
                   (selEv (IM.nonzero vc) (IM.eval a) (IM.eval b) ea eb)
    in subst₂ (Ok (bits w)) (trans (sym (ifNot (vc ℕ.≡ᵇ 0) va vb)) (just-inj (trans (sym ev) he)))
              (trans (cong₂ (λ u v → SelP u v px pa pb) (sym (widthOf-sound hc)) (sym (widthOf-sound ha))) (hjust q3))
              (selAt w vc va vb px pa pb (ihc vc px ec epx) (iha va pa ea epa) (ihb vb pb eb epb))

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

  ltW : ∀ w n → ltI (+ n) (wBits w) ≡ (n ℕ.<ᵇ bits w)
  ltW W1  n = refl
  ltW W8  n = refl
  ltW W16 n = refl
  ltW W32 n = refl
  ltW W64 n = refl

  T≡ : ∀ b → b ≡ true → T b
  T≡ true refl = tt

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
  shiftAt Sar w n va pa p o ()

  caseShift : ∀ o a e w x p → a ∶ w → ∀ {u} → e ∶ u →
              (∀ x p → IM.eval a ≡ just x → prE c a ≡ HM.Just p → Ok (bits w) x p) →
              IM.eval (Shift o a e) ≡ just x → prE c (Shift o a e) ≡ HM.Just p → Ok (bits w) x p
  caseShift o a e w x p ha hc iha he hp =
    let (k , ek , q1) = hbind (cntOf e) _ hp
        (pa , epa , q2) = hbind (prE c a) _ q1
        (n , kn , ec) = cntConst k hc ek
        (va , ea , r1) = bind-just (IM.eval a) _ he
    in subst (λ y → Ok (bits w) y p)
             (just-inj (trans (sym (cong (map (IM.shOp o (bits w) va)) ec))
                              (subst (λ u → map (IM.shOp o (bits u) va) (IM.eval e) ≡ just x) (widthOf-sound ha) r1)))
             (shiftAt o w n va pa p (iha va pa ea epa)
                      (subst (λ u → shiftP (+ suc j) o (wBits u) (+ n) pa ≡ HM.Just p) (widthOf-sound ha)
                             (subst (λ kk → shiftP (+ suc j) o (wBits (widthOf a)) kk pa ≡ HM.Just p) kn q2)))

  -- ---------------------------------------------------------------------------
  -- The printer is right

  prE-ok : ∀ {e w} → e ∶ w → ∀ x p → IM.eval e ≡ just x → prE c e ≡ HM.Just p → Ok (bits w) x p
  prE-ok (tConst {w} {n} lt) x p he hp = caseConst w n x p lt he hp
  prE-ok (tReg {MkReg nm w}) x p he hp = caseReg nm w x p he hp
  prE-ok (tMem h) x p he ()
  prE-ok (tBin {o} {a} {b} {w} ha hb) x p he hp = caseBin o a b w x p ha (prE-ok ha) (prE-ok hb) he hp
  prE-ok (tShift {o} {a} {e} {w} ha hc) x p he hp = caseShift o a e w x p ha hc (prE-ok ha) he hp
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
