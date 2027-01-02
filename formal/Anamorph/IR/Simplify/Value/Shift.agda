-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- The rules of shift keep every value: a count of
-- 0, two shifts one way, a shift and a product, a shift through & and |,
-- the high half put back, and a value shifted up and down again. The
-- proofs follow shift-t's mutual structure; a recursive call is on the
-- operand's typing.

open import Anamorph.IR.Eval using (Machine)
open import Anamorph.IR.Simplify.Value.Laws using (FloatLaws)

module Anamorph.IR.Simplify.Value.Shift (M : Machine) (L : FloatLaws M) where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Bool.Base using (T)
open import Data.Integer.Base as ℤ using (+_)
import Data.Integer.Properties as ℤP
open import Data.Maybe.Base using (just)
open import Data.Nat.Base as ℕ using (ℕ; _<_; _≤_; _^_; _∸_; _+_; _*_; _<ᵇ_; _≤ᵇ_)
open import Data.Nat.Properties as NP using (≤ᵇ⇒≤; ≤⇒≤ᵇ; ≰⇒>)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (cong; subst; sym; trans)

open import Haskell.Prim using (Bool; True; False; if_then_else_)
open import Haskell.Prim.Bool using (_&&_)
open import Haskell.Prim.Integer using (iNumberInteger)

open import Anamorph.IR.Expr
open import Anamorph.IR.Typing
open import Anamorph.IR.Eval using (module Meaning)
open import Anamorph.IR.EvalI using (bitsI)
open import Anamorph.IR.EvalI.Model using (bitsI-ok)
open import Anamorph.IR.Range using (widthOf-sound; range)
open import Anamorph.IR.Simplify
open import Anamorph.Fuel
open import Anamorph.IR.Simplify.Views
open import Anamorph.IR.Simplify.Typing using (&&-l; &&-r; kOf-t; count-t; shift-t)
open import Anamorph.Prim using (eqI; andI; orI; ltI; leI; addI; subI; mulI; pow2)
open import Anamorph.Word using (andN; orN; mod2; shl; shr; and; or; mul)
open import Anamorph.Word.Laws using (mod2-id)
open import Anamorph.Word.BitLaws using (andN-<ˡ; andN-<ʳ; and-id; or-id)
open import Anamorph.Word.Ring using (jinj)
import Anamorph.Word.Shift as WS

open Meaning M
open import Anamorph.IR.Simplify.Value.Base M
open import Anamorph.IR.Simplify.Value.BinSem M using (binV; cv; +inj)
open import Anamorph.IR.Simplify.Value.Bounds M using (bitsBound-ok; BBz; bbz; bits≤64; onesE; pow-1)
open import Anamorph.IR.Simplify.Value.Bin M L using (bin-ok)

-- ---------------------------------------------------------------------------
-- Small things

pred< : ∀ m → 0 < m → m ∸ 1 < m
pred< (ℕ.suc m) _ = NP.n<1+n m

ones< : ∀ n → 2 ^ n ∸ 1 < 2 ^ n
ones< n = pred< (2 ^ n) (NP.m^n>0 2 n)

bits-pos : ∀ w → 0 < bits w
bits-pos W1  = ℕ.s≤s ℕ.z≤n
bits-pos W8  = ℕ.s≤s ℕ.z≤n
bits-pos W16 = ℕ.s≤s ℕ.z≤n
bits-pos W32 = ℕ.s≤s ℕ.z≤n
bits-pos W64 = ℕ.s≤s ℕ.z≤n

64<256 : 64 < 256
64<256 = NP.m≤m+n 65 191

≤ᵇ-T : ∀ m n → (m ≤ᵇ n) ≡ True → m ≤ n
≤ᵇ-T m n e = ≤ᵇ⇒≤ m n (subst T (sym e) tt)

≤ᵇ-F : ∀ m n → (m ≤ᵇ n) ≡ False → n < m
≤ᵇ-F m n e = ≰⇒> (λ le → subst T e (≤⇒≤ᵇ le))

ltBits : ∀ {x w} m → x ∶ w → ltI (+ m) (bitsI (widthOf x)) ≡ True → m < bits w
ltBits {x} {w} m tx c =
  WS.<ᵇ-T m (bits w) (subst (λ z → ltI (+ m) z ≡ True) (trans (cong bitsI (widthOf-sound tx)) (bitsI-ok w)) c)

leBits : ∀ {x w} m → x ∶ w → leI (+ m) (bitsI (widthOf x)) ≡ True → m ≤ bits w
leBits {x} {w} m tx c =
  ≤ᵇ-T m (bits w) (subst (λ z → leI (+ m) z ≡ True) (trans (cong bitsI (widthOf-sound tx)) (bitsI-ok w)) c)

-- a count's value
cnt8 : ∀ m → m < 256 → eval (count (+ m)) ≡ just m
cnt8 m lt = trans (cnstE W8 (+ m)) (cong just (mod2-id 8 lt))

cntAdd : ∀ {w} m → m < bits w → eval (count (+ m)) ≡ just m
cntAdd {w} m lt = cnt8 m (NP.<-trans (NP.<-≤-trans lt (bits≤64 w)) 64<256)

cntSub : ∀ m n → n ≤ m → m < 64 → eval (count (subI (+ m) (+ n))) ≡ just (m ∸ n)
cntSub m n le lt =
  trans (cnstE W8 (subI (+ m) (+ n)))
    (cong just (trans (cong (mod2 8) (trans (ℤP.m-n≡m⊖n m n) (ℤP.⊖-≥ le)))
                      (mod2-id 8 (NP.≤-<-trans (NP.m∸n≤m m n) (NP.<-trans lt 64<256)))))

-- the masks the rules build
maskK : ∀ {x w} nn → x ∶ w →
        mod2 (bits w) (andI (ones x) (mulI (ones x) (pow2 (+ nn)))) ≡ andN (2 ^ bits w ∸ 1) ((2 ^ bits w ∸ 1) * 2 ^ nn)
maskK {x} {w} nn tx =
  trans (cong (λ z → mod2 (bits w) (andI z (mulI z (+ (2 ^ nn))))) (onesE {x} {w} (widthOf-sound tx)))
    (trans (cong (λ z → mod2 (bits w) (andI (+ (2 ^ bits w ∸ 1)) z)) (sym (ℤP.pos-* (2 ^ bits w ∸ 1) (2 ^ nn))))
      (mod2-id (bits w) (andN-<ˡ (bits w) (2 ^ bits w ∸ 1) _ (ones< (bits w)))))

pmaskK : ∀ {x w} pn nn → x ∶ w →
         mod2 (bits w) (andI (mulI (+ pn) (pow2 (+ nn))) (ones x)) ≡ andN (pn * 2 ^ nn) (2 ^ bits w ∸ 1)
pmaskK {x} {w} pn nn tx =
  trans (cong (λ z → mod2 (bits w) (andI (mulI (+ pn) (+ (2 ^ nn))) z)) (onesE {x} {w} (widthOf-sound tx)))
    (trans (cong (λ z → mod2 (bits w) (andI z (+ (2 ^ bits w ∸ 1)))) (sym (ℤP.pos-* pn (2 ^ nn))))
      (mod2-id (bits w) (andN-<ʳ (bits w) (pn * 2 ^ nn) _ (ones< (bits w)))))

lowK : ∀ {x w} nn → x ∶ w → nn < bits w →
       mod2 (bits w) (subI (pow2 (subI (bitsI (widthOf x)) (+ nn))) (+ 1)) ≡ 2 ^ (bits w ∸ nn) ∸ 1
lowK {x} {w} nn tx lt =
  trans (cong (λ z → mod2 (bits w) (subI (pow2 (subI z (+ nn))) (+ 1))) (trans (cong bitsI (widthOf-sound tx)) (bitsI-ok w)))
    (trans (cong (λ z → mod2 (bits w) (subI (pow2 z) (+ 1))) (trans (ℤP.m-n≡m⊖n (bits w) nn) (ℤP.⊖-≥ (NP.<⇒≤ lt))))
      (trans (cong (mod2 (bits w)) (pow-1 (bits w ∸ nn)))
        (mod2-id (bits w) (NP.<-≤-trans (ones< (bits w ∸ nn)) (NP.^-monoʳ-≤ 2 (NP.m∸n≤m (bits w) nn))))))

-- a value and the low bits of x's width
masked : ∀ {x w av} f a nn → x ∶ w → a ∶ w → nn < bits w → eval a ≡ just av →
         eval (bin f And a (lowBits x (+ nn))) ≡ just (andN av (2 ^ (bits w ∸ nn) ∸ 1))
masked {x} {w} {av} f a nn tx ta lt ea =
  run (bin-ok f And a (lowBits x (+ nn)) ta (kOf-t (subI (pow2 (subI (bitsI (widthOf x)) (+ nn))) (+ 1)) tx))
    (trans (binV And (lowBits x (+ nn)) ta ea (kOfE (subI (pow2 (subI (bitsI (widthOf x)) (+ nn))) (+ 1)) tx))
      (cong just (trans (cong (λ z → mod2 (bits w) (+ andN av z)) (lowK nn tx lt)) (and-id (bits w) av _ (range M ta ea)))))

-- | A shift by a constant: the operand's value, and the shift's.
data ShK (o : ShOp) (w : W) (a : Expr) (n v : ℕ) : Set where
  shK : ∀ y → eval a ≡ just y → shOp o (bits w) y n ≡ v → ShK o w a n v

shK′ : ∀ {o w w1 a nn v} → nn < 2 ^ bits w1 → ShE o w a (Const w1 (+ nn)) v → ShK o w a nn v
shK′ {o} {w} {w1} ln (shE y k ea ec op) = shK y ea (trans (cong (shOp o (bits w) y) (sym (cv {w1} ec ln))) op)

shK↓ : ∀ {o w w1 a nn v} → a ∶ w → nn < 2 ^ bits w1 → eval (Shift o a (Const w1 (+ nn))) ≡ just v → ShK o w a nn v
shK↓ {o} {w} {w1} {a} {nn} ta ln p = shK′ {o} {w} {w1} {a} {nn} ln (shE↓ {o} {w} {a} {Const w1 (+ nn)} ta p)

-- ---------------------------------------------------------------------------
-- A count of 0

shOp-0 : ∀ o W x → 0 < W → x < 2 ^ W → shOp o W x 0 ≡ x
shOp-0 Shl W x lt lx = WS.shl-0 W x lt lx
shOp-0 Shr W x lt _  = WS.shr-0 W x lt
shOp-0 Sar W x lt lx = WS.sar-0 W x lt lx

zero′ : ∀ {o w a c v} → a ∶ w → eval c ≡ just 0 → ShE o w a c v → eval a ≡ just v
zero′ {o} {w} ta e0 (shE x k ea ec op) =
  trans ea (cong just (trans (sym (shOp-0 o (bits w) x (bits-pos w) (range M ta ea)))
                             (trans (cong (shOp o (bits w) x) (jinj (trans (sym e0) ec))) op)))

sZero-ok : ∀ {w u} o a c n → a ∶ w → c ∶ u → Shift o a c ⊑ n → Shift o a c ⊑ sZero a c n
sZero-ok {w} o a c n ta tc hn =
  if-elim (λ z → Shift o a c ⊑ z) (isK (+ 0) c)
    (λ k → refines (λ p → zero′ {o} {w} {a} {c} ta (isK-E 0 tc k) (shE↓ {o} {w} {a} {c} ta p)))
    (λ _ → hn)

-- ---------------------------------------------------------------------------
-- The rules with no recursion

-- (x * k) << n
mulShl′ : ∀ {w x kn nn y v} → x ∶ w → kn < 2 ^ bits w → BinE Mul w x (Const w (+ kn)) y → shl (bits w) y nn ≡ v →
          eval (Bin Mul x (kOf x (mulI (+ kn) (pow2 (+ nn))))) ≡ just v
mulShl′ {w} {x} {kn} {nn} tx lk (binE xv kv ex ek op) sh =
  trans (binV Mul (kOf x (mulI (+ kn) (pow2 (+ nn)))) tx ex (kOfE (mulI (+ kn) (pow2 (+ nn))) tx))
    (cong just (trans (sym (WS.shlMul (bits w) xv kn nn))
      (trans (cong (λ z → shl (bits w) z nn)
                   (jinj (trans (cong (λ k → just (mul (bits w) xv k)) (sym (cv {w} ek lk))) op))) sh)))

mulShlK : ∀ {w x kn nn v} → x ∶ w → kn < 2 ^ bits w → ShK Shl w (Bin Mul x (Const w (+ kn))) nn v →
          eval (Bin Mul x (kOf x (mulI (+ kn) (pow2 (+ nn))))) ≡ just v
mulShlK {w} {x} {kn} tx lk (shK y ea op) = mulShl′ tx lk (binE↓ {Mul} {w} {x} {Const w (+ kn)} tx ea) op

sShlMul-ok : ∀ {w w1 a nn next} → sShlMul-V a (+ nn) next → a ∶ w → nn < 2 ^ bits w1 →
             Shift Shl a (Const w1 (+ nn)) ⊑ next → Shift Shl a (Const w1 (+ nn)) ⊑ sShlMul a (+ nn) next
sShlMul-ok {w} {w1} {nn = nn} (sShlMul-1 x _ _ _ next) (tBin tx (tConst {n = kn} lk)) ln hn =
  if-elim (λ z → Shift Shl (Bin Mul x (Const w (+ kn))) (Const w1 (+ nn)) ⊑ z) (ltI (+ nn) (+ 16))
    (λ _ → refines (λ p → mulShlK tx lk (shK↓ {Shl} {w} {w1} {Bin Mul x (Const w (+ kn))} {nn} (tBin tx (tConst lk)) ln p)))
    (λ _ → hn)
sShlMul-ok (sShlMul-2 _ _ _ eq) _ _ hn = ⊑-≡ eq hn

-- (x << k) << n
shlShlK′ : ∀ {w x kn nn y v} → x ∶ w → kn + nn < bits w → ShK Shl w x kn y → shl (bits w) y nn ≡ v →
           eval (Shift Shl x (count (+ (kn + nn)))) ≡ just v
shlShlK′ {w} {x} {kn} {nn} tx lt (shK xv ex op1) op2 =
  trans (shE↑ {Shl} {w} {x} {count (+ (kn + nn))} tx ex (cntAdd {w} (kn + nn) lt))
    (cong just (trans (sym (WS.shlShl (bits w) xv kn nn)) (trans (cong (λ z → shl (bits w) z nn) op1) op2)))

shlShlK : ∀ {w w1 x kn nn v} → x ∶ w → kn < 2 ^ bits w1 → kn + nn < bits w →
          ShK Shl w (Shift Shl x (Const w1 (+ kn))) nn v → eval (Shift Shl x (count (+ (kn + nn)))) ≡ just v
shlShlK {w} {w1} {x} {kn} tx lk lt (shK y ea op) = shlShlK′ tx lt (shK↓ {Shl} {w} {w1} {x} {kn} tx lk ea) op

sShlShl-ok : ∀ {w w1 a nn next} → sShlShl-V a (+ nn) next → a ∶ w → nn < 2 ^ bits w1 →
             Shift Shl a (Const w1 (+ nn)) ⊑ next → Shift Shl a (Const w1 (+ nn)) ⊑ sShlShl a (+ nn) next
sShlShl-ok {w} {w1} {nn = nn} (sShlShl-1 x w1′ _ _ next) (tShift tx (tConst {n = kn} lk)) ln hn =
  if-elim (λ z → Shift Shl (Shift Shl x (Const w1′ (+ kn))) (Const w1 (+ nn)) ⊑ z)
    (ltI (addI (+ kn) (+ nn)) (bitsI (widthOf x)))
    (λ c → refines (λ p → shlShlK {w} {w1′} {x} {kn} {nn} tx lk (ltBits (kn + nn) tx c)
                            (shK↓ {Shl} {w} {w1} {Shift Shl x (Const w1′ (+ kn))} {nn} (tShift tx (tConst lk)) ln p)))
    (λ _ → hn)
sShlShl-ok (sShlShl-2 _ _ _ eq) _ _ hn = ⊑-≡ eq hn

-- (x >> k) >> n
shrShrK′ : ∀ {w x kn nn y v} → x ∶ w → kn + nn < bits w → ShK Shr w x kn y → shr (bits w) y nn ≡ v →
           eval (Shift Shr x (count (+ (kn + nn)))) ≡ just v
shrShrK′ {w} {x} {kn} {nn} tx lt (shK xv ex op1) op2 =
  trans (shE↑ {Shr} {w} {x} {count (+ (kn + nn))} tx ex (cntAdd {w} (kn + nn) lt))
    (cong just (trans (sym (WS.shrShr (bits w) xv kn nn lt)) (trans (cong (λ z → shr (bits w) z nn) op1) op2)))

shrShrK : ∀ {w w1 x kn nn v} → x ∶ w → kn < 2 ^ bits w1 → kn + nn < bits w →
          ShK Shr w (Shift Shr x (Const w1 (+ kn))) nn v → eval (Shift Shr x (count (+ (kn + nn)))) ≡ just v
shrShrK {w} {w1} {x} {kn} tx lk lt (shK y ea op) = shrShrK′ tx lt (shK↓ {Shr} {w} {w1} {x} {kn} tx lk ea) op

sShrShr-ok : ∀ {w w1 a nn next} → sShrShr-V a (+ nn) next → a ∶ w → nn < 2 ^ bits w1 →
             Shift Shr a (Const w1 (+ nn)) ⊑ next → Shift Shr a (Const w1 (+ nn)) ⊑ sShrShr a (+ nn) next
sShrShr-ok {w} {w1} {nn = nn} (sShrShr-1 x w1′ _ _ next) (tShift tx (tConst {n = kn} lk)) ln hn =
  if-elim (λ z → Shift Shr (Shift Shr x (Const w1′ (+ kn))) (Const w1 (+ nn)) ⊑ z)
    (ltI (addI (+ kn) (+ nn)) (bitsI (widthOf x)))
    (λ c → refines (λ p → shrShrK {w} {w1′} {x} {kn} {nn} tx lk (ltBits (kn + nn) tx c)
                            (shK↓ {Shr} {w} {w1} {Shift Shr x (Const w1′ (+ kn))} {nn} (tShift tx (tConst lk)) ln p)))
    (λ _ → hn)
sShrShr-ok (sShrShr-2 _ _ _ eq) _ _ hn = ⊑-≡ eq hn

-- (x >> n) << n: x & (ones << n)
shlShrK′ : ∀ {w x kn nn y v} → x ∶ w → kn ≡ nn → ShK Shr w x kn y → shl (bits w) y nn ≡ v →
           eval (Bin And x (kOf x (andI (ones x) (mulI (ones x) (pow2 (+ nn)))))) ≡ just v
shlShrK′ {w} {x} {kn} {nn} tx refl (shK xv ex op1) op2 =
  trans (binV And (kOf x (andI (ones x) (mulI (ones x) (pow2 (+ nn))))) tx ex (kOfE (andI (ones x) (mulI (ones x) (pow2 (+ nn)))) tx))
    (cong just (trans (cong (λ z → mod2 (bits w) (+ andN xv z)) (maskK nn tx))
      (trans (and-id (bits w) xv _ (range M tx ex))
        (trans (sym (WS.shlShr (bits w) xv nn)) (trans (cong (λ z → shl (bits w) z nn) op1) op2)))))

shlShrK : ∀ {w w1 x kn nn v} → x ∶ w → kn < 2 ^ bits w1 → kn ≡ nn →
          ShK Shl w (Shift Shr x (Const w1 (+ kn))) nn v →
          eval (Bin And x (kOf x (andI (ones x) (mulI (ones x) (pow2 (+ nn)))))) ≡ just v
shlShrK {w} {w1} {x} {kn} tx lk e (shK y ea op) = shlShrK′ tx e (shK↓ {Shr} {w} {w1} {x} {kn} tx lk ea) op

-- ---------------------------------------------------------------------------
-- The rules that shift again

mutual
  shift-ok : ∀ {w u} f o a c → a ∶ w → c ∶ u → Shift o a c ⊑ shift f o a c
  shift-ok f o a c ta tc = sZero-ok o a c (sShl f o a c c) ta tc (sShl-ok f (sShl-v f o a c c) ta tc refl)

  sShl-ok : ∀ {w u} f {o a c c'} → sShl-V f o a c c' → a ∶ w → c ∶ u → c ≡ c' → Shift o a c ⊑ sShl f o a c c'
  sShl-ok f (sShl-1 _ a _ _ _) ta (tConst {w1} {nn} ln) refl = shlRules-ok f a w1 nn ta ln
  sShl-ok f (sShl-2 _ a _ _ _) ta (tConst {w1} {nn} ln) refl = shrRules-ok f a w1 nn ta ln
  sShl-ok f (sShl-3 _ _ _ _ _ eq) _ _ _ = ⊑-≡ eq ⊑-refl

  shlRules-ok : ∀ {w} f a w1 nn → a ∶ w → nn < 2 ^ bits w1 →
                Shift Shl a (Const w1 (+ nn)) ⊑ shlRules f a (Const w1 (+ nn)) (+ nn)
  shlRules-ok f a w1 nn ta ln =
    sShlMul-ok (sShlMul-v a (+ nn) _) ta ln
      (sShlShr-ok f (sShlShr-v f a (+ nn) _) ta ln
        (sShlAndShr-ok f (sShlAndShr-v f a (Const w1 (+ nn)) (+ nn) _) ta ln
          (sShlOr-ok f (sShlOr-v f a (Const w1 (+ nn)) (+ nn) _) ta ln
            (sShlShl-ok (sShlShl-v a (+ nn) _) ta ln ⊑-refl))))

  shrRules-ok : ∀ {w} f a w1 nn → a ∶ w → nn < 2 ^ bits w1 →
                Shift Shr a (Const w1 (+ nn)) ⊑ shrRules f a (Const w1 (+ nn)) (+ nn)
  shrRules-ok f a w1 nn ta ln =
    sShrShr-ok (sShrShr-v a (+ nn) _) ta ln (sShrShl-ok f (sShrShl-v f a (+ nn) _) ta ln ⊑-refl)

  sShlShr-ok : ∀ {w w1} f {a nn next} → sShlShr-V f a (+ nn) next → a ∶ w → nn < 2 ^ bits w1 →
               Shift Shl a (Const w1 (+ nn)) ⊑ next → Shift Shl a (Const w1 (+ nn)) ⊑ sShlShr f a (+ nn) next
  sShlShr-ok {w} {w1} f {nn = nn} (sShlShr-1 _ x w1′ _ _ next) (tShift tx (tConst {n = kn} lk)) ln hn =
    if-elim (λ z → Shift Shl (Shift Shr x (Const w1′ (+ kn))) (Const w1 (+ nn)) ⊑ z)
      (eqI (+ kn) (+ nn) && ltI (+ nn) (+ 64))
      (λ c → ⊑-trans
        (refines (λ p → shlShrK {w} {w1′} {x} {kn} {nn} tx lk (+inj (eqI-ok (+ kn) (+ nn) (&&-l (eqI (+ kn) (+ nn)) _ c)))
                          (shK↓ {Shl} {w} {w1} {Shift Shr x (Const w1′ (+ kn))} {nn} (tShift tx (tConst lk)) ln p)))
        (bin-ok f And x (kOf x (andI (ones x) (mulI (ones x) (pow2 (+ nn))))) tx
          (kOf-t (andI (ones x) (mulI (ones x) (pow2 (+ nn)))) tx)))
      (λ _ → hn)
  sShlShr-ok f (sShlShr-2 _ _ _ _ eq) _ _ hn = ⊑-≡ eq hn

  sShlAndShr-ok : ∀ {w w1} f {a nn next} → sShlAndShr-V f a (Const w1 (+ nn)) (+ nn) next → a ∶ w → nn < 2 ^ bits w1 →
                  Shift Shl a (Const w1 (+ nn)) ⊑ next →
                  Shift Shl a (Const w1 (+ nn)) ⊑ sShlAndShr f a (Const w1 (+ nn)) (+ nn) next
  sShlAndShr-ok {w} {w1} f {nn = nn} (sShlAndShr-1 _ x _ _ _ _ next) (tBin tx (tConst {n = pn} lp)) ln hn =
    sShlAndShrOf-ok f (sShlAndShrOf-v f x x (+ pn) (Const w1 (+ nn)) (+ nn) next) tx lp ln hn
  sShlAndShr-ok f (sShlAndShr-2 _ _ _ _ _ eq) _ _ hn = ⊑-≡ eq hn

  sShlAndShrOf-ok : ∀ {w w1} f {x x' pn nn next} → sShlAndShrOf-V f x x' (+ pn) (Const w1 (+ nn)) (+ nn) next →
                    x ∶ w → pn < 2 ^ bits w → nn < 2 ^ bits w1 →
                    Shift Shl (Bin And x (Const w (+ pn))) (Const w1 (+ nn)) ⊑ next →
                    Shift Shl (Bin And x (Const w (+ pn))) (Const w1 (+ nn)) ⊑ sShlAndShrOf f x x' (+ pn) (Const w1 (+ nn)) (+ nn) next
  sShlAndShrOf-ok {w} {w1} f {pn = pn} {nn} (sShlAndShrOf-1 _ x _ _ k _ _ _ next) tx lp ln hn =
    if-elim (λ z → Shift Shl (Bin And x (Const w (+ pn))) (Const w1 (+ nn)) ⊑ z)
      (eqI k (+ nn) && ltI (+ nn) (+ 64))
      (λ _ → ⊑-trans (andShl f tx lp ln)
        (bin-ok f And (shift f Shl x (Const w1 (+ nn))) (kOf x (andI (mulI (+ pn) (pow2 (+ nn))) (ones x)))
          (shift-t f Shl x (Const w1 (+ nn)) tx (tConst ln)) (kOf-t (andI (mulI (+ pn) (pow2 (+ nn))) (ones x)) tx)))
      (λ _ → hn)
  sShlAndShrOf-ok f (sShlAndShrOf-2 _ _ _ _ _ _ _ eq) _ _ _ hn = ⊑-≡ eq hn

  -- (x & p) << n
  andShl : ∀ {w w1 x pn nn} f → x ∶ w → pn < 2 ^ bits w → nn < 2 ^ bits w1 →
           Shift Shl (Bin And x (Const w (+ pn))) (Const w1 (+ nn)) ⊑
           Bin And (shift f Shl x (Const w1 (+ nn))) (kOf x (andI (mulI (+ pn) (pow2 (+ nn))) (ones x)))
  andShl {w} {w1} {x} {pn} {nn} f tx lp ln =
    refines (λ p → andShlK f tx lp ln (shK↓ {Shl} {w} {w1} {Bin And x (Const w (+ pn))} {nn} (tBin tx (tConst lp)) ln p))

  andShlK : ∀ {w w1 x pn nn v} f → x ∶ w → pn < 2 ^ bits w → nn < 2 ^ bits w1 →
            ShK Shl w (Bin And x (Const w (+ pn))) nn v →
            eval (Bin And (shift f Shl x (Const w1 (+ nn))) (kOf x (andI (mulI (+ pn) (pow2 (+ nn))) (ones x)))) ≡ just v
  andShlK {w} {w1} {x} {pn} f tx lp ln (shK y ea op) = andShlK′ f tx lp ln (binE↓ {And} {w} {x} {Const w (+ pn)} tx ea) op

  andShlK′ : ∀ {w w1 x pn nn y v} f → x ∶ w → pn < 2 ^ bits w → nn < 2 ^ bits w1 →
             BinE And w x (Const w (+ pn)) y → shl (bits w) y nn ≡ v →
             eval (Bin And (shift f Shl x (Const w1 (+ nn))) (kOf x (andI (mulI (+ pn) (pow2 (+ nn))) (ones x)))) ≡ just v
  andShlK′ {w} {w1} {x} {pn} {nn} f tx lp ln (binE xv pv ex ep op1) op2 =
    trans (binV And (kOf x (andI (mulI (+ pn) (pow2 (+ nn))) (ones x))) (shift-t f Shl x (Const w1 (+ nn)) tx (tConst ln))
                (run (shift-ok f Shl x (Const w1 (+ nn)) tx (tConst ln)) (shE↑ {Shl} {w} {x} {Const w1 (+ nn)} tx ex (constE {w1} ln)))
                (kOfE (andI (mulI (+ pn) (pow2 (+ nn))) (ones x)) tx))
      (cong just (trans (cong (λ z → mod2 (bits w) (+ andN (shl (bits w) xv nn) z)) (pmaskK pn nn tx))
        (trans (and-id (bits w) (shl (bits w) xv nn) _
                  (range M (tShift {Shl} {x} {Const w1 (+ nn)} tx (tConst ln)) (shE↑ {Shl} {w} {x} {Const w1 (+ nn)} tx ex (constE {w1} ln))))
          (trans (sym (WS.shlAnd (bits w) xv pn nn))
            (trans (cong (λ z → shl (bits w) z nn)
                     (trans (cong (andN xv) (sym (cv {w} ep lp))) (sym (trans (sym (jinj op1)) (and-id (bits w) xv pv (range M tx ex))))))
              op2)))))

  sShlOr-ok : ∀ {w w1} f {a nn next} → sShlOr-V f a (Const w1 (+ nn)) (+ nn) next → a ∶ w → nn < 2 ^ bits w1 →
              Shift Shl a (Const w1 (+ nn)) ⊑ next →
              Shift Shl a (Const w1 (+ nn)) ⊑ sShlOr f a (Const w1 (+ nn)) (+ nn) next
  sShlOr-ok {w} {w1} f {nn = nn} (sShlOr-1 _ x _ _ _ _ next) (tBin tx (tConst {n = pn} lp)) ln hn =
    if-elim (λ z → Shift Shl (Bin Or x (Const w (+ pn))) (Const w1 (+ nn)) ⊑ z) (ltI (+ nn) (+ 64))
      (λ _ → ⊑-trans (orShl f tx lp ln)
        (bin-ok f Or (shift f Shl x (Const w1 (+ nn))) (kOf x (andI (mulI (+ pn) (pow2 (+ nn))) (ones x)))
          (shift-t f Shl x (Const w1 (+ nn)) tx (tConst ln)) (kOf-t (andI (mulI (+ pn) (pow2 (+ nn))) (ones x)) tx)))
      (λ _ → hn)
  sShlOr-ok f (sShlOr-2 _ _ _ _ _ eq) _ _ hn = ⊑-≡ eq hn

  -- (x | p) << n
  orShl : ∀ {w w1 x pn nn} f → x ∶ w → pn < 2 ^ bits w → nn < 2 ^ bits w1 →
          Shift Shl (Bin Or x (Const w (+ pn))) (Const w1 (+ nn)) ⊑
          Bin Or (shift f Shl x (Const w1 (+ nn))) (kOf x (andI (mulI (+ pn) (pow2 (+ nn))) (ones x)))
  orShl {w} {w1} {x} {pn} {nn} f tx lp ln =
    refines (λ p → orShlK f tx lp ln (shK↓ {Shl} {w} {w1} {Bin Or x (Const w (+ pn))} {nn} (tBin tx (tConst lp)) ln p))

  orShlK : ∀ {w w1 x pn nn v} f → x ∶ w → pn < 2 ^ bits w → nn < 2 ^ bits w1 →
           ShK Shl w (Bin Or x (Const w (+ pn))) nn v →
           eval (Bin Or (shift f Shl x (Const w1 (+ nn))) (kOf x (andI (mulI (+ pn) (pow2 (+ nn))) (ones x)))) ≡ just v
  orShlK {w} {w1} {x} {pn} f tx lp ln (shK y ea op) = orShlK′ f tx lp ln (binE↓ {Or} {w} {x} {Const w (+ pn)} tx ea) op

  orShlK′ : ∀ {w w1 x pn nn y v} f → x ∶ w → pn < 2 ^ bits w → nn < 2 ^ bits w1 →
            BinE Or w x (Const w (+ pn)) y → shl (bits w) y nn ≡ v →
            eval (Bin Or (shift f Shl x (Const w1 (+ nn))) (kOf x (andI (mulI (+ pn) (pow2 (+ nn))) (ones x)))) ≡ just v
  orShlK′ {w} {w1} {x} {pn} {nn} f tx lp ln (binE xv pv ex ep op1) op2 =
    trans (binV Or (kOf x (andI (mulI (+ pn) (pow2 (+ nn))) (ones x))) (shift-t f Shl x (Const w1 (+ nn)) tx (tConst ln))
                (run (shift-ok f Shl x (Const w1 (+ nn)) tx (tConst ln)) (shE↑ {Shl} {w} {x} {Const w1 (+ nn)} tx ex (constE {w1} ln)))
                (kOfE (andI (mulI (+ pn) (pow2 (+ nn))) (ones x)) tx))
      (cong just (trans (cong (λ z → mod2 (bits w) (+ orN (shl (bits w) xv nn) z)) (pmaskK pn nn tx))
        (trans (or-id (bits w) (shl (bits w) xv nn) _
                  (range M (tShift {Shl} {x} {Const w1 (+ nn)} tx (tConst ln)) (shE↑ {Shl} {w} {x} {Const w1 (+ nn)} tx ex (constE {w1} ln)))
                  (andN-<ʳ (bits w) (pn * 2 ^ nn) _ (ones< (bits w))))
          (trans (sym (WS.shlOr (bits w) xv pn nn))
            (trans (cong (λ z → shl (bits w) z nn)
                     (trans (cong (orN xv) (sym (cv {w} ep lp)))
                       (sym (trans (sym (jinj op1))
                         (or-id (bits w) xv pv (range M tx ex) (subst (_< 2 ^ bits w) (sym (cv {w} ep lp)) lp))))))
              op2)))))

  -- (x << k) >> n
  sShrShl-ok : ∀ {w w1} f {a nn next} → sShrShl-V f a (+ nn) next → a ∶ w → nn < 2 ^ bits w1 →
               Shift Shr a (Const w1 (+ nn)) ⊑ next → Shift Shr a (Const w1 (+ nn)) ⊑ sShrShl f a (+ nn) next
  sShrShl-ok {w} {w1} f {nn = nn} (sShrShl-1 _ x w1′ _ _ next) (tShift tx (tConst {n = kn} lk)) ln hn =
    if-elim (λ z → Shift Shr (Shift Shl x (Const w1′ (+ kn))) (Const w1 (+ nn)) ⊑ z)
      (ltI (+ kn) (+ 64) && ltI (+ nn) (+ 64) && leI (addI (bitsBound x) (+ kn)) (bitsI (widthOf x)))
      (λ c → refines (λ p → shrShlK {w} {w1′} {x} {kn} {nn} f tx lk (&&-3 (ltI (+ kn) (+ 64)) (ltI (+ nn) (+ 64)) _ c)
                              (shK↓ {Shr} {w} {w1} {Shift Shl x (Const w1′ (+ kn))} {nn} (tShift tx (tConst lk)) ln p)))
      (λ _ → sShrShlMask-ok {w} {w1} {w1′} f x kn nn tx lk ln hn)
  sShrShl-ok f (sShrShl-2 _ _ _ _ eq) _ _ hn = ⊑-≡ eq hn

  sShrShlMask-ok : ∀ {w w1 w1′} f x kn nn {next} → x ∶ w → kn < 2 ^ bits w1′ → nn < 2 ^ bits w1 →
                   Shift Shr (Shift Shl x (Const w1′ (+ kn))) (Const w1 (+ nn)) ⊑ next →
                   Shift Shr (Shift Shl x (Const w1′ (+ kn))) (Const w1 (+ nn)) ⊑ sShrShlMask f x (+ kn) (+ nn) next
  sShrShlMask-ok {w} {w1} {w1′} f x kn nn tx lk ln hn =
    if-elim (λ z → Shift Shr (Shift Shl x (Const w1′ (+ kn))) (Const w1 (+ nn)) ⊑ z)
      (ltI (+ kn) (bitsI (widthOf x)) && ltI (+ nn) (bitsI (widthOf x)))
      (λ c → refines (λ p → maskShK {w} {w1′} {x} {kn} {nn} f tx lk
                              (ltBits kn tx (&&-l (ltI (+ kn) (bitsI (widthOf x))) _ c))
                              (ltBits nn tx (&&-r (ltI (+ kn) (bitsI (widthOf x))) _ c))
                              (shK↓ {Shr} {w} {w1} {Shift Shl x (Const w1′ (+ kn))} {nn} (tShift tx (tConst lk)) ln p)))
      (λ _ → hn)

  maskShK : ∀ {w w1 x kn nn v} f → x ∶ w → kn < 2 ^ bits w1 → kn < bits w → nn < bits w →
            ShK Shr w (Shift Shl x (Const w1 (+ kn))) nn v →
            eval (if leI (+ nn) (+ kn) then bin f And (shift f Shl x (count (subI (+ kn) (+ nn)))) (lowBits x (+ nn))
                                       else bin f And (shift f Shr x (count (subI (+ nn) (+ kn)))) (lowBits x (+ nn))) ≡ just v
  maskShK {w} {w1} {x} {kn} f tx lk l1 l2 (shK y ea op) = maskShK′ f tx l1 l2 (shK↓ {Shl} {w} {w1} {x} {kn} tx lk ea) op

  maskShK′ : ∀ {w x kn nn y v} f → x ∶ w → kn < bits w → nn < bits w → ShK Shl w x kn y → shr (bits w) y nn ≡ v →
             eval (if leI (+ nn) (+ kn) then bin f And (shift f Shl x (count (subI (+ kn) (+ nn)))) (lowBits x (+ nn))
                                        else bin f And (shift f Shr x (count (subI (+ nn) (+ kn)))) (lowBits x (+ nn))) ≡ just v
  maskShK′ {w} {x} {kn} {nn} {y} {v} f tx l1 l2 (shK xv ex op1) op2 =
    if-elim (λ z → eval z ≡ just v) (leI (+ nn) (+ kn))
      (λ c → trans (masked f (shift f Shl x (count (subI (+ kn) (+ nn)))) nn tx (shift-t f Shl x (count (subI (+ kn) (+ nn))) tx (count-t (subI (+ kn) (+ nn)))) l2
                     (run (shift-ok f Shl x (count (subI (+ kn) (+ nn))) tx (count-t (subI (+ kn) (+ nn))))
                          (shE↑ {Shl} {w} {x} {count (subI (+ kn) (+ nn))} tx ex
                            (cntSub kn nn (≤ᵇ-T nn kn c) (NP.<-≤-trans l1 (bits≤64 w))))))
               (cong just (trans (sym (WS.shrShlM-le (bits w) xv kn nn l2 (≤ᵇ-T nn kn c)))
                 (trans (cong (λ z → shr (bits w) z nn) op1) op2))))
      (λ c → trans (masked f (shift f Shr x (count (subI (+ nn) (+ kn)))) nn tx (shift-t f Shr x (count (subI (+ nn) (+ kn))) tx (count-t (subI (+ nn) (+ kn)))) l2
                     (run (shift-ok f Shr x (count (subI (+ nn) (+ kn))) tx (count-t (subI (+ nn) (+ kn))))
                          (shE↑ {Shr} {w} {x} {count (subI (+ nn) (+ kn))} tx ex
                            (cntSub nn kn (NP.<⇒≤ (≤ᵇ-F nn kn c)) (NP.<-≤-trans l2 (bits≤64 w))))))
               (cong just (trans (sym (WS.shrShlM-gt (bits w) xv kn nn l2 (≤ᵇ-F nn kn c)))
                 (trans (cong (λ z → shr (bits w) z nn) op1) op2))))

  shrShlK : ∀ {w w1 x kn nn v} f → x ∶ w → kn < 2 ^ bits w1 →
            ((kn <ᵇ 64) ≡ True × (nn <ᵇ 64) ≡ True) × leI (addI (bitsBound x) (+ kn)) (bitsI (widthOf x)) ≡ True →
            ShK Shr w (Shift Shl x (Const w1 (+ kn))) nn v →
            eval (if leI (+ nn) (+ kn) then shift f Shl x (count (subI (+ kn) (+ nn)))
                                       else shift f Shr x (count (subI (+ nn) (+ kn)))) ≡ just v
  shrShlK {w} {w1} {x} {kn} f tx lk cs (shK y ea op) = shrShlK′ f tx cs (shK↓ {Shl} {w} {w1} {x} {kn} tx lk ea) op

  shrShlK′ : ∀ {w x kn nn y v} f → x ∶ w →
             ((kn <ᵇ 64) ≡ True × (nn <ᵇ 64) ≡ True) × leI (addI (bitsBound x) (+ kn)) (bitsI (widthOf x)) ≡ True →
             ShK Shl w x kn y → shr (bits w) y nn ≡ v →
             eval (if leI (+ nn) (+ kn) then shift f Shl x (count (subI (+ kn) (+ nn)))
                                        else shift f Shr x (count (subI (+ nn) (+ kn)))) ≡ just v
  shrShlK′ f tx ((l1 , l2) , lb) (shK xv ex op1) op2 = shrShlB f tx l1 l2 (bitsBound-ok tx ex) lb ex op1 op2

  shrShlB : ∀ {w x kn nn xv y v} f → x ∶ w → (kn <ᵇ 64) ≡ True → (nn <ᵇ 64) ≡ True → BBz (bitsBound x) xv →
            leI (addI (bitsBound x) (+ kn)) (bitsI (widthOf x)) ≡ True → eval x ≡ just xv →
            shl (bits w) xv kn ≡ y → shr (bits w) y nn ≡ v →
            eval (if leI (+ nn) (+ kn) then shift f Shl x (count (subI (+ kn) (+ nn)))
                                       else shift f Shr x (count (subI (+ nn) (+ kn)))) ≡ just v
  shrShlB {w} {x} {kn} {nn} {xv} {y} {v} f tx l1 l2 (bbz bb q lx) lb ex op1 op2 =
    if-elim (λ z → eval z ≡ just v) (leI (+ nn) (+ kn))
      (λ c → trans (run (shift-ok f Shl x (count (subI (+ kn) (+ nn))) tx (count-t (subI (+ kn) (+ nn))))
                        (shE↑ {Shl} {w} {x} {count (subI (+ kn) (+ nn))} tx ex
                          (cntSub kn nn (≤ᵇ-T nn kn c) (WS.<ᵇ-T kn 64 l1))))
               (cong just (trans (sym (WS.shrShl-le (bits w) xv kn nn bb lx (leBits (bb + kn) tx (subst (λ z → leI (addI z (+ kn)) (bitsI (widthOf x)) ≡ True) q lb)) (≤ᵇ-T nn kn c)))
                 (trans (cong (λ z → shr (bits w) z nn) op1) op2))))
      (λ c → trans (run (shift-ok f Shr x (count (subI (+ nn) (+ kn))) tx (count-t (subI (+ nn) (+ kn))))
                        (shE↑ {Shr} {w} {x} {count (subI (+ nn) (+ kn))} tx ex
                          (cntSub nn kn (NP.<⇒≤ (≤ᵇ-F nn kn c)) (WS.<ᵇ-T nn 64 l2))))
               (cong just (trans (sym (WS.shrShl-gt (bits w) xv kn nn bb lx (leBits (bb + kn) tx (subst (λ z → leI (addI z (+ kn)) (bitsI (widthOf x)) ≡ True) q lb)) (≤ᵇ-F nn kn c)))
                 (trans (cong (λ z → shr (bits w) z nn) op1) op2))))
