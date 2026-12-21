-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it imports Anamorph.IR.Simplify; formal/check.sh refuses
-- what --safe would.)
--
-- What the rules of bin and sel do, as values (plan 0.16, section 2): a
-- rewrite of a node whose operands have the shape the rule asks for keeps
-- every value. Value.Bin puts each behind its rule's guard.
open import Anamorph.IR.Eval using (Machine)

module Anamorph.IR.Simplify.Value.BinSem (M : Machine) where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Bool.Base using (Bool; true; false; not; _∧_) renaming (if_then_else_ to bif_then_else_)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ℤP
import Data.Maybe.Base as DM
open import Data.Maybe.Base using (just; nothing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _^_; _≡ᵇ_; _∸_)
import Data.Nat.Properties as NP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; subst; sym; trans)

open import Haskell.Prim using (True; False)
open import Haskell.Prim.Maybe using (Maybe; Just; Nothing)
import Haskell.Prim.Tuple as HT

open import Anamorph.IR.Expr
open import Anamorph.IR.Typing
open import Anamorph.IR.Eval using (module Meaning)
open import Anamorph.IR.Range using (widthOf-sound; range)
open import Anamorph.IR.Simplify using (kOf; isK; mayBits; ones; multiple)
open import Anamorph.IR.Simplify.Views using (multiple-V; multiple-1; multiple-2; multiple-3)
open import Anamorph.IR.Simplify.Typing using (kOf-t)
open import Anamorph.Prim using (eqI; andI; orI; pow2; ltI)
open import Anamorph.Word using (mod2; add; sub; mul; and; or; xor; andN; orN; xorN; shl; udiv; umod; sdiv; smod)
open import Anamorph.Word.Laws using (mod2-id; mod2-0; add-0; sub-0; mul-1; mul-0; mul-ℕ)
open import Anamorph.Word.Bits using (bitAt; bit-ext; bit-0; andN-bit; bitAt-0)
open import Anamorph.Word.BitLaws
open import Anamorph.Word.Ring
  using (jinj; addAdd; addSub; subAdd; subSub; mulMul; addComm; mulComm; subSelf; addShl; subShl; addMul;
         shl-mul; umod-idiom; smod-idiom)

open Meaning M
open import Anamorph.IR.Simplify.Value.Base M
open import Anamorph.IR.Simplify.Value.Bounds M using (MBz; mbz; Bits⊆; mayBits-ok; onesE)

-- ---------------------------------------------------------------------------
-- Evaluations put together

binV : ∀ o {w a} b {x y} → a ∶ w → eval a ≡ just x → eval b ≡ just y → eval (Bin o a b) ≡ binOp o (bits w) x y
binV o {w} {a} b {x} {y} ta ea eb =
  trans (bind≡ ea _) (trans (bind≡ eb _) (cong (λ u → binOp o (bits u) x y) (widthOf-sound ta)))

-- the value of a constant of the width
cv : ∀ {w n y} → eval (Const w (+ n)) ≡ just y → n < 2 ^ bits w → y ≡ n
cv {w} e lt = jinj (trans (sym e) (constE {w} lt))

evK : ∀ {x w} k → x ∶ w → k < 2 ^ bits w → eval (kOf x (+ k)) ≡ just k
evK {w = w} k tx lk = trans (kOfE (+ k) tx) (cong just (mod2-id (bits w) lk))

kOf0 : ∀ {x w} → x ∶ w → eval (kOf x (+ 0)) ≡ just 0
kOf0 {w = w} tx = trans (kOfE (+ 0) tx) (cong just (mod2-0 (bits w)))

-- (Const w k is kOf x k, for an x of the width)
constKOf : ∀ {x w} k → x ∶ w → Const w k ⊑ kOf x k
constKOf k tx = refines (λ e → trans (kOfE k tx) e)

+inj : ∀ {a b : ℕ} → + a ≡ + b → a ≡ b
+inj refl = refl

-- | What Bin o a b evaluates to, R does.
BinK : BinOp → W → Expr → Expr → Expr → Set
BinK o w a b R = ∀ {v} x y → eval a ≡ just x → eval b ≡ just y → binOp o (bits w) x y ≡ just v → eval R ≡ just v

binK : ∀ {o w a b R v} → BinK o w a b R → BinE o w a b v → eval R ≡ just v
binK k (binE x y ea eb op) = k x y ea eb op

binVal : ∀ o {w a b R} → a ∶ w → BinK o w a b R → Bin o a b ⊑ R
binVal o {w} {a} {b} {R} ta k = refines (λ {v} p → binK {o} {w} {a} {b} {R} {v} k (binE↓ {o} {w} {a} {b} {v} ta p))

binCongL : ∀ o {w a a' b} → a ∶ w → a' ∶ w → a ⊑ a' → Bin o a b ⊑ Bin o a' b
binCongL o {w} {a} {a'} {b} ta ta' k = binVal o ta (λ x y ea eb op → binE↑ {o} {w} {a'} {b} ta' (run k ea) eb op)

binCongR : ∀ o {w a b b'} → a ∶ w → b ⊑ b' → Bin o a b ⊑ Bin o a b'
binCongR o {w} {a} {b} {b'} ta k = binVal o ta (λ x y ea eb op → binE↑ {o} {w} {a} {b'} ta ea (run k eb) op)

binComm : ∀ o {w a b} → a ∶ w → b ∶ w → (∀ x y → binOp o (bits w) x y ≡ binOp o (bits w) y x) → Bin o a b ⊑ Bin o b a
binComm o {w} {a} {b} ta tb law = binVal o ta (λ x y ea eb op → trans (binV o a tb eb ea) (trans (sym (law x y)) op))

-- ---------------------------------------------------------------------------
-- A unit, a zero, an operand twice

RUnit LUnit : BinOp → W → ℕ → Set
RUnit o w n = ∀ x → x < 2 ^ bits w → binOp o (bits w) x n ≡ just x
LUnit o w n = ∀ y → y < 2 ^ bits w → binOp o (bits w) n y ≡ just y

addR0 : ∀ w → RUnit Add w 0
addR0 w x lt = cong just (add-0 (bits w) lt)

subR0 : ∀ w → RUnit Sub w 0
subR0 w x lt = cong just (sub-0 (bits w) lt)

mulR1 : ∀ w → RUnit Mul w 1
mulR1 w x lt = cong just (mul-1 (bits w) lt)

orR0 : ∀ w → RUnit Or w 0
orR0 w x lt = cong just (trans (cong (λ z → mod2 (bits w) (+ z)) (orN-0 x)) (mod2-id (bits w) lt))

xorR0 : ∀ w → RUnit Xor w 0
xorR0 w x lt = cong just (trans (cong (λ z → mod2 (bits w) (+ z)) (xorN-0 x)) (mod2-id (bits w) lt))

addL0 : ∀ w → LUnit Add w 0
addL0 w y lt = cong just (trans (cong (mod2 (bits w)) (ℤP.+-identityˡ (+ y))) (mod2-id (bits w) lt))

mulL1 : ∀ w → LUnit Mul w 1
mulL1 w y lt =
  cong just (trans (mul-ℕ (bits w) 1 y) (trans (cong (λ z → mod2 (bits w) (+ z)) (NP.*-identityˡ y)) (mod2-id (bits w) lt)))

orL0 : ∀ w → LUnit Or w 0
orL0 w y lt = cong just (trans (cong (λ z → mod2 (bits w) (+ z)) (trans (orN-comm 0 y) (orN-0 y))) (mod2-id (bits w) lt))

xorL0 : ∀ w → LUnit Xor w 0
xorL0 w y lt = cong just (trans (cong (λ z → mod2 (bits w) (+ z)) (trans (xorN-comm 0 y) (xorN-0 y))) (mod2-id (bits w) lt))

unitR′ : ∀ {o w a x y n v} → a ∶ w → eval a ≡ just x → y ≡ n → binOp o (bits w) x y ≡ just v → RUnit o w n → eval a ≡ just v
unitR′ {x = x} ta ea refl op law = trans ea (trans (sym (law x (range M ta ea))) op)

unitR : ∀ o {w} n a b → a ∶ w → b ∶ w → isK (+ n) b ≡ True → RUnit o w n → Bin o a b ⊑ a
unitR o {w} n a b ta tb g law =
  binVal o ta (λ x y ea eb op → unitR′ {o} {w} ta ea (jinj (trans (sym eb) (isK-E n tb g))) op law)

unitL′ : ∀ {o w b x y n v} → b ∶ w → eval b ≡ just y → x ≡ n → binOp o (bits w) x y ≡ just v → LUnit o w n → eval b ≡ just v
unitL′ {y = y} tb eb refl op law = trans eb (trans (sym (law y (range M tb eb))) op)

unitL : ∀ o {w} n a b → a ∶ w → b ∶ w → isK (+ n) a ≡ True → LUnit o w n → Bin o a b ⊑ b
unitL o {w} n a b ta tb g law =
  binVal o ta (λ x y ea eb op → unitL′ {o} {w} tb eb (jinj (trans (sym ea) (isK-E n ta g))) op law)

RZero LZero : BinOp → W → ℕ → Set
RZero o w n = ∀ x → binOp o (bits w) x n ≡ just 0
LZero o w n = ∀ y → binOp o (bits w) n y ≡ just 0

mulR0 : ∀ w → RZero Mul w 0
mulR0 w x = cong just (mul-0 (bits w) x)

mulL0 : ∀ w → LZero Mul w 0
mulL0 w y = cong just (trans (mul-ℕ (bits w) 0 y) (mod2-0 (bits w)))

zeroR′ : ∀ {o w a x y n v} → a ∶ w → y ≡ n → binOp o (bits w) x y ≡ just v → RZero o w n → eval (kOf a (+ 0)) ≡ just v
zeroR′ {x = x} ta refl op law = trans (kOf0 ta) (trans (sym (law x)) op)

zeroR : ∀ o {w} n a b → a ∶ w → b ∶ w → isK (+ n) b ≡ True → RZero o w n → Bin o a b ⊑ kOf a (+ 0)
zeroR o {w} n a b ta tb g law =
  binVal o ta (λ x y ea eb op → zeroR′ {o} {w} ta (jinj (trans (sym eb) (isK-E n tb g))) op law)

zeroL′ : ∀ {o w b x y n v} → b ∶ w → x ≡ n → binOp o (bits w) x y ≡ just v → LZero o w n → eval (kOf b (+ 0)) ≡ just v
zeroL′ {y = y} tb refl op law = trans (kOf0 tb) (trans (sym (law y)) op)

zeroL : ∀ o {w} n a b → a ∶ w → b ∶ w → isK (+ n) a ≡ True → LZero o w n → Bin o a b ⊑ kOf b (+ 0)
zeroL o {w} n a b ta tb g law =
  binVal o ta (λ x y ea eb op → zeroL′ {o} {w} tb (jinj (trans (sym ea) (isK-E n ta g))) op law)

Idem SelfZ : BinOp → W → Set
Idem o w = ∀ x → x < 2 ^ bits w → binOp o (bits w) x x ≡ just x
SelfZ o w = ∀ x → binOp o (bits w) x x ≡ just 0

andIdem : ∀ w → Idem And w
andIdem w x lt = cong just (trans (cong (λ z → mod2 (bits w) (+ z)) (andN-idem x)) (mod2-id (bits w) lt))

orIdem : ∀ w → Idem Or w
orIdem w x lt = cong just (trans (cong (λ z → mod2 (bits w) (+ z)) (orN-idem x)) (mod2-id (bits w) lt))

subZ : ∀ w → SelfZ Sub w
subZ w x = cong just (subSelf (bits w) (+ x))

xorZ : ∀ w → SelfZ Xor w
xorZ w x = cong just (trans (cong (λ z → mod2 (bits w) (+ z)) (xorN-self x)) (mod2-0 (bits w)))

self′ : ∀ {o w a x y v} → a ∶ w → eval a ≡ just x → x ≡ y → binOp o (bits w) x y ≡ just v → Idem o w → eval a ≡ just v
self′ {x = x} ta ea refl op law = trans ea (trans (sym (law x (range M ta ea))) op)

selfR : ∀ o {w} a b → a ∶ w → Same a b → Idem o w → Bin o a b ⊑ a
selfR o {w} a b ta s law =
  binVal o ta (λ x y ea eb op → self′ {o} {w} ta ea (jinj (trans (sym ea) (trans (proj₁ s) eb))) op law)

selfZ′ : ∀ {o w a x y v} → a ∶ w → x ≡ y → binOp o (bits w) x y ≡ just v → SelfZ o w → eval (kOf a (+ 0)) ≡ just v
selfZ′ {x = x} ta refl op law = trans (kOf0 ta) (trans (sym (law x)) op)

selfZ : ∀ o {w} a b → a ∶ w → Same a b → SelfZ o w → Bin o a b ⊑ kOf a (+ 0)
selfZ o {w} a b ta s law =
  binVal o ta (λ x y ea eb op → selfZ′ {o} {w} ta (jinj (trans (sym ea) (trans (proj₁ s) eb))) op law)

-- ---------------------------------------------------------------------------
-- Three operands: (o1, (o2, x, y), z) and (o1, x, (o2, y, z))

data Bin3 (o1 o2 : BinOp) (w : W) (x y z : Expr) (v : ℕ) : Set where
  b3 : ∀ xv yv zv → eval x ≡ just xv → eval y ≡ just yv → eval z ≡ just zv →
       (binOp o2 (bits w) xv yv DM.>>= λ u → binOp o1 (bits w) u zv) ≡ just v → Bin3 o1 o2 w x y z v

bin3″ : ∀ {o1 o2 w x y z v u zv} → BinE o2 w x y u → eval z ≡ just zv → binOp o1 (bits w) u zv ≡ just v →
        Bin3 o1 o2 w x y z v
bin3″ {o1} {w = w} {zv = zv} (binE xv yv ex ey op2) ez op1 =
  b3 xv yv zv ex ey ez (trans (bind≡ op2 (λ u → binOp o1 (bits w) u zv)) op1)

bin3′ : ∀ {o1 o2 w x y z v} → x ∶ w → BinE o1 w (Bin o2 x y) z v → Bin3 o1 o2 w x y z v
bin3′ {o1} {o2} {w} {x} {y} tx (binE u zv eu ez op1) = bin3″ {o1} {o2} {w} (binE↓ {o2} {w} {x} {y} {u} tx eu) ez op1

bin3↓ : ∀ o1 o2 {w x y z v} → x ∶ w → y ∶ w → eval (Bin o1 (Bin o2 x y) z) ≡ just v → Bin3 o1 o2 w x y z v
bin3↓ o1 o2 {w} {x} {y} {z} {v} tx ty p = bin3′ {o1} {o2} {w} tx (binE↓ {o1} {w} {Bin o2 x y} {z} {v} (tBin tx ty) p)

data Bin3R (o1 o2 : BinOp) (w : W) (x y z : Expr) (v : ℕ) : Set where
  b3r : ∀ xv yv zv → eval x ≡ just xv → eval y ≡ just yv → eval z ≡ just zv →
        (binOp o2 (bits w) yv zv DM.>>= λ u → binOp o1 (bits w) xv u) ≡ just v → Bin3R o1 o2 w x y z v

bin3R″ : ∀ {o1 o2 w x y z v xv u} → eval x ≡ just xv → BinE o2 w y z u → binOp o1 (bits w) xv u ≡ just v →
         Bin3R o1 o2 w x y z v
bin3R″ {o1} {w = w} {xv = xv} ex (binE yv zv ey ez op2) op1 =
  b3r xv yv zv ex ey ez (trans (bind≡ op2 (λ u → binOp o1 (bits w) xv u)) op1)

bin3R′ : ∀ {o1 o2 w x y z v} → y ∶ w → BinE o1 w x (Bin o2 y z) v → Bin3R o1 o2 w x y z v
bin3R′ {o1} {o2} {w} {x} {y} {z} ty (binE xv u ex eu op1) = bin3R″ {o1} {o2} {w} ex (binE↓ {o2} {w} {y} {z} {u} ty eu) op1

bin3R↓ : ∀ o1 o2 {w x y z v} → x ∶ w → y ∶ w → eval (Bin o1 x (Bin o2 y z)) ≡ just v → Bin3R o1 o2 w x y z v
bin3R↓ o1 o2 {w} {x} {y} {z} {v} tx ty p = bin3R′ {o1} {o2} {w} ty (binE↓ {o1} {w} {x} {Bin o2 y z} {v} tx p)

-- | (o1, (o2, x, Const c), Const k): R has its value.
K3 : BinOp → BinOp → W → Expr → ℕ → ℕ → Expr → Set
K3 o1 o2 w x c k R = ∀ xv → eval x ≡ just xv → eval R ≡ (binOp o2 (bits w) xv c DM.>>= λ u → binOp o1 (bits w) u k)

k3″ : ∀ {o1 o2 w x c k R xv yv zv v} → eval x ≡ just xv → yv ≡ c → zv ≡ k → K3 o1 o2 w x c k R →
      (binOp o2 (bits w) xv yv DM.>>= λ u → binOp o1 (bits w) u zv) ≡ just v → eval R ≡ just v
k3″ {xv = xv} ex refl refl f op = trans (f xv ex) op

k3′ : ∀ {o1 o2 w x c k R v} → c < 2 ^ bits w → k < 2 ^ bits w → K3 o1 o2 w x c k R →
      Bin3 o1 o2 w x (Const w (+ c)) (Const w (+ k)) v → eval R ≡ just v
k3′ {o1} {o2} {w} {x} {c} {k} {R} lc lk f (b3 xv yv zv ex ey ez op) =
  k3″ {o1} {o2} {w} {x} {c} {k} {R} ex (cv {w} ey lc) (cv {w} ez lk) f op

k3 : ∀ o1 o2 {w} x c k R → x ∶ w → c < 2 ^ bits w → k < 2 ^ bits w → K3 o1 o2 w x c k R →
     Bin o1 (Bin o2 x (Const w (+ c))) (Const w (+ k)) ⊑ R
k3 o1 o2 {w} x c k R tx lc lk f =
  refines (λ p → k3′ {o1} {o2} {w} {x} {c} {k} {R} lc lk f (bin3↓ o1 o2 tx (tConst lc) p))

-- | (o1, (o2, x, y), Const k).
KZ : BinOp → BinOp → W → Expr → Expr → ℕ → Expr → Set
KZ o1 o2 w x y k R = ∀ xv yv → eval x ≡ just xv → eval y ≡ just yv →
  eval R ≡ (binOp o2 (bits w) xv yv DM.>>= λ u → binOp o1 (bits w) u k)

kz″ : ∀ {o1 o2 w x y k R xv yv zv v} → eval x ≡ just xv → eval y ≡ just yv → zv ≡ k → KZ o1 o2 w x y k R →
      (binOp o2 (bits w) xv yv DM.>>= λ u → binOp o1 (bits w) u zv) ≡ just v → eval R ≡ just v
kz″ {xv = xv} {yv} ex ey refl f op = trans (f xv yv ex ey) op

kz′ : ∀ {o1 o2 w x y k R v} → k < 2 ^ bits w → KZ o1 o2 w x y k R →
      Bin3 o1 o2 w x y (Const w (+ k)) v → eval R ≡ just v
kz′ {o1} {o2} {w} {x} {y} {k} {R} lk f (b3 xv yv zv ex ey ez op) =
  kz″ {o1} {o2} {w} {x} {y} {k} {R} ex ey (cv {w} ez lk) f op

kz : ∀ o1 o2 {w} x y k R → x ∶ w → y ∶ w → k < 2 ^ bits w → KZ o1 o2 w x y k R →
     Bin o1 (Bin o2 x y) (Const w (+ k)) ⊑ R
kz o1 o2 {w} x y k R tx ty lk f = refines (λ p → kz′ {o1} {o2} {w} {x} {y} {k} {R} lk f (bin3↓ o1 o2 tx ty p))

-- | (o1, (o2, x, Const c), y).
KM : BinOp → BinOp → W → Expr → ℕ → Expr → Expr → Set
KM o1 o2 w x c y R = ∀ xv yv → eval x ≡ just xv → eval y ≡ just yv →
  eval R ≡ (binOp o2 (bits w) xv c DM.>>= λ u → binOp o1 (bits w) u yv)

km″ : ∀ {o1 o2 w x c y R xv cv′ yv v} → eval x ≡ just xv → cv′ ≡ c → eval y ≡ just yv → KM o1 o2 w x c y R →
      (binOp o2 (bits w) xv cv′ DM.>>= λ u → binOp o1 (bits w) u yv) ≡ just v → eval R ≡ just v
km″ {xv = xv} {yv = yv} ex refl ey f op = trans (f xv yv ex ey) op

km′ : ∀ {o1 o2 w x c y R v} → c < 2 ^ bits w → KM o1 o2 w x c y R →
      Bin3 o1 o2 w x (Const w (+ c)) y v → eval R ≡ just v
km′ {o1} {o2} {w} {x} {c} {y} {R} lc f (b3 xv cv′ yv ex ec ey op) =
  km″ {o1} {o2} {w} {x} {c} {y} {R} ex (cv {w} ec lc) ey f op

km : ∀ o1 o2 {w} x c y R → x ∶ w → c < 2 ^ bits w → KM o1 o2 w x c y R →
     Bin o1 (Bin o2 x (Const w (+ c))) y ⊑ R
km o1 o2 {w} x c y R tx lc f = refines (λ p → km′ {o1} {o2} {w} {x} {c} {y} {R} lc f (bin3↓ o1 o2 tx (tConst lc) p))

-- | (o1, x, (o2, y, Const c)).
KR : BinOp → BinOp → W → Expr → Expr → ℕ → Expr → Set
KR o1 o2 w x y c R = ∀ xv yv → eval x ≡ just xv → eval y ≡ just yv →
  eval R ≡ (binOp o2 (bits w) yv c DM.>>= λ u → binOp o1 (bits w) xv u)

kr″ : ∀ {o1 o2 w x y c R xv yv cv′ v} → eval x ≡ just xv → eval y ≡ just yv → cv′ ≡ c → KR o1 o2 w x y c R →
      (binOp o2 (bits w) yv cv′ DM.>>= λ u → binOp o1 (bits w) xv u) ≡ just v → eval R ≡ just v
kr″ {xv = xv} {yv} ex ey refl f op = trans (f xv yv ex ey) op

kr′ : ∀ {o1 o2 w x y c R v} → c < 2 ^ bits w → KR o1 o2 w x y c R →
      Bin3R o1 o2 w x y (Const w (+ c)) v → eval R ≡ just v
kr′ {o1} {o2} {w} {x} {y} {c} {R} lc f (b3r xv yv cv′ ex ey ec op) =
  kr″ {o1} {o2} {w} {x} {y} {c} {R} ex ey (cv {w} ec lc) f op

kr : ∀ o1 o2 {w} x y c R → x ∶ w → y ∶ w → c < 2 ^ bits w → KR o1 o2 w x y c R →
     Bin o1 x (Bin o2 y (Const w (+ c))) ⊑ R
kr o1 o2 {w} x y c R tx ty lc f = refines (λ p → kr′ {o1} {o2} {w} {x} {y} {c} {R} lc f (bin3R↓ o1 o2 tx ty p))

-- ---------------------------------------------------------------------------
-- Constants merged: (o1, (o2, x, Const c), Const k)  is  (o3, x, kOf x m)

Nest : BinOp → BinOp → BinOp → W → ℕ → ℕ → ℤ → Set
Nest o1 o2 o3 w c k m = ∀ x → x < 2 ^ bits w →
  binOp o3 (bits w) x (mod2 (bits w) m) ≡ (binOp o2 (bits w) x c DM.>>= λ u → binOp o1 (bits w) u k)

nestR : ∀ o1 o2 o3 {w} x c k m → x ∶ w → c < 2 ^ bits w → k < 2 ^ bits w → Nest o1 o2 o3 w c k m →
        Bin o1 (Bin o2 x (Const w (+ c))) (Const w (+ k)) ⊑ Bin o3 x (kOf x m)
nestR o1 o2 o3 {w} x c k m tx lc lk law =
  k3 o1 o2 x c k (Bin o3 x (kOf x m)) tx lc lk (λ xv ex → trans (binV o3 (kOf x m) tx ex (kOfE m tx)) (law xv (range M tx ex)))

mulMulN : ∀ w c k → Nest Mul Mul Mul w c k (+ c ℤ.* + k)
mulMulN w c k x _ = cong just (sym (mulMul (bits w) (+ x) (+ c) (+ k)))

addAddN : ∀ w p q → Nest Add Add Add w p q (+ p ℤ.+ + q)
addAddN w p q x _ = cong just (sym (addAdd (bits w) (+ x) (+ p) (+ q)))

addSubN : ∀ w p q → Nest Add Sub Add w p q (+ q ℤ.- + p)
addSubN w p q x _ = cong just (sym (addSub (bits w) (+ x) (+ p) (+ q)))

subAddN : ∀ w p q → Nest Sub Add Add w p q (+ p ℤ.- + q)
subAddN w p q x _ = cong just (sym (subAdd (bits w) (+ x) (+ p) (+ q)))

subSubN : ∀ w p q → Nest Sub Sub Sub w p q (+ p ℤ.+ + q)
subSubN w p q x _ = cong just (sym (subSub (bits w) (+ x) (+ p) (+ q)))

andAndN : ∀ w p q → p < 2 ^ bits w → Nest And And And w p q (+ andN p q)
andAndN w p q lp x lx = cong just (sym
  (trans (cong (λ z → mod2 (bits w) (+ andN z q)) (and-id (bits w) x p lx))
    (trans (cong (λ z → mod2 (bits w) (+ z)) (andN-assoc x p q))
      (cong (λ z → mod2 (bits w) (+ andN x z)) (sym (and-id (bits w) p q lp))))))

orOrN : ∀ w p q → p < 2 ^ bits w → q < 2 ^ bits w → Nest Or Or Or w p q (+ orN p q)
orOrN w p q lp lq x lx = cong just (sym
  (trans (cong (λ z → mod2 (bits w) (+ orN z q)) (or-id (bits w) x p lx lp))
    (trans (cong (λ z → mod2 (bits w) (+ z)) (orN-assoc x p q))
      (cong (λ z → mod2 (bits w) (+ orN x z)) (sym (or-id (bits w) p q lp lq))))))

-- k * (x * c)
mulMulL : ∀ {w} x c k → x ∶ w → c < 2 ^ bits w → k < 2 ^ bits w →
          Bin Mul (Const w (+ k)) (Bin Mul x (Const w (+ c))) ⊑ Bin Mul x (kOf x (+ c ℤ.* + k))
mulMulL {w} x c k tx lc lk =
  ⊑-trans (binComm Mul (tConst lk) (tBin tx (tConst lc)) (λ a b → cong just (mulComm (bits w) (+ a) (+ b))))
          (nestR Mul Mul Mul x c k (+ c ℤ.* + k) tx lc lk (mulMulN w c k))

-- p + y
addConst : ∀ {w} p y → y ∶ w → p < 2 ^ bits w → Bin Add (Const w (+ p)) y ⊑ Bin Add y (kOf y (+ p))
addConst {w} p y ty lp =
  ⊑-trans (binComm Add (tConst lp) ty (λ a b → cong just (addComm (bits w) (+ a) (+ b))))
          (binCongR Add ty (constKOf (+ p) ty))

-- ---------------------------------------------------------------------------
-- Masks

or-v2 : ∀ B a b c → a < 2 ^ B → b < 2 ^ B → c < 2 ^ B → or B (or B a b) c ≡ orN (orN a b) c
or-v2 B a b c la lb lc =
  trans (cong (λ z → mod2 B (+ orN z c)) (or-id B a b la lb)) (or-id B (orN a b) c (orN-< B a b la lb) lc)

or-v2R : ∀ B a b c → a < 2 ^ B → b < 2 ^ B → c < 2 ^ B → or B a (or B b c) ≡ orN a (orN b c)
or-v2R B a b c la lb lc =
  trans (cong (λ z → mod2 B (+ orN a z)) (or-id B b c lb lc)) (or-id B a (orN b c) la (orN-< B b c lb lc))

and-v2 : ∀ B a b c → a < 2 ^ B → and B (and B a b) c ≡ andN (andN a b) c
and-v2 B a b c la = trans (cong (λ z → mod2 B (+ andN z c)) (and-id B a b la)) (and-id B (andN a b) c (andN-<ˡ B a b la))

and-v2R : ∀ B a b c → a < 2 ^ B → b < 2 ^ B → and B a (and B b c) ≡ andN a (andN b c)
and-v2R B a b c la lb = trans (cong (λ z → mod2 B (+ andN a z)) (and-id B b c lb)) (and-id B a (andN b c) la)

-- (x | p) & q  is  (x & q) | (p & q)
andOrK-eq : ∀ B xv p q → xv < 2 ^ B → p < 2 ^ B → or B (and B xv q) (andN p q) ≡ and B (or B xv p) q
andOrK-eq B xv p q lx lp =
  trans (cong (λ z → mod2 B (+ orN z (andN p q))) (and-id B xv q lx))
    (trans (or-id B (andN xv q) (andN p q) (andN-<ˡ B xv q lx) (andN-<ˡ B p q lp))
      (trans (sym (andN-orN xv p q))
        (trans (sym (and-id B (orN xv p) q (orN-< B xv p lx lp)))
          (cong (λ z → mod2 B (+ andN z q)) (sym (or-id B xv p lx lp))))))

andOrK : ∀ {w} x p q → x ∶ w → p < 2 ^ bits w → q < 2 ^ bits w →
         Bin And (Bin Or x (Const w (+ p))) (Const w (+ q)) ⊑ Bin Or (Bin And x (kOf x (+ q))) (kOf x (+ andN p q))
andOrK {w} x p q tx lp lq =
  k3 And Or x p q _ tx lp lq (λ xv ex →
    trans (binV Or (kOf x (+ andN p q)) (tBin {And} tx (kOf-t (+ q) tx)) (binV And (kOf x (+ q)) tx ex (evK q tx lq)) (evK (andN p q) tx (andN-<ˡ (bits w) p q lp)))
          (cong just (andOrK-eq (bits w) xv p q (range M tx ex) lp)))

-- (x | p) | y  is  (x | y) | p, and x | (y | p)
orAssocL : ∀ {w} x p y → x ∶ w → y ∶ w → p < 2 ^ bits w →
           Bin Or (Bin Or x (Const w (+ p))) y ⊑ Bin Or (Bin Or x y) (kOf x (+ p))
orAssocL {w} x p y tx ty lp =
  km Or Or x p y _ tx lp (λ xv yv ex ey →
    trans (binV Or (kOf x (+ p)) (tBin {Or} tx ty) (binV Or y tx ex ey) (evK p tx lp))
      (cong just (trans (or-v2 (bits w) xv yv p (range M tx ex) (range M ty ey) lp)
        (trans (orN-assoc xv yv p) (trans (cong (orN xv) (orN-comm yv p))
          (trans (sym (orN-assoc xv p yv)) (sym (or-v2 (bits w) xv p yv (range M tx ex) lp (range M ty ey)))))))))

orAssocR : ∀ {w} x y p → x ∶ w → y ∶ w → p < 2 ^ bits w →
           Bin Or x (Bin Or y (Const w (+ p))) ⊑ Bin Or (Bin Or x y) (kOf x (+ p))
orAssocR {w} x y p tx ty lp =
  kr Or Or x y p _ tx ty lp (λ xv yv ex ey →
    trans (binV Or (kOf x (+ p)) (tBin {Or} tx ty) (binV Or y tx ex ey) (evK p tx lp))
      (cong just (trans (or-v2 (bits w) xv yv p (range M tx ex) (range M ty ey) lp)
        (trans (orN-assoc xv yv p) (sym (or-v2R (bits w) xv yv p (range M tx ex) (range M ty ey) lp))))))

andAssocL : ∀ {w} x p y → x ∶ w → y ∶ w → p < 2 ^ bits w →
            Bin And (Bin And x (Const w (+ p))) y ⊑ Bin And (Bin And x y) (kOf x (+ p))
andAssocL {w} x p y tx ty lp =
  km And And x p y _ tx lp (λ xv yv ex ey →
    trans (binV And (kOf x (+ p)) (tBin {And} tx ty) (binV And y tx ex ey) (evK p tx lp))
      (cong just (trans (and-v2 (bits w) xv yv p (range M tx ex))
        (trans (andN-assoc xv yv p) (trans (cong (andN xv) (andN-comm yv p))
          (trans (sym (andN-assoc xv p yv)) (sym (and-v2 (bits w) xv p yv (range M tx ex)))))))))

andAssocR : ∀ {w} x y p → x ∶ w → y ∶ w → p < 2 ^ bits w →
            Bin And x (Bin And y (Const w (+ p))) ⊑ Bin And (Bin And x y) (kOf x (+ p))
andAssocR {w} x y p tx ty lp =
  kr And And x y p _ tx ty lp (λ xv yv ex ey →
    trans (binV And (kOf x (+ p)) (tBin {And} tx ty) (binV And y tx ex ey) (evK p tx lp))
      (cong just (trans (and-v2 (bits w) xv yv p (range M tx ex))
        (trans (andN-assoc xv yv p) (sym (and-v2R (bits w) xv yv p (range M tx ex) (range M ty ey)))))))

-- ---------------------------------------------------------------------------
-- Masks, by the bits x can have

andF : ∀ a b c → (a ≡ true → b ≡ true) → (b ∧ c) ≡ false → (a ∧ c) ≡ false
andF false b c _ _ = refl
andF true  b c h e = subst (λ z → (z ∧ c) ≡ false) (h refl) e

andT : ∀ a b c → (a ≡ true → b ≡ true) → (b ∧ c) ≡ b → (a ∧ c) ≡ a
andT false b c _ _ = refl
andT true  b c h e = subst (λ z → (z ∧ c) ≡ z) (h refl) e

sub-and0 : ∀ {x m q} → Bits⊆ x m → andN m q ≡ 0 → andN x q ≡ 0
sub-and0 {x} {m} {q} s h =
  bit-0 (andN x q) (λ i → trans (andN-bit x q i)
    (andF (bitAt x i) (bitAt m i) (bitAt q i) (s i) (trans (sym (andN-bit m q i)) (trans (cong (λ z → bitAt z i) h) (bitAt-0 i)))))

sub-andAll : ∀ {x m q} → Bits⊆ x m → andN m q ≡ m → andN x q ≡ x
sub-andAll {x} {m} {q} s h =
  bit-ext (andN x q) x (λ i → trans (andN-bit x q i)
    (andT (bitAt x i) (bitAt m i) (bitAt q i) (s i) (trans (sym (andN-bit m q i)) (cong (λ z → bitAt z i) h))))

and0′ : ∀ {z xv q} → MBz z xv → eqI (andI z (+ q)) (+ 0) ≡ True → andN xv q ≡ 0
and0′ {q = q} (mbz m refl s) g = sub-and0 s (+inj (eqI-ok (+ andN m q) (+ 0) g))

and0 : ∀ {x w xv q} → x ∶ w → eval x ≡ just xv → eqI (andI (mayBits x) (+ q)) (+ 0) ≡ True → andN xv q ≡ 0
and0 tx ex g = and0′ (mayBits-ok tx ex) g

andAll′ : ∀ {z xv q} → MBz z xv → eqI (andI z (+ q)) z ≡ True → andN xv q ≡ xv
andAll′ {q = q} (mbz m refl s) g = sub-andAll s (+inj (eqI-ok (+ andN m q) (+ m) g))

andAll : ∀ {x w xv q} → x ∶ w → eval x ≡ just xv → eqI (andI (mayBits x) (+ q)) (mayBits x) ≡ True → andN xv q ≡ xv
andAll tx ex g = andAll′ (mayBits-ok tx ex) g

-- (an x & q that is x)
keep′ : ∀ {w x xv y q v} → x ∶ w → eval x ≡ just xv → y ≡ q → binOp And (bits w) xv y ≡ just v → andN xv q ≡ xv →
        eval x ≡ just v
keep′ {w} {xv = xv} tx ex refl refl h =
  trans ex (cong just (sym (trans (cong (λ z → mod2 (bits w) (+ z)) h) (mod2-id (bits w) (range M tx ex)))))

-- (an x & q that is 0)
none′ : ∀ {w x xv y q v} → x ∶ w → y ≡ q → binOp And (bits w) xv y ≡ just v → andN xv q ≡ 0 → eval (kOf x (+ 0)) ≡ just v
none′ {w} tx refl refl h = trans (kOf0 tx) (cong just (sym (trans (cong (λ z → mod2 (bits w) (+ z)) h) (mod2-0 (bits w)))))

mask1 : ∀ {w} x q → x ∶ w → q < 2 ^ bits w → eqI (andI (mayBits x) (+ q)) (mayBits x) ≡ True → Bin And x (Const w (+ q)) ⊑ x
mask1 {w} x q tx lq g = binVal And tx (λ xv y ex ey op → keep′ {w} tx ex (cv {w} ey lq) op (andAll tx ex g))

mask0 : ∀ {w} x q → x ∶ w → q < 2 ^ bits w → eqI (andI (mayBits x) (+ q)) (+ 0) ≡ True →
        Bin And x (Const w (+ q)) ⊑ kOf x (+ 0)
mask0 {w} x q tx lq g = binVal And tx (λ xv y ex ey op → none′ {w} {xv = xv} tx (cv {w} ey lq) op (and0 tx ex g))

allOnes : ∀ {w} x q → x ∶ w → q < 2 ^ bits w → eqI (+ q) (ones x) ≡ True → Bin And x (Const w (+ q)) ⊑ x
allOnes {w} x q tx lq g =
  binVal And tx (λ xv y ex ey op → keep′ {w} tx ex (cv {w} ey lq) op
    (trans (cong (andN xv) (+inj (trans (eqI-ok (+ q) (ones x) g) (onesE {x} (widthOf-sound tx)))))
           (andN-ones (bits w) xv (range M tx ex))))

-- (x | y) & q, where x & q is 0, or y & q
andOr1-eq : ∀ B xv yv q → xv < 2 ^ B → yv < 2 ^ B → andN xv q ≡ 0 → and B yv q ≡ and B (or B xv yv) q
andOr1-eq B xv yv q lx ly h = sym
  (trans (cong (λ z → mod2 B (+ andN z q)) (or-id B xv yv lx ly))
    (cong (λ z → mod2 B (+ z)) (trans (andN-orN xv yv q)
      (trans (cong (λ z → orN z (andN yv q)) h) (trans (orN-comm 0 (andN yv q)) (orN-0 (andN yv q)))))))

andOr2-eq : ∀ B xv yv q → xv < 2 ^ B → yv < 2 ^ B → andN yv q ≡ 0 → and B xv q ≡ and B (or B xv yv) q
andOr2-eq B xv yv q lx ly h = sym
  (trans (cong (λ z → mod2 B (+ andN z q)) (or-id B xv yv lx ly))
    (cong (λ z → mod2 B (+ z)) (trans (andN-orN xv yv q) (trans (cong (orN (andN xv q)) h) (orN-0 (andN xv q))))))

andOr1 : ∀ {w} x y q → x ∶ w → y ∶ w → q < 2 ^ bits w → eqI (andI (mayBits x) (+ q)) (+ 0) ≡ True →
         Bin And (Bin Or x y) (Const w (+ q)) ⊑ Bin And y (kOf y (+ q))
andOr1 {w} x y q tx ty lq g =
  kz And Or x y q _ tx ty lq (λ xv yv ex ey →
    trans (binV And (kOf y (+ q)) ty ey (evK q ty lq))
      (cong just (andOr1-eq (bits w) xv yv q (range M tx ex) (range M ty ey) (and0 tx ex g))))

andOr2 : ∀ {w} x y q → x ∶ w → y ∶ w → q < 2 ^ bits w → eqI (andI (mayBits y) (+ q)) (+ 0) ≡ True →
         Bin And (Bin Or x y) (Const w (+ q)) ⊑ Bin And x (kOf x (+ q))
andOr2 {w} x y q tx ty lq g =
  kz And Or x y q _ tx ty lq (λ xv yv ex ey →
    trans (binV And (kOf x (+ q)) tx ex (evK q tx lq))
      (cong just (andOr2-eq (bits w) xv yv q (range M tx ex) (range M ty ey) (and0 ty ey g))))

-- (x & p) | (x & q)  is  x & (p | q)
orAnds-eq : ∀ B xv p q → xv < 2 ^ B → and B xv (orN p q) ≡ or B (and B xv p) (and B xv q)
orAnds-eq B xv p q lx =
  trans (and-id B xv (orN p q) lx)
    (trans (sym (orN-andN xv p q))
      (trans (sym (or-id B (andN xv p) (andN xv q) (andN-<ˡ B xv p lx) (andN-<ˡ B xv q lx)))
        (cong₂ (λ s t → mod2 B (+ orN s t)) (sym (and-id B xv p lx)) (sym (and-id B xv q lx)))))

orAnds3 : ∀ {w x p q xv x'v pv qv u1 u2 v} → x ∶ w → p < 2 ^ bits w → q < 2 ^ bits w → eval x ≡ just xv →
          xv ≡ x'v → pv ≡ p → qv ≡ q → binOp And (bits w) xv pv ≡ just u1 → binOp And (bits w) x'v qv ≡ just u2 →
          binOp Or (bits w) u1 u2 ≡ just v → eval (Bin And x (kOf x (+ orN p q))) ≡ just v
orAnds3 {w} {x} {p} {q} {xv} tx lp lq ex refl refl refl refl refl refl =
  trans (binV And (kOf x (+ orN p q)) tx ex (evK (orN p q) tx (orN-< (bits w) p q lp lq)))
        (cong just (orAnds-eq (bits w) xv p q (range M tx ex)))

orAnds2 : ∀ {w x x' p q u1 u2 v} → x ∶ w → p < 2 ^ bits w → q < 2 ^ bits w → eval x ≡ eval x' →
          binOp Or (bits w) u1 u2 ≡ just v → BinE And w x (Const w (+ p)) u1 → BinE And w x' (Const w (+ q)) u2 →
          eval (Bin And x (kOf x (+ orN p q))) ≡ just v
orAnds2 {w} tx lp lq sx op (binE xv pv ex ep op1) (binE x'v qv ex' eq op2) =
  orAnds3 {w} tx lp lq ex (jinj (trans (sym ex) (trans sx ex'))) (cv {w} ep lp) (cv {w} eq lq) op1 op2 op

orAnds1 : ∀ {w x x' p q v} → x ∶ w → x' ∶ w → p < 2 ^ bits w → q < 2 ^ bits w → eval x ≡ eval x' →
          BinE Or w (Bin And x (Const w (+ p))) (Bin And x' (Const w (+ q))) v → eval (Bin And x (kOf x (+ orN p q))) ≡ just v
orAnds1 {w} {x} {x'} {p} {q} tx tx' lp lq sx (binE u1 u2 e1 e2 op) =
  orAnds2 {w} {x} {x'} tx lp lq sx op (binE↓ {And} {w} {x} {Const w (+ p)} {u1} tx e1) (binE↓ {And} {w} {x'} {Const w (+ q)} {u2} tx' e2)

orAnds : ∀ {w} x x' p q → x ∶ w → x' ∶ w → p < 2 ^ bits w → q < 2 ^ bits w → eval x ≡ eval x' →
         Bin Or (Bin And x (Const w (+ p))) (Bin And x' (Const w (+ q))) ⊑ Bin And x (kOf x (+ orN p q))
orAnds {w} x x' p q tx tx' lp lq sx =
  refines (λ {v} e → orAnds1 {w} {x} {x'} tx tx' lp lq sx
    (binE↓ {Or} {w} {Bin And x (Const w (+ p))} {Bin And x' (Const w (+ q))} {v} (tBin {And} tx (tConst lp)) e))

-- ---------------------------------------------------------------------------
-- x - (x / k) * k  is  x % k

Idiom : BinOp → BinOp → W → ℕ → Set
Idiom D Mo w k = ∀ xv q → xv < 2 ^ bits w → binOp D (bits w) xv k ≡ just q →
                 binOp Mo (bits w) xv k ≡ just (sub (bits w) xv (mul (bits w) k q))

uIdiom : ∀ w k → Idiom UDiv UMod w k
uIdiom w k xv q lt e = umod-idiom (bits w) xv k lt e

sIdiom : ∀ w k → Idiom SDiv SMod w k
sIdiom w k xv q _ e = smod-idiom (bits w) xv k e

-- (k * q, and q * k)
modF : ∀ {D Mo w x xv x'v kv k'v k mv dv v} → x ∶ w → k < 2 ^ bits w → eval x ≡ just xv → xv ≡ x'v → kv ≡ k → k'v ≡ k →
       binOp Sub (bits w) xv mv ≡ just v → mul (bits w) kv dv ≡ mv → binOp D (bits w) x'v k'v ≡ just dv → Idiom D Mo w k →
       eval (Bin Mo x (kOf x (+ k))) ≡ just v
modF {Mo = Mo} {w} {x} {xv} {k = k} {dv = dv} tx lk ex refl refl refl refl refl op3 law =
  trans (binV Mo (kOf x (+ k)) tx ex (evK k tx lk)) (law xv dv (range M tx ex) op3)

modFR : ∀ {D Mo w x xv x'v kv k'v k mv dv v} → x ∶ w → k < 2 ^ bits w → eval x ≡ just xv → xv ≡ x'v → kv ≡ k → k'v ≡ k →
        binOp Sub (bits w) xv mv ≡ just v → mul (bits w) dv kv ≡ mv → binOp D (bits w) x'v k'v ≡ just dv → Idiom D Mo w k →
        eval (Bin Mo x (kOf x (+ k))) ≡ just v
modFR {Mo = Mo} {w} {x} {xv} {k = k} {dv = dv} tx lk ex refl refl refl refl refl op3 law =
  trans (binV Mo (kOf x (+ k)) tx ex (evK k tx lk))
    (trans (law xv dv (range M tx ex) op3) (cong (λ z → just (sub (bits w) xv z)) (mulComm (bits w) (+ k) (+ dv))))

-- (the evaluations, taken apart)
modL3 : ∀ {D Mo w x x' xv kv k k' mv dv v} → x ∶ w → k < 2 ^ bits w → k' < 2 ^ bits w → eval x ≡ eval x' → k' ≡ k →
        eval x ≡ just xv → binOp Sub (bits w) xv mv ≡ just v → kv ≡ k → mul (bits w) kv dv ≡ mv →
        BinE D w x' (Const w (+ k')) dv → Idiom D Mo w k → eval (Bin Mo x (kOf x (+ k))) ≡ just v
modL3 {D} {Mo} {w} tx lk lk' sx kk ex op kv op2 (binE x'v k'v ex' ek' op3) law =
  modF {D} {Mo} {w} tx lk ex (jinj (trans (sym ex) (trans sx ex'))) kv (trans (cv {w} ek' lk') kk) op op2 op3 law

just-mul : ∀ {B a b m} → binOp Mul B a b ≡ just m → mul B a b ≡ m
just-mul refl = refl

modL2 : ∀ {D Mo w x x' xv k k' mv v} → x ∶ w → x' ∶ w → k < 2 ^ bits w → k' < 2 ^ bits w → eval x ≡ eval x' → k' ≡ k →
        eval x ≡ just xv → binOp Sub (bits w) xv mv ≡ just v →
        BinE Mul w (Const w (+ k)) (Bin D x' (Const w (+ k'))) mv → Idiom D Mo w k → eval (Bin Mo x (kOf x (+ k))) ≡ just v
modL2 {D} {Mo} {w} {x} {x'} {k = k} {k'} tx tx' lk lk' sx kk ex op (binE kv dv ek ed op2) law =
  modL3 {D} {Mo} {w} {x} {x'} tx lk lk' sx kk ex op (cv {w} ek lk) (just-mul {bits w} {kv} {dv} op2) (binE↓ {D} {w} {x'} {Const w (+ k')} {dv} tx' ed) law

modL1 : ∀ {D Mo w x x' k k' v} → x ∶ w → x' ∶ w → k < 2 ^ bits w → k' < 2 ^ bits w → eval x ≡ eval x' → k' ≡ k →
        BinE Sub w x (Bin Mul (Const w (+ k)) (Bin D x' (Const w (+ k')))) v → Idiom D Mo w k →
        eval (Bin Mo x (kOf x (+ k))) ≡ just v
modL1 {D} {Mo} {w} {x} {x'} {k} {k'} tx tx' lk lk' sx kk (binE xv mv ex em op) law =
  modL2 {D} {Mo} {w} {x} {x'} tx tx' lk lk' sx kk ex op
    (binE↓ {Mul} {w} {Const w (+ k)} {Bin D x' (Const w (+ k'))} {mv} (tConst lk) em) law

modL : ∀ D Mo {w} x x' k k' → x ∶ w → x' ∶ w → k < 2 ^ bits w → k' < 2 ^ bits w → eval x ≡ eval x' → k' ≡ k →
       Idiom D Mo w k → Bin Sub x (Bin Mul (Const w (+ k)) (Bin D x' (Const w (+ k')))) ⊑ Bin Mo x (kOf x (+ k))
modL D Mo {w} x x' k k' tx tx' lk lk' sx kk law =
  refines (λ {v} p → modL1 {D} {Mo} {w} {x} {x'} tx tx' lk lk' sx kk
    (binE↓ {Sub} {w} {x} {Bin Mul (Const w (+ k)) (Bin D x' (Const w (+ k')))} {v} tx p) law)

modR3 : ∀ {D Mo w x x' xv kv k k' mv dv v} → x ∶ w → k < 2 ^ bits w → k' < 2 ^ bits w → eval x ≡ eval x' → k' ≡ k →
        eval x ≡ just xv → binOp Sub (bits w) xv mv ≡ just v → kv ≡ k → mul (bits w) dv kv ≡ mv →
        BinE D w x' (Const w (+ k')) dv → Idiom D Mo w k → eval (Bin Mo x (kOf x (+ k))) ≡ just v
modR3 {D} {Mo} {w} tx lk lk' sx kk ex op kv op2 (binE x'v k'v ex' ek' op3) law =
  modFR {D} {Mo} {w} tx lk ex (jinj (trans (sym ex) (trans sx ex'))) kv (trans (cv {w} ek' lk') kk) op op2 op3 law

modR2 : ∀ {D Mo w x x' xv k k' mv v} → x ∶ w → x' ∶ w → k < 2 ^ bits w → k' < 2 ^ bits w → eval x ≡ eval x' → k' ≡ k →
        eval x ≡ just xv → binOp Sub (bits w) xv mv ≡ just v →
        BinE Mul w (Bin D x' (Const w (+ k'))) (Const w (+ k)) mv → Idiom D Mo w k → eval (Bin Mo x (kOf x (+ k))) ≡ just v
modR2 {D} {Mo} {w} {x} {x'} {k = k} {k'} tx tx' lk lk' sx kk ex op (binE dv kv ed ek op2) law =
  modR3 {D} {Mo} {w} {x} {x'} tx lk lk' sx kk ex op (cv {w} ek lk) (just-mul {bits w} {dv} {kv} op2) (binE↓ {D} {w} {x'} {Const w (+ k')} {dv} tx' ed) law

modR1 : ∀ {D Mo w x x' k k' v} → x ∶ w → x' ∶ w → k < 2 ^ bits w → k' < 2 ^ bits w → eval x ≡ eval x' → k' ≡ k →
        BinE Sub w x (Bin Mul (Bin D x' (Const w (+ k'))) (Const w (+ k))) v → Idiom D Mo w k →
        eval (Bin Mo x (kOf x (+ k))) ≡ just v
modR1 {D} {Mo} {w} {x} {x'} {k} {k'} tx tx' lk lk' sx kk (binE xv mv ex em op) law =
  modR2 {D} {Mo} {w} {x} {x'} tx tx' lk lk' sx kk ex op
    (binE↓ {Mul} {w} {Bin D x' (Const w (+ k'))} {Const w (+ k)} {mv} (tBin {D} tx' (tConst lk')) em) law

modR : ∀ D Mo {w} x x' k k' → x ∶ w → x' ∶ w → k < 2 ^ bits w → k' < 2 ^ bits w → eval x ≡ eval x' → k' ≡ k →
       Idiom D Mo w k → Bin Sub x (Bin Mul (Bin D x' (Const w (+ k'))) (Const w (+ k))) ⊑ Bin Mo x (kOf x (+ k))
modR D Mo {w} x x' k k' tx tx' lk lk' sx kk law =
  refines (λ {v} p → modR1 {D} {Mo} {w} {x} {x'} tx tx' lk lk' sx kk
    (binE↓ {Sub} {w} {x} {Bin Mul (Bin D x' (Const w (+ k'))) (Const w (+ k))} {v} tx p) law)

-- ---------------------------------------------------------------------------
-- Shifts that are products

shl-eq : ∀ B xv kn → shl B xv kn ≡ mod2 B (+ xv ℤ.* + 2 ^ kn)
shl-eq B xv kn = trans (shl-mul B xv kn) (cong (mod2 B) (ℤP.pos-* xv (2 ^ kn)))

addShl-eq : ∀ B xv kn → mod2 B (+ xv ℤ.* + mod2 B (+ 2 ^ kn ℤ.+ + 1)) ≡ add B xv (shl B xv kn)
addShl-eq B xv kn = sym (trans (cong (λ z → mod2 B (+ xv ℤ.+ + z)) (shl-eq B xv kn)) (addShl B (+ xv) (+ 2 ^ kn)))

subShl-eq : ∀ B xv kn → mod2 B (+ xv ℤ.* + mod2 B (+ 2 ^ kn ℤ.- + 1)) ≡ sub B (shl B xv kn) xv
subShl-eq B xv kn = sym (trans (cong (λ z → mod2 B (+ z ℤ.- + xv)) (shl-eq B xv kn)) (subShl B (+ xv) (+ 2 ^ kn)))

as2 : ∀ {w x xv x'v kv kn sv v} → x ∶ w → eval x ≡ just xv → xv ≡ x'v → kv ≡ kn → shl (bits w) x'v kv ≡ sv →
      binOp Add (bits w) xv sv ≡ just v → eval (Bin Mul x (kOf x (pow2 (+ kn) ℤ.+ + 1))) ≡ just v
as2 {w} {x} {xv} {kn = kn} tx ex refl refl refl refl =
  trans (binV Mul (kOf x (pow2 (+ kn) ℤ.+ + 1)) tx ex (kOfE (pow2 (+ kn) ℤ.+ + 1) tx)) (cong just (addShl-eq (bits w) xv kn))

as1 : ∀ {w u x x' kn xv sv v} → x ∶ w → eval x ≡ eval x' → kn < 2 ^ bits u → eval x ≡ just xv →
      binOp Add (bits w) xv sv ≡ just v → ShE Shl w x' (Const u (+ kn)) sv →
      eval (Bin Mul x (kOf x (pow2 (+ kn) ℤ.+ + 1))) ≡ just v
as1 {w} {u} tx sx lk ex op (shE x'v kv ex' ek sh) = as2 {w} tx ex (jinj (trans (sym ex) (trans sx ex'))) (cv {u} ek lk) sh op

addShl-ok : ∀ {w u} x x' kn → x ∶ w → x' ∶ w → kn < 2 ^ bits u → eval x ≡ eval x' →
            Bin Add x (Shift Shl x' (Const u (+ kn))) ⊑ Bin Mul x (kOf x (pow2 (+ kn) ℤ.+ + 1))
addShl-ok {w} {u} x x' kn tx tx' lk sx =
  binVal Add tx (λ xv sv ex es op → as1 {w} {u} {x} {x'} tx sx lk ex op (shE↓ {Shl} {w} {x'} {Const u (+ kn)} tx' es))

ss2 : ∀ {w x xv x'v kv kn sv v} → x ∶ w → eval x ≡ just xv → xv ≡ x'v → kv ≡ kn → shl (bits w) xv kv ≡ sv →
      binOp Sub (bits w) sv x'v ≡ just v → eval (Bin Mul x (kOf x (pow2 (+ kn) ℤ.- + 1))) ≡ just v
ss2 {w} {x} {xv} {kn = kn} tx ex refl refl refl refl =
  trans (binV Mul (kOf x (pow2 (+ kn) ℤ.- + 1)) tx ex (kOfE (pow2 (+ kn) ℤ.- + 1) tx)) (cong just (subShl-eq (bits w) xv kn))

ss1 : ∀ {w u x x' kn x'v sv v} → x ∶ w → eval x ≡ eval x' → kn < 2 ^ bits u → eval x' ≡ just x'v →
      binOp Sub (bits w) sv x'v ≡ just v → ShE Shl w x (Const u (+ kn)) sv →
      eval (Bin Mul x (kOf x (pow2 (+ kn) ℤ.- + 1))) ≡ just v
ss1 {w} {u} tx sx lk ex' op (shE xv kv ex ek sh) = ss2 {w} tx ex (jinj (trans (sym ex) (trans sx ex'))) (cv {u} ek lk) sh op

subShl-ok : ∀ {w u} x kn x' → x ∶ w → kn < 2 ^ bits u → eval x ≡ eval x' →
            Bin Sub (Shift Shl x (Const u (+ kn))) x' ⊑ Bin Mul x (kOf x (pow2 (+ kn) ℤ.- + 1))
subShl-ok {w} {u} x kn x' tx lk sx =
  binVal Sub (tShift {Shl} tx (tConst {u} lk)) (λ sv x'v es ex' op → ss1 {w} {u} {x} {x'} tx sx lk ex' op (shE↓ {Shl} {w} {x} {Const u (+ kn)} tx es))

-- | multiple a: a is x * c.
data Mult (w : W) (a : Expr) : Maybe (Expr HT.× ℤ) → Set where
  mJ : ∀ {x c} → x ∶ w → (∀ {v} → eval a ≡ just v → Bind (eval x) (λ xv → v ≡ mod2 (bits w) (+ xv ℤ.* c))) →
       Mult w a (Just (x HT., c))
  mN : Mult w a Nothing

mul1′ : ∀ {w xv y c v} → y ≡ c → binOp Mul (bits w) xv y ≡ just v → v ≡ mod2 (bits w) (+ xv ℤ.* + c)
mul1′ refl refl = refl

mul1 : ∀ {w x c v} → c < 2 ^ bits w → BinE Mul w x (Const w (+ c)) v → Bind (eval x) (λ xv → v ≡ mod2 (bits w) (+ xv ℤ.* + c))
mul1 {w} {x} {c} lc (binE xv y ex ey op) = got xv ex (mul1′ {w} {xv} {y} {c} (cv {w} ey lc) op)

shl1′ : ∀ {w xv k kn v} → k ≡ kn → shl (bits w) xv k ≡ v → v ≡ mod2 (bits w) (+ xv ℤ.* + 2 ^ kn)
shl1′ {w} {xv} {kn = kn} refl refl = shl-eq (bits w) xv kn

shl1 : ∀ {w u x kn v} → kn < 2 ^ bits u → ShE Shl w x (Const u (+ kn)) v →
       Bind (eval x) (λ xv → v ≡ mod2 (bits w) (+ xv ℤ.* pow2 (+ kn)))
shl1 {w} {u} {x} {kn} lk (shE xv k ex ek sh) = got xv ex (shl1′ {w} {xv} {k} {kn} (cv {u} ek lk) sh)

multiple-ok : ∀ {w e} → multiple-V e → e ∶ w → Mult w e (multiple e)
multiple-ok (multiple-1 x _ _) (tBin {w = w} tx (tConst {n = c} lc)) =
  mJ tx (λ {v} p → mul1 {w} lc (binE↓ {Mul} {w} {x} {Const w (+ c)} {v} tx p))
multiple-ok (multiple-2 x w2 _) (tShift {w = w} tx (tConst {n = kn} lk)) =
  if-elim (Mult w (Shift Shl x (Const w2 (+ kn)))) (ltI (+ kn) (+ 16))
    (λ _ → mJ tx (λ {v} p → shl1 {w} {w2} lk (shE↓ {Shl} {w} {x} {Const w2 (+ kn)} {v} tx p)))
    (λ _ → mN)
multiple-ok {w} (multiple-3 e eq) _ = subst (Mult w e) (sym eq) mN

-- x * c + x * c'
am2 : ∀ {w x c c' xv x'v va vb v} → x ∶ w → eval x ≡ just xv → xv ≡ x'v → va ≡ mod2 (bits w) (+ xv ℤ.* c) →
      vb ≡ mod2 (bits w) (+ x'v ℤ.* c') → binOp Add (bits w) va vb ≡ just v → eval (Bin Mul x (kOf x (c ℤ.+ c'))) ≡ just v
am2 {w} {x} {c} {c'} {xv} tx ex refl refl refl refl =
  trans (binV Mul (kOf x (c ℤ.+ c')) tx ex (kOfE (c ℤ.+ c') tx)) (cong just (sym (addMul (bits w) (+ xv) c c')))

am1 : ∀ {w x x' c c' va vb v} → x ∶ w → eval x ≡ eval x' → Bind (eval x) (λ xv → va ≡ mod2 (bits w) (+ xv ℤ.* c)) →
      Bind (eval x') (λ xv → vb ≡ mod2 (bits w) (+ xv ℤ.* c')) → binOp Add (bits w) va vb ≡ just v →
      eval (Bin Mul x (kOf x (c ℤ.+ c'))) ≡ just v
am1 {w} tx sx (got xv ex ha) (got x'v ex' hb) op = am2 {w} tx ex (jinj (trans (sym ex) (trans sx ex'))) ha hb op

addMul-ok : ∀ {w} a b x x' c c' → a ∶ w → x ∶ w → eval x ≡ eval x' →
            (∀ {v} → eval a ≡ just v → Bind (eval x) (λ xv → v ≡ mod2 (bits w) (+ xv ℤ.* c))) →
            (∀ {v} → eval b ≡ just v → Bind (eval x') (λ xv → v ≡ mod2 (bits w) (+ xv ℤ.* c'))) →
            Bin Add a b ⊑ Bin Mul x (kOf x (c ℤ.+ c'))
addMul-ok {w} a b x x' c c' ta tx sx ka kb = binVal Add ta (λ va vb ea eb op → am1 {w} {x} {x'} tx sx (ka ea) (kb eb) op)

-- ---------------------------------------------------------------------------
-- Choices

data SelV (c a b : Expr) (v : ℕ) : Set where
  selv : ∀ n → eval c ≡ just n → (bif nonzero n then eval a else eval b) ≡ just v → SelV c a b v

sel↓′ : ∀ {c a b v} → Bind (eval c) (λ n → (bif nonzero n then eval a else eval b) ≡ just v) → SelV c a b v
sel↓′ (got n ec r) = selv n ec r

sel↓ : ∀ c a b {v} → eval (Sel c a b) ≡ just v → SelV c a b v
sel↓ c a b p = sel↓′ (bind↓ (eval c) _ p)

selE : ∀ c a b {n} → eval c ≡ just n → eval (Sel c a b) ≡ (bif nonzero n then eval a else eval b)
selE c a b ec = bind≡ ec _

SelK : Expr → Expr → Expr → Expr → Set
SelK c a b R = ∀ {v} n → eval c ≡ just n → (bif nonzero n then eval a else eval b) ≡ just v → eval R ≡ just v

selK : ∀ {c a b R v} → SelK c a b R → SelV c a b v → eval R ≡ just v
selK k (selv n ec r) = k n ec r

selVal : ∀ c a b {R} → SelK c a b R → Sel c a b ⊑ R
selVal c a b {R} k = refines (λ {v} p → selK {c} {a} {b} {R} {v} k (sel↓ c a b p))

selC0 : ∀ {n kn} {ma mb : DM.Maybe ℕ} {v} → n ≡ kn → (kn ≡ᵇ 0) ≡ true → (bif nonzero n then ma else mb) ≡ just v → mb ≡ just v
selC0 {ma = ma} {mb} {v} refl g r = subst (λ t → (bif not t then ma else mb) ≡ just v) g r

selC1 : ∀ {n kn} {ma mb : DM.Maybe ℕ} {v} → n ≡ kn → (kn ≡ᵇ 0) ≡ false → (bif nonzero n then ma else mb) ≡ just v → ma ≡ just v
selC1 {ma = ma} {mb} {v} refl g r = subst (λ t → (bif not t then ma else mb) ≡ just v) g r

selK0 : ∀ w2 kn a b → kn < 2 ^ bits w2 → (kn ≡ᵇ 0) ≡ true → Sel (Const w2 (+ kn)) a b ⊑ b
selK0 w2 kn a b lk g = selVal (Const w2 (+ kn)) a b (λ n ec r → selC0 (cv {w2} ec lk) g r)

selK1 : ∀ w2 kn a b → kn < 2 ^ bits w2 → (kn ≡ᵇ 0) ≡ false → Sel (Const w2 (+ kn)) a b ⊑ a
selK1 w2 kn a b lk g = selVal (Const w2 (+ kn)) a b (λ n ec r → selC1 (cv {w2} ec lk) g r)

ifSame : ∀ t {ma mb : DM.Maybe ℕ} {v} → ma ≡ mb → (bif t then ma else mb) ≡ just v → ma ≡ just v
ifSame true  s r = r
ifSame false s r = trans s r

selSame : ∀ c a b → eval a ≡ eval b → Sel c a b ⊑ a
selSame c a b s = selVal c a b (λ n ec r → ifSame (nonzero n) s r)

sel10 : ∀ c a b → c ∶ W1 → eval a ≡ just 1 → eval b ≡ just 0 → Sel c a b ⊑ c
sel10 c a b tc ea eb =
  selVal c a b (λ {v} n ec r →
    bit-cases (λ z → eval c ≡ just z → (bif nonzero z then eval a else eval b) ≡ just v → eval c ≡ just v) (range M tc ec)
      (λ e0 r0 → trans e0 (trans (sym eb) r0)) (λ e1 r1 → trans e1 (trans (sym ea) r1)) ec r)

sel01 : ∀ c a b → c ∶ W1 → eval a ≡ just 0 → eval b ≡ just 1 → Sel c a b ⊑ Not c
sel01 c a b tc ea eb =
  selVal c a b (λ {v} n ec r →
    bit-cases (λ z → eval c ≡ just z → (bif nonzero z then eval a else eval b) ≡ just v → eval (Not c) ≡ just v) (range M tc ec)
      (λ e0 r0 → trans (map≡ e0 _) (trans (sym eb) r0)) (λ e1 r1 → trans (map≡ e1 _) (trans (sym ea) r1)) ec r)

-- (o, Sel c p q, x)  is  Sel c (o, x, p) (o, x, q)
sd2 : ∀ o {w} t {x p q xv u v} → x ∶ w → (bif t then eval p else eval q) ≡ just u → eval x ≡ just xv →
      binOp o (bits w) xv u ≡ just v → (bif t then eval (Bin o x p) else eval (Bin o x q)) ≡ just v
sd2 o {w} true  {x} {p} {q} tx r ex op = binE↑ {o} {w} {x} {p} tx ex r op
sd2 o {w} false {x} {p} {q} tx r ex op = binE↑ {o} {w} {x} {q} tx ex r op

sd1 : ∀ o {w c p q x xv u v} → x ∶ w → SelV c p q u → eval x ≡ just xv → binOp o (bits w) xv u ≡ just v →
      eval (Sel c (Bin o x p) (Bin o x q)) ≡ just v
sd1 o {w} {c} {p} {q} {x} tx (selv n ec r) ex op =
  trans (selE c (Bin o x p) (Bin o x q) ec) (sd2 o {w} (nonzero n) {x} {p} {q} tx r ex op)

selDistL : ∀ o {w} c p q x → c ∶ W1 → p ∶ w → q ∶ w → x ∶ w →
           (∀ u y → binOp o (bits w) u y ≡ binOp o (bits w) y u) →
           Bin o (Sel c p q) x ⊑ Sel c (Bin o x p) (Bin o x q)
selDistL o {w} c p q x tc tp tq tx comm =
  binVal o (tSel tc tp tq) (λ u xv eu ex op → sd1 o {w} {c} {p} {q} {x} tx (sel↓ c p q eu) ex (trans (comm xv u) op))

selDistR : ∀ o {w} c p q x → x ∶ w → Bin o x (Sel c p q) ⊑ Sel c (Bin o x p) (Bin o x q)
selDistR o {w} c p q x tx = binVal o tx (λ xv u ex eu op → sd1 o {w} {c} {p} {q} {x} tx (sel↓ c p q eu) ex op)

andCommL : ∀ w u y → binOp And (bits w) u y ≡ binOp And (bits w) y u
andCommL w u y = cong (λ z → just (mod2 (bits w) (+ z))) (andN-comm u y)

-- (Sel c x 0) | (Sel c 0 y)  is  Sel c x y
os2 : ∀ {w} t x z z' y {u1 u2 v} → x ∶ w → y ∶ w → eval z ≡ just 0 → eval z' ≡ just 0 →
      (bif t then eval x else eval z) ≡ just u1 → (bif t then eval z' else eval y) ≡ just u2 →
      binOp Or (bits w) u1 u2 ≡ just v → (bif t then eval x else eval y) ≡ just v
os2 {w} true  x z z' y {u1} {u2} {v} tx ty ez ez' r1 r2 op =
  trans r1 (trans (sym (orR0 w u1 (range M tx r1))) (subst (λ t → binOp Or (bits w) u1 t ≡ just v) (sym (jinj (trans (sym ez') r2))) op))
os2 {w} false x z z' y {u1} {u2} {v} tx ty ez ez' r1 r2 op =
  trans r2 (trans (sym (orL0 w u2 (range M ty r2))) (subst (λ t → binOp Or (bits w) t u2 ≡ just v) (sym (jinj (trans (sym ez) r1))) op))

os1 : ∀ {w} c c' x z z' y {u1 u2 v} → x ∶ w → y ∶ w → eval c ≡ eval c' → eval z ≡ just 0 → eval z' ≡ just 0 →
      SelV c x z u1 → SelV c' z' y u2 → binOp Or (bits w) u1 u2 ≡ just v → eval (Sel c x y) ≡ just v
os1 {w} c c' x z z' y {u1} {u2} tx ty sc ez ez' (selv n ec r1) (selv n' ec' r2) op =
  trans (selE c x y ec)
    (os2 {w} (nonzero n) x z z' y tx ty ez ez' r1
      (subst (λ m → (bif nonzero m then eval z' else eval y) ≡ just u2) (sym (jinj (trans (sym ec) (trans sc ec')))) r2) op)

orSels : ∀ {w} c c' x z z' y → c ∶ W1 → x ∶ w → z ∶ w → y ∶ w → eval c ≡ eval c' → eval z ≡ just 0 → eval z' ≡ just 0 →
         Bin Or (Sel c x z) (Sel c' z' y) ⊑ Sel c x y
orSels {w} c c' x z z' y tc tx tz ty sc ez ez' =
  binVal Or (tSel tc tx tz) (λ u1 u2 e1 e2 op → os1 {w} c c' x z z' y tx ty sc ez ez' (sel↓ c x z e1) (sel↓ c' z' y e2) op)

-- (Sel c 0 y) | (Sel c x 0)  is  Sel c x y
osR2 : ∀ {w} t x z z' y {u1 u2 v} → x ∶ w → y ∶ w → eval z ≡ just 0 → eval z' ≡ just 0 →
       (bif t then eval z else eval y) ≡ just u1 → (bif t then eval x else eval z') ≡ just u2 →
       binOp Or (bits w) u1 u2 ≡ just v → (bif t then eval x else eval y) ≡ just v
osR2 {w} true  x z z' y {u1} {u2} {v} tx ty ez ez' r1 r2 op =
  trans r2 (trans (sym (orL0 w u2 (range M tx r2))) (subst (λ t → binOp Or (bits w) t u2 ≡ just v) (sym (jinj (trans (sym ez) r1))) op))
osR2 {w} false x z z' y {u1} {u2} {v} tx ty ez ez' r1 r2 op =
  trans r1 (trans (sym (orR0 w u1 (range M ty r1))) (subst (λ t → binOp Or (bits w) u1 t ≡ just v) (sym (jinj (trans (sym ez') r2))) op))

osR1 : ∀ {w} c c' x z z' y {u1 u2 v} → x ∶ w → y ∶ w → eval c ≡ eval c' → eval z ≡ just 0 → eval z' ≡ just 0 →
       SelV c z y u1 → SelV c' x z' u2 → binOp Or (bits w) u1 u2 ≡ just v → eval (Sel c x y) ≡ just v
osR1 {w} c c' x z z' y {u1} {u2} tx ty sc ez ez' (selv n ec r1) (selv n' ec' r2) op =
  trans (selE c x y ec)
    (osR2 {w} (nonzero n) x z z' y tx ty ez ez' r1
      (subst (λ m → (bif nonzero m then eval x else eval z') ≡ just u2) (sym (jinj (trans (sym ec) (trans sc ec')))) r2) op)

orSelsR : ∀ {w} c c' x z z' y → c ∶ W1 → z ∶ w → y ∶ w → x ∶ w → eval c ≡ eval c' → eval z ≡ just 0 → eval z' ≡ just 0 →
          Bin Or (Sel c z y) (Sel c' x z') ⊑ Sel c x y
orSelsR {w} c c' x z z' y tc tz ty tx sc ez ez' =
  binVal Or (tSel tc tz ty) (λ u1 u2 e1 e2 op → osR1 {w} c c' x z z' y tx ty sc ez ez' (sel↓ c z y e1) (sel↓ c' x z' e2) op)
