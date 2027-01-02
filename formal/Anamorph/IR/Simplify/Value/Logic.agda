-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it imports Anamorph.IR.Simplify; formal/check.sh refuses
-- what --safe would.)
--
-- The rules of conditions keep every value:
-- Not a ⊑ notE f a and Logic o a b ⊑ logicE f o a b, of one-bit operands.
-- && and || read their second operand only where the first does not
-- decide, so a rule may not read what the original did not: where it
-- does, the guard says that it has a value (total). Dropping the checks
-- for NaNs stands on the laws of Value.Laws.
--
-- As in Typing: a lemma a function, by its view; the fuel an argument.
-- Where logicE calls itself with the same fuel, it does on a part of its
-- operand's typing; notE calls logicE with less.
open import Anamorph.IR.Eval using (Machine)
open import Anamorph.IR.Simplify.Value.Laws using (FloatLaws)

module Anamorph.IR.Simplify.Value.Logic (M : Machine) (L : FloatLaws M) where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Bool.Base using (Bool; true; false; not; _∧_; _∨_) renaming (if_then_else_ to bif_then_else_)
open import Data.Bool.Properties using (not-involutive)
open import Data.Integer.Base as ℤ using (+_; -[1+_])
import Data.Maybe.Base as DM
open import Data.Maybe.Base using (just; nothing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≡ᵇ_; _<ᵇ_; s≤s; z≤n)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; subst; sym; trans)

open import Haskell.Prim using (True; False)
open import Haskell.Prim.Bool using (_&&_; _||_)

open import Anamorph.IR.Expr
open import Anamorph.IR.Typing
open import Anamorph.IR.Eval using (module Meaning)
open import Anamorph.IR.Equal using (eqE)
open import Anamorph.IR.Range using (widthOf-sound; range)
open import Anamorph.IR.Simplify
open import Anamorph.Fuel
  using (Fuel; Done; More; notE; notLogic; logicE; lAndK0; lAndK; lAndK1; lOrK0; lOrK; lOrK0R;
         lAndAbsR; lAndAbsL; lOrAbsR; lOrAbsL; lAndNums; lOrNotR; lOrNotL; lAndRel; lOrRel;
         numbers; only; total; totalOp; totalRel; totalUn; stable; isK; isConst; isRel; cnst;
         opposite; mapRel; orElseM)
open import Anamorph.IR.Simplify.Views
open import Anamorph.IR.Simplify.Typing using (&&-l; &&-r; notE-t)
open import Anamorph.Word using (ult; ule; slt; sle; signed)

open Meaning M
open Machine M using (fpRel)
open FloatLaws L
open import Anamorph.IR.Simplify.Value.Base M

-- ---------------------------------------------------------------------------
-- Small things

jinj : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
jinj refl = refl

-- (two evaluations of the original, one of the rewrite)
same : ∀ {mo mr : DM.Maybe ℕ} {u v} → mo ≡ just u → mr ≡ just u → mo ≡ just v → mr ≡ just v
same po pr p = trans pr (trans (sym po) p)

clash′ : ∀ {A : Set} → just 0 ≡ just 1 → A
clash′ ()

clash : ∀ {A : Set} {m : DM.Maybe ℕ} → m ≡ just 0 → m ≡ just 1 → A
clash p q = clash′ (trans (sym p) q)

l0 : 0 < 2
l0 = s≤s z≤n

l1 : 1 < 2
l1 = s≤s (s≤s z≤n)

bool-< : ∀ c → bool c < 2
bool-< true  = l1
bool-< false = l0

boolF : ∀ {c} → bool c ≡ 0 → c ≡ false
boolF {false} _ = refl
boolF {true}  ()

boolT : ∀ {c} → bool c ≡ 1 → c ≡ true
boolT {true}  _ = refl
boolT {false} ()

-- (not, of a bit)
neg1 : ∀ {v} → v < 2 → bool (v ≡ᵇ 0) ≡ 1 → v ≡ 0
neg1 {zero}        _ _ = refl
neg1 {suc zero}    _ ()
neg1 {suc (suc _)} (s≤s (s≤s ())) _

neg0 : ∀ {v} → v < 2 → bool (v ≡ᵇ 0) ≡ 0 → v ≡ 1
neg0 {zero}        _ ()
neg0 {suc zero}    _ _ = refl
neg0 {suc (suc _)} (s≤s (s≤s ())) _

nn : ∀ {y} → y < 2 → bool (bool (y ≡ᵇ 0) ≡ᵇ 0) ≡ y
nn {zero}        _ = refl
nn {suc zero}    _ = refl
nn {suc (suc _)} (s≤s (s≤s ()))

nb : ∀ c → bool (not c) ≡ bool (bool c ≡ᵇ 0)
nb true  = refl
nb false = refl

||-cases : ∀ a b → (a || b) ≡ True → a ≡ True ⊎ b ≡ True
||-cases True  _ _ = inj₁ refl
||-cases False _ p = inj₂ p

-- ---------------------------------------------------------------------------
-- Orders: one the opposite of another

-- y ≤ x is not x < y
ule-not : ∀ x y → (y <ᵇ suc x) ≡ not (x <ᵇ y)
ule-not x       zero    = refl
ule-not zero    (suc y) = refl
ule-not (suc x) (suc y) = ule-not x y

le-or : ∀ a b → (a <ᵇ suc b) ≡ ((a <ᵇ b) ∨ (a ≡ᵇ b))
le-or zero    zero    = refl
le-or zero    (suc b) = refl
le-or (suc a) zero    = refl
le-or (suc a) (suc b) = le-or a b

ge-ne : ∀ a b → ((b <ᵇ suc a) ∧ not (a ≡ᵇ b)) ≡ (b <ᵇ a)
ge-ne zero    zero    = refl
ge-ne zero    (suc b) = refl
ge-ne (suc a) zero    = refl
ge-ne (suc a) (suc b) = ge-ne a b

nle-not : ∀ m n → (n ℕ.≤ᵇ m) ≡ not (m <ᵇ n)
nle-not m zero    = refl
nle-not m (suc n) = sym (trans (cong not (ule-not n m)) (not-involutive (n <ᵇ m)))

zle : ∀ a b → (b ℤ.≤ᵇ a) ≡ not (a ℤ.<ᵇ b)
zle (+ m)    (+ n)    = nle-not m n
zle (+ m)    -[1+ n ] = refl
zle -[1+ m ] (+ n)    = refl
zle -[1+ m ] -[1+ n ] = nle-not n m

flipB : ∀ c d → d ≡ not c → c ≡ not d
flipB c d h = trans (sym (not-involutive c)) (cong not (sym h))

-- | o' is the opposite of o.
opp : RelOp → RelOp → Set
opp o o' = ∀ w a b → relOp o' w a b ≡ DM.map not (relOp o w a b)

opp-EqNe : opp Eq Ne
opp-EqNe w a b = refl

opp-NeEq : opp Ne Eq
opp-NeEq w a b = cong just (sym (not-involutive (a ≡ᵇ b)))

opp-LtGe : opp Lt Ge
opp-LtGe w a b = cong just (zle (signed w a) (signed w b))

opp-GeLt : opp Ge Lt
opp-GeLt w a b = cong just (flipB (slt w a b) (sle w b a) (zle (signed w a) (signed w b)))

opp-GtLe : opp Gt Le
opp-GtLe w a b = cong just (zle (signed w b) (signed w a))

opp-LeGt : opp Le Gt
opp-LeGt w a b = cong just (flipB (slt w b a) (sle w a b) (zle (signed w b) (signed w a)))

opp-ULtUGe : opp ULt UGe
opp-ULtUGe w a b = cong just (ule-not a b)

opp-UGeULt : opp UGe ULt
opp-UGeULt w a b = cong just (flipB (ult a b) (ule b a) (ule-not a b))

opp-UGtULe : opp UGt ULe
opp-UGtULe w a b = cong just (ule-not b a)

opp-ULeUGt : opp ULe UGt
opp-ULeUGt w a b = cong just (flipB (ult b a) (ule a b) (ule-not b a))

-- ---------------------------------------------------------------------------
-- Evaluations of conditions: taken apart, put together

-- | A value.
data Has {A : Set} (m : DM.Maybe A) : Set where
  has : ∀ x → m ≡ just x → Has m

got→has : ∀ {A : Set} {m : DM.Maybe A} {P : A → Set} → Bind m P → Has m
got→has (got x e _) = has x e

-- | An && of bits: the first 0, or 1 and the second the value.
data AndE (a b : Expr) (v : ℕ) : Set where
  and0 : eval a ≡ just 0 → v ≡ 0 → AndE a b v
  and1 : eval a ≡ just 1 → eval b ≡ just v → AndE a b v

-- | An || of bits: the first 1, or 0 and the second the value.
data OrE (a b : Expr) (v : ℕ) : Set where
  or1 : eval a ≡ just 1 → v ≡ 1 → OrE a b v
  or0 : eval a ≡ just 0 → eval b ≡ just v → OrE a b v

nzB : ∀ {b v} → b ∶ W1 → Bind (eval b) (λ y → bool (nonzero y) ≡ v) → eval b ≡ just v
nzB tb (got y eb p) = trans eb (cong just (trans (sym (bool-nz (range M tb eb))) p))

and↓″ : ∀ {a b v} → b ∶ W1 → ∀ x → eval a ≡ just x → x < 2 →
        (bif nonzero x then DM.map (λ y → bool (nonzero y)) (eval b) else just 0) ≡ just v → AndE a b v
and↓″ tb zero ea _ refl = and0 ea refl
and↓″ {b = b} tb (suc zero) ea _ r = and1 ea (nzB tb (map↓ _ (eval b) r))
and↓″ tb (suc (suc _)) _ (s≤s (s≤s ())) _

and↓′ : ∀ {a b v} → a ∶ W1 → b ∶ W1 →
        Bind (eval a) (λ x → (bif nonzero x then DM.map (λ y → bool (nonzero y)) (eval b) else just 0) ≡ just v) →
        AndE a b v
and↓′ ta tb (got x ea r) = and↓″ tb x ea (range M ta ea) r

and↓ : ∀ {a b v} → a ∶ W1 → b ∶ W1 → eval (Logic LAnd a b) ≡ just v → AndE a b v
and↓ {a} ta tb p = and↓′ ta tb (bind↓ (eval a) _ p)

or↓″ : ∀ {a b v} → b ∶ W1 → ∀ x → eval a ≡ just x → x < 2 →
       (bif nonzero x then just 1 else DM.map (λ y → bool (nonzero y)) (eval b)) ≡ just v → OrE a b v
or↓″ {b = b} tb zero ea _ r = or0 ea (nzB tb (map↓ _ (eval b) r))
or↓″ tb (suc zero) ea _ refl = or1 ea refl
or↓″ tb (suc (suc _)) _ (s≤s (s≤s ())) _

or↓′ : ∀ {a b v} → a ∶ W1 → b ∶ W1 →
       Bind (eval a) (λ x → (bif nonzero x then just 1 else DM.map (λ y → bool (nonzero y)) (eval b)) ≡ just v) →
       OrE a b v
or↓′ ta tb (got x ea r) = or↓″ tb x ea (range M ta ea) r

or↓ : ∀ {a b v} → a ∶ W1 → b ∶ W1 → eval (Logic LOr a b) ≡ just v → OrE a b v
or↓ {a} ta tb p = or↓′ ta tb (bind↓ (eval a) _ p)

and↑0 : ∀ {ma} mb → ma ≡ just 0 → evL LAnd ma mb ≡ just 0
and↑0 mb ea = bind≡ ea _

and↑1 : ∀ {ma mb v} → v < 2 → ma ≡ just 1 → mb ≡ just v → evL LAnd ma mb ≡ just v
and↑1 lt ea eb = trans (bind≡ ea _) (trans (map≡ eb _) (cong just (bool-nz lt)))

or↑1 : ∀ {ma} mb → ma ≡ just 1 → evL LOr ma mb ≡ just 1
or↑1 mb ea = bind≡ ea _

or↑0 : ∀ {ma mb v} → v < 2 → ma ≡ just 0 → mb ≡ just v → evL LOr ma mb ≡ just v
or↑0 lt ea eb = trans (bind≡ ea _) (trans (map≡ eb _) (cong just (bool-nz lt)))

not↑ : ∀ {m x} → m ≡ just x → DM.map (λ y → bool (y ≡ᵇ 0)) m ≡ just (bool (x ≡ᵇ 0))
not↑ ea = map≡ ea _

notOne′ : ∀ {a} → a ∶ W1 → Bind (eval a) (λ y → bool (y ≡ᵇ 0) ≡ 0) → eval a ≡ just 1
notOne′ ta (got y ea yz) = trans ea (cong just (neg0 (range M ta ea) yz))

notOne : ∀ {a} → a ∶ W1 → eval (Not a) ≡ just 0 → eval a ≡ just 1
notOne {a} ta en = notOne′ ta (map↓ _ (eval a) en)

logic-a : ∀ o {ma} mb {v} → evL o ma mb ≡ just v → Has ma
logic-a LAnd {ma} mb p = got→has (bind↓ ma _ p)
logic-a LOr  {ma} mb p = got→has (bind↓ ma _ p)

-- | A comparison: its operands' values, and the comparison's.
data RelV (o : RelOp) (x y : Expr) (z : ℕ) : Set where
  relv : ∀ a b c → eval x ≡ just a → eval y ≡ just b → relOp o (bits (widthOf x)) a b ≡ just c → bool c ≡ z → RelV o x y z

rel↓‴ : ∀ {o x y z a b} → eval x ≡ just a → eval y ≡ just b →
        Bind (relOp o (bits (widthOf x)) a b) (λ c → bool c ≡ z) → RelV o x y z
rel↓‴ ex ey (got c ec bc) = relv _ _ c ex ey ec bc

rel↓″ : ∀ {o x y z a} → eval x ≡ just a →
        Bind (eval y) (λ b → DM.map bool (relOp o (bits (widthOf x)) a b) ≡ just z) → RelV o x y z
rel↓″ {o} {x} {a = a} ex (got b ey r) = rel↓‴ ex ey (map↓ bool (relOp o (bits (widthOf x)) a b) r)

rel↓′ : ∀ {o x y z} →
        Bind (eval x) (λ a → (eval y DM.>>= λ b → DM.map bool (relOp o (bits (widthOf x)) a b)) ≡ just z) →
        RelV o x y z
rel↓′ {y = y} (got a ex r) = rel↓″ ex (bind↓ (eval y) _ r)

rel↓ : ∀ o x y {z} → eval (Rel o x y) ≡ just z → RelV o x y z
rel↓ o x y p = rel↓′ (bind↓ (eval x) _ p)

relV : ∀ o w {mx my a b} → mx ≡ just a → my ≡ just b → evR o w mx my ≡ DM.map bool (relOp o (bits w) a b)
relV o w ex ey = cong₂ (evR o w) ex ey

orB : ∀ c d → evL LOr (just (bool c)) (just (bool d)) ≡ just (bool (c ∨ d))
orB true  _     = refl
orB false true  = refl
orB false false = refl

andB : ∀ c d → evL LAnd (just (bool c)) (just (bool d)) ≡ just (bool (c ∧ d))
andB false _     = refl
andB true  true  = refl
andB true  false = refl

-- ---------------------------------------------------------------------------
-- What has a value wherever its registers do (total)

has-map : ∀ {A B : Set} (f : A → B) {m : DM.Maybe A} → Has m → Has (DM.map f m)
has-map f (has x refl) = has (f x) refl

has-bind : ∀ {A B : Set} {m : DM.Maybe A} (g : A → DM.Maybe B) → Has m → (∀ x → Has (g x)) → Has (m DM.>>= g)
has-bind g (has x refl) k = k x

has-if : ∀ {A : Set} c {m n : DM.Maybe A} → Has m → Has n → Has (bif c then m else n)
has-if true  hm _  = hm
has-if false _  hn = hn

binTot : ∀ o w → totalOp o w ≡ True → ∀ x y → Has (binOp o (bits w) x y)
binTot Add    _ _ _ _ = has _ refl
binTot Sub    _ _ _ _ = has _ refl
binTot Mul    _ _ _ _ = has _ refl
binTot And    _ _ _ _ = has _ refl
binTot Or     _ _ _ _ = has _ refl
binTot Xor    _ _ _ _ = has _ refl
binTot UMulHi _ _ _ _ = has _ refl
binTot SMulHi _ _ _ _ = has _ refl
binTot UDiv   _ ()
binTot UMod   _ ()
binTot SDiv   _ ()
binTot SMod   _ ()
binTot (Fp _) _ ()

ex→has : ∀ {m : DM.Maybe Bool} → Data.Product.Base.∃ (λ b → m ≡ just b) → Has m
ex→has (b , e) = has b e

relTot : ∀ o w → totalRel o w ≡ True → ∀ x y → Has (relOp o (bits w) x y)
relTot Eq  _ _ _ _ = has _ refl
relTot Ne  _ _ _ _ = has _ refl
relTot Lt  _ _ _ _ = has _ refl
relTot Gt  _ _ _ _ = has _ refl
relTot Le  _ _ _ _ = has _ refl
relTot Ge  _ _ _ _ = has _ refl
relTot ULt _ _ _ _ = has _ refl
relTot UGt _ _ _ _ = has _ refl
relTot ULe _ _ _ _ = has _ refl
relTot UGe _ _ _ _ = has _ refl
relTot (FpIs o) W32 _ x y = ex→has (rel-32 o x y)
relTot (FpIs o) W64 _ x y = ex→has (rel-64 o x y)
relTot (FpIs _) W1  ()
relTot (FpIs _) W8  ()
relTot (FpIs _) W16 ()

unTot : ∀ o w → totalUn o w ≡ True → ∀ x → Has (unOp o (bits w) x)
unTot Neg      _ _ _ = has _ refl
unTot Inv      _ _ _ = has _ refl
unTot Popcnt   _ _ _ = has _ refl
unTot Ctz      _ _ _ = has _ refl
unTot Clz      _ _ _ = has _ refl
unTot Sat32    _ _ _ = has _ refl
unTot (FpTo _) _ ()

total-ok : ∀ e → total e ≡ True → Has (eval e)
total-ok (Const _ _)   _ = has _ refl
total-ok (RegE _)      _ = has _ refl
total-ok (MemE w a)    g = has-map _ (total-ok a g)
total-ok (Unk _ _)     ()
total-ok (Bin o a b)   g =
  has-bind (λ x → eval b DM.>>= λ y → binOp o (bits (widthOf a)) x y)
    (total-ok a (proj₂ (proj₁ (&&-3 (totalOp o (widthOf a)) (total a) (total b) g))))
    (λ x → has-bind (λ y → binOp o (bits (widthOf a)) x y) (total-ok b (proj₂ (&&-3 (totalOp o (widthOf a)) (total a) (total b) g)))
      (λ y → binTot o (widthOf a) (proj₁ (proj₁ (&&-3 (totalOp o (widthOf a)) (total a) (total b) g))) x y))
total-ok (Shift o a c) g =
  has-bind (λ x → DM.map (shOp o (bits (widthOf a)) x) (eval c)) (total-ok a (&&-l (total a) (total c) g))
    (λ x → has-map (shOp o (bits (widthOf a)) x) (total-ok c (&&-r (total a) (total c) g)))
total-ok (Rel o a b)   g =
  has-bind (λ x → eval b DM.>>= λ y → DM.map bool (relOp o (bits (widthOf a)) x y))
    (total-ok a (proj₂ (proj₁ (&&-3 (totalRel o (widthOf a)) (total a) (total b) g))))
    (λ x → has-bind (λ y → DM.map bool (relOp o (bits (widthOf a)) x y)) (total-ok b (proj₂ (&&-3 (totalRel o (widthOf a)) (total a) (total b) g)))
      (λ y → has-map bool (relTot o (widthOf a) (proj₁ (proj₁ (&&-3 (totalRel o (widthOf a)) (total a) (total b) g))) x y)))
total-ok (Logic LAnd a b) g =
  has-bind (λ x → bif nonzero x then DM.map (λ y → bool (nonzero y)) (eval b) else just 0) (total-ok a (&&-l (total a) (total b) g))
    (λ x → has-if (nonzero x) (has-map (λ y → bool (nonzero y)) (total-ok b (&&-r (total a) (total b) g))) (has 0 refl))
total-ok (Logic LOr a b) g =
  has-bind (λ x → bif nonzero x then just 1 else DM.map (λ y → bool (nonzero y)) (eval b)) (total-ok a (&&-l (total a) (total b) g))
    (λ x → has-if (nonzero x) (has 1 refl) (has-map (λ y → bool (nonzero y)) (total-ok b (&&-r (total a) (total b) g))))
total-ok (Not a)       g = has-map _ (total-ok a g)
total-ok (Un o a)      g =
  has-bind (unOp o (bits (widthOf a))) (total-ok a (&&-r (totalUn o (widthOf a)) (total a) g))
    (unTot o (widthOf a) (&&-l (totalUn o (widthOf a)) (total a) g))
total-ok (ZExt _ a)    g = total-ok a g
total-ok (SExt _ a)    g = has-map _ (total-ok a g)
total-ok (Trunc _ a)   g = has-map _ (total-ok a g)
total-ok (Sel c a b)   g =
  has-bind (λ v → bif nonzero v then eval a else eval b) (total-ok c (proj₁ (proj₁ (&&-3 (total c) (total a) (total b) g))))
    (λ v → has-if (nonzero v) (total-ok a (proj₂ (proj₁ (&&-3 (total c) (total a) (total b) g))))
                              (total-ok b (proj₂ (&&-3 (total c) (total a) (total b) g))))

-- ---------------------------------------------------------------------------
-- Not

notRel″ : ∀ o o' {x y z v} → opp o o' → RelV o x y z → bool (z ≡ᵇ 0) ≡ v → eval (Rel o' x y) ≡ just v
notRel″ o o' {x} h (relv a b c ex ey ec bc) zv =
  trans (relV o' (widthOf x) ex ey)
    (trans (cong (DM.map bool) (trans (h (bits (widthOf x)) a b) (cong (DM.map not) ec)))
      (cong just (trans (nb c) (trans (cong (λ t → bool (t ≡ᵇ 0)) bc) zv))))

notRel′ : ∀ o o' x y {v} → opp o o' → Bind (eval (Rel o x y)) (λ z → bool (z ≡ᵇ 0) ≡ v) → eval (Rel o' x y) ≡ just v
notRel′ o o' x y h (got z er zv) = notRel″ o o' h (rel↓ o x y er) zv

notRel : ∀ o o' x y → opp o o' → Not (Rel o x y) ⊑ Rel o' x y
notRel o o' x y h = refines (λ e → notRel′ o o' x y h (map↓ _ (eval (Rel o x y)) e))

notRel-ok : ∀ o x y → Not (Rel o x y) ⊑ orElseM (mapRel (opposite o) x y) (Not (Rel o x y))
notRel-ok Eq       x y = notRel Eq Ne x y opp-EqNe
notRel-ok Ne       x y = notRel Ne Eq x y opp-NeEq
notRel-ok Lt       x y = notRel Lt Ge x y opp-LtGe
notRel-ok Ge       x y = notRel Ge Lt x y opp-GeLt
notRel-ok Gt       x y = notRel Gt Le x y opp-GtLe
notRel-ok Le       x y = notRel Le Gt x y opp-LeGt
notRel-ok ULt      x y = notRel ULt UGe x y opp-ULtUGe
notRel-ok UGe      x y = notRel UGe ULt x y opp-UGeULt
notRel-ok UGt      x y = notRel UGt ULe x y opp-UGtULe
notRel-ok ULe      x y = notRel ULe UGt x y opp-ULeUGt
notRel-ok (FpIs _) x y = ⊑-refl

notNot″ : ∀ {x z v} → x ∶ W1 → Bind (eval x) (λ y → bool (y ≡ᵇ 0) ≡ z) → bool (z ≡ᵇ 0) ≡ v → eval x ≡ just v
notNot″ tx (got y ex yz) zv =
  trans ex (cong just (trans (sym (nn (range M tx ex))) (trans (cong (λ t → bool (t ≡ᵇ 0)) yz) zv)))

notNot′ : ∀ {x v} → x ∶ W1 → Bind (eval (Not x)) (λ z → bool (z ≡ᵇ 0) ≡ v) → eval x ≡ just v
notNot′ {x} tx (got z en zv) = notNot″ tx (map↓ _ (eval x) en) zv

notNot : ∀ {x} → x ∶ W1 → Not (Not x) ⊑ x
notNot {x} tx = refines (λ e → notNot′ tx (map↓ _ (eval (Not x)) e))

-- De Morgan, of what a Not refines to
dmAnd′ : ∀ {x y nx ny z v} → Not x ⊑ nx → Not y ⊑ ny → AndE x y z → bool (z ≡ᵇ 0) ≡ v →
         eval (Logic LOr nx ny) ≡ just v
dmAnd′ {ny = ny} hx hy (and0 ex refl) zv = trans (or↑1 (eval ny) (run hx (not↑ ex))) (cong just zv)
dmAnd′ hx hy (and1 ex ey) zv = trans (or↑0 (bool-< _) (run hx (not↑ ex)) (run hy (not↑ ey))) (cong just zv)

dmAnd″ : ∀ {x y nx ny v} → x ∶ W1 → y ∶ W1 → Not x ⊑ nx → Not y ⊑ ny →
         Bind (eval (Logic LAnd x y)) (λ z → bool (z ≡ᵇ 0) ≡ v) → eval (Logic LOr nx ny) ≡ just v
dmAnd″ tx ty hx hy (got z el zv) = dmAnd′ hx hy (and↓ tx ty el) zv

dmAnd : ∀ {x y nx ny} → x ∶ W1 → y ∶ W1 → Not x ⊑ nx → Not y ⊑ ny → Not (Logic LAnd x y) ⊑ Logic LOr nx ny
dmAnd {x} {y} tx ty hx hy = refines (λ e → dmAnd″ tx ty hx hy (map↓ _ (eval (Logic LAnd x y)) e))

dmOr′ : ∀ {x y nx ny z v} → Not x ⊑ nx → Not y ⊑ ny → OrE x y z → bool (z ≡ᵇ 0) ≡ v →
        eval (Logic LAnd nx ny) ≡ just v
dmOr′ {ny = ny} hx hy (or1 ex refl) zv = trans (and↑0 (eval ny) (run hx (not↑ ex))) (cong just zv)
dmOr′ hx hy (or0 ex ey) zv = trans (and↑1 (bool-< _) (run hx (not↑ ex)) (run hy (not↑ ey))) (cong just zv)

dmOr″ : ∀ {x y nx ny v} → x ∶ W1 → y ∶ W1 → Not x ⊑ nx → Not y ⊑ ny →
        Bind (eval (Logic LOr x y)) (λ z → bool (z ≡ᵇ 0) ≡ v) → eval (Logic LAnd nx ny) ≡ just v
dmOr″ tx ty hx hy (got z el zv) = dmOr′ hx hy (or↓ tx ty el) zv

dmOr : ∀ {x y nx ny} → x ∶ W1 → y ∶ W1 → Not x ⊑ nx → Not y ⊑ ny → Not (Logic LOr x y) ⊑ Logic LAnd nx ny
dmOr {x} {y} tx ty hx hy = refines (λ e → dmOr″ tx ty hx hy (map↓ _ (eval (Logic LOr x y)) e))

-- | r is !p wherever p has a value.
record IsNot (p r : Expr) : Set where
  constructor isNot
  field nv : ∀ {x} → eval p ≡ just x → eval r ≡ just (bool (x ≡ᵇ 0))
open IsNot

neg-of : ∀ {p r n} → Same r n → Not p ⊑ n → IsNot p r
neg-of (s , _) k = isNot (λ ep → trans s (run k (not↑ ep)))

-- ---------------------------------------------------------------------------
-- Conditions joined with a constant

one-of : ∀ {a} → isConst-V a → a ∶ W1 → isConst a ≡ True → isK (+ 0) a ≡ False → eval a ≡ just 1
one-of (isConst-1 _ _) (tConst {n = zero} _) _ ()
one-of (isConst-1 _ _) (tConst {n = suc zero} _) _ _ = refl
one-of (isConst-1 _ _) (tConst {n = suc (suc _)} (s≤s (s≤s ()))) _ _
one-of (isConst-2 _ eq) _ g _ = noTF (trans (sym g) eq)

lAndK0-ok : ∀ a b n → a ∶ W1 → (isK (+ 0) a ≡ False → Logic LAnd a b ⊑ n) → Logic LAnd a b ⊑ lAndK0 a b n
lAndK0-ok a b n ta k =
  if-elim (λ e → Logic LAnd a b ⊑ e) (isK (+ 0) a) (λ g → refines (λ p → same (and↑0 (eval b) (isK-E 0 ta g)) (cnstE W1 (+ 0)) p)) k

andOne′ : ∀ {a b v} → eval a ≡ just 1 → AndE a b v → eval b ≡ just v
andOne′ ea (and0 ea0 _) = clash ea0 ea
andOne′ ea (and1 _ eb)  = eb

lAndK-ok : ∀ a b n → a ∶ W1 → b ∶ W1 → isK (+ 0) a ≡ False → Logic LAnd a b ⊑ n → Logic LAnd a b ⊑ lAndK a b n
lAndK-ok a b n ta tb h0 k =
  if-elim (λ e → Logic LAnd a b ⊑ e) (isConst a)
    (λ g → refines (λ p → andOne′ (one-of (isConst-v a) ta g h0) (and↓ ta tb p))) (λ _ → k)

andK1′ : ∀ {a b v} → eval b ≡ just 1 → AndE a b v → eval a ≡ just v
andK1′ eb1 (and0 ea refl) = ea
andK1′ eb1 (and1 ea eb)   = trans ea (cong just (jinj (trans (sym eb1) eb)))

lAndK1-ok : ∀ a b n → a ∶ W1 → b ∶ W1 → Logic LAnd a b ⊑ n → Logic LAnd a b ⊑ lAndK1 a b n
lAndK1-ok a b n ta tb k =
  if-elim (λ e → Logic LAnd a b ⊑ e) (isK (+ 1) b) (λ g → refines (λ p → andK1′ (isK-E 1 tb g) (and↓ ta tb p))) (λ _ → k)

orK0′ : ∀ {a b v} → eval a ≡ just 0 → OrE a b v → eval b ≡ just v
orK0′ ea0 (or1 ea _)  = clash ea0 ea
orK0′ ea0 (or0 _ eb)  = eb

lOrK0-ok : ∀ a b n → a ∶ W1 → b ∶ W1 → (isK (+ 0) a ≡ False → Logic LOr a b ⊑ n) → Logic LOr a b ⊑ lOrK0 a b n
lOrK0-ok a b n ta tb k =
  if-elim (λ e → Logic LOr a b ⊑ e) (isK (+ 0) a) (λ g → refines (λ p → orK0′ (isK-E 0 ta g) (or↓ ta tb p))) k

orK′ : ∀ {a b v} → eval a ≡ just 1 → OrE a b v → eval (cnst W1 (+ 1)) ≡ just v
orK′ ea1 (or1 _ refl) = cnstE W1 (+ 1)
orK′ ea1 (or0 ea0 _)  = clash ea0 ea1

lOrK-ok : ∀ a b n → a ∶ W1 → b ∶ W1 → isK (+ 0) a ≡ False → Logic LOr a b ⊑ n → Logic LOr a b ⊑ lOrK a b n
lOrK-ok a b n ta tb h0 k =
  if-elim (λ e → Logic LOr a b ⊑ e) (isConst a)
    (λ g → refines (λ p → orK′ (one-of (isConst-v a) ta g h0) (or↓ ta tb p))) (λ _ → k)

orK0R′ : ∀ {a b v} → eval b ≡ just 0 → OrE a b v → eval a ≡ just v
orK0R′ eb0 (or1 ea refl) = ea
orK0R′ eb0 (or0 ea eb)   = trans ea (cong just (jinj (trans (sym eb0) eb)))

lOrK0R-ok : ∀ a b n → a ∶ W1 → b ∶ W1 → Logic LOr a b ⊑ n → Logic LOr a b ⊑ lOrK0R a b n
lOrK0R-ok a b n ta tb k =
  if-elim (λ e → Logic LOr a b ⊑ e) (isK (+ 0) b) (λ g → refines (λ p → orK0R′ (isK-E 0 tb g) (or↓ ta tb p))) (λ _ → k)

-- ---------------------------------------------------------------------------
-- Absorption: p && (!p || q) and the like

-- p && (q || !p)  is  p && q
andAbsR1″ : ∀ {p q r v} → IsNot p r → eval p ≡ just 1 → OrE q r v → eval (Logic LAnd p q) ≡ just v
andAbsR1″ ng ep (or1 eq refl) = and↑1 l1 ep eq
andAbsR1″ ng ep (or0 eq er)   = trans (and↑1 l0 ep eq) (cong just (jinj (trans (sym (nv ng ep)) er)))

andAbsR1′ : ∀ {p q r v} → q ∶ W1 → r ∶ W1 → IsNot p r → AndE p (Logic LOr q r) v → eval (Logic LAnd p q) ≡ just v
andAbsR1′ {q = q} tq tr ng (and0 ep refl) = and↑0 (eval q) ep
andAbsR1′ tq tr ng (and1 ep eo) = andAbsR1″ ng ep (or↓ tq tr eo)

andAbsR1 : ∀ {p q r} → p ∶ W1 → q ∶ W1 → r ∶ W1 → IsNot p r → Logic LAnd p (Logic LOr q r) ⊑ Logic LAnd p q
andAbsR1 tp tq tr ng = refines (λ e → andAbsR1′ tq tr ng (and↓ tp (tLogic tq tr) e))

-- p && (!p || r)  is  p && r
andAbsR2″ : ∀ {p q r v} → r ∶ W1 → IsNot p q → eval p ≡ just 1 → OrE q r v → eval (Logic LAnd p r) ≡ just v
andAbsR2″ tr ng ep (or1 eq _)  = clash (nv ng ep) eq
andAbsR2″ tr ng ep (or0 eq er) = and↑1 (range M tr er) ep er

andAbsR2′ : ∀ {p q r v} → q ∶ W1 → r ∶ W1 → IsNot p q → AndE p (Logic LOr q r) v → eval (Logic LAnd p r) ≡ just v
andAbsR2′ {r = r} tq tr ng (and0 ep refl) = and↑0 (eval r) ep
andAbsR2′ tq tr ng (and1 ep eo) = andAbsR2″ tr ng ep (or↓ tq tr eo)

andAbsR2 : ∀ {p q r} → p ∶ W1 → q ∶ W1 → r ∶ W1 → IsNot p q → Logic LAnd p (Logic LOr q r) ⊑ Logic LAnd p r
andAbsR2 tp tq tr ng = refines (λ e → andAbsR2′ tq tr ng (and↓ tp (tLogic tq tr) e))

-- (q || !p) && p  is  q && p
andAbsL1a : ∀ p {q r} → OrE q r 0 → eval (Logic LAnd q p) ≡ just 0
andAbsL1a p (or1 _ ())
andAbsL1a p (or0 eq _) = and↑0 (eval p) eq

andAbsL1b : ∀ {p q r v} → p ∶ W1 → IsNot p r → eval p ≡ just v → OrE q r 1 → eval (Logic LAnd q p) ≡ just v
andAbsL1b tp ng ep (or1 eq _) = and↑1 (range M tp ep) eq ep
andAbsL1b {p} tp ng ep (or0 eq er) =
  trans (and↑0 (eval p) eq) (cong just (sym (neg1 (range M tp ep) (jinj (trans (sym (nv ng ep)) er)))))

andAbsL1′ : ∀ {p q r v} → q ∶ W1 → r ∶ W1 → p ∶ W1 → IsNot p r → AndE (Logic LOr q r) p v → eval (Logic LAnd q p) ≡ just v
andAbsL1′ {p} tq tr tp ng (and0 eo refl) = andAbsL1a p (or↓ tq tr eo)
andAbsL1′ tq tr tp ng (and1 eo ep)   = andAbsL1b tp ng ep (or↓ tq tr eo)

andAbsL1 : ∀ {p q r} → p ∶ W1 → q ∶ W1 → r ∶ W1 → IsNot p r → Logic LAnd (Logic LOr q r) p ⊑ Logic LAnd q p
andAbsL1 tp tq tr ng = refines (λ e → andAbsL1′ tq tr tp ng (and↓ (tLogic tq tr) tp e))

-- (!p || r) && p  is  p && r, where p has a value
andAbsL2a : ∀ {p q r} → p ∶ W1 → IsNot p q → Has (eval p) → OrE q r 0 → eval (Logic LAnd p r) ≡ just 0
andAbsL2a tp ng dp (or1 _ ())
andAbsL2a tp ng (has x ex) (or0 eq er) =
  and↑1 l0 (trans ex (cong just (neg0 (range M tp ex) (jinj (trans (sym (nv ng ex)) eq))))) er

andAbsL2c : ∀ p r {v} → eval p ≡ just v → v ≡ 0 → eval (Logic LAnd p r) ≡ just v
andAbsL2c p r ep refl = and↑0 (eval r) ep

andAbsL2d : ∀ p r {v} → eval p ≡ just v → eval r ≡ just 1 → v ≡ 1 → eval (Logic LAnd p r) ≡ just v
andAbsL2d p r ep er refl = and↑1 l1 ep er

andAbsL2b : ∀ {p q r v} → p ∶ W1 → IsNot p q → eval p ≡ just v → OrE q r 1 → eval (Logic LAnd p r) ≡ just v
andAbsL2b {p} {r = r} tp ng ep (or1 eq _) = andAbsL2c p r ep (neg1 (range M tp ep) (jinj (trans (sym (nv ng ep)) eq)))
andAbsL2b {p} {r = r} tp ng ep (or0 eq er) = andAbsL2d p r ep er (neg0 (range M tp ep) (jinj (trans (sym (nv ng ep)) eq)))

andAbsL2′ : ∀ {p q r v} → q ∶ W1 → r ∶ W1 → p ∶ W1 → IsNot p q → Has (eval p) → AndE (Logic LOr q r) p v →
            eval (Logic LAnd p r) ≡ just v
andAbsL2′ tq tr tp ng dp (and0 eo refl) = andAbsL2a tp ng dp (or↓ tq tr eo)
andAbsL2′ tq tr tp ng dp (and1 eo ep)   = andAbsL2b tp ng ep (or↓ tq tr eo)

andAbsL2 : ∀ {p q r} → p ∶ W1 → q ∶ W1 → r ∶ W1 → IsNot p q → Has (eval p) →
           Logic LAnd (Logic LOr q r) p ⊑ Logic LAnd p r
andAbsL2 tp tq tr ng dp = refines (λ e → andAbsL2′ tq tr tp ng dp (and↓ (tLogic tq tr) tp e))

-- p || (q && !p)  is  p || q
orAbsR1″ : ∀ {p q r v} → IsNot p r → eval p ≡ just 0 → AndE q r v → eval (Logic LOr p q) ≡ just v
orAbsR1″ ng ep (and0 eq refl) = or↑0 l0 ep eq
orAbsR1″ ng ep (and1 eq er)   = trans (or↑0 l1 ep eq) (cong just (jinj (trans (sym (nv ng ep)) er)))

orAbsR1′ : ∀ {p q r v} → q ∶ W1 → r ∶ W1 → IsNot p r → OrE p (Logic LAnd q r) v → eval (Logic LOr p q) ≡ just v
orAbsR1′ {q = q} tq tr ng (or1 ep refl) = or↑1 (eval q) ep
orAbsR1′ tq tr ng (or0 ep ea) = orAbsR1″ ng ep (and↓ tq tr ea)

orAbsR1 : ∀ {p q r} → p ∶ W1 → q ∶ W1 → r ∶ W1 → IsNot p r → Logic LOr p (Logic LAnd q r) ⊑ Logic LOr p q
orAbsR1 tp tq tr ng = refines (λ e → orAbsR1′ tq tr ng (or↓ tp (tLogic tq tr) e))

-- p || (!p && r)  is  p || r
orAbsR2″ : ∀ {p q r v} → r ∶ W1 → IsNot p q → eval p ≡ just 0 → AndE q r v → eval (Logic LOr p r) ≡ just v
orAbsR2″ tr ng ep (and0 eq _)  = clash eq (nv ng ep)
orAbsR2″ tr ng ep (and1 eq er) = or↑0 (range M tr er) ep er

orAbsR2′ : ∀ {p q r v} → q ∶ W1 → r ∶ W1 → IsNot p q → OrE p (Logic LAnd q r) v → eval (Logic LOr p r) ≡ just v
orAbsR2′ {r = r} tq tr ng (or1 ep refl) = or↑1 (eval r) ep
orAbsR2′ tq tr ng (or0 ep ea) = orAbsR2″ tr ng ep (and↓ tq tr ea)

orAbsR2 : ∀ {p q r} → p ∶ W1 → q ∶ W1 → r ∶ W1 → IsNot p q → Logic LOr p (Logic LAnd q r) ⊑ Logic LOr p r
orAbsR2 tp tq tr ng = refines (λ e → orAbsR2′ tq tr ng (or↓ tp (tLogic tq tr) e))

-- (q && !p) || p  is  q || p
orAbsL1a : ∀ p {q r} → AndE q r 1 → eval (Logic LOr q p) ≡ just 1
orAbsL1a p (and0 _ ())
orAbsL1a p (and1 eq _) = or↑1 (eval p) eq

orAbsL1b : ∀ {p q r v} → p ∶ W1 → IsNot p r → eval p ≡ just v → AndE q r 0 → eval (Logic LOr q p) ≡ just v
orAbsL1b tp ng ep (and0 eq _) = or↑0 (range M tp ep) eq ep
orAbsL1b {p} tp ng ep (and1 eq er) =
  trans (or↑1 (eval p) eq) (cong just (sym (neg0 (range M tp ep) (jinj (trans (sym (nv ng ep)) er)))))

orAbsL1′ : ∀ {p q r v} → q ∶ W1 → r ∶ W1 → p ∶ W1 → IsNot p r → OrE (Logic LAnd q r) p v → eval (Logic LOr q p) ≡ just v
orAbsL1′ {p} tq tr tp ng (or1 ea refl) = orAbsL1a p (and↓ tq tr ea)
orAbsL1′ tq tr tp ng (or0 ea ep)   = orAbsL1b tp ng ep (and↓ tq tr ea)

orAbsL1 : ∀ {p q r} → p ∶ W1 → q ∶ W1 → r ∶ W1 → IsNot p r → Logic LOr (Logic LAnd q r) p ⊑ Logic LOr q p
orAbsL1 tp tq tr ng = refines (λ e → orAbsL1′ tq tr tp ng (or↓ (tLogic tq tr) tp e))

-- (!p && r) || p  is  p || r, where p has a value
orAbsL2a : ∀ {p q r} → p ∶ W1 → IsNot p q → Has (eval p) → AndE q r 1 → eval (Logic LOr p r) ≡ just 1
orAbsL2a tp ng dp (and0 _ ())
orAbsL2a tp ng (has x ex) (and1 eq er) =
  or↑0 l1 (trans ex (cong just (neg1 (range M tp ex) (jinj (trans (sym (nv ng ex)) eq))))) er

orAbsL2c : ∀ p r {v} → eval p ≡ just v → v ≡ 1 → eval (Logic LOr p r) ≡ just v
orAbsL2c p r ep refl = or↑1 (eval r) ep

orAbsL2d : ∀ p r {v} → eval p ≡ just v → eval r ≡ just 0 → v ≡ 0 → eval (Logic LOr p r) ≡ just v
orAbsL2d p r ep er refl = or↑0 l0 ep er

orAbsL2b : ∀ {p q r v} → p ∶ W1 → IsNot p q → eval p ≡ just v → AndE q r 0 → eval (Logic LOr p r) ≡ just v
orAbsL2b {p} {r = r} tp ng ep (and0 eq _) = orAbsL2c p r ep (neg0 (range M tp ep) (jinj (trans (sym (nv ng ep)) eq)))
orAbsL2b {p} {r = r} tp ng ep (and1 eq er) = orAbsL2d p r ep er (neg1 (range M tp ep) (jinj (trans (sym (nv ng ep)) eq)))

orAbsL2′ : ∀ {p q r v} → q ∶ W1 → r ∶ W1 → p ∶ W1 → IsNot p q → Has (eval p) → OrE (Logic LAnd q r) p v →
           eval (Logic LOr p r) ≡ just v
orAbsL2′ tq tr tp ng dp (or1 ea refl) = orAbsL2a tp ng dp (and↓ tq tr ea)
orAbsL2′ tq tr tp ng dp (or0 ea ep)   = orAbsL2b tp ng ep (and↓ tq tr ea)

orAbsL2 : ∀ {p q r} → p ∶ W1 → q ∶ W1 → r ∶ W1 → IsNot p q → Has (eval p) →
          Logic LOr (Logic LAnd q r) p ⊑ Logic LOr p r
orAbsL2 tp tq tr ng dp = refines (λ e → orAbsL2′ tq tr tp ng dp (or↓ (tLogic tq tr) tp e))

-- ---------------------------------------------------------------------------
-- Comparisons of floats with their checks for NaNs

ofUV : Expr → Expr → Expr → Bool
ofUV u v x = eqE x u || eqE x v

-- | An operand of a comparison is a NaN.
data NaN (u v : Expr) : Set where
  nanU : ∀ a → eval u ≡ just a → fpRel FEq (bits (widthOf u)) a a ≡ just false → NaN u v
  nanV : ∀ b → eval v ≡ just b → fpRel FEq (bits (widthOf u)) b b ≡ just false → NaN u v

feqF : ∀ {wx wu a a' c} → wx ≡ wu → a ≡ a' → fpRel FEq (bits wx) a a' ≡ just c → bool c ≡ 0 →
       fpRel FEq (bits wu) a a ≡ just false
feqF refl refl ec bc = trans ec (cong just (boolF bc))

nanX1 : ∀ x {u v a a' c} → Same x u → eval x ≡ just a → a ≡ a' → fpRel FEq (bits (widthOf x)) a a' ≡ just c →
        bool c ≡ 0 → NaN u v
nanX1 x (su , wu) ex aa ec bc = nanU _ (trans (sym su) ex) (feqF wu aa ec bc)

nanX2 : ∀ x {u v a a' c} → Same x v → widthOf v ≡ widthOf u → eval x ≡ just a → a ≡ a' →
        fpRel FEq (bits (widthOf x)) a a' ≡ just c → bool c ≡ 0 → NaN u v
nanX2 x (sv , wxv) wv ex aa ec bc = nanV _ (trans (sym sv) ex) (feqF (trans wxv wv) aa ec bc)

nanX : ∀ {x x' u v} → Same x x' → (eqE x u ≡ True ⊎ eqE x v ≡ True) → widthOf v ≡ widthOf u →
       RelV (FpIs FEq) x x' 0 → NaN u v
nanX {x} {u = u} (sx , _) (inj₁ gu) wv (relv a a' c ex ex' ec bc) =
  nanX1 x (eqE-ok x u gu) ex (jinj (trans (sym ex) (trans sx ex'))) ec bc
nanX {x} {v = v} (sx , _) (inj₂ gv) wv (relv a a' c ex ex' ec bc) =
  nanX2 x (eqE-ok x v gv) wv ex (jinj (trans (sym ex) (trans sx ex'))) ec bc

and-k : ∀ {A : Set} {a b} → (eval a ≡ just 0 → A) → (eval b ≡ just 0 → A) → AndE a b 0 → A
and-k ka kb (and0 ea _) = ka ea
and-k ka kb (and1 _ eb) = kb eb

-- | Checks for NaNs that say 0: an operand is a NaN.
onlyF : ∀ {u v c} → only-V (ofUV u v) c → c ∶ W1 → only (ofUV u v) c ≡ True → widthOf v ≡ widthOf u →
        eval c ≡ just 0 → NaN u v
onlyF {u} {v} (only-1 _ x x') _ g wv e =
  nanX (eqE-ok x x' (&&-l (eqE x x') (ofUV u v x) g)) (||-cases (eqE x u) (eqE x v) (&&-r (eqE x x') (ofUV u v x) g)) wv
       (rel↓ (FpIs FEq) x x' e)
onlyF {u} {v} (only-2 _ p q) (tLogic tp tq) g wv e =
  and-k (onlyF (only-v (ofUV u v) p) tp (&&-l (only (ofUV u v) p) (only (ofUV u v) q) g) wv)
        (onlyF (only-v (ofUV u v) q) tq (&&-r (only (ofUV u v) p) (only (ofUV u v) q) g) wv) (and↓ tp tq e)
onlyF (only-3 _ _ eq) _ g _ _ = noTF (trans (sym g) eq)

teq : ∀ {wx wu a} → wx ≡ wu → fpRel FEq (bits wu) a a ≡ just true → DM.map bool (fpRel FEq (bits wx) a a) ≡ just 1
teq refl f = cong (DM.map bool) f

onlyT1 : ∀ x x' u {a} → Same x x' → Same x u → eval u ≡ just a → fpRel FEq (bits (widthOf u)) a a ≡ just true →
         eval (Rel (FpIs FEq) x x') ≡ just 1
onlyT1 x x' u (sx , _) (su , wu) eu fa = trans (relV (FpIs FEq) (widthOf x) (trans su eu) (trans (sym sx) (trans su eu))) (teq wu fa)

onlyTx : ∀ x x' u v {a b} → Same x x' → (eqE x u ≡ True ⊎ eqE x v ≡ True) → widthOf v ≡ widthOf u →
         eval u ≡ just a → eval v ≡ just b → fpRel FEq (bits (widthOf u)) a a ≡ just true →
         fpRel FEq (bits (widthOf u)) b b ≡ just true → eval (Rel (FpIs FEq) x x') ≡ just 1
onlyTx x x' u v sxx (inj₁ gu) wv eu ev fa fb = onlyT1 x x' u sxx (eqE-ok x u gu) eu fa
onlyTx x x' u v {b = b} sxx (inj₂ gv) wv eu ev fa fb =
  onlyT1 x x' v sxx (eqE-ok x v gv) ev (subst (λ w → fpRel FEq (bits w) b b ≡ just true) (sym wv) fb)

-- | Checks for NaNs of operands that are none say 1.
onlyT : ∀ u v {c a b} → only-V (ofUV u v) c → c ∶ W1 → only (ofUV u v) c ≡ True → widthOf v ≡ widthOf u →
        eval u ≡ just a → eval v ≡ just b → fpRel FEq (bits (widthOf u)) a a ≡ just true →
        fpRel FEq (bits (widthOf u)) b b ≡ just true → eval c ≡ just 1
onlyT u v (only-1 _ x x') _ g wv eu ev fa fb =
  onlyTx x x' u v (eqE-ok x x' (&&-l (eqE x x') (ofUV u v x) g)) (||-cases (eqE x u) (eqE x v) (&&-r (eqE x x') (ofUV u v x) g))
         wv eu ev fa fb
onlyT u v (only-2 _ p q) (tLogic tp tq) g wv eu ev fa fb =
  and↑1 l1 (onlyT u v (only-v (ofUV u v) p) tp (&&-l (only (ofUV u v) p) (only (ofUV u v) q) g) wv eu ev fa fb)
           (onlyT u v (only-v (ofUV u v) q) tq (&&-r (only (ofUV u v) p) (only (ofUV u v) q) g) wv eu ev fa fb)
onlyT u v (only-3 _ _ eq) _ g _ _ _ _ _ = noTF (trans (sym g) eq)

-- | A comparison with a NaN says 0.
nanQ : ∀ o {u v} → NaN u v → Has (eval u) → Has (eval v) → eval (Rel (FpIs o) u v) ≡ just 0
nanQ o {u} (nanU a eu fa) _ (has b ev) =
  trans (relV (FpIs o) (widthOf u) eu ev) (cong (DM.map bool) (proj₁ (nan-F o (bits (widthOf u)) a b fa)))
nanQ o {u} (nanV b ev fb) (has a eu) _ =
  trans (relV (FpIs o) (widthOf u) eu ev) (cong (DM.map bool) (proj₂ (nan-F o (bits (widthOf u)) b a fb)))

trueQ′ : ∀ u v {q a b} → only-V (ofUV u v) q → q ∶ W1 → only (ofUV u v) q ≡ True → widthOf v ≡ widthOf u →
         eval u ≡ just a → eval v ≡ just b →
         fpRel FEq (bits (widthOf u)) a a ≡ just true × fpRel FEq (bits (widthOf u)) b b ≡ just true → eval q ≡ just 1
trueQ′ u v vw tq on wv eu ev (fa , fb) = onlyT u v vw tq on wv eu ev fa fb

-- | A comparison that says 1: its checks for NaNs say 1.
trueQ : ∀ o {u v q} → only-V (ofUV u v) q → q ∶ W1 → only (ofUV u v) q ≡ True → widthOf v ≡ widthOf u →
        RelV (FpIs o) u v 1 → eval q ≡ just 1
trueQ o {u} {v} vw tq on wv (relv a b c eu ev ec bc) =
  trueQ′ u v vw tq on wv eu ev (nan-T o (bits (widthOf u)) a b (trans ec (cong just (boolT bc))))

wvu : ∀ {u v w} → u ∶ w → v ∶ w → widthOf v ≡ widthOf u
wvu tu tv = trans (widthOf-sound tv) (sym (widthOf-sound tu))

-- (numbers p (Rel (FpIs o) u v): u and v total, p checks only them)
nums-g : ∀ p u v → (stable u && stable v && total u && total v && only (ofUV u v) p) ≡ True →
         (total u ≡ True × total v ≡ True) × only (ofUV u v) p ≡ True
nums-g p u v g =
  (&&-l (total u) _ (&&-r (stable v) _ (&&-r (stable u) _ g)) ,
   &&-l (total v) _ (&&-r (total u) _ (&&-r (stable v) _ (&&-r (stable u) _ g)))) ,
  &&-r (total v) _ (&&-r (total u) _ (&&-r (stable v) _ (&&-r (stable u) _ g)))

andQ : ∀ {p q v} → (eval p ≡ just 0 → eval q ≡ just 0) → AndE p q v → eval q ≡ just v
andQ k (and0 ep refl) = k ep
andQ k (and1 _ eq)    = eq

andP : ∀ {p q v} → (eval p ≡ just 1 → eval q ≡ just 1) → AndE p q v → eval p ≡ just v
andP k (and0 ep refl) = ep
andP k (and1 ep eq)   = trans ep (cong just (jinj (trans (sym (k ep)) eq)))

orQ : ∀ {p q v} → (eval p ≡ just 1 → eval q ≡ just 1) → OrE p q v → eval q ≡ just v
orQ k (or1 ep refl) = k ep
orQ k (or0 _ eq)    = eq

orP : ∀ {p q v} → (eval p ≡ just 0 → eval q ≡ just v → v ≡ 0) → OrE p q v → eval p ≡ just v
orP k (or1 ep refl) = ep
orP k (or0 ep eq)   = trans ep (cong just (sym (k ep eq)))

-- checks && comparison  is  the comparison
nums1 : ∀ {p q} → numbers-V p q → p ∶ W1 → q ∶ W1 → numbers p q ≡ True → Logic LAnd p q ⊑ q
nums1 (numbers-1 p o u v) tp tq@(tRel tu tv) g = refines λ e →
  andQ (λ ep → nanQ o (onlyF (only-v (ofUV u v) p) tp (proj₂ (nums-g p u v g)) (wvu tu tv) ep)
                      (total-ok u (proj₁ (proj₁ (nums-g p u v g)))) (total-ok v (proj₂ (proj₁ (nums-g p u v g)))))
       (and↓ tp tq e)
nums1 (numbers-2 _ _ eq) _ _ g = noTF (trans (sym g) eq)

-- comparison && checks  is  the comparison
nums2 : ∀ {q p} → numbers-V q p → p ∶ W1 → q ∶ W1 → numbers q p ≡ True → Logic LAnd p q ⊑ p
nums2 (numbers-1 q o u v) tp@(tRel tu tv) tq g = refines λ e →
  andP (λ ep → trueQ o (only-v (ofUV u v) q) tq (proj₂ (nums-g q u v g)) (wvu tu tv) (rel↓ (FpIs o) u v ep))
       (and↓ tp tq e)
nums2 (numbers-2 _ _ eq) _ _ g = noTF (trans (sym g) eq)

lAndNums-ok : ∀ a b n → a ∶ W1 → b ∶ W1 → Logic LAnd a b ⊑ n → Logic LAnd a b ⊑ lAndNums a b n
lAndNums-ok a b n ta tb k =
  if-elim (λ e → Logic LAnd a b ⊑ e) (numbers a b) (λ g → nums1 (numbers-v a b) ta tb g)
    (λ _ → if-elim (λ e → Logic LAnd a b ⊑ e) (numbers b a) (λ g → nums2 (numbers-v b a) ta tb g) (λ _ → k))

-- p || !q, where !p checks q's operands for NaNs  is  !q
orNotR : ∀ {p q np} → numbers-V np q → p ∶ W1 → q ∶ W1 → np ∶ W1 → Not p ⊑ np → numbers np q ≡ True →
         Logic LOr p (Not q) ⊑ Not q
orNotR (numbers-1 np o u v) tp tq@(tRel tu tv) tnp hn g = refines λ e →
  orQ (λ ep → not↑ (nanQ o (onlyF (only-v (ofUV u v) np) tnp (proj₂ (nums-g np u v g)) (wvu tu tv) (run hn (not↑ ep)))
                           (total-ok u (proj₁ (proj₁ (nums-g np u v g)))) (total-ok v (proj₂ (proj₁ (nums-g np u v g))))))
      (or↓ tp (tNot tq) e)
orNotR (numbers-2 _ _ eq) _ _ _ _ g = noTF (trans (sym g) eq)

-- !p || q, where !q checks p's operands for NaNs  is  !p
orNotL : ∀ {p q nq} → numbers-V nq p → p ∶ W1 → q ∶ W1 → nq ∶ W1 → Not q ⊑ nq → numbers nq p ≡ True →
         Logic LOr (Not p) q ⊑ Not p
orNotL (numbers-1 nq o u v) tp@(tRel tu tv) tq tnq hn g = refines λ e →
  orP (λ en eq → neg1 (range M tq eq)
                   (jinj (trans (sym (run hn (not↑ eq)))
                     (trueQ o (only-v (ofUV u v) nq) tnq (proj₂ (nums-g nq u v g)) (wvu tu tv)
                       (rel↓ (FpIs o) u v (notOne tp en))))))
      (or↓ (tNot tp) tq e)
orNotL (numbers-2 _ _ eq) _ _ _ _ g = noTF (trans (sym g) eq)

-- ---------------------------------------------------------------------------
-- Two comparisons in one

orRel′ : ∀ {x y} x' y' {v z} → eval x ≡ eval x' → eval y ≡ eval y' → RelV ULt x y z →
         eval (Logic LOr (Rel ULt x y) (Rel Eq x' y')) ≡ just v → eval (Rel ULe x y) ≡ just v
orRel′ {x} x' y' sx sy (relv a b c ex ey _ _) e =
  same (trans (cong₂ (evL LOr) (relV ULt (widthOf x) ex ey) (relV Eq (widthOf x') (trans (sym sx) ex) (trans (sym sy) ey)))
              (orB (a <ᵇ b) (a ≡ᵇ b)))
       (trans (relV ULe (widthOf x) ex ey) (cong (λ t → just (bool t)) (le-or a b))) e

orRelH : ∀ x y x' y' {v} → eval x ≡ eval x' → eval y ≡ eval y' → Has (eval (Rel ULt x y)) →
         eval (Logic LOr (Rel ULt x y) (Rel Eq x' y')) ≡ just v → eval (Rel ULe x y) ≡ just v
orRelH x y x' y' sx sy (has z ez) e = orRel′ x' y' sx sy (rel↓ ULt x y ez) e

orRel : ∀ x y x' y' → Same x x' → Same y y' → Logic LOr (Rel ULt x y) (Rel Eq x' y') ⊑ Rel ULe x y
orRel x y x' y' (sx , _) (sy , _) = refines λ e → orRelH x y x' y' sx sy (logic-a LOr (eval (Rel Eq x' y')) e) e

lOrRel-ok : ∀ {a b n} → lOrRel-V a b n → Logic LOr a b ⊑ n → Logic LOr a b ⊑ lOrRel a b n
lOrRel-ok (lOrRel-1 x y x' y' n) k =
  if-elim (λ e → Logic LOr (Rel ULt x y) (Rel Eq x' y') ⊑ e)
    (eqE x x' && eqE y y' && eqW (widthOf x) (widthOf x') && eqW (widthOf y) (widthOf y'))
    (λ g → orRel x y x' y' (eqE-ok x x' (&&-l (eqE x x') _ g))
                 (eqE-ok y y' (&&-l (eqE y y') (eqW (widthOf x) (widthOf x') && eqW (widthOf y) (widthOf y'))
                   (&&-r (eqE x x') (eqE y y' && eqW (widthOf x) (widthOf x') && eqW (widthOf y) (widthOf y')) g))))
    (λ _ → k)
lOrRel-ok (lOrRel-2 _ _ _ eq) k = ⊑-≡ eq k

andRel′ : ∀ {x y} x' y' {v z} → eval x ≡ eval x' → eval y ≡ eval y' → RelV UGe x y z →
          eval (Logic LAnd (Rel UGe x y) (Rel Ne x' y')) ≡ just v → eval (Rel UGt x y) ≡ just v
andRel′ {x} x' y' sx sy (relv a b c ex ey _ _) e =
  same (trans (cong₂ (evL LAnd) (relV UGe (widthOf x) ex ey) (relV Ne (widthOf x') (trans (sym sx) ex) (trans (sym sy) ey)))
              (andB (b <ᵇ suc a) (not (a ≡ᵇ b))))
       (trans (relV UGt (widthOf x) ex ey) (cong (λ t → just (bool t)) (sym (ge-ne a b)))) e

andRelH : ∀ x y x' y' {v} → eval x ≡ eval x' → eval y ≡ eval y' → Has (eval (Rel UGe x y)) →
          eval (Logic LAnd (Rel UGe x y) (Rel Ne x' y')) ≡ just v → eval (Rel UGt x y) ≡ just v
andRelH x y x' y' sx sy (has z ez) e = andRel′ x' y' sx sy (rel↓ UGe x y ez) e

andRel : ∀ x y x' y' → Same x x' → Same y y' → Logic LAnd (Rel UGe x y) (Rel Ne x' y') ⊑ Rel UGt x y
andRel x y x' y' (sx , _) (sy , _) = refines λ e → andRelH x y x' y' sx sy (logic-a LAnd (eval (Rel Ne x' y')) e) e

lAndRel-ok : ∀ {a b n} → lAndRel-V a b n → Logic LAnd a b ⊑ n → Logic LAnd a b ⊑ lAndRel a b n
lAndRel-ok (lAndRel-1 x y x' y' n) k =
  if-elim (λ e → Logic LAnd (Rel UGe x y) (Rel Ne x' y') ⊑ e)
    (eqE x x' && eqE y y' && eqW (widthOf x) (widthOf x') && eqW (widthOf y) (widthOf y'))
    (λ g → andRel x y x' y' (eqE-ok x x' (&&-l (eqE x x') _ g))
                 (eqE-ok y y' (&&-l (eqE y y') (eqW (widthOf x) (widthOf x') && eqW (widthOf y) (widthOf y'))
                   (&&-r (eqE x x') (eqE y y' && eqW (widthOf x) (widthOf x') && eqW (widthOf y) (widthOf y')) g))))
    (λ _ → k)
lAndRel-ok (lAndRel-2 _ _ _ eq) k = ⊑-≡ eq k

-- ---------------------------------------------------------------------------
-- notE and logicE, and the rules that call them

mutual
  notE-ok : ∀ f a → a ∶ W1 → Not a ⊑ notE f a
  notE-ok f a ta = notE-O f (notE-v f a) ta

  notE-O : ∀ f {a} → notE-V f a → a ∶ W1 → Not a ⊑ notE f a
  notE-O f (notE-1 _ o x y) _ = notRel-ok o x y
  notE-O f (notE-2 _ x) (tNot tx) = notNot tx
  notE-O f (notE-3 _ o x y) (tLogic tx ty) =
    if-elim (λ e → Not (Logic o x y) ⊑ e) (isRel x && isRel y) (λ _ → notLogic-ok f o x y tx ty) (λ _ → ⊑-refl)
  notE-O f (notE-4 _ a eq) _ = ⊑-≡ eq ⊑-refl

  notLogic-ok : ∀ f o x y → x ∶ W1 → y ∶ W1 → Not (Logic o x y) ⊑ notLogic f o x y
  notLogic-ok Done     o    x y tx ty = ⊑-refl
  notLogic-ok (More f) LAnd x y tx ty =
    ⊑-trans (dmAnd tx ty (notE-ok f x tx) (notE-ok f y ty))
            (logicE-ok f LOr (notE f x) (notE f y) (notE-t f x tx) (notE-t f y ty))
  notLogic-ok (More f) LOr  x y tx ty =
    ⊑-trans (dmOr tx ty (notE-ok f x tx) (notE-ok f y ty))
            (logicE-ok f LAnd (notE f x) (notE f y) (notE-t f x tx) (notE-t f y ty))

  logicE-ok : ∀ f o a b → a ∶ W1 → b ∶ W1 → Logic o a b ⊑ logicE f o a b
  logicE-ok f LAnd a b ta tb =
    lAndK0-ok a b _ ta (λ h → lAndK-ok a b _ ta tb h (lAndK1-ok a b _ ta tb
      (lAndAbsR-ok f (lAndAbsR-v f a b _) ta tb (lAndAbsL-ok f (lAndAbsL-v f a b _) ta tb
      (lAndNums-ok a b _ ta tb (lAndRel-ok (lAndRel-v a b _) ⊑-refl))))))
  logicE-ok f LOr a b ta tb =
    lOrK0-ok a b _ ta tb (λ h → lOrK-ok a b _ ta tb h (lOrK0R-ok a b _ ta tb
      (lOrAbsR-ok f (lOrAbsR-v f a b _) ta tb (lOrAbsL-ok f (lOrAbsL-v f a b _) ta tb
      (lOrNotR-ok f (lOrNotR-v f a b _) ta tb (lOrNotL-ok f (lOrNotL-v f a b _) ta tb
      (lOrRel-ok (lOrRel-v a b _) ⊑-refl)))))))

  lAndAbsR-ok : ∀ f {a b n} → lAndAbsR-V f a b n → a ∶ W1 → b ∶ W1 → Logic LAnd a b ⊑ n →
                Logic LAnd a b ⊑ lAndAbsR f a b n
  lAndAbsR-ok f (lAndAbsR-1 _ p q r n) tp (tLogic tq tr) k =
    if-elim (λ e → Logic LAnd p (Logic LOr q r) ⊑ e) (stable p && eqE r (notE f p))
      (λ g → ⊑-trans (andAbsR1 tp tq tr (neg-of (eqE-ok r (notE f p) (&&-r _ _ g)) (notE-ok f p tp)))
                     (logicE-ok f LAnd p q tp tq))
      (λ _ → if-elim (λ e → Logic LAnd p (Logic LOr q r) ⊑ e) (stable p && eqE q (notE f p))
        (λ g → ⊑-trans (andAbsR2 tp tq tr (neg-of (eqE-ok q (notE f p) (&&-r _ _ g)) (notE-ok f p tp)))
                       (logicE-ok f LAnd p r tp tr))
        (λ _ → k))
  lAndAbsR-ok f (lAndAbsR-2 _ _ _ _ eq) _ _ k = ⊑-≡ eq k

  lAndAbsL-ok : ∀ f {a b n} → lAndAbsL-V f a b n → a ∶ W1 → b ∶ W1 → Logic LAnd a b ⊑ n →
                Logic LAnd a b ⊑ lAndAbsL f a b n
  lAndAbsL-ok f (lAndAbsL-1 _ q r p n) (tLogic tq tr) tp k =
    if-elim (λ e → Logic LAnd (Logic LOr q r) p ⊑ e) (stable p && eqE r (notE f p))
      (λ g → ⊑-trans (andAbsL1 tp tq tr (neg-of (eqE-ok r (notE f p) (&&-r _ _ g)) (notE-ok f p tp)))
                     (logicE-ok f LAnd q p tq tp))
      (λ _ → if-elim (λ e → Logic LAnd (Logic LOr q r) p ⊑ e) (stable p && total p && eqE q (notE f p))
        (λ g → ⊑-trans (andAbsL2 tp tq tr (neg-of (eqE-ok q (notE f p) (proj₂ (&&-3 (stable p) (total p) (eqE q (notE f p)) g)))
                                                  (notE-ok f p tp))
                                (total-ok p (proj₂ (proj₁ (&&-3 (stable p) (total p) (eqE q (notE f p)) g)))))
                       (logicE-ok f LAnd p r tp tr))
        (λ _ → k))
  lAndAbsL-ok f (lAndAbsL-2 _ _ _ _ eq) _ _ k = ⊑-≡ eq k

  lOrAbsR-ok : ∀ f {a b n} → lOrAbsR-V f a b n → a ∶ W1 → b ∶ W1 → Logic LOr a b ⊑ n →
               Logic LOr a b ⊑ lOrAbsR f a b n
  lOrAbsR-ok f (lOrAbsR-1 _ p q r n) tp (tLogic tq tr) k =
    if-elim (λ e → Logic LOr p (Logic LAnd q r) ⊑ e) (stable p && eqE r (notE f p))
      (λ g → ⊑-trans (orAbsR1 tp tq tr (neg-of (eqE-ok r (notE f p) (&&-r _ _ g)) (notE-ok f p tp)))
                     (logicE-ok f LOr p q tp tq))
      (λ _ → if-elim (λ e → Logic LOr p (Logic LAnd q r) ⊑ e) (stable p && eqE q (notE f p))
        (λ g → ⊑-trans (orAbsR2 tp tq tr (neg-of (eqE-ok q (notE f p) (&&-r _ _ g)) (notE-ok f p tp)))
                       (logicE-ok f LOr p r tp tr))
        (λ _ → k))
  lOrAbsR-ok f (lOrAbsR-2 _ _ _ _ eq) _ _ k = ⊑-≡ eq k

  lOrAbsL-ok : ∀ f {a b n} → lOrAbsL-V f a b n → a ∶ W1 → b ∶ W1 → Logic LOr a b ⊑ n →
               Logic LOr a b ⊑ lOrAbsL f a b n
  lOrAbsL-ok f (lOrAbsL-1 _ q r p n) (tLogic tq tr) tp k =
    if-elim (λ e → Logic LOr (Logic LAnd q r) p ⊑ e) (stable p && eqE r (notE f p))
      (λ g → ⊑-trans (orAbsL1 tp tq tr (neg-of (eqE-ok r (notE f p) (&&-r _ _ g)) (notE-ok f p tp)))
                     (logicE-ok f LOr q p tq tp))
      (λ _ → if-elim (λ e → Logic LOr (Logic LAnd q r) p ⊑ e) (stable p && total p && eqE q (notE f p))
        (λ g → ⊑-trans (orAbsL2 tp tq tr (neg-of (eqE-ok q (notE f p) (proj₂ (&&-3 (stable p) (total p) (eqE q (notE f p)) g)))
                                                  (notE-ok f p tp))
                                (total-ok p (proj₂ (proj₁ (&&-3 (stable p) (total p) (eqE q (notE f p)) g)))))
                       (logicE-ok f LOr p r tp tr))
        (λ _ → k))
  lOrAbsL-ok f (lOrAbsL-2 _ _ _ _ eq) _ _ k = ⊑-≡ eq k

  lOrNotR-ok : ∀ f {a b n} → lOrNotR-V f a b n → a ∶ W1 → b ∶ W1 → Logic LOr a b ⊑ n →
               Logic LOr a b ⊑ lOrNotR f a b n
  lOrNotR-ok f (lOrNotR-1 _ p q n) tp (tNot tq) k =
    if-elim (λ e → Logic LOr p (Not q) ⊑ e) (numbers (notE f p) q)
      (λ g → orNotR (numbers-v (notE f p) q) tp tq (notE-t f p tp) (notE-ok f p tp) g) (λ _ → k)
  lOrNotR-ok f (lOrNotR-2 _ _ _ _ eq) _ _ k = ⊑-≡ eq k

  lOrNotL-ok : ∀ f {a b n} → lOrNotL-V f a b n → a ∶ W1 → b ∶ W1 → Logic LOr a b ⊑ n →
               Logic LOr a b ⊑ lOrNotL f a b n
  lOrNotL-ok f (lOrNotL-1 _ p q n) (tNot tp) tq k =
    if-elim (λ e → Logic LOr (Not p) q ⊑ e) (numbers (notE f q) p)
      (λ g → orNotL (numbers-v (notE f q) p) tp tq (notE-t f q tq) (notE-ok f q tq) g) (λ _ → k)
  lOrNotL-ok f (lOrNotL-2 _ _ _ _ eq) _ _ k = ⊑-≡ eq k
