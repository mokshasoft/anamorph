-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it imports Anamorph.IR.Simplify; formal/check.sh refuses
-- what --safe would.)
--
-- What the value proofs of the simplifier stand on (plan 0.16, section 2):
-- e ⊑ e', e' has every value e has; putting an evaluation together from
-- its operands'; the guards of the rules (isK, eqE) said as values.
open import Anamorph.IR.Eval using (Machine)

module Anamorph.IR.Simplify.Value.Base (M : Machine) where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Bool.Base using (T) renaming (if_then_else_ to bif_then_else_)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Data.Maybe.Base as DM
open import Data.Maybe.Base using (just; nothing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _^_; _≡ᵇ_; s≤s; z≤n)
open import Data.Nat.Properties using (≡ᵇ⇒≡)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; subst; sym; trans)

open import Haskell.Prim using (Bool; True; False; if_then_else_)
open import Haskell.Prim.Bool using (_&&_)
open import Haskell.Prim.Eq using (_==_)
open import Haskell.Prim.Integer using (iNumberInteger)
open import Haskell.Law.Eq.Def using (equality)
open import Haskell.Law.Eq.Instances using (iLawfulEqList; iLawfulEqChar)

open import Anamorph.IR.Expr
open import Anamorph.IR.Equal
open import Anamorph.IR.Equal.Views
open import Anamorph.IR.Typing
open import Anamorph.IR.Eval using (module Meaning)
open import Anamorph.IR.EvalI.Model using (mod2I-okW)
open import Anamorph.IR.Range using (widthOf-sound; range)
open import Anamorph.IR.Simplify using (cnst; kOf; isK)
open import Anamorph.IR.Simplify.Views using (isK-V; isK-1; isK-2; isK-v)
open import Anamorph.IR.Simplify.Typing using (&&-l; &&-r; eqW-sound)
open import Anamorph.Prim using (eqI)
import Anamorph.Word
open import Anamorph.Word using (mod2)
open import Anamorph.Word.Laws using (mod2-id)
open import Anamorph.Word.Arith using (mod2-mod2)

open Meaning M

-- ---------------------------------------------------------------------------
-- Small things

noTF : ∀ {A : Set} → True ≡ False → A
noTF ()

-- a Boolean that is not False
notF : ∀ {b} → (b ≡ False → True ≡ False) → b ≡ True
notF {True}  _ = refl
notF {False} k = noTF (k refl)

-- agda2hs's if (dependent: each branch knows the condition), by cases
if-elim : ∀ {A : Set} (P : A → Set) (g : Bool) {x y : A} →
          (g ≡ True → P x) → (g ≡ False → P y) → P (if g then x else y)
if-elim P True  t _ = t refl
if-elim P False _ e = e refl

-- the branch taken
if-T : ∀ {A : Set} {g : Bool} {x y : A} → g ≡ True → (if g then x else y) ≡ x
if-T {g = True} _ = refl

if-F : ∀ {A : Set} {g : Bool} {x y : A} → g ≡ False → (if g then x else y) ≡ y
if-F {g = False} _ = refl

&&-3 : ∀ a b c → (a && b && c) ≡ True → (a ≡ True × b ≡ True) × c ≡ True
&&-3 a b c p = (&&-l a _ p , &&-l b c (&&-r a _ p)) , &&-r b c (&&-r a _ p)

-- ---------------------------------------------------------------------------
-- Refinement

-- | e' has every value e has.
-- (A record, not a function: a lemma's implicit expressions are then
-- found from it, where under eval they are not.)
record _⊑_ (e e' : Expr) : Set where
  constructor refines
  field run : ∀ {v} → eval e ≡ just v → eval e' ≡ just v
open _⊑_ public

⊑-refl : ∀ {e} → e ⊑ e
⊑-refl = refines (λ p → p)

⊑-trans : ∀ {a b c} → a ⊑ b → b ⊑ c → a ⊑ c
⊑-trans ab bc = refines (λ p → run bc (run ab p))

-- (of a rule that gives what the rules after it give)
⊑-≡ : ∀ {e n r} → r ≡ n → e ⊑ n → e ⊑ r
⊑-≡ {e} eq k = refines (λ p → trans (cong eval eq) (run k p))

-- ---------------------------------------------------------------------------
-- Evaluations: taken apart, put together

bind≡ : ∀ {A B : Set} {m : DM.Maybe A} {x} → m ≡ just x → (f : A → DM.Maybe B) → (m DM.>>= f) ≡ f x
bind≡ refl f = refl

map≡ : ∀ {A B : Set} {m : DM.Maybe A} {x} → m ≡ just x → (f : A → B) → DM.map f m ≡ just (f x)
map≡ refl f = refl

-- | What evaluated, and to what: the parts of an evaluation.
data Bind {A : Set} (m : DM.Maybe A) (P : A → Set) : Set where
  got : ∀ x → m ≡ just x → P x → Bind m P

bind↓ : ∀ {A B : Set} (m : DM.Maybe A) (f : A → DM.Maybe B) {r} → (m DM.>>= f) ≡ just r → Bind m (λ x → f x ≡ just r)
bind↓ (just x) f p = got x refl p

map↓ : ∀ {A B : Set} (f : A → B) (m : DM.Maybe A) {r} → DM.map f m ≡ just r → Bind m (λ x → f x ≡ r)
map↓ f (just x) refl = got x refl refl

-- | A binary node: its operands' values, and the operator's.
data BinE (o : BinOp) (w : W) (a b : Expr) (v : ℕ) : Set where
  binE : ∀ x y → eval a ≡ just x → eval b ≡ just y → binOp o (bits w) x y ≡ just v → BinE o w a b v

binE↓″ : ∀ {o w a b v x} → a ∶ w → eval a ≡ just x →
         Bind (eval b) (λ y → binOp o (bits (widthOf a)) x y ≡ just v) → BinE o w a b v
binE↓″ {o} {x = x} ta ea (got y eb op) = binE x y ea eb (subst (λ u → binOp o (bits u) x y ≡ just _) (widthOf-sound ta) op)

binE↓′ : ∀ {o w a b v} → a ∶ w →
         Bind (eval a) (λ x → (eval b DM.>>= λ y → binOp o (bits (widthOf a)) x y) ≡ just v) → BinE o w a b v
binE↓′ {b = b} ta (got x ea rest) = binE↓″ ta ea (bind↓ (eval b) _ rest)

binE↓ : ∀ {o w a b v} → a ∶ w → eval (Bin o a b) ≡ just v → BinE o w a b v
binE↓ {a = a} ta p = binE↓′ ta (bind↓ (eval a) _ p)

binE↑ : ∀ {o w a b x y v} → a ∶ w → eval a ≡ just x → eval b ≡ just y → binOp o (bits w) x y ≡ just v →
        eval (Bin o a b) ≡ just v
binE↑ {o} {w} {a} {b} {x} {y} ta ea eb op =
  trans (bind≡ ea _) (trans (bind≡ eb _) (trans (cong (λ u → binOp o (bits u) x y) (widthOf-sound ta)) op))

-- | A shift: its operand's value, and its count's.
data ShE (o : ShOp) (w : W) (a c : Expr) (v : ℕ) : Set where
  shE : ∀ x k → eval a ≡ just x → eval c ≡ just k → shOp o (bits w) x k ≡ v → ShE o w a c v

shE↓″ : ∀ {o w a c v x} → a ∶ w → eval a ≡ just x →
        Bind (eval c) (λ k → shOp o (bits (widthOf a)) x k ≡ v) → ShE o w a c v
shE↓″ {o} {x = x} ta ea (got k ec op) = shE x k ea ec (subst (λ u → shOp o (bits u) x k ≡ _) (widthOf-sound ta) op)

shE↓′ : ∀ {o w a c v} → a ∶ w →
        Bind (eval a) (λ x → DM.map (shOp o (bits (widthOf a)) x) (eval c) ≡ just v) → ShE o w a c v
shE↓′ {o} {a = a} {c} ta (got x ea rest) = shE↓″ ta ea (map↓ (shOp o (bits (widthOf a)) x) (eval c) rest)

shE↓ : ∀ {o w a c v} → a ∶ w → eval (Shift o a c) ≡ just v → ShE o w a c v
shE↓ {a = a} ta p = shE↓′ ta (bind↓ (eval a) _ p)

shE↑ : ∀ {o w a c x k} → a ∶ w → eval a ≡ just x → eval c ≡ just k →
       eval (Shift o a c) ≡ just (shOp o (bits w) x k)
shE↑ {o} {w} {a} {c} {x} {k} ta ea ec =
  trans (bind≡ ea _) (trans (map≡ ec _) (cong (λ u → just (shOp o (bits u) x k)) (widthOf-sound ta)))

-- ---------------------------------------------------------------------------
-- Constants

constE : ∀ {w n} → n < 2 ^ bits w → eval (Const w (+ n)) ≡ just n
constE {w} lt = cong just (mod2-id (bits w) lt)

cnstE : ∀ w k → eval (cnst w k) ≡ just (mod2 (bits w) k)
cnstE w k = trans (cong (λ z → just (mod2 (bits w) z)) (mod2I-okW w k)) (cong just (mod2-mod2 (bits w) k))

kOfE : ∀ {x w} k → x ∶ w → eval (kOf x k) ≡ just (mod2 (bits w) k)
kOfE {x} k tx = subst (λ u → eval (cnst (widthOf x) k) ≡ just (mod2 (bits u) k)) (widthOf-sound tx) (cnstE (widthOf x) k)

-- | isK n e: e is the constant n.
isK-E′ : ∀ {e w} n → isK-V (+ n) e → e ∶ w → isK (+ n) e ≡ True → eval e ≡ just n
isK-E′ n (isK-1 _ w _) (tConst {n = m} lt) p = trans (constE {w} lt) (cong just (≡ᵇ⇒≡ m n (subst T (sym p) tt)))
isK-E′ n (isK-2 _ _ eq) _ p = noTF (trans (sym p) eq)

isK-E : ∀ {e w} n → e ∶ w → isK (+ n) e ≡ True → eval e ≡ just n
isK-E {e} n te p = isK-E′ n (isK-v (+ n) e) te p

-- ---------------------------------------------------------------------------
-- One bit

bool-nz : ∀ {x} → x < 2 → bool (nonzero x) ≡ x
bool-nz {zero}        _ = refl
bool-nz {suc zero}    _ = refl
bool-nz {suc (suc _)} (s≤s (s≤s ()))

-- (a one-bit value is 0 or 1)
bit-cases : ∀ (P : ℕ → Set) {x} → x < 2 → P 0 → P 1 → P x
bit-cases P {zero}        _ p0 _  = p0
bit-cases P {suc zero}    _ _  p1 = p1
bit-cases P {suc (suc _)} (s≤s (s≤s ())) _ _

-- ---------------------------------------------------------------------------
-- eqE: the same value, at the same width

Same : Expr → Expr → Set
Same a b = eval a ≡ eval b × widthOf a ≡ widthOf b

eqI-ok : ∀ a b → eqI a b ≡ True → a ≡ b
eqI-ok (+ m)    (+ n)    p = cong +_ (≡ᵇ⇒≡ m n (subst T (sym p) tt))
eqI-ok -[1+ m ] -[1+ n ] p = cong -[1+_] (≡ᵇ⇒≡ m n (subst T (sym p) tt))
eqI-ok (+ _)    -[1+ _ ] ()
eqI-ok -[1+ _ ] (+ _)    ()

eqFpOp-ok : ∀ {a b} → eqFpOp-V a b → eqFpOp a b ≡ True → a ≡ b
eqFpOp-ok eqFpOp-1 _ = refl
eqFpOp-ok eqFpOp-2 _ = refl
eqFpOp-ok eqFpOp-3 _ = refl
eqFpOp-ok eqFpOp-4 _ = refl
eqFpOp-ok (eqFpOp-5 _ _ eq) p = noTF (trans (sym p) eq)

eqFpRel-ok : ∀ {a b} → eqFpRel-V a b → eqFpRel a b ≡ True → a ≡ b
eqFpRel-ok eqFpRel-1 _ = refl
eqFpRel-ok eqFpRel-2 _ = refl
eqFpRel-ok eqFpRel-3 _ = refl
eqFpRel-ok (eqFpRel-4 _ _ eq) p = noTF (trans (sym p) eq)

eqFpFun-ok : ∀ {a b} → eqFpFun-V a b → eqFpFun a b ≡ True → a ≡ b
eqFpFun-ok eqFpFun-1 _ = refl
eqFpFun-ok eqFpFun-2 _ = refl
eqFpFun-ok eqFpFun-3 _ = refl
eqFpFun-ok eqFpFun-4 _ = refl
eqFpFun-ok eqFpFun-5 _ = refl
eqFpFun-ok eqFpFun-6 _ = refl
eqFpFun-ok eqFpFun-7 _ = refl
eqFpFun-ok eqFpFun-8 _ = refl
eqFpFun-ok eqFpFun-9 _ = refl
eqFpFun-ok eqFpFun-10 _ = refl
eqFpFun-ok eqFpFun-11 _ = refl
eqFpFun-ok eqFpFun-12 _ = refl
eqFpFun-ok (eqFpFun-13 _ _ eq) p = noTF (trans (sym p) eq)

eqBinOp-ok : ∀ {a b} → eqBinOp-V a b → eqBinOp a b ≡ True → a ≡ b
eqBinOp-ok eqBinOp-1 _ = refl
eqBinOp-ok eqBinOp-2 _ = refl
eqBinOp-ok eqBinOp-3 _ = refl
eqBinOp-ok eqBinOp-4 _ = refl
eqBinOp-ok eqBinOp-5 _ = refl
eqBinOp-ok eqBinOp-6 _ = refl
eqBinOp-ok eqBinOp-7 _ = refl
eqBinOp-ok eqBinOp-8 _ = refl
eqBinOp-ok eqBinOp-9 _ = refl
eqBinOp-ok eqBinOp-10 _ = refl
eqBinOp-ok eqBinOp-11 _ = refl
eqBinOp-ok eqBinOp-12 _ = refl
eqBinOp-ok (eqBinOp-13 a b) p = cong Fp (eqFpOp-ok (eqFpOp-v a b) p)
eqBinOp-ok (eqBinOp-14 _ _ eq) p = noTF (trans (sym p) eq)

eqShOp-ok : ∀ {a b} → eqShOp-V a b → eqShOp a b ≡ True → a ≡ b
eqShOp-ok eqShOp-1 _ = refl
eqShOp-ok eqShOp-2 _ = refl
eqShOp-ok eqShOp-3 _ = refl
eqShOp-ok (eqShOp-4 _ _ eq) p = noTF (trans (sym p) eq)

eqRelOp-ok : ∀ {a b} → eqRelOp-V a b → eqRelOp a b ≡ True → a ≡ b
eqRelOp-ok eqRelOp-1 _ = refl
eqRelOp-ok eqRelOp-2 _ = refl
eqRelOp-ok eqRelOp-3 _ = refl
eqRelOp-ok eqRelOp-4 _ = refl
eqRelOp-ok eqRelOp-5 _ = refl
eqRelOp-ok eqRelOp-6 _ = refl
eqRelOp-ok eqRelOp-7 _ = refl
eqRelOp-ok eqRelOp-8 _ = refl
eqRelOp-ok eqRelOp-9 _ = refl
eqRelOp-ok eqRelOp-10 _ = refl
eqRelOp-ok (eqRelOp-11 a b) p = cong FpIs (eqFpRel-ok (eqFpRel-v a b) p)
eqRelOp-ok (eqRelOp-12 _ _ eq) p = noTF (trans (sym p) eq)

eqLogOp-ok : ∀ {a b} → eqLogOp-V a b → eqLogOp a b ≡ True → a ≡ b
eqLogOp-ok eqLogOp-1 _ = refl
eqLogOp-ok eqLogOp-2 _ = refl
eqLogOp-ok (eqLogOp-3 _ _ eq) p = noTF (trans (sym p) eq)

eqUnOp-ok : ∀ {a b} → eqUnOp-V a b → eqUnOp a b ≡ True → a ≡ b
eqUnOp-ok eqUnOp-1 _ = refl
eqUnOp-ok eqUnOp-2 _ = refl
eqUnOp-ok eqUnOp-3 _ = refl
eqUnOp-ok eqUnOp-4 _ = refl
eqUnOp-ok eqUnOp-5 _ = refl
eqUnOp-ok eqUnOp-6 _ = refl
eqUnOp-ok (eqUnOp-7 a b) p = cong FpTo (eqFpFun-ok (eqFpFun-v a b) p)
eqUnOp-ok (eqUnOp-8 _ _ eq) p = noTF (trans (sym p) eq)

-- the evaluation of each node, a function of its parts
evB : BinOp → W → DM.Maybe ℕ → DM.Maybe ℕ → DM.Maybe ℕ
evB o w ma mb = ma DM.>>= λ x → mb DM.>>= λ y → binOp o (bits w) x y

evS : ShOp → W → DM.Maybe ℕ → DM.Maybe ℕ → DM.Maybe ℕ
evS o w ma mc = ma DM.>>= λ x → DM.map (shOp o (bits w) x) mc

evR : RelOp → W → DM.Maybe ℕ → DM.Maybe ℕ → DM.Maybe ℕ
evR o w ma mb = ma DM.>>= λ x → mb DM.>>= λ y → DM.map bool (relOp o (bits w) x y)

evL : LogOp → DM.Maybe ℕ → DM.Maybe ℕ → DM.Maybe ℕ
evL LAnd ma mb = ma DM.>>= λ x → bif nonzero x then DM.map (λ y → bool (nonzero y)) mb else just 0
evL LOr  ma mb = ma DM.>>= λ x → bif nonzero x then just 1 else DM.map (λ y → bool (nonzero y)) mb

evalLogic : ∀ o a b → eval (Logic o a b) ≡ evL o (eval a) (eval b)
evalLogic LAnd a b = refl
evalLogic LOr  a b = refl

evU : UnOp → W → DM.Maybe ℕ → DM.Maybe ℕ
evU o w ma = ma DM.>>= unOp o (bits w)

evSel : DM.Maybe ℕ → DM.Maybe ℕ → DM.Maybe ℕ → DM.Maybe ℕ
evSel mc ma mb = mc DM.>>= λ v → bif nonzero v then ma else mb

cong₄ : ∀ {A B C D E : Set} (f : A → B → C → D → E) {a a' b b' c c' d d'} →
        a ≡ a' → b ≡ b' → c ≡ c' → d ≡ d' → f a b c d ≡ f a' b' c' d'
cong₄ f refl refl refl refl = refl

cong₃ : ∀ {A B C D : Set} (f : A → B → C → D) {a a' b b' c c'} →
        a ≡ a' → b ≡ b' → c ≡ c' → f a b c ≡ f a' b' c'
cong₃ f refl refl refl = refl

-- | The shape of an expression: what a proof recurses on, where the
-- expression is only an index of a view.
data Tree : Expr → Set where
  τConst : ∀ {w k} → Tree (Const w k)
  τReg   : ∀ {r} → Tree (RegE r)
  τMem   : ∀ {w a} → Tree a → Tree (MemE w a)
  τBin   : ∀ {o a b} → Tree a → Tree b → Tree (Bin o a b)
  τShift : ∀ {o a c} → Tree a → Tree c → Tree (Shift o a c)
  τRel   : ∀ {o a b} → Tree a → Tree b → Tree (Rel o a b)
  τLogic : ∀ {o a b} → Tree a → Tree b → Tree (Logic o a b)
  τNot   : ∀ {a} → Tree a → Tree (Not a)
  τUn    : ∀ {o a} → Tree a → Tree (Un o a)
  τZExt  : ∀ {w a} → Tree a → Tree (ZExt w a)
  τSExt  : ∀ {w a} → Tree a → Tree (SExt w a)
  τTrunc : ∀ {w a} → Tree a → Tree (Trunc w a)
  τSel   : ∀ {c a b} → Tree c → Tree a → Tree b → Tree (Sel c a b)
  τUnk   : ∀ {w s} → Tree (Unk w s)

tree : ∀ e → Tree e
tree (Const _ _)   = τConst
tree (RegE _)      = τReg
tree (MemE _ a)    = τMem (tree a)
tree (Bin _ a b)   = τBin (tree a) (tree b)
tree (Shift _ a c) = τShift (tree a) (tree c)
tree (Rel _ a b)   = τRel (tree a) (tree b)
tree (Logic _ a b) = τLogic (tree a) (tree b)
tree (Not a)       = τNot (tree a)
tree (Un _ a)      = τUn (tree a)
tree (ZExt _ a)    = τZExt (tree a)
tree (SExt _ a)    = τSExt (tree a)
tree (Trunc _ a)   = τTrunc (tree a)
tree (Sel c a b)   = τSel (tree c) (tree a) (tree b)
tree (Unk _ _)     = τUnk

-- three conditions, each said
And3 : Bool → Bool → Bool → Set
And3 a b c = (a ≡ True × b ≡ True) × c ≡ True

eqEk9 : ∀ {a b} → Tree a → ∀ o p′ → eqUnOp o p′ ≡ True → Same a b → Same (Un o a) (Un p′ b)
eqEk9 _ o p′ ko (ev , wd) = cong₃ evU (eqUnOp-ok (eqUnOp-v o p′) ko) wd ev , wd

eqEk11 : ∀ {a b} w v → w ≡ v → Same a b → Same (SExt w a) (SExt v b)
eqEk11 w v wv (ev , wd) = cong₃ (λ u t m → DM.map (Anamorph.Word.sext (bits u) (bits t)) m) wd wv ev , wv

eqEk12 : ∀ {a b} w v → w ≡ v → Same a b → Same (Trunc w a) (Trunc v b)
eqEk12 w v wv (ev , wd) = cong₃ (λ u t m → DM.map (Anamorph.Word.trunc (bits u) (bits t)) m) wd wv ev , wv

-- | eqE a b: a and b have one value, and one width.
mutual
  eqE-ok′ : ∀ {a b} → Tree a → eqE-V a b → eqE a b ≡ True → Same a b
  eqE-ok′ _ (eqE-1 w a v b) p =
    cong₂ (λ u k → just (mod2 (bits u) k)) (eqW-sound w v (&&-r (eqI a b) _ p)) (eqI-ok a b (&&-l (eqI a b) _ p))
    , eqW-sound w v (&&-r (eqI a b) _ p)
  eqE-ok′ _ (eqE-2 r s) p =
    cong₂ (λ u n → just (mod2 (bits u) (Machine.reg M n)))
          (eqW-sound (regW r) (regW s) (&&-r (regName r == regName s) _ p))
          (equality (regName r) (regName s) (&&-l (regName r == regName s) _ p))
    , eqW-sound (regW r) (regW s) (&&-r (regName r == regName s) _ p)
  eqE-ok′ (τMem ta) (eqE-3 w a v b) p =
    cong₂ (λ u m → DM.map (λ x → mod2 (bits u) (load (bits u) x)) m)
          (eqW-sound w v (&&-r (eqE a b) _ p)) (proj₁ (eqE-ok′ ta (eqE-v a b) (&&-l (eqE a b) _ p)))
    , eqW-sound w v (&&-r (eqE a b) _ p)
  eqE-ok′ (τBin ta tb) (eqE-4 o a b p′ a′ b′) q = eqEk4 ta tb o p′ (&&-3 (eqBinOp o p′) (eqE a a′) (eqE b b′) q)
  eqE-ok′ (τShift ta tb) (eqE-5 o a b p′ a′ b′) q = eqEk5 ta tb o p′ (&&-3 (eqShOp o p′) (eqE a a′) (eqE b b′) q)
  eqE-ok′ (τRel ta tb) (eqE-6 o a b p′ a′ b′) q = eqEk6 ta tb o p′ (&&-3 (eqRelOp o p′) (eqE a a′) (eqE b b′) q)
  eqE-ok′ (τLogic ta tb) (eqE-7 o a b p′ a′ b′) q = eqEk7 ta tb o p′ (&&-3 (eqLogOp o p′) (eqE a a′) (eqE b b′) q)
  eqE-ok′ (τNot ta) (eqE-8 a b) p = cong (DM.map (λ x → bool (x ≡ᵇ 0))) (proj₁ (eqE-ok′ ta (eqE-v a b) p)) , refl
  eqE-ok′ (τUn ta) (eqE-9 o a p′ b) q = eqEk9 {a} {b} ta o p′ (&&-l (eqUnOp o p′) _ q) (eqE-ok′ ta (eqE-v a b) (&&-r (eqUnOp o p′) _ q))
  eqE-ok′ (τZExt ta) (eqE-10 w a v b) p =
    proj₁ (eqE-ok′ ta (eqE-v a b) (&&-l (eqE a b) _ p)) , eqW-sound w v (&&-r (eqE a b) _ p)
  eqE-ok′ (τSExt ta) (eqE-11 w a v b) p =
    eqEk11 {a} {b} w v (eqW-sound w v (&&-r (eqE a b) _ p)) (eqE-ok′ ta (eqE-v a b) (&&-l (eqE a b) _ p))
  eqE-ok′ (τTrunc ta) (eqE-12 w a v b) p =
    eqEk12 {a} {b} w v (eqW-sound w v (&&-r (eqE a b) _ p)) (eqE-ok′ ta (eqE-v a b) (&&-l (eqE a b) _ p))
  eqE-ok′ (τSel tc ta tb) (eqE-13 c a b c′ a′ b′) q = eqEk13 tc ta tb (&&-3 (eqE c c′) (eqE a a′) (eqE b b′) q)
  eqE-ok′ _ (eqE-14 w s v t) p = refl , eqW-sound w v (&&-r (s == t) _ p)
  eqE-ok′ _ (eqE-15 _ _ eq) p = noTF (trans (sym p) eq)

  eqEk4 : ∀ {a b a′ b′} → Tree a → Tree b → ∀ o p′ → And3 (eqBinOp o p′) (eqE a a′) (eqE b b′) →
          Same (Bin o a b) (Bin p′ a′ b′)
  eqEk4 {a} {b} {a′} {b′} ta tb o p′ ((ko , ka) , kb) =
    cong₄ evB (eqBinOp-ok (eqBinOp-v o p′) ko) (proj₂ (eqE-ok′ ta (eqE-v a a′) ka))
          (proj₁ (eqE-ok′ ta (eqE-v a a′) ka)) (proj₁ (eqE-ok′ tb (eqE-v b b′) kb))
    , proj₂ (eqE-ok′ ta (eqE-v a a′) ka)

  eqEk5 : ∀ {a b a′ b′} → Tree a → Tree b → ∀ o p′ → And3 (eqShOp o p′) (eqE a a′) (eqE b b′) →
          Same (Shift o a b) (Shift p′ a′ b′)
  eqEk5 {a} {b} {a′} {b′} ta tb o p′ ((ko , ka) , kb) =
    cong₄ evS (eqShOp-ok (eqShOp-v o p′) ko) (proj₂ (eqE-ok′ ta (eqE-v a a′) ka))
          (proj₁ (eqE-ok′ ta (eqE-v a a′) ka)) (proj₁ (eqE-ok′ tb (eqE-v b b′) kb))
    , proj₂ (eqE-ok′ ta (eqE-v a a′) ka)

  eqEk6 : ∀ {a b a′ b′} → Tree a → Tree b → ∀ o p′ → And3 (eqRelOp o p′) (eqE a a′) (eqE b b′) →
          Same (Rel o a b) (Rel p′ a′ b′)
  eqEk6 {a} {b} {a′} {b′} ta tb o p′ ((ko , ka) , kb) =
    cong₄ evR (eqRelOp-ok (eqRelOp-v o p′) ko) (proj₂ (eqE-ok′ ta (eqE-v a a′) ka))
          (proj₁ (eqE-ok′ ta (eqE-v a a′) ka)) (proj₁ (eqE-ok′ tb (eqE-v b b′) kb))
    , refl

  eqEk7 : ∀ {a b a′ b′} → Tree a → Tree b → ∀ o p′ → And3 (eqLogOp o p′) (eqE a a′) (eqE b b′) →
          Same (Logic o a b) (Logic p′ a′ b′)
  eqEk7 {a} {b} {a′} {b′} ta tb o p′ ((ko , ka) , kb) =
    trans (evalLogic o a b)
          (trans (cong₃ evL (eqLogOp-ok (eqLogOp-v o p′) ko)
                            (proj₁ (eqE-ok′ ta (eqE-v a a′) ka)) (proj₁ (eqE-ok′ tb (eqE-v b b′) kb)))
                 (sym (evalLogic p′ a′ b′)))
    , refl

  eqEk13 : ∀ {c a b c′ a′ b′} → Tree c → Tree a → Tree b → And3 (eqE c c′) (eqE a a′) (eqE b b′) →
           Same (Sel c a b) (Sel c′ a′ b′)
  eqEk13 {c} {a} {b} {c′} {a′} {b′} tc ta tb ((kc , ka) , kb) =
    cong₃ evSel (proj₁ (eqE-ok′ tc (eqE-v c c′) kc)) (proj₁ (eqE-ok′ ta (eqE-v a a′) ka))
          (proj₁ (eqE-ok′ tb (eqE-v b b′) kb))
    , proj₂ (eqE-ok′ ta (eqE-v a a′) ka)

eqE-ok : ∀ a b → eqE a b ≡ True → Same a b
eqE-ok a b p = eqE-ok′ (tree a) (eqE-v a b) p

-- | Of two expressions eqE says are one, a value of one is the other's.
eqE-⊑ : ∀ a b → eqE a b ≡ True → a ⊑ b
eqE-⊑ a b p = refines (λ q → trans (sym (proj₁ (eqE-ok a b p))) q)
