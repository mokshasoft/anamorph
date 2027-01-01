-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- Propagation's premise of a function's code (Prop.Link's FnOK: its
-- statements typed, each assignment to a register of its model's width,
-- and no name in it one propagation makes), by a check that runs: where
-- `fnB` passes the blocks in both of propagation's configurations, the
-- premise holds (`fnB-ok`). The premises about the names propagation
-- makes that hold of every configuration are proved here too (`no-ret`,
-- `flag-was`, `flag-ret`): what it makes ends in `_`, `_was` or `_ret`.
module Anamorph.Flow.Prop.FnB where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥; ⊤; tt)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst; sym; trans)
import Haskell.Prim as HPr
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

open import Anamorph.Flow.Cases using (typedE)
open import Anamorph.Flow.Prop
open import Anamorph.IR.Expr
open import Anamorph.IR.Simplify.Typing using (&&-l; &&-r)
open import Anamorph.IR.Stmt
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)
import Anamorph.Prim.Names.NameMaps as NM

-- ---------------------------------------------------------------------------
-- The names propagation makes, by their last letter

lastC : Char → String → Char
lastC d []       = d
lastC d (c ∷ cs) = lastC c cs

last-++ : ∀ d xs c cs → lastC d (xs ++ (c ∷ cs)) ≡ lastC c cs
last-++ d []       c cs = refl
last-++ d (x ∷ xs) c cs = last-++ x xs c cs

flag-last : ∀ n → lastC ' ' (flagVar n) ≡ '_'
flag-last n = last-++ ' ' (map (λ c → if c == '.' then '_' else c) n) '_' []

was-last : ∀ n → lastC ' ' (flagVar n ++ "_was") ≡ 's'
was-last n = last-++ ' ' (flagVar n) '_' ('w' ∷ 'a' ∷ 's' ∷ [])

ret-last : ∀ n → lastC ' ' (retName n) ≡ 't'
ret-last n = last-++ ' ' (flagVar n) '_' ('r' ∷ 'e' ∷ 't' ∷ [])

_≢ᶜ_ : Char → Char → Set
a ≢ᶜ b = a ≡ b → HPr.⊥

apart : ∀ {a b : Char} {x y : String} → lastC ' ' x ≡ a → lastC ' ' y ≡ b → a ≢ᶜ b → x ≡ y → HPr.⊥
apart p q n e = n (trans (sym p) (trans (cong (lastC ' ') e) q))

flag-was : ∀ a b → flagVar a ≡ flagVar b ++ "_was" → HPr.⊥
flag-was a b = apart (flag-last a) (was-last b) (λ ())

flag-ret : ∀ a b → flagVar a ≡ retName b → HPr.⊥
flag-ret a b = apart (flag-last a) (ret-last b) (λ ())

was-ret : ∀ a b → flagVar a ++ "_was" ≡ retName b → HPr.⊥
was-ret a b = apart (was-last a) (ret-last b) (λ ())

-- a register's copies are not where a flag is copied after a call (Rel's
-- NoRet), of every name
no-ret : ∀ n b → (flagVar n ≡ retName b → HPr.⊥) × (flagVar n ++ "_was" ≡ retName b → HPr.⊥)
no-ret n b = flag-ret n b , was-ret n b

-- ---------------------------------------------------------------------------
-- The check

nfB : String → Bool
nfB n = not (freshShaped n)

inB tyB : Expr → Bool
inB e = all (λ r → nfB (regName r)) (regsOf e)
tyB e = typedE e && inB e

argsB : List Arg → Bool
argsB = all (λ a → tyB (argVal a) && nfB (regName (argReg a)))

widB : HM.Maybe Reg → Reg → Bool
widB HM.Nothing  r = True
widB (HM.Just q) r = eqW (regW r) (regW q)

-- a call's result: its register one the call changes, no mode fixed at
-- calls over its variable, and neither a flag nor a name it makes there
resB : PropCfg → List String → Res → Bool
resB pq ch x = elem (regName (resReg x)) ch
            && (all (λ nv → not (elem (HT.fst nv) (pcOverlaps pq (regName (resVar x))))) (pcModesAtCalls pq)
            && (all (λ n → not (pcVirtual pq n) && nfB n) (pcOverlaps pq (regName (resVar x))) && nfB (regName (resReg x))))

stmtB : PropCfg → List String → Stmt → Bool
stmtB pq asg (Assign r e) = (typedE e && eqW (widthOf e) (regW r)) && (inB e && (nfB (regName r)
                         && ((not (pcVirtual pq (regName r)) || elem (regName r) asg) && widB (pcRegAt pq (regName r)) r)))
stmtB pq asg (Store a e)  = tyB a && tyB e
stmtB pq asg (Call t c args rs) = tyB t && (argsB args && all (resB pq (changedOf pq c rs)) rs)
stmtB pq asg _ = True

blockB : PropCfg → List String → Block → Bool
blockB pq asg b = all (stmtB pq asg) (bStmts b) && all tyB (termExprs (bTerm b))

onceB : List Block → Bool
onceB []       = True
onceB (b ∷ bs) = all (λ c → not (bStart c == bStart b)) bs && onceB bs

fnB : PropCfg → List Block → Bool
fnB pq bs = onceB bs && all (blockB pq (assigned pq bs)) bs

-- ---------------------------------------------------------------------------
-- Where it passes, the premise holds

all-nm : ∀ {A : Set} (p : A → Bool) (xs : List A) {x} → all p xs ≡ True → NM.In x xs → p x ≡ True
all-nm p (y ∷ ys) h NM.in-here      = &&-l (p y) _ h
all-nm p (y ∷ ys) h (NM.in-there i) = all-nm p ys (&&-r (p y) _ h) i

in-map : ∀ {A B : Set} (f : A → B) (xs : List A) {y} → In y (map f xs) → Σ A (λ x → In x xs × (y ≡ f x))
in-map f (x ∷ xs) in-here      = x , in-here , refl
in-map f (x ∷ xs) (in-there i) = proj₁ (in-map f xs i) , in-there (proj₁ (proj₂ (in-map f xs i))) , proj₂ (proj₂ (in-map f xs i))

nm-map : ∀ {A B : Set} (f : A → B) (xs : List A) {y} → NM.In y (map f xs) → Σ A (λ x → In x xs × (y ≡ f x))
nm-map f (x ∷ xs) NM.in-here      = x , in-here , refl
nm-map f (x ∷ xs) (NM.in-there i) = proj₁ (nm-map f xs i) , in-there (proj₁ (proj₂ (nm-map f xs i))) , proj₂ (proj₂ (nm-map f xs i))

-- the names an expression reads, of its registers
AllN : (String → Bool) → List String → Set
AllN p ns = all p ns ≡ True

all-app : ∀ {A : Set} (p : A → Bool) (xs ys : List A) → all p xs ≡ True → all p ys ≡ True → all p (xs ++ ys) ≡ True
all-app p []       ys h k = k
all-app p (x ∷ xs) ys h k = &&-i (&&-l (p x) _ h) (all-app p xs ys (&&-r (p x) _ h) k)
  where
    &&-i : ∀ {a b : Bool} → a ≡ True → b ≡ True → (a && b) ≡ True
    &&-i refl refl = refl

all-l : ∀ {A : Set} (p : A → Bool) (xs ys : List A) → all p (xs ++ ys) ≡ True → all p xs ≡ True
all-l p []       ys h = refl
all-l p (x ∷ xs) ys h = &&-i (&&-l (p x) _ h) (all-l p xs ys (&&-r (p x) _ h))
  where
    &&-i : ∀ {a b : Bool} → a ≡ True → b ≡ True → (a && b) ≡ True
    &&-i refl refl = refl

all-rr : ∀ {A : Set} (p : A → Bool) (xs ys : List A) → all p (xs ++ ys) ≡ True → all p ys ≡ True
all-rr p []       ys h = h
all-rr p (x ∷ xs) ys h = all-rr p xs ys (&&-r (p x) _ h)

names-nf : ∀ e → inB e ≡ True → all nfB (namesE e) ≡ True
two : ∀ a b → inB a ≡ True → inB b ≡ True → all nfB (namesE a ++ namesE b) ≡ True
two a b h k = all-app nfB (namesE a) (namesE b) (names-nf a h) (names-nf b k)
half : ∀ a b → all (λ r → nfB (regName r)) (regsOf a ++ regsOf b) ≡ True → all nfB (namesE a ++ namesE b) ≡ True
half a b h = two a b (all-l _ (regsOf a) (regsOf b) h) (all-rr _ (regsOf a) (regsOf b) h)
names-nf (RegE r)      h = h
names-nf (MemE _ a)    h = names-nf a h
names-nf (Bin _ a b)   h = half a b h
names-nf (Shift _ a b) h = half a b h
names-nf (Rel _ a b)   h = half a b h
names-nf (Logic _ a b) h = half a b h
names-nf (Not a)       h = names-nf a h
names-nf (Un _ a)      h = names-nf a h
names-nf (ZExt _ a)    h = names-nf a h
names-nf (SExt _ a)    h = names-nf a h
names-nf (Trunc _ a)   h = names-nf a h
names-nf (Sel c a b)   h =
  all-app nfB (namesE c) (namesE a ++ namesE b) (names-nf c (all-l _ (regsOf c) (regsOf a ++ regsOf b) h)) (half a b (all-rr _ (regsOf c) (regsOf a ++ regsOf b) h))
names-nf (Const _ _)   h = refl
names-nf (Unk _ _)     h = refl
