-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- Propagation's premises (Pipeline.Head's PropPrem) of
-- Anamorph.Example.Machine: of its configuration, for any program.
module Anamorph.Example.Prop where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥; ⊤; tt)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_,_; _×_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst; sym; trans)
import Haskell.Prim as HPr
import Haskell.Prim.Maybe as HM

open import Anamorph.Example.Dse
open import Anamorph.Example.Lifted
open import Anamorph.Example.Machine
open import Anamorph.Example.Mid
open import Anamorph.Flow.Target using (lcAll; lcClobbers)
open import Anamorph.Flow.Model.RegFile using (module ModelRF)
open import Anamorph.Flow.Model using (convOwn; convKeeps)
open import Anamorph.Flow.Pipeline.Model using (in-clob)
open import Anamorph.Flow.Pipeline.Head using (PropPrem)
open import Anamorph.Flow.Prop using (PropCfg; flagVar; modesReal; retName)
open import Anamorph.Flow.Prop.Assign using (Links)
open import Anamorph.Flow.Prop.Copy using (module Copy)
open import Anamorph.Flow.Prop.FnB
open import Anamorph.Flow.Prop.Rel using (module Rels)
open import Anamorph.Flow.Sem using (RegFile)
open import Anamorph.Flow.Sem.FactsB using (all-in; all-name; not-F)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Prim.Names.Laws using (eqS)
open import Anamorph.Prim.Names.Member using (_∈N_; In; in-here; in-there)

NF : String → Set
NF n = Rels.Fresh cfg pc F (RFof 0) n → HPr.⊥

nf : ∀ n → nfB n ≡ True → NF n
nf n h = Rels.not-shaped cfg pc F (RFof 0) n (not-F h)

-- what holds of r0, r1 and sp holds of each of the machine's registers
at-reg : ∀ (Q : String → Reg → Set) → Q "r0" r0 → Q "r1" r1 → Q "sp" sp → ∀ n r → regAt n ≡ HM.Just r → Q n r
at-reg Q q0 q1 qs n r h = by (n == "r0") (n == "r1") (n == "sp") refl refl refl h
  where
    by : ∀ (a b c : Bool) → (n == "r0") ≡ a → (n == "r1") ≡ b → (n == "sp") ≡ c
       → (if a then HM.Just r0 else (if b then HM.Just (r32 "r1") else (if c then HM.Just sp else HM.Nothing))) ≡ HM.Just r → Q n r
    by True  b     c     e _ _ refl = subst (λ m → Q m r0) (sym (eqS n "r0" e)) q0
    by False True  c     _ e _ refl = subst (λ m → Q m r1) (sym (eqS n "r1" e)) q1
    by False False True  _ _ e refl = subst (λ m → Q m sp) (sym (eqS n "sp" e)) qs
    by False False False _ _ _ ()

-- every name is as wide as any other
width : ∀ n → ModelRF.nameW cfg [] (λ _ → just 32) n ≡ just 32
width n = wide (n == "r0") (n == "r1") (n == "sp")

same-fit : ∀ n m w → RegFile.Fits RF (MkReg n w) → RegFile.Fits RF (MkReg m w)
same-fit n m w h = trans (width m) (trans (sym (width n)) h)

one : ∀ n m → n ∈N (m ∷ []) → n ≡ m
one n m h = by (n == m) refl h
  where
    by : ∀ (b : Bool) → (n == m) ≡ b → (b || False) ≡ True → n ≡ m
    by True e _ = eqS n m e
    by False e ()

mach-nf : ∀ n → n ∈N lcAll cfg → NF n
mach-nf n h = nf n (all-name nfB (lcAll cfg) n refl h)

mem-in : ∀ (x : String) (ys : List String) → elem x ys ≡ True → In x ys
mem-in x (y ∷ ys) h = by (x == y) refl h
  where
    by : ∀ (b : Bool) → (x == y) ≡ b → (b || elem x ys) ≡ True → In x (y ∷ ys)
    by True  e _ = subst (λ z → In z (y ∷ ys)) (sym (eqS x y e)) in-here
    by False e k = in-there (mem-in x ys k)

-- what a call changes are machine registers
clob-nf : ∀ c x → elem x (lcClobbers cfg c) ≡ True → NF x
clob-nf c x h = by (in-clob [] ("sp" ∷ "sp0" ∷ []) ("r0" ∷ "r1" ∷ []) ("r0" ∷ "r1" ∷ "sp" ∷ []) (convOwn c) (convKeeps c) x (mem-in x _ h))
  where
    by : In x ("r0" ∷ "r1" ∷ []) ⊎ In x ("r0" ∷ "r1" ∷ "sp" ∷ []) → NF x
    by (inj₁ i) = nf x (all-in nfB ("r0" ∷ "r1" ∷ []) refl i)
    by (inj₂ i) = nf x (all-in nfB ("r0" ∷ "r1" ∷ "sp" ∷ []) refl i)

-- propagation's configuration names the registers as the program's: no
-- register has parts
links : Links cfg pc
links = record
  { l-overlaps = λ _ → refl ; l-virtual = λ _ _ () ; l-regAt = λ _ → refl ; l-split = λ _ → refl ; l-parts = λ _ → refl
  ; l-split-reg = λ _ _ () ; l-split-w = λ _ _ _ _ _ () }

links′ : Links cfg (modesReal pc)
links′ = record
  { l-overlaps = λ _ → refl ; l-virtual = λ _ _ () ; l-regAt = λ _ → refl ; l-split = λ _ → refl ; l-parts = λ _ → refl
  ; l-split-reg = λ _ _ () ; l-split-w = λ _ _ _ _ _ () }

two-same : ∀ m n → elem m (n ∷ n ∷ []) ≡ True → m ≡ n
two-same m n h = by (m == n) refl h
  where
    by : ∀ (b : Bool) → (m == n) ≡ b → (b || (b || False)) ≡ True → m ≡ n
    by True  e _ = eqS m n e
    by False e ()

reg-fits : ∀ n r → regAt n ≡ HM.Just r → RegFile.Fits RF r
reg-fits = at-reg (λ _ r → RegFile.Fits RF r) refl refl refl

fresh : ∀ Wd → Copy.FreshOK cfg pc F RF Wd
fresh Wd = record
  { fresh-virtual = λ _ _ → refl ; fresh-own = λ n m _ h → one n m h ; flag-inj = λ _ _ () ; flag-was = λ a b _ → flag-was a b ; flag-ret = λ a b _ → flag-ret a b
  ; touched-flag = λ _ _ () ; touched-fresh = λ m n _ h → two-same m n h ; kept-name = refl
  ; fresh-fit = λ { (MkReg n w) f _ → same-fit n (flagVar n ++ "_was") w f , same-fit n (flagVar n) w f , same-fit n (retName n) w f }
  ; reg-fit = reg-fits }

fresh′ : ∀ Wd → Copy.FreshOK cfg (modesReal pc) F RF Wd
fresh′ Wd = record
  { fresh-virtual = λ _ _ → refl ; fresh-own = λ n m _ h → one n m h ; flag-inj = λ _ _ () ; flag-was = λ a b _ → flag-was a b ; flag-ret = λ a b _ → flag-ret a b
  ; touched-flag = λ _ _ () ; touched-fresh = λ m n _ h → two-same m n h ; kept-name = refl
  ; fresh-fit = λ { (MkReg n w) f _ → same-fit n (flagVar n ++ "_was") w f , same-fit n (flagVar n) w f , same-fit n (retName n) w f }
  ; reg-fit = reg-fits }

-- Of any program and its propagated one.
propPrem : ∀ progP progQ → PropPrem cfg F RFof Pr E progP progQ pc selfPart refl refl FO
propPrem progP progQ = record
  { flags = [] ; flagsAll = λ _ () ; freshOwn = λ n m _ h → one n m h ; flagInj = λ _ _ ()
  ; flagFit = λ t k q h → at-reg (λ _ r → RegFile.Fits RF (MkReg (flagVar k) (regW r))) (width (flagVar k)) (width (flagVar k)) (width (flagVar k)) k q h
  ; spNF = nf "sp" refl ; linkNF = λ _ () ; modesNF = λ _ _ () ; allNF = mach-nf
  ; pm = refl ; LK = links ; LK′ = links′ ; FK0 = λ _ → fresh _ ; FK0′ = λ _ → fresh′ _
  ; n-reg = at-reg (λ n r → regName r ≡ n) refl refl refl
  ; n-rnf = at-reg (λ n _ → NF n) (nf "r0" refl) (nf "r1" refl) (nf "sp" refl)
  ; n-rnr = λ n _ _ → no-ret n
  ; clobEq = λ _ → refl
  ; clobNF = λ c x m h i → subst NF (sym (one m x i)) (clob-nf c x h)
  ; virtClob = λ _ _ _ _ _ () ; spNVq = refl ; sp0NVq = refl ; sigsNV = λ _ _ _ ()
  ; modesAt = λ _ _ _ () ; pvirt = λ _ _ → refl }
