-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Sep, which agda2hs compiles.)
--
-- A call (plan 0.16, section 3): the holders Sep.clobbered gives, from
-- what the call clobbers of each whole and each part, keep the relation.
module Anamorph.Flow.Sep.Call where

open import Haskell.Prelude using (Bool; True; False; not; _==_; String; elem; foldr)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Haskell.Prim using (if_then_else_; magic)

open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.List.Base using (List; []; _∷_) renaming (foldl to foldlˡ)
open import Data.Nat.Base as ℕ using (ℕ; _<_; _^_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃-syntax)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; cong₂; trans; subst)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt using (Conv; Std; Own)
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Flow.Sep
open import Anamorph.Prim.Names using (insertNM; deleteNM)
open import Anamorph.Flow.Sep.Rel
open import Anamorph.Flow.Sep.Held
open import Anamorph.Flow.Sep.Step using (module Merges)
open import Anamorph.Flow.Sem
open import Anamorph.Prim.Names.Laws using (eqS; eqS-refl; T≢F; if-T; if-F)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)
open import Anamorph.Word using (mod2)
open import Anamorph.Word.Slice using (slice)
open import Anamorph.Word.Bits using (bitAt)

-- What a call leaves a part's holder, from what it clobbers of the whole
-- and of the part.
clobH : Bool → Bool → Holder → Holder
clobH True  True  _ = InBoth
clobH True  False _ = InWhole
clobH False True  _ = InPart
clobH False False x = x

clobH-idem : ∀ a b y → clobH a b (clobH a b y) ≡ clobH a b y
clobH-idem True  True  y = refl
clobH-idem True  False y = refl
clobH-idem False True  y = refl
clobH-idem False False y = refl

clob-at : ∀ a b q h n (c : Bool) → (n == q) ≡ c → heldAt (clobPart a b q h) n ≡ (if c then clobH a b (heldAt h n) else heldAt h n)
clob-at True  True  q h n True  e = subst (λ z → heldAt (deleteNM q h) z ≡ InBoth) (sym (eqS n q e)) (held-del-same q h)
clob-at True  True  q h n False e = held-del-other n q h e
clob-at True  False q h n True  e = subst (λ z → heldAt (insertNM q InWhole h) z ≡ InWhole) (sym (eqS n q e)) (held-ins-same q InWhole h)
clob-at True  False q h n False e = held-ins-other n q InWhole h e
clob-at False True  q h n True  e = subst (λ z → heldAt (insertNM q InPart h) z ≡ InPart) (sym (eqS n q e)) (held-ins-same q InPart h)
clob-at False True  q h n False e = held-ins-other n q InPart h e
clob-at False False q h n True  e = refl
clob-at False False q h n False e = refl

-- ---------------------------------------------------------------------------
-- One view's parts

innerOps : Bool → List String → List (ℤ HT.× Reg) → Held → Held
innerOps a ks ops k = foldr (λ op k2 → clobPart a (elem (regName (HT.snd op)) ks) (regName (HT.snd op)) k2) k ops

Either : Bool → List String → List (ℤ HT.× Reg) → Held → String → Set
Either a ks ops k n =
  heldAt (innerOps a ks ops k) n ≡ heldAt k n
  ⊎ (heldAt (innerOps a ks ops k) n ≡ clobH a (elem n ks) (heldAt k n) × ∃[ op ] (In op ops × regName (HT.snd op) ≡ n))

ie-cons : ∀ a ks x xs k n (b : Bool) → (n == regName (HT.snd x)) ≡ b → Either a ks xs k n → Either a ks (x ∷ xs) k n
ie-cons a ks x xs k n True  e (inj₁ q) =
  inj₂ (trans (clob-at a _ (regName (HT.snd x)) (innerOps a ks xs k) n True e)
              (cong₂ (clobH a) (cong (λ z → elem z ks) (sym (eqS n (regName (HT.snd x)) e))) q)
       , x , in-here , sym (eqS n (regName (HT.snd x)) e))
ie-cons a ks x xs k n True  e (inj₂ (q , w)) =
  inj₂ (trans (clob-at a _ (regName (HT.snd x)) (innerOps a ks xs k) n True e)
              (trans (cong₂ (clobH a) (cong (λ z → elem z ks) (sym (eqS n (regName (HT.snd x)) e))) q) (clobH-idem a (elem n ks) (heldAt k n)))
       , x , in-here , sym (eqS n (regName (HT.snd x)) e))
ie-cons a ks x xs k n False e (inj₁ q) = inj₁ (trans (clob-at a _ (regName (HT.snd x)) (innerOps a ks xs k) n False e) q)
ie-cons a ks x xs k n False e (inj₂ (q , op , t , w)) =
  inj₂ (trans (clob-at a _ (regName (HT.snd x)) (innerOps a ks xs k) n False e) q , op , in-there t , w)

inner-either : ∀ a ks ops k n → Either a ks ops k n
inner-either a ks []       k n = inj₁ refl
inner-either a ks (x ∷ xs) k n = ie-cons a ks x xs k n (n == regName (HT.snd x)) refl (inner-either a ks xs k n)

ii-fin : ∀ a ks ops k n → Either a ks ops k n → clobH a (elem n ks) (heldAt (innerOps a ks ops k) n) ≡ clobH a (elem n ks) (heldAt k n)
ii-fin a ks ops k n (inj₁ q)       = cong (clobH a (elem n ks)) q
ii-fin a ks ops k n (inj₂ (q , w)) = trans (cong (clobH a (elem n ks)) q) (clobH-idem a (elem n ks) (heldAt k n))

ii-cons : ∀ a ks x xs k {op} → In op (x ∷ xs) → (b : Bool) → (regName (HT.snd op) == regName (HT.snd x)) ≡ b
        → (In op xs → heldAt (innerOps a ks xs k) (regName (HT.snd op)) ≡ clobH a (elem (regName (HT.snd op)) ks) (heldAt k (regName (HT.snd op))))
        → heldAt (innerOps a ks (x ∷ xs) k) (regName (HT.snd op)) ≡ clobH a (elem (regName (HT.snd op)) ks) (heldAt k (regName (HT.snd op)))
ii-cons a ks x xs k {op} t True e ih =
  trans (clob-at a _ (regName (HT.snd x)) (innerOps a ks xs k) _ True e)
    (trans (cong (λ z → clobH a z (heldAt (innerOps a ks xs k) (regName (HT.snd op)))) (cong (λ z → elem z ks) (sym (eqS (regName (HT.snd op)) (regName (HT.snd x)) e))))
           (ii-fin a ks xs k _ (inner-either a ks xs k (regName (HT.snd op)))))
ii-cons a ks x xs k {op} in-here      False e ih = magic (T≢F (eqS-refl (regName (HT.snd op))) e)
ii-cons a ks x xs k {op} (in-there t) False e ih = trans (clob-at a _ (regName (HT.snd x)) (innerOps a ks xs k) _ False e) (ih t)

inner-in : ∀ a ks ops k {op} → In op ops
         → heldAt (innerOps a ks ops k) (regName (HT.snd op)) ≡ clobH a (elem (regName (HT.snd op)) ks) (heldAt k (regName (HT.snd op)))
inner-in a ks (x ∷ xs) k {op} t = ii-cons a ks x xs k t (regName (HT.snd op) == regName (HT.snd x)) refl (inner-in a ks xs k)

-- ---------------------------------------------------------------------------
-- Every view

outer : List String → List View → Held → Held
outer ks vs h = foldr (λ v k → innerOps (elem (regName (vWhole v)) ks) ks (vParts v) k) h vs

module Calls (sc : SepCfg) (F : Floats) (SW : SepWorld sc F) where
  open SepWorld SW
  open Rels sc F SW
  open Merges sc F SW using () renaming (not-mine to not-mine′)

  same-view-nat : ∀ {v u o p} x p′ → v ∈V VS → u ∈V VS → In (+ o HT., p) (vParts u) → In (x HT., p′) (vParts v) → regName p′ ≡ regName p
                → ∃[ o′ ] (x ≡ + o′) → v ≡ u
  same-view-nat .(+ o′) p′ iv iu t t′ e (o′ , refl) = proj₁ (part-uniq iv iu t′ t e)

  same-view : ∀ {v u o p} → v ∈V VS → u ∈V VS → In (+ o HT., p) (vParts u) → ∀ op → In op (vParts v) → regName (HT.snd op) ≡ regName p → v ≡ u
  same-view {v} iv iu t (x HT., p′) t′ e = same-view-nat {v} x p′ iv iu t t′ e (off-nat sc iv t′)

  OE : List String → List View → Held → View → Reg → Set
  OE ks vs h u p =
    heldAt (outer ks vs h) (regName p) ≡ heldAt h (regName p)
    ⊎ heldAt (outer ks vs h) (regName p) ≡ clobH (elem (wn u) ks) (elem (regName p) ks) (heldAt h (regName p))

  oe-step : ∀ ks v vs h {u o p} → v ∈V VS → u ∈V VS → In (+ o HT., p) (vParts u) → OE ks vs h u p
          → Either (elem (wn v) ks) ks (vParts v) (outer ks vs h) (regName p) → OE ks (v ∷ vs) h u p
  oe-step ks v vs h iv iu t (inj₁ r) (inj₁ q) = inj₁ (trans q r)
  oe-step ks v vs h iv iu t (inj₂ r) (inj₁ q) = inj₂ (trans q r)
  oe-step ks v vs h {u} {o} {p} iv iu t (inj₁ r) (inj₂ (q , op , t′ , e′)) =
    inj₂ (trans q (cong₂ (λ a y → clobH a (elem (regName p) ks) y) (cong (λ z → elem (wn z) ks) (same-view iv iu t op t′ e′)) r))
  oe-step ks v vs h {u} {o} {p} iv iu t (inj₂ r) (inj₂ (q , op , t′ , e′)) =
    inj₂ (trans q (trans (cong₂ (λ a y → clobH a (elem (regName p) ks) y) (cong (λ z → elem (wn z) ks) (same-view iv iu t op t′ e′)) r)
                         (clobH-idem (elem (wn u) ks) (elem (regName p) ks) (heldAt h (regName p)))))

  outer-either : ∀ ks vs h → (∀ {w} → w ∈V vs → w ∈V VS) → ∀ {u o p} → u ∈V VS → In (+ o HT., p) (vParts u) → OE ks vs h u p
  outer-either ks []       h sub iu t = inj₁ refl
  outer-either ks (v ∷ vs) h sub {u} {o} {p} iu t =
    oe-step ks v vs h (sub vhere) iu t (outer-either ks vs h (λ w → sub (vthere w)) iu t)
      (inner-either (elem (wn v) ks) ks (vParts v) (outer ks vs h) (regName p))

  oi-fin : ∀ ks vs h {u p} → OE ks vs h u p
         → clobH (elem (wn u) ks) (elem (regName p) ks) (heldAt (outer ks vs h) (regName p)) ≡ clobH (elem (wn u) ks) (elem (regName p) ks) (heldAt h (regName p))
  oi-fin ks vs h {u} {p} (inj₁ q) = cong (clobH (elem (wn u) ks) (elem (regName p) ks)) q
  oi-fin ks vs h {u} {p} (inj₂ q) = trans (cong (clobH (elem (wn u) ks) (elem (regName p) ks)) q) (clobH-idem (elem (wn u) ks) (elem (regName p) ks) (heldAt h (regName p)))

  oi-there : ∀ ks v vs h {u o p} → v ∈V VS → u ∈V VS → In (+ o HT., p) (vParts u)
           → heldAt (outer ks vs h) (regName p) ≡ clobH (elem (wn u) ks) (elem (regName p) ks) (heldAt h (regName p))
           → Either (elem (wn v) ks) ks (vParts v) (outer ks vs h) (regName p)
           → heldAt (outer ks (v ∷ vs) h) (regName p) ≡ clobH (elem (wn u) ks) (elem (regName p) ks) (heldAt h (regName p))
  oi-there ks v vs h iv iu t ih (inj₁ q) = trans q ih
  oi-there ks v vs h {u} {o} {p} iv iu t ih (inj₂ (q , op , t′ , e′)) =
    trans q (trans (cong₂ (λ a y → clobH a (elem (regName p) ks) y) (cong (λ z → elem (wn z) ks) (same-view iv iu t op t′ e′)) ih)
                   (clobH-idem (elem (wn u) ks) (elem (regName p) ks) (heldAt h (regName p))))

  outer-in : ∀ ks vs h → (∀ {w} → w ∈V vs → w ∈V VS) → ∀ {u o p} → u ∈V VS → u ∈V vs → In (+ o HT., p) (vParts u)
           → heldAt (outer ks vs h) (regName p) ≡ clobH (elem (wn u) ks) (elem (regName p) ks) (heldAt h (regName p))
  outer-in ks (u ∷ vs) h sub {u} {o} {p} iu vhere t =
    trans (inner-in (elem (wn u) ks) ks (vParts u) (outer ks vs h) t) (oi-fin ks vs h {u} {p} (outer-either ks vs h (λ w → sub (vthere w)) iu t))
  outer-in ks (v ∷ vs) h sub {u} {o} {p} iu (vthere tv) t =
    oi-there ks v vs h (sub vhere) iu t (outer-in ks vs h (λ w → sub (vthere w)) iu tv t)
      (inner-either (elem (wn v) ks) ks (vParts v) (outer ks vs h) (regName p))

  -- The holder a call leaves each part.
  clob-held : ∀ ks h {u o p} → u ∈V VS → In (+ o HT., p) (vParts u)
            → heldAt (clobbered VS ks h) (regName p) ≡ clobH (elem (wn u) ks) (elem (regName p) ks) (heldAt h (regName p))
  clob-held ks h iu t = outer-in ks VS h (λ w → w) iu iu t

  -- ---------------------------------------------------------------------------
  -- After a call

  module _ {h : Held} {σ τ : St} (R : SRel h σ τ) (tv : ℕ) (avs : List ℕ) (c : Conv) (sees : Sees sc c σ τ) where

    σc : St
    σc = call Wo tv avs c σ

    τc : St
    τc = call Wf tv avs c τ

    hc : Held
    hc = clobbered VS (scClobbers sc c) h

    c-oth-by : ∀ n → lookupWhole VS n ≡ HM.Nothing → lookupPart VS n ≡ HM.Nothing → (b : Bool) → K sc c n ≡ b → regs σc n ≡ regs τc n
    c-oth-by n nw np True  e = c-give tv avs c σ τ sees n (nw , np) e
    c-oth-by n nw np False e = trans (c-keepO tv avs c σ n (nw , np) e) (trans (r-oth R n nw np) (sym (c-keepF tv avs c τ n e)))

    c-prt-by : ∀ {u o p} → u ∈V VS → In (+ o HT., p) (vParts u) → (a b : Bool) → K sc c (wn u) ≡ a → K sc c (regName p) ≡ b
             → isWhole (clobH a b (heldAt h (regName p))) ≡ False
             → mod2 (bits (regW p)) (regs τc (regName p)) ≡ mod2 (bits (regW p)) (regs σc (regName p))
    c-prt-by iu t True  True  ea eb nw = sym (c-give-part tv avs c σ τ sees iu t eb)
    c-prt-by iu t True  False ea eb ()
    c-prt-by iu t False True  ea eb nw = sym (c-give-part tv avs c σ τ sees iu t eb)
    c-prt-by {u} {o} {p} iu t False False ea eb nw =
      trans (cong (mod2 (bits (regW p))) (c-keepF tv avs c τ (regName p) eb))
            (trans (r-part R iu t nw) (sym (c-keepO-part tv avs c σ iu t ea eb)))

    c-whl-by : ∀ {u o p} → u ∈V VS → In (+ o HT., p) (vParts u) → (a b : Bool) → K sc c (wn u) ≡ a → K sc c (regName p) ≡ b
             → isPart (clobH a b (heldAt h (regName p))) ≡ False
             → slice o (bits (regW p)) (mod2 (WW u) (regs τc (wn u))) ≡ mod2 (bits (regW p)) (regs σc (regName p))
    c-whl-by {u} {o} {p} iu t True b ea eb np =
      trans (cong (slice o (bits (regW p))) (sym (c-give-whole tv avs c σ τ sees iu ea)))
            (sym (view-read (regs σc) iu t (c-okO tv avs c σ (r-okO R))))
    c-whl-by iu t False True  ea eb ()
    c-whl-by {u} {o} {p} iu t False False ea eb np =
      trans (cong (λ z → slice o (bits (regW p)) (mod2 (WW u) z)) (c-keepF tv avs c τ (wn u) ea))
            (trans (r-whole R iu t np) (sym (c-keepO-part tv avs c σ iu t ea eb)))

    c-rst-by : ∀ {u} → u ∈V VS → ∀ i → i < WW u → Outside (vParts u) i → (a : Bool) → K sc c (wn u) ≡ a
             → bitAt (mod2 (WW u) (regs τc (wn u))) i ≡ bitAt (mod2 (WW u) (regs σc (wn u))) i
    c-rst-by iu i lt f True  ea = cong (λ z → bitAt z i) (sym (c-give-whole tv avs c σ τ sees iu ea))
    c-rst-by {u} iu i lt f False ea =
      trans (cong (λ z → bitAt (mod2 (WW u) z) i) (c-keepF tv avs c τ (wn u) ea))
            (trans (r-rest R iu i lt f) (sym (c-keepO-bits tv avs c σ iu ea i (λ t _ → f t))))

    -- A call keeps the relation, with the holders Sep.clobbered gives.
    call-rel : SRel hc σc τc
    call-rel = record
      { r-mem   = c-mem tv avs c σ τ sees
      ; r-oth   = λ n nw np → c-oth-by n nw np (K sc c n) refl
      ; r-part  = λ {u} {o} {p} iu t nw →
          c-prt-by iu t (K sc c (wn u)) (K sc c (regName p)) refl refl
            (trans (cong isWhole (sym (clob-held (scClobbers sc c) h iu t))) nw)
      ; r-whole = λ {u} {o} {p} iu t np →
          c-whl-by iu t (K sc c (wn u)) (K sc c (regName p)) refl refl
            (trans (cong isPart (sym (clob-held (scClobbers sc c) h iu t))) np)
      ; r-rest  = λ {u} iu i lt f → c-rst-by iu i lt f (K sc c (wn u)) refl
      ; r-okO   = c-okO tv avs c σ (r-okO R)
      ; r-okF   = c-okF tv avs c τ (r-okF R) }

  -- ---------------------------------------------------------------------------
  -- Results: a whole both worlds agree on may hold its parts; a part they
  -- agree on may hold itself

  module _ {h : Held} {σ τ : St} (R : SRel h σ τ) where

    rw-whole-same : ∀ {u u′ o p} → u′ ≡ u → u ∈V VS → In (+ o HT., p) (vParts u′) → mod2 (WW u) (regs τ (wn u)) ≡ mod2 (WW u) (regs σ (wn u))
                  → slice o (bits (regW p)) (mod2 (WW u′) (regs τ (wn u′))) ≡ mod2 (bits (regW p)) (regs σ (regName p))
    rw-whole-same {o = o} {p = p} refl iu t ag = trans (cong (slice o (bits (regW p))) ag) (sym (view-read (regs σ) iu t (r-okO R)))

    rw-whole-by : ∀ {u u′ o p} → u ∈V VS → u′ ∈V VS → In (+ o HT., p) (vParts u′) → mod2 (WW u) (regs τ (wn u)) ≡ mod2 (WW u) (regs σ (wn u))
                → isPart (heldAt (setAll InWhole (partNames u) h) (regName p)) ≡ False
                → (heldAt (setAll InWhole (partNames u) h) (regName p) ≡ InWhole × In (regName p) (partNames u))
                  ⊎ heldAt (setAll InWhole (partNames u) h) (regName p) ≡ heldAt h (regName p)
                → slice o (bits (regW p)) (mod2 (WW u′) (regs τ (wn u′))) ≡ mod2 (bits (regW p)) (regs σ (regName p))
    rw-whole-by iu iu′ t ag np (inj₁ q) = rw-whole-same (not-mine′ iu′ iu t (proj₂ q)) iu t ag
    rw-whole-by iu iu′ t ag np (inj₂ q) = r-whole R iu′ t (trans (cong isPart (sym q)) np)

    rw-part-by : ∀ {u u′ o p} → u′ ∈V VS → In (+ o HT., p) (vParts u′) → isWhole (heldAt (setAll InWhole (partNames u) h) (regName p)) ≡ False
               → (heldAt (setAll InWhole (partNames u) h) (regName p) ≡ InWhole × In (regName p) (partNames u))
                 ⊎ heldAt (setAll InWhole (partNames u) h) (regName p) ≡ heldAt h (regName p)
               → mod2 (bits (regW p)) (regs τ (regName p)) ≡ mod2 (bits (regW p)) (regs σ (regName p))
    rw-part-by iu′ t nw (inj₁ q) = magic (T≢F (cong isWhole (proj₁ q)) nw)
    rw-part-by iu′ t nw (inj₂ q) = r-part R iu′ t (trans (cong isWhole (sym q)) nw)

    res-whole : ∀ {u} → u ∈V VS → mod2 (WW u) (regs τ (wn u)) ≡ mod2 (WW u) (regs σ (wn u)) → SRel (setAll InWhole (partNames u) h) σ τ
    res-whole {u} iu ag = record
      { r-mem   = r-mem R
      ; r-oth   = r-oth R
      ; r-part  = λ {u′} {o} {p} iu′ t nw → rw-part-by {u} iu′ t nw (set-or InWhole (partNames u) h (regName p))
      ; r-whole = λ {u′} {o} {p} iu′ t np → rw-whole-by iu iu′ t ag np (set-or InWhole (partNames u) h (regName p))
      ; r-rest  = r-rest R
      ; r-okO   = r-okO R
      ; r-okF   = r-okF R }

    rp-part-same : ∀ {p p0} → p ≡ p0 → mod2 (bits (regW p0)) (regs τ (regName p0)) ≡ mod2 (bits (regW p0)) (regs σ (regName p0))
                 → mod2 (bits (regW p)) (regs τ (regName p)) ≡ mod2 (bits (regW p)) (regs σ (regName p))
    rp-part-same refl ag = ag

    rp-part-by : ∀ {u o0 p0 u′ o p} → u ∈V VS → In (+ o0 HT., p0) (vParts u) → u′ ∈V VS → In (+ o HT., p) (vParts u′)
               → mod2 (bits (regW p0)) (regs τ (regName p0)) ≡ mod2 (bits (regW p0)) (regs σ (regName p0))
               → isWhole (heldAt (insertNM (regName p0) InPart h) (regName p)) ≡ False → (b : Bool) → (regName p == regName p0) ≡ b
               → mod2 (bits (regW p)) (regs τ (regName p)) ≡ mod2 (bits (regW p)) (regs σ (regName p))
    rp-part-by iu t0 iu′ t ag nw True  b = rp-part-same (proj₂ (proj₂ (part-uniq iu′ iu t t0 (eqS _ _ b)))) ag
    rp-part-by {p0 = p0} {p = p} iu t0 iu′ t ag nw False b =
      r-part R iu′ t (trans (cong isWhole (sym (held-ins-other (regName p) (regName p0) InPart h b))) nw)

    rp-whole-by : ∀ {p0 u′ o p} → u′ ∈V VS → In (+ o HT., p) (vParts u′)
                → isPart (heldAt (insertNM (regName p0) InPart h) (regName p)) ≡ False → (b : Bool) → (regName p == regName p0) ≡ b
                → slice o (bits (regW p)) (mod2 (WW u′) (regs τ (wn u′))) ≡ mod2 (bits (regW p)) (regs σ (regName p))
    rp-whole-by {p0} {p = p} iu′ t np True  b =
      magic (T≢F (cong isPart (trans (cong (heldAt (insertNM (regName p0) InPart h)) (eqS _ _ b)) (held-ins-same (regName p0) InPart h))) np)
    rp-whole-by {p0} {p = p} iu′ t np False b = r-whole R iu′ t (trans (cong isPart (sym (held-ins-other (regName p) (regName p0) InPart h b))) np)

    res-part : ∀ {u o0 p0} → u ∈V VS → In (+ o0 HT., p0) (vParts u)
             → mod2 (bits (regW p0)) (regs τ (regName p0)) ≡ mod2 (bits (regW p0)) (regs σ (regName p0))
             → SRel (insertNM (regName p0) InPart h) σ τ
    res-part {u} {o0} {p0} iu t0 ag = record
      { r-mem   = r-mem R
      ; r-oth   = r-oth R
      ; r-part  = λ {u′} {o} {p} iu′ t nw → rp-part-by iu t0 iu′ t ag nw (regName p == regName p0) refl
      ; r-whole = λ {u′} {o} {p} iu′ t np → rp-whole-by {p0} iu′ t np (regName p == regName p0) refl
      ; r-rest  = r-rest R
      ; r-okO   = r-okO R
      ; r-okF   = r-okF R }

  -- Writing a result, of what both worlds agree on.
  module _ (P : String → Bool) {σ τ : St}
           (ag-whole : ∀ {u} → u ∈V VS → P (wn u) ≡ True → mod2 (WW u) (regs τ (wn u)) ≡ mod2 (WW u) (regs σ (wn u)))
           (ag-part : ∀ {u o p} → u ∈V VS → In (+ o HT., p) (vParts u) → P (regName p) ≡ True
                    → mod2 (bits (regW p)) (regs τ (regName p)) ≡ mod2 (bits (regW p)) (regs σ (regName p))) where

    rs-nat : ∀ {h n u x0 p0} → SRel h σ τ → P n ≡ True → u ∈V VS × In (x0 HT., p0) (vParts u) × regName p0 ≡ n → ∃[ o0 ] (x0 ≡ + o0)
           → SRel (insertNM n InPart h) σ τ
    rs-nat {h} {n} {u} {.(+ o0)} {p0} R pn (iu , t0 , nm0) (o0 , refl) =
      subst (λ z → SRel (insertNM z InPart h) σ τ) nm0 (res-part R iu t0 (ag-part iu t0 (subst (λ z → P z ≡ True) (sym nm0) pn)))

    rs-by : ∀ {h} n → SRel h σ τ → P n ≡ True → ∀ mw → lookupWhole VS n ≡ mw → ∀ mp → lookupPart VS n ≡ mp → SRel (wroteBy mw mp n h) σ τ
    rs-by n R pn (HM.Just u) ew mp ep =
      res-whole R (proj₁ (lookupWhole-in VS n ew)) (ag-whole (proj₁ (lookupWhole-in VS n ew)) (subst (λ z → P z ≡ True) (sym (proj₂ (lookupWhole-in VS n ew))) pn))
    rs-by n R pn HM.Nothing ew (HM.Just (u HT., (x0 HT., p0))) ep =
      rs-nat R pn (lookupPart-in VS n ep) (off-nat sc (proj₁ (lookupPart-in VS n ep)) (proj₁ (proj₂ (lookupPart-in VS n ep))))
    rs-by n R pn HM.Nothing ew HM.Nothing ep = R

    res-wrote : ∀ {h} n → SRel h σ τ → P n ≡ True → SRel (wrote VS h n) σ τ
    res-wrote n R pn = rs-by n R pn _ refl _ refl

    res-all : ∀ {h} ns → SRel h σ τ → (∀ n → In n ns → P n ≡ True) → SRel (foldlˡ (wrote VS) h ns) σ τ
    res-all []       R ps = R
    res-all (n ∷ ns) R ps = res-all ns (res-wrote n R (ps n in-here)) (λ m t → ps m (in-there t))
