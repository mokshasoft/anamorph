-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- A register file built from a model's rows (plan 0.16, item 6), its
-- laws proved: the semantics' `RegFile` is then a theorem of each model,
-- not a premise. A name has a width: a machine register's is the model's,
-- another name's the function's (`W`). A state that can be holds each
-- name within its width, and each part of a row as those bits of its
-- whole. Writing a register writes it at its name's width; a whole's
-- parts follow it, and a part's whole has those bits replaced
-- (`Word.Insert`).
module Anamorph.Flow.Model.RegFile where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; _*_; ⊥; Maybe; Just; Nothing; maybe)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _<_; _≤_; _^_; z≤n)
import Data.Nat.Properties as NP
import Data.Bool.Base as Bo
import Data.Bool.Properties as Bo
open import Data.Bool.Base using (_∧_; false; true)
open import Data.Nat.Base using (_<ᵇ_)
open import Anamorph.Word.Bits using (bitAt; bit-ext; below-bit; mod-bit)
open import Anamorph.Word.Halves using (shift-0)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (sym; trans; cong; cong₂; subst; subst₂)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
import Haskell.Prelude as HP

open import Anamorph.IR.Expr
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Word using (mod2)
open import Anamorph.Word.Laws using (mod2-<)
import Anamorph.Word.Laws as LawsM
open import Anamorph.Word.Arith using (mod2-mod2)
open import Data.Nat.DivMod using (m<n⇒m%n≡m)
open import Data.Nat.Properties using (m^n≢0) renaming (≤-refl to nle-refl)
open import Anamorph.Word.Slice using (slice; slice-<; slice-bit; lt-at)
open import Anamorph.IR.EvalI using (bitsI)
open import Anamorph.IR.EvalI.Model using (bitsI-ok)
open import Haskell.Data.Maybe using (mapMaybe; isJust)
open import Anamorph.Prim using (addI; eqI; leI)
open import Anamorph.Word.Insert hiding (if-T; if-F)
open import Anamorph.Flow.Live using (LiveCfg; lcRegAt; lcSplit; lcParts; lcOverlaps; partsAt)
open import Anamorph.Flow.Model
open import Anamorph.Flow.Sem using (RegFile)
open import Anamorph.Prim.Names.Laws using (eqS; eqS-refl; bool; if-T; if-F; ||-T; ∈-here; ∈-there; ∈-∷; ∉→¬∈; _∈N_; _∉N_)
open import Anamorph.Prim.Names using (memberN)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)
open import Haskell.Prim.List using () renaming (_++_ to _⧺_)

-- ---------------------------------------------------------------------------
-- Names, decided

ifeq-t : ∀ {A : Set} (x y : String) {a b : A} → x ≡ y → (if x == y then a else b) ≡ a
ifeq-t x .x refl = if-T (eqS-refl x)

ifeq-f′ : ∀ {A : Set} (x y : String) {a b : A} → (x ≡ y → ⊥) → (x == y) ≡ True ⊎ (x == y) ≡ False → (if x == y then a else b) ≡ b
ifeq-f′ x y ne (inj₁ t) = ⊥-elim (ne (eqS x y t))
ifeq-f′ x y ne (inj₂ f) = if-F f

ifeq-f : ∀ {A : Set} (x y : String) {a b : A} → (x ≡ y → ⊥) → (if x == y then a else b) ≡ b
ifeq-f x y ne = ifeq-f′ x y ne (bool (x == y))

hb : HP.⊥ → ⊥
hb ()

tf : True ≡ False → ⊥
tf ()

ne-f : (x y : String) → (x == y) ≡ False → x ≡ y → ⊥
ne-f x .x f refl = tf (trans (sym (eqS-refl x)) f)

dec′ : (x y : String) → (x == y) ≡ True ⊎ (x == y) ≡ False → (x ≡ y) ⊎ (x ≡ y → ⊥)
dec′ x y (inj₁ t) = inj₁ (eqS x y t)
dec′ x y (inj₂ f) = inj₂ (ne-f x y f)

dec : (x y : String) → (x ≡ y) ⊎ (x ≡ y → ⊥)
dec x y = dec′ x y (bool (x == y))

sm-at : ∀ o w W x i → o + w ≤ W → (i <ᵇ w) ≡ true ⊎ (i <ᵇ w) ≡ false
      → (bitAt (mod2 W (+ x)) (o + i) ∧ (i <ᵇ w)) ≡ (bitAt x (o + i) ∧ (i <ᵇ w))
sm-at o w W x i le (inj₁ t) =
  cong (λ z → z ∧ (i <ᵇ w)) (trans (mod-bit W x (o + i)) (trans (cong (bitAt x (o + i) ∧_) (lt-at o w W i le t)) (Bo.∧-identityʳ (bitAt x (o + i)))))
sm-at o w W x i le (inj₂ f) =
  trans (cong (λ b → bitAt (mod2 W (+ x)) (o + i) ∧ b) f)
        (trans (Bo.∧-zeroʳ (bitAt (mod2 W (+ x)) (o + i))) (sym (trans (cong (λ b → bitAt x (o + i) ∧ b) f) (Bo.∧-zeroʳ (bitAt x (o + i))))))

bt : (b : Bool) → b ≡ true ⊎ b ≡ false
bt true  = inj₁ refl
bt false = inj₂ refl

-- bits within W are the same of a value and of it reduced to W bits
slice-mod2 : ∀ o w W x → o + w ≤ W → slice o w (mod2 W (+ x)) ≡ slice o w x
slice-mod2 o w W x le =
  bit-ext _ _ (λ i → trans (slice-bit o w (mod2 W (+ x)) i) (trans (sm-at o w W x i le (bt (i <ᵇ w))) (sym (slice-bit o w x i))))

mod2-small : ∀ w v → v < 2 ^ w → mod2 w (+ v) ≡ v
mod2-small w v lt = m<n⇒m%n≡m ⦃ m^n≢0 2 w ⦄ lt

module ModelRF (cfg : LiveCfg) (rows : Rows) (W : String → Maybe ℕ) where

  -- A machine register's width (none: 0).
  mwOf : HM.Maybe Reg → ℕ
  mwOf HM.Nothing  = 0
  mwOf (HM.Just q) = bits (regW q)

  mw : String → ℕ
  mw n = mwOf (lcRegAt cfg n)

  -- A name's width: the machine's, else the function's.
  wOf : HM.Maybe Reg → Maybe ℕ → Maybe ℕ
  wOf HM.Nothing  m = m
  wOf (HM.Just q) _ = just (bits (regW q))

  nameW : String → Maybe ℕ
  nameW n = wOf (lcRegAt cfg n) (W n)

  -- A part's offset among a row's parts, from base up.
  offIn : List String → String → ℕ → Maybe ℕ
  offIn []       x b = nothing
  offIn (p ∷ ps) x b = if x == p then just b else offIn ps x (b + mw p)

  -- A name's place in the rows: a whole (its parts), a part (its whole
  -- and offset), or neither.
  data Role : Set where
    rWhole : List String → Role
    rPart  : String → ℕ → Role
    rPlain : Role

  mutual
    roleIn : Rows → String → Role
    roleIn []              x = rPlain
    roleIn ((w HT., ps) ∷ rs) x = if x == w then rWhole ps else roleOff w (offIn ps x 0) rs x

    roleOff : String → Maybe ℕ → Rows → String → Role
    roleOff w (just o) rs x = rPart w o
    roleOff w nothing  rs x = roleIn rs x

  role : String → Role
  role x = roleIn rows x

  -- The width a name with no role is written at.
  wPl : Maybe ℕ → ℕ → ℕ
  wPl (just k) b = k
  wPl nothing  b = b

  -- A whole's part, from the whole's new value.
  partW : Maybe ℕ → String → ℕ → (String → ℤ) → ℤ
  partW (just o) n X ρ = + slice o (mw n) X
  partW nothing  n X ρ = ρ n

  -- The width a register is written at: its name's, else its own.
  wd : Reg → ℕ
  wd r = wPl (nameW (regName r)) (bits (regW r))

  writeBy : Role → Reg → ℕ → (String → ℤ) → String → ℤ
  writeBy rPlain      r v ρ n = if n == regName r then + mod2 (wd r) (+ v) else ρ n
  writeBy (rWhole ps) r v ρ n = if n == regName r then + mod2 (wd r) (+ v) else partW (offIn ps n 0) n (mod2 (wd r) (+ v)) ρ
  writeBy (rPart w o) r v ρ n =
    if n == regName r then + mod2 (wd r) (+ v)
    else (if n == w then + insert o (wd r) v (mod2 (mw w) (ρ w)) else ρ n)

  write : Reg → ℕ → (String → ℤ) → (String → ℤ)
  write r v ρ n = writeBy (role (regName r)) r v ρ n

  -- A register at its name's width.
  Fits : Reg → Set
  Fits r = nameW (regName r) ≡ just (bits (regW r))

  record Ok (ρ : String → ℤ) : Set where
    field
      ok-range : ∀ n w → nameW n ≡ just w → ρ n ≡ + mod2 w (ρ n)
      ok-part  : ∀ n w o → role n ≡ rPart w o → ρ n ≡ + slice o (mw n) (mod2 (mw w) (ρ w))
  open Ok public

  -- -------------------------------------------------------------------------
  -- Offsets, and the views

  off-none′ : ∀ ps x b → (∀ p → In p ps → x ≡ p → ⊥) → offIn ps x b ≡ nothing
  off-none′ []       x b h = refl
  off-none′ (p ∷ ps) x b h = trans (ifeq-f x p (h p in-here)) (off-none′ ps x (b + mw p) (λ q i → h q (in-there i)))

  -- (names in lists, as Bool and as In)
  in-mem : ∀ n s → In n s → memberN n s ≡ True
  in-mem n (.n ∷ s) in-here      = ∈-here n s
  in-mem n (y ∷ s)  (in-there i) = ∈-there n y s (in-mem n s i)

  notin-head : ∀ n x s → memberN n (x ∷ s) ≡ False → n ≡ x → ⊥
  notin-head n .n s h refl = hb (∉→¬∈ n (n ∷ s) h (∈-here n s))

  notin-tail′ : ∀ n x s → memberN n (x ∷ s) ≡ False → memberN n s ≡ True ⊎ memberN n s ≡ False → memberN n s ≡ False
  notin-tail′ n x s h (inj₁ t) = ⊥-elim (hb (∉→¬∈ n (x ∷ s) h (∈-there n x s t)))
  notin-tail′ n x s h (inj₂ f) = f

  notin-tail : ∀ n x s → memberN n (x ∷ s) ≡ False → memberN n s ≡ False
  notin-tail n x s h = notin-tail′ n x s h (bool (memberN n s))

  notin-In : ∀ n s → memberN n s ≡ False → In n s → ⊥
  notin-In n s h i = hb (∉→¬∈ n s h (in-mem n s i))

  jn : ∀ {b : ℕ} → just b ≡ nothing → ⊥
  jn ()

  -- an offset found: the name is among the parts
  off-in-by : ∀ p ps x b o → offIn (p ∷ ps) x b ≡ just o → (x ≡ p) ⊎ (x ≡ p → ⊥) → In x (p ∷ ps)
  off-in : ∀ ps x b o → offIn ps x b ≡ just o → In x ps
  off-in []       x b o ()
  off-in (p ∷ ps) x b o h = off-in-by p ps x b o h (dec x p)

  off-in-by p ps x b o h (inj₁ refl) = in-here
  off-in-by p ps x b o h (inj₂ ne)   = in-there (off-in ps x (b + mw p) o (trans (sym (ifeq-f x p ne)) h))

  mem-split : ∀ x p ps → (x ≡ p → ⊥) → memberN x ps ≡ False → x ≡ p ⊎ memberN x ps ≡ True → ⊥
  mem-split x p ps ne f (inj₁ e) = ne e
  mem-split x p ps ne f (inj₂ t′) = tf (trans (sym t′) f)

  mem-cons-f′ : ∀ x p ps → (x ≡ p → ⊥) → memberN x ps ≡ False → memberN x (p ∷ ps) ≡ True ⊎ memberN x (p ∷ ps) ≡ False → memberN x (p ∷ ps) ≡ False
  mem-cons-f′ x p ps ne f (inj₁ t) = ⊥-elim (mem-split x p ps ne f (∈-∷ x p ps t))
  mem-cons-f′ x p ps ne f (inj₂ g) = g

  mem-cons-f : ∀ x p ps → (x ≡ p → ⊥) → memberN x ps ≡ False → memberN x (p ∷ ps) ≡ False
  mem-cons-f x p ps ne f = mem-cons-f′ x p ps ne f (bool (memberN x (p ∷ ps)))

  -- none found: it is not
  off-out-by : ∀ p ps x b → offIn (p ∷ ps) x b ≡ nothing → (x ≡ p) ⊎ (x ≡ p → ⊥) → memberN x (p ∷ ps) ≡ False
  off-out : ∀ ps x b → offIn ps x b ≡ nothing → memberN x ps ≡ False
  off-out []       x b h = refl
  off-out (p ∷ ps) x b h = off-out-by p ps x b h (dec x p)

  off-out-by p ps x b h (inj₁ refl) = ⊥-elim (jn (trans (sym (ifeq-t x x refl)) h))
  off-out-by p ps x b h (inj₂ ne)   = mem-cons-f x p ps ne (off-out ps x (b + mw p) (trans (sym (ifeq-f x p ne)) h))

  off-found-tail : ∀ p ps n b → (n ≡ p → ⊥) → n ≡ p ⊎ memberN n ps ≡ True → Σ ℕ (λ o → offIn (p ∷ ps) n b ≡ just o)
  off-found-by : ∀ p ps n b → memberN n (p ∷ ps) ≡ True → (n ≡ p) ⊎ (n ≡ p → ⊥) → Σ ℕ (λ o → offIn (p ∷ ps) n b ≡ just o)
  off-found : ∀ ps n b → memberN n ps ≡ True → Σ ℕ (λ o → offIn ps n b ≡ just o)
  off-found []       n b ()
  off-found (p ∷ ps) n b h = off-found-by p ps n b h (dec n p)
  off-found-by p ps n b h (inj₁ refl) = b , ifeq-t n n refl
  off-found-by p ps n b h (inj₂ ne)   = off-found-tail p ps n b ne (∈-∷ n p ps h)

  off-found-tail p ps n b ne (inj₁ e) = ⊥-elim (ne e)
  off-found-tail p ps n b ne (inj₂ t) = proj₁ (off-found ps n (b + mw p) t) , trans (ifeq-f n p ne) (proj₂ (off-found ps n (b + mw p) t))

  -- -------------------------------------------------------------------------
  -- A name's role, as the views (Model.agda) see it

  data VR (x : String) : Role → HM.Maybe (List String HT.× List String) → Set where
    vr-w : ∀ ps → VR x (rWhole ps) (HM.Just ((x ∷ ps) HT., ps))
    vr-p : ∀ w o → VR x (rPart w o) (HM.Just ((x ∷ w ∷ []) HT., []))
    vr-n : VR x rPlain HM.Nothing

  vr-off : ∀ w qs rs x → (m : Maybe ℕ) → offIn qs x 0 ≡ m → VR x (roleIn rs x) (viewOf rs x)
         → VR x (roleOff w m rs x) (if memberN x qs then HM.Just ((x ∷ w ∷ []) HT., []) else viewOf rs x)
  vr-off w qs rs x (just o) e ih = subst (VR x (rPart w o)) (sym (if-T (in-mem x qs (off-in qs x 0 o e)))) (vr-p w o)
  vr-off w qs rs x nothing  e ih = subst (VR x (roleIn rs x)) (sym (if-F (off-out qs x 0 e))) ih

  role-view-by : ∀ w qs rs x → (x ≡ w) ⊎ (x ≡ w → ⊥) → VR x (roleIn ((w HT., qs) ∷ rs) x) (viewOf ((w HT., qs) ∷ rs) x)
  role-view : ∀ rs x → VR x (roleIn rs x) (viewOf rs x)
  role-view []                 x = vr-n
  role-view ((w HT., qs) ∷ rs) x = role-view-by w qs rs x (dec x w)

  role-view-by w qs rs .w (inj₁ refl) =
    subst₂ (VR w) (sym (ifeq-t w w refl)) (sym (ifeq-t w w refl)) (vr-w qs)
  role-view-by w qs rs x (inj₂ ne) =
    subst₂ (VR x) (sym (ifeq-f x w ne)) (sym (ifeq-f x w ne)) (vr-off w qs rs x (offIn qs x 0) refl (role-view rs x))

  -- -------------------------------------------------------------------------
  -- frame: a write leaves what it does not overlap

  partW-none : ∀ ps n X ρ → memberN n ps ≡ False → partW (offIn ps n 0) n X ρ ≡ ρ n
  partW-none ps n X ρ h = cong (λ m → partW m n X ρ) (off-none′ ps n 0 (λ p i e → notin-In n ps h (subst (λ z → In z ps) (sym e) i)))

  frame-by : ∀ r v ρ n R V → VR (regName r) R V → memberN n (HM.maybe (regName r ∷ []) HT.fst V) ≡ False → writeBy R r v ρ n ≡ ρ n
  frame-by r v ρ n .rPlain .HM.Nothing vr-n h = ifeq-f n (regName r) (notin-head n (regName r) [] h)
  frame-by r v ρ n .(rWhole ps) ._ (vr-w ps) h =
    trans (ifeq-f n (regName r) (notin-head n (regName r) ps h)) (partW-none ps n _ ρ (notin-tail n (regName r) ps h))
  frame-by r v ρ n .(rPart w o) ._ (vr-p w o) h =
    trans (ifeq-f n (regName r) (notin-head n (regName r) (w ∷ []) h))
          (ifeq-f n w (notin-head n w [] (notin-tail n (regName r) (w ∷ []) h)))

  frame : ∀ r v ρ n → memberN n (overlapsOf rows (regName r)) ≡ False → write r v ρ n ≡ ρ n
  frame r v ρ n h = frame-by r v ρ n (role (regName r)) (viewOf rows (regName r)) (role-view rows (regName r)) h

  -- -------------------------------------------------------------------------
  -- local: each name it changes, it changes from that name alone

  partW-local : ∀ m n X ρ ρ′ → ρ n ≡ ρ′ n → partW m n X ρ ≡ partW m n X ρ′
  partW-local (just o) n X ρ ρ′ e = refl
  partW-local nothing  n X ρ ρ′ e = e

  local-part : ∀ (r : Reg) (v : ℕ) (w : String) (o : ℕ) (ρ ρ′ : String → ℤ) (n : String) → ρ n ≡ ρ′ n → (n ≡ w) ⊎ (n ≡ w → ⊥)
             → (if n == w then + insert o (wd r) v (mod2 (mw w) (ρ w)) else ρ n) ≡ (if n == w then + insert o (wd r) v (mod2 (mw w) (ρ′ w)) else ρ′ n)
  local-part r v w o ρ ρ′ .w e (inj₁ refl) =
    trans (ifeq-t w w refl) (trans (cong (λ z → + insert o (wd r) v (mod2 (mw w) z)) e) (sym (ifeq-t w w refl)))
  local-part r v w o ρ ρ′ n e (inj₂ ne) = trans (ifeq-f n w ne) (trans e (sym (ifeq-f n w ne)))

  local-by : ∀ R r v ρ ρ′ n → ρ n ≡ ρ′ n → writeBy R r v ρ n ≡ writeBy R r v ρ′ n
  local-by rPlain      r v ρ ρ′ n e = cong (λ z → if n == regName r then + mod2 (wd r) (+ v) else z) e
  local-by (rWhole ps) r v ρ ρ′ n e =
    cong (λ z → if n == regName r then + mod2 (wd r) (+ v) else z) (partW-local (offIn ps n 0) n (mod2 (wd r) (+ v)) ρ ρ′ e)
  local-by (rPart w o) r v ρ ρ′ n e =
    cong (λ z → if n == regName r then + mod2 (wd r) (+ v) else z) (local-part r v w o ρ ρ′ n e (dec n w))

  local : ∀ r v ρ ρ′ n → ρ n ≡ ρ′ n → write r v ρ n ≡ write r v ρ′ n
  local r v ρ ρ′ n e = local-by (role (regName r)) r v ρ ρ′ n e

  -- -------------------------------------------------------------------------
  -- covers: what it wholly covers, from nothing

  -- the register itself
  self-by : ∀ R r v ρ → writeBy R r v ρ (regName r) ≡ + mod2 (wd r) (+ v)
  self-by rPlain      r v ρ = ifeq-t (regName r) (regName r) refl
  self-by (rWhole ps) r v ρ = ifeq-t (regName r) (regName r) refl
  self-by (rPart w o) r v ρ = ifeq-t (regName r) (regName r) refl

  covers-view : ∀ r v ρ ρ′ n R V → VR (regName r) R V → (n ≡ regName r → ⊥) → memberN n (HM.maybe [] HT.snd V) ≡ True
              → writeBy R r v ρ n ≡ writeBy R r v ρ′ n
  covers-view r v ρ ρ′ n .rPlain .HM.Nothing vr-n ne ()
  covers-view r v ρ ρ′ n .(rPart w o) ._ (vr-p w o) ne ()
  covers-view r v ρ ρ′ n .(rWhole ps) ._ (vr-w ps) ne h =
    trans (ifeq-f n (regName r) ne)
          (trans (cong (λ m → partW m n (mod2 (wd r) (+ v)) ρ) (proj₂ (off-found ps n 0 h)))
                 (trans (sym (cong (λ m → partW m n (mod2 (wd r) (+ v)) ρ′) (proj₂ (off-found ps n 0 h)))) (sym (ifeq-f n (regName r) ne))))

  covers-n : ∀ r v ρ ρ′ n → memberN n (viewParts rows (regName r)) ≡ True → (n ≡ regName r) ⊎ (n ≡ regName r → ⊥)
           → write r v ρ n ≡ write r v ρ′ n
  covers-by : ∀ r v ρ ρ′ n → n ≡ regName r ⊎ memberN n (viewParts rows (regName r)) ≡ True → write r v ρ n ≡ write r v ρ′ n
  covers-by r v ρ ρ′ .(regName r) (inj₁ refl) = trans (self-by (role (regName r)) r v ρ) (sym (self-by (role (regName r)) r v ρ′))
  covers-by r v ρ ρ′ n (inj₂ h) = covers-n r v ρ ρ′ n h (dec n (regName r))

  covers-n r v ρ ρ′ .(regName r) h (inj₁ refl) = trans (self-by (role (regName r)) r v ρ) (sym (self-by (role (regName r)) r v ρ′))
  covers-n r v ρ ρ′ n h (inj₂ ne) = covers-view r v ρ ρ′ n (role (regName r)) (viewOf rows (regName r)) (role-view rows (regName r)) ne h

  covers : ∀ r v ρ ρ′ n → memberN n (partsOf rows (regName r)) ≡ True → write r v ρ n ≡ write r v ρ′ n
  covers r v ρ ρ′ n h = covers-by r v ρ ρ′ n (∈-∷ n (regName r) (viewParts rows (regName r)) h)

  -- -------------------------------------------------------------------------
  -- write-read: a register that fits, written, reads as what was written

  fits-same : ∀ r q → regName r ≡ regName q → regW r ≡ regW q → Fits q → Fits r
  fits-same r q en ew f = trans (cong nameW en) (trans f (cong (λ w → just (bits w)) (sym ew)))

  wd-fits : ∀ r → Fits r → wd r ≡ bits (regW r)
  wd-fits r h = cong (λ m → wPl m (bits (regW r))) h

  write-read : ∀ r v ρ → Fits r → v < 2 ^ bits (regW r) → mod2 (bits (regW r)) (write r v ρ (regName r)) ≡ v
  write-read r v ρ f lt =
    trans (cong (mod2 (bits (regW r))) (trans (self-by (role (regName r)) r v ρ) (cong (λ k → + mod2 k (+ v)) (wd-fits r f))))
          (trans (mod2-mod2 (bits (regW r)) (+ v)) (mod2-small (bits (regW r)) v lt))

  -- A register with room in its name: written at least its width.
  Room : Reg → Set
  Room r = bits (regW r) ≤ wd r

  fits-room : ∀ r → Fits r → Room r
  fits-room r h = subst (bits (regW r) ≤_) (sym (wd-fits r h)) nle-refl

  write-room : ∀ r v ρ → Room r → v < 2 ^ bits (regW r) → mod2 (bits (regW r)) (write r v ρ (regName r)) ≡ v
  write-room r v ρ h lt =
    trans (cong (mod2 (bits (regW r))) (self-by (role (regName r)) r v ρ))
          (trans (LawsM.mod2-mod2 h v) (mod2-small (bits (regW r)) v lt))

  -- -------------------------------------------------------------------------
  -- What a write gives at each name

  data At (r : Reg) (v : ℕ) (ρ : String → ℤ) (n : String) : Set where
    at-self  : n ≡ regName r → write r v ρ n ≡ + mod2 (wd r) (+ v) → At r v ρ n
    at-part  : ∀ ps o → role (regName r) ≡ rWhole ps → offIn ps n 0 ≡ just o → (n ≡ regName r → ⊥)
             → write r v ρ n ≡ + slice o (mw n) (mod2 (wd r) (+ v)) → At r v ρ n
    at-whole : ∀ o → role (regName r) ≡ rPart n o → (n ≡ regName r → ⊥)
             → write r v ρ n ≡ + insert o (wd r) v (mod2 (mw n) (ρ n)) → At r v ρ n
    at-same  : (n ≡ regName r → ⊥) → (∀ ps o → role (regName r) ≡ rWhole ps → offIn ps n 0 ≡ just o → ⊥)
             → (∀ o → role (regName r) ≡ rPart n o → ⊥) → write r v ρ n ≡ ρ n → At r v ρ n

  rw-rp : ∀ {ps w o} → rWhole ps ≡ rPart w o → ⊥
  rw-rp ()
  rp-rw : ∀ {ps w o} → rPart w o ≡ rWhole ps → ⊥
  rp-rw ()
  rn-rw : ∀ {ps} → rPlain ≡ rWhole ps → ⊥
  rn-rw ()
  rn-rp : ∀ {w o} → rPlain ≡ rPart w o → ⊥
  rn-rp ()
  rw-inj : ∀ {ps qs} → rWhole ps ≡ rWhole qs → ps ≡ qs
  rw-inj refl = refl
  rp-inj₁ : ∀ {w w′ o o′} → rPart w o ≡ rPart w′ o′ → w ≡ w′
  rp-inj₁ refl = refl
  rp-inj₂ : ∀ {w w′ o o′} → rPart w o ≡ rPart w′ o′ → o ≡ o′
  rp-inj₂ refl = refl

  at-wh : ∀ r v ρ n ps → role (regName r) ≡ rWhole ps → (n ≡ regName r → ⊥) → (m : Maybe ℕ) → offIn ps n 0 ≡ m → At r v ρ n
  at-pt : ∀ r v ρ n w o → role (regName r) ≡ rPart w o → (n ≡ regName r → ⊥) → (n ≡ w) ⊎ (n ≡ w → ⊥) → At r v ρ n
  at-by : ∀ r v ρ n R → role (regName r) ≡ R → (n ≡ regName r) ⊎ (n ≡ regName r → ⊥) → At r v ρ n
  at-by r v ρ .(regName r) R e (inj₁ refl) = at-self refl (self-by (role (regName r)) r v ρ)
  at-by r v ρ n rPlain e (inj₂ ne) =
    at-same ne (λ ps o h _ → rn-rw (trans (sym e) h)) (λ o h → rn-rp (trans (sym e) h))
      (trans (cong (λ R → writeBy R r v ρ n) e) (ifeq-f n (regName r) ne))
  at-by r v ρ n (rWhole ps) e (inj₂ ne) = at-wh r v ρ n ps e ne (offIn ps n 0) refl
  at-by r v ρ n (rPart w o) e (inj₂ ne) = at-pt r v ρ n w o e ne (dec n w)

  at-wh r v ρ n ps e ne (just o) h =
    at-part ps o e h ne (trans (cong (λ R → writeBy R r v ρ n) e) (trans (ifeq-f n (regName r) ne) (cong (λ m → partW m n (mod2 (wd r) (+ v)) ρ) h)))
  at-wh r v ρ n ps e ne nothing  h =
    at-same ne (λ qs o h′ i → jn (trans (sym i) (trans (cong (λ l → offIn l n 0) (rw-inj (trans (sym h′) e))) h)))
               (λ o h′ → rw-rp (trans (sym e) h′))
      (trans (cong (λ R → writeBy R r v ρ n) e) (trans (ifeq-f n (regName r) ne) (cong (λ m → partW m n (mod2 (wd r) (+ v)) ρ) h)))

  at-pt r v ρ .w w o e ne (inj₁ refl) =
    at-whole o e ne (trans (cong (λ R → writeBy R r v ρ w) e) (trans (ifeq-f w (regName r) ne) (ifeq-t w w refl)))
  at-pt r v ρ n w o e ne (inj₂ nw) =
    at-same ne (λ ps o′ h _ → rp-rw (trans (sym e) h)) (λ o′ h → nw (sym (rp-inj₁ (trans (sym e) h))))
      (trans (cong (λ R → writeBy R r v ρ n) e) (trans (ifeq-f n (regName r) ne) (ifeq-f n w nw)))

  at : ∀ r v ρ n → At r v ρ n
  at r v ρ n = at-by r v ρ n (role (regName r)) refl (dec n (regName r))

  just-inj : ∀ {a b : ℕ} → just a ≡ just b → a ≡ b
  just-inj refl = refl

  +-inj : ∀ {a b : ℕ} → + a ≡ + b → a ≡ b
  +-inj refl = refl

  -- -------------------------------------------------------------------------
  -- The rows well formed: a whole's parts are its parts, each a machine
  -- register within it, two of them apart. (Decided of each model.)

  nil-cons : ∀ {h : String} {hs} → [] ≡ h ∷ hs → ⊥
  nil-cons ()

  data Nodup : List String → Set where
    nd-[] : Nodup []
    nd-∷  : ∀ {x xs} → memberN x xs ≡ False → Nodup xs → Nodup (x ∷ xs)

  sumMW : List String → ℕ
  sumMW []       = 0
  sumMW (p ∷ ps) = mw p + sumMW ps

  -- (the split, as the views give it)
  wa : ∀ m → HM.maybe 0 (λ q → bitsI (regW q)) m ≡ + mwOf m
  wa HM.Nothing  = refl
  wa (HM.Just q) = bitsI-ok (regW q)

  sw : ∀ ps → sumWidths (lcRegAt cfg) ps ≡ + sumMW ps
  sw []       = refl
  sw (p ∷ ps) = cong₂ addI (wa (lcRegAt cfg p)) (sw ps)

  -- -------------------------------------------------------------------------
  -- okMix: two states that can be, mixed by names closed under overlap,
  -- one that can be (a part's view lists its whole)

  part-ov-v : ∀ n w o R V → VR n R V → R ≡ rPart w o → memberN w (HM.maybe (n ∷ []) HT.fst V) ≡ True
  part-ov-v n w o .(rPart w′ o′) _ (vr-p w′ o′) refl = ∈-there w n (w ∷ []) (∈-here w [])
  part-ov-v n w o .(rWhole ps) _ (vr-w ps) ()
  part-ov-v n w o .rPlain _ vr-n ()

  part-ov : ∀ n w o → role n ≡ rPart w o → memberN w (overlapsOf rows n) ≡ True
  part-ov n w o h = part-ov-v n w o (role n) (viewOf rows n) (role-view rows n) h

  mix-b : ∀ (S : String → Bool) (ρ₁ ρ₂ : String → ℤ) n (b : Bool) → S n ≡ b → (Bo.if S n then ρ₁ n else ρ₂ n) ≡ (Bo.if b then ρ₁ n else ρ₂ n)
  mix-b S ρ₁ ρ₂ n b e = cong (λ c → Bo.if c then ρ₁ n else ρ₂ n) e

  mix-range : ∀ (S : String → Bool) ρ₁ ρ₂ n w (b : Bool) → S n ≡ b → Ok ρ₁ → Ok ρ₂ → nameW n ≡ just w
            → (Bo.if S n then ρ₁ n else ρ₂ n) ≡ + mod2 w (Bo.if S n then ρ₁ n else ρ₂ n)
  mix-range S ρ₁ ρ₂ n w True  e o₁ o₂ h = trans (mix-b S ρ₁ ρ₂ n True e) (trans (ok-range o₁ n w h) (cong (λ z → + mod2 w z) (sym (mix-b S ρ₁ ρ₂ n True e))))
  mix-range S ρ₁ ρ₂ n w False e o₁ o₂ h = trans (mix-b S ρ₁ ρ₂ n False e) (trans (ok-range o₂ n w h) (cong (λ z → + mod2 w z) (sym (mix-b S ρ₁ ρ₂ n False e))))

  mix-part : ∀ (S : String → Bool) ρ₁ ρ₂ n w o (b : Bool) → S n ≡ b → S w ≡ b → Ok ρ₁ → Ok ρ₂ → role n ≡ rPart w o
           → (Bo.if S n then ρ₁ n else ρ₂ n) ≡ + slice o (mw n) (mod2 (mw w) (Bo.if S w then ρ₁ w else ρ₂ w))
  mix-part S ρ₁ ρ₂ n w o True  e ew o₁ o₂ h =
    trans (mix-b S ρ₁ ρ₂ n True e) (trans (ok-part o₁ n w o h) (cong (λ z → + slice o (mw n) (mod2 (mw w) z)) (sym (mix-b S ρ₁ ρ₂ w True ew))))
  mix-part S ρ₁ ρ₂ n w o False e ew o₁ o₂ h =
    trans (mix-b S ρ₁ ρ₂ n False e) (trans (ok-part o₂ n w o h) (cong (λ z → + slice o (mw n) (mod2 (mw w) z)) (sym (mix-b S ρ₁ ρ₂ w False ew))))

  ok-mix : (∀ n → lcOverlaps cfg n ≡ overlapsOf rows n) → ∀ (S : String → Bool) ρ₁ ρ₂
         → (∀ n m → memberN m (lcOverlaps cfg n) ≡ True → S n ≡ S m) → Ok ρ₁ → Ok ρ₂ → Ok (λ m → Bo.if S m then ρ₁ m else ρ₂ m)
  ok-mix cfg-ov S ρ₁ ρ₂ cl o₁ o₂ = record
    { ok-range = λ n w h → mix-range S ρ₁ ρ₂ n w (S n) refl o₁ o₂ h
    ; ok-part  = λ n w o h → mix-part S ρ₁ ρ₂ n w o (S n) refl
                   (sym (cl n w (subst (λ l → memberN w l ≡ True) (sym (cfg-ov n)) (part-ov n w o h)))) o₁ o₂ h }

  -- -------------------------------------------------------------------------
  -- wFrame: in the flat model (no rows: each name overlaps itself alone),
  -- a write changes its own name alone

  one-mem : ∀ n x (b : Bool) → (n == x) ≡ b → (n ≡ x → ⊥) → memberN n (x ∷ []) ≡ False
  one-mem n x True  e ne = ⊥-elim (ne (eqS n x e))
  one-mem n x False e ne = cong (λ b → b || False) e

  flat-frame : rows ≡ [] → ∀ r v ρ n → (n ≡ regName r → ⊥) → write r v ρ n ≡ ρ n
  flat-frame e r v ρ n ne =
    frame r v ρ n (subst (λ rs → memberN n (overlapsOf rs (regName r)) ≡ False) (sym e) (one-mem n (regName r) (n == regName r) refl ne))

  module Laws
    (wf-mach  : ∀ n → (role n ≡ rPlain → ⊥) → nameW n ≡ just (mw n))
    (wf-wp    : ∀ x ps p o → role x ≡ rWhole ps → offIn ps p 0 ≡ just o → role p ≡ rPart x o)
    (wf-pw    : ∀ p w o → role p ≡ rPart w o → Σ (List String) (λ ps → (role w ≡ rWhole ps) × (offIn ps p 0 ≡ just o)))
    (wf-fit   : ∀ p w o → role p ≡ rPart w o → o + mw p ≤ mw w)
    (wf-apart : ∀ p q w op oq → role p ≡ rPart w op → role q ≡ rPart w oq → (p ≡ q → ⊥) → Apart op (mw p) oq (mw q))
    (wf-reg   : ∀ x ps → role x ≡ rWhole ps → ∀ q → In q ps → Σ Reg (λ q′ → (lcRegAt cfg q ≡ HM.Just q′) × (regName q′ ≡ q)))
    (wf-nodup : ∀ x ps → role x ≡ rWhole ps → Nodup ps)
    (wf-low   : ∀ x ps p → role x ≡ rWhole ps → splitOf rows (lcRegAt cfg) x ≡ [] → memberN p ps ≡ True → offIn ps p 0 ≡ just 0)
    (cfg-split : ∀ n → lcSplit cfg n ≡ splitOf rows (lcRegAt cfg) n)
    (cfg-parts : ∀ n → lcParts cfg n ≡ partsOf rows n) where

    rn-rp′ : ∀ {w o} → rPart w o ≡ rPlain → ⊥
    rn-rp′ ()

    -- a part is no whole, a whole no part
    part-not-whole : ∀ p w o ps → role p ≡ rPart w o → role p ≡ rWhole ps → ⊥
    part-not-whole p w o ps h h′ = rp-rw (trans (sym h) h′)

    -- what a write gives, by the role of what is written
    same-of : ∀ {r v ρ n} → At r v ρ n → (n ≡ regName r → ⊥) → (∀ ps o → role (regName r) ≡ rWhole ps → offIn ps n 0 ≡ just o → ⊥)
            → (∀ o → role (regName r) ≡ rPart n o → ⊥) → write r v ρ n ≡ ρ n
    same-of (at-self e _)           ne _  _  = ⊥-elim (ne e)
    same-of (at-part ps o e i _ _)  _  nw _  = ⊥-elim (nw ps o e i)
    same-of (at-whole o e _ _)      _  _  np = ⊥-elim (np o e)
    same-of (at-same _ _ _ eq)      _  _  _  = eq

    part-of : ∀ {r v ρ n ps o} → At r v ρ n → role (regName r) ≡ rWhole ps → offIn ps n 0 ≡ just o
            → write r v ρ n ≡ + slice o (mw n) (mod2 (wd r) (+ v))
    part-of {r} {ps = ps} {o} (at-self refl _) e i = ⊥-elim (part-not-whole (regName r) (regName r) o ps (wf-wp (regName r) ps (regName r) o e i) e)
    part-of {r} {v} {ρ} {n} {ps} {o} (at-part ps′ o′ e′ i′ _ eq) e i =
      trans eq (cong (λ k → + slice k (mw n) (mod2 (wd r) (+ v))) (just-inj (trans (sym i′) (trans (cong (λ l → offIn l n 0) (rw-inj (trans (sym e′) e))) i))))
    part-of (at-whole o′ e′ _ _) e i = ⊥-elim (rp-rw (trans (sym e′) e))
    part-of {ps = ps} {o} (at-same _ nw _ _) e i = ⊥-elim (nw ps o e i)

    whole-of : ∀ {r v ρ n o} → At r v ρ n → role (regName r) ≡ rPart n o
             → write r v ρ n ≡ + insert o (wd r) v (mod2 (mw n) (ρ n))
    whole-of {r} {o = o} (at-self refl _) e =
      ⊥-elim (part-not-whole (regName r) (regName r) o (proj₁ (wf-pw (regName r) (regName r) o e)) e (proj₁ (proj₂ (wf-pw (regName r) (regName r) o e))))
    whole-of (at-part ps o′ e′ _ _ _) e = ⊥-elim (rw-rp (trans (sym e′) e))
    whole-of {r} {v} {ρ} {n} {o} (at-whole o′ e′ _ eq) e = trans eq (cong (λ k → + insert k (wd r) v (mod2 (mw n) (ρ n))) (rp-inj₂ (trans (sym e′) e)))
    whole-of {o = o} (at-same _ _ np _) e = ⊥-elim (np o e)

    -- a name with a role is a machine register, at the model's width
    wd-row : ∀ r R → role (regName r) ≡ R → (R ≡ rPlain → ⊥) → wd r ≡ mw (regName r)
    wd-row r R e nr = cong (λ m → wPl m (bits (regW r))) (wf-mach (regName r) (λ h → nr (trans (sym e) h)))

    -- -----------------------------------------------------------------------
    -- write-ok

    range-at : ∀ r v ρ n w₀ → Ok ρ → nameW n ≡ just w₀ → At r v ρ n → write r v ρ n ≡ + mod2 w₀ (write r v ρ n)
    range-at r v ρ .(regName r) w₀ o h (at-self refl eq) =
      trans eq (cong +_ (trans (cong (λ k → mod2 k (+ v)) (cong (λ m → wPl m (bits (regW r))) h))
                               (sym (trans (cong (mod2 w₀) eq) (trans (cong (λ k → mod2 w₀ (+ mod2 k (+ v))) (cong (λ m → wPl m (bits (regW r))) h)) (mod2-mod2 w₀ (+ v)))))))
    range-at r v ρ n w₀ o h (at-part ps o′ e i ne eq) =
      trans eq (cong +_ (sym (trans (cong (mod2 w₀) eq)
        (trans (cong (λ k → mod2 k (+ slice o′ (mw n) (mod2 (wd r) (+ v)))) (just-inj (trans (sym h) (wf-mach n (λ h′ → rn-rp (trans (sym h′) (wf-wp (regName r) ps n o′ e i)))))))
               (mod2-small (mw n) _ (slice-< o′ (mw n) _))))))
    range-at r v ρ n w₀ o h (at-whole o′ e ne eq) =
      trans eq (cong +_ (sym (trans (cong (mod2 w₀) eq)
        (trans (cong (λ k → mod2 k (+ insert o′ (wd r) v (mod2 (mw n) (ρ n)))) (just-inj (trans (sym h) (wf-mach n (λ h′ → rn-rw (trans (sym h′) (proj₁ (proj₂ (wf-pw (regName r) n o′ e)))))))))
               (mod2-small (mw n) _ (ins-< o′ (wd r) (mw n) v (mod2 (mw n) (ρ n)) (mod2-< (mw n) (ρ n))
                                          (subst (λ k → o′ + k ≤ mw n) (sym (wd-row r (rPart n o′) e rn-rp′)) (wf-fit (regName r) n o′ e))))))))
    range-at r v ρ n w₀ o h (at-same _ _ _ eq) = trans eq (trans (ok-range o n w₀ h) (cong (λ z → + mod2 w₀ z) (sym eq)))


    -- a part, after a write, is still those bits of its whole
    whole-role : ∀ p w o → role p ≡ rPart w o → (role w ≡ rPlain → ⊥)
    whole-role p w o h e = rn-rw (trans (sym e) (proj₁ (proj₂ (wf-pw p w o h))))

    part-role : ∀ p w o → role p ≡ rPart w o → (role p ≡ rPlain → ⊥)
    part-role p w o h e = rn-rp (trans (sym e) h)

    not-self-whole : ∀ p w o → role p ≡ rPart w o → p ≡ w → ⊥
    not-self-whole p .p o h refl = part-not-whole p p o (proj₁ (wf-pw p p o h)) h (proj₁ (proj₂ (wf-pw p p o h)))

    mod-ins : ∀ o k w v X → X < 2 ^ w → o + k ≤ w → mod2 w (+ insert o k v X) ≡ insert o k v X
    mod-ins o k w v X lt le = mod2-small w _ (ins-< o k w v X lt le)

    -- (the part written)
    pa-self : ∀ r v ρ w o → role (regName r) ≡ rPart w o
            → write r v ρ (regName r) ≡ + slice o (mw (regName r)) (mod2 (mw w) (write r v ρ w))
    pa-self r v ρ w o h =
      trans (self-by (role (regName r)) r v ρ)
        (cong +_ (sym (trans (cong (λ z → slice o (mw (regName r)) (mod2 (mw w) z)) (whole-of (at r v ρ w) h))
          (trans (cong (slice o (mw (regName r))) (mod-ins o (wd r) (mw w) v (mod2 (mw w) (ρ w)) (mod2-< (mw w) (ρ w))
                                                     (subst (λ k → o + k ≤ mw w) (sym (wd-row r (rPart w o) h rn-rp′)) (wf-fit (regName r) w o h))))
                 (trans (cong (λ k → slice o k (insert o (wd r) v (mod2 (mw w) (ρ w)))) (sym (wd-row r (rPart w o) h rn-rp′)))
                        (slice-ins o (wd r) v (mod2 (mw w) (ρ w))))))))

    -- (its whole written)
    pa-whole : ∀ r v ρ n o → role n ≡ rPart (regName r) o → (n ≡ regName r → ⊥)
             → write r v ρ n ≡ + slice o (mw n) (mod2 (mw (regName r)) (write r v ρ (regName r)))
    pa-whole r v ρ n o h ne =
      trans (part-of (at r v ρ n) (proj₁ (proj₂ (wf-pw n (regName r) o h))) (proj₂ (proj₂ (wf-pw n (regName r) o h))))
        (cong (λ z → + slice o (mw n) z)
          (sym (trans (cong (mod2 (mw (regName r))) (self-by (role (regName r)) r v ρ))
                      (trans (cong (λ k → mod2 (mw (regName r)) (+ mod2 k (+ v))) (wd-row r (rWhole _) (proj₁ (proj₂ (wf-pw n (regName r) o h))) (λ ())))
                             (trans (mod2-mod2 (mw (regName r)) (+ v)) (cong (λ k → mod2 k (+ v)) (sym (wd-row r (rWhole _) (proj₁ (proj₂ (wf-pw n (regName r) o h))) (λ ())))))))))

    -- (a part of the same whole written)
    pa-sib : ∀ r v ρ n w o o′ → Ok ρ → role n ≡ rPart w o → role (regName r) ≡ rPart w o′ → (n ≡ regName r → ⊥)
           → write r v ρ n ≡ + slice o (mw n) (mod2 (mw w) (write r v ρ w))
    pa-sib r v ρ n w o o′ ok h ex ne =
      trans (same-of (at r v ρ n) ne (λ ps o″ e _ → rp-rw (trans (sym ex) e))
                     (λ o″ e → not-self-whole n w o h (sym (rp-inj₁ (trans (sym ex) e)))))
        (trans (ok-part ok n w o h)
          (cong +_ (sym (trans (cong (λ z → slice o (mw n) (mod2 (mw w) z)) (whole-of (at r v ρ w) ex))
            (trans (cong (slice o (mw n)) (mod-ins o′ (wd r) (mw w) v (mod2 (mw w) (ρ w)) (mod2-< (mw w) (ρ w))
                              (subst (λ k → o′ + k ≤ mw w) (sym (wd-row r (rPart w o′) ex rn-rp′)) (wf-fit (regName r) w o′ ex))))
                   (slice-apart o′ (wd r) o (mw n) v (mod2 (mw w) (ρ w))
                     (subst (λ k → Apart o′ k o (mw n)) (sym (wd-row r (rPart w o′) ex rn-rp′))
                            (wf-apart (regName r) n w o′ o ex h (λ e → ne (sym e))))))))))

    -- (anything else written: neither changes)
    pa-other : ∀ r v ρ n w o → Ok ρ → role n ≡ rPart w o → (n ≡ regName r → ⊥) → (w ≡ regName r → ⊥)
             → (∀ o′ → role (regName r) ≡ rPart w o′ → ⊥)
             → write r v ρ n ≡ + slice o (mw n) (mod2 (mw w) (write r v ρ w))
    pa-other r v ρ n w o ok h ne nw sib =
      trans (same-of (at r v ρ n) ne
               (λ ps o′ e i → nw (rp-inj₁ (trans (sym h) (wf-wp (regName r) ps n o′ e i))))
               (λ o′ e → part-not-whole n w o (proj₁ (wf-pw (regName r) n o′ e)) h (proj₁ (proj₂ (wf-pw (regName r) n o′ e)))))
        (trans (ok-part ok n w o h)
          (cong (λ z → + slice o (mw n) (mod2 (mw w) z))
            (sym (same-of (at r v ρ w) nw
                    (λ ps o′ e i → part-not-whole w (regName r) o′ (proj₁ (wf-pw n w o h)) (wf-wp (regName r) ps w o′ e i) (proj₁ (proj₂ (wf-pw n w o h))))
                    sib))))

    po4 : ∀ r v ρ n w o w′ o′ → Ok ρ → role n ≡ rPart w o → (n ≡ regName r → ⊥) → (w ≡ regName r → ⊥) → role (regName r) ≡ rPart w′ o′
        → (w′ ≡ w) ⊎ (w′ ≡ w → ⊥) → write r v ρ n ≡ + slice o (mw n) (mod2 (mw w) (write r v ρ w))
    po3 : ∀ r v ρ n w o → Ok ρ → role n ≡ rPart w o → (n ≡ regName r → ⊥) → (w ≡ regName r → ⊥) → (R : Role) → role (regName r) ≡ R
        → write r v ρ n ≡ + slice o (mw n) (mod2 (mw w) (write r v ρ w))
    po3 r v ρ n w o ok h ne nw rPlain      e = pa-other r v ρ n w o ok h ne nw (λ o′ e′ → rn-rp (trans (sym e) e′))
    po3 r v ρ n w o ok h ne nw (rWhole ps) e = pa-other r v ρ n w o ok h ne nw (λ o′ e′ → rw-rp (trans (sym e) e′))
    po3 r v ρ n w o ok h ne nw (rPart w′ o′) e = po4 r v ρ n w o w′ o′ ok h ne nw e (dec w′ w)

    po4 r v ρ n w o .w o′ ok h ne nw e (inj₁ refl) = pa-sib r v ρ n w o o′ ok h e ne
    po4 r v ρ n w o w′ o′ ok h ne nw e (inj₂ nw′) = pa-other r v ρ n w o ok h ne nw (λ o″ e′ → nw′ (rp-inj₁ (trans (sym e) e′)))

    po2 : ∀ r v ρ n w o → Ok ρ → role n ≡ rPart w o → (n ≡ regName r → ⊥) → (w ≡ regName r) ⊎ (w ≡ regName r → ⊥)
        → write r v ρ n ≡ + slice o (mw n) (mod2 (mw w) (write r v ρ w))
    po2 r v ρ n .(regName r) o ok h ne (inj₁ refl) = pa-whole r v ρ n o h ne
    po2 r v ρ n w o ok h ne (inj₂ nw) = po3 r v ρ n w o ok h ne nw (role (regName r)) refl

    po1 : ∀ r v ρ n w o → Ok ρ → role n ≡ rPart w o → (n ≡ regName r) ⊎ (n ≡ regName r → ⊥)
        → write r v ρ n ≡ + slice o (mw n) (mod2 (mw w) (write r v ρ w))
    po1 r v ρ .(regName r) w o ok h (inj₁ refl) = pa-self r v ρ w o h
    po1 r v ρ n w o ok h (inj₂ ne) = po2 r v ρ n w o ok h ne (dec w (regName r))

    write-ok : ∀ r v ρ → Ok ρ → Ok (write r v ρ)
    write-ok r v ρ ok = record
      { ok-range = λ n w₀ h → range-at r v ρ n w₀ ok h (at r v ρ n)
      ; ok-part  = λ n w o h → po1 r v ρ n w o ok h (dec n (regName r)) }

    -- -----------------------------------------------------------------------
    -- write-self: a register that fits, written what it reads, changes nothing

    wself-at : ∀ r ρ v n → Ok ρ → Fits r → mod2 (bits (regW r)) (ρ (regName r)) ≡ v → At r v ρ n → write r v ρ n ≡ ρ n
    wself-at r ρ v .(regName r) ok f hv (at-self refl eq) =
      trans eq (trans (cong (λ k → + mod2 k (+ v)) (wd-fits r f))
        (trans (cong +_ (mod2-small (bits (regW r)) v (subst (λ z → z < 2 ^ bits (regW r)) hv (mod2-< (bits (regW r)) (ρ (regName r))))))
               (sym (trans (ok-range ok (regName r) (bits (regW r)) f) (cong +_ hv)))))
    wself-at r ρ v n ok f hv (at-part ps o e i ne eq) =
      trans eq (trans (cong (λ z → + slice o (mw n) z)
                        (trans (trans (cong (λ z → mod2 (wd r) (+ z)) (sym (trans (cong (λ k → mod2 k (ρ (regName r))) (wd-fits r f)) hv))) (mod2-mod2 (wd r) (ρ (regName r))))
                               (cong (λ k → mod2 k (ρ (regName r))) (wd-row r (rWhole ps) e (λ ())))))
                      (sym (ok-part ok n (regName r) o (wf-wp (regName r) ps n o e i))))
    wself-at r ρ v n ok f hv (at-whole o e ne eq) =
      trans eq (trans (cong₂ (λ k z → + insert o k z (mod2 (mw n) (ρ n))) (wd-row r (rPart n o) e rn-rp′)
                        (trans (sym (trans (cong (λ k → mod2 k (ρ (regName r))) (wd-fits r f)) hv))
                          (trans (cong (mod2 (wd r)) (ok-part ok (regName r) n o e))
                            (trans (cong (λ k → mod2 k (+ slice o (mw (regName r)) (mod2 (mw n) (ρ n)))) (wd-row r (rPart n o) e rn-rp′))
                                   (mod2-small (mw (regName r)) _ (slice-< o (mw (regName r)) (mod2 (mw n) (ρ n))))))))
               (trans (cong +_ (ins-self o (mw (regName r)) (mod2 (mw n) (ρ n))))
                      (sym (ok-range ok n (mw n) (wf-mach n (λ h′ → rn-rw (trans (sym h′) (proj₁ (proj₂ (wf-pw (regName r) n o e))))))))))
    wself-at r ρ v n ok f hv (at-same _ _ _ eq) = eq

    write-self : ∀ r ρ v n → Ok ρ → Fits r → mod2 (bits (regW r)) (ρ (regName r)) ≡ v → write r v ρ n ≡ ρ n
    write-self r ρ v n ok f hv = wself-at r ρ v n ok f hv (at r v ρ n)

    -- -----------------------------------------------------------------------
    -- The parts of a register, with their offsets (Live.partsAt)

    PZ : List String → ℤ → List (ℤ HT.× Reg)
    PZ l z = zip (scanl addI z (map (λ p → bitsI (regW p)) (mapMaybe (lcRegAt cfg) l))) (mapMaybe (lcRegAt cfg) l)

    mm-cons : ∀ q ps q′ → lcRegAt cfg q ≡ HM.Just q′ → mapMaybe (lcRegAt cfg) (q ∷ ps) ≡ q′ ∷ mapMaybe (lcRegAt cfg) ps
    mm-cons q ps q′ e = cong (λ m → HM.maybe id _∷_ m (mapMaybe (lcRegAt cfg) ps)) e

    AllReg : List String → Set
    AllReg ps = ∀ q → In q ps → Σ Reg (λ q′ → (lcRegAt cfg q ≡ HM.Just q′) × (regName q′ ≡ q))

    ZO : List String → ℕ → ℕ → Reg → Set
    ZO ps b o p = (offIn ps (regName p) b ≡ just o) × (lcRegAt cfg (regName p) ≡ HM.Just p)

    zip-off-t : ∀ q ps b o p q′ → lcRegAt cfg q ≡ HM.Just q′ → memberN q ps ≡ False → ZO ps (b + mw q) o p → ZO (q ∷ ps) b o p
    zip-off-t q ps b o p q′ e nf (off , ra) =
      trans (ifeq-f (regName p) q (λ eq → notin-In q ps nf (subst (λ x → In x ps) eq (off-in ps (regName p) (b + mw q) o off)))) off , ra

    zip-off-c : ∀ q ps b z o p q′ → z ≡ + b → lcRegAt cfg q ≡ HM.Just q′ → regName q′ ≡ q → AllReg ps → memberN q ps ≡ False → Nodup ps
              → In (+ o HT., p) (zip (scanl addI z (map (λ p → bitsI (regW p)) (q′ ∷ mapMaybe (lcRegAt cfg) ps))) (q′ ∷ mapMaybe (lcRegAt cfg) ps))
              → ZO (q ∷ ps) b o p
    zip-off : ∀ ps b z o p → z ≡ + b → AllReg ps → Nodup ps → In (+ o HT., p) (PZ ps z) → ZO ps b o p
    zip-off []       b z o p ez ar nd ()
    zip-off (q ∷ ps) b z o p ez ar (nd-∷ nf nd) i =
      zip-off-c q ps b z o p (proj₁ (ar q in-here)) ez (proj₁ (proj₂ (ar q in-here))) (proj₂ (proj₂ (ar q in-here)))
        (λ q″ i″ → ar q″ (in-there i″)) nf nd
        (subst (λ l → In (+ o HT., p) (zip (scanl addI z (map (λ p → bitsI (regW p)) l)) l)) (mm-cons q ps _ (proj₁ (proj₂ (ar q in-here)))) i)
    zip-off-c q ps b .(+ b) .b .q′ q′ refl e en ar nf nd in-here =
      trans (cong (λ x → offIn (q ∷ ps) x b) en) (ifeq-t q q refl) , trans (cong (lcRegAt cfg) en) e
    zip-off-c q ps b .(+ b) o p q′ refl e en ar nf nd (in-there i) =
      zip-off-t q ps b o p q′ e nf
        (zip-off ps (b + mw q) (addI (+ b) (bitsI (regW q′))) o p
           (trans (cong (addI (+ b)) (bitsI-ok (regW q′))) (cong (λ k → + (b + k)) (sym (cong mwOf e)))) ar nd i)

    split-or′ : ∀ x p ps → eqI (sumWidths (lcRegAt cfg) (p ∷ ps)) (widthAt (lcRegAt cfg) x) ≡ True ⊎ eqI (sumWidths (lcRegAt cfg) (p ∷ ps)) (widthAt (lcRegAt cfg) x) ≡ False
              → splitBy (lcRegAt cfg) x (p ∷ ps) ≡ (p ∷ ps) ⊎ splitBy (lcRegAt cfg) x (p ∷ ps) ≡ []
    split-or′ x p ps (inj₁ t) = inj₁ (if-T t)
    split-or′ x p ps (inj₂ f) = inj₂ (if-F f)

    split-or : ∀ x ps → splitBy (lcRegAt cfg) x ps ≡ ps ⊎ splitBy (lcRegAt cfg) x ps ≡ []
    split-or x []       = inj₁ refl
    split-or x (p ∷ ps) = split-or′ x p ps (bool (eqI (sumWidths (lcRegAt cfg) (p ∷ ps)) (widthAt (lcRegAt cfg) x)))

    no-in : ∀ y → In y (PZ [] 0) → ⊥
    no-in y ()

    split-in′ : ∀ x ps y → In y (PZ (splitBy (lcRegAt cfg) x ps) 0) → splitBy (lcRegAt cfg) x ps ≡ ps ⊎ splitBy (lcRegAt cfg) x ps ≡ [] → In y (PZ ps 0)
    split-in′ x ps y i (inj₁ e) = subst (λ l → In y (PZ l 0)) e i
    split-in′ x ps y i (inj₂ e) = ⊥-elim (no-in y (subst (λ l → In y (PZ l 0)) e i))

    -- a part at an offset: of a whole, the part at that offset, a machine register
    pa-view : ∀ r o p R V → VR (regName r) R V → role (regName r) ≡ R
            → In (+ o HT., p) (PZ (splitBy (lcRegAt cfg) (regName r) (HM.maybe [] HT.snd V)) 0)
            → Σ (List String) (λ ps → (role (regName r) ≡ rWhole ps) × ZO ps 0 o p)
    pa-view r o p .rPlain .HM.Nothing vr-n e i = ⊥-elim (no-in _ i)
    pa-view r o p .(rPart w o′) _ (vr-p w o′) e i = ⊥-elim (no-in _ i)
    pa-view r o p .(rWhole ps) _ (vr-w ps) e i =
      ps , e , zip-off ps 0 0 o p refl (wf-reg (regName r) ps e) (wf-nodup (regName r) ps e)
                 (split-in′ (regName r) ps _ i (split-or (regName r) ps))

    pa-at : ∀ r o p → In (+ o HT., p) (partsAt cfg r) → Σ (List String) (λ ps → (role (regName r) ≡ rWhole ps) × ZO ps 0 o p)
    pa-at r o p i = pa-view r o p (role (regName r)) (viewOf rows (regName r)) (role-view rows (regName r)) refl
                      (subst (λ l → In (+ o HT., p) (PZ l 0)) (cfg-split (regName r)) i)

    -- a register that fits is at the model's width
    fits-mw : ∀ r R → role (regName r) ≡ R → (R ≡ rPlain → ⊥) → Fits r → bits (regW r) ≡ mw (regName r)
    fits-mw r R e nr f = just-inj (trans (sym f) (wf-mach (regName r) (λ h → nr (trans (sym e) h))))

    ra-mw : ∀ p → lcRegAt cfg (regName p) ≡ HM.Just p → mw (regName p) ≡ bits (regW p)
    ra-mw p e = cong mwOf e

    ra-fits : ∀ p → lcRegAt cfg (regName p) ≡ HM.Just p → Fits p
    ra-fits p e = cong (λ m → wOf m (W (regName p))) e

    -- -----------------------------------------------------------------------
    -- part-read

    part-read-by : ∀ ρ r o p → Ok ρ → o + bits (regW p) ≤ bits (regW r) → Σ (List String) (λ ps → (role (regName r) ≡ rWhole ps) × ZO ps 0 o p)
                 → mod2 (bits (regW p)) (ρ (regName p)) ≡ slice o (bits (regW p)) (mod2 (bits (regW r)) (ρ (regName r)))
    part-read-by ρ r o p ok le (ps , e , off , ra) =
      trans (cong (mod2 (bits (regW p))) (ok-part ok (regName p) (regName r) o (wf-wp (regName r) ps (regName p) o e off)))
        (trans (cong (λ k → mod2 (bits (regW p)) (+ slice o k (mod2 (mw (regName r)) (ρ (regName r))))) (ra-mw p ra))
          (trans (mod2-small (bits (regW p)) _ (slice-< o (bits (regW p)) _))
                 (sym (trans (cong (λ z → slice o (bits (regW p)) (mod2 (bits (regW r)) z))
                                   (ok-range ok (regName r) (mw (regName r)) (wf-mach (regName r) (λ h → rn-rw (trans (sym h) e)))))
                             (slice-mod2 o (bits (regW p)) (bits (regW r)) (mod2 (mw (regName r)) (ρ (regName r))) le)))))

    -- a part of a register that fits lies within it
    part-fit-by : ∀ r o p → Fits r → Σ (List String) (λ ps → (role (regName r) ≡ rWhole ps) × ZO ps 0 o p)
                → o + bits (regW p) ≤ bits (regW r)
    part-fit-by r o p f (ps , e , off , ra) =
      subst₂ (λ a b → o + a ≤ b) (ra-mw p ra) (sym (fits-mw r (rWhole ps) e (λ ()) f))
             (wf-fit (regName p) (regName r) o (wf-wp (regName r) ps (regName p) o e off))

    part-fit : ∀ r o p → In (+ o HT., p) (partsAt cfg r) → Fits r → o + bits (regW p) ≤ bits (regW r)
    part-fit r o p i f = part-fit-by r o p f (pa-at r o p i)

    part-read : ∀ ρ r o p → Ok ρ → In (+ o HT., p) (partsAt cfg r) → o + bits (regW p) ≤ bits (regW r)
              → mod2 (bits (regW p)) (ρ (regName p)) ≡ slice o (bits (regW p)) (mod2 (bits (regW r)) (ρ (regName r)))
    part-read ρ r o p ok i le = part-read-by ρ r o p ok le (pa-at r o p i)

    -- -----------------------------------------------------------------------
    -- part-write

    part-write-by : ∀ ρ ρ′ r o p v → Σ (List String) (λ ps → (role (regName r) ≡ rWhole ps) × ZO ps 0 o p)
                  → write r v ρ (regName p) ≡ write p (slice o (bits (regW p)) v) ρ′ (regName p)
    part-write-by ρ ρ′ r o p v (ps , e , off , ra) =
      trans (part-of (at r v ρ (regName p)) e off)
        (trans (cong (λ k → + slice o (mw (regName p)) (mod2 k (+ v))) (wd-row r (rWhole ps) e (λ ())))
          (trans (cong +_ (slice-mod2 o (mw (regName p)) (mw (regName r)) v (wf-fit (regName p) (regName r) o (wf-wp (regName r) ps (regName p) o e off))))
            (trans (cong (λ k → + slice o k v) (ra-mw p ra))
               (sym (trans (self-by (role (regName p)) p (slice o (bits (regW p)) v) ρ′)
                           (trans (cong (λ k → + mod2 k (+ slice o (bits (regW p)) v)) (wd-fits p (ra-fits p ra)))
                                  (cong +_ (mod2-small (bits (regW p)) _ (slice-< o (bits (regW p)) v)))))))))

    part-write : ∀ ρ ρ′ r o p v → Ok ρ → Ok ρ′ → In (+ o HT., p) (partsAt cfg r) → v < 2 ^ bits (regW r)
               → write r v ρ (regName p) ≡ write p (slice o (bits (regW p)) v) ρ′ (regName p)
    part-write ρ ρ′ r o p v _ _ i lt = part-write-by ρ ρ′ r o p v (pa-at r o p i)

    -- -----------------------------------------------------------------------
    -- low-read: of a register no parts exactly make up, its one part is its
    -- low bits

    lr-view : ∀ w p R V → VR w R V → role w ≡ R → memberN p (HM.maybe [] HT.snd V) ≡ True
            → Σ (List String) (λ ps → (role w ≡ rWhole ps) × (memberN p ps ≡ True))
    lr-view w p .rPlain .HM.Nothing vr-n e ()
    lr-view w p .(rPart x o) _ (vr-p x o) e ()
    lr-view w p .(rWhole ps) _ (vr-w ps) e m = ps , e , m

    lr-in′ : ∀ w p → (p ≡ w → ⊥) → p ≡ w ⊎ memberN p (viewParts rows w) ≡ True → memberN p (viewParts rows w) ≡ True
    lr-in : ∀ w p → memberN p (lcParts cfg w) ≡ True → (p ≡ w → ⊥) → memberN p (viewParts rows w) ≡ True
    lr-in w p h ne = lr-in′ w p ne (∈-∷ p w (viewParts rows w) (subst (λ l → memberN p l ≡ True) (cfg-parts w) h))

    lr-in′ w p ne (inj₁ e) = ⊥-elim (ne e)
    lr-in′ w p ne (inj₂ m) = m

    slice-0 : ∀ k x → slice 0 k x ≡ mod2 k (+ x)
    slice-0 k x = cong (λ z → mod2 k (+ z)) (shift-0 x)

    low-read-by : ∀ ρ w p r q → Ok ρ → splitOf rows (lcRegAt cfg) w ≡ [] → lcRegAt cfg w ≡ HM.Just r → lcRegAt cfg p ≡ HM.Just q
                → Σ (List String) (λ ps → (role w ≡ rWhole ps) × (memberN p ps ≡ True))
                → mod2 (bits (regW q)) (ρ p) ≡ mod2 (bits (regW q)) (+ mod2 (bits (regW r)) (ρ w))
    low-read-by ρ w p r q ok sp er eq (ps , e , m) =
      trans (cong (mod2 (bits (regW q))) (ok-part ok p w 0 (wf-wp w ps p 0 e (wf-low w ps p e sp m))))
        (trans (cong (λ z → mod2 (bits (regW q)) (+ z)) (slice-0 (mw p) (mod2 (mw w) (ρ w))))
          (trans (cong (λ k → mod2 (bits (regW q)) (+ mod2 k (+ mod2 (mw w) (ρ w)))) (cong mwOf eq))
            (trans (mod2-mod2 (bits (regW q)) (+ mod2 (mw w) (ρ w)))
                   (cong (λ k → mod2 (bits (regW q)) (+ mod2 k (ρ w))) (cong mwOf er)))))

    low-read : ∀ ρ w p r q → Ok ρ → lcSplit cfg w ≡ [] → memberN p (lcParts cfg w) ≡ True → (p ≡ w → ⊥) → lcRegAt cfg w ≡ HM.Just r
             → lcRegAt cfg p ≡ HM.Just q → mod2 (bits (regW q)) (ρ p) ≡ mod2 (bits (regW q)) (+ mod2 (bits (regW r)) (ρ w))
    low-read ρ w p r q ok sp pin ne er eq =
      low-read-by ρ w p r q ok (trans (sym (cfg-split w)) sp) er eq
        (lr-view w p (role w) (viewOf rows w) (role-view rows w) refl (lr-in w p pin ne))

    -- -----------------------------------------------------------------------
    -- halves: a register its parts exactly make up is what its parts are

    Cov : List String → ℕ → ℕ → Set
    Cov ps b i = Σ String (λ p → Σ ℕ (λ o → (offIn ps p b ≡ just o) × (o ≤ i) × (i < o + mw p)))

    cover-t : ∀ q qs b i → memberN q qs ≡ False → Cov qs (b + mw q) i → Cov (q ∷ qs) b i
    cover-t q qs b i nf (p , o , off , le , lt) =
      p , o , trans (ifeq-f p q (λ eq → notin-In q qs nf (subst (λ x → In x qs) eq (off-in qs p (b + mw q) o off)))) off , le , lt

    cover : ∀ ps b i → Nodup ps → b ≤ i → i < b + sumMW ps → Cov ps b i
    cover-c : ∀ q qs b i → memberN q qs ≡ False → Nodup qs → b ≤ i → i < b + (mw q + sumMW qs) → (i < b + mw q) ⊎ (b + mw q ≤ i) → Cov (q ∷ qs) b i
    cover []       b i nd le lt = ⊥-elim (NP.<-irrefl refl (NP.<-≤-trans lt (subst (λ k → k ≤ i) (sym (NP.+-identityʳ b)) le)))
    cover (q ∷ qs) b i (nd-∷ nf nd) le lt = cover-c q qs b i nf nd le lt (NP.<-≤-connex i (b + mw q))
    cover-c q qs b i nf nd le lt (inj₁ lt′) = q , b , ifeq-t q q refl , le , lt′
    cover-c q qs b i nf nd le lt (inj₂ ge) =
      cover-t q qs b i nf (cover qs (b + mw q) i nd ge (subst (λ k → i < k) (sym (NP.+-assoc b (mw q) (sumMW qs))) lt))

    -- a bit within a part is that part's bit
    at-slice : ∀ o k i Z → o ≤ i → i < o + k → bitAt Z i ≡ bitAt (slice o k Z) (i ∸ o)
    at-slice o k i Z le lt =
      trans (cong (bitAt Z) (sym (NP.m+[n∸m]≡n le)))
        (trans (sym (Bo.∧-identityʳ (bitAt Z (o + (i ∸ o)))))
          (trans (cong (λ b → bitAt Z (o + (i ∸ o)) ∧ b) (sym (ltb-t (i ∸ o) k (NP.+-cancelˡ-< o (i ∸ o) k (subst (λ j → j < o + k) (sym (NP.m+[n∸m]≡n le)) lt)))))
                 (sym (slice-bit o k Z (i ∸ o)))))

    hv-bit′ : ∀ ρ ρ′ r ps i → Ok ρ → Ok ρ′ → role r ≡ rWhole ps → (∀ p → In p ps → ρ p ≡ ρ′ p) → Cov ps 0 i
            → bitAt (mod2 (mw r) (ρ r)) i ≡ bitAt (mod2 (mw r) (ρ′ r)) i
    hv-bit′ ρ ρ′ r ps i ok ok′ e eqs (p , o , off , le , lt) =
      trans (at-slice o (mw p) i (mod2 (mw r) (ρ r)) le lt)
        (trans (cong (λ z → bitAt z (i ∸ o))
                  (+-inj (trans (sym (ok-part ok p r o (wf-wp r ps p o e off)))
                                (trans (eqs p (off-in ps p 0 o off)) (ok-part ok′ p r o (wf-wp r ps p o e off))))))
               (sym (at-slice o (mw p) i (mod2 (mw r) (ρ′ r)) le lt)))

    hi-bit : ∀ W Z i → Z < 2 ^ W → W ≤ i → bitAt Z i ≡ false
    hi-bit W Z i lt ge = trans (cong (bitAt Z) (sym (NP.m+[n∸m]≡n ge))) (below-bit W Z (i ∸ W) lt)

    hv-i : ∀ ρ ρ′ r ps i → Ok ρ → Ok ρ′ → role r ≡ rWhole ps → Nodup ps → sumMW ps ≡ mw r → (∀ p → In p ps → ρ p ≡ ρ′ p)
         → (i < mw r) ⊎ (mw r ≤ i) → bitAt (mod2 (mw r) (ρ r)) i ≡ bitAt (mod2 (mw r) (ρ′ r)) i
    hv-i ρ ρ′ r ps i ok ok′ e nd sm eqs (inj₁ lt) = hv-bit′ ρ ρ′ r ps i ok ok′ e eqs (cover ps 0 i nd z≤n (subst (λ k → i < k) (sym sm) lt))
    hv-i ρ ρ′ r ps i ok ok′ e nd sm eqs (inj₂ ge) =
      trans (hi-bit (mw r) _ i (mod2-< (mw r) (ρ r)) ge) (sym (hi-bit (mw r) _ i (mod2-< (mw r) (ρ′ r)) ge))

    eqI-nat : ∀ a b → eqI (+ a) (+ b) ≡ True → a ≡ b
    eqI-nat a b h = NP.≡ᵇ⇒≡ a b (subst Bo.T (sym h) _)

    HV : String → List String → Set
    HV r l = Σ (List String) (λ ps → (role r ≡ rWhole ps) × (ps ≡ l) × (sumMW ps ≡ mw r))

    hl-w : ∀ r p qs h hs → role r ≡ rWhole (p ∷ qs) → splitBy (lcRegAt cfg) r (p ∷ qs) ≡ h ∷ hs
         → eqI (sumWidths (lcRegAt cfg) (p ∷ qs)) (widthAt (lcRegAt cfg) r) ≡ True ⊎ eqI (sumWidths (lcRegAt cfg) (p ∷ qs)) (widthAt (lcRegAt cfg) r) ≡ False
         → HV r (h ∷ hs)
    hl-w r p qs h hs e sp (inj₁ t) =
      (p ∷ qs) , e , trans (sym (if-T t)) sp ,
      eqI-nat (sumMW (p ∷ qs)) (mw r) (subst₂ (λ a b → eqI a b ≡ True) (sw (p ∷ qs)) (wa (lcRegAt cfg r)) t)
    hl-w r p qs h hs e sp (inj₂ f) = ⊥-elim (nil-cons (trans (sym (if-F f)) sp))

    hl-view : ∀ r h hs R V → VR r R V → role r ≡ R → splitBy (lcRegAt cfg) r (HM.maybe [] HT.snd V) ≡ h ∷ hs → HV r (h ∷ hs)
    hl-view r h hs .rPlain .HM.Nothing vr-n e ()
    hl-view r h hs .(rPart x o) _ (vr-p x o) e ()
    hl-view r h hs .(rWhole []) _ (vr-w []) e ()
    hl-view r h hs .(rWhole (p ∷ qs)) _ (vr-w (p ∷ qs)) e sp =
      hl-w r p qs h hs e sp (bool (eqI (sumWidths (lcRegAt cfg) (p ∷ qs)) (widthAt (lcRegAt cfg) r)))

    halves-by : ∀ ρ ρ′ r h hs → Ok ρ → Ok ρ′ → (∀ p → memberN p (h ∷ hs) ≡ True → ρ p ≡ ρ′ p) → HV r (h ∷ hs) → ρ r ≡ ρ′ r
    halves-by ρ ρ′ r h hs ok ok′ eqs (ps , e , el , sm) =
      trans (ok-range ok r (mw r) (wf-mach r (λ h′ → rn-rw (trans (sym h′) e))))
        (trans (cong +_ (bit-ext _ _ (λ i → hv-i ρ ρ′ r ps i ok ok′ e (wf-nodup r ps e) sm
                                              (λ p i′ → eqs p (subst (λ l → memberN p l ≡ True) el (in-mem p ps i′)))
                                              (NP.<-≤-connex i (mw r)))))
               (sym (ok-range ok′ r (mw r) (wf-mach r (λ h′ → rn-rw (trans (sym h′) e))))))

    halves : ∀ ρ ρ′ r h hs → Ok ρ → Ok ρ′ → lcSplit cfg r ≡ h ∷ hs → (∀ p → memberN p (h ∷ hs) ≡ True → ρ p ≡ ρ′ p) → ρ r ≡ ρ′ r
    halves ρ ρ′ r h hs ok ok′ sp eqs =
      halves-by ρ ρ′ r h hs ok ok′ eqs
        (hl-view r h hs (role r) (viewOf rows r) (role-view rows r) refl (trans (sym (cfg-split r)) sp))

  -- -------------------------------------------------------------------------
  -- Rows that pass Model.rowsOk are well formed

  &&-l : ∀ {a b : Bool} → (a && b) ≡ True → a ≡ True
  &&-l {True} h = refl
  &&-l {False} ()

  &&-r : ∀ {a b : Bool} → (a && b) ≡ True → b ≡ True
  &&-r {True} h = h
  &&-r {False} ()

  all-In : ∀ {A : Set} (f : A → Bool) (xs : List A) x → all f xs ≡ True → In x xs → f x ≡ True
  all-In f (y ∷ ys) .y h in-here     = &&-l {f y} h
  all-In f (y ∷ ys) x  h (in-there i) = all-In f ys x (&&-r {f y} h) i

  mem-++l′ : ∀ x y xs ys → x ≡ y ⊎ memberN x xs ≡ True → memberN x (y ∷ (xs ⧺ ys)) ≡ True
  mem-++l : ∀ x xs ys → memberN x xs ≡ True → memberN x (xs ⧺ ys) ≡ True
  mem-++l x []       ys ()
  mem-++l x (y ∷ xs) ys h = mem-++l′ x y xs ys (∈-∷ x y xs h)

  mem-++l′ x .x xs ys (inj₁ refl) = ∈-here x (xs ⧺ ys)
  mem-++l′ x y  xs ys (inj₂ m)    = ∈-there x y (xs ⧺ ys) (mem-++l x xs ys m)

  mem-++r : ∀ x xs ys → memberN x ys ≡ True → memberN x (xs ⧺ ys) ≡ True
  mem-++r x []       ys h = h
  mem-++r x (y ∷ xs) ys h = ∈-there x y (xs ⧺ ys) (mem-++r x xs ys h)

  nf-of′ : ∀ x l L → (memberN x l ≡ True → memberN x L ≡ True) → memberN x L ≡ False → memberN x l ≡ True ⊎ memberN x l ≡ False → memberN x l ≡ False
  nf-of′ x l L f h (inj₁ t) = ⊥-elim (tf (trans (sym (f t)) h))
  nf-of′ x l L f h (inj₂ g) = g

  nf-of : ∀ x l L → (memberN x l ≡ True → memberN x L ≡ True) → memberN x L ≡ False → memberN x l ≡ False
  nf-of x l L f h = nf-of′ x l L f h (bool (memberN x l))

  not-T′ : ∀ {a : Bool} → not a ≡ True → a ≡ False
  not-T′ {False} _ = refl
  not-T′ {True} ()

  dist-cons : ∀ x xs → distinct (x ∷ xs) ≡ True → (memberN x xs ≡ False) × (distinct xs ≡ True)
  dist-cons x xs h = not-T′ (&&-l {not (elem x xs)} h) , &&-r {not (elem x xs)} h

  &&-I′ : ∀ {a b : Bool} → a ≡ True → b ≡ True → (a && b) ≡ True
  dist-app : ∀ xs ys → distinct (xs ⧺ ys) ≡ True
           → (distinct xs ≡ True) × (distinct ys ≡ True) × (∀ n → memberN n ys ≡ True → memberN n xs ≡ False)
  dist-app []       ys h = refl , h , (λ n _ → refl)
  dist-app (x ∷ xs) ys h =
    &&-I′ (cong not (nf-of x xs (xs ⧺ ys) (λ m → mem-++l x xs ys m) (proj₁ (dist-cons x (xs ⧺ ys) h)))) (proj₁ (dist-app xs ys (proj₂ (dist-cons x (xs ⧺ ys) h)))) ,
    proj₁ (proj₂ (dist-app xs ys (proj₂ (dist-cons x (xs ⧺ ys) h)))) ,
    (λ n m → mem-cons-f n x xs
               (λ e → tf (trans (sym (mem-++r x xs ys (subst (λ z → memberN z ys ≡ True) e m))) (proj₁ (dist-cons x (xs ⧺ ys) h))))
               (proj₂ (proj₂ (dist-app xs ys (proj₂ (dist-cons x (xs ⧺ ys) h)))) n m))

  &&-I′ refl refl = refl

  nodup-of : ∀ ps → distinct ps ≡ True → Nodup ps
  nodup-of []       h = nd-[]
  nodup-of (p ∷ ps) h = nd-∷ (proj₁ (dist-cons p ps h)) (nodup-of ps (proj₂ (dist-cons p ps h)))

  off-nothing : ∀ ps x b → memberN x ps ≡ False → offIn ps x b ≡ nothing
  off-nothing ps x b h = off-none′ ps x b (λ p i e → notin-In x ps h (subst (λ z → In z ps) (sym e) i))

  -- a row's names are among the rows' names
  row-whole : ∀ rs w ps → In (w HT., ps) rs → memberN w (namesOf rs) ≡ True
  row-whole ((w′ HT., ps′) ∷ rs) .w′ .ps′ in-here = ∈-here w′ (ps′ ⧺ namesOf rs)
  row-whole ((w′ HT., ps′) ∷ rs) w ps (in-there i) = ∈-there w w′ (ps′ ⧺ namesOf rs) (mem-++r w ps′ (namesOf rs) (row-whole rs w ps i))

  row-part : ∀ rs w ps p → In (w HT., ps) rs → memberN p ps ≡ True → memberN p (namesOf rs) ≡ True
  row-part ((w′ HT., ps′) ∷ rs) .w′ .ps′ p in-here m = ∈-there p w′ (ps′ ⧺ namesOf rs) (mem-++l p ps′ (namesOf rs) m)
  row-part ((w′ HT., ps′) ∷ rs) w ps p (in-there i) m = ∈-there p w′ (ps′ ⧺ namesOf rs) (mem-++r p ps′ (namesOf rs) (row-part rs w ps p i m))

  -- (of the head row: its whole is nowhere else, the others' names not in it)
  hd-w : ∀ w′ ps′ rs → distinct (namesOf ((w′ HT., ps′) ∷ rs)) ≡ True → memberN w′ (ps′ ⧺ namesOf rs) ≡ False
  hd-w w′ ps′ rs d = proj₁ (dist-cons w′ (ps′ ⧺ namesOf rs) d)

  hd-d : ∀ w′ ps′ rs → distinct (namesOf ((w′ HT., ps′) ∷ rs)) ≡ True
       → (distinct ps′ ≡ True) × (distinct (namesOf rs) ≡ True) × (∀ n → memberN n (namesOf rs) ≡ True → memberN n ps′ ≡ False)
  hd-d w′ ps′ rs d = dist-app ps′ (namesOf rs) (proj₂ (dist-cons w′ (ps′ ⧺ namesOf rs) d))

  ne-of : ∀ x w′ L → memberN x L ≡ True → memberN w′ L ≡ False → x ≡ w′ → ⊥
  ne-of x .x L t f refl = tf (trans (sym t) f)

  -- the rows' roles, as each row says
  whole-role : ∀ rs w ps → distinct (namesOf rs) ≡ True → In (w HT., ps) rs → roleIn rs w ≡ rWhole ps
  whole-role ((w′ HT., ps′) ∷ rs) .w′ .ps′ d in-here = ifeq-t w′ w′ refl
  whole-role ((w′ HT., ps′) ∷ rs) w ps d (in-there i) =
    trans (ifeq-f w w′ (ne-of w w′ (ps′ ⧺ namesOf rs) (mem-++r w ps′ (namesOf rs) (row-whole rs w ps i)) (hd-w w′ ps′ rs d)))
      (trans (cong (λ m → roleOff w′ m rs w) (off-nothing ps′ w 0 (proj₂ (proj₂ (hd-d w′ ps′ rs d)) w (row-whole rs w ps i))))
             (whole-role rs w ps (proj₁ (proj₂ (hd-d w′ ps′ rs d))) i))

  part-role : ∀ rs w ps p o → distinct (namesOf rs) ≡ True → In (w HT., ps) rs → offIn ps p 0 ≡ just o → roleIn rs p ≡ rPart w o
  part-role ((w′ HT., ps′) ∷ rs) .w′ .ps′ p o d in-here off =
    trans (ifeq-f p w′ (ne-of p w′ (ps′ ⧺ namesOf rs) (mem-++l p ps′ (namesOf rs) (in-mem p ps′ (off-in ps′ p 0 o off))) (hd-w w′ ps′ rs d)))
          (cong (λ m → roleOff w′ m rs p) off)
  part-role ((w′ HT., ps′) ∷ rs) w ps p o d (in-there i) off =
    trans (ifeq-f p w′ (ne-of p w′ (ps′ ⧺ namesOf rs) (mem-++r p ps′ (namesOf rs) (row-part rs w ps p i (in-mem p ps (off-in ps p 0 o off)))) (hd-w w′ ps′ rs d)))
      (trans (cong (λ m → roleOff w′ m rs p) (off-nothing ps′ p 0 (proj₂ (proj₂ (hd-d w′ ps′ rs d)) p (row-part rs w ps p i (in-mem p ps (off-in ps p 0 o off))))))
             (part-role rs w ps p o (proj₁ (proj₂ (hd-d w′ ps′ rs d))) i off))

  -- and each role from a row
  wi-off : ∀ w′ rs x ps (m : Maybe ℕ) → roleOff w′ m rs x ≡ rWhole ps → (roleIn rs x ≡ rWhole ps → In (x HT., ps) rs) → In (x HT., ps) rs
  wi-off w′ rs x ps (just o) h ih = ⊥-elim (rp-rw h)
  wi-off w′ rs x ps nothing  h ih = ih h

  whole-in-by : ∀ w′ ps′ rs x ps → roleIn ((w′ HT., ps′) ∷ rs) x ≡ rWhole ps → (x ≡ w′) ⊎ (x ≡ w′ → ⊥) → In (x HT., ps) ((w′ HT., ps′) ∷ rs)
  whole-in : ∀ rs x ps → roleIn rs x ≡ rWhole ps → In (x HT., ps) rs
  whole-in [] x ps ()
  whole-in ((w′ HT., ps′) ∷ rs) x ps h = whole-in-by w′ ps′ rs x ps h (dec x w′)

  whole-in-by w′ ps′ rs .w′ ps h (inj₁ refl) = subst (λ l → In (w′ HT., l) ((w′ HT., ps′) ∷ rs)) (rw-inj (trans (sym (ifeq-t w′ w′ refl)) h)) in-here
  whole-in-by w′ ps′ rs x ps h (inj₂ ne) =
    in-there (wi-off w′ rs x ps (offIn ps′ x 0) (trans (sym (ifeq-f x w′ ne)) h) (whole-in rs x ps))

  PI : Rows → String → String → ℕ → Set
  PI rs p w o = Σ (List String) (λ ps → In (w HT., ps) rs × (offIn ps p 0 ≡ just o))

  pi-off : ∀ w′ ps′ rs p w o (m : Maybe ℕ) → offIn ps′ p 0 ≡ m → roleOff w′ m rs p ≡ rPart w o
         → (roleIn rs p ≡ rPart w o → PI rs p w o) → PI ((w′ HT., ps′) ∷ rs) p w o
  pi-off w′ ps′ rs p w o (just o′) e h ih =
    ps′ , subst (λ z → In (z HT., ps′) ((w′ HT., ps′) ∷ rs)) (rp-inj₁ h) in-here , trans e (cong just (rp-inj₂ h))
  pi-off w′ ps′ rs p w o nothing e h ih = proj₁ (ih h) , in-there (proj₁ (proj₂ (ih h))) , proj₂ (proj₂ (ih h))

  part-in-by : ∀ w′ ps′ rs p w o → roleIn ((w′ HT., ps′) ∷ rs) p ≡ rPart w o → (p ≡ w′) ⊎ (p ≡ w′ → ⊥) → PI ((w′ HT., ps′) ∷ rs) p w o
  part-in : ∀ rs p w o → roleIn rs p ≡ rPart w o → PI rs p w o
  part-in [] p w o ()
  part-in ((w′ HT., ps′) ∷ rs) p w o h = part-in-by w′ ps′ rs p w o h (dec p w′)

  part-in-by w′ ps′ rs .w′ w o h (inj₁ refl) = ⊥-elim (rw-rp (trans (sym (ifeq-t w′ w′ refl)) h))
  part-in-by w′ ps′ rs p w o h (inj₂ ne) =
    pi-off w′ ps′ rs p w o (offIn ps′ p 0) refl (trans (sym (ifeq-f p w′ ne)) h) (part-in rs p w o)

  row-distinct : ∀ rs w ps → distinct (namesOf rs) ≡ True → In (w HT., ps) rs → distinct ps ≡ True
  row-distinct ((w′ HT., ps′) ∷ rs) .w′ .ps′ d in-here = proj₁ (hd-d w′ ps′ rs d)
  row-distinct ((w′ HT., ps′) ∷ rs) w ps d (in-there i) = row-distinct rs w ps (proj₁ (proj₂ (hd-d w′ ps′ rs d))) i

  -- offsets: from the base up, within the parts, two names' apart
  off-ge-by : ∀ r ps q b o → offIn (r ∷ ps) q b ≡ just o → (q ≡ r) ⊎ (q ≡ r → ⊥) → b ≤ o
  off-ge : ∀ ps q b o → offIn ps q b ≡ just o → b ≤ o
  off-ge []       q b o ()
  off-ge (r ∷ ps) q b o h = off-ge-by r ps q b o h (dec q r)

  off-ge-by r ps .r b o h (inj₁ refl) = subst (λ k → b ≤ k) (just-inj (trans (sym (ifeq-t r r refl)) h)) NP.≤-refl
  off-ge-by r ps q b o h (inj₂ ne) = NP.m+n≤o⇒m≤o b (off-ge ps q (b + mw r) o (trans (sym (ifeq-f q r ne)) h))

  off-fit-by : ∀ r ps p b o → offIn (r ∷ ps) p b ≡ just o → (p ≡ r) ⊎ (p ≡ r → ⊥) → o + mw p ≤ b + sumMW (r ∷ ps)
  off-fit : ∀ ps p b o → offIn ps p b ≡ just o → o + mw p ≤ b + sumMW ps
  off-fit []       p b o ()
  off-fit (r ∷ ps) p b o h = off-fit-by r ps p b o h (dec p r)

  off-fit-by r ps .r b o h (inj₁ refl) =
    subst (λ k → k + mw r ≤ b + (mw r + sumMW ps)) (just-inj (trans (sym (ifeq-t r r refl)) h)) (NP.+-monoʳ-≤ b (NP.m≤m+n (mw r) (sumMW ps)))
  off-fit-by r ps p b o h (inj₂ ne) =
    subst (λ k → o + mw p ≤ k) (NP.+-assoc b (mw r) (sumMW ps)) (off-fit ps p (b + mw r) o (trans (sym (ifeq-f p r ne)) h))

  off-apart-by : ∀ r ps p q b op oq → offIn (r ∷ ps) p b ≡ just op → offIn (r ∷ ps) q b ≡ just oq → (p ≡ q → ⊥)
               → (p ≡ r) ⊎ (p ≡ r → ⊥) → (q ≡ r) ⊎ (q ≡ r → ⊥) → Apart op (mw p) oq (mw q)
  off-apart : ∀ ps p q b op oq → offIn ps p b ≡ just op → offIn ps q b ≡ just oq → (p ≡ q → ⊥) → Apart op (mw p) oq (mw q)
  off-apart []       p q b op oq () hq ne
  off-apart (r ∷ ps) p q b op oq hp hq ne = off-apart-by r ps p q b op oq hp hq ne (dec p r) (dec q r)

  off-apart-by r ps .r .r b op oq hp hq ne (inj₁ refl) (inj₁ refl) = ⊥-elim (ne refl)
  off-apart-by r ps .r q b op oq hp hq ne (inj₁ refl) (inj₂ nq) =
    inj₂ (subst (λ k → k + mw r ≤ oq) (just-inj (trans (sym (ifeq-t r r refl)) hp)) (off-ge ps q (b + mw r) oq (trans (sym (ifeq-f q r nq)) hq)))
  off-apart-by r ps p .r b op oq hp hq ne (inj₂ np) (inj₁ refl) =
    inj₁ (subst (λ k → k + mw r ≤ op) (just-inj (trans (sym (ifeq-t r r refl)) hq)) (off-ge ps p (b + mw r) op (trans (sym (ifeq-f p r np)) hp)))
  off-apart-by r ps p q b op oq hp hq ne (inj₂ np) (inj₂ nq) =
    off-apart ps p q (b + mw r) op oq (trans (sym (ifeq-f p r np)) hp) (trans (sym (ifeq-f q r nq)) hq) ne

  just-w : ∀ (m : HM.Maybe Reg) k → isJust m ≡ True → wOf m k ≡ just (mwOf m)
  just-w (HM.Just q) k _ = refl
  just-w HM.Nothing  k ()

  named-just : ∀ q (m : HM.Maybe Reg) → HM.maybe False (λ r → regName r == q) m ≡ True → isJust m ≡ True
  named-just q (HM.Just q′) _ = refl
  named-just q HM.Nothing   ()

  named-reg : ∀ q (m : HM.Maybe Reg) → HM.maybe False (λ r → regName r == q) m ≡ True → Σ Reg (λ q′ → (m ≡ HM.Just q′) × (regName q′ ≡ q))
  named-reg q (HM.Just q′) h = q′ , refl , eqS (regName q′) q h
  named-reg q HM.Nothing   ()

  vp : ∀ x ps R V → VR x R V → R ≡ rWhole ps → HM.maybe [] HT.snd V ≡ ps
  vp x ps .rPlain .HM.Nothing vr-n ()
  vp x ps .(rPart w o) _ (vr-p w o) ()
  vp x ps .(rWhole qs) _ (vr-w qs) e = rw-inj e

  sing-eq : ∀ p q → p ≡ q ⊎ memberN p [] ≡ True → p ≡ q
  sing-eq p q (inj₁ e) = e
  sing-eq p q (inj₂ ())

  single-off : ∀ ps p → single ps ≡ True → memberN p ps ≡ True → offIn ps p 0 ≡ just 0
  single-off []           p () m
  single-off (q ∷ [])     p s m = ifeq-t p q (sing-eq p q (∈-∷ p q [] m))
  single-off (q ∷ r ∷ rs) p () m

  le-nat : ∀ a b → leI (+ a) (+ b) ≡ True → a ≡ a × a ≤ b
  le-nat a b h = refl , NP.≤ᵇ⇒≤ a b (subst Bo.T (sym h) _)

  module Proved
    (rok       : rowsOk (lcRegAt cfg) rows ≡ True)
    (cfg-split : ∀ n → lcSplit cfg n ≡ splitOf rows (lcRegAt cfg) n)
    (cfg-parts : ∀ n → lcParts cfg n ≡ partsOf rows n) where

    D : distinct (namesOf rows) ≡ True
    D = &&-l {distinct (namesOf rows)} rok

    rowok : ∀ x ps → In (x HT., ps) rows → rowOk (lcRegAt cfg) (x HT., ps) ≡ True
    rowok x ps i = all-In (rowOk (lcRegAt cfg)) rows (x HT., ps) (&&-r {distinct (namesOf rows)} rok) i

    r-just : ∀ x ps → In (x HT., ps) rows → isJust (lcRegAt cfg x) ≡ True
    r-just x ps i = &&-l {isJust (lcRegAt cfg x)} (rowok x ps i)

    r-named : ∀ x ps → In (x HT., ps) rows → all (namedAt (lcRegAt cfg)) ps ≡ True
    r-named x ps i = &&-l {all (namedAt (lcRegAt cfg)) ps} (&&-r {isJust (lcRegAt cfg x)} (rowok x ps i))

    r-le : ∀ x ps → In (x HT., ps) rows → leI (sumWidths (lcRegAt cfg) ps) (widthAt (lcRegAt cfg) x) ≡ True
    r-le x ps i = &&-l {leI (sumWidths (lcRegAt cfg) ps) (widthAt (lcRegAt cfg) x)}
                    (&&-r {all (namedAt (lcRegAt cfg)) ps} (&&-r {isJust (lcRegAt cfg x)} (rowok x ps i)))

    r-low : ∀ x ps → In (x HT., ps) rows → (not (null (splitBy (lcRegAt cfg) x ps)) || single ps) ≡ True
    r-low x ps i = &&-r {leI (sumWidths (lcRegAt cfg) ps) (widthAt (lcRegAt cfg) x)}
                     (&&-r {all (namedAt (lcRegAt cfg)) ps} (&&-r {isJust (lcRegAt cfg x)} (rowok x ps i)))

    p-named : ∀ p w o → role p ≡ rPart w o → namedAt (lcRegAt cfg) p ≡ True
    p-named p w o h =
      all-In (namedAt (lcRegAt cfg)) (proj₁ (part-in rows p w o h)) p (r-named w _ (proj₁ (proj₂ (part-in rows p w o h))))
        (off-in _ p 0 o (proj₂ (proj₂ (part-in rows p w o h))))

    wm-by : ∀ n R → role n ≡ R → (role n ≡ rPlain → ⊥) → nameW n ≡ just (mw n)
    wm-by n rPlain      e nr = ⊥-elim (nr e)
    wm-by n (rWhole ps) e nr = just-w (lcRegAt cfg n) (W n) (r-just n ps (whole-in rows n ps e))
    wm-by n (rPart w o) e nr = just-w (lcRegAt cfg n) (W n) (named-just n (lcRegAt cfg n) (p-named n w o e))

    wf-mach : ∀ n → (role n ≡ rPlain → ⊥) → nameW n ≡ just (mw n)
    wf-mach n nr = wm-by n (role n) refl nr

    wf-wp : ∀ x ps p o → role x ≡ rWhole ps → offIn ps p 0 ≡ just o → role p ≡ rPart x o
    wf-wp x ps p o h off = part-role rows x ps p o D (whole-in rows x ps h) off

    wf-pw : ∀ p w o → role p ≡ rPart w o → Σ (List String) (λ ps → (role w ≡ rWhole ps) × (offIn ps p 0 ≡ just o))
    wf-pw p w o h = proj₁ (part-in rows p w o h) , whole-role rows w _ D (proj₁ (proj₂ (part-in rows p w o h))) , proj₂ (proj₂ (part-in rows p w o h))

    wf-fit : ∀ p w o → role p ≡ rPart w o → o + mw p ≤ mw w
    wf-fit p w o h =
      NP.≤-trans (off-fit (proj₁ (part-in rows p w o h)) p 0 o (proj₂ (proj₂ (part-in rows p w o h))))
        (proj₂ (le-nat (sumMW (proj₁ (part-in rows p w o h))) (mw w)
                 (subst₂ (λ a b → leI a b ≡ True) (sw (proj₁ (part-in rows p w o h))) (wa (lcRegAt cfg w))
                         (r-le w _ (proj₁ (proj₂ (part-in rows p w o h)))))))

    wf-apart : ∀ p q w op oq → role p ≡ rPart w op → role q ≡ rPart w oq → (p ≡ q → ⊥) → Apart op (mw p) oq (mw q)
    wf-apart p q w op oq hp hq ne =
      off-apart (proj₁ (part-in rows p w op hp)) p q 0 op oq (proj₂ (proj₂ (part-in rows p w op hp)))
        (subst (λ l → offIn l q 0 ≡ just oq)
               (sym (rw-inj (trans (sym (whole-role rows w _ D (proj₁ (proj₂ (part-in rows p w op hp)))))
                                   (whole-role rows w _ D (proj₁ (proj₂ (part-in rows q w oq hq)))))))
               (proj₂ (proj₂ (part-in rows q w oq hq))))
        ne

    wf-reg : ∀ x ps → role x ≡ rWhole ps → ∀ q → In q ps → Σ Reg (λ q′ → (lcRegAt cfg q ≡ HM.Just q′) × (regName q′ ≡ q))
    wf-reg x ps h q i = named-reg q (lcRegAt cfg q) (all-In (namedAt (lcRegAt cfg)) ps q (r-named x ps (whole-in rows x ps h)) i)

    wf-nodup : ∀ x ps → role x ≡ rWhole ps → Nodup ps
    wf-nodup x ps h = nodup-of ps (row-distinct rows x ps D (whole-in rows x ps h))

    low-or : ∀ x ps → splitBy (lcRegAt cfg) x ps ≡ [] → (not (null (splitBy (lcRegAt cfg) x ps)) ≡ True) ⊎ (single ps ≡ True) → single ps ≡ True
    low-or x ps sp (inj₁ t) = ⊥-elim (tf (trans (sym t) (cong (λ l → not (null l)) sp)))
    low-or x ps sp (inj₂ s) = s

    wf-low : ∀ x ps p → role x ≡ rWhole ps → splitOf rows (lcRegAt cfg) x ≡ [] → memberN p ps ≡ True → offIn ps p 0 ≡ just 0
    wf-low x ps p h sp m =
      single-off ps p
        (low-or x ps (trans (cong (splitBy (lcRegAt cfg) x) (sym (vp x ps (role x) (viewOf rows x) (role-view rows x) h))) sp)
                (||-T (r-low x ps (whole-in rows x ps h))))
        m

    open Laws wf-mach wf-wp wf-pw wf-fit wf-apart wf-reg wf-nodup wf-low cfg-split cfg-parts public

    -- The semantics' register file: this model's, its views the rows'
    -- (the configuration's overlaps too: liveCfgA sets them so).
    regFile : (∀ n → lcOverlaps cfg n ≡ overlapsOf rows n) → RegFile cfg
    regFile cfg-ov = record
      { Ok         = Ok
      ; Fits       = Fits
      ; fits-part  = λ r o p i → ra-fits p (proj₂ (proj₂ (proj₂ (pa-at r o p i))))
      ; fits-reg   = ra-fits
      ; part-fit   = part-fit
      ; fits-same  = fits-same
      ; write      = write
      ; write-ok   = write-ok
      ; frame      = λ r v ρ n h → frame r v ρ n (subst (λ l → memberN n l ≡ False) (cfg-ov (regName r)) h)
      ; local      = local
      ; covers     = λ r v ρ ρ′ n h → covers r v ρ ρ′ n (subst (λ l → memberN n l ≡ True) (cfg-parts (regName r)) h)
      ; halves     = halves
      ; part-read  = part-read
      ; part-write = part-write
      ; write-read = λ r v ρ _ f lt → write-read r v ρ f lt
      ; write-self = write-self
      ; Room       = Room
      ; fits-room  = fits-room
      ; write-room = λ r v ρ _ h lt → write-room r v ρ h lt
      ; low-read   = low-read }

    -- -----------------------------------------------------------------------
    -- spCanon: what overlaps a stack pointer at its width, no part of
    -- another register, is fixed by its bits (itself by its range, its
    -- parts as slices of it)

    wp-no : ∀ {ps} → rWhole ps ≡ rPlain → ⊥
    wp-no ()

    canon-B : ∀ s B ps → role s ≡ rWhole ps → nameW s ≡ just B → B ≡ mw s
    canon-B s B ps hr hw = just-inj (trans (sym hw) (wf-mach s (λ e → wp-no (trans (sym hr) e))))

    canon-self : ∀ s B ρ ρ′ → nameW s ≡ just B → Ok ρ → Ok ρ′ → mod2 B (ρ s) ≡ mod2 B (ρ′ s) → ρ s ≡ ρ′ s
    canon-self s B ρ ρ′ hw ok ok′ h = trans (ok-range ok s B hw) (trans (cong +_ h) (sym (ok-range ok′ s B hw)))

    canon-part : ∀ s B ps ρ ρ′ n o → role s ≡ rWhole ps → nameW s ≡ just B → Ok ρ → Ok ρ′ → mod2 B (ρ s) ≡ mod2 B (ρ′ s)
               → offIn ps n 0 ≡ just o → ρ n ≡ ρ′ n
    canon-part s B ps ρ ρ′ n o hr hw ok ok′ h off =
      trans (ok-part ok n s o (wf-wp s ps n o hr off))
        (trans (cong (λ z → + slice o (mw n) z)
                     (trans (cong (λ k → mod2 k (ρ s)) (sym (canon-B s B ps hr hw)))
                            (trans h (cong (λ k → mod2 k (ρ′ s)) (canon-B s B ps hr hw)))))
               (sym (ok-part ok′ n s o (wf-wp s ps n o hr off))))

    canon-one : ∀ s B ρ ρ′ n → nameW s ≡ just B → Ok ρ → Ok ρ′ → mod2 B (ρ s) ≡ mod2 B (ρ′ s) → n ≡ s ⊎ memberN n [] ≡ True → ρ n ≡ ρ′ n
    canon-one s B ρ ρ′ .s hw ok ok′ h (inj₁ refl) = canon-self s B ρ ρ′ hw ok ok′ h
    canon-one s B ρ ρ′ n  hw ok ok′ h (inj₂ ())

    canon-w : ∀ s B ps ρ ρ′ n → role s ≡ rWhole ps → nameW s ≡ just B → Ok ρ → Ok ρ′ → mod2 B (ρ s) ≡ mod2 B (ρ′ s)
            → n ≡ s ⊎ memberN n ps ≡ True → ρ n ≡ ρ′ n
    canon-w s B ps ρ ρ′ .s hr hw ok ok′ h (inj₁ refl) = canon-self s B ρ ρ′ hw ok ok′ h
    canon-w s B ps ρ ρ′ n  hr hw ok ok′ h (inj₂ m) =
      canon-part s B ps ρ ρ′ n (proj₁ (off-found ps n 0 m)) hr hw ok ok′ h (proj₂ (off-found ps n 0 m))

    -- (where the stack pointer is a part: its whole, exactly its parts,
    -- none of them the whole or the name z, is what they are)
    PartOK : String → String → Set
    PartOK z w = Σ String (λ h → Σ (List String) (λ hs → lcSplit cfg w ≡ h ∷ hs))
                 × ((memberN w (lcSplit cfg w) ≡ False) × (memberN z (lcSplit cfg w) ≡ False))

    two-b : ∀ p s w (b : Bool) → (p == s) ≡ b → (p ≡ s → ⊥) → memberN p (w ∷ []) ≡ False → memberN p (s ∷ w ∷ []) ≡ False
    two-b p s w True  e ns h = ⊥-elim (ns (eqS p s e))
    two-b p s w False e ns h = trans (cong (λ b → b || memberN p (w ∷ [])) e) h

    two-mem : ∀ p s w → (p ≡ s → ⊥) → (p ≡ w → ⊥) → memberN p (s ∷ w ∷ []) ≡ False
    two-mem p s w ns nw = two-b p s w (p == s) refl ns (one-mem p w (p == w) refl nw)

    not-in : ∀ p x l → memberN x l ≡ False → memberN p l ≡ True → p ≡ x → ⊥
    not-in p .p l f t refl = tf (trans (sym t) f)

    canon-sp : ∀ z s B w ρ ρ′ p → nameW s ≡ just B → Ok ρ → Ok ρ′ → mod2 B (ρ s) ≡ mod2 B (ρ′ s)
             → (∀ n → memberN n (overlapsOf rows s) ≡ False → (n ≡ z → ⊥) → ρ n ≡ ρ′ n)
             → overlapsOf rows s ≡ s ∷ w ∷ [] → PartOK z w → memberN p (lcSplit cfg w) ≡ True → (p ≡ s) ⊎ (p ≡ s → ⊥) → ρ p ≡ ρ′ p
    canon-sp z s B w ρ ρ′ .s hw ok ok′ h pl ov po mp (inj₁ refl) = canon-self s B ρ ρ′ hw ok ok′ h
    canon-sp z s B w ρ ρ′ p  hw ok ok′ h pl ov (_ , nw , nz) mp (inj₂ ne) =
      pl p (trans (cong (memberN p) ov) (two-mem p s w ne (not-in p w (lcSplit cfg w) nw mp))) (not-in p z (lcSplit cfg w) nz mp)

    canon-pw : ∀ z s B w ρ ρ′ → nameW s ≡ just B → Ok ρ → Ok ρ′ → mod2 B (ρ s) ≡ mod2 B (ρ′ s)
             → (∀ n → memberN n (overlapsOf rows s) ≡ False → (n ≡ z → ⊥) → ρ n ≡ ρ′ n)
             → overlapsOf rows s ≡ s ∷ w ∷ [] → PartOK z w → ρ w ≡ ρ′ w
    canon-pw z s B w ρ ρ′ hw ok ok′ h pl ov po@((x , xs , e) , _) =
      halves ρ ρ′ w x xs ok ok′ e (λ p mp → canon-sp z s B w ρ ρ′ p hw ok ok′ h pl ov po (subst (λ l → memberN p l ≡ True) (sym e) mp) (dec p s))

    canon-p1 : ∀ z s B w ρ ρ′ n → nameW s ≡ just B → Ok ρ → Ok ρ′ → mod2 B (ρ s) ≡ mod2 B (ρ′ s)
             → (∀ n → memberN n (overlapsOf rows s) ≡ False → (n ≡ z → ⊥) → ρ n ≡ ρ′ n)
             → overlapsOf rows s ≡ s ∷ w ∷ [] → PartOK z w → n ≡ w ⊎ memberN n [] ≡ True → ρ n ≡ ρ′ n
    canon-p1 z s B w ρ ρ′ .w hw ok ok′ h pl ov po (inj₁ refl) = canon-pw z s B w ρ ρ′ hw ok ok′ h pl ov po
    canon-p1 z s B w ρ ρ′ n  hw ok ok′ h pl ov po (inj₂ ())

    canon-p2 : ∀ z s B w ρ ρ′ n → nameW s ≡ just B → Ok ρ → Ok ρ′ → mod2 B (ρ s) ≡ mod2 B (ρ′ s)
             → (∀ n → memberN n (overlapsOf rows s) ≡ False → (n ≡ z → ⊥) → ρ n ≡ ρ′ n)
             → overlapsOf rows s ≡ s ∷ w ∷ [] → PartOK z w → n ≡ s ⊎ memberN n (w ∷ []) ≡ True → ρ n ≡ ρ′ n
    canon-p2 z s B w ρ ρ′ .s hw ok ok′ h pl ov po (inj₁ refl) = canon-self s B ρ ρ′ hw ok ok′ h
    canon-p2 z s B w ρ ρ′ n  hw ok ok′ h pl ov po (inj₂ m) = canon-p1 z s B w ρ ρ′ n hw ok ok′ h pl ov po (∈-∷ n w [] m)

    canon-v : ∀ z s B R V → VR s R V → viewOf rows s ≡ V → role s ≡ R → (∀ w o → role s ≡ rPart w o → PartOK z w) → ∀ ρ ρ′ → nameW s ≡ just B → Ok ρ → Ok ρ′
            → mod2 B (ρ s) ≡ mod2 B (ρ′ s) → (∀ n → memberN n (overlapsOf rows s) ≡ False → (n ≡ z → ⊥) → ρ n ≡ ρ′ n)
            → ∀ n → memberN n (HM.maybe (s ∷ []) HT.fst V) ≡ True → ρ n ≡ ρ′ n
    canon-v z s B .(rWhole ps) _ (vr-w ps) ev hr np ρ ρ′ hw ok ok′ h pl n m = canon-w s B ps ρ ρ′ n hr hw ok ok′ h (∈-∷ n s ps m)
    canon-v z s B .(rPart w o) _ (vr-p w o) ev hr np ρ ρ′ hw ok ok′ h pl n m =
      canon-p2 z s B w ρ ρ′ n hw ok ok′ h pl (cong (HM.maybe (s ∷ []) HT.fst) ev) (np w o hr) (∈-∷ n s (w ∷ []) m)
    canon-v z s B .rPlain      _ vr-n       ev hr np ρ ρ′ hw ok ok′ h pl n m = canon-one s B ρ ρ′ n hw ok ok′ h (∈-∷ n s [] m)

    -- The frame's spCanon: z is sp0, which no register is.
    sp-canon : ∀ z s B → nameW s ≡ just B → (∀ w o → role s ≡ rPart w o → PartOK z w) → ∀ ρ ρ′ → Ok ρ → Ok ρ′ → mod2 B (ρ s) ≡ mod2 B (ρ′ s)
             → (∀ n → memberN n (overlapsOf rows s) ≡ False → (n ≡ z → ⊥) → ρ n ≡ ρ′ n)
             → ∀ n → memberN n (overlapsOf rows s) ≡ True → ρ n ≡ ρ′ n
    sp-canon z s B hw np ρ ρ′ ok ok′ h pl n m = canon-v z s B (role s) (viewOf rows s) (role-view rows s) refl refl np ρ ρ′ hw ok ok′ h pl n m

