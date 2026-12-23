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
open import Data.Bool.Base using (_∧_; false)
open import Anamorph.Word.Bits using (bitAt; bit-ext; below-bit)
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
open import Anamorph.Word.Arith using (mod2-mod2)
open import Data.Nat.DivMod using (m<n⇒m%n≡m)
open import Data.Nat.Properties using (m^n≢0)
open import Anamorph.Word.Slice using (slice; slice-<; slice-bit)
open import Anamorph.IR.EvalI using (bitsI)
open import Anamorph.IR.EvalI.Model using (bitsI-ok)
open import Haskell.Data.Maybe using (mapMaybe)
open import Anamorph.Prim using (addI; eqI)
open import Anamorph.Word.Insert hiding (if-T; if-F)
open import Anamorph.Flow.Live using (LiveCfg; lcRegAt; lcSplit; lcParts; partsAt)
open import Anamorph.Flow.Model
open import Anamorph.Prim.Names.Laws using (eqS; eqS-refl; bool; if-T; if-F; ∈-here; ∈-there; ∈-∷; ∉→¬∈; _∈N_; _∉N_)
open import Anamorph.Prim.Names using (memberN)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)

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

  wd-fits : ∀ r → Fits r → wd r ≡ bits (regW r)
  wd-fits r h = cong (λ m → wPl m (bits (regW r))) h

  write-read : ∀ r v ρ → Fits r → v < 2 ^ bits (regW r) → mod2 (bits (regW r)) (write r v ρ (regName r)) ≡ v
  write-read r v ρ f lt =
    trans (cong (mod2 (bits (regW r))) (trans (self-by (role (regName r)) r v ρ) (cong (λ k → + mod2 k (+ v)) (wd-fits r f))))
          (trans (mod2-mod2 (bits (regW r)) (+ v)) (mod2-small (bits (regW r)) v lt))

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

    part-read-by : ∀ ρ r o p → Ok ρ → Fits r → Σ (List String) (λ ps → (role (regName r) ≡ rWhole ps) × ZO ps 0 o p)
                 → mod2 (bits (regW p)) (ρ (regName p)) ≡ slice o (bits (regW p)) (mod2 (bits (regW r)) (ρ (regName r)))
    part-read-by ρ r o p ok f (ps , e , off , ra) =
      trans (cong (mod2 (bits (regW p))) (ok-part ok (regName p) (regName r) o (wf-wp (regName r) ps (regName p) o e off)))
        (trans (cong (λ k → mod2 (bits (regW p)) (+ slice o k (mod2 (mw (regName r)) (ρ (regName r))))) (ra-mw p ra))
          (trans (mod2-small (bits (regW p)) _ (slice-< o (bits (regW p)) _))
                 (cong (λ k → slice o (bits (regW p)) (mod2 k (ρ (regName r)))) (sym (fits-mw r (rWhole ps) e (λ ()) f)))))

    part-read : ∀ ρ r o p → Ok ρ → Fits r → In (+ o HT., p) (partsAt cfg r)
              → mod2 (bits (regW p)) (ρ (regName p)) ≡ slice o (bits (regW p)) (mod2 (bits (regW r)) (ρ (regName r)))
    part-read ρ r o p ok f i = part-read-by ρ r o p ok f (pa-at r o p i)

    -- -----------------------------------------------------------------------
    -- part-write

    part-write-by : ∀ ρ ρ′ r o p v → Fits r → v < 2 ^ bits (regW r) → Σ (List String) (λ ps → (role (regName r) ≡ rWhole ps) × ZO ps 0 o p)
                  → write r v ρ (regName p) ≡ write p (slice o (bits (regW p)) v) ρ′ (regName p)
    part-write-by ρ ρ′ r o p v f lt (ps , e , off , ra) =
      trans (part-of (at r v ρ (regName p)) e off)
        (trans (cong₂ (λ k z → + slice o k z) (ra-mw p ra) (trans (cong (λ k → mod2 k (+ v)) (wd-fits r f)) (mod2-small (bits (regW r)) v lt)))
               (sym (trans (self-by (role (regName p)) p (slice o (bits (regW p)) v) ρ′)
                           (trans (cong (λ k → + mod2 k (+ slice o (bits (regW p)) v)) (wd-fits p (ra-fits p ra)))
                                  (cong +_ (mod2-small (bits (regW p)) _ (slice-< o (bits (regW p)) v)))))))

    part-write : ∀ ρ ρ′ r o p v → Ok ρ → Ok ρ′ → Fits r → In (+ o HT., p) (partsAt cfg r) → v < 2 ^ bits (regW r)
               → write r v ρ (regName p) ≡ write p (slice o (bits (regW p)) v) ρ′ (regName p)
    part-write ρ ρ′ r o p v _ _ f i lt = part-write-by ρ ρ′ r o p v f lt (pa-at r o p i)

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

    sumMW : List String → ℕ
    sumMW []       = 0
    sumMW (p ∷ ps) = mw p + sumMW ps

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

    -- (the split, as the views give it)
    wa : ∀ m → HM.maybe 0 (λ q → bitsI (regW q)) m ≡ + mwOf m
    wa HM.Nothing  = refl
    wa (HM.Just q) = bitsI-ok (regW q)

    sw : ∀ ps → sumWidths (lcRegAt cfg) ps ≡ + sumMW ps
    sw []       = refl
    sw (p ∷ ps) = cong₂ addI (wa (lcRegAt cfg p)) (sw ps)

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
