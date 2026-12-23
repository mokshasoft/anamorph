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
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; _≤_; _^_)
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
open import Anamorph.Word.Slice using (slice; slice-<)
open import Anamorph.Word.Insert hiding (if-T; if-F)
open import Anamorph.Flow.Live using (LiveCfg; lcRegAt)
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
