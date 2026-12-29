-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Frame.Slots, which agda2hs compiles.)
--
-- framePass's step 3a, an expression (plan 0.16, "How step 3 is built"):
-- from states related (each region's variable holds the input's bytes
-- there, all else agrees but the regions' bytes), an expression the check
-- passes, its loads inside a region read from the variable, has the
-- input's value. What the run must give: each access through sp0 + c at
-- its address in the address space (the frame does not wrap past 2^64),
-- and each access through any other address none of a region's bytes
-- (the stack discipline: a frame whose address never escapes is reached
-- by no other pointer).
-- (cp: the memory cell's bits less one, Flow.Sem's Floats' cellP)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕC
import Data.Integer.Base as ℤC
open import Data.Bool.Base using (Bool)

module Anamorph.Flow.Frame.Slots.Expr (cp : ℕ) (dn : Bool) where

open import Haskell.Prelude using (Bool; True; False; _&&_; _||_; not; all; elem; List; []; _∷_; String; if_then_else_; id; _==_)
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Haskell.Prim using (magic)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_; map)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (⊤; tt)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.List.Base using (upTo; applyUpTo; foldr)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; _<_; _<ᵇ_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ℤP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)

open import Anamorph.IR.Expr
open import Anamorph.IR.Eval using (module Meaning)
open import Anamorph.IR.Typing using (bits)
open import Anamorph.IR.Simplify.Typing using (eqW-sound)
open import Anamorph.Word using (mod2; shiftRℕ; shr; trunc)
open import Anamorph.Word.Laws using (mod2-id; mod2-<)
open import Anamorph.Word.Slice using (slice; slice-<)
open import Anamorph.Word.Insert using (if-T; ltb-t)
open import Data.Nat.DivMod using (m/n≤m)
open import Data.Nat.Properties using (m^n≢0)
open import Data.Bool.Base using (T)
import Data.Bool.Base as DB
open import Anamorph.Flow.Cases using (typedE)
open import Anamorph.Word.Halves using (shift-0)
open import Anamorph.Prim using (eqI; mulI; subI; ltI)
open import Haskell.Data.Maybe using (isJust)
open import Anamorph.Prim.Names.Laws using (eqS; neqS)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)
open import Anamorph.Flow.Live using (LiveCfg)
open import Anamorph.Flow.Sem using (St; regs; bytes; mach; Floats; RegFile; Name)
open import Anamorph.Flow.Frame.Sp using (SpCfg; scSp; slotOff; constOf; addK; isSp0; sp0Name; mapE)
open import Anamorph.Flow.Frame.Sp.Sound using (AddK; addK-inv; const-inv) renaming (if-just to if-just′)
open import Anamorph.Flow.Frame.Slots (ℤC.+_ (ℕC.suc cp)) dn
open import Anamorph.Flow.Frame.Slots.Ints cp dn
open import Anamorph.Flow.FixCall using (isSlot)
open import Anamorph.Flow.Frame.Slots.Bytes cp using (byteN; byte<; sumB; sumB-lt; ldF; load-sum; low64)
open import Anamorph.Flow.Frame.Slots.Region cp using (regionV; regB<; slice-load; sumB-cong)

-- ---------------------------------------------------------------------------
-- Strings

neq-F′ : ∀ (x y : String) → (x ≡ y → ⊥) → (b : Bool) → (x == y) ≡ b → (x == y) ≡ False
neq-F′ x y f True  e = ⊥-elim (f (eqS x y e))
neq-F′ x y f False e = e

neq-F : ∀ (x y : String) → (x ≡ y → ⊥) → (x == y) ≡ False
neq-F x y f = neq-F′ x y f (x == y) refl

-- ---------------------------------------------------------------------------
-- The rewrite, of the syntax

module Syn (sc : SpCfg) (gs : List Region) where

  L : Expr → Expr
  L = loads sc gs

  -- Widths kept.
  wd-sh : ∀ (b : Bool) sh x → widthOf (if b then x else Shift Shr x (Const W8 sh)) ≡ widthOf x
  wd-sh True  _ _ = refl
  wd-sh False _ _ = refl

  wd-shift : ∀ sh x → widthOf (shiftBy sh x) ≡ widthOf x
  wd-shift sh x = wd-sh (eqI sh (+ 0)) sh x

  wd-fit : ∀ (b : Bool) w v x → (b ≡ True → w ≡ v) → widthOf x ≡ v → widthOf (if b then x else Trunc w x) ≡ w
  wd-fit True  w v x s e = trans e (sym (s refl))
  wd-fit False w v x s e = refl

  wd-loadOf : ∀ g w c → widthOf (loadOf g w c) ≡ w
  wd-loadOf g w c = wd-fit (eqW w (rgW g)) w (rgW g) (shiftBy (mulI (subI c (rgOff g)) (+ (ℕ.suc cp))) (RegE (rgVar g))) (eqW-sound w (rgW g)) (wd-shift (mulI (subI c (rgOff g)) (+ (ℕ.suc cp))) (RegE (rgVar g)))

  -- A load rewritten: from a region, the access inside it.
  record LoadIs (w : W) (a y : Expr) : Set where
    constructor loadIs
    field
      li-c  : ℤ
      li-g  : Region
      li-a  : slotOff sc a ≡ HM.Just li-c
      li-r  : regionAt gs li-c (bytesOf w) ≡ HM.Just li-g
      li-y  : y ≡ loadOf li-g w li-c
  open LoadIs public

  la-r : ∀ w a c → slotOff sc a ≡ HM.Just c → (m : HM.Maybe Region) → regionAt gs c (bytesOf w) ≡ m → ∀ {y}
       → HP.maybe HM.Nothing (λ g → HM.Just (loadOf g w c)) m ≡ HM.Just y → LoadIs w a y
  la-r w a c ea (HM.Just g) er refl = loadIs c g ea er refl

  la-c : ∀ w a (m : HM.Maybe ℤ) → slotOff sc a ≡ m → ∀ {y}
       → HP.maybe HM.Nothing (λ c → HP.maybe HM.Nothing (λ g → HM.Just (loadOf g w c)) (regionAt gs c (bytesOf w))) m ≡ HM.Just y → LoadIs w a y
  la-c w a (HM.Just c) ea h = la-r w a c ea (regionAt gs c (bytesOf w)) refl h

  loadAt-inv : ∀ w a {y} → loadAt sc gs w a ≡ HM.Just y → LoadIs w a y
  loadAt-inv w a h = la-c w a (slotOff sc a) refl h

  wd-mm : ∀ w a (m : HM.Maybe Expr) → loadAt sc gs w a ≡ m → widthOf (HP.maybe (MemE w a) id m) ≡ w
  wd-mm w a HM.Nothing  _ = refl
  wd-mm w a (HM.Just y) e = subst (λ z → widthOf z ≡ w) (sym (li-y (loadAt-inv w a e))) (wd-loadOf (li-g (loadAt-inv w a e)) w (li-c (loadAt-inv w a e)))

  wd-loads : ∀ e → widthOf (L e) ≡ widthOf e
  wd-loads (Const w k)   = refl
  wd-loads (RegE r)      = refl
  wd-loads (MemE w a)    = wd-mm w (L a) (loadAt sc gs w (L a)) refl
  wd-loads (Bin o a b)   = wd-loads a
  wd-loads (Shift o a b) = wd-loads a
  wd-loads (Rel o a b)   = refl
  wd-loads (Logic o a b) = refl
  wd-loads (Not a)       = refl
  wd-loads (Un o a)      = wd-loads a
  wd-loads (ZExt w a)    = refl
  wd-loads (SExt w a)    = refl
  wd-loads (Trunc w a)   = refl
  wd-loads (Sel c a b)   = wd-loads a
  wd-loads (Unk w t)     = refl

  -- No constant made, and no address in the frame.
  const-sh : ∀ (b : Bool) sh x → constOf x ≡ HM.Nothing → constOf (if b then x else Shift Shr x (Const W8 sh)) ≡ HM.Nothing
  const-sh True  _ _ e = e
  const-sh False _ _ e = refl

  const-fit : ∀ (b : Bool) w x → constOf x ≡ HM.Nothing → constOf (if b then x else Trunc w x) ≡ HM.Nothing
  const-fit True  _ _ e = e
  const-fit False _ _ e = refl

  const-loadOf : ∀ g w c → constOf (loadOf g w c) ≡ HM.Nothing
  const-loadOf g w c = const-fit (eqW w (rgW g)) w _ (const-sh (eqI (mulI (subI c (rgOff g)) (+ (ℕ.suc cp))) (+ 0)) _ (RegE (rgVar g)) refl)

  const-mm : ∀ w a (m : HM.Maybe Expr) → loadAt sc gs w a ≡ m → constOf (HP.maybe (MemE w a) id m) ≡ HM.Nothing
  const-mm w a HM.Nothing  _ = refl
  const-mm w a (HM.Just y) e = subst (λ z → constOf z ≡ HM.Nothing) (sym (li-y (loadAt-inv w a e))) (const-loadOf (li-g (loadAt-inv w a e)) w (li-c (loadAt-inv w a e)))

  const-loads : ∀ e → constOf (L e) ≡ constOf e
  const-loads (Const w k)   = refl
  const-loads (RegE r)      = refl
  const-loads (MemE w a)    = const-mm w (L a) (loadAt sc gs w (L a)) refl
  const-loads (Bin o a b)   = refl
  const-loads (Shift o a b) = refl
  const-loads (Rel o a b)   = refl
  const-loads (Logic o a b) = refl
  const-loads (Not a)       = refl
  const-loads (Un o a)      = refl
  const-loads (ZExt w a)    = refl
  const-loads (SExt w a)    = refl
  const-loads (Trunc w a)   = refl
  const-loads (Sel c a b)   = refl
  const-loads (Unk w t)     = refl

  -- The regions' names are not sp0.
  module NoSp0 (nsp : ∀ g → In g gs → (rgName g ≡ sp0Name → ⊥)) where

    slot-var : ∀ g → In g gs → slotOff sc (RegE (rgVar g)) ≡ HM.Nothing
    slot-var g i = cong (λ b → if b && eqW (rgW g) (regW (scSp sc)) then HM.Just (+ 0) else HM.Nothing) (neq-F (rgName g) sp0Name (nsp g i))

    slot-sh : ∀ (b : Bool) sh x → slotOff sc x ≡ HM.Nothing → slotOff sc (if b then x else Shift Shr x (Const W8 sh)) ≡ HM.Nothing
    slot-sh True  _ _ e = e
    slot-sh False _ _ e = refl

    slot-fit : ∀ (b : Bool) w x → slotOff sc x ≡ HM.Nothing → slotOff sc (if b then x else Trunc w x) ≡ HM.Nothing
    slot-fit True  _ _ e = e
    slot-fit False _ _ e = refl

    slot-loadOf : ∀ g w c → In g gs → slotOff sc (loadOf g w c) ≡ HM.Nothing
    slot-loadOf g w c i = slot-fit (eqW w (rgW g)) w _ (slot-sh (eqI (mulI (subI c (rgOff g)) (+ (ℕ.suc cp))) (+ 0)) _ (RegE (rgVar g)) (slot-var g i))

    slot-mm : ∀ w a (m : HM.Maybe Expr) → loadAt sc gs w a ≡ m → slotOff sc (HP.maybe (MemE w a) id m) ≡ HM.Nothing
    slot-mm w a HM.Nothing  _ = refl
    slot-mm w a (HM.Just y) e =
      subst (λ z → slotOff sc z ≡ HM.Nothing) (sym (li-y (loadAt-inv w a e)))
            (slot-loadOf (li-g (loadAt-inv w a e)) w (li-c (loadAt-inv w a e)) (proj₁ (regionAt-ok gs _ _ (li-r (loadAt-inv w a e)))))

    slot-eq : ∀ e → slotOff sc (L e) ≡ slotOff sc e
    slot-eq (Const w k)   = refl
    slot-eq (RegE r)      = refl
    slot-eq (MemE w a)    = slot-mm w (L a) (loadAt sc gs w (L a)) refl
    slot-eq (Bin o a b)   = cong₂ (addK o) (slot-eq a) (const-loads b)
    slot-eq (Shift o a b) = refl
    slot-eq (Rel o a b)   = refl
    slot-eq (Logic o a b) = refl
    slot-eq (Not a)       = refl
    slot-eq (Un o a)      = refl
    slot-eq (ZExt w a)    = slot-eq a
    slot-eq (SExt w a)    = refl
    slot-eq (Trunc w a)   = refl
    slot-eq (Sel c a b)   = refl
    slot-eq (Unk w t)     = refl

  -- An address in the frame is not rewritten.
  slot-loads : ∀ a {c} → slotOff sc a ≡ HM.Just c → L a ≡ a
  slot-loads (RegE r)    h = refl
  slot-loads (Bin o a b) h =
    cong₂ (Bin o) (slot-loads a (AddK.ak-a (addK-inv o (slotOff sc a) (constOf b) h)))
                  (subst (λ z → L z ≡ z) (sym (const-inv b (AddK.ak-b (addK-inv o (slotOff sc a) (constOf b) h)))) refl)
  slot-loads (ZExt v a)  h = cong (ZExt v) (slot-loads a h)

-- ---------------------------------------------------------------------------
-- Generic steps

bind-cong : ∀ {A B : Set} (m : Maybe A) {f g : A → Maybe B} → (∀ x → f x ≡ g x) → (m >>= f) ≡ (m >>= g)
bind-cong (just x) h = h x
bind-cong nothing  h = refl

map-cong : ∀ {A B : Set} (m : Maybe A) {f g : A → B} → (∀ x → f x ≡ g x) → map f m ≡ map g m
map-cong (just x) h = cong just (h x)
map-cong nothing  h = refl

-- A load of the bytes at is, from two memories that agree there.
ld-eq : ∀ (β β′ : ℕ → ℤ) x (is : List ℕ) → (∀ i → In i is → β (mod2 64 (+ x ℤ.+ + i)) ≡ β′ (mod2 64 (+ x ℤ.+ + i))) → ldF β x is ≡ ldF β′ x is
ld-eq β β′ x []       h = refl
ld-eq β β′ x (i ∷ is) h = cong₂ (λ u v → u ℤ.* + (2 ^ ((ℕ.suc cp) * i)) ℤ.+ v) (h i in-here) (ld-eq β β′ x is (λ j t → h j (in-there t)))

-- A w-bit access's bytes, at least one.
accIdx : W → List ℕ
accIdx w = upTo (ℕ._⊔_ 1 (ℕ._/_ (bits w) (ℕ.suc cp)))

idxB : ∀ b (t : Bool) → 0 < (if t then ℕ._/_ b (ℕ.suc cp) else 0) → ℕ._⊔_ 1 (ℕ._/_ b (ℕ.suc cp)) ≡ (if t then ℕ._/_ b (ℕ.suc cp) else 0)
idxB b True p = NP.m≤n⇒m⊔n≡n p

idx-nB : ∀ w → 0 < nB w → ℕ._⊔_ 1 (ℕ._/_ (bits w) (ℕ.suc cp)) ≡ nB w
idx-nB w p = idxB (bits w) ((bits w ℕ.% ℕ.suc cp) ℕ.≡ᵇ 0) p

in-apply : ∀ (f : ℕ → ℕ) n {i} → In i (applyUpTo f n) → Σ ℕ (λ j → j < n × i ≡ f j)
in-apply f (suc n) in-here      = 0 , s≤s z≤n , refl
in-apply f (suc n) (in-there t) = suc (proj₁ (in-apply (λ j → f (suc j)) n t)) , s≤s (proj₁ (proj₂ (in-apply (λ j → f (suc j)) n t))) , proj₂ (proj₂ (in-apply (λ j → f (suc j)) n t))

in-upTo : ∀ k {i} → In i (upTo k) → i < k
in-upTo k t = subst (_< k) (sym (proj₂ (proj₂ (in-apply (λ j → j) k t)))) (proj₁ (proj₂ (in-apply (λ j → j) k t)))

-- ---------------------------------------------------------------------------
-- The relation, and an expression's value

f-t : False ≡ True → ⊥
f-t ()

-- The relation of a function's run in the input and the output (its
-- regions from base, the stale addresses Dd): of no fact about them.
module SRDef (cfg : LiveCfg) (F : Floats cp) (RF : RegFile cfg) (gs : List Region) (base : Region → ℕ) (Dd : ℕ → Bool) where

  open RegFile RF using (Ok)

  -- A region's bytes, as its number.
  valR : St → Region → ℕ
  valR σ g = regionV (bytes σ) (base g) (nB (rgW g))

  -- An address in no region.
  Out : ℕ → Set
  Out y = ∀ g → In g gs → (y < base g) ⊎ (base g + nB (rgW g) ≤ y)

  -- An address in no region and not stale.
  OutD : ℕ → Set
  OutD y = Out y × (Dd y ≡ False)

  -- A name no region's.
  NotVar : String → Set
  NotVar n = ∀ g → In g gs → (n ≡ rgName g → ⊥)

  -- (ds: the regions dead here, step 3's link, 3: a call's slots after
  -- it; their variables need not hold their bytes)
  record SR (ds : List String) (σ τ : St) : Set where
    constructor sr
    field
      -- (a register of a slot's name: a call's slot argument, set in the
      -- output's callee only)
      s-regs : ∀ n → NotVar n → isSlot n ≡ False → regs τ n ≡ regs σ n
      s-mem  : ∀ y → OutD y → bytes τ y ≡ bytes σ y
      s-var  : ∀ g → In g gs → elem (rgName g) ds ≡ False → mod2 (bits (rgW g)) (regs τ (rgName g)) ≡ valR σ g
      s-byte : ∀ g → In g gs → ∀ j → j < nB (rgW g) → bytes σ (base g + j) ≡ + byteN (bytes σ) (base g + j)
      s-okσ  : Ok (regs σ)
      s-okτ  : Ok (regs τ)
      -- both memories hold bytes (Prog's HoldsBytes)
      s-hbσ  : ∀ a → bytes σ a ≡ + mod2 (ℕ.suc cp) (bytes σ a)
      s-hbτ  : ∀ a → bytes τ a ≡ + mod2 (ℕ.suc cp) (bytes τ a)
  open SR public

-- What a run must give of its accesses (of the data only: the link states
-- it before it has the frame's proofs).
module AccDef (cfg : LiveCfg) (F : Floats cp) (RF : RegFile cfg) (sc : SpCfg) (gs : List Region) (s0 : ℕ) (base : Region → ℕ) (Dd : ℕ → Bool) where
  open SRDef cfg F RF gs base Dd

  ev : St → Expr → Maybe ℕ
  ev σ e = Meaning.eval (mach F σ) e


  -- What the run gives of an access: through sp0 + c, its address
  -- s0 + c in the address space, and where in no region (a frame whose
  -- address escapes keeps its objects in memory: plan 0.16, G3) none of
  -- the stale set (the frame below its callers'); through another
  -- address, a region's bytes not reached.
  AccAt : St → W → Expr → HM.Maybe ℤ → Set
  AccAt σ w a (HM.Just c) = Σ ℕ (λ x → (ev σ a ≡ just x) × ((+ s0 ℤ.+ c ≡ + x) × ((x + nB w ≤ 2 ^ 64)
                            × (regionAt gs c (bytesOf w) ≡ HM.Nothing → ∀ i → In i (accIdx w) → Dd (mod2 64 (+ x ℤ.+ + i)) ≡ False))))
  AccAt σ w a HM.Nothing  = ∀ x → ev σ a ≡ just x → ∀ i → In i (accIdx w) → OutD (mod2 64 (+ x ℤ.+ + i))

  Acc : St → Expr → Set
  Acc σ (Const _ _)   = ⊤
  Acc σ (RegE _)      = ⊤
  Acc σ (MemE w a)    = AccAt σ w a (slotOff sc a) × Acc σ a
  Acc σ (Bin _ a b)   = Acc σ a × Acc σ b
  Acc σ (Shift _ a b) = Acc σ a × Acc σ b
  Acc σ (Rel _ a b)   = Acc σ a × Acc σ b
  Acc σ (Logic _ a b) = Acc σ a × Acc σ b
  Acc σ (Not a)       = Acc σ a
  Acc σ (Un _ a)      = Acc σ a
  Acc σ (ZExt _ a)    = Acc σ a
  Acc σ (SExt _ a)    = Acc σ a
  Acc σ (Trunc _ a)   = Acc σ a
  Acc σ (Sel c a b)   = Acc σ c × (Acc σ a × Acc σ b)
  Acc σ (Unk _ _)     = ⊤

module Rel (cfg : LiveCfg) (F : Floats cp) (RF : RegFile cfg) (sc : SpCfg) (gs : List Region)
  (s0 : ℕ) (base : Region → ℕ)
  -- each region in the address space, from base
  (base-at  : ∀ g → In g gs → + s0 ℤ.+ rgOff g ≡ + base g)
  (base-lim : ∀ g → In g gs → base g + nB (rgW g) ≤ 2 ^ 64)
  -- the stale addresses: memory the input's run and the output's may see
  -- apart (its callers' frames, rewritten into variables up the stack;
  -- the function reaches its frame only in its regions)
  (Dd : ℕ → Bool)
  (nsp      : ∀ g → In g gs → (rgName g ≡ sp0Name → ⊥)) where

  open RegFile RF using (Ok)
  open Syn sc gs
  open SRDef cfg F RF gs base Dd public
  open NoSp0 nsp

  open AccDef cfg F RF sc gs s0 base Dd public

  -- A region's number fits its width.
  valR-< : ∀ σ g → valR σ g < 2 ^ ((ℕ.suc cp) * nB (rgW g))
  valR-< σ g = sumB-lt (λ i → byteN (bytes σ) (base g + i)) (nB (rgW g)) (regB< (bytes σ) (base g))

  -- s0 + c inside region g, at d: the address base g + d.
  addr-at : ∀ g c d x → In g gs → c ≡ rgOff g ℤ.+ + d → + s0 ℤ.+ c ≡ + x → x ≡ base g + d
  addr-at g c d x i ec ex =
    ℤP.+-injective (trans (sym ex) (trans (cong (λ zz → + s0 ℤ.+ zz) ec) (trans (sym (ℤP.+-assoc (+ s0) (rgOff g) (+ d)))
                   (trans (cong (ℤ._+ + d) (base-at g i)) (sym (ℤP.pos-+ (base g) d))))))

  -- An access apart from region g, its bytes outside it.
  le-s0 : ∀ (u v : ℤ) x y → u ℤ.≤ v → + s0 ℤ.+ u ≡ + x → + s0 ℤ.+ v ≡ + y → x ≤ y
  le-s0 u v x y le ex ey = ℤP.drop‿+≤+ (subst₂ ℤ._≤_ ex ey (ℤP.+-monoʳ-≤ (+ s0) le))

  out-apart : ∀ g c k x i → In g gs → + s0 ℤ.+ c ≡ + x → i < k
            → (c ℤ.+ + k ℤ.≤ rgOff g) ⊎ (rgOff g ℤ.+ + nB (rgW g) ℤ.≤ c) → (x + i < base g) ⊎ (base g + nB (rgW g) ≤ x + i)
  out-apart g c k x i gi ex i< (inj₁ le) =
    inj₁ (NP.<-≤-trans (NP.+-monoʳ-< x i<)
           (le-s0 (c ℤ.+ + k) (rgOff g) (x + k) (base g) le
                  (trans (sym (ℤP.+-assoc (+ s0) c (+ k))) (trans (cong (ℤ._+ + k) ex) (sym (ℤP.pos-+ x k)))) (base-at g gi)))
  out-apart g c k x i gi ex i< (inj₂ le) =
    inj₂ (NP.≤-trans (le-s0 (rgOff g ℤ.+ + nB (rgW g)) c (base g + nB (rgW g)) x le
                            (trans (sym (ℤP.+-assoc (+ s0) (rgOff g) (+ nB (rgW g)))) (trans (cong (ℤ._+ + nB (rgW g)) (base-at g gi)) (sym (ℤP.pos-+ (base g) (nB (rgW g)))))) ex)
                     (NP.m≤m+n x i))

  -- An access inside a region: its bytes' addresses, none past 2^64.
  in-lim : ∀ g w c (iv : Inside c (nB w) g) x → In g gs → + s0 ℤ.+ c ≡ + x → ∀ i → i < nB w → x + i < 2 ^ 64
  in-lim g w c iv x gi ex i i< =
    subst (λ z → z + i < 2 ^ 64) (sym (addr-at g c (in-d iv) x gi (in-at iv) ex))
          (NP.<-≤-trans (subst (_< base g + nB (rgW g)) (sym (NP.+-assoc (base g) (in-d iv) i))
                               (NP.+-monoʳ-< (base g) (NP.<-≤-trans (NP.+-monoʳ-< (in-d iv) i<) (in-le iv))))
                        (base-lim g gi))

  in-addr : ∀ g w c (iv : Inside c (nB w) g) x → In g gs → + s0 ℤ.+ c ≡ + x → ∀ i → i < nB w → mod2 64 (+ x ℤ.+ + i) ≡ base g + (in-d iv + i)
  in-addr g w c iv x gi ex i i< =
    trans (low64 x i (in-lim g w c iv x gi ex i i<)) (trans (cong (_+ i) (addr-at g c (in-d iv) x gi (in-at iv) ex)) (NP.+-assoc (base g) (in-d iv) i))

  -- The shift of a load inside a region: its offset's bits.
  sh-eq : ∀ g c d → c ≡ rgOff g ℤ.+ + d → mulI (subI c (rgOff g)) (+ (ℕ.suc cp)) ≡ + (d * (ℕ.suc cp))
  sh-eq g c d e = trans (cong (λ z → z ℤ.* + (ℕ.suc cp)) (trans (cong (ℤ._- rgOff g) e) (zminus (rgOff g) (+ d)))) (sym (ℤP.pos-* d (ℕ.suc cp)))

  bits-64 : ∀ w → bits w ≤ 64
  bits-64 W1  = s≤s z≤n
  bits-64 W8  = NP.m≤m+n 8 56
  bits-64 W16 = NP.m≤m+n 16 48
  bits-64 W32 = NP.m≤m+n 32 32
  bits-64 W64 = NP.≤-refl

  -- d inside the region: its first byte within it.
  d-lt : ∀ g w c (iv : Inside c (nB w) g) → 0 < nB w → in-d iv < nB (rgW g)
  d-lt g w c iv pos = NP.<-≤-trans (subst (_< in-d iv + nB w) (NP.+-identityʳ (in-d iv)) (NP.+-monoʳ-< (in-d iv) pos)) (in-le iv)

  m-lt : ∀ g w c (iv : Inside c (nB w) g) → 0 < nB w → in-d iv * (ℕ.suc cp) < bits (rgW g)
  m-lt g w c iv pos =
    subst (in-d iv * (ℕ.suc cp) <_) (trans (NP.*-comm (nB (rgW g)) (ℕ.suc cp)) (sym (bits-nB (rgW g) (NP.≤-<-trans z≤n (d-lt g w c iv pos)))))
          (NP.*-monoˡ-< (ℕ.suc cp) (d-lt g w c iv pos))

  codeR-nv : ∀ r → codeReg gs r ≡ True → NotVar (regName r)
  codeR-nv r h g i e = magic (neqS (regName r) (rgName g) (all-in (λ q → not (regName r == rgName q)) gs (&&-r _ _ h) i) (sym e))

  not-t : ∀ (b : Bool) → not b ≡ True → b ≡ False
  not-t False _ = refl

  -- a register the code reads or writes: no region's, no slot's name
  plain-nv : ∀ r → plainReg gs r ≡ True → NotVar (regName r)
  plain-nv r h = codeR-nv r (&&-l (codeReg gs r) _ h)

  plain-ns : ∀ r → plainReg gs r ≡ True → isSlot (regName r) ≡ False
  plain-ns r h = not-t (isSlot (regName r)) (&&-r (codeReg gs r) _ h)

  -- a register an expression reads: sp0, or the code's
  rd-h : ∀ (b p : Bool) → (b || p) ≡ True → (b ≡ True) ⊎ (p ≡ True)
  rd-h True  p h = inj₁ refl
  rd-h False p h = inj₂ h

  sp0r-nv : ∀ r → isSp0N r ≡ True → NotVar (regName r)
  sp0r-nv r q g gi e = nsp g gi (trans (sym e) (eqS (regName r) sp0Name q))

  sp0-ns : ∀ r → isSp0N r ≡ True → isSlot (regName r) ≡ False
  sp0-ns r q = subst (λ z → isSlot z ≡ False) (sym (eqS (regName r) sp0Name q)) refl

  -- the address sp0 + c itself: fine and live
  addK-a : ∀ o (m1 : HM.Maybe ℤ) m2 {c} → addK o m1 m2 ≡ HM.Just c → Σ ℤ (λ c′ → m1 ≡ HM.Just c′)
  addK-a o (HM.Just c1) (HM.Just wk) h = c1 , refl
  addK-a o (HM.Just c1) HM.Nothing   ()
  addK-a o HM.Nothing   m2           ()

  addK-b : ∀ o (m1 : HM.Maybe ℤ) (m2 : HM.Maybe (W HT.× ℤ)) {c} → addK o m1 m2 ≡ HM.Just c → Σ (W HT.× ℤ) (λ wk → m2 ≡ HM.Just wk)
  addK-b o (HM.Just c1) (HM.Just wk) h = wk , refl
  addK-b o (HM.Just c1) HM.Nothing   ()
  addK-b o HM.Nothing   m2           ()

  cst-ok : ∀ b {wk} → constOf b ≡ HM.Just wk → exprOkS sc gs b ≡ True
  cst-ok (Const w k)   h = refl
  cst-ok (RegE _)      ()
  cst-ok (MemE _ _)    ()
  cst-ok (Bin _ _ _)   ()
  cst-ok (Shift _ _ _) ()
  cst-ok (Rel _ _ _)   ()
  cst-ok (Logic _ _ _) ()
  cst-ok (Not _)       ()
  cst-ok (Un _ _)      ()
  cst-ok (ZExt _ _)    ()
  cst-ok (SExt _ _)    ()
  cst-ok (Trunc _ _)   ()
  cst-ok (Sel _ _ _)   ()
  cst-ok (Unk _ _)     ()

  cst-live : ∀ ds b {wk} → constOf b ≡ HM.Just wk → readsLive sc gs ds b ≡ True
  cst-live ds (Const w k)   h = refl
  cst-live ds (RegE _)      ()
  cst-live ds (MemE _ _)    ()
  cst-live ds (Bin _ _ _)   ()
  cst-live ds (Shift _ _ _) ()
  cst-live ds (Rel _ _ _)   ()
  cst-live ds (Logic _ _ _) ()
  cst-live ds (Not _)       ()
  cst-live ds (Un _ _)      ()
  cst-live ds (ZExt _ _)    ()
  cst-live ds (SExt _ _)    ()
  cst-live ds (Trunc _ _)   ()
  cst-live ds (Sel _ _ _)   ()
  cst-live ds (Unk _ _)     ()

  sp0-rd : ∀ (b1 b2 p : Bool) (z : HM.Maybe ℤ) {c} → (if (b1 && b2) then z else HM.Nothing) ≡ HM.Just c → (b1 || p) ≡ True
  sp0-rd True  b2 p z h = refl
  sp0-rd False b2 p z ()

  slot-ok : ∀ a {c} → slotOff sc a ≡ HM.Just c → exprOkS sc gs a ≡ True
  slot-ok (RegE r)      h = sp0-rd (regName r == sp0Name) (eqW (regW r) (regW (scSp sc))) (plainReg gs r) _ h
  slot-ok (Bin o a b)   h = cong₂ _&&_ (slot-ok a (proj₂ (addK-a o (slotOff sc a) (constOf b) h))) (cst-ok b (proj₂ (addK-b o (slotOff sc a) (constOf b) h)))
  slot-ok (ZExt w a)    h = slot-ok a h
  slot-ok (Const _ _)   ()
  slot-ok (MemE _ _)    ()
  slot-ok (Shift _ _ _) ()
  slot-ok (Rel _ _ _)   ()
  slot-ok (Logic _ _ _) ()
  slot-ok (Not _)       ()
  slot-ok (Un _ _)      ()
  slot-ok (SExt _ _)    ()
  slot-ok (Trunc _ _)   ()
  slot-ok (Sel _ _ _)   ()
  slot-ok (Unk _ _)     ()

  slot-live : ∀ ds a {c} → slotOff sc a ≡ HM.Just c → readsLive sc gs ds a ≡ True
  slot-live ds (RegE r)      h = refl
  slot-live ds (Bin o a b)   h = cong₂ _&&_ (slot-live ds a (proj₂ (addK-a o (slotOff sc a) (constOf b) h))) (cst-live ds b (proj₂ (addK-b o (slotOff sc a) (constOf b) h)))
  slot-live ds (ZExt w a)    h = slot-live ds a h
  slot-live ds (Const _ _)   ()
  slot-live ds (MemE _ _)    ()
  slot-live ds (Shift _ _ _) ()
  slot-live ds (Rel _ _ _)   ()
  slot-live ds (Logic _ _ _) ()
  slot-live ds (Not _)       ()
  slot-live ds (Un _ _)      ()
  slot-live ds (SExt _ _)    ()
  slot-live ds (Trunc _ _)   ()
  slot-live ds (Sel _ _ _)   ()
  slot-live ds (Unk _ _)     ()

  -- an access's check: its size positive; in no region, the other side
  pos-or : ∀ (b p q : Bool) → ((b && p) || (b && q)) ≡ True → b ≡ True
  pos-or True  p q h = refl
  pos-or False p q ()

  or-r : ∀ (b q : Bool) → ((b && False) || q) ≡ True → q ≡ True
  or-r True  q h = h
  or-r False q h = h

  map-cong′ : ∀ {A B : Set} (m : Maybe A) {f g : A → B} → (∀ x → m ≡ just x → f x ≡ g x) → map f m ≡ map g m
  map-cong′ (just x) h = cong just (h x refl)
  map-cong′ nothing  h = refl

  loadAt-none : ∀ w a → slotOff sc a ≡ HM.Nothing → loadAt sc gs w a ≡ HM.Nothing
  loadAt-none w a e = cong (HP.maybe HM.Nothing (λ c → HP.maybe HM.Nothing (λ g → HM.Just (loadOf g w c)) (regionAt gs c (bytesOf w)))) e

  loadAt-just : ∀ w a {c} → slotOff sc a ≡ HM.Just c → loadAt sc gs w a ≡ HP.maybe HM.Nothing (λ g → HM.Just (loadOf g w c)) (regionAt gs c (bytesOf w))
  loadAt-just w a e = cong (HP.maybe HM.Nothing (λ c → HP.maybe HM.Nothing (λ g → HM.Just (loadOf g w c)) (regionAt gs c (bytesOf w)))) e

  -- An access in the frame apart from every region: each byte outside.
  out-apart-r : ∀ w c x → + s0 ℤ.+ c ≡ + x → x + nB w ≤ 2 ^ 64 → 0 < nB w → all (apart c (bytesOf w)) gs ≡ True
               → ∀ i → In i (accIdx w) → Out (mod2 64 (+ x ℤ.+ + i))
  out-apart-r w c x es lim pos allap i t g gi =
    subst (λ z → (z < base g) ⊎ (base g + nB (rgW g) ≤ z))
          (sym (low64 x i (NP.<-≤-trans (NP.+-monoʳ-< x (subst (i <_) (idx-nB w pos) (in-upTo _ t))) lim)))
          (out-apart g c (nB w) x i gi es (subst (i <_) (idx-nB w pos) (in-upTo _ t))
                     (apart-ok c (nB w) g (subst (λ z → apart c z g ≡ True) (bytes-nat w) (all-in (apart c (bytesOf w)) gs allap gi))))

  nt : ∀ b → not b ≡ True → b ≡ False
  nt False _ = refl

  module At {ds : List String} {σ τ : St} (R : SR ds σ τ) where

    open import Anamorph.Flow.Sem.Eval using (module Ops)
    open Ops F τ σ using (binOp-eq; relOp-eq; unOp-eq)
    module Eτ = Meaning (mach F τ)
    module Eσ = Meaning (mach F σ)

    sp0-nv : NotVar sp0Name
    sp0-nv g i e = nsp g i (sym e)

    -- Each operator, its operands' values the same.
    bin-c : ∀ o a a′ b b′ → widthOf a′ ≡ widthOf a → ev τ a′ ≡ ev σ a → ev τ b′ ≡ ev σ b → ev τ (Bin o a′ b′) ≡ ev σ (Bin o a b)
    bin-c o a a′ b b′ wd ha hb =
      trans (cong₂ (λ p q → p >>= λ x → q >>= λ y → Eτ.binOp o (bits (widthOf a′)) x y) ha hb)
            (bind-cong (ev σ a) (λ x → bind-cong (ev σ b) (λ y → trans (cong (λ u → Eτ.binOp o (bits u) x y) wd) (binOp-eq o (bits (widthOf a)) x y))))

    shift-c : ∀ o a a′ b b′ → widthOf a′ ≡ widthOf a → ev τ a′ ≡ ev σ a → ev τ b′ ≡ ev σ b → ev τ (Shift o a′ b′) ≡ ev σ (Shift o a b)
    shift-c o a a′ b b′ wd ha hb =
      trans (cong₂ (λ p q → p >>= λ x → map (Eτ.shOp o (bits (widthOf a′)) x) q) ha hb)
            (cong (λ u → ev σ a >>= λ x → map (Eτ.shOp o (bits u) x) (ev σ b)) wd)

    rel-c : ∀ o a a′ b b′ → widthOf a′ ≡ widthOf a → ev τ a′ ≡ ev σ a → ev τ b′ ≡ ev σ b → ev τ (Rel o a′ b′) ≡ ev σ (Rel o a b)
    rel-c o a a′ b b′ wd ha hb =
      trans (cong₂ (λ p q → p >>= λ x → q >>= λ y → map Eτ.bool (Eτ.relOp o (bits (widthOf a′)) x y)) ha hb)
            (bind-cong (ev σ a) (λ x → bind-cong (ev σ b) (λ y → trans (cong (λ u → map Eτ.bool (Eτ.relOp o (bits u) x y)) wd) (cong (map Eτ.bool) (relOp-eq o (bits (widthOf a)) x y)))))

    logic-c : ∀ o a a′ b b′ → ev τ a′ ≡ ev σ a → ev τ b′ ≡ ev σ b → ev τ (Logic o a′ b′) ≡ ev σ (Logic o a b)
    logic-c LAnd a a′ b b′ ha hb = cong₂ (λ p q → p >>= λ x → DB.if Eτ.nonzero x then map (λ y → Eτ.bool (Eτ.nonzero y)) q else just 0) ha hb
    logic-c LOr  a a′ b b′ ha hb = cong₂ (λ p q → p >>= λ x → DB.if Eτ.nonzero x then just 1 else map (λ y → Eτ.bool (Eτ.nonzero y)) q) ha hb

    un-c : ∀ o a a′ → widthOf a′ ≡ widthOf a → ev τ a′ ≡ ev σ a → ev τ (Un o a′) ≡ ev σ (Un o a)
    un-c o a a′ wd ha =
      trans (cong (λ p → p >>= Eτ.unOp o (bits (widthOf a′))) ha)
            (bind-cong (ev σ a) (λ x → trans (cong (λ u → Eτ.unOp o (bits u) x) wd) (unOp-eq o (bits (widthOf a)) x)))

    sext-c : ∀ w a a′ → widthOf a′ ≡ widthOf a → ev τ a′ ≡ ev σ a → ev τ (SExt w a′) ≡ ev σ (SExt w a)
    sext-c w a a′ wd ha = trans (cong (map (Anamorph.Word.sext (bits (widthOf a′)) (bits w))) ha) (cong (λ u → map (Anamorph.Word.sext (bits u) (bits w)) (ev σ a)) wd)

    trunc-c : ∀ w a a′ → widthOf a′ ≡ widthOf a → ev τ a′ ≡ ev σ a → ev τ (Trunc w a′) ≡ ev σ (Trunc w a)
    trunc-c w a a′ wd ha = trans (cong (map (trunc (bits (widthOf a′)) (bits w))) ha) (cong (λ u → map (trunc (bits u) (bits w)) (ev σ a)) wd)

    sel-c : ∀ c c′ a a′ b b′ → ev τ c′ ≡ ev σ c → ev τ a′ ≡ ev σ a → ev τ b′ ≡ ev σ b → ev τ (Sel c′ a′ b′) ≡ ev σ (Sel c a b)
    sel-c c c′ a a′ b b′ hc ha hb =
      trans (cong (λ p → p >>= λ v → DB.if Eτ.nonzero v then ev τ a′ else ev τ b′) hc)
            (bind-cong (ev σ c) (λ v → cong₂ (λ p q → DB.if Eτ.nonzero v then p else q) ha hb))

    const-ev : ∀ b {w k} → b ≡ Const w k → ev τ b ≡ ev σ b
    const-ev .(Const _ _) refl = refl

    -- An address sp0 + c: the same value.
    chain-eq : ∀ a {c} → slotOff sc a ≡ HM.Just c → ev τ a ≡ ev σ a
    chain-eq (RegE r) h =
      cong (λ z → just (mod2 (bits (regW r)) z))
           (s-regs R (regName r) (λ g i e → sp0-nv g i (trans (sym (eqS (regName r) sp0Name (&&-l _ _ (proj₁ (if-just′ (isSp0 sc r) h))))) e))
                   (subst (λ z → isSlot z ≡ False) (sym (eqS (regName r) sp0Name (&&-l _ _ (proj₁ (if-just′ (isSp0 sc r) h))))) refl))
    chain-eq (Bin o a b) h =
      bin-c o a a b b refl (chain-eq a (AddK.ak-a (addK-inv o (slotOff sc a) (constOf b) h)))
            (const-ev b (const-inv b (AddK.ak-b (addK-inv o (slotOff sc a) (constOf b) h))))
    chain-eq (ZExt v a) h = chain-eq a h

    -- A load from bytes outside every region: the same.
    load-out : ∀ w x → (∀ i → In i (accIdx w) → OutD (mod2 64 (+ x ℤ.+ + i))) → Eτ.load (bits w) x ≡ Eσ.load (bits w) x
    load-out w x h = ld-eq (bytes τ) (bytes σ) x (accIdx w) (λ i t → s-mem R _ (h i t))

    -- A load inside a region: those bits of its number.
    in-mo : ∀ g w c (iv : Inside c (nB w) g) x → In g gs → + s0 ℤ.+ c ≡ + x
          → ∀ i → i < nB w → bytes σ (mod2 64 (+ x ℤ.+ + i)) ≡ + byteN (bytes σ) (mod2 64 (+ x ℤ.+ + i))
    in-mo g w c iv x gi ex i i< =
      subst (λ z → bytes σ z ≡ + byteN (bytes σ) z) (sym (in-addr g w c iv x gi ex i i<))
            (s-byte R g gi (in-d iv + i) (NP.<-≤-trans (NP.+-monoʳ-< (in-d iv) i<) (in-le iv)))

    load-in : ∀ g w c (iv : Inside c (nB w) g) x → In g gs → 0 < nB w → + s0 ℤ.+ c ≡ + x
            → mod2 (bits w) (Eσ.load (bits w) x) ≡ slice ((ℕ.suc cp) * in-d iv) ((ℕ.suc cp) * nB w) (valR σ g)
    load-in g w c iv x gi pos ex =
      trans (cong (mod2 (bits w)) (trans (cong (λ z → ldF (bytes σ) x (upTo z)) (idx-nB w pos)) (load-sum (bytes σ) x (nB w) (in-mo g w c iv x gi ex))))
            (trans (cong (λ z → mod2 (bits w) (+ z)) (trans (sumB-cong _ _ (nB w) (λ i i< → cong (byteN (bytes σ)) (in-addr g w c iv x gi ex i i<)))
                                                            (slice-load (bytes σ) (base g) (nB (rgW g)) (in-d iv) (nB w) (in-le iv))))
                   (mod2-id (bits w) (subst (λ z → slice ((ℕ.suc cp) * in-d iv) ((ℕ.suc cp) * nB w) (valR σ g) < 2 ^ z) (sym (bits-nB w pos)) (slice-< ((ℕ.suc cp) * in-d iv) ((ℕ.suc cp) * nB w) (valR σ g)))))

    -- The variable's bits, shifted down to the load's.
    Vτ : Region → ℕ
    Vτ g = mod2 (bits (rgW g)) (regs τ (rgName g))

    shv : ∀ g m (b : Bool) → eqI (+ m) (+ 0) ≡ b → m < bits (rgW g) → m < 2 ^ 8
        → ev τ (if b then RegE (rgVar g) else Shift Shr (RegE (rgVar g)) (Const W8 (+ m))) ≡ just (shiftRℕ (Vτ g) m)
    shv g m True  e _ _ = cong just (sym (trans (cong (shiftRℕ (Vτ g)) (NP.≡ᵇ⇒≡ m 0 (subst T (sym e) tt))) (shift-0 (Vτ g))))
    shv g m False e m<w m<8 = cong just (trans (cong (shr (bits (rgW g)) (Vτ g)) (mod2-id 8 m<8)) (if-T (ltb-t m (bits (rgW g)) m<w)))

    fitv : ∀ w X v (b : Bool) → ev τ X ≡ just v → (b ≡ True → v < 2 ^ bits w)
         → ev τ (if b then X else Trunc w X) ≡ just (mod2 (bits w) (+ v))
    fitv w X v True  ex lt = trans ex (cong just (sym (mod2-id (bits w) (lt refl))))
    fitv w X v False ex lt = cong (map (trunc (bits (widthOf X)) (bits w))) ex

    shr-lt : ∀ g w m → (eqW w (rgW g) ≡ True) → shiftRℕ (Vτ g) m < 2 ^ bits w
    shr-lt g w m e =
      subst (λ u → shiftRℕ (Vτ g) m < 2 ^ bits u) (sym (eqW-sound w (rgW g) e))
            (NP.≤-<-trans (m/n≤m (Vτ g) (2 ^ m) ⦃ m^n≢0 2 m ⦄) (mod2-< (bits (rgW g)) (regs τ (rgName g))))

    -- A load inside a region, from its variable: the region's bits there.
    var-load : ∀ g w c (iv : Inside c (nB w) g) → In g gs → elem (rgName g) ds ≡ False → 0 < nB w
             → ev τ (loadOf g w c) ≡ just (slice ((ℕ.suc cp) * in-d iv) ((ℕ.suc cp) * nB w) (valR σ g))
    var-load g w c iv gi lv pos =
      trans (cong (λ z → ev τ (fitTo w (rgW g) (shiftBy z (RegE (rgVar g))))) (sh-eq g c (in-d iv) (in-at iv)))
            (trans (fitv w (shiftBy (+ (in-d iv * (ℕ.suc cp))) (RegE (rgVar g))) (shiftRℕ (Vτ g) (in-d iv * (ℕ.suc cp))) (eqW w (rgW g))
                         (shv g (in-d iv * (ℕ.suc cp)) (eqI (+ (in-d iv * (ℕ.suc cp))) (+ 0)) refl (m-lt g w c iv pos)
                              (NP.<-≤-trans (m-lt g w c iv pos) (NP.≤-trans (bits-64 (rgW g)) (NP.m≤m+n 64 192))))
                         (shr-lt g w (in-d iv * (ℕ.suc cp))))
                   (cong just (cong₂ (λ u v → mod2 u (+ v)) (bits-nB w pos)
                                     (cong₂ shiftRℕ (s-var R g gi lv) (NP.*-comm (in-d iv) (ℕ.suc cp))))))

    -- An expression's value.
    mem-in : ∀ w a c x → slotOff sc a ≡ HM.Just c → ev σ a ≡ just x → ev τ a ≡ just x → + s0 ℤ.+ c ≡ + x → (r : HM.Maybe Region) → regionAt gs c (bytesOf w) ≡ r
           → ((ltI (+ 0) (bytesOf w) && isJust r) || (ltI (+ 0) (bytesOf w) && (sideOk sc c (bytesOf w) && all (apart c (bytesOf w)) gs))) ≡ True → x + nB w ≤ 2 ^ 64
           → (regionAt gs c (bytesOf w) ≡ HM.Nothing → ∀ i → In i (accIdx w) → Dd (mod2 64 (+ x ℤ.+ + i)) ≡ False)
           → HP.maybe True (λ g → not (elem (rgName g) ds)) r ≡ True
           → ev τ (HP.maybe (MemE w a) id (HP.maybe HM.Nothing (λ g → HM.Just (loadOf g w c)) r)) ≡ ev σ (MemE w a)
    mem-in w a c x e ex ex′ es (HM.Just g) er ok lim dd lv =
      trans (var-load g w c (inside-ok c (nB w) g (subst (λ z → inside c z g ≡ True) (bytes-nat w) (proj₂ (regionAt-ok gs c (bytesOf w) er))))
                      (proj₁ (regionAt-ok gs c (bytesOf w) er)) (nt _ lv) (nB-pos w (pos-or _ _ _ ok)))
            (sym (trans (cong (map (λ y → mod2 (bits w) (Eσ.load (bits w) y))) ex)
                        (cong just (load-in g w c (inside-ok c (nB w) g (subst (λ z → inside c z g ≡ True) (bytes-nat w) (proj₂ (regionAt-ok gs c (bytesOf w) er))))
                                            x (proj₁ (regionAt-ok gs c (bytesOf w) er)) (nB-pos w (pos-or _ _ _ ok)) es))))
    mem-in w a c x e ex ex′ es HM.Nothing er ok lim dd lv =
      trans (cong (map (λ y → mod2 (bits w) (Eτ.load (bits w) y))) ex′)
            (trans (cong (λ z → just (mod2 (bits w) z))
                         (load-out w x (λ i t → out-apart-r w c x es lim (nB-pos w (&&-l _ _ (or-r (ltI (+ 0) (bytesOf w)) (ltI (+ 0) (bytesOf w) && (sideOk sc c (bytesOf w) && all (apart c (bytesOf w)) gs)) ok)))
                                                     (&&-r (sideOk sc c (bytesOf w)) _ (&&-r (ltI (+ 0) (bytesOf w)) _ (or-r (ltI (+ 0) (bytesOf w)) (ltI (+ 0) (bytesOf w) && (sideOk sc c (bytesOf w) && all (apart c (bytesOf w)) gs)) ok))) i t , dd er i t)))
                   (sym (cong (map (λ y → mod2 (bits w) (Eσ.load (bits w) y))) ex)))

    mem-sim : ∀ w a (m : HM.Maybe ℤ) → slotOff sc a ≡ m
            → HP.maybe (exprOkS sc gs a) (λ c → typedE a && memOk sc gs c (bytesOf w)) m ≡ True
            → HP.maybe (readsLive sc gs ds a) (λ c → liveAt gs ds c (bytesOf w)) m ≡ True
            → AccAt σ w a m → (exprOkS sc gs a ≡ True → readsLive sc gs ds a ≡ True → ev τ (L a) ≡ ev σ a)
            → ev τ (L (MemE w a)) ≡ ev σ (MemE w a)
    mem-sim w a HM.Nothing e h lv acc ih =
      trans (cong (λ z → ev τ (HP.maybe (MemE w (L a)) id z)) (loadAt-none w (L a) (trans (slot-eq a) e)))
            (trans (cong (map (λ y → mod2 (bits w) (Eτ.load (bits w) y))) (ih h lv))
                   (map-cong′ (ev σ a) (λ y ey → cong (mod2 (bits w)) (load-out w y (acc y ey)))))
    mem-sim w a (HM.Just c) e h lv (x , ex , es , lim , dd) ih =
      subst (λ z → ev τ (HP.maybe (MemE w z) id (loadAt sc gs w z)) ≡ ev σ (MemE w a)) (sym (slot-loads a e))
            (trans (cong (λ z → ev τ (HP.maybe (MemE w a) id z)) (loadAt-just w a e))
                   (mem-in w a c x e ex (trans (cong (ev τ) (sym (slot-loads a e))) (trans (ih (slot-ok a e) (slot-live ds a e)) ex)) es
                           (regionAt gs c (bytesOf w)) refl (&&-r (typedE a) (memOk sc gs c (bytesOf w)) h) lim dd lv))

    reg-sim : ∀ r → (isSp0N r ≡ True) ⊎ (plainReg gs r ≡ True) → ev τ (RegE r) ≡ ev σ (RegE r)
    reg-sim r (inj₁ q) = cong (λ z → just (mod2 (bits (regW r)) z)) (s-regs R (regName r) (sp0r-nv r q) (sp0-ns r q))
    reg-sim r (inj₂ p) = cong (λ z → just (mod2 (bits (regW r)) z)) (s-regs R (regName r) (plain-nv r p) (plain-ns r p))

    sim-e : ∀ e → exprOkS sc gs e ≡ True → readsLive sc gs ds e ≡ True → Acc σ e → ev τ (L e) ≡ ev σ e
    sim-e (Const w k)   h l A = refl
    sim-e (RegE r)      h l A = reg-sim r (rd-h (isSp0N r) (plainReg gs r) h)
    sim-e (MemE w a)    h l A = mem-sim w a (slotOff sc a) refl h l (proj₁ A) (λ ha la → sim-e a ha la (proj₂ A))
    sim-e (Bin o a b)   h l A = bin-c o a (L a) b (L b) (wd-loads a) (sim-e a (&&-l _ _ h) (&&-l _ _ l) (proj₁ A)) (sim-e b (&&-r _ _ h) (&&-r _ _ l) (proj₂ A))
    sim-e (Shift o a b) h l A = shift-c o a (L a) b (L b) (wd-loads a) (sim-e a (&&-l _ _ h) (&&-l _ _ l) (proj₁ A)) (sim-e b (&&-r _ _ h) (&&-r _ _ l) (proj₂ A))
    sim-e (Rel o a b)   h l A = rel-c o a (L a) b (L b) (wd-loads a) (sim-e a (&&-l _ _ h) (&&-l _ _ l) (proj₁ A)) (sim-e b (&&-r _ _ h) (&&-r _ _ l) (proj₂ A))
    sim-e (Logic o a b) h l A = logic-c o a (L a) b (L b) (sim-e a (&&-l _ _ h) (&&-l _ _ l) (proj₁ A)) (sim-e b (&&-r _ _ h) (&&-r _ _ l) (proj₂ A))
    sim-e (Not a)       h l A = cong (map (λ x → Eτ.bool (x ℕ.≡ᵇ 0))) (sim-e a h l A)
    sim-e (Un o a)      h l A = un-c o a (L a) (wd-loads a) (sim-e a h l A)
    sim-e (ZExt w a)    h l A = sim-e a h l A
    sim-e (SExt w a)    h l A = sext-c w a (L a) (wd-loads a) (sim-e a h l A)
    sim-e (Trunc w a)   h l A = trunc-c w a (L a) (wd-loads a) (sim-e a h l A)
    sim-e (Sel c a b)   h l A =
      sel-c c (L c) a (L a) b (L b) (sim-e c (&&-l (exprOkS sc gs c) _ h) (&&-l (readsLive sc gs ds c) _ l) (proj₁ A))
            (sim-e a (&&-l (exprOkS sc gs a) (exprOkS sc gs b) (&&-r (exprOkS sc gs c) _ h)) (&&-l (readsLive sc gs ds a) (readsLive sc gs ds b) (&&-r (readsLive sc gs ds c) _ l)) (proj₁ (proj₂ A)))
            (sim-e b (&&-r (exprOkS sc gs a) (exprOkS sc gs b) (&&-r (exprOkS sc gs c) _ h)) (&&-r (readsLive sc gs ds a) (readsLive sc gs ds b) (&&-r (readsLive sc gs ds c) _ l)) (proj₂ (proj₂ A)))
    sim-e (Unk w t)     h l A = refl
