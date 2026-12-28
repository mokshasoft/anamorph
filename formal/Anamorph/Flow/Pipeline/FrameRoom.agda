-- Room in a target's file for each slot a call passes (plan 0.16, step
-- 3's link: Link/Top.agda's roomS), of the checks of
-- Frame/Slots/Room.agda: each function's file is the one its versions
-- give (Model's widthsOf), each slot its table names at the table's width
-- (slotsAt), no machine register a slot (machsNS).
--
-- room-tab: a slot whose table width, if any, is at least its own has
-- room in the file. A table that does not name the slot leaves the file
-- without it (its width the slot's own); one that does is the file's.

module Anamorph.Flow.Pipeline.FrameRoom where

open import Haskell.Prelude hiding (Eq; _,_; _×_; _,_,_; _×_×_; ⊥; Maybe; Just; Nothing; maybe)
open import Haskell.Prelude as HP using (Maybe; Just; Nothing)
open import Data.Nat.Base as ℕ using (ℕ; _≤_)
import Data.Nat.Properties as ℕP
import Data.Integer.Properties as ℤP
open import Data.Integer.Base using (+_; +≤+)
open import Data.Maybe.Base as DM using () renaming (just to djust; nothing to dnothing)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂; _×_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Bool.Base using (T)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst; cong)
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.EvalI using (bitsI)
open import Anamorph.IR.Typing using (bits)
open import Anamorph.IR.EvalI.Model using (bitsI-ok)
open import Anamorph.Flow.Prop.EqE using (eqI-ok′)
open import Anamorph.Prim using (eqI; leI)
open import Anamorph.Prim.Names.Maps using (In)
open import Anamorph.Flow.Live using (LiveCfg; lcRegAt; lcSplit; lcParts; lcOverlaps)
open import Anamorph.Flow.Live.Parts using (all-In)
open import Anamorph.Flow.Sem using (RegFile)
open import Anamorph.Flow.Model using (Rows; rowsOk; splitOf; partsOf; overlapsOf; widthsOne; widthIn; tableOf; entriesOf)
open import Anamorph.Flow.Model.Widths using (widthsOf; toW; module CodeFits; Entry)
open import Anamorph.Flow.Model.RegFile using (module ModelRF)
open import Anamorph.Flow.FixCall using (isSlot)
import Anamorph.Flow.Frame.Slots.Room as SR

-- (a slot and a name that is none)
tf : ∀ {b : Bool} → b ≡ True → b ≡ False → ⊥
tf refl ()

not-T : ∀ {b : Bool} → not b ≡ True → b ≡ False
not-T {False} refl = refl

-- (a slot's check: the table's width)
or-slot : ∀ (a : Bool) {b : Bool} → a ≡ True → (not a || b) ≡ True → b ≡ True
or-slot True refl h = h

maybe-eq : ∀ (m : Maybe Integer) (k : Integer) → HP.maybe False (λ x → eqI x k) m ≡ True → m ≡ Just k
maybe-eq Nothing  k ()
maybe-eq (Just x) k h = cong Just (eqI-ok′ x k h)

leI-ok : ∀ (a b : ℕ) → leI (+ a) (+ b) ≡ True → a ≤ b
leI-ok a b h = ℤP.drop‿+≤+ (ℤP.≤ᵇ⇒≤ (subst T (sym h) _))

module RoomFits (u : Integer) (dn : Bool) (cfg : LiveCfg) (rows : Rows) (machs : List Reg)
  (rok   : rowsOk (lcRegAt cfg) rows ≡ True)
  (split : ∀ n → lcSplit cfg n ≡ splitOf rows (lcRegAt cfg) n)
  (parts : ∀ n → lcParts cfg n ≡ partsOf rows n)
  (ov    : ∀ n → lcOverlaps cfg n ≡ overlapsOf rows n)
  (machs-all : ∀ n q → lcRegAt cfg n ≡ Just q → In q machs)
  (mach-named : ∀ n q → lcRegAt cfg n ≡ Just q → regName q ≡ n)
  -- each function's versions, checked
  (vsOf : ℕ → List (List Block))
  (ok : ∀ tv → widthsOne (lcRegAt cfg) machs (vsOf tv) ≡ True)
  (tabs : List (Integer HP.× List (String HP.× Integer)))
  (sl : ∀ tv → SR.slotsAt (SR.tabOf tabs (+ tv)) machs (vsOf tv) ≡ True)
  (mn : SR.machsNS machs ≡ True) where

  RF : ℕ → RegFile cfg
  RF tv = ModelRF.Proved.regFile cfg rows (widthsOf machs (vsOf tv)) rok split parts ov

  tab : ℕ → List (String HP.× Integer)
  tab tv = SR.tabOf tabs (+ tv)

  -- (no machine register a slot)
  mach-ns : ∀ n q → lcRegAt cfg n ≡ Just q → isSlot n ≡ False
  mach-ns n q e = subst (λ z → isSlot z ≡ False) (mach-named n q e)
                    (not-T (all-In (λ r → not (isSlot (regName r))) machs q mn (machs-all n q e)))

  module At (tv : ℕ) (cr : Reg) (sn : isSlot (regName cr) ≡ True)
    (big : ∀ x → SR.lookupS (regName cr) (tab tv) ≡ Just x → leI (bitsI (regW cr)) x ≡ True) where
    open ModelRF cfg rows (widthsOf machs (vsOf tv)) using (wOf; wPl)
    open CodeFits cfg rows machs (vsOf tv) machs-all mach-named (ok tv) using (entry-T)

    n : String
    n = regName cr

    -- an entry of the file's table of the slot's name: at the table's
    -- width, so at least the slot's
    rt-x : ∀ w′ (x : Reg) → In x (entriesOf machs (vsOf tv)) → regName x ≡ n → regW x ≡ w′ → bits (regW cr) ≤ bits w′
    rt-x w′ x i nx wx =
      leI-ok (bits (regW cr)) (bits w′)
        (subst (λ z → leI z (+ bits w′) ≡ True) (bitsI-ok (regW cr))
          (subst (λ z → leI (bitsI (regW cr)) z ≡ True) (bitsI-ok w′)
            (big (bitsI w′) (subst (λ m → SR.lookupS m (tab tv) ≡ Just (bitsI w′)) nx
              (subst (λ w → SR.lookupS (regName x) (tab tv) ≡ Just (bitsI w)) wx
                (maybe-eq (SR.lookupS (regName x) (tab tv)) (bitsI (regW x))
                  (or-slot (isSlot (regName x)) (subst (λ m → isSlot m ≡ True) (sym nx) sn)
                    (all-In (SR.slotOk (tab tv)) (entriesOf machs (vsOf tv)) x (sl tv) i))))))))

    rt-E : ∀ w′ → Entry (entriesOf machs (vsOf tv)) n w′ → bits (regW cr) ≤ bits w′
    rt-E w′ (x , i , nx , wx) = rt-x w′ x i nx wx

    -- the table's width of the name, if any
    rt-w : ∀ (mw : Maybe W) → widthIn (tableOf machs (vsOf tv)) n ≡ mw → bits (regW cr) ≤ wPl (toW mw) (bits (regW cr))
    rt-w Nothing   e = ℕP.≤-refl
    rt-w (Just w′) e = rt-E w′ (entry-T n w′ e)

    -- no machine register: the table's
    rt-m : ∀ (m : Maybe Reg) → lcRegAt cfg n ≡ m → bits (regW cr) ≤ wPl (wOf m (toW (widthIn (tableOf machs (vsOf tv)) n))) (bits (regW cr))
    rt-m (Just q) e = ⊥-elim (tf sn (mach-ns n q e))
    rt-m Nothing  e = rt-w (widthIn (tableOf machs (vsOf tv)) n) refl

    room : RegFile.Room (RF tv) cr
    room = rt-m (lcRegAt cfg n) refl
