-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads modules agda2hs compiles; formal/check.sh refuses
-- what --safe would.)
--
-- An instruction set whose registers are each their own: no two rows of the
-- table (Anamorph.Isa.State) share a bit, as ARM's core registers and flags
-- do not. An instruction's writes are then right if every value written is
-- the one the machine's next state has in that row, and every row not
-- written is the same in it (`settled`, `flat-does`), in whatever order
-- they are written.
open import Anamorph.Flow.Live using (LiveCfg; lcOverlaps)
open import Anamorph.Flow.Sem
open import Anamorph.Isa.Op.Memory using (Mem; writeLE)
open import Anamorph.Isa.Part using (PartWrite)
import Anamorph.Isa.State as St
open import Anamorph.Isa.Writes.Sound using (Temps)
open import Anamorph.IR.Expr
open import Data.List.Base using (List; []; _∷_; map; _++_)
open import Data.Nat.Base as ℕ using (ℕ; suc; _+_; _*_; _≤_; _<_; _^_; z≤n)

module Anamorph.Isa.Flat (cfg : LiveCfg) {cp : _} (F : Floats cp) (RF : RegFile cfg) (Wd : World)
  (PW : PartWrite cfg RF) (tmp : ℕ → W → Reg) (T : Temps cfg F RF Wd tmp)
  {S : Set} (rows : List (St.Place cfg F RF Wd PW S)) (memory : S → Mem) where

open import Data.Maybe.Base using (just)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Haskell.Prim using (Bool; True; False)
open import Haskell.Prelude using (_&&_; _==_)
import Haskell.Prelude as B
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import Anamorph.IR.Stmt using (namesE)
open import Anamorph.IR.Typing using (bits; tReg)
open import Anamorph.Isa.State cfg F RF Wd PW
open import Anamorph.Isa.Writes using (Write; ToReg; ToMem; together)
open import Anamorph.Isa.Writes.Sound cfg F RF Wd hiding (Temps)
open import Anamorph.Prim.Names.Laws
import Anamorph.Isa.Build.Has as H

open RegFile RF
open Run cfg F RF Wd

nameP : Place S → Name
nameP p = regName (place p)

-- ---------------------------------------------------------------------------
-- The rows' names are all different: a computation

apartFrom : Name → List (Place S) → Bool
apartFrom n []       = True
apartFrom n (q ∷ qs) = B.not (n == nameP q) && (B.not (nameP q == n) && apartFrom n qs)

distinct : List (Place S) → Bool
distinct []       = True
distinct (p ∷ ps) = apartFrom (nameP p) ps && distinct ps

private
  and-l : ∀ {a b} → (a && b) ≡ True → a ≡ True
  and-l {True} h = refl

  and-r : ∀ {a b} → (a && b) ≡ True → b ≡ True
  and-r {True} h = h

  isF : ∀ {b} → B.not b ≡ True → b ≡ False
  isF {False} h = refl

  alone : ∀ n m → (n == m) ≡ False → n ∉N (m ∷ [])
  alone n m h = trans (cong (B._|| False) h) refl

  apart-in : ∀ n {q} qs → apartFrom n qs ≡ True → In q qs → n ∉N (nameP q ∷ []) × nameP q ∉N (n ∷ [])
  apart-in n (q ∷ qs) h i = at i
    where
    first = and-l {B.not (n == nameP q)} {B.not (nameP q == n) && apartFrom n qs} h
    rest  = and-r {B.not (n == nameP q)} {B.not (nameP q == n) && apartFrom n qs} h
    at : ∀ {p} → In p (q ∷ qs) → n ∉N (nameP p ∷ []) × nameP p ∉N (n ∷ [])
    at here      = alone n (nameP q) (isF {n == nameP q} first) , alone (nameP q) n (isF {nameP q == n} (and-l {B.not (nameP q == n)} {apartFrom n qs} rest))
    at (there j) = apart-in n qs (and-r {B.not (nameP q == n)} {apartFrom n qs} rest) j

-- | Two rows are one, or have nothing of each other.
either : ∀ {p q} ps → distinct ps ≡ True → In p ps → In q ps → q ≡ p ⊎ nameP q ∉N (nameP p ∷ [])
either (p ∷ ps) h here      here      = inj₁ refl
either (p ∷ ps) h here      (there j) = inj₂ (proj₂ (apart-in (nameP p) ps (and-l {apartFrom (nameP p) ps} {distinct ps} h) j))
either (p ∷ ps) h (there i) here      = inj₂ (proj₁ (apart-in (nameP p) ps (and-l {apartFrom (nameP p) ps} {distinct ps} h) i))
either (p ∷ ps) h (there i) (there j) = either ps (and-r {apartFrom (nameP p) ps} {distinct ps} h) i j

-- | What the configuration has to say of the rows: each is its own, no
-- temporary is one, and the register file has it.
record Flat : Set where
  field
    differ : distinct rows ≡ True
    own    : ∀ p → In p rows → lcOverlaps cfg (nameP p) ≡ nameP p ∷ []
    fit    : ∀ p → In p rows → Fits (place p)
    clear  : ∀ p → In p rows → ∀ j w → regName (tmp j w) ∉N (nameP p ∷ [])
    named  : Named tmp T rows memory

-- ---------------------------------------------------------------------------
-- The names an expression reads

-- | Every register an expression reads is of P.
Only : (Name → Set) → Expr → Set
Only P (Const _ _)   = ⊤
Only P (RegE r)      = P (regName r)
Only P (MemE _ a)    = Only P a
Only P (Bin _ a b)   = Only P a × Only P b
Only P (Shift _ a b) = Only P a × Only P b
Only P (Rel _ a b)   = Only P a × Only P b
Only P (Logic _ a b) = Only P a × Only P b
Only P (Not a)       = Only P a
Only P (Un _ a)      = Only P a
Only P (ZExt _ a)    = Only P a
Only P (SExt _ a)    = Only P a
Only P (Trunc _ a)   = Only P a
Only P (Sel c a b)   = Only P c × Only P a × Only P b
Only P (Unk _ _)     = ⊤

only-in : ∀ {P} e → Only P e → ∀ n → n ∈N namesE e → P n
only-in {P} e₀ o₀ n = go e₀ o₀
  where
  go : ∀ e → Only P e → n ∈N namesE e → P n
  two : ∀ a b → Only P a → Only P b → n ∈N (namesE a B.++ namesE b) → P n
  two a b oa ob i = at (∈-union n (namesE a) (namesE b) i)
    where at : n ∈N namesE a ⊎ n ∈N namesE b → P n
          at (inj₁ j) = go a oa j
          at (inj₂ j) = go b ob j
  go (Const _ _)   o         ()
  go (Unk _ _)     o         ()
  go (RegE r)      o         i = at (∈-∷ n (regName r) [] i)
    where at : n ≡ regName r ⊎ n ∈N [] → P n
          at (inj₁ e) = subst P (sym e) o
          at (inj₂ ())
  go (MemE _ a)    o         i = go a o i
  go (Bin _ a b)   (oa , ob) i = two a b oa ob i
  go (Shift _ a b) (oa , ob) i = two a b oa ob i
  go (Rel _ a b)   (oa , ob) i = two a b oa ob i
  go (Logic _ a b) (oa , ob) i = two a b oa ob i
  go (Not a)       o         i = go a o i
  go (Un _ a)      o         i = go a o i
  go (ZExt _ a)    o         i = go a o i
  go (SExt _ a)    o         i = go a o i
  go (Trunc _ a)   o         i = go a o i
  go (Sel c a b)   (oc , oa , ob) i = at (∈-union n (namesE c) (namesE a B.++ namesE b) i)
    where at : n ∈N namesE c ⊎ n ∈N (namesE a B.++ namesE b) → P n
          at (inj₁ j) = go c oc j
          at (inj₂ j) = two a b oa ob j

-- | A row's name.
Row : Name → Set
Row n = ∃ λ p → In p rows × n ≡ nameP p

-- ---------------------------------------------------------------------------
-- Writes of rows

-- | A row, and an expression with the value it has in the next state s′.
record Item (σ : St) (s′ : S) : Set where
  constructor item
  field
    to    : Place S
    isRow : In to rows
    from  : Expr
    has   : H.Has (mach F σ) from (regW (place to)) (gets to s′)
    reads : Only Row from
open Item

writeI : ∀ {σ s′} → Item σ s′ → Write
writeI i = ToReg (place (to i)) (from i)

-- | A store: of n cells' width, at an address that does not run over, both
-- with their values.
record Put (σ : St) : Set where
  constructor putting
  field
    {atE ofE}   : Expr
    {atW width} : W
    {atV ofV}   : ℕ
    count       : ℕ
    hasAt       : H.Has (mach F σ) atE atW atV
    hasOf       : H.Has (mach F σ) ofE width ofV
    onlyAt      : Only Row atE
    onlyOf      : Only Row ofE
    wide        : bits width ≡ suc count * suc cp
    room        : atV + suc count ≤ 2 ^ 64
open Put

writeP : ∀ {σ} → Put σ → Write
writeP p = ToMem (atE p) (ofE p)

-- | Memory after them.
putAll : ∀ {σ} → List (Put σ) → Mem → Mem
putAll []       m = m
putAll (p ∷ ps) m = putAll ps (writeLE (suc cp) (suc (count p)) (atV p) (ofV p) m)

private
  valP : ∀ {σ} → Put σ → Val tmp T
  valP p = VMem (width p) (atV p) (ofV p)

  valI : ∀ {σ s′} → Item σ s′ → Val tmp T
  valI {s′ = s′} i = VReg (place (to i)) (gets (to i) s′)

module _ (fl : Flat) where
  open Flat fl

  private
    apart-ov : ∀ n p → In p rows → n ∉N (nameP p ∷ []) → n ∉N lcOverlaps cfg (nameP p)
    apart-ov n p i h = subst (n ∉N_) (sym (own p i)) h

    givesAll : ∀ {σ s′} (is : List (Item σ s′)) → GivesAll tmp T σ (map writeI is) (map valI is)
    givesAll []       = []
    givesAll (i ∷ is) = gReg (fit (to i) (isRow i)) (λ j w → apart-ov (regName (tmp j w)) (to i) (isRow i) (clear (to i) (isRow i) j w)) (H.typed (has i)) (H.value (has i)) ∷ givesAll is

    oldRow : ∀ {n} → Row n → Old tmp T 0 n
    oldRow (p , i , refl) = named p i

    oldAll : ∀ {σ s′} (is : List (Item σ s′)) → OldWs tmp T 0 (map writeI is)
    oldAll []       = []
    oldAll (i ∷ is) = oReg (oldE (λ n m → oldRow (only-in (from i) (reads i) n m))) ∷ oldAll is

    -- a row that is as in the next state stays so, and one written becomes so
    stays : ∀ {σ s′} (is : List (Item σ s′)) q → In q rows → Ends tmp T (place q) (gets q s′) (map valI is) (gets q s′)
    stays []       q j = []
    stays {σ} {s′} (i ∷ is) q j = at (either rows differ (isRow i) j)
      where at : q ≡ to i ⊎ nameP q ∉N (nameP (to i) ∷ []) → Ends tmp T (place q) (gets q s′) (valI i ∷ map valI is) (gets q s′)
            at (inj₁ refl) = same (fit q j) (H.below (mach F σ) (has i)) (stays is q j)
            at (inj₂ n)    = other (apart-ov (nameP q) (to i) (isRow i) n) (stays is q j)

    becomes : ∀ {σ s′} (is : List (Item σ s′)) q {x} → In q (map to is) → Ends tmp T (place q) x (map valI is) (gets q s′)
    becomes {σ} (i ∷ is) q here      = same (fit q (isRow i)) (H.below (mach F σ) (has i)) (stays is q (isRow i))
    becomes {σ} {s′} (i ∷ is) q {x} (there m) = at (either rows differ (isRow i) (row is m))
      where row : ∀ js → In q (map to js) → In q rows
            row (j ∷ js) here      = isRow j
            row (j ∷ js) (there k) = row js k
            at : q ≡ to i ⊎ nameP q ∉N (nameP (to i) ∷ []) → Ends tmp T (place q) x (valI i ∷ map valI is) (gets q s′)
            at (inj₁ refl) = same (fit q (isRow i)) (H.below (mach F σ) (has i)) (stays is q (isRow i))
            at (inj₂ n)    = other (apart-ov (nameP q) (to i) (isRow i) n) (becomes is q m)

    noCells : ∀ {σ s′ m m′} (is : List (Item σ s′)) → (∀ a → m a ≡ m′ a) → Cells tmp T m (map valI is) m′
    noCells []       h = [] h
    noCells (i ∷ is) h = reg (noCells is h)

  -- | The writes' statements run, to a state that agrees with s′: where
  -- every row is written or the same in s′, and memory is the same.
  flat-ok : ∀ {σ s s′} → Agree tmp T rows memory σ s → (is : List (Item σ s′))
          → (∀ q → In q rows → gets q s ≡ gets q s′ ⊎ In q (map to is))
          → (∀ a → memory s a ≡ memory s′ a)
          → ∃ λ τ → Exec σ (together (lcOverlaps cfg) tmp (map writeI is)) τ [] × Agree tmp T rows memory τ s′
  flat-ok {σ} {s} {s′} ag is all-rows mm = instr-ok tmp T rows memory named ag (oldAll is) (does (map valI is) (givesAll is) ends (noCells is mm))
    where
    ends : ∀ q → In q rows → Ends tmp T (place q) (gets q s) (map valI is) (gets q s′)
    ends q j = at (all-rows q j)
      where at : gets q s ≡ gets q s′ ⊎ In q (map to is) → Ends tmp T (place q) (gets q s) (map valI is) (gets q s′)
            at (inj₁ e) = subst (λ x → Ends tmp T (place q) x (map valI is) (gets q s′)) (sym e) (stays is q j)
            at (inj₂ m) = becomes is q m

  private
    Goes : St → S → List Write → S → Set
    Goes σ s ws s′ = ∃ λ τ → Exec σ (together (lcOverlaps cfg) tmp ws) τ [] × Agree tmp T rows memory τ s′

  -- | The same with stores before them, one after another, all of values
  -- of the state before.
  flat-stores-ok : ∀ {σ s s′} → Agree tmp T rows memory σ s → (ps : List (Put σ)) (is : List (Item σ s′))
                 → (∀ q → In q rows → gets q s ≡ gets q s′ ⊎ In q (map to is))
                 → (∀ c → putAll ps (memory s) c ≡ memory s′ c) → Goes σ s (map writeP ps ++ map writeI is) s′
  flat-stores-ok {σ} {s} {s′} ag ps is all-rows mm =
    instr-ok tmp T rows memory named ag (olds ps) (does (map valP ps ++ map valI is) (gives ps) (λ q j → over ps (ends q j)) (cells ps mm))
    where
    oldOf : ∀ b → Only Row b → OldE tmp T 0 b
    oldOf b o = oldE (λ m i → oldRow (only-in b o m i))
    olds : ∀ ps → OldWs tmp T 0 (map writeP ps ++ map writeI is)
    olds []       = oldAll is
    olds (p ∷ ps) = oMem (oldOf (atE p) (onlyAt p)) (oldOf (ofE p) (onlyOf p)) ∷ olds ps
    gives : ∀ ps → GivesAll tmp T σ (map writeP ps ++ map writeI is) (map valP ps ++ map valI is)
    gives []       = givesAll is
    gives (p ∷ ps) = gMem (H.typed (hasAt p)) (H.typed (hasOf p)) (H.value (hasAt p)) (H.value (hasOf p)) ∷ gives ps
    ends : ∀ q → In q rows → Ends tmp T (place q) (gets q s) (map valI is) (gets q s′)
    ends q j = at (all-rows q j)
      where at : gets q s ≡ gets q s′ ⊎ In q (map to is) → Ends tmp T (place q) (gets q s) (map valI is) (gets q s′)
            at (inj₁ r) = subst (λ y → Ends tmp T (place q) y (map valI is) (gets q s′)) (sym r) (stays is q j)
            at (inj₂ m) = becomes is q m
    over : ∀ {q x y} (ps : List (Put σ)) → Ends tmp T q x (map valI is) y → Ends tmp T q x (map valP ps ++ map valI is) y
    over []       e = e
    over (p ∷ ps) e = cell (over ps e)
    cells : ∀ ps {m} → (∀ c → putAll ps m c ≡ memory s′ c) → Cells tmp T m (map valP ps ++ map valI is) (memory s′)
    cells []       h = noCells is h
    cells (p ∷ ps) h = mem (count p) (wide p) (room p) (cells ps h)

  -- | A row reads its value.
  row-has : ∀ {σ s} → Agree tmp T rows memory σ s → ∀ p → In p rows → H.Has (mach F σ) (RegE (place p)) (regW (place p)) (gets p s)
  row-has ag p i = H.has tReg (cong just (Agree.reads ag p i))
