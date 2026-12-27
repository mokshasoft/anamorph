-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Sep, which agda2hs compiles.)
--
-- What separating keeps (plan 0.16, section 3): a state of the machine,
-- whose views overlap, and a state of the variables, where each name is its
-- own, agree as the holders say. A part held by itself is its own
-- variable's bits; held by the whole, the whole's bits at its place; held by
-- both, both. The whole's bits no part names are the machine's. Every other
-- name is the same, and so is memory.
module Anamorph.Flow.Sep.Rel where

open import Haskell.Prelude using (Bool; True; False; _&&_; not; _==_; String; ⊥; elem)
import           Haskell.Prim.Maybe as HM
import           Haskell.Prim.Tuple as HT
open import Haskell.Prim using (if_then_else_)
open import Haskell.Prim.List using () renaming (_++_ to _++ʰ_)
open import Haskell.Prim.Foldable using (concatMap)
open import Haskell.Prim.List using (zip)

open import Data.Bool.Base using (true; false; _∧_)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _∸_; _<_; _≤_; _<ᵇ_; _^_)
open import Data.Nat.Properties as NP using (_≤?_; _<?_; ≰⇒>; ≮⇒≥; m+[n∸m]≡n; <⇒<ᵇ; m+n∸m≡n; +-monoʳ-<; <-≤-trans; ≤-trans)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; Σ; ∃-syntax)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′) renaming (map to map⊎)
import           Data.Product.Base
open import Anamorph.Flow.Live.Parts using (scan-nat; in-zip)
open import Anamorph.Prim.Names.Laws using (eqS; eqS-refl)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; cong₂; trans; subst)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt using (Conv; Std; Own)
open import Anamorph.IR.Typing using (bits)
open import Anamorph.Flow.Sep
open import Anamorph.Flow.Live using (LiveCfg; lcSigs)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Eval using (SameMem)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)
open import Anamorph.Word using (mod2; modulus)
open import Anamorph.Word.Bits using (bitAt; bit-ext)
open import Anamorph.Word.BitLaws using (bitAt-below)
open import Anamorph.Word.Laws using (mod2-<)
open import Anamorph.Word.Slice using (slice; slice-bit; T-≡; ≡-T)
open import Data.Bool.Properties using (∧-identityʳ)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Anamorph.IR.Simplify.Value.Laws using (FloatLaws)
open import Anamorph.IR.EvalI.Closed using (FloatsAgree)

-- A view among the views.
data _∈V_ (v : View) : List View → Set where
  vhere  : ∀ {vs} → v ∈V (v ∷ vs)
  vthere : ∀ {u vs} → v ∈V vs → v ∈V (u ∷ vs)

-- A view's whole, its name and its width.
wn : View → String
wn v = regName (vWhole v)

WW : View → ℕ
WW v = bits (regW (vWhole v))

-- A bit no part of these names.
Outside : List (ℤ HT.× Reg) → ℕ → Set
Outside ps i = ∀ {o p} → In (+ o HT., p) ps → i < o ⊎ o + bits (regW p) ≤ i

-- A bit is in one of the parts, or outside them all.
data PartOr (ps : List (ℤ HT.× Reg)) (i : ℕ) : Set where
  inPart  : ∀ {o p} → In (+ o HT., p) ps → o ≤ i → i < o + bits (regW p) → PartOr ps i
  outside : Outside ps i → PartOr ps i

out-cons : ∀ {x ps i} → Outside ps i → (∀ {o p} → x ≡ (+ o HT., p) → i < o ⊎ o + bits (regW p) ≤ i) → Outside (x ∷ ps) i
out-cons f hx in-here      = hx refl
out-cons f hx (in-there t) = f t

or-there : ∀ {x ps i} → PartOr ps i → (∀ {o p} → x ≡ (+ o HT., p) → i < o ⊎ o + bits (regW p) ≤ i) → PartOr (x ∷ ps) i
or-there (inPart t a b) hx = inPart (in-there t) a b
or-there (outside f)    hx = outside (out-cons f hx)

lt-of : ∀ {o o′ i : ℕ} {p p′ : Reg} → (+ o HT., p) ≡ (+ o′ HT., p′) → i < o → i < o′
lt-of refl lt = lt

le-of : ∀ {o o′ i : ℕ} {p p′ : Reg} → (+ o HT., p) ≡ (+ o′ HT., p′) → o + bits (regW p) ≤ i → o′ + bits (regW p′) ≤ i
le-of refl le = le

mutual
  partOr : ∀ ps i → PartOr ps i
  partOr []                       i = outside (λ ())
  partOr ((-[1+ n ] HT., p) ∷ ps) i = or-there (partOr ps i) (λ ())
  partOr ((+ o HT., p) ∷ ps)      i = pick o p ps i (o ≤? i) (i <? o + bits (regW p))

  pick : ∀ o p ps i → Dec (o ≤ i) → Dec (i < o + bits (regW p)) → PartOr ((+ o HT., p) ∷ ps) i
  pick o p ps i (yes a) (yes b) = inPart in-here a b
  pick o p ps i (no a)  _       = or-there (partOr ps i) (λ e → inj₁ (lt-of e (≰⇒> a)))
  pick o p ps i (yes a) (no b)  = or-there (partOr ps i) (λ e → inj₂ (le-of e (≮⇒≥ b)))

-- ---------------------------------------------------------------------------
-- The views, and looking them up

∈V-++ : ∀ {v} (xs ys : List View) → v ∈V (xs ++ʰ ys) → v ∈V xs ⊎ v ∈V ys
∈V-++ []       ys t          = inj₂ t
∈V-++ (x ∷ xs) ys vhere      = inj₁ vhere
∈V-++ (x ∷ xs) ys (vthere t) = map⊎ vthere (λ u → u) (∈V-++ xs ys t)

∈V-concat : ∀ {v} (f : String → List View) (ns : List String) → v ∈V concatMap f ns → ∃[ n ] (v ∈V f n)
∈V-concat f []       ()
∈V-concat f (n ∷ ns) t = [ (λ u → n , u) , ∈V-concat f ns ]′ (∈V-++ (f n) (concatMap f ns) t)

-- A view is a whole and its parts, at the offsets their widths add up to.
record Shape (v : View) : Set where
  constructor shape
  field
    sh-w  : Reg
    sh-ps : List Reg
    sh-eq : vParts v ≡ zip (offsetsOf sh-ps) sh-ps

viewOf-shape : ∀ {v} m₁ m₂ → v ∈V viewOf m₁ m₂ → Shape v
viewOf-shape (HM.Just w) (HM.Just ps) vhere      = shape w ps refl
viewOf-shape (HM.Just w) (HM.Just ps) (vthere ())
viewOf-shape (HM.Just w) HM.Nothing   ()
viewOf-shape HM.Nothing  (HM.Just ps) ()
viewOf-shape HM.Nothing  HM.Nothing   ()

shapeOf : ∀ sc {v} → v ∈V viewsOf sc → Shape v
shapeOf sc t = viewOf-shape _ _ (proj₂ (∈V-concat _ (scRows sc) t))

-- The offsets are naturals.
off-nat : ∀ sc {v x p} → v ∈V viewsOf sc → In (x HT., p) (vParts v) → ∃[ o ] (x ≡ + o)
off-nat sc {v} {x} {p} t i =
  scan-nat (+ 0) 0 (Shape.sh-ps (shapeOf sc t)) x refl
    (in-zip x p _ (Shape.sh-ps (shapeOf sc t)) (subst (In (x HT., p)) (Shape.sh-eq (shapeOf sc t)) i))

-- What a lookup finds.
hjust-inj : ∀ {A : Set} {x y : A} → HM.Just x ≡ HM.Just y → x ≡ y
hjust-inj refl = refl

off-by : ∀ (x : ℤ HT.× Reg) os n {op} (b : Bool) → (regName (HT.snd x) == n) ≡ b
       → (if b then HM.Just x else lookupOffIn os n) ≡ HM.Just op → (∀ {q} → lookupOffIn os n ≡ HM.Just q → In q os × regName (HT.snd q) ≡ n)
       → In op (x ∷ os) × regName (HT.snd op) ≡ n
off-by x os n True  e h ih = subst (λ z → In z (x ∷ os) × regName (HT.snd z) ≡ n) (hjust-inj h) (in-here , eqS _ _ e)
off-by x os n False e h ih = Data.Product.Base.map in-there (λ u → u) (ih h)

lookupOffIn-in : ∀ os n {op} → lookupOffIn os n ≡ HM.Just op → In op os × regName (HT.snd op) ≡ n
lookupOffIn-in []       n ()
lookupOffIn-in (x ∷ os) n h = off-by x os n (regName (HT.snd x) == n) refl h (lookupOffIn-in os n)

part-by : ∀ v vs n m → lookupOffIn (vParts v) n ≡ m → ∀ {u op} → partIn v m vs n ≡ HM.Just (u HT., op)
        → (∀ {u′ op′} → lookupPart vs n ≡ HM.Just (u′ HT., op′) → u′ ∈V vs × In op′ (vParts u′) × regName (HT.snd op′) ≡ n)
        → u ∈V (v ∷ vs) × In op (vParts u) × regName (HT.snd op) ≡ n
part-by v vs n (HM.Just q) e refl ih = vhere , lookupOffIn-in (vParts v) n e
part-by v vs n HM.Nothing  e h    ih = Data.Product.Base.map vthere (λ u → u) (ih h)

lookupPart-in : ∀ vs n {u op} → lookupPart vs n ≡ HM.Just (u HT., op) → u ∈V vs × In op (vParts u) × regName (HT.snd op) ≡ n
lookupPart-in []       n ()
lookupPart-in (v ∷ vs) n h = part-by v vs n (lookupOffIn (vParts v) n) refl h (lookupPart-in vs n)

whole-by : ∀ v vs n {u} (b : Bool) → (regName (vWhole v) == n) ≡ b
         → (if b then HM.Just v else lookupWhole vs n) ≡ HM.Just u → (∀ {u′} → lookupWhole vs n ≡ HM.Just u′ → u′ ∈V vs × wn u′ ≡ n)
         → u ∈V (v ∷ vs) × wn u ≡ n
whole-by v vs n True  e h ih = subst (λ z → z ∈V (v ∷ vs) × wn z ≡ n) (hjust-inj h) (vhere , eqS _ _ e)
whole-by v vs n False e h ih = Data.Product.Base.map vthere (λ u → u) (ih h)

lookupWhole-in : ∀ vs n {u} → lookupWhole vs n ≡ HM.Just u → u ∈V vs × wn u ≡ n
lookupWhole-in []       n ()
lookupWhole-in (v ∷ vs) n h = whole-by v vs n (regName (vWhole v) == n) refl h (lookupWhole-in vs n)

-- ---------------------------------------------------------------------------
-- The two machines

-- What a call is given: memory, and for a call to the function's own
-- convention (which may read any register) every register's value.
NonView : SepCfg → String → Set
NonView sc n = lookupWhole (viewsOf sc) n ≡ HM.Nothing × lookupPart (viewsOf sc) n ≡ HM.Nothing

record Full (sc : SepCfg) (σ τ : St) : Set where
  field
    f-oth   : ∀ n → NonView sc n → regs σ n ≡ regs τ n
    f-part  : ∀ {u o p} → u ∈V viewsOf sc → In (+ o HT., p) (vParts u) → mod2 (bits (regW p)) (regs σ (regName p)) ≡ mod2 (bits (regW p)) (regs τ (regName p))
    f-whole : ∀ {u} → u ∈V viewsOf sc → mod2 (WW u) (regs σ (wn u)) ≡ mod2 (WW u) (regs τ (wn u))

isOwnC : Conv → Bool
isOwnC (Own _) = True
isOwnC (Std _) = False

Sees : SepCfg → List String → Conv → St → St → Set
Sees sc ns c σ τ = SameMem σ τ × ((∀ n → In n ns → regs σ n ≡ regs τ n) × (isOwnC c ≡ True → Full sc σ τ))

-- What a call may change: what its convention clobbers.
K : SepCfg → Conv → String → Bool
K sc c n = elem n (scClobbers sc c)

-- What a call gives in the two worlds, alike: memory, and what it clobbers.
record SepGives (sc : SepCfg) (c : Conv) (σ′ τ′ : St) : Set where
  constructor sep-gives
  field
    sp-mem   : SameMem σ′ τ′
    sp-give  : ∀ n → NonView sc n → K sc c n ≡ True → regs σ′ n ≡ regs τ′ n
    sp-part  : ∀ {u o p} → u ∈V viewsOf sc → In (+ o HT., p) (vParts u) → K sc c (regName p) ≡ True
             → mod2 (bits (regW p)) (regs σ′ (regName p)) ≡ mod2 (bits (regW p)) (regs τ′ (regName p))
    sp-whole : ∀ {u} → u ∈V viewsOf sc → K sc c (wn u) ≡ True → mod2 (WW u) (regs σ′ (wn u)) ≡ mod2 (WW u) (regs τ′ (wn u))
open SepGives public

-- The machine, whose views overlap, and the variables, each name its own,
-- for one register model's views: the register files' laws.
record SepModel (sc : SepCfg) {cp : ℕ} (F : Floats cp) (cfgO cfgF : LiveCfg) (RFo : RegFile cfgO) (RFf : RegFile cfgF) : Set₁ where
  field
    sfl : ∀ σ → FloatLaws (mach F σ)
    sfa : ∀ σ → FloatsAgree (mach F σ) (scMachine sc)
    -- a part of a view reads as the whole's bits at its place (the register
    -- file's part-read, and low-read for a part that does not make it up)
    view-read : ∀ {v o p} ρ → v ∈V viewsOf sc → In (+ o HT., p) (vParts v) → RegFile.Ok RFo ρ
              → mod2 (bits (regW p)) (ρ (regName p)) ≡ slice o (bits (regW p)) (mod2 (WW v) (ρ (wn v)))
    -- the parts lie within the whole
    fits : ∀ {v o p} → v ∈V viewsOf sc → In (+ o HT., p) (vParts v) → o + bits (regW p) ≤ WW v
    -- the variables a view gives fit (the function's widths), and a
    -- register that fits the machine's file fits the variables'
    f-fit-w : ∀ {v} → v ∈V viewsOf sc → RegFile.Fits RFf (vWhole v)
    f-fit-p : ∀ {v o p} → v ∈V viewsOf sc → In (+ o HT., p) (vParts v) → RegFile.Fits RFf p
    f-fit   : ∀ r → RegFile.Fits RFo r → RegFile.Fits RFf r
    -- the variables: a write changes its own name alone
    f-frame : ∀ r x ρ n → ¬ (n ≡ regName r) → RegFile.write RFf r x ρ n ≡ ρ n
    -- the machine: a whole's write changes it and its parts alone
    o-wframe : ∀ {u} r → u ∈V viewsOf sc → regName r ≡ wn u → ∀ x ρ n → ¬ (n ≡ wn u) → (∀ {o p} → In (+ o HT., p) (vParts u) → ¬ (n ≡ regName p))
             → RegFile.write RFo r x ρ n ≡ ρ n
    -- a part's, it and its whole alone
    o-pframe : ∀ {u o p} r → u ∈V viewsOf sc → In (+ o HT., p) (vParts u) → regName r ≡ regName p → ∀ x ρ n → ¬ (n ≡ regName p) → ¬ (n ≡ wn u)
             → RegFile.write RFo r x ρ n ≡ ρ n
    -- a register no view names, itself alone, and as the variables do
    o-oframe : ∀ r → lookupWhole (viewsOf sc) (regName r) ≡ HM.Nothing → lookupPart (viewsOf sc) (regName r) ≡ HM.Nothing
             → ∀ x ρ n → ¬ (n ≡ regName r) → RegFile.write RFo r x ρ n ≡ ρ n
    own-write : ∀ r → lookupWhole (viewsOf sc) (regName r) ≡ HM.Nothing → lookupPart (viewsOf sc) (regName r) ≡ HM.Nothing
              → ∀ x ρ → RegFile.write RFo r x ρ (regName r) ≡ RegFile.write RFf r x ρ (regName r)
    -- writing a part keeps the whole's other bits
    part-set : ∀ {u o p} r → u ∈V viewsOf sc → In (+ o HT., p) (vParts u) → regName r ≡ regName p → ∀ x ρ → RegFile.Ok RFo ρ
             → ∀ i → i < o ⊎ o + bits (regW p) ≤ i
             → bitAt (mod2 (WW u) (RegFile.write RFo r x ρ (wn u))) i ≡ bitAt (mod2 (WW u) (ρ (wn u))) i
    -- the names: a whole is of one view, a part in one place, and no part a whole
    whole-uniq : ∀ {u u′} → u ∈V viewsOf sc → u′ ∈V viewsOf sc → wn u ≡ wn u′ → u ≡ u′
    part-uniq  : ∀ {u u′ o o′ p p′} → u ∈V viewsOf sc → u′ ∈V viewsOf sc → In (+ o HT., p) (vParts u) → In (+ o′ HT., p′) (vParts u′)
               → regName p ≡ regName p′ → u ≡ u′ × o ≡ o′ × p ≡ p′
    part-whole : ∀ {u u′ o p} → u ∈V viewsOf sc → u′ ∈V viewsOf sc → In (+ o HT., p) (vParts u) → ¬ (regName p ≡ wn u′)

-- The laws, and the calls of one world in each.
record SepWorld (sc : SepCfg) {cp : ℕ} (F : Floats cp) : Set₁ where
  field
    cfgO cfgF : LiveCfg
    RFo : RegFile cfgO
    RFf : RegFile cfgF
    model : SepModel sc F cfgO cfgF RFo RFf
  open SepModel model public
  field
    Wo Wf : World
    -- calls (the world): a call keeps the register files' laws; changes
    -- only what its convention clobbers; and what it gives, memory and
    -- the registers it clobbers, the two worlds give alike when they see
    -- alike (a call done in the machine's world is done in the variables'),
    -- and a cut inside it alike
    c-okO  : ∀ {tv gs avs c σ σ′ e} → done Wo tv gs avs c σ σ′ e → RegFile.Ok RFo (regs σ) → RegFile.Ok RFo (regs σ′)
    c-okF  : ∀ {tv gs avs c τ τ′ e} → done Wf tv gs avs c τ τ′ e → RegFile.Ok RFf (regs τ) → RegFile.Ok RFf (regs τ′)
    -- the names every call reads as they are (the stack pointer and sp0:
    -- where the callee's frame starts), no view's
    callNames : List String
    call-nv   : ∀ n → In n callNames → NonView sc n
    c-step : ∀ {tv gs avs c σ τ σ′ e} → Sees sc callNames c σ τ → RegFile.Ok RFf (regs τ) → done Wo tv gs avs c σ σ′ e
           → Σ St (λ τ′ → done Wf tv gs avs c τ τ′ e × SepGives sc c σ′ τ′)
    c-cut  : ∀ {tv gs avs c σ τ e} → Sees sc callNames c σ τ → RegFile.Ok RFf (regs τ) → cut Wo tv gs avs c σ e → cut Wf tv gs avs c τ e
    -- both models' signatures are the configuration's (what a call gives)
    sigsO  : lcSigs cfgO ≡ scSigs sc
    sigsF  : lcSigs cfgF ≡ scSigs sc
    c-keepF : ∀ {tv gs avs c τ τ′ e} → done Wf tv gs avs c τ τ′ e → ∀ n → K sc c n ≡ False → regs τ′ n ≡ regs τ n
    c-keepO : ∀ {tv gs avs c σ σ′ e} → done Wo tv gs avs c σ σ′ e → ∀ n → NonView sc n → K sc c n ≡ False → regs σ′ n ≡ regs σ n
    c-keepO-part : ∀ {tv gs avs c σ σ′ e} → done Wo tv gs avs c σ σ′ e → ∀ {u o p} → u ∈V viewsOf sc → In (+ o HT., p) (vParts u)
                 → K sc c (wn u) ≡ False → K sc c (regName p) ≡ False
                 → mod2 (bits (regW p)) (regs σ′ (regName p)) ≡ mod2 (bits (regW p)) (regs σ (regName p))
    c-keepO-bits : ∀ {tv gs avs c σ σ′ e} → done Wo tv gs avs c σ σ′ e → ∀ {u} → u ∈V viewsOf sc → K sc c (wn u) ≡ False → ∀ i
                 → (∀ {o p} → In (+ o HT., p) (vParts u) → K sc c (regName p) ≡ True → i < o ⊎ o + bits (regW p) ≤ i)
                 → bitAt (mod2 (WW u) (regs σ′ (wn u))) i ≡ bitAt (mod2 (WW u) (regs σ (wn u))) i

-- A bit below k at o is the slice's.
at-slice : ∀ o k X j → j < k → bitAt (slice o k X) j ≡ bitAt X (o + j)
at-slice o k X j lt = trans (slice-bit o k X j) (trans (cong (bitAt X (o + j) ∧_) (T-≡ (<⇒<ᵇ lt))) (∧-identityʳ _))

jlt : ∀ {o i k} → o ≤ i → i < o + k → i ∸ o < k
jlt {o} {i} {k} a b = subst (i ∸ o <_) (m+n∸m≡n o k) (NP.∸-monoˡ-< b a)

nlt-F : ∀ i W (b : Bool) → (i <ᵇ W) ≡ b → ¬ (i < W) → (i <ᵇ W) ≡ false
nlt-F i W false e n = e
nlt-F i W true  e n = ⊥-elim (n (NP.<ᵇ⇒< i W (≡-T e)))

module Rels (sc : SepCfg) {cp : ℕ} (F : Floats cp) {cfgO cfgF : LiveCfg} {RFo : RegFile cfgO} {RFf : RegFile cfgF} (M : SepModel sc F cfgO cfgF RFo RFf) where
  open SepModel M

  VS : List View
  VS = viewsOf sc

  OkO : (String → ℤ) → Set
  OkO = RegFile.Ok RFo

  OkF : (String → ℤ) → Set
  OkF = RegFile.Ok RFf

  record SRel (h : Held) (σ τ : St) : Set where
    field
      r-mem   : SameMem σ τ
      r-oth   : ∀ n → lookupWhole VS n ≡ HM.Nothing → lookupPart VS n ≡ HM.Nothing → regs σ n ≡ regs τ n
      r-part  : ∀ {v o p} → v ∈V VS → In (+ o HT., p) (vParts v) → isWhole (heldAt h (regName p)) ≡ False
              → mod2 (bits (regW p)) (regs τ (regName p)) ≡ mod2 (bits (regW p)) (regs σ (regName p))
      r-whole : ∀ {v o p} → v ∈V VS → In (+ o HT., p) (vParts v) → isPart (heldAt h (regName p)) ≡ False
              → slice o (bits (regW p)) (mod2 (WW v) (regs τ (wn v))) ≡ mod2 (bits (regW p)) (regs σ (regName p))
      r-rest  : ∀ {v} → v ∈V VS → ∀ i → i < WW v → Outside (vParts v) i
              → bitAt (mod2 (WW v) (regs τ (wn v))) i ≡ bitAt (mod2 (WW v) (regs σ (wn v))) i
      r-okO   : OkO (regs σ)
      r-okF   : OkF (regs τ)
  open SRel public

  -- No part of the view newer than the whole.
  NoPart : Held → View → Set
  NoPart h v = ∀ {o p} → In (+ o HT., p) (vParts v) → isPart (heldAt h (regName p)) ≡ False

  module _ {h : Held} {σ τ : St} (R : SRel h σ τ) where

    bit-part : ∀ {v o p} i → v ∈V VS → In (+ o HT., p) (vParts v) → isPart (heldAt h (regName p)) ≡ False
             → o ≤ i → i < o + bits (regW p)
             → bitAt (mod2 (WW v) (regs τ (wn v))) i ≡ bitAt (mod2 (WW v) (regs σ (wn v))) i
    bit-part {v} {o} {p} i iv t np a b =
      subst (λ z → bitAt (mod2 (WW v) (regs τ (wn v))) z ≡ bitAt (mod2 (WW v) (regs σ (wn v))) z) (m+[n∸m]≡n a)
        (trans (sym (at-slice o (bits (regW p)) _ (i ∸ o) (jlt a b)))
          (trans (cong (λ z → bitAt z (i ∸ o)) (trans (r-whole R iv t np) (view-read (regs σ) iv t (r-okO R))))
                 (at-slice o (bits (regW p)) _ (i ∸ o) (jlt a b))))

    bit-at : ∀ v → v ∈V VS → NoPart h v → ∀ i → Dec (i < WW v) → PartOr (vParts v) i
           → bitAt (mod2 (WW v) (regs τ (wn v))) i ≡ bitAt (mod2 (WW v) (regs σ (wn v))) i
    bit-at v iv np i (no ge)  _              =
      trans (bitAt-below (WW v) _ i (mod2-< (WW v) (regs τ (wn v))) (nlt-F i (WW v) _ refl ge))
            (sym (bitAt-below (WW v) _ i (mod2-< (WW v) (regs σ (wn v))) (nlt-F i (WW v) _ refl ge)))
    bit-at v iv np i (yes lt) (inPart t a b) = bit-part i iv t (np t) a b
    bit-at v iv np i (yes lt) (outside f)    = r-rest R iv i lt f

    -- A whole with no newer part reads the same.
    whole-eq : ∀ {v} → v ∈V VS → NoPart h v → mod2 (WW v) (regs τ (wn v)) ≡ mod2 (WW v) (regs σ (wn v))
    whole-eq {v} iv np = bit-ext _ _ (λ i → bit-at v iv np i (i <? WW v) (partOr (vParts v) i))

-- ---------------------------------------------------------------------------
-- What a lookup does not miss

nothing-just : ∀ {A : Set} {x : A} → HM.Just x ≡ HM.Nothing → ⊥
nothing-just ()

whole-some-by : ∀ v vs n (b : Bool) → (regName (vWhole v) == n) ≡ b → (b ≡ True ⊎ (lookupWhole vs n ≡ HM.Nothing → ⊥))
              → (if b then HM.Just v else lookupWhole vs n) ≡ HM.Nothing → ⊥
whole-some-by v vs n True  e k h = nothing-just h
whole-some-by v vs n False e (inj₁ ()) h
whole-some-by v vs n False e (inj₂ k) h = k h

lookupWhole-some : ∀ {v} vs → v ∈V vs → lookupWhole vs (wn v) ≡ HM.Nothing → ⊥
lookupWhole-some {v} (v ∷ vs) vhere h = whole-some-by v vs (wn v) (wn v == wn v) refl (inj₁ (eqS-refl (wn v))) h
lookupWhole-some {v} (u ∷ vs) (vthere t) h =
  whole-some-by u vs (wn v) (regName (vWhole u) == wn v) refl (inj₂ (lookupWhole-some vs t)) h

off-some-by : ∀ (x : ℤ HT.× Reg) os n (b : Bool) → (regName (HT.snd x) == n) ≡ b → (b ≡ True ⊎ (lookupOffIn os n ≡ HM.Nothing → ⊥))
            → (if b then HM.Just x else lookupOffIn os n) ≡ HM.Nothing → ⊥
off-some-by x os n True  e k h = nothing-just h
off-some-by x os n False e (inj₁ ()) h
off-some-by x os n False e (inj₂ k) h = k h

lookupOff-some : ∀ {op} os → In op os → lookupOffIn os (regName (HT.snd op)) ≡ HM.Nothing → ⊥
lookupOff-some {op} (op ∷ os) in-here h = off-some-by op os _ (regName (HT.snd op) == regName (HT.snd op)) refl (inj₁ (eqS-refl (regName (HT.snd op)))) h
lookupOff-some {op} (x ∷ os) (in-there t) h =
  off-some-by x os _ (regName (HT.snd x) == regName (HT.snd op)) refl (inj₂ (lookupOff-some os t)) h

partIn-some : ∀ v vs n m → lookupOffIn (vParts v) n ≡ m → (m ≡ HM.Nothing → ⊥) ⊎ (lookupPart vs n ≡ HM.Nothing → ⊥)
            → partIn v m vs n ≡ HM.Nothing → ⊥
partIn-some v vs n (HM.Just q) e k h = nothing-just h
partIn-some v vs n HM.Nothing  e (inj₁ k) h = k refl
partIn-some v vs n HM.Nothing  e (inj₂ k) h = k h

lookupPart-some : ∀ {v op} vs → v ∈V vs → In op (vParts v) → lookupPart vs (regName (HT.snd op)) ≡ HM.Nothing → ⊥
lookupPart-some {v} {op} (v ∷ vs) vhere t h =
  partIn-some v vs _ (lookupOffIn (vParts v) (regName (HT.snd op))) refl (inj₁ (λ e → lookupOff-some (vParts v) t e)) h
lookupPart-some {v} {op} (u ∷ vs) (vthere tv) t h =
  partIn-some u vs _ (lookupOffIn (vParts u) (regName (HT.snd op))) refl (inj₂ (lookupPart-some vs tv t)) h
