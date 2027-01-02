-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Sep, which agda2hs compiles.)
--
-- Reading under the holders: where the machine and
-- the variables agree as the holders say, an expression separating
-- rewrites (a part held by the whole read as the whole's bits) has the
-- value the machine gives the original, provided every register a view
-- names is read at its width and every whole read has no newer part.
module Anamorph.Flow.Sep.Read where

open import Haskell.Prelude using (Bool; True; False; _&&_; not; _==_; String; ⊥; any)
import           Haskell.Prim.Maybe as HM
import           Haskell.Prim.Tuple as HT
open import Haskell.Data.Maybe using (fromMaybe; isJust)

open import Data.Integer.Base as ℤ using (ℤ; +_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base as ℕ using (ℕ; _+_; _≤_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃-syntax)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; cong₂; trans; subst)

open import Anamorph.IR.Expr
open import Anamorph.IR.Eval using (module Meaning)
open import Anamorph.IR.Typing using (bits; _∶_; tReg)
open import Anamorph.IR.Range using (widthOf-sound)
open import Anamorph.IR.Simplify using (simplifyT)
open import Anamorph.IR.Simplify.Typing using (simplifyT-t)
open import Anamorph.IR.Simplify.Value.Base using (run)
import           Anamorph.IR.Simplify.Value as V
open import Anamorph.IR.EvalI.Closed using (ClosedAgree; floats-closed)
open import Anamorph.Flow.Sep
open import Anamorph.Flow.Sep.Rel
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Live using (partRest)
open import Anamorph.Flow.Target using (LiveCfg)
open import Anamorph.Flow.Live.PartOf using (partRest-t; module Value)
open import Anamorph.Flow.Prop using (substWith; regsOf)
open import Anamorph.Flow.Prop.Subst using (_∈R_; here; there; val; subst-t; module Values; ∈R-++ˡ; ∈R-++ʳ)
open import Anamorph.Prim.Names.Laws using (if-T; if-F; T≢F) renaming (bool to boolV)
open import Anamorph.Word using (mod2)
open import Anamorph.Word.Slice using (slice)
open import Anamorph.Prim.Names.Maps using (In)
open import Anamorph.Flow.Fold.Steps using (orF)

-- ---------------------------------------------------------------------------
-- Holders, and what is not substituted

whole-part : ∀ x → isWhole x ≡ True → isPart x ≡ False
whole-part InPart  ()
whole-part InWhole e = refl
whole-part InBoth  ()

and-F : ∀ a b → (a && b) ≡ False → a ≡ True → b ≡ False
and-F True b e t = e

cong3 : ∀ {A B C D : Set} (f : A → B → C → D) {x x′ y y′ z z′} → x ≡ x′ → y ≡ y′ → z ≡ z′ → f x y z ≡ f x′ y′ z′
cong3 f refl refl refl = refl

subst-nothing : ∀ e → substWith (λ _ → HM.Nothing) e ≡ e
subst-nothing (Const w k)   = refl
subst-nothing (RegE r)      = refl
subst-nothing (MemE w a)    = cong (MemE w) (subst-nothing a)
subst-nothing (Bin o a b)   = cong₂ (Bin o) (subst-nothing a) (subst-nothing b)
subst-nothing (Shift o a b) = cong₂ (Shift o) (subst-nothing a) (subst-nothing b)
subst-nothing (Rel o a b)   = cong₂ (Rel o) (subst-nothing a) (subst-nothing b)
subst-nothing (Logic o a b) = cong₂ (Logic o) (subst-nothing a) (subst-nothing b)
subst-nothing (Not a)       = cong Not (subst-nothing a)
subst-nothing (Un o a)      = cong (Un o) (subst-nothing a)
subst-nothing (ZExt w a)    = cong (ZExt w) (subst-nothing a)
subst-nothing (SExt w a)    = cong (SExt w) (subst-nothing a)
subst-nothing (Trunc w a)   = cong (Trunc w) (subst-nothing a)
subst-nothing (Sel c a b)   = cong3 Sel (subst-nothing c) (subst-nothing a) (subst-nothing b)
subst-nothing (Unk w t)     = refl

rd-eq : ∀ (ρ : String → ℤ) (q r : Reg) → regName r ≡ regName q → regW r ≡ regW q
      → mod2 (bits (regW r)) (ρ (regName r)) ≡ mod2 (bits (regW q)) (ρ (regName q))
rd-eq ρ q r n w = cong₂ (λ u m → mod2 (bits u) (ρ m)) w n

-- ---------------------------------------------------------------------------
-- Reading

module Reads (sc : SepCfg) {cp : ℕ} (F : Floats cp) {cfgO cfgF : LiveCfg} {RFo : RegFile cfgO} {RFf : RegFile cfgF} (M : SepModel sc F cfgO cfgF RFo RFf) where
  open SepModel M
  open Rels sc F M

  E : St → Expr → Maybe ℕ
  E σ x = Meaning.eval (mach F σ) x

  CA : ∀ σ → ClosedAgree (mach F σ) (scMachine sc)
  CA σ = floats-closed (mach F σ) (scMachine sc) (sfa σ)

  -- A register a view names, read at its width.
  record WOK (q : Reg) : Set where
    field
      w-part  : ∀ {u op} → lookupPart VS (regName q) ≡ HM.Just (u HT., op) → regW q ≡ regW (HT.snd op)
      w-whole : ∀ {u} → lookupWhole VS (regName q) ≡ HM.Just u → regW q ≡ regW (vWhole u)
  open WOK public

  -- A whole read with no newer part.
  WholeOK : Held → Reg → Set
  WholeOK h q = ∀ {u} → lookupWhole VS (regName q) ≡ HM.Just u → NoPart h u

  -- What a register is read as: itself, or the whole's bits.
  data Fv (h : Held) (q : Reg) : Set where
    fvNo  : viewFor (scMachine sc) VS h q ≡ HM.Nothing → Fv h q
    fvYes : ∀ u o → viewFor (scMachine sc) VS h q ≡ HM.Just (narrow (scMachine sc) u o q) → Fv h q

  fv-by : ∀ h q m → lookupPart VS (regName q) ≡ m → (b : Bool) → isWhole (heldAt h (regName q)) ≡ b → Fv h q
  fv-by h q (HM.Just (u HT., (o HT., p))) e True  eb =
    fvYes u o (cong₂ (λ m b → viewBy (scMachine sc) m b q) e eb)
  fv-by h q (HM.Just (u HT., op))         e False eb = fvNo (cong₂ (λ m b → viewBy (scMachine sc) m b q) e eb)
  fv-by h q HM.Nothing                    e b     eb = fvNo (cong₂ (λ m b′ → viewBy (scMachine sc) m b′ q) e eb)

  fvOf : ∀ h q → Fv h q
  fvOf h q = fv-by h q (lookupPart VS (regName q)) refl (isWhole (heldAt h (regName q))) refl

  narrow-t : ∀ σ u o q → narrow (scMachine sc) u o q ∶ regW q
  narrow-t σ u o q = simplifyT-t (mach F σ) (scMachine sc) (CA σ) (partRest (regW q) o (RegE (vWhole u))) (partRest-t (regW q) o (RegE (vWhole u)) tReg)

  -- Each register is given something of its width.
  fv-t : ∀ σ h q → Fv h q → val (viewFor (scMachine sc) VS h) q ∶ regW q
  fv-t σ h q (fvNo e)      = subst (λ z → fromMaybe (RegE q) z ∶ regW q) (sym e) tReg
  fv-t σ h q (fvYes u o e) = subst (λ z → fromMaybe (RegE q) z ∶ regW q) (sym e) (narrow-t σ u o q)

  fv-w : ∀ σ h q → Fv h q → widthOf (val (viewFor (scMachine sc) VS h) q) ≡ regW q
  fv-w σ h q f = widthOf-sound (fv-t σ h q f)

  module _ {h : Held} {σ τ : St} (R : SRel h σ τ) where

    fv : Reg → HM.Maybe Expr
    fv = viewFor (scMachine sc) VS h

    -- A part held by the whole, read as the whole's bits.
    narrow-v : ∀ u o p q → u ∈V VS → In (+ o HT., p) (vParts u) → regName p ≡ regName q → regW q ≡ regW p
             → isPart (heldAt h (regName p)) ≡ False
             → E τ (narrow (scMachine sc) u (+ o) q) ≡ E σ (RegE q)
    narrow-v u o p q iv t nm wq np =
      trans (run (V.simplifyT-ok (mach F τ) (sfl τ) (scMachine sc) (CA τ) (partRest (regW q) (+ o) (RegE (vWhole u)))
                    (partRest-t (regW q) (+ o) (RegE (vWhole u)) tReg))
                 (Value.rest-ok cfgF F RFf τ (sfl τ) (RegE (vWhole u)) (regW q) o _ tReg refl
                    (subst (λ z → o + bits z ≤ WW u) (sym wq) (fits iv t))))
            (cong just (trans (cong (λ z → slice o (bits z) (mod2 (WW u) (regs τ (wn u)))) wq)
                              (trans (r-whole R iv t np) (rd-eq (regs σ) q p nm (sym wq)))))

    reg-off : ∀ q → WOK q → ∀ u o p → lookupPart VS (regName q) ≡ HM.Just (u HT., (+ o HT., p)) → (b : Bool)
            → isWhole (heldAt h (regName q)) ≡ b → u ∈V VS → In (+ o HT., p) (vParts u) → regName p ≡ regName q
            → E τ (val fv q) ≡ E σ (RegE q)
    reg-off q wk u o p e True eb iv t nm =
      trans (cong (λ z → E τ (fromMaybe (RegE q) z)) (cong₂ (λ m b → viewBy (scMachine sc) m b q) e eb))
            (narrow-v u o p q iv t nm (w-part wk e) (subst (λ n → isPart (heldAt h n) ≡ False) (sym nm) (whole-part _ eb)))
    reg-off q wk u o p e False eb iv t nm =
      trans (cong (λ z → E τ (fromMaybe (RegE q) z)) (cong₂ (λ m b → viewBy (scMachine sc) m b q) e eb))
        (cong just (trans (sym (rd-eq (regs τ) q p nm (sym (w-part wk e))))
                     (trans (r-part R iv t (subst (λ n → isWhole (heldAt h n) ≡ False) (sym nm) eb))
                            (rd-eq (regs σ) q p nm (sym (w-part wk e))))))

    reg-nat : ∀ q → WOK q → ∀ u x p → lookupPart VS (regName q) ≡ HM.Just (u HT., (x HT., p))
            → u ∈V VS × In (x HT., p) (vParts u) × regName p ≡ regName q → ∃[ o ] (x ≡ + o)
            → E τ (val fv q) ≡ E σ (RegE q)
    reg-nat q wk u .(+ o) p e (iv , t , nm) (o , refl) =
      reg-off q wk u o p e (isWhole (heldAt h (regName q))) refl iv t nm

    reg-part : ∀ q → WOK q → ∀ u x p → lookupPart VS (regName q) ≡ HM.Just (u HT., (x HT., p)) → E τ (val fv q) ≡ E σ (RegE q)
    reg-part q wk u x p e =
      reg-nat q wk u x p e (lookupPart-in VS (regName q) e)
        (off-nat sc (proj₁ (lookupPart-in VS (regName q) e)) (proj₁ (proj₂ (lookupPart-in VS (regName q) e))))

    reg-whole : ∀ q → WOK q → WholeOK h q → lookupPart VS (regName q) ≡ HM.Nothing → ∀ m → lookupWhole VS (regName q) ≡ m
              → E τ (val fv q) ≡ E σ (RegE q)
    reg-whole q wk wh e (HM.Just u) e2 =
      trans (cong (λ z → E τ (fromMaybe (RegE q) z)) (cong (λ m → viewBy (scMachine sc) m (isWhole (heldAt h (regName q))) q) e))
        (cong just (trans (sym (rd-eq (regs τ) q (vWhole u) (proj₂ (lookupWhole-in VS (regName q) e2)) (sym (w-whole wk e2))))
                     (trans (whole-eq R (proj₁ (lookupWhole-in VS (regName q) e2)) (wh e2))
                            (rd-eq (regs σ) q (vWhole u) (proj₂ (lookupWhole-in VS (regName q) e2)) (sym (w-whole wk e2))))))
    reg-whole q wk wh e HM.Nothing  e2 =
      trans (cong (λ z → E τ (fromMaybe (RegE q) z)) (cong (λ m → viewBy (scMachine sc) m (isWhole (heldAt h (regName q))) q) e))
        (cong (λ z → just (mod2 (bits (regW q)) z)) (sym (r-oth R (regName q) e2 e)))

    reg-by : ∀ q → WOK q → WholeOK h q → ∀ m → lookupPart VS (regName q) ≡ m → E τ (val fv q) ≡ E σ (RegE q)
    reg-by q wk wh (HM.Just (u HT., (x HT., p))) e = reg-part q wk u x p e
    reg-by q wk wh HM.Nothing                    e = reg-whole q wk wh e (lookupWhole VS (regName q)) refl

    -- Every register read as the machine reads it.
    reg-v : ∀ q → WOK q → WholeOK h q → E τ (val fv q) ≡ E σ (RegE q)
    reg-v q wk wh = reg-by q wk wh (lookupPart VS (regName q)) refl

    -- What is not substituted reads the same.
    reg-same : ∀ q → WOK q → WholeOK h q → fv q ≡ HM.Nothing → E τ (RegE q) ≡ E σ (RegE q)
    reg-same q wk wh e = trans (cong (λ z → E τ (fromMaybe (RegE q) z)) (sym e)) (reg-v q wk wh)

    any-F : ∀ (p : Reg → Bool) (xs : List Reg) q → any p xs ≡ False → q ∈R xs → p q ≡ False
    any-F p (x ∷ xs) q e here      = proj₁ (orF (p x) (any p xs) e)
    any-F p (x ∷ xs) q e (there t) = any-F p xs q (proj₂ (orF (p x) (any p xs) e)) t

    stale-by : ∀ q m → lookupPart VS (regName q) ≡ m → stale VS h (regName q) ≡ False → fv q ≡ HM.Nothing
    stale-by q (HM.Just vo) em e =
      cong₂ (λ m b → viewBy (scMachine sc) m b q) em (and-F _ _ e (cong isJust em))
    stale-by q HM.Nothing   em e = cong (λ m → viewBy (scMachine sc) m (isWhole (heldAt h (regName q))) q) em

    stale-no : ∀ q → stale VS h (regName q) ≡ False → fv q ≡ HM.Nothing
    stale-no q e = stale-by q (lookupPart VS (regName q)) refl e

    -- An expression as separating reads it has the machine's value.
    readsIn-by : ∀ e {w y} → e ∶ w → (∀ q → q ∈R regsOf e → WOK q) → (∀ q → q ∈R regsOf e → WholeOK h q)
               → E σ e ≡ just y → (b : Bool) → any (λ q → stale VS h (regName q)) (regsOf e) ≡ b
               → E τ (readsIn (scMachine sc) VS h e) ≡ just y
    readsIn-by e te wk wh ev True eb =
      trans (cong (E τ) (if-T eb))
        (run (V.simplifyT-ok (mach F τ) (sfl τ) (scMachine sc) (CA τ) (substWith fv e)
                (subst-t fv e te (λ q _ → fv-t τ h q (fvOf h q))))
             (trans (Values.eval-subst fv F σ τ (r-mem R) e (λ q _ → fv-w τ h q (fvOf h q)) (λ q t → reg-v q (wk q t) (wh q t))) ev))
    readsIn-by e te wk wh ev False eb =
      trans (cong (E τ) (if-F eb))
        (trans (cong (E τ) (sym (subst-nothing e)))
          (trans (Values.eval-subst (λ _ → HM.Nothing) F σ τ (r-mem R) e (λ q _ → refl)
                    (λ q t → reg-same q (wk q t) (wh q t) (stale-no q (any-F _ (regsOf e) q eb t))))
                 ev))

    readsIn-v : ∀ e {w y} → e ∶ w → (∀ q → q ∈R regsOf e → WOK q) → (∀ q → q ∈R regsOf e → WholeOK h q)
              → E σ e ≡ just y → E τ (readsIn (scMachine sc) VS h e) ≡ just y
    readsIn-v e te wk wh ev = readsIn-by e te wk wh ev (any (λ q → stale VS h (regName q)) (regsOf e)) refl
