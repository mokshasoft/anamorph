-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Live, which agda2hs compiles.)
--
-- PartsEquiv: where backBlock writes only the live
-- parts of a register written whole, the parts, written one after another,
-- give each live name what the whole write gives it. Each part's value is
-- those bits of the whole's (Anamorph.Flow.Live.PartOf, and the simplifier
-- keeps it); usedParts checked that no part's write changes what a later
-- part reads or a part written before it, and that what is live and
-- overlaps the register or a part is a part written; the register file's
-- laws do the rest. Premises: the float operations of the evaluator the
-- liveness simplifies with are the model's (FloatsOK).
module Anamorph.Flow.Live.Parts where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; _<_; _+_)
open import Haskell.Prim using (magic)
import Haskell.Prelude
import Data.Bool.Base
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; ∣_∣)
open import Data.Maybe.Base using (just)
open import Data.Nat.Base as ℕ using (ℕ; _+_; _<_; _≤_; _^_)
open import Data.Nat.Properties as NP using (≤ᵇ⇒≤)
open import Data.Product.Base using (∃-syntax) renaming (_,_ to _,ₚ_; proj₁ to p₁; proj₂ to p₂; _×_ to _×ₚ_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (sym; cong; cong₂; trans; subst)

open import Anamorph.IR.Expr
open import Anamorph.IR.Typing using (bits; _∶_)
open import Anamorph.IR.Eval using (Machine; module Meaning)
open import Anamorph.IR.EvalI using (bitsI)
open import Anamorph.IR.EvalI.Closed using (ClosedAgree; FloatsAgree; floats-closed)
open import Anamorph.IR.Range using (range)
open import Anamorph.IR.Simplify using (simplifyT)
open import Anamorph.IR.Simplify.Value.Laws using (FloatLaws)
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Live
open import Anamorph.Flow.Target
open import Anamorph.Flow.Live.Agree
open import Anamorph.Flow.Live.Step
open import Anamorph.Flow.Live.PartOf using (partOf-t; used-of; UsedFacts; used-facts; module Value)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Ends using (SameMem)
open import Anamorph.Flow.Sem.Eval
open import Anamorph.Prim using (addI; leI)
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws
open import Anamorph.Prim.Names.Member using (_∈N_; _∉N_; In; in-here; in-there)
open import Anamorph.Word using (slice)

import Anamorph.IR.Simplify.Value as SV
import Anamorph.IR.Simplify.Value.Base as VB

open UsedFacts

-- The float operations of the liveness's evaluator are the model's.
record FloatsOK (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) : Set where
  field
    fl : ∀ σ → FloatLaws (mach F σ)
    fa : ∀ σ → FloatsAgree (mach F σ) (lcMachine cfg)
open FloatsOK public

-- ---------------------------------------------------------------------------
-- The offsets of the parts: naturals

bitsI-bits : ∀ w → bitsI w ≡ + bits w
bitsI-bits W1  = refl
bitsI-bits W8  = refl
bitsI-bits W16 = refl
bitsI-bits W32 = refl
bitsI-bits W64 = refl

scan-nat : ∀ (z : ℤ) a (ps : List Reg) o → z ≡ + a → In o (scanl addI z (map (λ p → bitsI (regW p)) ps)) → ∃[ k ] (o ≡ + k)
scan-nat z a []       o za in-here      = a ,ₚ za
scan-nat z a []       o za (in-there ())
scan-nat z a (p ∷ ps) o za in-here      = a ,ₚ za
scan-nat z a (p ∷ ps) o za (in-there i) =
  scan-nat (addI z (bitsI (regW p))) (a + bits (regW p)) ps o (cong₂ addI za (bitsI-bits (regW p))) i

in-zip : ∀ {A B : Set} (x : A) (y : B) (xs : List A) (ys : List B) → In (x , y) (zip xs ys) → In x xs
in-zip x y []       ys       ()
in-zip x y (a ∷ as) []       ()
in-zip x y (a ∷ as) (b ∷ bs) in-here      = in-here
in-zip x y (a ∷ as) (b ∷ bs) (in-there i) = in-there (in-zip x y as bs i)

part-off : ∀ cfg r o p → In (o , p) (partsAt cfg r) → ∃[ k ] (o ≡ + k)
part-off cfg r o p i = scan-nat (+ 0) 0 (partRegs cfg r) o refl (in-zip o p _ (partRegs cfg r) i)

in-filter-if : ∀ {A : Set} (f : A → Bool) (x y : A) (xs : List A) (b : Bool) → f y ≡ b
             → (In x (filter f xs) → In x xs) → In x (if b then y ∷ filter f xs else filter f xs) → In x (y ∷ xs)
in-filter-if f x y xs True  e ih in-here      = in-here
in-filter-if f x y xs True  e ih (in-there i) = in-there (ih i)
in-filter-if f x y xs False e ih i            = in-there (ih i)

in-filter : ∀ {A : Set} (f : A → Bool) (x : A) (xs : List A) → In x (filter f xs) → In x xs
in-filter f x []       ()
in-filter f x (y ∷ xs) i = in-filter-if f x y xs (f y) refl (in-filter f x xs) i

needed-in : ∀ cfg r L q → In q (neededParts cfg r L) → In q (partsAt cfg r)
needed-in cfg r L q i = in-filter (λ q → memberN (regName (snd q)) L) q (partsAt cfg r) i

-- ---------------------------------------------------------------------------
-- What the checks give

all-In : ∀ {A : Set} (f : A → Bool) (xs : List A) x → all f xs ≡ True → In x xs → f x ≡ True
all-In f (x ∷ xs) x h in-here      = fst (&&-T {f x} h)
all-In f (y ∷ xs) x h (in-there i) = all-In f xs x (snd (&&-T {f y} h)) i

all-∈′ : ∀ (f : String → Bool) x xs n → f x ≡ True → (n ∈N xs → f n ≡ True) → n ≡ x ⊎ n ∈N xs → f n ≡ True
all-∈′ f x xs n fx ih (inj₁ refl) = fx
all-∈′ f x xs n fx ih (inj₂ t)    = ih t

all-∈ : ∀ (f : String → Bool) (xs : List String) n → all f xs ≡ True → n ∈N xs → f n ≡ True
all-∈ f []       n h ()
all-∈ f (x ∷ xs) n h t = all-∈′ f x xs n (fst (&&-T {f x} h)) (all-∈ f xs n (snd (&&-T {f x} h))) (∈-∷ n x xs t)

-- Within the register.
fits-at : ∀ r (qs : List (Integer × Reg)) o p → fitsOK r qs ≡ True → In (+ o , p) qs → o + bits (regW p) ≤ bits (regW r)
fits-at r qs o p h i =
  ≤ᵇ⇒≤ (o + bits (regW p)) (bits (regW r))
    (subst (λ b → Data.Bool.Base.T b)
           (sym (trans (cong₂ ℤ._≤ᵇ_ (cong (ℤ._+_ (+ o)) (sym (bitsI-bits (regW p)))) (sym (bitsI-bits (regW r))))
                       (all-In (λ q → leI (addI (fst q) (bitsI (regW (snd q))))(bitsI (regW r))) qs (+ o , p) h i)))
           _)

-- A name of the list it is in: what g gives of one of the list.
elem-there : ∀ {A : Set} (g : A → String) n x (xs : List A) → ∃[ y ] (In y xs ×ₚ g y ≡ n) → ∃[ y ] (In y (x ∷ xs) ×ₚ g y ≡ n)
elem-there g n x xs (y ,ₚ (i ,ₚ e)) = y ,ₚ (in-there i ,ₚ e)

elem-map′ : ∀ {A : Set} (g : A → String) n x (xs : List A)
          → (n ∈N map g xs → ∃[ y ] (In y xs ×ₚ g y ≡ n)) → n ≡ g x ⊎ n ∈N map g xs → ∃[ y ] (In y (x ∷ xs) ×ₚ g y ≡ n)
elem-map′ g n x xs ih (inj₁ e) = x ,ₚ (in-here ,ₚ sym e)
elem-map′ g n x xs ih (inj₂ t) = elem-there g n x xs (ih t)

elem-map : ∀ {A : Set} (g : A → String) n (xs : List A) → n ∈N map g xs → ∃[ y ] (In y xs ×ₚ g y ≡ n)
elem-map g n []       ()
elem-map g n (x ∷ xs) t = elem-map′ g n x xs (elem-map g n xs) (∈-∷ n (g x) (map g xs) t)

-- Of the lists concatMap joins, the join holds each.
∈-concatMap : ∀ {A : Set} (g : A → List String) n x (xs : List A) → In x xs → n ∈N g x → n ∈N concatMap g xs
∈-concatMap g n x (y ∷ xs) in-here      t = ∈-unionˡ n (g y) (concatMap g xs) t
∈-concatMap g n x (y ∷ xs) (in-there i) t = ∈-unionʳ n (g y) (concatMap g xs) (∈-concatMap g n x xs i t)

-- ---------------------------------------------------------------------------
-- The parts, one after another

module PartsOK (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd Wd′ : World) (FO : FloatsOK cfg F) where
  open RegFile RF
  open Run cfg F RF Wd
  open Steps cfg F RF Wd Wd′

  CA : ∀ σ → ClosedAgree (mach F σ) (lcMachine cfg)
  CA σ = floats-closed (mach F σ) (lcMachine cfg) (fa FO σ)

  pexp : Expr → Integer × Reg → Expr
  pexp e q = simplifyT (lcMachine cfg) (partOf cfg (regW (snd q)) (fst q) e)

  -- In the state the whole is written from, a part's statement gives those
  -- bits of the whole.
  val-σ : ∀ σ r e v o p → bitwise e ≡ True → e ∶ regW r → o + bits (regW p) ≤ bits (regW r) → Ok (regs σ) → evalS σ e ≡ just v
        → evalS σ (pexp e (+ o , p)) ≡ just (slice o (bits (regW p)) v)
  val-σ σ r e v o p bw te le ok ev =
    VB.run (SV.simplifyT-ok (mach F σ) (fl FO σ) (lcMachine cfg) (CA σ) (partOf cfg (regW p) (+ o) e) (partOf-t cfg e (regW p) (+ o) bw te))
      (Value.partOf-ok cfg F RF σ (fl FO σ) e (regW p) o v bw te le ok ev)

  -- What writing the parts from τ gives.
  record RunRes (σ : St) (r : Reg) (v : Nat) (e : Expr) (qs : List (Integer × Reg)) (τ : St) : Set where
    constructor run-res
    field
      τ″     : St
      rx     : Exec τ (map (partStmt cfg e) qs) τ″ []
      rok    : Ok (regs τ″)
      rmem   : SameMem τ τ″
      rframe : ∀ n → (∀ q → In q qs → n ∉N lcOverlaps cfg (regName (snd q))) → regs τ″ n ≡ regs τ n
      rparts : ∀ q → In q qs → regs τ″ (regName (snd q)) ≡ write r v (regs σ) (regName (snd q))
  open RunRes

  -- No part's write changes what a later one reads, or a part written before.
  clear-reads : ∀ e q q′ n → clearOf cfg e q q′ ≡ True → n ∈N stmtNames (partStmt cfg e q′) → n ∉N lcOverlaps cfg (regName (snd q))
  clear-reads e q q′ n h t =
    not-T (all-∈ (λ m → not (elem m (lcOverlaps cfg (regName (snd q))))) (stmtNames (partStmt cfg e q′)) n (snd (&&-T h)) t)

  clear-part : ∀ e q q′ → clearOf cfg e q q′ ≡ True → regName (snd q) ∉N lcOverlaps cfg (regName (snd q′))
  clear-part e q q′ h = not-T (fst (&&-T {not (elem (regName (snd q)) (lcOverlaps cfg (regName (snd q′))))} h))

  module Run1 (σ : St) (r : Reg) (e : Expr) (v : Nat) (N : List (Integer × Reg))
              (bw : bitwise e ≡ True) (te : e ∶ regW r) (fits : fitsOK r N ≡ True) (inN : ∀ q → In q N → In q (partsAt cfg r))
              (okσ : Ok (regs σ)) (ev : evalS σ e ≡ just v) (vlt : v < 2 ^ bits (regW r)) where

    at-parts : ∀ k p qs τ {τ″ : St} → (∀ q → In q ((+ k , p) ∷ qs) → In q N) → orderOK cfg e ((+ k , p) ∷ qs) ≡ True → Ok (regs τ)
             → (∀ n → (∀ q → In q qs → n ∉N lcOverlaps cfg (regName (snd q))) → regs τ″ n ≡ write p (slice k (bits (regW p)) v) (regs τ) n)
             → (∀ q → In q qs → regs τ″ (regName (snd q)) ≡ write r v (regs σ) (regName (snd q)))
             → ∀ q → In q ((+ k , p) ∷ qs) → regs τ″ (regName (snd q)) ≡ write r v (regs σ) (regName (snd q))
    at-parts k p qs τ sub ord okτ rframe rparts .(+ k , p) in-here =
      trans (rframe (regName p) (λ q′ i → clear-part e (+ k , p) q′ (all-In (clearOf cfg e (+ k , p)) qs q′ (fst (&&-T ord)) i)))
            (sym (part-write (regs σ) (regs τ) r k p v okσ okτ (inN (+ k , p) (sub (+ k , p) in-here)) vlt))
    at-parts k p qs τ sub ord okτ rframe rparts q (in-there i) = rparts q i

    run-at : ∀ k p qs τ → (∀ q → In q ((+ k , p) ∷ qs) → In q N) → orderOK cfg e ((+ k , p) ∷ qs) ≡ True → Ok (regs τ) → SameMem σ τ
           → (∀ q → In q ((+ k , p) ∷ qs) → SameOn (stmtNames (partStmt cfg e q)) σ τ)
           → RunRes σ r v e qs (setReg p (slice k (bits (regW p)) v) τ) → RunRes σ r v e ((+ k , p) ∷ qs) τ
    run-at k p qs τ sub ord okτ mσ sm (run-res τ″ rx rok rmem rframe rparts) =
      run-res τ″
        (xCons (xAssign (trans (sym (evalS-same (pexp e (+ k , p)) (λ n t → sm (+ k , p) in-here n (one-names (pexp e (+ k , p)) n t)) mσ))
                               (val-σ σ r e v k p bw te (fits-at r N k p fits (sub (+ k , p) in-here)) okσ ev))
                        (fits-part r k p (inN (+ k , p) (sub (+ k , p) in-here))))
               rx)
        rok rmem
        (λ n h → trans (rframe n (λ q i → h q (in-there i))) (frame p (slice k (bits (regW p)) v) (regs τ) n (h (+ k , p) in-here)))
        (at-parts k p qs τ {τ″} sub ord okτ rframe rparts)

    mutual
      run-parts : ∀ qs τ → (∀ q → In q qs → In q N) → orderOK cfg e qs ≡ True → Ok (regs τ) → SameMem σ τ
                → (∀ q → In q qs → SameOn (stmtNames (partStmt cfg e q)) σ τ) → RunRes σ r v e qs τ
      run-parts []             τ sub ord okτ mσ sm = run-res τ xNil okτ (λ _ → refl) (λ n _ → refl) (λ q ())
      run-parts ((o , p) ∷ qs) τ sub ord okτ mσ sm =
        run-cons o p qs τ sub ord okτ mσ sm (part-off cfg r o p (inN (o , p) (sub (o , p) in-here)))

      run-cons : ∀ o p qs τ → (∀ q → In q ((o , p) ∷ qs) → In q N) → orderOK cfg e ((o , p) ∷ qs) ≡ True → Ok (regs τ) → SameMem σ τ
               → (∀ q → In q ((o , p) ∷ qs) → SameOn (stmtNames (partStmt cfg e q)) σ τ) → ∃[ k ] (o ≡ + k)
               → RunRes σ r v e ((o , p) ∷ qs) τ
      run-cons .(+ k) p qs τ sub ord okτ mσ sm (k ,ₚ refl) =
        run-at k p qs τ sub ord okτ mσ sm
          (run-parts qs (setReg p (slice k (bits (regW p)) v) τ) (λ q i → sub q (in-there i)) (snd (&&-T ord))
                     (write-ok p (slice k (bits (regW p)) v) (regs τ) okτ) mσ
                     (λ q′ i n t → trans (sm q′ (in-there i) n t)
                                         (sym (frame p (slice k (bits (regW p)) v) (regs τ) n
                                                 (clear-reads e (+ k , p) q′ n (all-In (clearOf cfg e (+ k , p)) qs q′ (fst (&&-T ord)) i) t)))))

  -- ---------------------------------------------------------------------------
  -- Each live name, as the whole write leaves it

  live-contra : ∀ m L (ns : List String) → m ∈N L → elem m ns ≡ False → (not (memberN m L) || elem m ns) ≡ True → ⊥
  live-contra m L ns t f h = T≢F (trans (sym (cong (λ b → not b || elem m ns) t)) h) f

  -- What is live and no part written overlaps neither the register nor a part.
  module Live1 (r : Reg) (L : NameSet) (N : List (Integer × Reg)) (live : liveOK cfg r N L ≡ True) (n : String) (t : n ∈N L)
               (f : elem n (partNames N) ≡ False) where
    private
      Ov = lcOverlaps cfg (regName r) Haskell.Prelude.++ concatMap (λ q → lcOverlaps cfg (regName (snd q))) N
      chk = λ m → not (memberN m L) || elem m (partNames N)

    off-r′ : memberN n (lcOverlaps cfg (regName r)) ≡ True ⊎ memberN n (lcOverlaps cfg (regName r)) ≡ False
           → n ∉N lcOverlaps cfg (regName r)
    off-r′ (inj₁ h) = magic (live-contra n L (partNames N) t f (all-∈ chk Ov n live (∈-unionˡ n (lcOverlaps cfg (regName r)) _ h)))
    off-r′ (inj₂ h) = h

    off-r : n ∉N lcOverlaps cfg (regName r)
    off-r = off-r′ (bool (memberN n (lcOverlaps cfg (regName r))))

    off-q′ : ∀ q → In q N → memberN n (lcOverlaps cfg (regName (snd q))) ≡ True ⊎ memberN n (lcOverlaps cfg (regName (snd q))) ≡ False
           → n ∉N lcOverlaps cfg (regName (snd q))
    off-q′ q i (inj₁ h) =
      magic (live-contra n L (partNames N) t f
               (all-∈ chk Ov n live (∈-unionʳ n (lcOverlaps cfg (regName r)) _
                 (∈-concatMap (λ q → lcOverlaps cfg (regName (snd q))) n q N i h))))
    off-q′ q i (inj₂ h) = h

    off-q : ∀ q → In q N → n ∉N lcOverlaps cfg (regName (snd q))
    off-q q i = off-q′ q i (bool (memberN n (lcOverlaps cfg (regName (snd q)))))

  final-part : ∀ σ r v e (N : List (Integer × Reg)) (R : RunRes σ r v e N σ) n
             → ∃[ q ] (In q N ×ₚ regName (snd q) ≡ n) → write r v (regs σ) n ≡ regs (τ″ R) n
  final-part σ r v e N R n (q ,ₚ (i ,ₚ refl)) = sym (rparts R q i)

  oks : ∀ r e L qs → partsOK cfg r e L qs ≡ True → fitsOK r qs ≡ True × (liveOK cfg r qs L ≡ True × orderOK cfg e qs ≡ True)
  oks r e L qs h = fst (&&-T {fitsOK r qs} h) , &&-T {liveOK cfg r qs L} {orderOK cfg e qs} (snd (&&-T {fitsOK r qs} h))

  -- Each live name: a part written, or overlapping neither the register nor
  -- a part.
  final-name′ : ∀ σ r v e L (N : List (Integer × Reg)) (R : RunRes σ r v e N σ) → liveOK cfg r N L ≡ True → ∀ n → n ∈N L
              → elem n (partNames N) ≡ True ⊎ elem n (partNames N) ≡ False → write r v (regs σ) n ≡ regs (τ″ R) n
  final-name′ σ r v e L N R live n t (inj₁ h) = final-part σ r v e N R n (elem-map (λ q → regName (snd q)) n N h)
  final-name′ σ r v e L N R live n t (inj₂ f) =
    trans (frame r v (regs σ) n (Live1.off-r r L N live n t f)) (sym (rframe R n (Live1.off-q r L N live n t f)))

  parts-with : ∀ r e L σ v → Ok (regs σ) → liveOK cfg r (neededParts cfg r L) L ≡ True
             → RunRes σ r v e (neededParts cfg r L) σ → PartsRun r e L (map (partStmt cfg e) (neededParts cfg r L)) σ v
  parts-with r e L σ v ok live R =
    parts-run (τ″ R) (rx R)
      (λ n t → final-name′ σ r v e L (neededParts cfg r L) R live n t (bool (elem n (partNames (neededParts cfg r L)))))
      (rmem R) (rok R)

  -- PartsEquiv, proved.
  parts-from : ∀ r e L ss σ v → e ∶ regW r → Ok (regs σ) → evalS σ e ≡ just v → UsedFacts cfg r e L ss → PartsRun r e L ss σ v
  parts-from r e L .(map (partStmt cfg e) (neededParts cfg r L)) σ v te ok ev (used-facts bw pok refl) =
    parts-with r e L σ v ok (fst (snd (oks r e L (neededParts cfg r L) pok)))
      (Run1.run-parts σ r e v (neededParts cfg r L) bw te (fst (oks r e L (neededParts cfg r L) pok)) (needed-in cfg r L) ok ev
         (range (mach F σ) te ev)
         (neededParts cfg r L) σ (λ q i → i) (snd (snd (oks r e L (neededParts cfg r L) pok))) ok (λ _ → refl) (λ q i n t → refl))

  partsEquiv : PartsEquiv
  partsEquiv r e L ss σ v te u ok ev = parts-from r e L ss σ v te ok ev (used-of cfg r e L ss u)
