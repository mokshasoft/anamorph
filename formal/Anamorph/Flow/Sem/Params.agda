-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The call rule's parameters and what liveness reads for them:
-- a parameter a call gives that its
-- annotation does not is read from its register at the call, and it is
-- among the parameters liveness takes a call to read (Flow.FixCall's
-- paramRegsRd): of a constant target, its signature's the annotation
-- lacks; of any other, every signature's.
module Anamorph.Flow.Sem.Params where

open import Haskell.Prelude hiding (Eq; ⊥)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base using (ℤ; +_)
open import Data.Nat.Base as ℕ using (ℕ)
import Data.List.Base as L
import Data.Bool.Base as DB
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ) renaming (_,_ to _,ᵖ_; _×_ to _×ᵖ_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)

open import Anamorph.IR.Expr
open import Anamorph.IR.Typing using (bits)
open import Anamorph.IR.Stmt using (Arg; MkArg; argReg; argVal)
open import Anamorph.IR.EvalI using (bitsI; mod2I)
open import Anamorph.IR.EvalI.Model using (mod2I-okW)
open import Anamorph.Word using (mod2)
open import Anamorph.Prim.Names.Member using (_∈N_; In; in-here; in-there)
open import Anamorph.Flow.FixCall
open import Anamorph.Flow.Target
open import Anamorph.Flow.Sem using (valOf; TgtVal; sigAt; callGv; Name; slotRegs; slotVals; callRegs; callVals; paramVal)
open import Anamorph.Flow.Sem.Laws using (callVals-cong; ParamAt)
open import Anamorph.Prim.Names.Laws using (eqS)
import Data.List.Properties as LP
import Haskell.Prim.Maybe as DM
open import Relation.Binary.PropositionalEquality using (cong₂)
open import Anamorph.Flow.Live using (paramsRd)
open import Anamorph.Prim.Names.Laws using (∈-here; ∈-there)
open import Anamorph.Flow.Sem.Ret using (SameLen; sl-nil; sl-cons)

T≢F : True ≡ False → ⊥
T≢F ()

-- An element kept by a filter.
in-filter2 : ∀ {A : Set} (f : A → Bool) (x y : A) (xs : List A) (b : Bool) → f y ≡ b → (In x xs → In x (filter f xs))
           → (x ≡ y → f x ≡ True) → In x (y ∷ xs) → In x (if b then y ∷ filter f xs else filter f xs)
in-filter2 f x y xs True  e ih fx in-here      = in-here
in-filter2 f x y xs True  e ih fx (in-there i) = in-there (ih i)
in-filter2 f x y xs False e ih fx in-here      = ⊥-elim (T≢F (trans (sym (fx refl)) e))
in-filter2 f x y xs False e ih fx (in-there i) = ih i

in-filter : ∀ {A : Set} (f : A → Bool) (x : A) (xs : List A) → In x xs → f x ≡ True → In x (filter f xs)
in-filter f x []       () fx
in-filter f x (y ∷ xs) i  fx =
  in-filter2 f x y xs (f y) refl (λ j → in-filter f x xs j fx) (λ { refl → fx }) i

-- An element of a list's part of a concatMap.
in-++ˡ : ∀ {A : Set} (x : A) (xs ys : List A) → In x xs → In x (xs ++ ys)
in-++ˡ x (y ∷ xs) ys in-here      = in-here
in-++ˡ x (y ∷ xs) ys (in-there i) = in-there (in-++ˡ x xs ys i)

in-++ʳ : ∀ {A : Set} (x : A) (xs ys : List A) → In x ys → In x (xs ++ ys)
in-++ʳ x []       ys i = i
in-++ʳ x (y ∷ xs) ys i = in-there (in-++ʳ x xs ys i)

-- Whether a call's annotated registers have one the same as p, by the
-- registers or by the arguments.
any-map : ∀ (p : Reg) (args : List Arg) → any (λ g → sameReg g p) (map argReg args) ≡ any (λ a → sameReg (argReg a) p) args
any-map p []       = refl
any-map p (a ∷ as) = cong (sameReg (argReg a) p ||_) (any-map p as)

suc-inj : ∀ {m n : ℕ} → ℕ.suc m ≡ ℕ.suc n → m ≡ n
suc-inj refl = refl

-- No value for p: none of the registers (with a value each) is p's.
valOf-none2 : ∀ (p g : Reg) (gs : List Reg) (v : ℕ) (vs : List ℕ) (b : Bool) → sameReg g p ≡ b
            → (DB.if_then_else_ b (Just v) (valOf p gs vs) ≡ Nothing) → (valOf p gs vs ≡ Nothing → any (λ x → sameReg x p) gs ≡ False)
            → (b || any (λ x → sameReg x p) gs) ≡ False
valOf-none2 p g gs v vs True  e () ih
valOf-none2 p g gs v vs False e h  ih = ih h

valOf-none : ∀ (p : Reg) (gs : List Reg) (vs : List ℕ) → L.length vs ≡ L.length gs → valOf p gs vs ≡ Nothing
           → any (λ x → sameReg x p) gs ≡ False
valOf-none p []       vs       l h = refl
valOf-none p (g ∷ gs) []       () h
valOf-none p (g ∷ gs) (v ∷ vs) l h =
  subst (λ b → (b || any (λ x → sameReg x p) gs) ≡ False) refl
        (valOf-none2 p g gs v vs (sameReg g p) refl h (valOf-none p gs vs (suc-inj l)))

-- A parameter the annotation lacks is a missing one.
missing-in : ∀ (ps : List Reg) (args : List Arg) (p : Reg) → In p (params ps)
           → any (λ a → sameReg (argReg a) p) args ≡ False → In p (missingRegs ps args)
missing-in ps args p i n = in-filter (λ q → not (any (λ a → sameReg (argReg a) q) args)) p (params ps) i (cong not n)

-- A signature found among them: its missing parameters are among every
-- signature's.
in-all2 : ∀ (k : Integer) (j : Integer) (v : List Reg) (sigs : Sigs) (args : List Arg) (ps : List Reg) (p : Reg) (b : Bool)
        → (k == j) ≡ b → (if b then Just v else sigLookup k sigs) ≡ Just ps
        → (sigLookup k sigs ≡ Just ps → In p (concatMap (λ kv → missingRegs (snd kv) args) sigs))
        → In p (missingRegs ps args) → In p (missingRegs v args ++ concatMap (λ kv → missingRegs (snd kv) args) sigs)
in-all2 k j v sigs args ps p True  e refl ih i = in-++ˡ p (missingRegs v args) _ i
in-all2 k j v sigs args ps p False e h    ih i = in-++ʳ p (missingRegs v args) _ (ih h)

in-all : ∀ (k : Integer) (sigs : Sigs) (args : List Arg) (ps : List Reg) (p : Reg) → sigLookup k sigs ≡ Just ps
       → In p (missingRegs ps args) → In p (concatMap (λ kv → missingRegs (snd kv) args) sigs)
in-all k []              args ps p () i
in-all k ((j , v) ∷ sigs) args ps p h i =
  in-all2 k j v sigs args ps p (k == j) refl h (λ h′ → in-all k sigs args ps p h′ i) i

-- Of a target no constant: every signature's.
prr-other : ∀ sigs t args → (∀ w g → t ≡ Const w g → ⊥) → paramRegsRd sigs t args ≡ concatMap (λ kv → missingRegs (snd kv) args) sigs
prr-other sigs (Const w g)     args n = ⊥-elim (n w g refl)
prr-other sigs (RegE r)        args n = refl
prr-other sigs (MemE w e)      args n = refl
prr-other sigs (Bin o a b)     args n = refl
prr-other sigs (Shift o a b)   args n = refl
prr-other sigs (Rel o a b)     args n = refl
prr-other sigs (Logic o a b)   args n = refl
prr-other sigs (Not e)         args n = refl
prr-other sigs (Un o e)        args n = refl
prr-other sigs (ZExt w e)      args n = refl
prr-other sigs (SExt w e)      args n = refl
prr-other sigs (Trunc w e)     args n = refl
prr-other sigs (Sel c a b)     args n = refl
prr-other sigs (Unk w s)       args n = refl

-- The parameters a call reads: one its signature (at the target's value)
-- has, that the annotation gives no value of, is among paramRegsRd's.
prr-const : ∀ sigs w g args ps p → sigLookup (+ mod2 (bits w) g) sigs ≡ Just ps → In p (missingRegs ps args)
          → In p (paramRegsRd sigs (Const w g) args)
prr-const sigs w g args ps p h i =
  subst (λ m → In p (maybe [] (λ qs → missingRegs qs args) m)) (sym (trans (cong (λ k → sigLookup k sigs) (mod2I-okW w g)) h)) i

prr-in : ∀ sigs t args tv ps p → TgtVal t tv → sigAt sigs tv ≡ Just ps → In p (missingRegs ps args)
       → In p (paramRegsRd sigs t args)
prr-in sigs (Const w g) args tv ps p tg h i = prr-const sigs w g args ps p (subst (λ x → sigLookup (+ x) sigs ≡ Just ps) (tg w g refl) h) i
prr-in sigs (RegE r)      args tv ps p tg h i = in-all (+ tv) sigs args ps p h i
prr-in sigs (MemE w e)    args tv ps p tg h i = in-all (+ tv) sigs args ps p h i
prr-in sigs (Bin o a b)   args tv ps p tg h i = in-all (+ tv) sigs args ps p h i
prr-in sigs (Shift o a b) args tv ps p tg h i = in-all (+ tv) sigs args ps p h i
prr-in sigs (Rel o a b)   args tv ps p tg h i = in-all (+ tv) sigs args ps p h i
prr-in sigs (Logic o a b) args tv ps p tg h i = in-all (+ tv) sigs args ps p h i
prr-in sigs (Not e)       args tv ps p tg h i = in-all (+ tv) sigs args ps p h i
prr-in sigs (Un o e)      args tv ps p tg h i = in-all (+ tv) sigs args ps p h i
prr-in sigs (ZExt w e)    args tv ps p tg h i = in-all (+ tv) sigs args ps p h i
prr-in sigs (SExt w e)    args tv ps p tg h i = in-all (+ tv) sigs args ps p h i
prr-in sigs (Trunc w e)   args tv ps p tg h i = in-all (+ tv) sigs args ps p h i
prr-in sigs (Sel c a b)   args tv ps p tg h i = in-all (+ tv) sigs args ps p h i
prr-in sigs (Unk w s)     args tv ps p tg h i = in-all (+ tv) sigs args ps p h i

-- Together: a parameter with no annotated value is read.
param-read : ∀ sigs t args avs tv ps p → L.length avs ≡ L.length (map argReg args) → TgtVal t tv → sigAt sigs tv ≡ Just ps
           → In p (params ps) → valOf p (map argReg args) avs ≡ Nothing → In p (paramRegsRd sigs t args)
param-read sigs t args avs tv ps p l tg h i n =
  prr-in sigs t args tv ps p tg h (missing-in ps args p i (trans (sym (any-map p args)) (valOf-none p (map argReg args) avs l n)))

-- A register among some: its name among their names.
in-names : ∀ (p : Reg) (xs : List Reg) → In p xs → regName p ∈N map regName xs
in-names p (x ∷ xs) in-here      = ∈-here (regName p) (map regName xs)
in-names p (x ∷ xs) (in-there i) = ∈-there (regName p) (regName x) (map regName xs) (in-names p xs i)

len-args : ∀ (args : List Arg) → L.length (map argVal args) ≡ L.length (map argReg args)
len-args []       = refl
len-args (a ∷ as) = cong ℕ.suc (len-args as)

-- What a call gives its callee is the same from register files alike on
-- the parameters it reads (its target's value tv, the arguments' values avs).
params-same-at : ∀ cfg t args tv avs (ρ ρ′ : Name → ℤ) → (∀ p → In p (paramRegsRd (lcSigs cfg) t args) → ParamAt ρ ρ′ p) → TgtVal t tv
               → L.length avs ≡ L.length (map argVal args) → callGv cfg ρ tv args avs ≡ callGv cfg ρ′ tv args avs
params-same-at cfg t args tv avs ρ ρ′ h tg l =
  callVals-cong (sigAt (lcSigs cfg) tv) ρ ρ′ (map argReg args) avs
    (λ ps e p i n → h p (param-read (lcSigs cfg) t args avs tv ps p (trans l (len-args args)) tg e i n))

params-same-on : ∀ cfg t args tv avs (ρ ρ′ : Name → ℤ) → (∀ n → n ∈N paramsRd cfg t args → ρ n ≡ ρ′ n) → TgtVal t tv
               → L.length avs ≡ L.length (map argVal args) → callGv cfg ρ tv args avs ≡ callGv cfg ρ′ tv args avs
params-same-on cfg t args tv avs ρ ρ′ h tg l =
  params-same-at cfg t args tv avs ρ ρ′ (λ p i → cong (mod2 (bits (regW p))) (h (regName p) (in-names p _ i))) tg l

-- ---------------------------------------------------------------------------
-- A slot argument added after the others (framePass's `@sp`, the callee's
-- depth): a call gives what it gave, and the slot after.

sameReg-slot2 : ∀ (g p : Reg) → isSlot (regName g) ≡ True → isSlot (regName p) ≡ False
              → ∀ (b : Bool) → (regName g == regName p) ≡ b → (b && eqW (regW g) (regW p)) ≡ False
sameReg-slot2 g p sg sp True  e = ⊥-elim (T≢F (trans (sym sg) (trans (cong isSlot (eqS (regName g) (regName p) e)) sp)))
sameReg-slot2 g p sg sp False e = refl

sameReg-slot : ∀ (g p : Reg) → isSlot (regName g) ≡ True → isSlot (regName p) ≡ False → sameReg g p ≡ False
sameReg-slot g p sg sp = sameReg-slot2 g p sg sp (regName g == regName p) refl

not-T′ : ∀ {b : Bool} → not b ≡ True → b ≡ False
not-T′ {False} refl = refl

-- A parameter is no slot.
filter-in : ∀ {A : Set} (f : A → Bool) (x : A) (xs : List A) → In x (filter f xs) → f x ≡ True
filter-in2 : ∀ {A : Set} (f : A → Bool) (x y : A) (xs : List A) (b : Bool) → f y ≡ b
           → In x (if b then y ∷ filter f xs else filter f xs) → f x ≡ True
filter-in f x []       ()
filter-in f x (y ∷ xs) i = filter-in2 f x y xs (f y) refl i
filter-in2 f x y xs True  e in-here      = e
filter-in2 f x y xs True  e (in-there i) = filter-in f x xs i
filter-in2 f x y xs False e i            = filter-in f x xs i

param-noslot : ∀ (ps : List Reg) (p : Reg) → In p (params ps) → isSlot (regName p) ≡ False
param-noslot ps p i = not-T′ (filter-in (λ q → not (isSlot (regName q))) p ps i)

snoc-if : ∀ {A : Set} (b : Bool) (x g : A) (P Q : List A) → P ≡ Q L.++ (g ∷ []) → DB.if_then_else_ b (x ∷ P) P ≡ (DB.if_then_else_ b (x ∷ Q) Q) L.++ (g ∷ [])
snoc-if True  x g P Q e = cong (x ∷_) e
snoc-if False x g P Q e = e

len-absurd : ∀ {A B : Set} {n : ℕ} → ℕ.suc n ≡ 0 → A
len-absurd ()

slotRegs-snoc : ∀ (gs : List Reg) (vs : List ℕ) (g : Reg) (v : ℕ) → isSlot (regName g) ≡ True → L.length vs ≡ L.length gs
              → slotRegs (gs L.++ (g ∷ [])) (vs L.++ (v ∷ [])) ≡ slotRegs gs vs L.++ (g ∷ [])
slotRegs-snoc []       []       g v sg l = subst (λ b → DB.if_then_else_ b (g ∷ []) [] ≡ g ∷ []) (sym sg) refl
slotRegs-snoc []       (w ∷ vs) g v sg ()
slotRegs-snoc (x ∷ gs) []       g v sg ()
slotRegs-snoc (x ∷ gs) (w ∷ vs) g v sg l =
  snoc-if (isSlot (regName x)) x g _ _ (slotRegs-snoc gs vs g v sg (suc-inj l))

snocv-if : ∀ (b : Bool) (x v : ℕ) (P Q : List ℕ) → P ≡ Q L.++ (v ∷ []) → DB.if_then_else_ b (x ∷ P) P ≡ (DB.if_then_else_ b (x ∷ Q) Q) L.++ (v ∷ [])
snocv-if True  x v P Q e = cong (x ∷_) e
snocv-if False x v P Q e = e

slotVals-snoc : ∀ (gs : List Reg) (vs : List ℕ) (g : Reg) (v : ℕ) → isSlot (regName g) ≡ True → L.length vs ≡ L.length gs
              → slotVals (gs L.++ (g ∷ [])) (vs L.++ (v ∷ [])) ≡ slotVals gs vs L.++ (v ∷ [])
slotVals-snoc []       []       g v sg l = subst (λ b → DB.if_then_else_ b (v ∷ []) [] ≡ v ∷ []) (sym sg) refl
slotVals-snoc []       (w ∷ vs) g v sg ()
slotVals-snoc (x ∷ gs) []       g v sg ()
slotVals-snoc (x ∷ gs) (w ∷ vs) g v sg l =
  snocv-if (isSlot (regName x)) w v _ _ (slotVals-snoc gs vs g v sg (suc-inj l))

valOf-snoc : ∀ (p : Reg) (gs : List Reg) (vs : List ℕ) (g : Reg) (v : ℕ) → L.length vs ≡ L.length gs → sameReg g p ≡ False
           → valOf p (gs L.++ (g ∷ [])) (vs L.++ (v ∷ [])) ≡ valOf p gs vs
valOf-snoc p []       []       g v l n = subst (λ b → DB.if_then_else_ b (Just v) Nothing ≡ Nothing) (sym n) refl
valOf-snoc p []       (w ∷ vs) g v () n
valOf-snoc p (x ∷ gs) []       g v () n
valOf-snoc p (x ∷ gs) (w ∷ vs) g v l n = cong (DB.if_then_else_ (sameReg x p) (Just w)) (valOf-snoc p gs vs g v (suc-inj l) n)

pvals-snoc : ∀ (ρ : Name → ℤ) (qs gs : List Reg) (vs : List ℕ) (g : Reg) (v : ℕ) → L.length vs ≡ L.length gs
           → (∀ p → In p qs → sameReg g p ≡ False)
           → map (paramVal ρ (gs L.++ (g ∷ [])) (vs L.++ (v ∷ []))) qs ≡ map (paramVal ρ gs vs) qs
pvals-snoc ρ []       gs vs g v l h = refl
pvals-snoc ρ (q ∷ qs) gs vs g v l h =
  cong₂ _∷_ (cong (DM.maybe (mod2 (bits (regW q)) (ρ (regName q))) (λ x → x)) (valOf-snoc q gs vs g v l (h q in-here)))
            (pvals-snoc ρ qs gs vs g v l (λ p i → h p (in-there i)))

callRegs-snoc : ∀ sig (gs : List Reg) (vs : List ℕ) (g : Reg) (v : ℕ) → isSlot (regName g) ≡ True → L.length vs ≡ L.length gs
              → callRegs sig (gs L.++ (g ∷ [])) (vs L.++ (v ∷ [])) ≡ callRegs sig gs vs L.++ (g ∷ [])
callRegs-snoc Nothing   gs vs g v sg l = refl
callRegs-snoc (Just ps) gs vs g v sg l =
  trans (cong (params ps L.++_) (slotRegs-snoc gs vs g v sg l)) (sym (LP.++-assoc (params ps) (slotRegs gs vs) (g ∷ [])))

callVals-snoc : ∀ sig (ρ : Name → ℤ) (gs : List Reg) (vs : List ℕ) (g : Reg) (v : ℕ) → isSlot (regName g) ≡ True → L.length vs ≡ L.length gs
              → callVals sig ρ (gs L.++ (g ∷ [])) (vs L.++ (v ∷ [])) ≡ callVals sig ρ gs vs L.++ (v ∷ [])
callVals-snoc Nothing   ρ gs vs g v sg l = refl
callVals-snoc (Just ps) ρ gs vs g v sg l =
  trans (cong₂ L._++_ (pvals-snoc ρ (params ps) gs vs g v l (λ p i → sameReg-slot g p sg (param-noslot ps p i))) (slotVals-snoc gs vs g v sg l))
        (sym (LP.++-assoc (map (paramVal ρ gs vs) (params ps)) (slotVals gs vs) (v ∷ [])))

-- ---------------------------------------------------------------------------
-- A register a call gives: an annotated one, or a parameter of its
-- signature.

slot-in2 : ∀ (r g : Reg) (gs : List Reg) (v : ℕ) (vs : List ℕ) (b : Bool)
         → (In r (slotRegs gs vs) → In r gs) → In r (DB.if_then_else_ b (g ∷ slotRegs gs vs) (slotRegs gs vs)) → In r (g ∷ gs)
slot-in2 r g gs v vs True  ih in-here      = in-here
slot-in2 r g gs v vs True  ih (in-there i) = in-there (ih i)
slot-in2 r g gs v vs False ih i            = in-there (ih i)

slot-in : ∀ (r : Reg) (gs : List Reg) (vs : List ℕ) → In r (slotRegs gs vs) → In r gs
slot-in r []       vs       ()
slot-in r (g ∷ gs) []       ()
slot-in r (g ∷ gs) (v ∷ vs) i = slot-in2 r g gs v vs (isSlot (regName g)) (slot-in r gs vs) i

in-app-inv2 : ∀ {A : Set} (x y : A) (xs ys : List A) → In x xs ⊎ In x ys → In x (y ∷ xs) ⊎ In x ys
in-app-inv2 x y xs ys (inj₁ j) = inj₁ (in-there j)
in-app-inv2 x y xs ys (inj₂ j) = inj₂ j

in-app-inv : ∀ {A : Set} (x : A) (xs ys : List A) → In x (xs L.++ ys) → In x xs ⊎ In x ys
in-app-inv x []       ys i            = inj₂ i
in-app-inv x (y ∷ xs) ys in-here      = inj₁ in-here
in-app-inv x (y ∷ xs) ys (in-there i) = in-app-inv2 x y xs ys (in-app-inv x xs ys i)

ParamOf : Maybe (List Reg) → Reg → Set
ParamOf sig r = Σ (List Reg) (λ ps → (sig ≡ Just ps) ×ᵖ In r (params ps))

callRegs-in2 : ∀ (ps : List Reg) gs vs r → In r (params ps) ⊎ In r (slotRegs gs vs) → In r gs ⊎ ParamOf (Just ps) r
callRegs-in2 ps gs vs r (inj₁ i) = inj₂ (ps ,ᵖ (refl ,ᵖ i))
callRegs-in2 ps gs vs r (inj₂ i) = inj₁ (slot-in r gs vs i)

callRegs-in : ∀ sig gs vs r → In r (callRegs sig gs vs) → In r gs ⊎ ParamOf sig r
callRegs-in Nothing   gs vs r i = inj₁ i
callRegs-in (Just ps) gs vs r i = callRegs-in2 ps gs vs r (in-app-inv r (params ps) (slotRegs gs vs) i)

-- ---------------------------------------------------------------------------
-- What a call gives: as many values as registers.

sl-if : ∀ {A B : Set} (b : Bool) (g : A) (v : B) {P : List A} {Q : List B} → SameLen P Q
      → SameLen (DB.if_then_else_ b (g ∷ P) P) (DB.if_then_else_ b (v ∷ Q) Q)
sl-if True  g v s = sl-cons s
sl-if False g v s = s

sl-slots : ∀ (gs : List Reg) (vs : List ℕ) → SameLen gs vs → SameLen (slotRegs gs vs) (slotVals gs vs)
sl-slots []       []       sl-nil      = sl-nil
sl-slots (g ∷ gs) (v ∷ vs) (sl-cons s) = sl-if (isSlot (regName g)) g v (sl-slots gs vs s)

sl-map : ∀ {A B : Set} (f : A → B) (xs : List A) → SameLen xs (map f xs)
sl-map f []       = sl-nil
sl-map f (x ∷ xs) = sl-cons (sl-map f xs)

sl-app : ∀ {A B : Set} {a c : List A} {b d : List B} → SameLen a b → SameLen c d → SameLen (a L.++ c) (b L.++ d)
sl-app sl-nil      s = s
sl-app (sl-cons r) s = sl-cons (sl-app r s)

sl-call : ∀ sig (ρ : Name → ℤ) (gs : List Reg) (vs : List ℕ) → SameLen gs vs → SameLen (callRegs sig gs vs) (callVals sig ρ gs vs)
sl-call Nothing   ρ gs vs s = s
sl-call (Just ps) ρ gs vs s = sl-app (sl-map (paramVal ρ gs vs) (params ps)) (sl-slots gs vs s)

sl-len : ∀ {A B : Set} {xs : List A} {ys : List B} → SameLen xs ys → L.length ys ≡ L.length xs
sl-len sl-nil      = refl
sl-len (sl-cons s) = cong ℕ.suc (sl-len s)
