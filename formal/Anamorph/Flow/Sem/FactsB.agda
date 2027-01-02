-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- Liveness's premise of each statement (CallSpecs' CallFacts: an
-- assignment typed; of a call, what it reads and what its results are), by
-- a check that runs: where `stmtB` passes a statement, its facts hold
-- (`stmtB-ok`), and where `blocksB` passes a function's blocks, of every
-- statement (`blocksB-ok`), which is what dse, folding and the passes'
-- premises ask.
module Anamorph.Flow.Sem.FactsB where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥; ⊤; tt)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_; _×_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym; trans)
import Haskell.Prim.Tuple as HT

open import Anamorph.Flow.Cases using (typedE)
open import Anamorph.Flow.Cases.Typed using (typedE-ok)
open import Anamorph.Flow.Live
open import Anamorph.Flow.Target
open import Anamorph.Flow.Live.Step using (module Steps)
open import Anamorph.Flow.Sem using (Floats; RegFile)
open import Anamorph.Flow.Sem.CallSpecs using (module CallSpecOf)
open import Anamorph.Flow.Sem.Prog
open import Anamorph.IR.Expr
open import Anamorph.IR.Simplify.Typing using (&&-l; &&-r; eqW-sound)
open import Anamorph.IR.Stmt
open import Anamorph.IR.Typing using (_∶_)
open import Anamorph.Prim.Names using (NameSet; memberN; unionN)
open import Anamorph.Prim.Names.Laws using (eqS; ∈-unionˡ)
open import Anamorph.Prim.Names.Member using (_∈N_; _∉N_; In; in-here; in-there)

-- All of a list, of a member.
all-in : ∀ {A : Set} (p : A → Bool) (xs : List A) {x} → all p xs ≡ True → In x xs → p x ≡ True
all-in p (y ∷ ys) h in-here      = &&-l (p y) _ h
all-in p (y ∷ ys) h (in-there i) = all-in p ys (&&-r (p y) _ h) i

-- and of a name among names
all-name : ∀ (p : String → Bool) (xs : List String) m → all p xs ≡ True → m ∈N xs → p m ≡ True
all-nameB : ∀ (p : String → Bool) y (ys : List String) m (b : Bool) → (m == y) ≡ b → (p y && all p ys) ≡ True → (b || memberN m ys) ≡ True → p m ≡ True
all-name p []       m h ()
all-name p (y ∷ ys) m h i = all-nameB p y ys m (m == y) refl h i
all-nameB p y ys m True  e h i = subst (λ z → p z ≡ True) (sym (eqS m y e)) (&&-l (p y) _ h)
all-nameB p y ys m False e h i = all-name p ys m (&&-r (p y) _ h) i

-- (one of two)
or-two : ∀ (a : Bool) {b : Bool} → (a || b) ≡ True → (a ≡ True) ⊎ (b ≡ True)
or-two True  h = inj₁ refl
or-two False h = inj₂ h

not-F : ∀ {a : Bool} → not a ≡ True → a ≡ False
not-F {False} h = refl
not-F {True}  ()

T≠F : ∀ {A : Set} {a : Bool} → a ≡ True → a ≡ False → A
T≠F refl ()

module Checks (cfg cfgA : LiveCfg) (spName : String) (fitsB : Reg → Bool) where
  open Clob cfg using (clobB)

  readsB : Expr → Conv → List Arg → NameSet
  readsB t (Std ks) args = unionN (concatMap namesE (t ∷ map argVal args)) (callExtra cfgA t args)
  readsB t (Own ks) args = unionN (concatMap namesE (t ∷ map argVal args)) (unionN (lcAll cfgA) (paramsRd cfgA t args))

  laterB : Res → Res → Bool
  laterB y x = not (selfRes x) || not (memberN (regName (resReg x)) (lcOverlaps cfgA (regName (resVar y))))

  orderB : List Res → Bool
  orderB []       = True
  orderB (y ∷ ys) = (selfRes y || all (laterB y) ys) && orderB ys

  resB : Res → Bool
  resB x = memberN (regName (resVar x)) (lcOverlaps cfgA (regName (resVar x)))
        && (memberN (regName (resVar x)) (lcParts cfgA (regName (resVar x))) && fitsB (resVar x))

  callB : Expr → Conv → List Arg → List Res → Bool
  callB t c args was = memberN spName (readsB t c args) && (memberN sp0Name (readsB t c args)
                    && (all (clobB c) (map (λ x → regName (resReg x)) was) && (all resB was && orderB was)))

  stmtB : Stmt → Bool
  stmtB (Call t c args was) = callB t c args was
  stmtB (Assign r e)        = typedE e && eqW (widthOf e) (regW r)
  stmtB _                   = True

  blocksB : List Block → Bool
  blocksB = all (λ b → all stmtB (bStmts b))

module _ (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env cp) (prog : List Func)
  (selfPart : SelfPart cfg) (cfgA : LiveCfg) (k : ℕ) (rfA : RegFile cfgA)
  (okTo : ∀ ρ → RegFile.Ok rfA ρ → RegFile.Ok (RFof k) ρ) (okFrom : ∀ ρ → RegFile.Ok (RFof k) ρ → RegFile.Ok rfA ρ)
  (clobA : ∀ c → lcClobbers cfgA c ≡ lcClobbers cfg c) (partsA : ∀ x → lcParts cfgA x ≡ lcParts cfg x)
  (fitsB : Reg → Bool) (fits-ok : ∀ r → fitsB r ≡ True → RegFile.Fits rfA r) (n : ℕ) where
  open Checks cfg cfgA (regName (pSp P)) fitsB
  open CallSpecOf cfg F RFof P E prog selfPart cfgA k rfA okTo okFrom clobA partsA n using (CallFacts)
  open Steps cfgA F rfA (Prog.callsAt cfg F RFof P E prog n k) (Prog.callsAt cfg F RFof P E prog n k) using (SelfFirst; ResFacts; callReads; argNames)

  reads-is : ∀ t c args m → m ∈N readsB t c args → m ∈N callReads t c args
  reads-is t (Std ks) args m h = h
  reads-is t (Own ks) args m h = h

  sees : ∀ t c args m → m ∈N argNames t args → m ∈N callReads t c args
  sees t (Std ks) args m h = ∈-unionˡ m (argNames t args) _ h
  sees t (Own ks) args m h = ∈-unionˡ m (argNames t args) _ h

  later : ∀ y x → laterB y x ≡ True → selfRes x ≡ True → regName (resReg x) ∉N lcOverlaps cfgA (regName (resVar y))
  later y x h s = laterOr (or-two (not (selfRes x)) h)
    where
      laterOr : (not (selfRes x) ≡ True) ⊎ (not (memberN (regName (resReg x)) (lcOverlaps cfgA (regName (resVar y)))) ≡ True)
              → regName (resReg x) ∉N lcOverlaps cfgA (regName (resVar y))
      laterOr (inj₁ q) = T≠F s (not-F q)
      laterOr (inj₂ q) = not-F q

  first : ∀ y (ys : List Res) → (selfRes y ≡ True) ⊎ (all (laterB y) ys ≡ True) → selfRes y ≡ False
        → ∀ x → In x ys → selfRes x ≡ True → regName (resReg x) ∉N lcOverlaps cfgA (regName (resVar y))
  first y ys (inj₁ t) f = T≠F t f
  first y ys (inj₂ a) f x i s = later y x (all-in (laterB y) ys a i) s

  order : ∀ (was : List Res) → orderB was ≡ True → SelfFirst was
  order []       h = tt
  order (y ∷ ys) h = first y ys (or-two (selfRes y) (&&-l (selfRes y || all (laterB y) ys) _ h)) HT., order ys (&&-r (selfRes y || all (laterB y) ys) _ h)

  facts : ∀ (was : List Res) → all resB was ≡ True → orderB was ≡ True → ResFacts was
  facts was a o = record
    { rf-ov    = λ x i → &&-l (ov x) _ (all-in resB was a i)
    ; rf-part  = λ x i → &&-l (pt x) _ (&&-r (ov x) _ (all-in resB was a i))
    ; rf-order = order was o
    ; rf-fit   = λ x i → fits-ok (resVar x) (&&-r (pt x) _ (&&-r (ov x) _ (all-in resB was a i))) }
    where
      ov pt : Res → Bool
      ov x = memberN (regName (resVar x)) (lcOverlaps cfgA (regName (resVar x)))
      pt x = memberN (regName (resVar x)) (lcParts cfgA (regName (resVar x)))

  stmtB-ok : ∀ s → stmtB s ≡ True → CallFacts s
  stmtB-ok (Assign r e) h = subst (e ∶_) (eqW-sound (widthOf e) (regW r) (&&-r (typedE e) _ h)) (typedE-ok e (&&-l (typedE e) _ h))
  stmtB-ok (Call t c args was) h =
    sees t c args , reads-is t c args (regName (pSp P)) (&&-l b1 _ h) , reads-is t c args sp0Name (&&-l b2 _ h2) , (λ m i → all-name (Clob.clobB cfg c) (map (λ x → regName (resReg x)) was) m (&&-l b3 _ h3) i) , facts was (&&-l b4 _ h4) (&&-r b4 _ h4)
    where
      b1 b2 b3 b4 : Bool
      b1 = memberN (regName (pSp P)) (readsB t c args)
      b2 = memberN sp0Name (readsB t c args)
      b3 = all (Clob.clobB cfg c) (map (λ x → regName (resReg x)) was)
      b4 = all resB was
      h2 = &&-r b1 _ h
      h3 = &&-r b2 _ h2
      h4 = &&-r b3 _ h3
  stmtB-ok (Store _ _)   h = tt
  stmtB-ok Ret           h = tt
  stmtB-ok (Goto _)      h = tt
  stmtB-ok (IfGoto _ _)  h = tt
  stmtB-ok (Switch _ _)  h = tt
  stmtB-ok (Intrinsic _) h = tt
  stmtB-ok (Comment _)   h = tt
  stmtB-ok (Todo _ _)    h = tt

  blocksB-ok : ∀ (bs : List Block) → blocksB bs ≡ True → ∀ b → In b bs → ∀ s → In s (bStmts b) → CallFacts s
  blocksB-ok bs h b i s j = stmtB-ok s (all-in stmtB (bStmts b) (all-in (λ b → all stmtB (bStmts b)) bs h i) j)
