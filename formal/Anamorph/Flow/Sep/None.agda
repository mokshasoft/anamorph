-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- separate's premises (Sep.Rel's SepModel, Sep.Graph's BlockOK) where no
-- register has parts: the configuration has no views, so what the laws say
-- of one holds of none (`model`), and what is left of a function's code is
-- checked by running (`sepB`, `sepB-ok`). Of any register file whose write
-- changes its own name alone.
module Anamorph.Flow.Sep.None where

open import Haskell.Prelude using (Bool; True; False; String; Integer; all; elem; map; _&&_)
import           Haskell.Prim.Maybe as HM
import           Haskell.Prim.Tuple as HT
open import Data.Empty using (⊥)
open import Data.Integer.Base using (+_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym)

open import Anamorph.Flow.Cases using (typedE)
open import Anamorph.Flow.Cases.Typed using (typedE-ok)
open import Anamorph.Flow.Target using (lcMachine; LiveCfg)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Sem using (Floats; RegFile; mach)
open import Anamorph.Flow.Sem.FactsB using (all-in)
open import Anamorph.Flow.Sep using (SepCfg; View; lookupPart; lookupWhole; scClobbers; scMachine; viewsOf)
open import Anamorph.Flow.Sep.Graph using (module RetOKs)
open import Anamorph.Flow.Sep.Read using (module Reads)
open import Anamorph.Flow.Sep.Rel using (NonView; SepModel; _∈V_)
open import Anamorph.Flow.Sep.Stmt using (module StmtOKs)
open import Anamorph.IR.EvalI.Closed using (FloatsAgree)
open import Anamorph.IR.Expr
open import Anamorph.IR.Simplify.Typing using (&&-l; &&-r; eqW-sound)
open import Anamorph.IR.Stmt hiding (module Reads)
open import Anamorph.IR.Typing using (_∶_)
open import Anamorph.Prim.Names.Member using (In; in-here; in-there)

module NoViews (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (FO : FloatsOK cfg F)
  (wframe : ∀ r v ρ n → (n ≡ regName r → ⊥) → RegFile.write RF r v ρ n ≡ ρ n)
  (sc : SepCfg) (mi : scMachine sc ≡ lcMachine cfg) (nv : viewsOf sc ≡ [])
  (fitsB : Reg → Bool) (fits-ok : ∀ r → fitsB r ≡ True → RegFile.Fits RF r) where

  none : ∀ {v} → v ∈V viewsOf sc → ⊥
  none {v} i = no (subst (v ∈V_) nv i)
    where
      no : v ∈V [] → ⊥
      no ()

  noWhole : ∀ n → lookupWhole (viewsOf sc) n ≡ HM.Nothing
  noWhole n = subst (λ vs → lookupWhole vs n ≡ HM.Nothing) (sym nv) refl

  noPart : ∀ n → lookupPart (viewsOf sc) n ≡ HM.Nothing
  noPart n = subst (λ vs → lookupPart vs n ≡ HM.Nothing) (sym nv) refl

  nonView : ∀ n → NonView sc n
  nonView n = noWhole n , noPart n

  private
    abs : ∀ {A : Set} → ⊥ → A
    abs ()

  model : SepModel sc F cfg cfg RF RF
  model = record
    { sfl = FloatsOK.fl FO
    ; sfa = λ σ → subst (FloatsAgree (mach F σ)) (sym mi) (FloatsOK.fa FO σ)
    ; view-read = λ _ i → abs (none i)
    ; fits = λ i → abs (none i)
    ; f-fit-w = λ i → abs (none i)
    ; f-fit-p = λ i → abs (none i)
    ; f-fit = λ _ f → f
    ; f-frame = wframe
    ; o-wframe = λ _ i → abs (none i)
    ; o-pframe = λ _ i → abs (none i)
    ; o-oframe = λ r _ _ → wframe r
    ; own-write = λ _ _ _ _ _ → refl
    ; part-set = λ _ i → abs (none i)
    ; whole-uniq = λ i → abs (none i)
    ; part-uniq = λ i → abs (none i)
    ; part-whole = λ i → abs (none i)
    }

  open Reads sc F model using (WOK)
  open StmtOKs sc F model using (EOK; StmtOK)
  open RetOKs sc F model using (BlockOK; RetOK)

  wok : ∀ q → WOK q
  wok q = record { w-part = λ h → noJ (noPart (regName q)) h ; w-whole = λ h → noJ (noWhole (regName q)) h }
    where
      noJ : ∀ {A B : Set} {m : HM.Maybe A} {x : A} → m ≡ HM.Nothing → m ≡ HM.Just x → B
      noJ refl ()

  eok : ∀ e → typedE e ≡ True → EOK e
  eok e h = record { e-w = widthOf e ; e-t = typedE-ok e h ; e-wk = λ q _ → wok q }

  keepB : Conv → Res → Bool
  keepB c x = elem (regName (resReg x)) (scClobbers sc c)

  widthB : Arg → Bool
  widthB x = typedE (argVal x) && (eqW (widthOf (argVal x)) (regW (argReg x)) && fitsB (argReg x))

  sepS : Stmt → Bool
  sepS (Assign r e)      = typedE e && eqW (widthOf e) (regW r)
  sepS (Store a e)       = typedE a && typedE e
  sepS (Call t c args rs) = typedE t && (all typedE (map argVal args) && all (keepB c) rs)
  sepS _                 = True

  sepT : Term → Bool
  sepT (TRet xs) = all widthB xs
  sepT _         = True

  sepBl : Block → Bool
  sepBl b = all sepS (bStmts b) && (all typedE (termExprs (bTerm b)) && sepT (bTerm b))

  sepB : List Block → Bool
  sepB = all sepBl

  typed-as : ∀ e w → typedE e ≡ True → eqW (widthOf e) w ≡ True → e ∶ w
  typed-as e w h q = subst (e ∶_) (eqW-sound (widthOf e) w q) (typedE-ok e h)

  s-ok : ∀ s → sepS s ≡ True → StmtOK s
  s-ok (Assign r e) h = typed-as e (regW r) (&&-l (typedE e) _ h) (&&-r (typedE e) _ h) , ((λ q _ → wok q) , wok r)
  s-ok (Store a e) h = eok a (&&-l (typedE a) _ h) , eok e (&&-r (typedE a) _ h)
  s-ok (Call t c args rs) h =
      eok t (&&-l (typedE t) _ h)
    , ((λ e i → eok e (all-in typedE (map argVal args) (&&-l (all typedE (map argVal args)) _ h2) i))
    , ((λ x i → wok (resVar x) , (wok (resReg x) , all-in (keepB c) rs (&&-r (all typedE (map argVal args)) _ h2) i))
    , (λ q _ → wok q)))
    where h2 = &&-r (typedE t) _ h
  s-ok Ret           h = tt
  s-ok (Goto _)      h = tt
  s-ok (IfGoto _ _)  h = tt
  s-ok (Switch _ _)  h = tt
  s-ok (Intrinsic _) h = tt
  s-ok (Comment _)   h = tt
  s-ok (Todo _ _)    h = tt

  ret-fits : ∀ (xs : List Arg) → all widthB xs ≡ True → ∀ g → In g (map argReg xs) → RegFile.Fits RF g
  ret-fits []       h g ()
  ret-fits (x ∷ xs) h _ in-here = fits-ok (argReg x) (&&-r (eqW (widthOf (argVal x)) (regW (argReg x))) _ (&&-r (typedE (argVal x)) _ (&&-l (widthB x) _ h)))
  ret-fits (x ∷ xs) h g (in-there i) = ret-fits xs (&&-r (widthB x) _ h) g i

  t-ok : ∀ t → sepT t ≡ True → RetOK t
  t-ok (TRet xs) h =
      (λ x i → (let w = all-in widthB xs h i in
                typed-as (argVal x) (regW (argReg x)) (&&-l (typedE (argVal x)) _ w) (&&-l (eqW (widthOf (argVal x)) (regW (argReg x))) _ (&&-r (typedE (argVal x)) _ w)))
             , wok (argReg x))
    , ((λ _ _ u → abs (none u)) , ret-fits xs h)
  t-ok (TFall _)     h = tt
  t-ok (TGoto _)     h = tt
  t-ok (TIf _ _ _)   h = tt
  t-ok (TSwitch _ _) h = tt
  t-ok TEnd          h = tt

  sepB-ok : ∀ (bs : List Block) → sepB bs ≡ True → ∀ b → In b bs → BlockOK b
  sepB-ok bs h b i =
      (λ s j → s-ok s (all-in sepS (bStmts b) (&&-l (all sepS (bStmts b)) _ hb) j))
    , ((λ e j → eok e (all-in typedE (termExprs (bTerm b)) (&&-l (all typedE (termExprs (bTerm b))) _ h2) j))
      , t-ok (bTerm b) (&&-r (all typedE (termExprs (bTerm b))) _ h2))
    where
      hb = all-in sepBl bs h i
      h2 = &&-r (all sepS (bStmts b)) _ hb
