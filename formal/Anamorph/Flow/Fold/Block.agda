-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Fold, which agda2hs compiles.)
--
-- A block folded: what a block's statements do from
-- a state, goF's statements do from a state that agrees with it on
-- everything: the same calls, in the same order, to a state that agrees on
-- what is needed after the block, where the end goes alike (TermRel).
-- (In one world: the folds of a block run one after the other in the
-- output's, which FoldGraph enters once from the input's.)
module Anamorph.Flow.Fold.Block where

open import Haskell.Prelude hiding (Eq; map; _>>=_; foldr; Maybe; Just; Nothing; _,_; _×_; _,_,_)
open import Haskell.Prim using (magic)
import Haskell.Prelude as HP
import Haskell.Prim.Tuple as HT
import Haskell.Prim.Maybe as HM
open HT using () renaming (_,_ to _,ʰ_)

open import Data.List.Base using (map; foldr) renaming (_++_ to _++ˡ_)
open import Data.List.Properties using (++-assoc; ++-identityʳ)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Nat.Base using (ℕ) renaming (zero to z; suc to 1+)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (sym; cong; cong₂; trans; subst)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Typing using (bits; _∶_)
open import Anamorph.IR.Range using (range)
open import Anamorph.Fuel using (Done; Fuel; More)
open import Anamorph.Flow.Live using (anyLive)
open import Anamorph.Flow.Target using (lcCallRd; lcClobbers; lcOverlaps; LiveCfg)
open import Anamorph.Flow.Live.Sets using (Killed)
open import Anamorph.Flow.Live.Agree using (Agree; agree; ok₁; ok₂) renaming (same to agS; mem to agM)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Live.Step using (module Steps)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Eval using (SameOn)
open import Anamorph.Flow.Sem.Ends using (SameMem)
open import Anamorph.Flow.Sem.Graph
open import Anamorph.Flow.Prop using (mapStmtE; mapTerm; lengthI)
open import Anamorph.Flow.Fold
open import Anamorph.Flow.Fold.Steps
open import Anamorph.Flow.Fold.Sub using (module Sub)
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws
open import Anamorph.Prim.Names.Member using (_∈N_; In; in-here; in-there)
import Data.Integer.Base

-- ---------------------------------------------------------------------------
-- Lists

-- The statements up to the first that p holds of, and from it.
data CutR (p : Stmt → Bool) : List Stmt → List Stmt → List Stmt → Set where
  cut-nil  : CutR p [] [] []
  cut-hit  : ∀ {s ss} → p s ≡ True → CutR p (s ∷ ss) [] (s ∷ ss)
  cut-skip : ∀ {s ss b a} → p s ≡ False → CutR p ss b a → CutR p (s ∷ ss) (s ∷ b) a

CutOf : (Stmt → Bool) → List Stmt → Set
CutOf p ss = Σ (List Stmt) (λ b → Σ (List Stmt) (λ a → (cutAt p ss ≡ (b ,ʰ a)) × CutR p ss b a))

cut-step : ∀ (p : Stmt → Bool) s ss → p s ≡ True ⊎ p s ≡ False → CutOf p ss → CutOf p (s ∷ ss)
cut-step p s ss (inj₁ t) _ = [] , s ∷ ss , if-T t , cut-hit t
cut-step p s ss (inj₂ f) (b , a , eq , c) = s ∷ b , a , trans (if-F f) (cong (consFst s) eq) , cut-skip f c

cut-ok : ∀ (p : Stmt → Bool) ss → CutOf p ss
cut-ok p []       = [] , [] , refl , cut-nil
cut-ok p (s ∷ ss) = cut-step p s ss (bool (p s)) (cut-ok p ss)

cut-inb : ∀ {p ss b a s} → CutR p ss b a → In s b → In s ss
cut-inb (cut-skip f c) in-here      = in-here
cut-inb (cut-skip f c) (in-there i) = in-there (cut-inb c i)

cut-ina : ∀ {p ss b a s} → CutR p ss b a → In s a → In s ss
cut-ina cut-nil        ()
cut-ina (cut-hit h)    i = i
cut-ina (cut-skip f c) i = in-there (cut-ina c i)

in-++-there : ∀ {A : Set} {x y : A} {xs ys : List A} → In x xs ⊎ In x ys → In x (y ∷ xs) ⊎ In x ys
in-++-there (inj₁ a) = inj₁ (in-there a)
in-++-there (inj₂ b) = inj₂ b

in-++ : ∀ {A : Set} (xs ys : List A) {x : A} → In x (xs ++ ys) → In x xs ⊎ In x ys
in-++ []       ys i            = inj₂ i
in-++ (y ∷ xs) ys in-here      = inj₁ in-here
in-++ (y ∷ xs) ys (in-there i) = in-++-there (in-++ xs ys i)

-- Of the ifs the checks are made of.
if-just : ∀ {A : Set} (c : Bool) (x : HM.Maybe A) {y : A} → (if c then x else HM.Nothing) ≡ HM.Just y → (c ≡ True) × (x ≡ HM.Just y)
if-just True  x h = refl , h
if-just False x ()

just-inj : ∀ {A : Set} {x y : A} → HM.Just x ≡ HM.Just y → x ≡ y
just-inj refl = refl

and2 : ∀ (d e : Bool) → (d && e) ≡ True → (d ≡ True) × (e ≡ True)
and2 True  True  _ = refl , refl
and2 True  False ()
and2 False _     ()

and45 : ∀ (a b c d e : Bool) → (a && b && c && d && e) ≡ True → (d ≡ True) × (e ≡ True)
and45 True  True  True  d e h = and2 d e h
and45 True  True  False _ _ ()
and45 True  False _     _ _ ()
and45 False _     _     _ _ ()

-- The registers an argument list names, kept.
regs-map : ∀ (f : Expr → Expr) (xs : List Arg) → HP.map argReg (HP.map (λ a → MkArg (argReg a) (f (argVal a))) xs) ≡ HP.map argReg xs
regs-map f []       = refl
regs-map f (x ∷ xs) = cong (argReg x ∷_) (regs-map f xs)

-- The statements run one list after the other.
module Execs (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd : World) where
  open Run cfg F RF Wd

  exec-app : ∀ {σ σ′ σ″ a b e e′} → Exec σ a σ′ e → Exec σ′ b σ″ e′ → Exec σ (a ++ b) σ″ (e ++ˡ e′)
  exec-app xNil ys = ys
  exec-app {σ} {σ′} {σ″} {s ∷ a} {b} {e′ = e″} (xCons {σ′ = σ₁} {e = e₁} {e′ = e₂} x xs) ys =
    subst (Exec σ (s ∷ (a ++ b)) σ″) (sym (++-assoc e₁ e₂ e″)) (xCons x (exec-app xs ys))

  exec-cut-app : ∀ {σ σ′ a b e e′} → Exec σ a σ′ e → ExecCut σ′ b e′ → ExecCut σ (a ++ b) (e ++ˡ e′)
  exec-cut-app xNil ys = ys
  exec-cut-app {σ} {σ′} {s ∷ a} {b} {e′ = e″} (xCons {e = e₁} {e′ = e₂} x xs) ys =
    subst (ExecCut σ (s ∷ (a ++ b))) (sym (++-assoc e₁ e₂ e″)) (cThere x (exec-cut-app xs ys))

-- ---------------------------------------------------------------------------
-- The block

module FoldBlock (fc : FoldCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile (fcLive fc)) (Wd : World) (FO : FloatsOK (fcLive fc) F) where
  private
    cfg : LiveCfg
    cfg = fcLive fc
  open RegFile RF
  open Run cfg F RF Wd
  open Graph cfg F RF Wd
  open Steps cfg F RF Wd Wd using (evalS-same; evalAll-same; resRegs)
  open FoldSteps fc F RF Wd Wd FO
  open Sub fc F FO using (sub-v; sub-t)
  open Execs cfg F RF Wd

  -- The premises: each expression typed, a register written at its width.
  WOK : Stmt → Set
  WOK (Assign r e)     = e ∶ regW r
  WOK (Store _ _)      = ⊤
  WOK (Call _ (Std ks) _ was) = ∀ n → n ∈N resRegs was → Killed cfg n (lcClobbers cfg (Std ks))
  WOK (Call _ (Own _) _ _)    = ⊤
  WOK Ret              = ⊤
  WOK (Goto _)         = ⊤
  WOK (IfGoto _ _)     = ⊤
  WOK (Switch _ _)     = ⊤
  WOK (Intrinsic _)    = ⊤
  WOK (Comment _)      = ⊤
  WOK (Todo _ _)       = ⊤

  StOK : Stmt → Set
  StOK s = TypedS s × WOK s

  AllOK : List Stmt → Set
  AllOK ss = ∀ s → In s ss → StOK s

  rk-of : ∀ ss → AllOK ss → ResK ss
  rk-of ss sa g ks args was i = proj₂ (sa (Call g (Std ks) args was) i)

  TermOK : Term → Set
  TermOK t = ∀ x → In x (termExprs t) → TypedX x

  -- Where the end goes, alike: to the same block, or a return of the same
  -- registers with the same values (where the first's are defined).
  RetRel : St → St → List Arg → List Arg → Set
  RetRel σ τ xs ys = (HP.map argReg xs ≡ HP.map argReg ys)
                   × (∀ vs → evalAll σ (HP.map argVal xs) ≡ just vs → evalAll τ (HP.map argVal ys) ≡ just vs)

  data NextR (σ τ : St) : Next → Next → Set where
    nTo  : ∀ {a} → NextR σ τ (goTo a) (goTo a)
    nEnd : NextR σ τ goEnd goEnd
    nRet : ∀ {xs ys} → RetRel σ τ xs ys → NextR σ τ (goRet xs) (goRet ys)

  record TermRel (out : NameSet) (σ τ : St) (t t′ : Term) : Set where
    constructor term-rel
    field
      tr-go : ∀ {nx} → Go σ t nx → Σ Next (λ nx′ → Go τ t′ nx′ × NextR σ τ nx nx′)
      tr-ag : Agree cfg RF out σ τ
  open TermRel public

  ret-trans : ∀ {σ τ υ xs ys zs} → RetRel σ τ xs ys → RetRel τ υ ys zs → RetRel σ υ xs zs
  ret-trans (r₁ , v₁) (r₂ , v₂) = trans r₁ r₂ , (λ vs h → v₂ vs (v₁ vs h))

  next-trans : ∀ {σ τ υ a b c} → NextR σ τ a b → NextR τ υ b c → NextR σ υ a c
  next-trans nTo      nTo      = nTo
  next-trans nEnd     nEnd     = nEnd
  next-trans (nRet x) (nRet y) = nRet (ret-trans x y)

  agree-trans : ∀ {L σ τ υ} → Agree cfg RF L σ τ → Agree cfg RF L τ υ → Agree cfg RF L σ υ
  agree-trans a b = agree (λ n u → trans (agS a n u) (agS b n u)) (λ x → trans (agM a x) (agM b x)) (ok₁ a) (ok₂ b)

  go-trans2 : ∀ {σ τ υ t″ nx nx′} → NextR σ τ nx nx′ → Σ Next (λ nx″ → Go υ t″ nx″ × NextR τ υ nx′ nx″)
            → Σ Next (λ nx″ → Go υ t″ nx″ × NextR σ υ nx nx″)
  go-trans2 r (nx″ , go″ , r′) = nx″ , go″ , next-trans r r′

  go-trans : ∀ {σ τ υ t′ t″ nx} → (∀ {nx} → Go τ t′ nx → Σ Next (λ nx′ → Go υ t″ nx′ × NextR τ υ nx nx′))
           → Σ Next (λ nx′ → Go τ t′ nx′ × NextR σ τ nx nx′) → Σ Next (λ nx″ → Go υ t″ nx″ × NextR σ υ nx nx″)
  go-trans g (nx′ , go′ , r) = go-trans2 r (g go′)

  term-trans : ∀ {out σ τ υ t t′ t″} → TermRel out σ τ t t′ → TermRel out τ υ t′ t″ → TermRel out σ υ t t″
  term-trans {σ = σ} {τ} {υ} {t′ = t′} {t″} (term-rel g₁ a₁) (term-rel g₂ a₂) =
    term-rel (λ go → go-trans {σ} {τ} {υ} {t′} {t″} g₂ (g₁ go)) (agree-trans a₁ a₂)

  -- -------------------------------------------------------------------------
  -- The end, unchanged

  end-c : ∀ t out {σ τ} (c : Expr) → (∀ n → n ∈N namesE c → n ∈N termNames t) → EndAg t out σ τ → evalS σ c ≡ evalS τ c
  end-c t out c h ag = evalS-same c (λ n u → agS ag n (∈-unionˡ n (termNames t) out (h n u))) (agM ag)

  one-n : ∀ (c : Expr) n → n ∈N namesE c → n ∈N (namesE c ++ [])
  one-n c n u = ∈-unionˡ n (namesE c) [] u

  end-go : ∀ {out σ τ} t {nx} → EndAg t out σ τ → Go σ t nx → Σ Next (λ nx′ → Go τ t nx′ × NextR σ τ nx nx′)
  end-go {out} (TRet xs) ag gRet =
    goRet xs , gRet ,
    nRet (refl , λ vs h → trans (sym (evalAll-same (HP.map argVal xs) (λ n u → agS ag n (∈-unionˡ n (termNames (TRet xs)) out u)) (agM ag))) h)
  end-go {out} TEnd ag gEnd = goEnd , gEnd , nEnd
  end-go (TFall n) ag gFall = goTo n , gFall , nTo
  end-go (TGoto g) ag gGoto = goTo g , gGoto , nTo
  end-go {out} (TIf c g n) ag (gIfT h) = goTo g , gIfT (trans (sym (end-c (TIf c g n) out c (one-n c) ag)) h) , nTo
  end-go {out} (TIf c g n) ag (gIfF h) = goTo n , gIfF (trans (sym (end-c (TIf c g n) out c (one-n c) ag)) h) , nTo
  end-go {out} (TSwitch e ts) ag (gSw {a = a} h k) = goTo a , gSw (trans (sym (end-c (TSwitch e ts) out e (one-n e) ag)) h) k , nTo

  end-rel : ∀ {out σ τ} t → EndAg t out σ τ → TermRel out σ τ t t
  end-rel {out} t ag =
    term-rel (end-go t ag) (agree (λ n u → agS ag n (∈-unionʳ n (termNames t) out u)) (agM ag) (ok₁ ag) (ok₂ ag))

  same-rel : ∀ {out σ τ} t → Same σ τ → TermRel out σ τ t t
  same-rel {out} t S = end-rel t (same-end t out S)

  -- -------------------------------------------------------------------------
  -- The end, folded

  -- An expression of a list that reads only r of what overlaps it, at its
  -- width: folded, its value.
  xs-v : ∀ {r e v σ τ} → Mid r e v σ τ → e ∶ regW r → (xs : List Expr)
       → onlyR fc (regName r) (concatMap namesE xs) ≡ True → widthsAt r xs ≡ True
       → ∀ {x y} → In x xs → TypedX x → evalS σ x ≡ just y → evalS τ (subF fc r e x) ≡ just y
  xs-v {r} {e} M te xs on wd {x} i tx h =
    sub-v r e x te (proj₂ tx) (m-e M) (m-r M) (wk-gen r x xs wd i) (ag-gen x xs on i (m-off M)) (o-mem (m-off M)) h

  out-off : ∀ {rn out σ τ} → anyLive out (ovs fc rn) ≡ False → Off rn σ τ → Agree cfg RF out σ τ
  out-off {rn} {out} l O =
    agree (λ n u → o-regs O n (λ o → T≢F u (any-F-∈ (λ x → memberN x out) (ovs fc rn) n l o))) (o-mem O) (o-ok₁ O) (o-ok₂ O)

  term-go : ∀ {r e v σ τ} t → Mid r e v σ τ → e ∶ regW r
          → onlyR fc (regName r) (termNames t) ≡ True → widthsAt r (termExprs t) ≡ True → TermOK t
          → ∀ {nx} → Go σ t nx → Σ Next (λ nx′ → Go τ (mapTerm (subF fc r e) t) nx′ × NextR σ τ nx nx′)
  term-go {r} {e} {σ = σ} {τ} (TRet xs) M te on wd ty gRet =
    goRet (HP.map (λ a → MkArg (argReg a) (subF fc r e (argVal a))) xs) , gRet ,
    nRet (sym (regs-map (subF fc r e) xs) ,
          λ vs h → args-v (subF fc r e) σ τ xs vs
                     (λ a i y ha → xs-v M te (HP.map argVal xs) on wd (in-map argVal a xs i) (ty (argVal a) (in-map argVal a xs i)) ha) h)
  term-go TEnd M te on wd ty gEnd = goEnd , gEnd , nEnd
  term-go (TFall n) M te on wd ty gFall = goTo n , gFall , nTo
  term-go (TGoto g) M te on wd ty gGoto = goTo g , gGoto , nTo
  term-go (TIf c g n) M te on wd ty (gIfT h) = goTo g , gIfT (xs-v M te (c ∷ []) on wd in-here (ty c in-here) h) , nTo
  term-go (TIf c g n) M te on wd ty (gIfF h) = goTo n , gIfF (xs-v M te (c ∷ []) on wd in-here (ty c in-here) h) , nTo
  term-go (TSwitch x ts) M te on wd ty (gSw {a = a} h k) = goTo a , gSw (xs-v M te (x ∷ []) on wd in-here (ty x in-here) h) k , nTo

  term-fold2 : ∀ {r e v σ τ out} t → Mid r e v σ τ → e ∶ regW r
             → (onlyR fc (regName r) (termNames t) ≡ True) × (widthsAt r (termExprs t) ≡ True)
             → anyLive out (ovs fc (regName r)) ≡ False → TermOK t → TermRel out σ τ t (mapTerm (subF fc r e) t)
  term-fold2 t M te (on , wd) l ty = term-rel (term-go t M te on wd ty) (out-off l (m-off M))

  term-fold : ∀ {r e v σ τ out} t → Mid r e v σ τ → e ∶ regW r → termOK fc r t ≡ True
            → anyLive out (ovs fc (regName r)) ≡ False → TermOK t → TermRel out σ τ t (mapTerm (subF fc r e) t)
  term-fold {r} t M te ok l ty =
    term-fold2 t M te (and45 (lengthI (filter (λ n → n == regName r) (termNames t)) == 1)
                             (not (any (λ x → not (x == regName r) && elem x (ovs fc (regName r))) (termNames t)))
                             (elem (regName r) (ovs fc (regName r))) (onlyR fc (regName r) (termNames t)) (widthsAt r (termExprs t)) ok)
               l ty

  -- -------------------------------------------------------------------------
  -- From the write to the use

  -- The write left out, from states that agree.
  drop-mid-S : ∀ {σ τ} r e v → e ∶ regW r → evalS σ e ≡ just v → Fits r → Same σ τ → Mid r e v (setReg r v σ) τ
  drop-mid-S {σ} {τ} r e v te h f S =
    mid (off (λ n no → trans (frame r v (regs σ) n (¬∈→∉ n (lcOverlaps cfg (regName r)) no)) (s-regs S n))
             (s-mem S) (write-ok r v (regs σ) (s-ok₁ S)) (s-ok₂ S))
        (trans (sym (same-ev S e)) h)
        (write-read r v (regs σ) (s-ok₁ S) f (range (mach F σ) te h))

  record MidR (r : Reg) (e : Expr) (v : ℕ) (τ : St) (b a : List Stmt) (σ′ : St) (ev : List Event) : Set where
    constructor mid-r
    field
      σa  : St
      τa  : St
      ev₁ : List Event
      ev₂ : List Event
      xb  : Exec τ b τa ev₁
      ma  : Mid r e v σa τa
      xa  : Exec σa a σ′ ev₂
      evs : ev ≡ ev₁ ++ˡ ev₂

  mid-cons : ∀ {r e v τ τ₁ s b a σ′ e₁ ev} → Exec1 τ s τ₁ e₁ → MidR r e v τ₁ b a σ′ ev → MidR r e v τ (s ∷ b) a σ′ (e₁ ++ˡ ev)
  mid-cons {e₁ = e₁} x (mid-r σa τa ev₁ ev₂ xb ma xa evs) =
    mid-r σa τa (e₁ ++ˡ ev₁) ev₂ (xCons x xb) ma xa (trans (cong (e₁ ++ˡ_) evs) (sym (++-assoc e₁ ev₁ ev₂)))

  mid-skip : ∀ {r e v τ s b a σ₁ σ′ e₁ e₂} → (∀ {τ₁} → Mid r e v σ₁ τ₁ → MidR r e v τ₁ b a σ′ e₂)
           → Σ St (λ τ₁ → Exec1 τ s τ₁ e₁ × Mid r e v σ₁ τ₁) → MidR r e v τ (s ∷ b) a σ′ (e₁ ++ˡ e₂)
  mid-skip k (τ₁ , x′ , M′) = mid-cons x′ (k M′)

  mid-walk : ∀ {r e v} ss b a → CutR (readsR fc (regName r)) ss b a → all (okMid fc r e) b ≡ True
           → ∀ {σ τ σ′ ev} → Mid r e v σ τ → Exec σ ss σ′ ev → MidR r e v τ b a σ′ ev
  mid-walk [] [] [] cut-nil ok {σ} {τ} M xNil = mid-r σ τ [] [] xNil M xNil refl
  mid-walk (s ∷ ss) [] (s ∷ ss) (cut-hit h) ok {σ} {τ} M x = mid-r σ τ [] _ xNil M x refl
  mid-walk {r} {e} (s ∷ ss) (s ∷ b) a (cut-skip f c) ok M (xCons x xs) =
    mid-skip (λ M′ → mid-walk ss b a c (proj₂ (and2 (okMid fc r e s) (all (okMid fc r e) b) ok)) M′ xs)
             (mid-step (proj₁ (and2 (okMid fc r e s) (all (okMid fc r e) b) ok)) f M x)

  -- -------------------------------------------------------------------------
  -- The use, then to the end

  use-k1 : FoldWorld → ∀ {rn} out rest′ t {τ u σ₁ σ′ e₁ e₂} → walkDead fc out rn rest′ t ≡ True → ResK rest′
         → Σ St (λ τ₁ → Exec1 τ u τ₁ e₁ × Off rn σ₁ τ₁) → Exec σ₁ rest′ σ′ e₂ → WalkR t out τ (u ∷ rest′) σ′ (e₁ ++ˡ e₂)
  use-k1 W out rest′ t h rk (τ₁ , x′ , O) xs = walk-cons t out x′ (walk W out rest′ t h rk O xs)

  use-ka : FoldWorld → ∀ {rn} out rest′ t {τ u σ₁ σ′ e₁ e₂} (w : Reg) → ResK rest′
         → (fullW fc rn w ≡ True) ⊎ ((fullW fc rn w ≡ False) × (walkDead fc out rn rest′ t ≡ True))
         → Σ St (λ τ₁ → Exec1 τ u τ₁ e₁ × (Off rn σ₁ τ₁ × (fullW fc rn w ≡ True → Same σ₁ τ₁)))
         → Exec σ₁ rest′ σ′ e₂ → WalkR t out τ (u ∷ rest′) σ′ (e₁ ++ˡ e₂)
  use-ka W out rest′ t w rk (inj₁ fw) (τ₁ , x′ , O , fs) xs = walk-same W t out x′ (fs fw) xs
  use-ka W out rest′ t w rk (inj₂ (_ , h)) (τ₁ , x′ , O , fs) xs = walk-cons t out x′ (walk W out rest′ t h rk O xs)

  use-sim : FoldWorld → ∀ {r e v} out u rest′ t {σ τ σ′ ev} → Mid r e v σ τ → e ∶ regW r
          → useOK fc r e u ≡ True → deadAfter fc out (regName r) u rest′ t ≡ True → TypedS u → ResK (u ∷ rest′)
          → Exec σ (u ∷ rest′) σ′ ev → WalkR t out τ (mapStmtE (subF fc r e) u ∷ rest′) σ′ ev
  use-sim W {r} {e} out (Assign w x) rest′ t M te uok h ty rk (xCons x₁ xs) =
    use-ka W out rest′ t w (rk-tail rk) (ifT (fullW fc (regName r) w) (walkDead fc out (regName r) rest′ t) h)
           (use-assign M te (facts r e (Assign w x) uok) ty x₁) xs
  use-sim W {r} {e} out (Store a x) rest′ t M te uok h ty rk (xCons x₁ xs) =
    use-k1 W out rest′ t h (rk-tail rk) (use-store M te (facts r e (Store a x) uok) ty x₁) xs
  use-sim W {r} {e} out (Call g (Std ks) args was) rest′ t M te uok h ty rk (xCons x₁ xs) =
    use-k1 W out rest′ t h (rk-tail rk) (use-call W (rk-call rk) M te (facts r e (Call g (Std ks) args was) uok) ty x₁) xs
  use-sim W {r} {e} out (Call g (Own ks) args was) rest′ t M te uok h ty rk x =
    magic (T≢F (f-call (facts r e (Call g (Own ks) args was) uok)) refl)
  use-sim W out Ret rest′ t M te uok h ty rk (xCons () xs)
  use-sim W out (Goto _) rest′ t M te uok h ty rk (xCons () xs)
  use-sim W out (IfGoto _ _) rest′ t M te uok h ty rk (xCons () xs)
  use-sim W out (Switch _ _) rest′ t M te uok h ty rk (xCons () xs)
  use-sim W out (Todo _ _) rest′ t M te uok h ty rk (xCons () xs)
  use-sim W out (Intrinsic _) rest′ t M te uok () ty rk x
  use-sim W out (Comment _) rest′ t M te uok () ty rk x

  -- -------------------------------------------------------------------------
  -- One fold

  FoldR : NameSet → St → List Event → St → Term → (List Stmt HT.× Term) → Set
  FoldR out τ ev σ′ t p = Σ St (λ τ′ → Exec τ (HT.fst p) τ′ ev × TermRel out σ′ τ′ t (HT.snd p))

  use-fin : ∀ {out τ τa b ys σ′ t ev ev₁ ev₂} → Exec τ b τa ev₁ → ev ≡ ev₁ ++ˡ ev₂
          → WalkR t out τa ys σ′ ev₂ → FoldR out τ ev σ′ t ((b ++ ys) ,ʰ t)
  use-fin {τ = τ} {b = b} {ys} {t = t} xb evs (τ′ , xu , ea) = τ′ , subst (Exec τ (b ++ ys) τ′) (sym evs) (exec-app xb xu) , end-rel t ea

  fold-end : ∀ {r e v out} t b {τ τa σ′ ev ev₁ p} → Exec τ b τa ev₁ → ev ≡ ev₁ ++ˡ [] → Mid r e v σ′ τa → e ∶ regW r → TermOK t
           → ((termOK fc r t && not (anyLive out (ovs fc (regName r)))
                && fcInOrder fc e (HP.map single (termExprs (mapTerm (subF fc r e) t)))) ≡ True)
             × (HM.Just (b ,ʰ mapTerm (subF fc r e) t) ≡ HM.Just p)
           → FoldR out τ ev σ′ t p
  fold-end {r} {e} {out = out} t b {τ} {τa} {σ′} {ev} {ev₁} xb evs ma te ty (c , j) =
    subst (FoldR out τ ev σ′ t) (just-inj j)
      (τa , subst (Exec τ b τa) (sym (trans evs (++-identityʳ ev₁))) xb ,
       term-fold t ma te
         (proj₁ (and3 (termOK fc r t) (not (anyLive out (ovs fc (regName r))))
                      (fcInOrder fc e (HP.map single (termExprs (mapTerm (subF fc r e) t)))) c))
         (not-T (proj₁ (proj₂ (and3 (termOK fc r t) (not (anyLive out (ovs fc (regName r))))
                                    (fcInOrder fc e (HP.map single (termExprs (mapTerm (subF fc r e) t)))) c))))
         ty)

  fold-use : FoldWorld → ∀ {r e v out} t b u rest′ {τ τa σa σ′ ev ev₁ ev₂ p} → Exec τ b τa ev₁ → ev ≡ ev₁ ++ˡ ev₂
           → Mid r e v σa τa → Exec σa (u ∷ rest′) σ′ ev₂ → e ∶ regW r → AllOK (u ∷ rest′)
           → ((useOK fc r e u && deadAfter fc out (regName r) u rest′ t
                && fcInOrder fc e (HP.map single (stmtExprs (mapStmtE (subF fc r e) u)))) ≡ True)
             × (HM.Just ((b ++ (mapStmtE (subF fc r e) u ∷ rest′)) ,ʰ t) ≡ HM.Just p)
           → FoldR out τ ev σ′ t p
  fold-use W {r} {e} {out = out} t b u rest′ {τ} {σ′ = σ′} {ev} xb evs ma xa te sa (c , j) =
    subst (FoldR out τ ev σ′ t) (just-inj j)
      (use-fin xb evs
        (use-sim W out u rest′ t ma te
          (proj₁ (and3 (useOK fc r e u) (deadAfter fc out (regName r) u rest′ t)
                       (fcInOrder fc e (HP.map single (stmtExprs (mapStmtE (subF fc r e) u)))) c))
          (proj₁ (proj₂ (and3 (useOK fc r e u) (deadAfter fc out (regName r) u rest′ t)
                              (fcInOrder fc e (HP.map single (stmtExprs (mapStmtE (subF fc r e) u)))) c)))
          (proj₁ (sa u in-here)) (rk-of (u ∷ rest′) sa) xa))

  fold-after : FoldWorld → ∀ out r e b a t {v p τ σ′ ev} → afterFold fc out r e b a t ≡ HM.Just p → e ∶ regW r
             → (∀ s → In s a → StOK s) → TermOK t → MidR r e v τ b a σ′ ev → FoldR out τ ev σ′ t p
  fold-after W out r e b [] t af te sa ty (mid-r σa τa ev₁ ev₂ xb ma xNil evs) =
    fold-end t b xb evs ma te ty
      (if-just (termOK fc r t && not (anyLive out (ovs fc (regName r)))
                  && fcInOrder fc e (HP.map single (termExprs (mapTerm (subF fc r e) t))))
               (HM.Just (b ,ʰ mapTerm (subF fc r e) t)) af)
  fold-after W out r e b (u ∷ rest′) t af te sa ty (mid-r σa τa ev₁ ev₂ xb ma xa evs) =
    fold-use W t b u rest′ xb evs ma xa te sa
      (if-just (useOK fc r e u && deadAfter fc out (regName r) u rest′ t
                  && fcInOrder fc e (HP.map single (stmtExprs (mapStmtE (subF fc r e) u))))
               (HM.Just ((b ++ (mapStmtE (subF fc r e) u ∷ rest′)) ,ʰ t)) af)

  fold-cut2 : FoldWorld → ∀ out r e rest t b a → CutR (readsR fc (regName r)) rest b a → {p : List Stmt HT.× Term} → ∀ {v σ τ σ′ ev}
            → e ∶ regW r → AllOK rest → TermOK t → Same σ τ → evalS σ e ≡ just v → Fits r → Exec (setReg r v σ) rest σ′ ev
            → (all (okMid fc r e) b ≡ True) × (afterFold fc out r e b a t ≡ HM.Just p) → FoldR out τ ev σ′ t p
  fold-cut2 W out r e rest t b a c {v = v} te ar ty S hv f xs (okb , af) =
    fold-after W out r e b a t af te (λ s i → ar s (cut-ina c i)) ty (mid-walk rest b a c okb (drop-mid-S r e v te hv f S) xs)

  fold-cut : FoldWorld → ∀ out r e rest t {p v σ τ σ′ ev} → tryFold fc out r e rest t ≡ HM.Just p → e ∶ regW r
           → AllOK rest → TermOK t → Same σ τ → evalS σ e ≡ just v → Fits r → Exec (setReg r v σ) rest σ′ ev
           → CutOf (readsR fc (regName r)) rest → FoldR out τ ev σ′ t p
  fold-cut W out r e rest t {v = v} h te ar ty S hv f xs (b , a , eq , c) =
    fold-cut2 W out r e rest t b a c te ar ty S hv f xs
      (if-just (all (okMid fc r e) b) (afterFold fc out r e b a t) (trans (cong (λ q → foldCut fc out r e q t) (sym eq)) h))

  fold-sim : FoldWorld → ∀ out r e rest t {p} → tryFold fc out r e rest t ≡ HM.Just p → e ∶ regW r
           → AllOK rest → TermOK t → ∀ {σ τ σ′ ev} → Same σ τ → Exec σ (Assign r e ∷ rest) σ′ ev → FoldR out τ ev σ′ t p
  fold-sim W out r e rest t h te ar ty S (xCons (xAssign hv f) xs) =
    fold-cut W out r e rest t h te ar ty S hv f xs (cut-ok (readsR fc (regName r)) rest)

  -- -------------------------------------------------------------------------
  -- One fold, the run cut inside a call

  FoldC : St → List Event → (List Stmt HT.× Term) → Set
  FoldC τ ev p = ExecCut τ (HT.fst p) ev

  -- Before r's use no call is (okMid), so none is cut.
  mid-call : ∀ {r e t c args rs} → okMid fc r e (Call t c args rs) ≡ True → ∀ {A : Set} → A
  mid-call ()

  mid-nocut : ∀ {r e σ s ev} → okMid fc r e s ≡ True → Cut1 σ s ev → ∀ {A : Set} → A
  mid-nocut {r} {e} ok (xCallCut {t = t} {c} {args} {rs} ht hs k) = mid-call {r} {e} {t} {c} {args} {rs} ok

  record MidC (r : Reg) (e : Expr) (v : ℕ) (τ : St) (b a : List Stmt) (ev : List Event) : Set where
    constructor mid-c
    field
      cσa  : St
      cτa  : St
      cev₁ : List Event
      cev₂ : List Event
      cxb  : Exec τ b cτa cev₁
      cma  : Mid r e v cσa cτa
      cxa  : ExecCut cσa a cev₂
      cevs : ev ≡ cev₁ ++ˡ cev₂

  midc-cons : ∀ {r e v τ τ₁ s b a e₁ ev} → Exec1 τ s τ₁ e₁ → MidC r e v τ₁ b a ev → MidC r e v τ (s ∷ b) a (e₁ ++ˡ ev)
  midc-cons {e₁ = e₁} x (mid-c σa τa ev₁ ev₂ xb ma xa evs) =
    mid-c σa τa (e₁ ++ˡ ev₁) ev₂ (xCons x xb) ma xa (trans (cong (e₁ ++ˡ_) evs) (sym (++-assoc e₁ ev₁ ev₂)))

  midc-skip : ∀ {r e v τ s b a σ₁ e₁ e₂} → (∀ {τ₁} → Mid r e v σ₁ τ₁ → MidC r e v τ₁ b a e₂)
            → Σ St (λ τ₁ → Exec1 τ s τ₁ e₁ × Mid r e v σ₁ τ₁) → MidC r e v τ (s ∷ b) a (e₁ ++ˡ e₂)
  midc-skip k (τ₁ , x′ , M′) = midc-cons x′ (k M′)

  mid-walk-cut : ∀ {r e v} ss b a → CutR (readsR fc (regName r)) ss b a → all (okMid fc r e) b ≡ True
               → ∀ {σ τ ev} → Mid r e v σ τ → ExecCut σ ss ev → MidC r e v τ b a ev
  mid-walk-cut [] [] [] cut-nil ok M ()
  mid-walk-cut (s ∷ ss) [] (s ∷ ss) (cut-hit h) ok {σ} {τ} M c = mid-c σ τ [] _ xNil M c refl
  mid-walk-cut {r} {e} (s ∷ ss) (s ∷ b) a (cut-skip f c) ok M (cHere k) =
    mid-nocut (proj₁ (and2 (okMid fc r e s) (all (okMid fc r e) b) ok)) k
  mid-walk-cut {r} {e} (s ∷ ss) (s ∷ b) a (cut-skip f c) ok M (cThere x xs) =
    midc-skip (λ M′ → mid-walk-cut ss b a c (proj₂ (and2 (okMid fc r e s) (all (okMid fc r e) b) ok)) M′ xs)
              (mid-step (proj₁ (and2 (okMid fc r e s) (all (okMid fc r e) b) ok)) f M x)

  use-k1-cut : FoldWorld → ∀ {rn} out rest′ t {τ u σ₁ e₁ e₂} → walkDead fc out rn rest′ t ≡ True → ResK rest′
             → Σ St (λ τ₁ → Exec1 τ u τ₁ e₁ × Off rn σ₁ τ₁) → ExecCut σ₁ rest′ e₂ → ExecCut τ (u ∷ rest′) (e₁ ++ˡ e₂)
  use-k1-cut W out rest′ t h rk (τ₁ , x′ , O) xs = cThere x′ (walk-cut W out rest′ t h rk O xs)

  use-ka-cut : FoldWorld → ∀ {rn} out rest′ t {τ u σ₁ e₁ e₂} (w : Reg) → ResK rest′
             → (fullW fc rn w ≡ True) ⊎ ((fullW fc rn w ≡ False) × (walkDead fc out rn rest′ t ≡ True))
             → Σ St (λ τ₁ → Exec1 τ u τ₁ e₁ × (Off rn σ₁ τ₁ × (fullW fc rn w ≡ True → Same σ₁ τ₁)))
             → ExecCut σ₁ rest′ e₂ → ExecCut τ (u ∷ rest′) (e₁ ++ˡ e₂)
  use-ka-cut W out rest′ t w rk (inj₁ fw) (τ₁ , x′ , O , fs) xs = cThere x′ (cut-same W (fs fw) xs)
  use-ka-cut W out rest′ t w rk (inj₂ (_ , h)) (τ₁ , x′ , O , fs) xs = cThere x′ (walk-cut W out rest′ t h rk O xs)

  use-cut : FoldWorld → ∀ {r e v} out u rest′ t {σ τ ev} → Mid r e v σ τ → e ∶ regW r
          → useOK fc r e u ≡ True → deadAfter fc out (regName r) u rest′ t ≡ True → TypedS u → ResK (u ∷ rest′)
          → ExecCut σ (u ∷ rest′) ev → ExecCut τ (mapStmtE (subF fc r e) u ∷ rest′) ev
  use-cut W {r} {e} out (Assign w x) rest′ t M te uok h ty rk (cThere x₁ xs) =
    use-ka-cut W out rest′ t w (rk-tail rk) (ifT (fullW fc (regName r) w) (walkDead fc out (regName r) rest′ t) h)
               (use-assign M te (facts r e (Assign w x) uok) ty x₁) xs
  use-cut W out (Assign w x) rest′ t M te uok h ty rk (cHere ())
  use-cut W {r} {e} out (Store a x) rest′ t M te uok h ty rk (cThere x₁ xs) =
    use-k1-cut W out rest′ t h (rk-tail rk) (use-store M te (facts r e (Store a x) uok) ty x₁) xs
  use-cut W out (Store a x) rest′ t M te uok h ty rk (cHere ())
  use-cut W {r} {e} out (Call g (Std ks) args was) rest′ t M te uok h ty rk (cThere x₁ xs) =
    use-k1-cut W out rest′ t h (rk-tail rk) (use-call W (rk-call rk) M te (facts r e (Call g (Std ks) args was) uok) ty x₁) xs
  use-cut W {r} {e} out (Call g (Std ks) args was) rest′ t M te uok h ty rk (cHere k) =
    cHere (use-call-cut W M te (facts r e (Call g (Std ks) args was) uok) ty k)
  use-cut W {r} {e} out (Call g (Own ks) args was) rest′ t M te uok h ty rk x =
    magic (T≢F (f-call (facts r e (Call g (Own ks) args was) uok)) refl)
  use-cut W out Ret rest′ t M te uok h ty rk (cHere ())
  use-cut W out Ret rest′ t M te uok h ty rk (cThere () xs)
  use-cut W out (Goto _) rest′ t M te uok h ty rk (cHere ())
  use-cut W out (Goto _) rest′ t M te uok h ty rk (cThere () xs)
  use-cut W out (IfGoto _ _) rest′ t M te uok h ty rk (cHere ())
  use-cut W out (IfGoto _ _) rest′ t M te uok h ty rk (cThere () xs)
  use-cut W out (Switch _ _) rest′ t M te uok h ty rk (cHere ())
  use-cut W out (Switch _ _) rest′ t M te uok h ty rk (cThere () xs)
  use-cut W out (Todo _ _) rest′ t M te uok h ty rk (cHere ())
  use-cut W out (Todo _ _) rest′ t M te uok h ty rk (cThere () xs)
  use-cut W out (Intrinsic _) rest′ t M te uok () ty rk x
  use-cut W out (Comment _) rest′ t M te uok () ty rk x

  use-fin-cut : ∀ {τ τa b ys ev ev₁ ev₂} → Exec τ b τa ev₁ → ev ≡ ev₁ ++ˡ ev₂ → ExecCut τa ys ev₂ → ExecCut τ (b ++ ys) ev
  use-fin-cut {τ = τ} {b = b} {ys} xb evs xu = subst (ExecCut τ (b ++ ys)) (sym evs) (exec-cut-app xb xu)

  fold-use-cut : FoldWorld → ∀ {r e v out} t b u rest′ {τ τa σa ev ev₁ ev₂ p} → Exec τ b τa ev₁ → ev ≡ ev₁ ++ˡ ev₂
               → Mid r e v σa τa → ExecCut σa (u ∷ rest′) ev₂ → e ∶ regW r → AllOK (u ∷ rest′)
               → ((useOK fc r e u && deadAfter fc out (regName r) u rest′ t
                    && fcInOrder fc e (HP.map single (stmtExprs (mapStmtE (subF fc r e) u)))) ≡ True)
                 × (HM.Just ((b ++ (mapStmtE (subF fc r e) u ∷ rest′)) ,ʰ t) ≡ HM.Just p)
               → FoldC τ ev p
  fold-use-cut W {r} {e} {out = out} t b u rest′ {τ} {ev = ev} xb evs ma xa te sa (c , j) =
    subst (FoldC τ ev) (just-inj j)
      (use-fin-cut xb evs
        (use-cut W out u rest′ t ma te
          (proj₁ (and3 (useOK fc r e u) (deadAfter fc out (regName r) u rest′ t)
                       (fcInOrder fc e (HP.map single (stmtExprs (mapStmtE (subF fc r e) u)))) c))
          (proj₁ (proj₂ (and3 (useOK fc r e u) (deadAfter fc out (regName r) u rest′ t)
                              (fcInOrder fc e (HP.map single (stmtExprs (mapStmtE (subF fc r e) u)))) c)))
          (proj₁ (sa u in-here)) (rk-of (u ∷ rest′) sa) xa))

  fold-after-cut : FoldWorld → ∀ out r e b a t {v p τ ev} → afterFold fc out r e b a t ≡ HM.Just p → e ∶ regW r
                 → (∀ s → In s a → StOK s) → TermOK t → MidC r e v τ b a ev → FoldC τ ev p
  fold-after-cut W out r e b [] t af te sa ty (mid-c σa τa ev₁ ev₂ xb ma () evs)
  fold-after-cut W out r e b (u ∷ rest′) t af te sa ty (mid-c σa τa ev₁ ev₂ xb ma xa evs) =
    fold-use-cut W t b u rest′ xb evs ma xa te sa
      (if-just (useOK fc r e u && deadAfter fc out (regName r) u rest′ t
                  && fcInOrder fc e (HP.map single (stmtExprs (mapStmtE (subF fc r e) u))))
               (HM.Just ((b ++ (mapStmtE (subF fc r e) u ∷ rest′)) ,ʰ t)) af)

  fold-cut2-c : FoldWorld → ∀ out r e rest t b a → CutR (readsR fc (regName r)) rest b a → {p : List Stmt HT.× Term} → ∀ {v σ τ ev}
              → e ∶ regW r → AllOK rest → TermOK t → Same σ τ → evalS σ e ≡ just v → Fits r → ExecCut (setReg r v σ) rest ev
              → (all (okMid fc r e) b ≡ True) × (afterFold fc out r e b a t ≡ HM.Just p) → FoldC τ ev p
  fold-cut2-c W out r e rest t b a c {v = v} te ar ty S hv f xs (okb , af) =
    fold-after-cut W out r e b a t af te (λ s i → ar s (cut-ina c i)) ty (mid-walk-cut rest b a c okb (drop-mid-S r e v te hv f S) xs)

  fold-cut-c : FoldWorld → ∀ out r e rest t {p v σ τ ev} → tryFold fc out r e rest t ≡ HM.Just p → e ∶ regW r
             → AllOK rest → TermOK t → Same σ τ → evalS σ e ≡ just v → Fits r → ExecCut (setReg r v σ) rest ev
             → CutOf (readsR fc (regName r)) rest → FoldC τ ev p
  fold-cut-c W out r e rest t {v = v} h te ar ty S hv f xs (b , a , eq , c) =
    fold-cut2-c W out r e rest t b a c te ar ty S hv f xs
      (if-just (all (okMid fc r e) b) (afterFold fc out r e b a t) (trans (cong (λ q → foldCut fc out r e q t) (sym eq)) h))

  fold-sim-cut : FoldWorld → ∀ out r e rest t {p} → tryFold fc out r e rest t ≡ HM.Just p → e ∶ regW r
               → AllOK rest → TermOK t → ∀ {σ τ ev} → Same σ τ → ExecCut σ (Assign r e ∷ rest) ev → FoldC τ ev p
  fold-sim-cut W out r e rest t h te ar ty S (cThere (xAssign hv f) xs) =
    fold-cut-c W out r e rest t h te ar ty S hv f xs (cut-ok (readsR fc (regName r)) rest)
  fold-sim-cut W out r e rest t h te ar ty S (cHere ())

  -- -------------------------------------------------------------------------
  -- What a fold gives is typed

  -- (any state: the typing of what the simplifier gives)
  σ₀ : St
  σ₀ = st (λ _ → Data.Integer.Base.+_ 0) (λ _ → Data.Integer.Base.+_ 0)

  args-lift : ∀ (f : Expr → Expr) (a : Arg) (as : List Arg) {x′}
            → Σ Expr (λ x → In x (HP.map argVal as) × (x′ ≡ f x)) → Σ Expr (λ x → In x (HP.map argVal (a ∷ as)) × (x′ ≡ f x))
  args-lift f a as (x , i , q) = x , in-there i , q

  in-args : ∀ (f : Expr → Expr) (args : List Arg) {x′} → In x′ (HP.map argVal (HP.map (λ a → MkArg (argReg a) (f (argVal a))) args))
          → Σ Expr (λ x → In x (HP.map argVal args) × (x′ ≡ f x))
  in-args f []       ()
  in-args f (a ∷ as) in-here      = argVal a , in-here , refl
  in-args f (a ∷ as) (in-there i) = args-lift f a as (in-args f as i)

  call-lift : ∀ (f : Expr → Expr) (g : Expr) (args : List Arg) {x′}
            → Σ Expr (λ x → In x (HP.map argVal args) × (x′ ≡ f x)) → Σ Expr (λ x → In x (g ∷ HP.map argVal args) × (x′ ≡ f x))
  call-lift f g args (x , i , q) = x , in-there i , q

  in-mapS : ∀ (f : Expr → Expr) u {x′} → In x′ (stmtExprs (mapStmtE f u)) → Σ Expr (λ x → In x (stmtExprs u) × (x′ ≡ f x))
  in-mapS f (Assign w x) in-here = x , in-here , refl
  in-mapS f (Assign w x) (in-there ())
  in-mapS f (Store a x) in-here = a , in-here , refl
  in-mapS f (Store a x) (in-there in-here) = x , in-there in-here , refl
  in-mapS f (Store a x) (in-there (in-there ()))
  in-mapS f (Call g c args was) in-here = g , in-here , refl
  in-mapS f (Call g c args was) (in-there i) = call-lift f g args (in-args f args i)
  in-mapS f (IfGoto c g) in-here = c , in-here , refl
  in-mapS f (IfGoto c g) (in-there ())
  in-mapS f (Switch x ts) in-here = x , in-here , refl
  in-mapS f (Switch x ts) (in-there ())
  in-mapS f Ret ()
  in-mapS f (Goto _) ()
  in-mapS f (Intrinsic _) ()
  in-mapS f (Comment _) ()
  in-mapS f (Todo _ _) ()

  in-mapT : ∀ (f : Expr → Expr) t {x′} → In x′ (termExprs (mapTerm f t)) → Σ Expr (λ x → In x (termExprs t) × (x′ ≡ f x))
  in-mapT f (TRet xs) i = in-args f xs i
  in-mapT f (TIf c g n) in-here = c , in-here , refl
  in-mapT f (TIf c g n) (in-there ())
  in-mapT f (TSwitch x ts) in-here = x , in-here , refl
  in-mapT f (TSwitch x ts) (in-there ())
  in-mapT f (TFall _) ()
  in-mapT f (TGoto _) ()
  in-mapT f TEnd ()

  typed-sub : ∀ r e xs → e ∶ regW r → widthsAt r xs ≡ True → (∀ x → In x xs → TypedX x)
            → ∀ x′ → Σ Expr (λ x → In x xs × (x′ ≡ subF fc r e x)) → TypedX x′
  typed-sub r e xs te wd ty x′ (x , i , q) =
    proj₁ (ty x i) , subst (λ y → y ∶ proj₁ (ty x i)) (sym q) (sub-t σ₀ r e x te (proj₂ (ty x i)) (wk-gen r x xs wd i))

  wok-sub : ∀ r e u → e ∶ regW r → widthsAt r (stmtExprs u) ≡ True → StOK u → WOK (mapStmtE (subF fc r e) u)
  wok-sub r e (Assign w x) te wd sok = sub-t σ₀ r e x te (proj₂ sok) (wk-gen r x (x ∷ []) wd in-here)
  wok-sub r e (Store _ _) te wd sok = tt
  wok-sub r e (Call _ (Std _) _ _) te wd sok = proj₂ sok
  wok-sub r e (Call _ (Own _) _ _) te wd sok = tt
  wok-sub r e Ret te wd sok = tt
  wok-sub r e (Goto _) te wd sok = tt
  wok-sub r e (IfGoto _ _) te wd sok = tt
  wok-sub r e (Switch _ _) te wd sok = tt
  wok-sub r e (Intrinsic _) te wd sok = tt
  wok-sub r e (Comment _) te wd sok = tt
  wok-sub r e (Todo _ _) te wd sok = tt

  stok-sub : ∀ r e u → e ∶ regW r → widthsAt r (stmtExprs u) ≡ True → StOK u → StOK (mapStmtE (subF fc r e) u)
  stok-sub r e u te wd sok =
    (λ x′ i → typed-sub r e (stmtExprs u) te wd (proj₁ sok) x′ (in-mapS (subF fc r e) u i)) , wok-sub r e u te wd sok

  term-sub : ∀ r e t → e ∶ regW r → widthsAt r (termExprs t) ≡ True → TermOK t → TermOK (mapTerm (subF fc r e) t)
  term-sub r e t te wd ty x′ i = typed-sub r e (termExprs t) te wd ty x′ (in-mapT (subF fc r e) t i)

  AllP′ : (Stmt → Set) → List Stmt → Set
  AllP′ P ss = ∀ s → In s ss → P s

  -- What a fold gives keeps a premise P of the statements that gives their
  -- types and that the use folded keeps.
  module Keep (P : Stmt → Set) (toSt : ∀ s → P s → StOK s)
              (subP : ∀ r e u → e ∶ regW r → useOK fc r e u ≡ True → P u → P (mapStmtE (subF fc r e) u)) where
    AllP : List Stmt → Set
    AllP = AllP′ P

    OKs : (List Stmt HT.× Term) → Set
    OKs p = AllP (HT.fst p) × TermOK (HT.snd p)

    ok-end : ∀ r e t b out {p} → e ∶ regW r → AllP b → TermOK t
           → ((termOK fc r t && not (anyLive out (ovs fc (regName r)))
                && fcInOrder fc e (HP.map single (termExprs (mapTerm (subF fc r e) t)))) ≡ True)
             × (HM.Just (b ,ʰ mapTerm (subF fc r e) t) ≡ HM.Just p)
           → OKs p
    ok-end r e t b out te ab ty (c , j) =
      subst OKs (just-inj j)
        (ab , term-sub r e t te
                (proj₂ (and45 (lengthI (filter (λ n → n == regName r) (termNames t)) == 1)
                              (not (any (λ x → not (x == regName r) && elem x (ovs fc (regName r))) (termNames t)))
                              (elem (regName r) (ovs fc (regName r))) (onlyR fc (regName r) (termNames t)) (widthsAt r (termExprs t))
                              (proj₁ (and3 (termOK fc r t) (not (anyLive out (ovs fc (regName r))))
                                           (fcInOrder fc e (HP.map single (termExprs (mapTerm (subF fc r e) t)))) c))))
                ty)

    ok-pick : ∀ (b : List Stmt) (u′ : Stmt) (rest′ : List Stmt) → AllP b → P u′ → AllP rest′
            → ∀ s → In s b ⊎ In s (u′ ∷ rest′) → P s
    ok-pick b u′ rest′ ab su ar s (inj₁ i) = ab s i
    ok-pick b u′ rest′ ab su ar s (inj₂ in-here) = su
    ok-pick b u′ rest′ ab su ar s (inj₂ (in-there i)) = ar s i

    ok-use : ∀ r e t b u rest′ out {p} → e ∶ regW r → AllP b → P u → AllP rest′ → TermOK t
           → ((useOK fc r e u && deadAfter fc out (regName r) u rest′ t
                && fcInOrder fc e (HP.map single (stmtExprs (mapStmtE (subF fc r e) u)))) ≡ True)
             × (HM.Just ((b ++ (mapStmtE (subF fc r e) u ∷ rest′)) ,ʰ t) ≡ HM.Just p)
           → OKs p
    ok-use r e t b u rest′ out te ab su ar ty (c , j) =
      subst OKs (just-inj j)
        ((λ s i → ok-pick b (mapStmtE (subF fc r e) u) rest′ ab
                    (subP r e u te
                      (proj₁ (and3 (useOK fc r e u) (deadAfter fc out (regName r) u rest′ t)
                                   (fcInOrder fc e (HP.map single (stmtExprs (mapStmtE (subF fc r e) u)))) c))
                      su)
                    ar s (in-++ b (mapStmtE (subF fc r e) u ∷ rest′) i)) ,
         ty)

    ok-after : ∀ out r e rest t b a → CutR (readsR fc (regName r)) rest b a → {p : List Stmt HT.× Term}
             → e ∶ regW r → AllP rest → TermOK t → afterFold fc out r e b a t ≡ HM.Just p → OKs p
    ok-after out r e rest t b [] c te ar ty af =
      ok-end r e t b out te (λ s i → ar s (cut-inb c i)) ty
        (if-just (termOK fc r t && not (anyLive out (ovs fc (regName r)))
                    && fcInOrder fc e (HP.map single (termExprs (mapTerm (subF fc r e) t))))
                 (HM.Just (b ,ʰ mapTerm (subF fc r e) t)) af)
    ok-after out r e rest t b (u ∷ rest′) c te ar ty af =
      ok-use r e t b u rest′ out te (λ s i → ar s (cut-inb c i)) (ar u (cut-ina c in-here)) (λ s i → ar s (cut-ina c (in-there i))) ty
        (if-just (useOK fc r e u && deadAfter fc out (regName r) u rest′ t
                    && fcInOrder fc e (HP.map single (stmtExprs (mapStmtE (subF fc r e) u))))
                 (HM.Just ((b ++ (mapStmtE (subF fc r e) u ∷ rest′)) ,ʰ t)) af)

    ok-cut : ∀ out r e rest t {p} → tryFold fc out r e rest t ≡ HM.Just p → e ∶ regW r → AllP rest → TermOK t
           → CutOf (readsR fc (regName r)) rest → OKs p
    ok-cut out r e rest t h te ar ty (b , a , eq , c) =
      ok-after out r e rest t b a c te ar ty
        (proj₂ (if-just (all (okMid fc r e) b) (afterFold fc out r e b a t) (trans (cong (λ q → foldCut fc out r e q t) (sym eq)) h)))

    fold-ok : ∀ out r e rest t {p} → tryFold fc out r e rest t ≡ HM.Just p → e ∶ regW r → AllP rest → TermOK t → OKs p
    fold-ok out r e rest t h te ar ty = ok-cut out r e rest t h te ar ty (cut-ok (readsR fc (regName r)) rest)

    -- -------------------------------------------------------------------------
    -- goF

    cons-R2 : ∀ {out τ τ₁ s e₁ ev σ′ t ss′ t′} → Exec1 τ s τ₁ e₁ → FoldR out τ₁ ev σ′ t (ss′ ,ʰ t′)
            → FoldR out τ (e₁ ++ˡ ev) σ′ t ((s ∷ ss′) ,ʰ t′)
    cons-R2 x′ (τ′ , xs′ , R) = τ′ , xCons x′ xs′ , R

    cons-R : ∀ {out τ s σ₁ e₁ ev σ′ t} (p : List Stmt HT.× Term) → Σ St (λ τ₁ → Exec1 τ s τ₁ e₁ × Same σ₁ τ₁)
           → (∀ {τ₁} → Same σ₁ τ₁ → FoldR out τ₁ ev σ′ t p) → FoldR out τ (e₁ ++ˡ ev) σ′ t (consS s p)
    cons-R (ss′ ,ʰ t′) (τ₁ , x′ , S′) k = cons-R2 x′ (k S′)

    fold-comp : ∀ {out τ τ₂ σ′ ev t t₂} (p : List Stmt HT.× Term) → TermRel out σ′ τ₂ t t₂ → FoldR out τ ev τ₂ t₂ p → FoldR out τ ev σ′ t p
    fold-comp p R₁ (τ₃ , x₃ , R₂) = τ₃ , x₃ , term-trans R₁ R₂

    same-R : ∀ {out τ ss σ′ ev} t → Σ St (λ τ′ → Exec τ ss τ′ ev × Same σ′ τ′) → FoldR out τ ev σ′ t (ss ,ʰ t)
    same-R t (τ′ , x′ , S′) = τ′ , x′ , same-rel t S′

    mutual
      go-sim : FoldWorld → ∀ out (n : Fuel) ss t → AllP ss → TermOK t → ∀ {σ τ σ′ ev} → Same σ τ → Exec σ ss σ′ ev
             → FoldR out τ ev σ′ t (goF fc out n ss t)
      go-sim W out Done ss t ao ty S x = same-R t (exec-same W S x)
      go-sim W out (More n) [] t ao ty {τ = τ} S xNil = τ , xNil , same-rel t S
      go-sim W out (More n) (s ∷ rest) t ao ty S (xCons x xs) = go-stmt W out n s rest t ao ty S x xs

      go-stmt : FoldWorld → ∀ out (n : Fuel) s rest t → AllP (s ∷ rest) → TermOK t → ∀ {σ τ σ₁ σ′ e₁ ev} → Same σ τ
              → Exec1 σ s σ₁ e₁ → Exec σ₁ rest σ′ ev → FoldR out τ (e₁ ++ˡ ev) σ′ t (goS fc out n s rest t)
      go-stmt W out n (Assign r e) rest t ao ty S x xs =
        go-assign W out n r e rest t ao ty S x xs (bool (fcVirtual fc (regName r)))
      go-stmt W out n (Store a x₀) rest t ao ty S x xs =
        cons-R (goF fc out n rest t) (exec1-same W S x) (λ S′ → go-sim W out n rest t (λ s i → ao s (in-there i)) ty S′ xs)
      go-stmt W out n (Call g c args was) rest t ao ty S x xs =
        cons-R (goF fc out n rest t) (exec1-same W S x) (λ S′ → go-sim W out n rest t (λ s i → ao s (in-there i)) ty S′ xs)
      go-stmt W out n (Intrinsic i₀) rest t ao ty S x xs =
        cons-R (goF fc out n rest t) (exec1-same W S x) (λ S′ → go-sim W out n rest t (λ s i → ao s (in-there i)) ty S′ xs)
      go-stmt W out n (Comment c₀) rest t ao ty S x xs =
        cons-R (goF fc out n rest t) (exec1-same W S x) (λ S′ → go-sim W out n rest t (λ s i → ao s (in-there i)) ty S′ xs)
      go-stmt W out n Ret rest t ao ty S () xs
      go-stmt W out n (Goto _) rest t ao ty S () xs
      go-stmt W out n (IfGoto _ _) rest t ao ty S () xs
      go-stmt W out n (Switch _ _) rest t ao ty S () xs
      go-stmt W out n (Todo _ _) rest t ao ty S () xs

      go-assign : FoldWorld → ∀ out (n : Fuel) r e rest t → AllP (Assign r e ∷ rest) → TermOK t → ∀ {σ τ σ₁ σ′ e₁ ev} → Same σ τ
                → Exec1 σ (Assign r e) σ₁ e₁ → Exec σ₁ rest σ′ ev → fcVirtual fc (regName r) ≡ True ⊎ fcVirtual fc (regName r) ≡ False
                → FoldR out τ (e₁ ++ˡ ev) σ′ t (goS fc out n (Assign r e) rest t)
      go-assign W out n r e rest t ao ty {τ = τ} {σ′ = σ′} {e₁} {ev} S x xs (inj₁ vt) =
        subst (FoldR out τ (e₁ ++ˡ ev) σ′ t) (sym (if-T vt))
          (cons-R (goF fc out n rest t) (exec1-same W S x) (λ S′ → go-sim W out n rest t (λ s i → ao s (in-there i)) ty S′ xs))
      go-assign W out n r e rest t ao ty {τ = τ} {σ′ = σ′} {e₁} {ev} S x xs (inj₂ nv) =
        subst (FoldR out τ (e₁ ++ˡ ev) σ′ t) (sym (if-F nv))
          (go-try W out n r e rest t ao ty S x xs (tryFold fc out r e rest t) refl)

      go-try : FoldWorld → ∀ out (n : Fuel) r e rest t → AllP (Assign r e ∷ rest) → TermOK t → ∀ {σ τ σ₁ σ′ e₁ ev} → Same σ τ
             → Exec1 σ (Assign r e) σ₁ e₁ → Exec σ₁ rest σ′ ev → (m : HM.Maybe (List Stmt HT.× Term)) → tryFold fc out r e rest t ≡ m
             → FoldR out τ (e₁ ++ˡ ev) σ′ t (goTry fc out n (Assign r e) rest t m)
      go-try W out n r e rest t ao ty S x xs HM.Nothing h =
        cons-R (goF fc out n rest t) (exec1-same W S x) (λ S′ → go-sim W out n rest t (λ s i → ao s (in-there i)) ty S′ xs)
      go-try W out n r e rest t ao ty S (xAssign hv f) xs (HM.Just (ss₂ ,ʰ t₂)) h =
        go-fold W out n ss₂ t₂ (fold-ok out r e rest t h (proj₂ (toSt (Assign r e) (ao (Assign r e) in-here))) (λ s i → ao s (in-there i)) ty) (s-ok₂ S)
          (fold-sim W out r e rest t h (proj₂ (toSt (Assign r e) (ao (Assign r e) in-here))) (λ s i → toSt s (ao s (in-there i))) ty S (xCons (xAssign hv f) xs))

      go-fold : FoldWorld → ∀ out (n : Fuel) ss₂ t₂ → OKs (ss₂ ,ʰ t₂) → ∀ {τ σ′ ev t} → Ok (regs τ) → FoldR out τ ev σ′ t (ss₂ ,ʰ t₂)
              → FoldR out τ ev σ′ t (goF fc out n ss₂ t₂)
      go-fold W out n ss₂ t₂ (ao₂ , ty₂) o (τ₂ , x₂ , R₁) =
        fold-comp (goF fc out n ss₂ t₂) R₁ (go-sim W out n ss₂ t₂ ao₂ ty₂ (same-refl o) x₂)

    -- goF, the run cut inside a call.
    cons-C : ∀ {τ s σ₁ e₁ ev} (p : List Stmt HT.× Term) → Σ St (λ τ₁ → Exec1 τ s τ₁ e₁ × Same σ₁ τ₁)
           → (∀ {τ₁} → Same σ₁ τ₁ → FoldC τ₁ ev p) → FoldC τ (e₁ ++ˡ ev) (consS s p)
    cons-C (ss′ ,ʰ t′) (τ₁ , x′ , S′) k = cThere x′ (k S′)

    here-C : ∀ {τ s ev} (p : List Stmt HT.× Term) → Cut1 τ s ev → FoldC τ ev (consS s p)
    here-C (ss′ ,ʰ t′) k = cHere k

    go-here : FoldWorld → ∀ out (n : Fuel) s rest t {σ τ ev} → Same σ τ → Cut1 σ s ev → FoldC τ ev (goS fc out n s rest t)
    go-here W out n (Call g c args was) rest t S k = here-C (goF fc out n rest t) (cut1-same W S k)
    go-here W out n (Assign _ _) rest t S ()
    go-here W out n (Store _ _) rest t S ()
    go-here W out n Ret rest t S ()
    go-here W out n (Goto _) rest t S ()
    go-here W out n (IfGoto _ _) rest t S ()
    go-here W out n (Switch _ _) rest t S ()
    go-here W out n (Intrinsic _) rest t S ()
    go-here W out n (Comment _) rest t S ()
    go-here W out n (Todo _ _) rest t S ()

    mutual
      go-cut : FoldWorld → ∀ out (n : Fuel) ss t → AllP ss → TermOK t → ∀ {σ τ ev} → Same σ τ → ExecCut σ ss ev
             → FoldC τ ev (goF fc out n ss t)
      go-cut W out Done ss t ao ty S c = cut-same W S c
      go-cut W out (More n) [] t ao ty S ()
      go-cut W out (More n) (s ∷ rest) t ao ty S (cHere k) = go-here W out n s rest t S k
      go-cut W out (More n) (s ∷ rest) t ao ty S (cThere x xs) = go-stmt-cut W out n s rest t ao ty S x xs

      go-stmt-cut : FoldWorld → ∀ out (n : Fuel) s rest t → AllP (s ∷ rest) → TermOK t → ∀ {σ τ σ₁ e₁ ev} → Same σ τ
                  → Exec1 σ s σ₁ e₁ → ExecCut σ₁ rest ev → FoldC τ (e₁ ++ˡ ev) (goS fc out n s rest t)
      go-stmt-cut W out n (Assign r e) rest t ao ty S x xs =
        go-assign-cut W out n r e rest t ao ty S x xs (bool (fcVirtual fc (regName r)))
      go-stmt-cut W out n (Store a x₀) rest t ao ty S x xs =
        cons-C (goF fc out n rest t) (exec1-same W S x) (λ S′ → go-cut W out n rest t (λ s i → ao s (in-there i)) ty S′ xs)
      go-stmt-cut W out n (Call g c args was) rest t ao ty S x xs =
        cons-C (goF fc out n rest t) (exec1-same W S x) (λ S′ → go-cut W out n rest t (λ s i → ao s (in-there i)) ty S′ xs)
      go-stmt-cut W out n (Intrinsic i₀) rest t ao ty S x xs =
        cons-C (goF fc out n rest t) (exec1-same W S x) (λ S′ → go-cut W out n rest t (λ s i → ao s (in-there i)) ty S′ xs)
      go-stmt-cut W out n (Comment c₀) rest t ao ty S x xs =
        cons-C (goF fc out n rest t) (exec1-same W S x) (λ S′ → go-cut W out n rest t (λ s i → ao s (in-there i)) ty S′ xs)
      go-stmt-cut W out n Ret rest t ao ty S () xs
      go-stmt-cut W out n (Goto _) rest t ao ty S () xs
      go-stmt-cut W out n (IfGoto _ _) rest t ao ty S () xs
      go-stmt-cut W out n (Switch _ _) rest t ao ty S () xs
      go-stmt-cut W out n (Todo _ _) rest t ao ty S () xs

      go-assign-cut : FoldWorld → ∀ out (n : Fuel) r e rest t → AllP (Assign r e ∷ rest) → TermOK t → ∀ {σ τ σ₁ e₁ ev} → Same σ τ
                    → Exec1 σ (Assign r e) σ₁ e₁ → ExecCut σ₁ rest ev → fcVirtual fc (regName r) ≡ True ⊎ fcVirtual fc (regName r) ≡ False
                    → FoldC τ (e₁ ++ˡ ev) (goS fc out n (Assign r e) rest t)
      go-assign-cut W out n r e rest t ao ty {τ = τ} {e₁ = e₁} {ev} S x xs (inj₁ vt) =
        subst (FoldC τ (e₁ ++ˡ ev)) (sym (if-T vt))
          (cons-C (goF fc out n rest t) (exec1-same W S x) (λ S′ → go-cut W out n rest t (λ s i → ao s (in-there i)) ty S′ xs))
      go-assign-cut W out n r e rest t ao ty {τ = τ} {e₁ = e₁} {ev} S x xs (inj₂ nv) =
        subst (FoldC τ (e₁ ++ˡ ev)) (sym (if-F nv))
          (go-try-cut W out n r e rest t ao ty S x xs (tryFold fc out r e rest t) refl)

      go-try-cut : FoldWorld → ∀ out (n : Fuel) r e rest t → AllP (Assign r e ∷ rest) → TermOK t → ∀ {σ τ σ₁ e₁ ev} → Same σ τ
                 → Exec1 σ (Assign r e) σ₁ e₁ → ExecCut σ₁ rest ev → (m : HM.Maybe (List Stmt HT.× Term)) → tryFold fc out r e rest t ≡ m
                 → FoldC τ (e₁ ++ˡ ev) (goTry fc out n (Assign r e) rest t m)
      go-try-cut W out n r e rest t ao ty S x xs HM.Nothing h =
        cons-C (goF fc out n rest t) (exec1-same W S x) (λ S′ → go-cut W out n rest t (λ s i → ao s (in-there i)) ty S′ xs)
      go-try-cut W out n r e rest t ao ty S (xAssign hv f) xs (HM.Just (ss₂ ,ʰ t₂)) h =
        go-cut W out n ss₂ t₂ (proj₁ (fold-ok out r e rest t h (proj₂ (toSt (Assign r e) (ao (Assign r e) in-here))) (λ s i → ao s (in-there i)) ty))
               (proj₂ (fold-ok out r e rest t h (proj₂ (toSt (Assign r e) (ao (Assign r e) in-here))) (λ s i → ao s (in-there i)) ty))
               (same-refl (s-ok₂ S))
               (fold-sim-cut W out r e rest t h (proj₂ (toSt (Assign r e) (ao (Assign r e) in-here))) (λ s i → toSt s (ao s (in-there i))) ty S (cThere (xAssign hv f) xs))

    -- What goF gives keeps P too.
    cons-oks : ∀ s (p : List Stmt HT.× Term) → P s → OKs p → OKs (consS s p)
    cons-oks s (ss′ ,ʰ t′) ps (ao , ty) = (λ { x in-here → ps ; x (in-there i) → ao x i }) , ty

    mutual
      go-oks : ∀ out (n : Fuel) ss t → AllP ss → TermOK t → OKs (goF fc out n ss t)
      go-oks out Done ss t ao ty = ao , ty
      go-oks out (More n) [] t ao ty = ao , ty
      go-oks out (More n) (s ∷ rest) t ao ty = goS-oks out n s rest t ao ty

      goS-oks : ∀ out (n : Fuel) s rest t → AllP (s ∷ rest) → TermOK t → OKs (goS fc out n s rest t)
      goS-oks out n (Assign r e) rest t ao ty = assign-oks out n r e rest t ao ty (bool (fcVirtual fc (regName r)))
      goS-oks out n (Store a x) rest t ao ty = cons-oks (Store a x) (goF fc out n rest t) (ao _ in-here) (go-oks out n rest t (λ s i → ao s (in-there i)) ty)
      goS-oks out n Ret rest t ao ty = cons-oks Ret (goF fc out n rest t) (ao _ in-here) (go-oks out n rest t (λ s i → ao s (in-there i)) ty)
      goS-oks out n (Call g c args was) rest t ao ty =
        cons-oks (Call g c args was) (goF fc out n rest t) (ao _ in-here) (go-oks out n rest t (λ s i → ao s (in-there i)) ty)
      goS-oks out n (Goto g) rest t ao ty = cons-oks (Goto g) (goF fc out n rest t) (ao _ in-here) (go-oks out n rest t (λ s i → ao s (in-there i)) ty)
      goS-oks out n (IfGoto c g) rest t ao ty =
        cons-oks (IfGoto c g) (goF fc out n rest t) (ao _ in-here) (go-oks out n rest t (λ s i → ao s (in-there i)) ty)
      goS-oks out n (Switch x ts) rest t ao ty =
        cons-oks (Switch x ts) (goF fc out n rest t) (ao _ in-here) (go-oks out n rest t (λ s i → ao s (in-there i)) ty)
      goS-oks out n (Intrinsic x) rest t ao ty =
        cons-oks (Intrinsic x) (goF fc out n rest t) (ao _ in-here) (go-oks out n rest t (λ s i → ao s (in-there i)) ty)
      goS-oks out n (Comment x) rest t ao ty =
        cons-oks (Comment x) (goF fc out n rest t) (ao _ in-here) (go-oks out n rest t (λ s i → ao s (in-there i)) ty)
      goS-oks out n (Todo x rd) rest t ao ty =
        cons-oks (Todo x rd) (goF fc out n rest t) (ao _ in-here) (go-oks out n rest t (λ s i → ao s (in-there i)) ty)

      assign-oks : ∀ out (n : Fuel) r e rest t → AllP (Assign r e ∷ rest) → TermOK t
                 → fcVirtual fc (regName r) ≡ True ⊎ fcVirtual fc (regName r) ≡ False → OKs (goS fc out n (Assign r e) rest t)
      assign-oks out n r e rest t ao ty (inj₁ vt) =
        subst OKs (sym (if-T vt))
          (cons-oks (Assign r e) (goF fc out n rest t) (ao _ in-here) (go-oks out n rest t (λ s i → ao s (in-there i)) ty))
      assign-oks out n r e rest t ao ty (inj₂ nv) =
        subst OKs (sym (if-F nv)) (try-oks out n r e rest t ao ty (tryFold fc out r e rest t) refl)

      try-oks : ∀ out (n : Fuel) r e rest t → AllP (Assign r e ∷ rest) → TermOK t
              → (m : HM.Maybe (List Stmt HT.× Term)) → tryFold fc out r e rest t ≡ m → OKs (goTry fc out n (Assign r e) rest t m)
      try-oks out n r e rest t ao ty HM.Nothing h =
        cons-oks (Assign r e) (goF fc out n rest t) (ao _ in-here) (go-oks out n rest t (λ s i → ao s (in-there i)) ty)
      try-oks out n r e rest t ao ty (HM.Just (ss₂ ,ʰ t₂)) h =
        oks-go out n ss₂ t₂ (fold-ok out r e rest t h (proj₂ (toSt (Assign r e) (ao (Assign r e) in-here))) (λ s i → ao s (in-there i)) ty)

      oks-go : ∀ out (n : Fuel) ss₂ t₂ → OKs (ss₂ ,ʰ t₂) → OKs (goF fc out n ss₂ t₂)
      oks-go out n ss₂ t₂ (ao , ty) = go-oks out n ss₂ t₂ ao ty
