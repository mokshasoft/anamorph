-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Cases, which agda2hs compiles.)
--
-- (Anamorph.Flow.Cases.Sound's first half:
-- the blocks made, the region's tree well formed, what it sets dead.)
--
-- casesFromTests, sound: where Anamorph.Flow.Cases's
-- casesStep gives blocks, what a function's blocks do, run from a state,
-- those blocks do from the same state: the same calls in the same order,
-- and it ends the same way, in a state that agrees on what is seen there
-- (Anamorph.Flow.Live.Dse's Done).
--
-- The root's end, the switch, goes where the region's tests went: the
-- region's tree goes where the cases send every value of x (Conds's
-- agree-top), and it is what the region does (the walk below: its tests,
-- by the bindings, Env and XSem). What the region set is dead where it
-- leaves (innerDead), and dse's blocks run as Dse says.
--
-- The premises are Dse's: of each statement, what a call reads and changes
-- and a register write well typed (AllCalls); the float operations of the
-- evaluator the simplifier uses, the model's (FloatsOK).
module Anamorph.Flow.Cases.Sound.Base where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; Maybe; Just; Nothing; _,_; _×_; _,_,_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import Data.List.Properties using (++-identityʳ)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Haskell.Prim using (magic)
open import Data.Nat.Base using (ℕ)
import Data.Nat.Base as ℕ
open import Relation.Binary.PropositionalEquality using (sym; cong; cong₂; trans; subst)
import Haskell.Prelude as HP
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
import Anamorph.Prim.Names.NameMaps as NM
open import Haskell.Law.Eq.Def using (equality; equality')
open import Haskell.Law.Eq.Instances using (iLawfulEqInteger; iLawfulEqList; iLawfulEqChar)
open import Data.Integer.Base using (+_)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Eval
open import Anamorph.IR.Typing using (bits; _∶_)
open import Anamorph.IR.Range using (range)
open import Anamorph.IR.EvalI using (nonzeroI)
open import Anamorph.IR.Cases using (case-in)
open import Anamorph.IR.Simplify using (total; simplifyT)
open import Anamorph.Fuel using (Fuel; More) renaming (Done to FDone)
open import Anamorph.IR.Simplify.Typing using (self)
import Anamorph.IR.Simplify.Value.Logic as VL
open import Anamorph.Flow.Live
open import Anamorph.Flow.Target
open import Anamorph.Flow.Live.Agree
open import Anamorph.Flow.Live.Step
open import Anamorph.Flow.Live.Back
open import Anamorph.Flow.Live.Parts using (FloatsOK; fl; module PartsOK)
open import Anamorph.Flow.Live.Dse
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Eval
open import Anamorph.Flow.Sem.Graph
open import Anamorph.Flow.Prop using (Env; hasMem)
open import Anamorph.Flow.Control using (fuelL)
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws using (_∈N_; _∉N_; not-T; T≢F; if-T; if-F; bool)
open import Anamorph.Prim.Names.Maps
open import Anamorph.Flow.Cases
open import Anamorph.Flow.Cases.Points using (WF)
open import Anamorph.Flow.Cases.Conds using (TWF; AWF; WFC; agree-top; eqMM-ok)
open import Anamorph.Flow.Cases.Typed using (typedE-ok)
import Anamorph.Flow.Cases.XSem as XS
open import Anamorph.Flow.Cases.Env using (module CEnv)

-- ---------------------------------------------------------------------------
-- Small things

hj-inj : ∀ {A : Set} {a b : A} → HM.Just a ≡ HM.Just b → a ≡ b
hj-inj refl = refl

hj-no : ∀ {A : Set} {a : A} → HM.Nothing ≡ HM.Just a → ⊥
hj-no ()

b-&&-l : ∀ (a b : Bool) → (a && b) ≡ True → a ≡ True
b-&&-l True  b e = refl
b-&&-l False b ()

b-&&-r : ∀ (a b : Bool) → (a && b) ≡ True → b ≡ True
b-&&-r True  b e = e
b-&&-r False b ()

in-++l : ∀ {A : Set} {a : A} (xs ys : List A) → In a xs → In a (xs ++ ys)
in-++l (x ∷ xs) ys in-here      = in-here
in-++l (x ∷ xs) ys (in-there i) = in-there (in-++l xs ys i)

in-++r : ∀ {A : Set} {a : A} (xs ys : List A) → In a ys → In a (xs ++ ys)
in-++r []       ys i = i
in-++r (x ∷ xs) ys i = in-there (in-++r xs ys i)

all-in : ∀ {A : Set} (P : A → Bool) (xs : List A) → all P xs ≡ True → ∀ a → In a xs → P a ≡ True
all-in P (x ∷ xs) h a in-here      = b-&&-l (P x) (all P xs) h
all-in P (x ∷ xs) h a (in-there i) = all-in P xs (b-&&-r (P x) (all P xs) h) a i

||-F-l : ∀ (a b : Bool) → (a || b) ≡ False → a ≡ False
||-F-l False b e = refl
||-F-l True  b ()

||-F-r : ∀ (a b : Bool) → (a || b) ≡ False → b ≡ False
||-F-r False b e = e
||-F-r True  b ()

-- The two lists' memberships (NameMaps's, Maps's) are one.
nm-in : ∀ {A : Set} {a : A} {xs : List A} → NM.In a xs → In a xs
nm-in NM.in-here      = in-here
nm-in (NM.in-there i) = in-there (nm-in i)

-- Of no name of xs is P so; so of none of them.
mutual
  any-no : ∀ (P : String → Bool) (xs : List String) → any P xs ≡ False → ∀ n → elem n xs ≡ True → P n ≡ False
  any-no P (y ∷ ys) h n e = any-by P y ys h n e (n == y) refl

  any-by : ∀ (P : String → Bool) y ys → any P (y ∷ ys) ≡ False → ∀ n → elem n (y ∷ ys) ≡ True
         → (c : Bool) → (n == y) ≡ c → P n ≡ False
  any-by P y ys h n e True  c = subst (λ m → P m ≡ False) (sym (equality n y c)) (||-F-l (P y) _ h)
  any-by P y ys h n e False c =
    any-no P ys (||-F-r (P y) _ h) n (subst (λ b → (b || elem n ys) ≡ True) c e)

-- A block found at a is keyed a.
lk-if : ∀ {A : Set} (a j : Integer) (v : A) (ps : AddrMap A) (x : A) (b : Bool) → (a == j) ≡ b
      → (lookupM a ps ≡ HM.Just x → In (a HT., x) ps)
      → (if b then HM.Just v else lookupM a ps) ≡ HM.Just x → In (a HT., x) ((j HT., v) ∷ ps)
lk-if a j v ps x True  e ih refl = subst (λ k → In (k HT., v) ((j HT., v) ∷ ps)) (sym (equality a j e)) in-here
lk-if a j v ps x False e ih h    = in-there (ih h)

lookup-pair : ∀ {A : Set} (a : Integer) (ps : AddrMap A) (x : A) → lookupM a ps ≡ HM.Just x → In (a HT., x) ps
lookup-pair a []              x ()
lookup-pair a ((j HT., v) ∷ ps) x h = lk-if a j v ps x (a == j) refl (lookup-pair a ps x) h

key-of : ∀ (a : Integer) (bs : List Block) b → In (a HT., b) (map (λ y → (bStart y HT., y)) bs) → bStart b ≡ a
key-of a (y ∷ ys) b in-here      = refl
key-of a (y ∷ ys) b (in-there i) = key-of a ys b i

key-or : ∀ (a : Integer) (bs : List Block) b → In (a HT., b) [] ⊎ In (a HT., b) (map (λ y → (bStart y HT., y)) bs) → bStart b ≡ a
key-or a bs b (inj₁ ())
key-or a bs b (inj₂ i) = key-of a bs b i

lookup-key : ∀ a bs b → lookupM a (byAddr bs) ≡ HM.Just b → bStart b ≡ a
lookup-key a bs b h = key-or a bs b (in-rev (a HT., b) [] (map (λ y → (bStart y HT., y)) bs) (lookup-pair a (byAddr bs) b h))

-- The root's block: the switch at its end.
set-start-by : ∀ a0 t b → (bStart b == a0) ≡ True ⊎ (bStart b == a0) ≡ False → bStart (setTermAt a0 t b) ≡ bStart b
set-start-by a0 t b (inj₁ e) = cong bStart (if-T e)
set-start-by a0 t b (inj₂ e) = cong bStart (if-F e)

set-start : ∀ a0 t b → bStart (setTermAt a0 t b) ≡ bStart b
set-start a0 t b = set-start-by a0 t b (bool (bStart b == a0))

set-stmts-by : ∀ a0 t b → (bStart b == a0) ≡ True ⊎ (bStart b == a0) ≡ False → bStmts (setTermAt a0 t b) ≡ bStmts b
set-stmts-by a0 t b (inj₁ e) = cong bStmts (if-T e)
set-stmts-by a0 t b (inj₂ e) = cong bStmts (if-F e)

set-stmts : ∀ a0 t b → bStmts (setTermAt a0 t b) ≡ bStmts b
set-stmts a0 t b = set-stmts-by a0 t b (bool (bStart b == a0))

keys-set : ∀ a0 t (bs : List Block) → map (λ b → (bStart b HT., b)) (map (setTermAt a0 t) bs) ≡ map (λ b → (bStart b HT., setTermAt a0 t b)) bs
keys-set a0 t []       = refl
keys-set a0 t (b ∷ bs) = cong₂ _∷_ (cong (λ k → k HT., setTermAt a0 t b) (set-start a0 t b)) (keys-set a0 t bs)

byAddr-set : ∀ a0 t bs → byAddr (map (setTermAt a0 t) bs) ≡ keyed bStart (setTermAt a0 t) bs
byAddr-set a0 t bs = cong fromListM (keys-set a0 t bs)

-- What is in a list mapped is f of what is in it.
in-map-inv : ∀ {A B : Set} (f : A → B) (xs : List A) y → In y (map f xs) → Σ A (λ x → In x xs × y ≡ f x)
in-map-inv f (x ∷ xs) y in-here      = x , in-here , refl
in-map-inv f (x ∷ xs) y (in-there i) = proj₁ (in-map-inv f xs y i) , in-there (proj₁ (proj₂ (in-map-inv f xs y i))) , proj₂ (proj₂ (in-map-inv f xs y i))

-- ---------------------------------------------------------------------------

module CasesSound (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd : World) (FO : FloatsOK cfg F) where
  open RegFile RF
  open Run cfg F RF Wd
  open Steps cfg F RF Wd Wd
  open Graph cfg F RF Wd
  open Dse cfg F RF Wd Wd FO
  open Back cfg F RF Wd Wd (mach F σ₀) (PartsOK.CA cfg F RF Wd Wd FO σ₀)
  open CEnv cfg F RF Wd FO

  module Inst (pe : PartsEquiv) (ra : ResRegs) (bs : List Block) (a0 : Integer) (x : Expr) (cs : Cases) (lv : AddrMap NameSet)
              (calls : ∀ b → In b bs → AllCalls (bStmts b)) (px : pureX x ≡ True) (T : Tree)
              (hT : treeOf cfg bs a0 x cs (lookupM a0 (byAddr bs)) ≡ HM.Just T)
              (agT : agreesAt x cs T (pointsT T ++ keyPoints cs) ≡ True)
              (deadT : all (innerDead cfg (byAddr bs) (byAddr (casesOut a0 x cs bs))
                                      (startsOf cfg lv (casesOut a0 x cs bs)) (caseTargets cs))
                           (innerKids T) ≡ True)
              (valid : validLive cfg (casesOut a0 x cs bs) lv ≡ True) where

    tsw : Term
    tsw = TSwitch x cs

    out : List Block
    out = casesOut a0 x cs bs

    us : List Block
    us = map (dseWith cfg lv) out

    byB byO : AddrMap Block
    byB = byAddr bs
    byO = byAddr out

    stO : AddrMap NameSet
    stO = startsOf cfg lv out

    rg : Region
    rg = regionOf cfg bs a0 x cs

    fu : Fuel
    fu = fuelL bs (More FDone)

    wx : W
    wx = widthOf x

    -- What is live where a block starts, in the blocks made.
    L : Integer → NameSet
    L a = succNeeds cfg byO stO a

    endO : Block → NameSet
    endO b = findWithDefaultM emptyN (bStart b) lv

    rootB : Block → Block
    rootB b = MkBlock (bStart b) (bStmts b) tsw

    -- -----------------------------------------------------------------------
    -- The blocks made, by address

    o-at : ∀ a b → lookupM a byB ≡ HM.Just b → lookupM a byO ≡ HM.Just (setTermAt a0 tsw b)
    o-at a b h = trans (cong (lookupM a) (byAddr-set a0 tsw bs)) (lookup-keyed-just bStart (setTermAt a0 tsw) a bs b h)

    o-miss : ∀ a → lookupM a byB ≡ HM.Nothing → lookupM a byO ≡ HM.Nothing
    o-miss a h = trans (cong (lookupM a) (byAddr-set a0 tsw bs))
                       (trans (lookup-keyed bStart (setTermAt a0 tsw) a bs) (cong (fmapM (setTermAt a0 tsw)) h))

    calls-from : ∀ b → Σ Block (λ y → In y bs × b ≡ setTermAt a0 tsw y) → AllCalls (bStmts b)
    calls-from b (y , i , refl) = subst AllCalls (sym (set-stmts a0 tsw y)) (calls y i)

    calls-o : ∀ b → In b out → AllCalls (bStmts b)
    calls-o b i = calls-from b (in-map-inv (setTermAt a0 tsw) bs b i)

    calls-at : ∀ a b → lookupM a byB ≡ HM.Just b → AllCalls (bStmts b)
    calls-at a b h = calls b (lookup-in bStart a bs b h)

    root-at : ∀ a b → lookupM a byB ≡ HM.Just b → (bStart b == a0) ≡ True → lookupM a byO ≡ HM.Just (rootB b)
    root-at a b h t = trans (o-at a b h) (cong HM.Just (if-T t))

    gen-at : ∀ a b → lookupM a byB ≡ HM.Just b → (bStart b == a0) ≡ False → lookupM a byO ≡ HM.Just b
    gen-at a b h f = trans (o-at a b h) (cong HM.Just (if-F f))

    startO : ∀ a b → lookupM a byO ≡ HM.Just b → L a ≡ startOf cfg lv b
    startO = start-at pe ra out lv valid calls-o

    foundU : ∀ a b → lookupM a byO ≡ HM.Just b → lookupM a (byAddr us) ≡ HM.Just (dseWith cfg lv b)
    foundU = found′ pe ra out lv valid calls-o

    missU : ∀ a → lookupM a byO ≡ HM.Nothing → lookupM a (byAddr us) ≡ HM.Nothing
    missU = missing′ pe ra out lv valid calls-o

    atEnd : ∀ {σ₁ σ₂} a b → lookupM a byO ≡ HM.Just b → Agree cfg RF (expandLive cfg (endO b)) σ₁ σ₂
          → Agree cfg RF (outRaw cfg byO stO (bTerm b)) σ₁ σ₂
    atEnd = at-end pe ra out lv valid calls-o

    outAt : ∀ a → lookupM a byO ≡ HM.Nothing → L a ≡ lcAll cfg
    outAt = out-at pe ra out lv valid calls-o

    -- -----------------------------------------------------------------------
    -- The region's tests and values, substituted

    cond-split : ∀ (m : HM.Maybe Expr) {q} → condOf x m ≡ HM.Just q → Σ Expr (λ e′ → m ≡ HM.Just e′ × toXC x e′ ≡ HM.Just q)
    cond-split HM.Nothing   ()
    cond-split (HM.Just e′) h = e′ , refl , h

    xe-split : ∀ (m : HM.Maybe Expr) {q} → xeOf x m ≡ HM.Just q → Σ Expr (λ e′ → m ≡ HM.Just e′ × toXE x e′ ≡ HM.Just q)
    xe-split HM.Nothing   ()
    xe-split (HM.Just e′) h = e′ , refl , h

    typed-by : ∀ env d e {e′} → SubR env d e e′ → e′ ∶ widthOf e′
    typed-by env d e (sub-r _ ty refl) = self (sub-t σ₀ env e ty)

    typed-sub : ∀ env d e {e′} → substR MI env d e ≡ HM.Just e′ → e′ ∶ widthOf e′
    typed-sub env d e h = typed-by env d e (subR-ok env d e h)

    open XS.Widths (mach F σ₀) x using (xe-wf; wfX)
    open XS.CondWidths (mach F σ₀) x using (xc-wf)

    wfc-by : ∀ env d c {q} → Σ Expr (λ e′ → substR MI env d c ≡ HM.Just e′ × toXC x e′ ≡ HM.Just q) → WFC wx q
    wfc-by env d c (e′ , hs , hq) = xc-wf e′ (typed-sub env d c hs) hq

    wfc-in : ∀ env d c {q} → condIn rg env d c ≡ HM.Just q → WFC wx q
    wfc-in env d c h = wfc-by env d c (cond-split (substR MI env d c) h)

    wf-by : ∀ env d e {q} → Σ Expr (λ e′ → substR MI env d e ≡ HM.Just e′ × toXE x e′ ≡ HM.Just q) → WF wx q
    wf-by env d e (e′ , hs , hq) = wfX (xe-wf e′ (typed-sub env d e hs) hq)

    wf-in : ∀ env d e {q} → xeIn rg env d e ≡ HM.Just q → WF wx q
    wf-in env d e h = wf-by env d e (xe-split (substR MI env d e) h)

    -- The tree is well formed.
    mutual
      twf-at : ∀ n p env d a → TWF wx (treeAt rg n p env d a)
      twf-at FDone    p env d a = tt
      twf-at (More n) p env d a = twf-if n p env d a (a == a0 || elem a p || elem a (caseTargets cs))

      twf-if : ∀ n p env d a (c : Bool) → TWF wx (if c then Exit a else treeBlock rg n p a (lookupM a byB) env d)
      twf-if n p env d a True  = tt
      twf-if n p env d a False = twf-blk n p a (lookupM a byB) env d

      twf-blk : ∀ n p a (m : HM.Maybe Block) env d → TWF wx (treeBlock rg n p a m env d)
      twf-blk n p a HM.Nothing  env d = tt
      twf-blk n p a (HM.Just b) env d = twf-sets n p a (bTerm b) (setsR cfg env d (bStmts b))

      twf-sets : ∀ n p a tm (ms : HM.Maybe (Env HT.× List String)) → TWF wx (treeSets rg n p a tm ms)
      twf-sets n p a tm HM.Nothing               = tt
      twf-sets n p a tm (HM.Just (env HT., d)) = twf-term n p a env d tm

      twf-term : ∀ n p a env d tm → TWF wx (treeTerm rg n p a env d tm)
      twf-term n p a env d (TIf c y m)     = twf-ifx n p a env d y m c (condIn rg env d c) refl
      twf-term n p a env d (TFall m)       = twf-at n (a ∷ p) env d m
      twf-term n p a env d (TGoto m)       = twf-at n (a ∷ p) env d m
      twf-term n p a env d (TRet _)        = tt
      twf-term n p a env d (TSwitch e cs′) = twf-tab n p a env d e cs′ (xeIn rg env d e) refl
      twf-term n p a env d TEnd            = tt

      twf-ifx : ∀ n p a env d y m c (mq : HM.Maybe XC) → condIn rg env d c ≡ mq → TWF wx (treeIf rg n p a env d y m mq)
      twf-ifx n p a env d y m c HM.Nothing  e = tt
      twf-ifx n p a env d y m c (HM.Just q) e = wfc-in env d c e , twf-at n (a ∷ p) env d y , twf-at n (a ∷ p) env d m

      twf-tab : ∀ n p a env d e cs′ (mq : HM.Maybe XE) → xeIn rg env d e ≡ mq → TWF wx (treeTab rg n p a env d cs′ mq)
      twf-tab n p a env d e cs′ HM.Nothing  h = tt
      twf-tab n p a env d e cs′ (HM.Just q) h = wf-in env d e h , twf-arms n (a ∷ p) env d (caseTargets cs′)

      twf-arms : ∀ n p env d ts → AWF wx (treeArms rg n p env d ts)
      twf-arms n p env d []       = tt
      twf-arms n p env d (t ∷ ts) = twf-at n p env d t , twf-arms n p env d ts

    twf-rif : ∀ env y m c (mq : HM.Maybe XC) {T′} → condIn rg env [] c ≡ mq → rootIf rg fu env y m mq ≡ HM.Just T′ → TWF wx T′
    twf-rif env y m c HM.Nothing  e ()
    twf-rif env y m c (HM.Just q) e refl = wfc-in env [] c e , twf-at fu (a0 ∷ []) env [] y , twf-at fu (a0 ∷ []) env [] m

    twf-rtab : ∀ env e cs0 (mq : HM.Maybe XE) {T′} → xeIn rg env [] e ≡ mq → rootTab rg fu env cs0 mq ≡ HM.Just T′ → TWF wx T′
    twf-rtab env e cs0 HM.Nothing  h ()
    twf-rtab env e cs0 (HM.Just q) h refl = wf-in env [] e h , twf-arms fu (a0 ∷ []) env [] (caseTargets cs0)

    twf-root : ∀ env tm {T′} → rootTree rg fu env tm ≡ HM.Just T′ → TWF wx T′
    twf-root env (TIf c y m)     h = twf-rif env y m c (condIn rg env [] c) refl h
    twf-root env (TSwitch e cs0) h = twf-rtab env e cs0 (xeIn rg env [] e) refl h
    twf-root env (TRet _)        ()
    twf-root env (TFall _)       ()
    twf-root env (TGoto _)       ()
    twf-root env TEnd            ()

    -- An arm of a table: the tree at its target.
    pick-by : ∀ n p env d t ts a2 w → In a2 (t ∷ ts) → (∀ (i : In a2 ts) → runPick (treeArms rg n p env d ts) a2 w ≡ runTree (treeAt rg n p env d a2) w)
            → (c : Bool) → (t == a2) ≡ c
            → (if c then runTree (treeAt rg n p env d t) w else runPick (treeArms rg n p env d ts) a2 w) ≡ runTree (treeAt rg n p env d a2) w
    pick-by n p env d t ts a2 w i ih True  c = cong (λ k → runTree (treeAt rg n p env d k) w) (equality t a2 c)
    pick-by n p env d t ts .t w in-here      ih False c = magic (T≢F (equality' t t refl) c)
    pick-by n p env d t ts a2 w (in-there i) ih False c = ih i

    pick-at : ∀ n p env d ts a2 w → In a2 ts → runPick (treeArms rg n p env d ts) a2 w ≡ runTree (treeAt rg n p env d a2) w
    pick-at n p env d (t ∷ ts) a2 w i = pick-by n p env d t ts a2 w i (pick-at n p env d ts a2 w) (t == a2) refl

    arm-inner : ∀ n p env d ts a2 z → In a2 ts → In z (innerT (treeAt rg n p env d a2)) → In z (innerArms (treeArms rg n p env d ts))
    arm-inner n p env d (t ∷ ts) .t z in-here      j = in-++l (innerT (treeAt rg n p env d t)) _ j
    arm-inner n p env d (t ∷ ts) a2 z (in-there i) j = in-++r (innerT (treeAt rg n p env d t)) _ (arm-inner n p env d ts a2 z i j)

    -- -----------------------------------------------------------------------
    -- What the region sets is dead where the switch goes

    nl-by : ∀ (Ls ov : List String) n → any (λ y → memberN y Ls) ov ≡ False → n ∈N Ls → (c : Bool) → memberN n ov ≡ c → n ∉N ov
    nl-by Ls ov n h t False c = c
    nl-by Ls ov n h t True  c = magic (T≢F t (any-no (λ y → memberN y Ls) ov h n c))

    dead-r : ∀ E → In E (caseTargets cs) → ∀ r → deadAt cfg byO stO (caseTargets cs) r ≡ True
           → ∀ n → n ∈N L E → n ∉N lcOverlaps cfg (regName r)
    dead-r E iE r h n t =
      nl-by (L E) (lcOverlaps cfg (regName r)) n
            (not-T (all-in (λ t → not (anyLive (succNeeds cfg byO stO t) (lcOverlaps cfg (regName r)))) (caseTargets cs) h E iE))
            t (memberN n (lcOverlaps cfg (regName r))) refl

    dead-T : ∀ E → In E (caseTargets cs) → ∀ z → In z (innerKids T) → ∀ b → lookupM z byB ≡ HM.Just b → NoLive (L E) (bStmts b)
    dead-T E iE z i b hb r ir =
      dead-r E iE r
        (all-in (deadAt cfg byO stO (caseTargets cs)) (assignsOf (bStmts b))
           (subst (λ m → maybe True (λ b → all (deadAt cfg byO stO (caseTargets cs)) (assignsOf (bStmts b))) m ≡ True) hb
                  (all-in (innerDead cfg byB byO stO (caseTargets cs)) (innerKids T) deadT z i))
           r (nm-in ir))

    -- -----------------------------------------------------------------------
    -- A visit of the root: its end in both runs, x's value, where it goes

    -- (L a parameter: checking the fields would otherwise unfold the
    -- liveness, far too big)
    record CtxL (LL : Integer → NameSet) : Set where
      constructor ctx
      field
        σr σt : St
        v     : ℕ
        E     : Integer
        ex    : evalS σr x ≡ just v
        lt    : v ℕ.< 2 ℕ.^ bits wx
        agE   : Agree cfg RF (LL E) σr σt
    open CtxL public

    Ctx : Set
    Ctx = CtxL L

    -- In the region: the bindings hold, what is live where it leaves is as
    -- at the root's end.
    record WSL (LL : Integer → NameSet) (C : CtxL LL) (env : Env) (d : List String) (σ : St) : Set where
      constructor ws
      field
        w-env   : EnvOK env (σr C) σ
        w-clean : Clean d (σr C) σ
        w-mem   : SameMem σ (σr C)
        w-ok    : Ok (regs σ)
        w-live  : SameOn (LL (E C)) (σr C) σ
    open WSL public

    WS : Ctx → Env → List String → St → Set
    WS = WSL L

    DeadT : Ctx → Tree → Set
    DeadT C t = ∀ a → In a (innerT t) → ∀ b → lookupM a byB ≡ HM.Just b → NoLive (L (E C)) (bStmts b)

    -- Cut in the region, or on from where the switch goes.
    WalkR : Ctx → List Event → Final → Set
    WalkR C e fin = (fin ≡ fCut × e ≡ []) ⊎ Done us (E C) (σt C) e fin

    exit-agree : ∀ C {env d σ} → WS C env d σ → Agree cfg RF (L (E C)) σ (σt C)
    exit-agree C W =
      agree (λ n t → trans (sym (w-live W n t)) (same (agE C) n t)) (λ a → trans (w-mem W a) (mem (agE C) a)) (w-ok W) (ok₂ (agE C))

    ws-step : ∀ C {env d σ env′ d′ σ1 e1} → WS C env d σ → RegRes (L (E C)) (σr C) σ env′ d′ σ1 e1 → WS C env′ d′ σ1
    ws-step C W R = ws (r-env R) (r-clean R) (r-mem R) (r-ok R) (λ n t → trans (w-live W n t) (r-live R n t))

    quiet-w : ∀ C {e1 e2 fin} → e1 ≡ [] → WalkR C e2 fin → WalkR C (e1 ++ˡ e2) fin
    quiet-w C refl w = w

    cond-by : ∀ C env d c {q σ k} → WS C env d σ → Σ Expr (λ e′ → substR MI env d c ≡ HM.Just e′ × toXC x e′ ≡ HM.Just q)
            → evalS σ c ≡ just k → condXI q (+ v C) ≡ + k
    cond-by C env d c W (e′ , hs , hx) ec =
      XS.Values.xc-val (mach F (σr C)) x (v C) (ex C) (lt C) e′
        (n-ty (subR-v (w-env W) (w-clean W) (w-mem W) c hs ec)) hx (n-val (subR-v (w-env W) (w-clean W) (w-mem W) c hs ec))

    cond-val : ∀ C env d c {q σ k} → WS C env d σ → condIn rg env d c ≡ HM.Just q → evalS σ c ≡ just k → condXI q (+ v C) ≡ + k
    cond-val C env d c W hq ec = cond-by C env d c W (cond-split (substR MI env d c) hq) ec

    xe-by : ∀ C env d e {q σ k} → WS C env d σ → Σ Expr (λ e′ → substR MI env d e ≡ HM.Just e′ × toXE x e′ ≡ HM.Just q)
          → evalS σ e ≡ just k → evalXI q (+ v C) ≡ + k
    xe-by C env d e W (e′ , hs , hx) ek =
      XS.Values.xe-int (mach F (σr C)) x (v C) (ex C) (lt C) e′
        (n-ty (subR-v (w-env W) (w-clean W) (w-mem W) e hs ek)) hx (n-val (subR-v (w-env W) (w-clean W) (w-mem W) e hs ek))

    xe-val : ∀ C env d e {q σ k} → WS C env d σ → xeIn rg env d e ≡ HM.Just q → evalS σ e ≡ just k → evalXI q (+ v C) ≡ + k
    xe-val C env d e W hq ek = xe-by C env d e W (xe-split (substR MI env d e) hq) ek

    -- Where a table goes, in the tree: the tree at the arm's target.
    tab-go : ∀ C n p env d e cs′ q {σ k a2} → WS C env d σ → xeIn rg env d e ≡ HM.Just q → evalS σ e ≡ just k
           → caseFor cs′ (+ k) ≡ HM.Just a2
           → runArm (treeArms rg n p env d (caseTargets cs′)) (caseFor cs′ (evalXI q (+ v C))) (+ v C) ≡ HM.Just (E C)
           → runTree (treeAt rg n p env d a2) (+ v C) ≡ HM.Just (E C)
    tab-go C n p env d e cs′ q {a2 = a2} W hq ek cw hE =
      trans (sym (pick-at n p env d (caseTargets cs′) a2 (+ v C) (case-in cs′ (+ _) a2 cw)))
            (trans (sym (cong (λ m → runArm (treeArms rg n p env d (caseTargets cs′)) m (+ v C))
                              (trans (cong (caseFor cs′) (xe-val C env d e W hq ek)) cw)))
                   hE)

    exec-at : ∀ {a b b′ σ σ′ e} → lookupM a byB ≡ HM.Just b′ → lookupM a byB ≡ HM.Just b → Exec σ (bStmts b′) σ′ e → Exec σ (bStmts b) σ′ e
    exec-at h hb x = subst (λ y → Exec _ (bStmts y) _ _) (hj-inj (trans (sym h) hb)) x

