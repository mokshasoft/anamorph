-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Control, which agda2hs compiles.)
--
-- A branch whose sides only say whether it was taken, made the condition's
-- value (Control's values), and foldConds as a whole: each run of the input
-- is a run of the output. Up to the branch a run is the same; then it went
-- through one of the two blocks that set the register, and now goes through
-- the one that sets it to the condition, which is what the other set.
module Anamorph.Flow.Control.Value where

open import Haskell.Prelude hiding (Eq; _<_; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _,_,_)
import Haskell.Prelude as HP
open import Haskell.Prim using (magic)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Nat.Base using (ℕ; _<_; s≤s; _≡ᵇ_) renaming (zero to z; suc to 1+)
open import Data.Integer.Base using (+_; -[1+_])
open import Relation.Binary.PropositionalEquality using (sym; cong; trans; subst)
import Haskell.Prim.Maybe as HM

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Typing
open import Anamorph.IR.Range using (range)
open import Anamorph.IR.Simplify.Typing using (eqW-sound)
open import Anamorph.Flow.Cases.Conds using (eqI-ok)
open import Anamorph.Prim using (eqI)
open import Anamorph.Word using (mod2)
open import Anamorph.C.Check using (negT)
open import Anamorph.C.Check.Neg using (module Neg1)
open import Anamorph.Flow.Live using (LiveCfg; byAddr; predMap)
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Live.Dse using (map-map)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Graph
open import Anamorph.Flow.Control
open import Anamorph.Flow.Control.Sim
open import Anamorph.Prim.Names using (AddrMap; lookupM; fromListM)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there; lookup-keyed; fmapM; keyed)
open import Anamorph.Prim.Names.Laws using (&&-T)
open import Anamorph.Flow.Prop.Seeds using (NoDupK; nodup-uniq; lookup-uniq; UniqK)
open import Anamorph.Flow.Prop.GraphSim using (go-succ; found-in; found-at)
open import Haskell.Law.Eq.Def using (equality; eqReflexivity)
open import Haskell.Law.Eq.Instances using (iLawfulEqInteger; iLawfulEqList; iLawfulEqMaybe)

-- ---------------------------------------------------------------------------
-- What the checks say

reg-ext : ∀ (r q : Reg) → regName r ≡ regName q → regW r ≡ regW q → r ≡ q
reg-ext (MkReg _ _) (MkReg _ _) refl refl = refl

≡ᵇ-same : ∀ m → (m ≡ᵇ m) ≡ True
≡ᵇ-same z      = refl
≡ᵇ-same (1+ m) = ≡ᵇ-same m

eqI-refl : ∀ a → eqI a a ≡ True
eqI-refl (+ m)    = ≡ᵇ-same m
eqI-refl -[1+ m ] = ≡ᵇ-same m

none-just : ∀ {A B : Set} {m : HP.Maybe A} {x : A} → m ≡ HP.Nothing → m ≡ HP.Just x → B
none-just refl ()

-- A block that is an arm.
record IsArm (mb : HP.Maybe Block) (r : Reg) (v : Bool) (j : Integer) : Set where
  constructor isArm
  field
    i-b  : Block
    i-x  : Expr
    i-at : mb ≡ HP.Just i-b
    i-ss : bStmts i-b ≡ Assign r i-x ∷ []
    i-x1 : bitOf i-x ≡ HP.Just v
    i-to : toOf (bTerm i-b) ≡ HP.Just j
open IsArm

armW-inv : ∀ q mv mj {r v j} → armWith q mv mj ≡ HP.Just (MkArm r v j) → (q ≡ r) × ((mv ≡ HP.Just v) × (mj ≡ HP.Just j))
armW-inv q (HP.Just v) (HP.Just j) refl = refl , refl , refl
armW-inv q (HP.Just _) HP.Nothing  ()
armW-inv q HP.Nothing  _           ()

arm-inv′ : ∀ b (ss : List Stmt) t {r v j} → bStmts b ≡ ss → bTerm b ≡ t → armS ss t ≡ HP.Just (MkArm r v j) → IsArm (HP.Just b) r v j
arm-inv′ b (Assign q x ∷ []) t es et h = at-q (armW-inv q (bitOf x) (toOf t) h)
  where
    at-q : ∀ {r v j} → (q ≡ r) × ((bitOf x ≡ HP.Just v) × (toOf t ≡ HP.Just j)) → IsArm (HP.Just b) r v j
    at-q (refl , e1 , e2) = isArm b x refl es e1 (trans (cong toOf et) e2)

arm-inv : ∀ mb {r v j} → armOf mb ≡ HP.Just (MkArm r v j) → IsArm mb r v j
arm-inv HP.Nothing  ()
arm-inv (HP.Just b) h = arm-inv′ b (bStmts b) (bTerm b) refl refl h

-- A branch that is a value.
record IsSite (entry : Integer) (bm : AddrMap Block) (preds : AddrMap (List Integer)) (a : Integer) (t : Term) (g : Integer) (e : Expr) : Set where
  constructor isSite
  field
    s-c    : Expr
    s-n    : Integer
    s-r    : Reg
    s-v    : Bool
    s-u    : Bool
    s-j    : Integer
    s-t    : t ≡ TIf s-c g s-n
    s-en   : (g /= entry) ≡ True
    s-pr   : (lookupM g preds == HP.Just (a ∷ [])) ≡ True
    s-x    : IsArm (lookupM g bm) s-r s-v s-j
    s-y    : IsArm (lookupM s-n bm) s-r s-u s-j
    s-vu   : not (s-v == s-u) ≡ True
    s-e    : e ≡ widen (regW s-r) (if s-v then s-c else negT s-c)
open IsSite

record IsValue (c : Expr) (ma mb : HP.Maybe Arm) (e : Expr) : Set where
  constructor isValue
  field
    v-r : Reg
    v-v : Bool
    v-u : Bool
    v-j : Integer
    v-a : ma ≡ HP.Just (MkArm v-r v-v v-j)
    v-b : mb ≡ HP.Just (MkArm v-r v-u v-j)
    v-n : not (v-v == v-u) ≡ True
    v-e : e ≡ widen (regW v-r) (if v-v then c else negT c)
open IsValue

val-at : ∀ {c r v j q u k e} → (regName r == regName q) ≡ True → eqW (regW r) (regW q) ≡ True → eqI j k ≡ True → not (v == u) ≡ True
       → HP.Just (widen (regW r) (if v then c else negT c)) ≡ HP.Just e → IsValue c (HP.Just (MkArm r v j)) (HP.Just (MkArm q u k)) e
val-at {c} {r} {v} {j} {q} {u} {k} en ew ej nv refl =
  isValue r v u j refl
    (trans (cong (λ x → HP.Just (MkArm x u k)) (sym (reg-ext r q (equality (regName r) (regName q) en) (eqW-sound (regW r) (regW q) ew))))
           (cong (λ x → HP.Just (MkArm r u x)) (sym (eqI-ok j k ej))))
    nv refl

value-inv : ∀ c ma mb {e} → valueE c ma mb ≡ HP.Just e → IsValue c ma mb e
value-inv c (HP.Just (MkArm r v j)) (HP.Just (MkArm q u k)) h = go (if-just _ h)
  where
    go : ∀ {e} → ((regName r == regName q && eqW (regW r) (regW q) && eqI j k && not (v == u)) ≡ True) × (HP.Just (widen (regW r) (if v then c else negT c)) ≡ HP.Just e)
       → IsValue c (HP.Just (MkArm r v j)) (HP.Just (MkArm q u k)) e
    go (b , e) = val-at {c} (HP.fst (&&-T b)) (HP.fst (&&-T (HP.snd (&&-T {regName r == regName q} b))))
                        (HP.fst (&&-T (HP.snd (&&-T {eqW (regW r) (regW q)} (HP.snd (&&-T {regName r == regName q} b))))))
                        (HP.snd (&&-T {eqI j k} (HP.snd (&&-T {eqW (regW r) (regW q)} (HP.snd (&&-T {regName r == regName q} b)))))) e
value-inv c (HP.Just (MkArm _ _ _)) HP.Nothing ()
value-inv c HP.Nothing  _           ()

pair-g : ∀ {g g′ : Integer} {e e′ : Expr} → (g HP., e) ≡ (g′ HP., e′) → (g ≡ g′) × (e ≡ e′)
pair-g refl = refl , refl

site-inv : ∀ entry bm preds a t {g e} → siteT entry bm preds a t ≡ HP.Just (g HP., e) → IsSite entry bm preds a t g e
site-inv entry bm preds a (TIf c g n) h = go (if-just _ h)
  where
    V : HP.Maybe Expr
    V = valueE c (armOf (lookupM g bm)) (armOf (lookupM n bm))
    fin : ∀ {e′} → (g /= entry) ≡ True → (lookupM g preds == HP.Just (a ∷ [])) ≡ True → IsValue c (armOf (lookupM g bm)) (armOf (lookupM n bm)) e′
        → IsSite entry bm preds a (TIf c g n) g e′
    fin b1 b3 (isValue r v u j ea eb nv ee) = isSite c n r v u j refl b1 b3 (arm-inv (lookupM g bm) ea) (arm-inv (lookupM n bm) eb) nv ee
    at : ∀ {g′ e′} → (g /= entry) ≡ True → (lookupM g preds == HP.Just (a ∷ [])) ≡ True
       → Σ Expr (λ x → (V ≡ HP.Just x) × ((g′ HP., e′) ≡ (g HP., x))) → IsSite entry bm preds a (TIf c g n) g′ e′
    at b1 b3 (x , vx , refl) = fin b1 b3 (value-inv c _ _ vx)
    go : ∀ {g′ e′} → ((g /= entry && g /= n && lookupM g preds == HP.Just (a ∷ [])) ≡ True) × (fmap (λ e → (g HP., e)) V ≡ HP.Just (g′ HP., e′))
       → IsSite entry bm preds a (TIf c g n) g′ e′
    go (b , e) = at (HP.fst (&&-T b)) (HP.snd (&&-T {g /= n} (HP.snd (&&-T {g /= entry} b)))) (fmap-just (λ e → (g HP., e)) V e)
site-inv entry bm preds a (TRet _)      ()
site-inv entry bm preds a (TFall _)     ()
site-inv entry bm preds a (TGoto _)     ()
site-inv entry bm preds a (TSwitch _ _) ()
site-inv entry bm preds a TEnd          ()

-- A block that goes on to one place is no branch.
to-site : ∀ entry bm preds a t {j} → toOf t ≡ HP.Just j → siteT entry bm preds a t ≡ HP.Nothing
to-site entry bm preds a (TFall _) _ = refl
to-site entry bm preds a (TGoto _) _ = refl

to-succ : ∀ t {j} → toOf t ≡ HP.Just j → In j (succsOf t)
to-succ (TFall _) refl = in-here
to-succ (TGoto _) refl = in-here

-- ---------------------------------------------------------------------------
-- The negation of a test is one

negT-t : ∀ c → c ∶ W1 → negT c ∶ W1
negT-t (Rel Eq a b)  (tRel x y)  = tRel x y
negT-t (Rel Ne a b)  (tRel x y)  = tRel x y
negT-t (Rel Lt a b)  (tRel x y)  = tRel x y
negT-t (Rel Le a b)  (tRel x y)  = tRel x y
negT-t (Rel Gt a b)  (tRel x y)  = tRel x y
negT-t (Rel Ge a b)  (tRel x y)  = tRel x y
negT-t (Rel ULt a b) (tRel x y)  = tRel x y
negT-t (Rel ULe a b) (tRel x y)  = tRel x y
negT-t (Rel UGt a b) (tRel x y)  = tRel x y
negT-t (Rel UGe a b) (tRel x y)  = tRel x y
negT-t (Rel (FpIs o) a b) t      = tNot t
negT-t (Logic LAnd a b) (tLogic x y) = tLogic (negT-t a x) (negT-t b y)
negT-t (Logic LOr a b)  (tLogic x y) = tLogic (negT-t a x) (negT-t b y)
negT-t (Not a)       (tNot x)    = x
negT-t (Const w k)   t           = tNot t
negT-t (RegE r)      t           = tNot t
negT-t (MemE w a)    t           = tNot t
negT-t (Bin o a b)   t           = tNot t
negT-t (Shift o a b) t           = tNot t
negT-t (Un o a)      t           = tNot t
negT-t (ZExt w a)    t           = tNot t
negT-t (SExt w a)    t           = tNot t
negT-t (Trunc w a)   t           = tNot t
negT-t (Sel c a b)   t           = tNot t
negT-t (Unk w x)     t           = tNot t

bitN : Bool → ℕ
bitN True  = 1
bitN False = 0

below-2 : ∀ {v} → 1+ v < 2 → v ≡ 0
below-2 {z}    _                 = refl
below-2 {1+ _} (s≤s (s≤s ()))

-- valued, in its steps.
valued-eq : ∀ entry bs → valued entry bs ≡ pruneUnreachable entry (values entry bs)
valued-eq entry []       = refl
valued-eq entry (b ∷ bs) = refl

module Values (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd : World) (FO : FloatsOK cfg F) where
  open Run cfg F RF Wd
  open Graph cfg F RF Wd
  open RegFile RF using (Fits)
  private module S = Sim cfg F RF Wd FO

  one : ∀ σ c {v} → c ∶ W1 → evalS σ c ≡ just (1+ v) → evalS σ c ≡ just 1
  one σ c tc h = trans h (cong (λ x → just (1+ x)) (below-2 (range (mach F σ) tc h)))

  -- The bit a literal is.
  bit-val : ∀ σ x {b} → bitOf x ≡ HP.Just b → evalS σ x ≡ just (bitN b)
  bit-val σ (Const w k) h = lit w k h
    where
      one-w : ∀ w → mod2 (bits w) (+ 1) ≡ 1
      one-w W1  = refl
      one-w W8  = refl
      one-w W16 = refl
      one-w W32 = refl
      one-w W64 = refl
      zero-w : ∀ w → mod2 (bits w) (+ 0) ≡ 0
      zero-w W1  = refl
      zero-w W8  = refl
      zero-w W16 = refl
      zero-w W32 = refl
      zero-w W64 = refl
      lit0 : ∀ w k (c : Bool) → eqI k (+ 0) ≡ c → ∀ {b} → (if c then HP.Just False else HP.Nothing) ≡ HP.Just b → just (mod2 (bits w) k) ≡ just (bitN b)
      lit0 w k True e refl = cong just (trans (cong (mod2 (bits w)) (eqI-ok k (+ 0) e)) (zero-w w))
      lit1 : ∀ w k (c : Bool) → eqI k (+ 1) ≡ c → ∀ {b} → (if c then HP.Just True else (if eqI k (+ 0) then HP.Just False else HP.Nothing)) ≡ HP.Just b
           → just (mod2 (bits w) k) ≡ just (bitN b)
      lit1 w k True  e refl = cong just (trans (cong (mod2 (bits w)) (eqI-ok k (+ 1) e)) (one-w w))
      lit1 w k False e h    = lit0 w k (eqI k (+ 0)) refl h
      lit : ∀ w k {b} → bitOf (Const w k) ≡ HP.Just b → just (mod2 (bits w) k) ≡ just (bitN b)
      lit w k h = lit1 w k (eqI k (+ 1)) refl h

  widen-v : ∀ σ w c → evalS σ (widen w c) ≡ evalS σ c
  widen-v σ W1  c = refl
  widen-v σ W8  c = refl
  widen-v σ W16 c = refl
  widen-v σ W32 c = refl
  widen-v σ W64 c = refl

  neg-1 : ∀ σ c → c ∶ W1 → evalS σ c ≡ just 0 → evalS σ (negT c) ≡ just 1
  neg-1 σ c tc h = one σ (negT c) (negT-t c tc) (proj₂ (Neg1.negT-F (mach F σ) c h))

  -- Taken: what the side taken sets. Not taken: what the other does.
  val-T : ∀ σ c (v : Bool) {x} → c ∶ W1 → evalS σ c ≡ just (1+ x) → evalS σ (if v then c else negT c) ≡ just (bitN v)
  val-T σ c True  tc h = one σ c tc h
  val-T σ c False tc h = Neg1.negT-T (mach F σ) c h

  val-F : ∀ σ c (v u : Bool) → not (v == u) ≡ True → c ∶ W1 → evalS σ c ≡ just 0 → evalS σ (if v then c else negT c) ≡ just (bitN u)
  val-F σ c True  False _ tc h = h
  val-F σ c False True  _ tc h = neg-1 σ c tc h
  val-F σ c True  True  () tc h
  val-F σ c False False () tc h

  module Of (entry : Integer) (bs : List Block) (ND : NoDupK bStart bs) (T : CondsT bs) where
    bm : AddrMap Block
    bm = byAddr bs
    preds : AddrMap (List Integer)
    preds = predMap bs
    h : Block → Block
    h = valueB entry bm preds
    out : List Block
    out = values entry bs
    U : UniqK bStart bs
    U = nodup-uniq bStart bs ND

    siteOf : Block → HP.Maybe (Integer HP.× Expr)
    siteOf b = siteT entry bm preds (bStart b) (bTerm b)
    armSite : Block → HP.Maybe (Integer HP.× Expr)
    armSite b = siteAt entry bm preds (predBlock bm (onlyPred (lookupM (bStart b) preds)))

    by-out : ∀ a → lookupM a (byAddr out) ≡ fmapM h (lookupM a bm)
    by-out a = trans (cong (λ q → lookupM a (fromListM q)) (map-map (λ b → (bStart b HP., b)) h bs)) (lookup-keyed bStart h a bs)

    look : ∀ {a b} → lookupM a bm ≡ HM.Just b → lookupM a (byAddr out) ≡ HM.Just (h b)
    look {a} l = trans (by-out a) (cong (fmapM h) l)

    look-none : ∀ {a} → lookupM a bm ≡ HM.Nothing → lookupM a (byAddr out) ≡ HM.Nothing
    look-none {a} l = trans (by-out a) (cong (fmapM h) l)

    -- A block whose statements stay.
    Plain : Block → Set
    Plain b = bStmts (h b) ≡ bStmts b

    PlainAt : Integer → Set
    PlainAt y = ∀ b → lookupM y bm ≡ HM.Just b → Plain b

    -- Reached from a block that is no such branch.
    plain-p : ∀ w b y → In w bs → In y (succsOf (bTerm w)) → bStart b ≡ y → siteOf w ≡ HP.Nothing
            → ∀ (ps : HP.Maybe (List Integer)) → lookupM (bStart b) preds ≡ ps
            → stmtsV (bStart b) (bStmts b) (siteAt entry bm preds (predBlock bm (onlyPred ps))) ≡ bStmts b
    plain-p w b y iw is eb no HP.Nothing             e = refl
    plain-p w b y iw is eb no (HP.Just [])           e = refl
    plain-p w b y iw is eb no (HP.Just (_ ∷ _ ∷ _))  e = refl
    plain-p w b y iw is eb no (HP.Just (a ∷ []))     e =
      cong (stmtsV (bStart b) (bStmts b)) (trans (cong (siteAt entry bm preds) (trans (cong (λ q → lookupM q bm) (sym wa)) (lookup-uniq bStart bs w U iw))) no)
      where
        wa : bStart w ≡ a
        wa = pred-one bs w b a iw (subst (λ q → In q (succsOf (bTerm w))) (sym eb) is)
                      (subst (λ q → (q == HP.Just (a ∷ [])) ≡ True) (sym e) (eqReflexivity (HP.Just (a ∷ []))))

    plain-from : ∀ w y → In w bs → In y (succsOf (bTerm w)) → siteOf w ≡ HP.Nothing → PlainAt y
    plain-from w y iw is no b l = plain-p w b y iw is (found-at bs y b l) no (lookupM (bStart b) preds) refl

    -- The entry: no branch's block.
    plain-e : ∀ b (m : HP.Maybe Block) → bStart b ≡ entry → stmtsV (bStart b) (bStmts b) (siteAt entry bm preds m) ≡ bStmts b
    plain-e b HP.Nothing  e = refl
    plain-e b (HP.Just a) e = at (siteT entry bm preds (bStart a) (bTerm a)) refl
      where
        ne : ∀ g x (c : Bool) → eqI g (bStart b) ≡ c → (g /= entry) ≡ True → (if c then setV x (bStmts b) else bStmts b) ≡ bStmts b
        ne g x True  q n = magic (neqI g entry n (trans (eqI-ok g (bStart b) q) e))
        ne g x False q n = refl
        at : ∀ (s : HP.Maybe (Integer HP.× Expr)) → siteT entry bm preds (bStart a) (bTerm a) ≡ s → stmtsV (bStart b) (bStmts b) s ≡ bStmts b
        at HP.Nothing           q = refl
        at (HP.Just (g HP., x)) q = ne g x (eqI g (bStart b)) refl (s-en (site-inv entry bm preds (bStart a) (bTerm a) q))

    plain-entry : PlainAt entry
    plain-entry b l = plain-e b (predBlock bm (onlyPred (lookupM (bStart b) preds))) (found-at bs entry b l)

    -- The one a branch sets its value in.
    set-in : ∀ w g e b → In w bs → siteOf w ≡ HP.Just (g HP., e) → lookupM g bm ≡ HM.Just b → (lookupM g preds == HP.Just (bStart w ∷ [])) ≡ True
           → ∀ {r x} → bStmts b ≡ Assign r x ∷ [] → bStmts (h b) ≡ Assign r e ∷ []
    set-in w g e b iw sw lb pr {r} {x} es =
      trans (cong (stmtsV (bStart b) (bStmts b)) site)
            (trans (if-T′ (trans (cong (eqI g) bg) (eqI-refl g))) (cong (setV e) es))
      where
        bg : bStart b ≡ g
        bg = found-at bs g b lb
        pe : lookupM (bStart b) preds ≡ HP.Just (bStart w ∷ [])
        pe = trans (cong (λ q → lookupM q preds) bg) (equality (lookupM g preds) (HP.Just (bStart w ∷ [])) pr)
        site : armSite b ≡ HP.Just (g HP., e)
        site = trans (cong (λ q → siteAt entry bm preds (predBlock bm (onlyPred q))) pe)
                     (trans (cong (siteAt entry bm preds) (lookup-uniq bStart bs w U iw)) sw)

    exec-arm : ∀ {σ σ′ ev ss q x m} → ss ≡ Assign q x ∷ [] → evalS σ x ≡ just m → Exec σ ss σ′ ev → (σ′ ≡ setReg q m σ) × (Fits q × (ev ≡ []))
    exec-arm refl hx (xCons (xAssign hv ft) xNil) = cong (λ n → setReg _ n _) (S.jn-inj (trans (sym hv) hx)) , ft , refl

    no-cut : ∀ {σ ev ss q x} {A : Set} → ss ≡ Assign q x ∷ [] → ExecCut σ ss ev → A
    no-cut refl (cHere ())
    no-cut refl (cThere _ ())

    go-to : ∀ {σ t j nx} → toOf t ≡ HP.Just j → Go σ t nx → nx ≡ goTo j
    go-to refl gFall = refl
    go-to refl gGoto = refl

    to-go : ∀ {σ t j} → toOf t ≡ HP.Just j → Go σ t (goTo j)
    to-go {t = TFall _} refl = gFall
    to-go {t = TGoto _} refl = gGoto

    -- Both sides, in the block the value is set in.
    record Side (w : Block) (g : Integer) (e : Expr) (y : Integer) (σ : St) : Set where
      field
        d-I   : IsSite entry bm preds (bStart w) (bTerm w) g e
        d-in  : In w bs
        d-s   : siteOf w ≡ HP.Just (g HP., e)
        d-u   : Bool
        d-arm : IsArm (lookupM y bm) (s-r d-I) d-u (s-j d-I)
        d-v   : evalS σ e ≡ just (bitN d-u)
      X : Block
      X = i-b (s-x d-I)
      X-in : In X bs
      X-in = found-in bs g X (i-at (s-x d-I))
      X-look : lookupM g (byAddr out) ≡ HM.Just (h X)
      X-look = look (i-at (s-x d-I))
      X-ss : bStmts (h X) ≡ Assign (s-r d-I) e ∷ []
      X-ss = set-in w g e X d-in d-s (i-at (s-x d-I)) (s-pr d-I) (i-ss (s-x d-I))
      X-no : siteOf X ≡ HP.Nothing
      X-no = to-site entry bm preds (bStart X) (bTerm X) (i-to (s-x d-I))
      X-to : toOf (bTerm (h X)) ≡ HP.Just (s-j d-I)
      X-to = trans (cong (λ q → toOf (endV (bTerm X) q)) X-no) (i-to (s-x d-I))
      j-plain : PlainAt (s-j d-I)
      j-plain = plain-from X (s-j d-I) X-in (to-succ (bTerm X) (i-to (s-x d-I))) X-no
      X-exec : Fits (s-r d-I) → Exec σ (bStmts (h X)) (setReg (s-r d-I) (bitN d-u) σ) []
      X-exec ft = subst (λ q → Exec σ q (setReg (s-r d-I) (bitN d-u) σ) []) (sym X-ss) (xCons (xAssign d-v ft) xNil)
      -- what a run of the side's own block did
      B-exec : ∀ {b σ′ ev} → lookupM y bm ≡ HM.Just b → Exec σ (bStmts b) σ′ ev → (σ′ ≡ setReg (s-r d-I) (bitN d-u) σ) × (Fits (s-r d-I) × (ev ≡ []))
      B-exec l x = exec-arm (trans (cong bStmts (S.jb-inj (trans (sym l) (i-at d-arm)))) (i-ss d-arm)) (bit-val σ (i-x d-arm) (i-x1 d-arm)) x
      B-cut : ∀ {b ev} {A : Set} → lookupM y bm ≡ HM.Just b → ExecCut σ (bStmts b) ev → A
      B-cut l c = no-cut (trans (cong bStmts (S.jb-inj (trans (sym l) (i-at d-arm)))) (i-ss d-arm)) c
      B-go : ∀ {b σ′ nx} → lookupM y bm ≡ HM.Just b → Go σ′ (bTerm b) nx → nx ≡ goTo (s-j d-I)
      B-go l g′ = go-to (trans (cong (λ q → toOf (bTerm q)) (S.jb-inj (trans (sym l) (i-at d-arm)))) (i-to d-arm)) g′
    open Side

    mutual
      vs : ∀ {y σ e fin} → PlainAt y → Runs bs y σ e fin → Runs out y σ e fin
      vs p rCut = rCut
      vs p (rOut n) = rOut (look-none n)
      vs p (rStop {b = w} l x) = rStop (look l) (subst (λ q → Exec _ q _ _) (sym (p w l)) x)
      vs p (rStopIn {b = w} l c) = rStopIn (look l) (subst (λ q → ExecCut _ q _) (sym (p w l)) c)
      vs p (rBlock {b = w} l x g th) = vs-blk w l (subst (λ q → Exec _ q _ _) (sym (p w l)) x) g th (siteOf w) refl

      vs-blk : ∀ {y σ σ′ e e′ nx fin} w → lookupM y bm ≡ HM.Just w → Exec σ (bStmts (h w)) σ′ e → Go σ′ (bTerm w) nx → Then bs nx σ′ e′ fin
             → ∀ s → siteOf w ≡ s → Runs out y σ (e ++ˡ e′) fin
      vs-blk {y} {σ′ = σ′} w l x g th HP.Nothing q =
        rBlock (look l) x (subst (λ s → Go σ′ (endV (bTerm w) s) _) (sym q) g) (vs-then w (found-in bs y w l) q g th)
      vs-blk {y} {σ′ = σ′} w l x g th (HP.Just (k HP., e)) q =
        vs-if w (found-in bs y w l) (look l) x (subst (λ s → Go σ′ (endV (bTerm w) s) (goTo k)) (sym q) gGoto) q
              (site-inv entry bm preds (bStart w) (bTerm w) q) (subst (λ t → Go σ′ t _) (s-t (site-inv entry bm preds (bStart w) (bTerm w) q)) g) th

      vs-then : ∀ {σ e nx fin} w → In w bs → siteOf w ≡ HP.Nothing → Go σ (bTerm w) nx → Then bs nx σ e fin → Then out nx σ e fin
      vs-then w iw q g (tTo {a} r) = tTo (vs (plain-from w a iw (go-succ (bTerm w) g) q) r)
      vs-then w iw q g tRet = tRet
      vs-then w iw q g tEnd = tEnd

      vs-if : ∀ {y σ σ′ ev ev′ nx fin k e} w → In w bs → lookupM y (byAddr out) ≡ HM.Just (h w) → Exec σ (bStmts (h w)) σ′ ev → Go σ′ (bTerm (h w)) (goTo k)
            → siteOf w ≡ HP.Just (k HP., e) → (I : IsSite entry bm preds (bStart w) (bTerm w) k e) → Go σ′ (TIf (s-c I) k (s-n I)) nx → Then bs nx σ′ ev′ fin
            → Runs out y σ (ev ++ˡ ev′) fin
      vs-if {σ′ = σ′} {e = e} w iw l x g q I (gIfT c1) (tTo r) = rBlock l x g (tTo (vs-side (record
        { d-I = I ; d-in = iw ; d-s = q ; d-u = s-v I ; d-arm = s-x I
        ; d-v = trans (cong (evalS σ′) (s-e I)) (trans (widen-v σ′ (regW (s-r I)) _) (val-T σ′ (s-c I) (s-v I) (subst TermT (s-t I) (T w iw)) c1)) }) r))
      vs-if {σ′ = σ′} {e = e} w iw l x g q I (gIfF c0) (tTo r) = rBlock l x g (tTo (vs-side (record
        { d-I = I ; d-in = iw ; d-s = q ; d-u = s-u I ; d-arm = s-y I
        ; d-v = trans (cong (evalS σ′) (s-e I)) (trans (widen-v σ′ (regW (s-r I)) _) (val-F σ′ (s-c I) (s-v I) (s-u I) (s-vu I) (subst TermT (s-t I) (T w iw)) c0)) }) r))

      vs-side : ∀ {w g e y σ ev fin} → Side w g e y σ → Runs bs y σ ev fin → Runs out g σ ev fin
      vs-side D rCut = rCut
      vs-side D (rOut n) = none-just n (i-at (d-arm D))
      vs-side D (rStop l x) = side-stop D (B-exec D l x)
      vs-side D (rStopIn l c) = B-cut D l c
      vs-side D (rBlock l x g th) = side-blk D (B-exec D l x) (B-go D l g) th

      side-stop : ∀ {w g e y σ σ′ ev} (D : Side w g e y σ) → (σ′ ≡ setReg (s-r (d-I D)) (bitN (d-u D)) σ) × (Fits (s-r (d-I D)) × (ev ≡ [])) → Runs out g σ ev fCut
      side-stop D (_ , ft , refl) = rStop (X-look D) (X-exec D ft)

      side-blk : ∀ {w g e y σ σ′ ev ev′ nx fin} (D : Side w g e y σ) → (σ′ ≡ setReg (s-r (d-I D)) (bitN (d-u D)) σ) × (Fits (s-r (d-I D)) × (ev ≡ []))
               → nx ≡ goTo (s-j (d-I D)) → Then bs nx σ′ ev′ fin → Runs out g σ (ev ++ˡ ev′) fin
      side-blk D (refl , ft , refl) refl (tTo r) = rBlock (X-look D) (X-exec D ft) (to-go (X-to D)) (tTo (vs (j-plain D) r))

  values-sim : ∀ {entry bs σ e fin} → NoDupK bStart bs → CondsT bs → Runs bs entry σ e fin → Runs (values entry bs) entry σ e fin
  values-sim {entry} {bs} ND T r = Of.vs entry bs ND T (Of.plain-entry entry bs ND T) r

  -- foldConds: where the blocks have each their own start.
  fold-sim : ∀ {entry bs σ e fin} → NoDupK bStart bs → CondsT bs → Runs bs entry σ e fin → Runs (foldConds entry bs) entry σ e fin
  fold-sim {entry} {bs} ND T r =
    subst (λ q → Runs q entry _ _ _) (sym (valued-eq entry (joinConds entry bs)))
      (S.prune-sim (values-sim (proj₁ (S.join-inv entry bs ND T)) (proj₂ (S.join-inv entry bs ND T)) (S.join-sim ND T r)))
