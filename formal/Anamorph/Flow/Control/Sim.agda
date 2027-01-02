-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Control, which agda2hs compiles.)
--
-- The passes on the control flow refine what a function means:
-- every run of the input from an address is a run of the
-- output from there, with the same calls and the same end. Two bodies are
-- alike (Like) where block by block they have the same start and
-- statements and the second's end goes wherever the first's does; then
-- each run of the first is one of the second (like-sim). A pass that
-- drops blocks keeps the ones a run can reach.
module Anamorph.Flow.Control.Sim where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _,_,_)
import Haskell.Prelude as HP
open import Haskell.Prim using (magic)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.List.Base using () renaming (_++_ to _++ˡ_)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Nat.Base using (ℕ) renaming (zero to z; suc to 1+)
open import Relation.Binary.PropositionalEquality using (sym; cong; trans; subst)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Cases using (case-map)
open import Anamorph.IR.Typing using (bits; _∶_)
open import Anamorph.IR.EvalI using (bitsI; mod2I)
open import Anamorph.Prim using (eqI)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base using (_≡ᵇ_)
open import Anamorph.IR.EvalI.Model using (mod2I-okW)
open import Anamorph.IR.Simplify using (deep; notE; logicE)
open import Anamorph.IR.Simplify.Value.Base using (run)
import Anamorph.IR.Simplify.Value.Logic as VL
import Anamorph.IR.Simplify.Value.Base as VB
open import Anamorph.Word using (mod2)
open import Anamorph.IR.Eval using (module Meaning)
import Data.Maybe.Base
open import Haskell.Data.Maybe using (isJust)
open import Anamorph.Flow.Live using (LiveCfg; byAddr)
open import Anamorph.Flow.Live.Parts using (FloatsOK; fl)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Graph
open import Anamorph.Flow.Control
open import Anamorph.Prim.Names using (AddrMap; lookupM; fromListM; memberM; insertM; emptyM)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)
open import Anamorph.Flow.Live.Dse using (map-map)
open import Anamorph.Flow.Live.Parts using (all-In)
open import Anamorph.Flow.Prop.Seeds using (in-map′; in-map-inv′; NoDupK; nd-nil; nd-cons; UniqK; nodup-uniq; lookup-uniq; PredAt)
open import Anamorph.IR.Simplify using (Fuel; Done; More)
open import Anamorph.Flow.Prop.GraphSim using (go-succ; found-in; found-at; pred-in)
open import Anamorph.IR.Simplify.Typing using (notE-t; logicE-t)
open import Anamorph.Flow.Prop using (nubI)
open import Anamorph.Flow.Live using (predMap)
open import Anamorph.Prim.Names using (findWithDefaultM)
open import Data.List.Properties using (++-identityʳ)
open import Anamorph.Prim.Names.Laws using (||-T; &&-T)
open import Anamorph.Prim.Names.Maps using (lookup-keyed-just; lookup-keyed; fmapM; keyed; findWithDefault-just)
open import Haskell.Law.Eq.Def using (equality; eqReflexivity)
open import Haskell.Law.Eq.Instances using (iLawfulEqInteger; iLawfulEqList; iLawfulEqMaybe)

-- Through an if, by the condition.
if-T′ : ∀ {A : Set} {g : Bool} {x y : A} → g ≡ True → (if g then x else y) ≡ x
if-T′ {g = True} _ = refl

if-F′ : ∀ {A : Set} {g : Bool} {x y : A} → g ≡ False → (if g then x else y) ≡ y
if-F′ {g = False} _ = refl

bool′ : ∀ (b : Bool) → b ≡ True ⊎ b ≡ False
bool′ True  = inj₁ refl
bool′ False = inj₂ refl

nj : ∀ {A : Set} {x : Block} → HM.Just x ≡ HM.Nothing → A
nj ()

-- The conditions of the blocks: of one bit.
TermT : Term → Set
TermT (TIf c _ _)    = c ∶ W1
TermT (TRet _)       = ⊤
TermT (TFall _)      = ⊤
TermT (TGoto _)      = ⊤
TermT (TSwitch _ _)  = ⊤
TermT TEnd           = ⊤

CondsT : List Block → Set
CondsT bs = ∀ b → In b bs → TermT (bTerm b)

-- ---------------------------------------------------------------------------
-- A merge of foldConds: where, and what it checked

-- The blocks as they were, a and b merged into a′ (a's start and
-- statements, the end t′).
data MergeAt (a b : Block) (t′ : Term) : List Block → List Block → Set where
  mg-here  : ∀ {rest} → MergeAt a b t′ (a ∷ b ∷ rest) (MkBlock (bStart a) (bStmts a) t′ ∷ rest)
  mg-there : ∀ {x xs ys} → MergeAt a b t′ xs ys → MergeAt a b t′ (x ∷ xs) (x ∷ ys)

record Merge (entry : Integer) (preds : AddrMap (List Integer)) (xs ys : List Block) : Set where
  constructor merge
  field
    m-a  : Block
    m-b  : Block
    m-t  : Term
    m-at : MergeAt m-a m-b m-t xs ys
    m-ok : mergeA entry preds m-a m-b (bTerm m-a) ≡ HP.Just m-t
open Merge public

fmap-just : ∀ {A B : Set} (f : A → B) (m : HP.Maybe A) {y : B} → fmap f m ≡ HP.Just y → Σ A (λ x → (m ≡ HP.Just x) × (y ≡ f x))
fmap-just f (HP.Just x) refl = x , refl , refl

mg-cons : ∀ {entry preds x xs ys} → Merge entry preds xs ys → Merge entry preds (x ∷ xs) (x ∷ ys)
mg-cons (merge a b t at ok) = merge a b t (mg-there at) ok

mutual
  mg-of : ∀ entry preds a xs {ys} → mergeAt entry preds a xs ≡ HP.Just ys → Merge entry preds (a ∷ xs) ys
  mg-of entry preds a []       ()
  mg-of entry preds a (b ∷ xs) e = mg-here′ entry preds a b xs (mergeA entry preds a b (bTerm a)) refl e

  mg-here′ : ∀ entry preds a b xs (m : HP.Maybe Term) → mergeA entry preds a b (bTerm a) ≡ m → ∀ {ys}
           → mergeHere entry preds a b xs m ≡ HP.Just ys → Merge entry preds (a ∷ b ∷ xs) ys
  mg-here′ entry preds a b xs (HP.Just t) ok refl = merge a b t mg-here ok
  mg-here′ entry preds a b xs HP.Nothing  ok e    = mg-there′ entry preds a b xs (fmap-just (a ∷_) (mergeAt entry preds b xs) e)

  mg-there′ : ∀ entry preds a b xs {ys} → Σ (List Block) (λ ys′ → (mergeAt entry preds b xs ≡ HP.Just ys′) × (ys ≡ a ∷ ys′))
            → Merge entry preds (a ∷ b ∷ xs) ys
  mg-there′ entry preds a b xs (ys′ , e , refl) = mg-cons (mg-of entry preds b xs e)

mg-in : ∀ entry preds xs {ys} → mergeIn entry preds xs ≡ HP.Just ys → Merge entry preds xs ys
mg-in entry preds []       ()
mg-in entry preds (a ∷ xs) e = mg-of entry preds a xs e

-- What mergeA checked.
record MOK (entry : Integer) (preds : AddrMap (List Integer)) (a b : Block) (t′ : Term) : Set where
  constructor mok
  field
    k-c1 : Expr
    k-t1 : Integer
    k-n1 : Integer
    k-c2 : Expr
    k-t2 : Integer
    k-n2 : Integer
    k-ta : bTerm a ≡ TIf k-c1 k-t1 k-n1
    k-tb : bTerm b ≡ TIf k-c2 k-t2 k-n2
    k-nb : (k-n1 == bStart b) ≡ True
    k-tn : (k-t1 /= k-n1) ≡ True
    k-sb : null (bStmts b) ≡ True
    k-en : (bStart b /= entry) ≡ True
    k-pr : (lookupM (bStart b) preds == HP.Just (bStart a ∷ [])) ≡ True
    k-cb : combine k-c1 k-t1 k-c2 k-t2 k-n2 ≡ HP.Just t′
open MOK public

if-just : ∀ {A : Set} (c : Bool) {x : HP.Maybe A} {y : A} → (if c then x else HP.Nothing) ≡ HP.Just y → (c ≡ True) × (x ≡ HP.Just y)
if-just True  e = refl , e
if-just False ()

mok-b″ : ∀ entry preds a b c1 t1 n1 c2 t2 n2 t′ → bTerm a ≡ TIf c1 t1 n1 → bTerm b ≡ TIf c2 t2 n2 → (n1 == bStart b) ≡ True → (t1 /= n1) ≡ True
       → ((null (bStmts b) && bStart b /= entry && lookupM (bStart b) preds == HP.Just (bStart a ∷ [])) ≡ True) × (combine c1 t1 c2 t2 n2 ≡ HP.Just t′)
       → MOK entry preds a b t′
mok-b″ entry preds a b c1 t1 n1 c2 t2 n2 t′ ta tb nb tn (c , cb) =
  mok c1 t1 n1 c2 t2 n2 ta tb nb tn (HP.fst (&&-T {null (bStmts b)} c))
      (HP.fst (&&-T {bStart b /= entry} (HP.snd (&&-T {null (bStmts b)} c))))
      (HP.snd (&&-T {bStart b /= entry} (HP.snd (&&-T {null (bStmts b)} c)))) cb

mok-b′ : ∀ entry preds a b c1 t1 n1 t′ → bTerm a ≡ TIf c1 t1 n1 → (n1 == bStart b) ≡ True → (t1 /= n1) ≡ True
       → (tb : Term) → bTerm b ≡ tb → mergeB entry preds a c1 t1 b tb ≡ HP.Just t′ → MOK entry preds a b t′
mok-b′ entry preds a b c1 t1 n1 t′ ta nb tn (TIf c2 t2 n2) tb e =
  mok-b″ entry preds a b c1 t1 n1 c2 t2 n2 t′ ta tb nb tn
    (if-just (null (bStmts b) && bStart b /= entry && lookupM (bStart b) preds == HP.Just (bStart a ∷ [])) e)
mok-b′ entry preds a b c1 t1 n1 t′ ta nb tn (TRet _)      tb ()
mok-b′ entry preds a b c1 t1 n1 t′ ta nb tn (TFall _)     tb ()
mok-b′ entry preds a b c1 t1 n1 t′ ta nb tn (TGoto _)     tb ()
mok-b′ entry preds a b c1 t1 n1 t′ ta nb tn (TSwitch _ _) tb ()
mok-b′ entry preds a b c1 t1 n1 t′ ta nb tn TEnd          tb ()

mok-a′ : ∀ entry preds a b c1 t1 n1 t′ → bTerm a ≡ TIf c1 t1 n1
       → ((n1 == bStart b && t1 /= n1) ≡ True) × (mergeB entry preds a c1 t1 b (bTerm b) ≡ HP.Just t′) → MOK entry preds a b t′
mok-a′ entry preds a b c1 t1 n1 t′ ta (c , e) =
  mok-b′ entry preds a b c1 t1 n1 t′ ta (HP.fst (&&-T {n1 == bStart b} c)) (HP.snd (&&-T {n1 == bStart b} c)) (bTerm b) refl e

mok-a : ∀ entry preds a b t′ (ta : Term) → bTerm a ≡ ta → mergeA entry preds a b ta ≡ HP.Just t′ → MOK entry preds a b t′
mok-a entry preds a b t′ (TIf c1 t1 n1) ta e =
  mok-a′ entry preds a b c1 t1 n1 t′ ta (if-just (n1 == bStart b && t1 /= n1) e)
mok-a entry preds a b t′ (TRet _)      ta ()
mok-a entry preds a b t′ (TFall _)     ta ()
mok-a entry preds a b t′ (TGoto _)     ta ()
mok-a entry preds a b t′ (TSwitch _ _) ta ()
mok-a entry preds a b t′ TEnd          ta ()

-- The two ways combine merges.
data Comb (c1 : Expr) (t1 : Integer) (c2 : Expr) (t2 n2 : Integer) : Term → Set where
  cb-or  : t2 ≡ t1 → Comb c1 t1 c2 t2 n2 (TIf (logicE deep LOr c1 c2) t1 n2)
  cb-and : n2 ≡ t1 → Comb c1 t1 c2 t2 n2 (TIf (logicE deep LAnd (notE deep c1) c2) t2 n2)

comb-j : ∀ {c1 t1 c2 t2 n2} {x t′ : Term} → HP.Just x ≡ HP.Just t′ → Comb c1 t1 c2 t2 n2 x → Comb c1 t1 c2 t2 n2 t′
comb-j refl c = c

nt : ∀ {A : Set} {x : Term} → HP.Nothing ≡ HP.Just x → A
nt ()

comb-c : ∀ c1 t1 c2 t2 n2 {t′} (x y : Bool) → (t2 == t1) ≡ x → (n2 == t1) ≡ y → combine c1 t1 c2 t2 n2 ≡ HP.Just t′ → Comb c1 t1 c2 t2 n2 t′
comb-c c1 t1 c2 t2 n2 True  y ex ey e = comb-j (trans (sym (if-T′ ex)) e) (cb-or (equality t2 t1 ex))
comb-c c1 t1 c2 t2 n2 False True  ex ey e = comb-j (trans (sym (trans (if-F′ ex) (if-T′ ey))) e) (cb-and (equality n2 t1 ey))
comb-c c1 t1 c2 t2 n2 False False ex ey e = nt (trans (sym (trans (if-F′ ex) (if-F′ ey))) e)

comb-inv : ∀ c1 t1 c2 t2 n2 {t′} → combine c1 t1 c2 t2 n2 ≡ HP.Just t′ → Comb c1 t1 c2 t2 n2 t′
comb-inv c1 t1 c2 t2 n2 e = comb-c c1 t1 c2 t2 n2 (t2 == t1) (n2 == t1) refl refl e

-- Not equal, by the comparison.
ft′ : False ≡ True → ⊥
ft′ ()

neqI : ∀ (x y : Integer) → (x /= y) ≡ True → x ≡ y → ⊥
neqI x .x h refl = ft′ (trans (sym (cong not (eqReflexivity x))) h)

-- -------------------------------------------------------------------------
-- The members of a merge's result, by unique starts

module MergeL {a b : Block} {t′ : Term} where
  a′ : Block
  a′ = MkBlock (bStart a) (bStmts a) t′

  ml-a : ∀ {xs ys} → MergeAt a b t′ xs ys → In a xs
  ml-a mg-here      = in-here
  ml-a (mg-there m) = in-there (ml-a m)

  ml-b : ∀ {xs ys} → MergeAt a b t′ xs ys → In b xs
  ml-b mg-here      = in-there in-here
  ml-b (mg-there m) = in-there (ml-b m)

  ml-a′ : ∀ {xs ys} → MergeAt a b t′ xs ys → In a′ ys
  ml-a′ mg-here      = in-here
  ml-a′ (mg-there m) = in-there (ml-a′ m)

  ml-ab : ∀ {xs ys} → NoDupK bStart xs → MergeAt a b t′ xs ys → bStart b ≡ bStart a → ⊥
  ml-ab (nd-cons n d) mg-here      e = n b in-here e
  ml-ab (nd-cons n d) (mg-there m) e = ml-ab d m e

  ml-in-t : ∀ {x xs y} → (y ≡ a′) ⊎ (In y xs × ((bStart y ≡ bStart a → ⊥) × (bStart y ≡ bStart b → ⊥)))
          → (y ≡ a′) ⊎ (In y (x ∷ xs) × ((bStart y ≡ bStart a → ⊥) × (bStart y ≡ bStart b → ⊥)))
  ml-in-t (inj₁ e)            = inj₁ e
  ml-in-t (inj₂ (i , na , nb)) = inj₂ (in-there i , na , nb)

  ml-in : ∀ {xs ys} → NoDupK bStart xs → MergeAt a b t′ xs ys → ∀ y → In y ys
        → (y ≡ a′) ⊎ (In y xs × ((bStart y ≡ bStart a → ⊥) × (bStart y ≡ bStart b → ⊥)))
  ml-in (nd-cons n d) mg-here .a′ in-here = inj₁ refl
  ml-in (nd-cons n (nd-cons n′ d′)) mg-here y (in-there i) = inj₂ (in-there (in-there i) , n y (in-there i) , n′ y i)
  ml-in (nd-cons n d) (mg-there {x} m) .x in-here =
    inj₂ (in-here , (λ e → n a (ml-a m) (sym e)) , (λ e → n b (ml-b m) (sym e)))
  ml-in (nd-cons n d) (mg-there m) y (in-there i) = ml-in-t (ml-in d m y i)

  ml-out : ∀ {xs ys} → MergeAt a b t′ xs ys → ∀ x → In x xs → (bStart x ≡ bStart a → ⊥) → (bStart x ≡ bStart b → ⊥) → In x ys
  ml-out mg-here .a in-here                 na nb = magic (na refl)
  ml-out mg-here .b (in-there in-here)      na nb = magic (nb refl)
  ml-out mg-here x  (in-there (in-there i)) na nb = in-there i
  ml-out (mg-there m) x in-here      na nb = in-here
  ml-out (mg-there m) x (in-there i) na nb = in-there (ml-out m x i na nb)

  ml-nd-c : ∀ {x xs ys} → (∀ y → In y xs → bStart y ≡ bStart x → HP.⊥) → MergeAt a b t′ xs ys → ∀ y → bStart y ≡ bStart x
          → (y ≡ a′) ⊎ (In y xs × ((bStart y ≡ bStart a → ⊥) × (bStart y ≡ bStart b → ⊥))) → HP.⊥
  ml-nd-c n m .a′ e (inj₁ refl)      = n a (ml-a m) e
  ml-nd-c n m y   e (inj₂ (i , _ , _)) = n y i e

  ml-nd : ∀ {xs ys} → NoDupK bStart xs → MergeAt a b t′ xs ys → NoDupK bStart ys
  ml-nd (nd-cons n (nd-cons n′ d′)) mg-here = nd-cons (λ y i e → n y (in-there i) e) d′
  ml-nd (nd-cons {x} n d) (mg-there m) = nd-cons (λ y i e → ml-nd-c {x} n m y e (ml-in d m y i)) (ml-nd d m)

-- A block's predecessor, where b's only one is a: a, by its start.
in-one : ∀ {x y : Integer} → In x (y ∷ []) → x ≡ y
in-one in-here = refl

pred-one : ∀ (bs : List Block) (w b : Block) (pa : Integer) → In w bs → In (bStart b) (succsOf (bTerm w))
         → (lookupM (bStart b) (predMap bs) == HP.Just (pa ∷ [])) ≡ True → bStart w ≡ pa
pred-one bs w b pa iw is e =
  in-one (subst (λ z → In (bStart w) (nubI [] z))
                (findWithDefault-just [] (bStart b) (predMap bs) (pa ∷ []) (equality (lookupM (bStart b) (predMap bs)) (HP.Just (pa ∷ [])) e))
                (pred-in bs w (bStart b) iw is))

module Sim (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RF : RegFile cfg) (Wd : World) (FO : FloatsOK cfg F) where
  open Run cfg F RF Wd
  open Graph cfg F RF Wd

  -- -------------------------------------------------------------------------
  -- Alike bodies

  record BLike (b b′ : Block) : Set where
    constructor blike
    field
      l-start : bStart b′ ≡ bStart b
      l-stmts : bStmts b′ ≡ bStmts b
      l-go    : ∀ σ nx → Go σ (bTerm b) nx → Go σ (bTerm b′) nx
  open BLike public

  data Like : List Block → List Block → Set where
    l-nil  : Like [] []
    l-cons : ∀ {b b′ bs bs′} → BLike b b′ → Like bs bs′ → Like (b ∷ bs) (b′ ∷ bs′)

  data LikeM : AddrMap Block → AddrMap Block → Set where
    m-nil  : LikeM [] []
    m-cons : ∀ {k b b′ m m′} → BLike b b′ → LikeM m m′ → LikeM (HT._,_ k b ∷ m) (HT._,_ k b′ ∷ m′)

  pair : Block → Integer HT.× Block
  pair b = HT._,_ (bStart b) b

  like-cons : ∀ {b b′ m m′} → BLike b b′ → LikeM m m′ → LikeM (pair b ∷ m) (pair b′ ∷ m′)
  like-cons {b} {b′} {m} {m′} B M = subst (λ k → LikeM (pair b ∷ m) (HT._,_ k b′ ∷ m′)) (sym (l-start B)) (m-cons B M)

  like-pairs : ∀ {bs bs′} → Like bs bs′ → LikeM (HP.map pair bs) (HP.map pair bs′)
  like-pairs l-nil          = m-nil
  like-pairs (l-cons B L)   = like-cons B (like-pairs L)

  like-rev : ∀ {acc acc′ xs xs′} → LikeM acc acc′ → LikeM xs xs′ → LikeM (foldl (flip _∷_) acc xs) (foldl (flip _∷_) acc′ xs′)
  like-rev A m-nil        = A
  like-rev A (m-cons B M) = like-rev (m-cons B A) M

  like-by : ∀ {bs bs′} → Like bs bs′ → LikeM (byAddr bs) (byAddr bs′)
  like-by L = like-rev m-nil (like-pairs L)

  mutual
    like-look : ∀ {m m′} → LikeM m m′ → ∀ a b → lookupM a m ≡ HM.Just b → Σ Block (λ b′ → lookupM a m′ ≡ HM.Just b′ × BLike b b′)
    like-look m-nil a b ()
    like-look (m-cons {k} {b0} {b0′} {m} {m′} B M) a b h = like-look′ B M a b (a == k) refl h

    like-look′ : ∀ {k b0 b0′ m m′} → BLike b0 b0′ → LikeM m m′ → ∀ a b (c : Bool) → (a == k) ≡ c
               → lookupM a (HT._,_ k b0 ∷ m) ≡ HM.Just b → Σ Block (λ b′ → lookupM a (HT._,_ k b0′ ∷ m′) ≡ HM.Just b′ × BLike b b′)
    like-look′ {b0 = b0} {b0′} B M a b True  e h =
      b0′ , if-T′ e , subst (λ x → BLike x b0′) (just-inj (trans (sym (if-T′ e)) h)) B
    like-look′ {k} {b0} {b0′} {m} {m′} B M a b False e h =
      like-look′-F {k} {b} {b0′} {m′} {a} (like-look M a b (trans (sym (if-F′ e)) h)) e

    like-look′-F : ∀ {k b b0′ m′ a} → Σ Block (λ b′ → lookupM a m′ ≡ HM.Just b′ × BLike b b′) → (a == k) ≡ False
                 → Σ Block (λ b′ → lookupM a (HT._,_ k b0′ ∷ m′) ≡ HM.Just b′ × BLike b b′)
    like-look′-F (b′ , l , B) e = b′ , trans (if-F′ e) l , B

    just-inj : ∀ {x y : Block} → HM.Just x ≡ HM.Just y → x ≡ y
    just-inj refl = refl

  mutual
    like-none′ : ∀ {k b0 b0′ m m′} → LikeM m m′ → ∀ a (c : Bool) → (a == k) ≡ c
               → lookupM a (HT._,_ k b0 ∷ m) ≡ HM.Nothing → lookupM a (HT._,_ k b0′ ∷ m′) ≡ HM.Nothing
    like-none′ M a True  e h = nj (trans (sym (if-T′ e)) h)
    like-none′ M a False e h = trans (if-F′ e) (like-none M a (trans (sym (if-F′ e)) h))

    like-none : ∀ {m m′} → LikeM m m′ → ∀ a → lookupM a m ≡ HM.Nothing → lookupM a m′ ≡ HM.Nothing
    like-none m-nil a h = refl
    like-none (m-cons {k} B M) a h = like-none′ M a (a == k) refl h

  mutual
    like-sim : ∀ {bs bs′} → LikeM (byAddr bs) (byAddr bs′) → ∀ {a σ e fin} → Runs bs a σ e fin → Runs bs′ a σ e fin
    like-sim M rCut     = rCut
    like-sim M (rOut {a} n) = rOut (like-none M a n)
    like-sim M (rBlock {a} {b} l x g t) = like-step M (like-look M a b l) x g t
    like-sim M (rStop {a} {b} l x) = like-stop (like-look M a b l) x
    like-sim M (rStopIn {a} {b} l c) = like-cut (like-look M a b l) c

    like-cut : ∀ {bs′ a b σ e} → Σ Block (λ b′ → lookupM a (byAddr bs′) ≡ HM.Just b′ × BLike b b′)
             → ExecCut σ (bStmts b) e → Runs bs′ a σ e fCut
    like-cut (b′ , l , B) c = rStopIn l (subst (λ s → ExecCut _ s _) (sym (l-stmts B)) c)

    like-stop : ∀ {bs′ a b σ σ′ e} → Σ Block (λ b′ → lookupM a (byAddr bs′) ≡ HM.Just b′ × BLike b b′)
              → Exec σ (bStmts b) σ′ e → Runs bs′ a σ e fCut
    like-stop {σ′ = σ′} (b′ , l , B) x = rStop l (subst (λ s → Exec _ s σ′ _) (sym (l-stmts B)) x)

    like-step : ∀ {bs bs′} → LikeM (byAddr bs) (byAddr bs′) → ∀ {a b σ σ′ e e′ nx fin}
              → Σ Block (λ b′ → lookupM a (byAddr bs′) ≡ HM.Just b′ × BLike b b′)
              → Exec σ (bStmts b) σ′ e → Go σ′ (bTerm b) nx → Then bs nx σ′ e′ fin → Runs bs′ a σ (e ++ˡ e′) fin
    like-step M {σ′ = σ′} {nx = nx} (b′ , l , B) x g t =
      rBlock l (subst (λ s → Exec _ s σ′ _) (sym (l-stmts B)) x) (l-go B σ′ nx g) (like-then M t)

    like-then : ∀ {bs bs′} → LikeM (byAddr bs) (byAddr bs′) → ∀ {nx σ e fin} → Then bs nx σ e fin → Then bs′ nx σ e fin
    like-then M (tTo r) = tTo (like-sim M r)
    like-then M tRet    = tRet
    like-then M tEnd    = tEnd

  -- -------------------------------------------------------------------------
  -- A body with each end changed so that it goes where it went

  like-map : ∀ (h : Term → Term) (bs : List Block) → (∀ b → In b bs → ∀ σ nx → Go σ (bTerm b) nx → Go σ (h (bTerm b)) nx)
           → Like bs (HP.map (withTerm h) bs)
  like-map h []       H = l-nil
  like-map h (b ∷ bs) H = l-cons (blike refl refl (H b in-here)) (like-map h bs (λ x i → H x (in-there i)))

  go-if : ∀ {σ t₁ t₂ nx} (c : Bool) → Go σ t₁ nx → Go σ t₂ nx → Go σ (if c then t₁ else t₂) nx
  go-if True  g₁ g₂ = g₁
  go-if False g₁ g₂ = g₂

  -- A constant condition.
  zero-1+ : ∀ {n : ℕ} → z ≡ 1+ n → ⊥
  zero-1+ ()

  jn-inj : ∀ {x y : ℕ} → just x ≡ just y → x ≡ y
  jn-inj refl = refl

  const-eq : ∀ (w : W) (k : Integer) (m : ℕ) → mod2 (bits w) k ≡ m → eqI (mod2I (bitsI w) k) 0 ≡ (m ≡ᵇ 0)
  const-eq w k m e = trans (cong (λ x → eqI x 0) (mod2I-okW w k)) (cong (λ x → eqI (+ x) 0) e)

  fixed-c : ∀ σ w k g n nx (m : ℕ) → mod2 (bits w) k ≡ m → Go σ (TIf (Const w k) g n) nx
          → Go σ (fixedIf (HP.Just (eqI (mod2I (bitsI w) k) 0)) (Const w k) g n) nx
  fixed-c σ w k g n nx z      e (gIfT h) = magic (zero-1+ (trans (sym e) (jn-inj h)))
  fixed-c σ w k g n nx z      e (gIfF h) = subst (λ b → Go σ (fixedIf (HP.Just b) (Const w k) g n) (goTo n)) (sym (const-eq w k z e)) gFall
  fixed-c σ w k g n nx (1+ m) e (gIfT h) = subst (λ b → Go σ (fixedIf (HP.Just b) (Const w k) g n) (goTo g)) (sym (const-eq w k (1+ m) e)) gGoto
  fixed-c σ w k g n nx (1+ m) e (gIfF h) = magic (zero-1+ (trans (sym (jn-inj h)) e))

  fixed-go : ∀ σ t nx → Go σ t nx → Go σ (fixedT t) nx
  fixed-go σ (TIf (Const w k) g n) nx G   = fixed-c σ w k g n nx (mod2 (bits w) k) refl G
  fixed-go σ (TIf (RegE _) g n) nx G      = G
  fixed-go σ (TIf (MemE _ _) g n) nx G    = G
  fixed-go σ (TIf (Bin _ _ _) g n) nx G   = G
  fixed-go σ (TIf (Shift _ _ _) g n) nx G = G
  fixed-go σ (TIf (Rel _ _ _) g n) nx G   = G
  fixed-go σ (TIf (Logic _ _ _) g n) nx G = G
  fixed-go σ (TIf (Not _) g n) nx G       = G
  fixed-go σ (TIf (Un _ _) g n) nx G      = G
  fixed-go σ (TIf (ZExt _ _) g n) nx G    = G
  fixed-go σ (TIf (SExt _ _) g n) nx G    = G
  fixed-go σ (TIf (Trunc _ _) g n) nx G   = G
  fixed-go σ (TIf (Sel _ _ _) g n) nx G   = G
  fixed-go σ (TIf (Unk _ _) g n) nx G     = G
  fixed-go σ (TRet _) nx G                = G
  fixed-go σ (TFall _) nx G               = G
  fixed-go σ (TGoto _) nx G               = G
  fixed-go σ (TSwitch _ _) nx G           = G
  fixed-go σ TEnd nx G                    = G

  fixed-sim : ∀ {bs a σ e fin} → Runs bs a σ e fin → Runs (HP.map (withTerm fixedT) bs) a σ e fin
  fixed-sim {bs} r = like-sim (like-by (like-map fixedT bs (λ b i σ nx g → fixed-go σ (bTerm b) nx g))) r

  -- A condition turned round: the other side.
  flip-go : ∀ {σ c t n nx} → c ∶ W1 → Go σ (TIf c t n) nx → Go σ (TIf (notE deep c) n t) nx
  flip-go {σ} {c} tc (gIfT h) = gIfF (run (VL.notE-ok (mach F σ) (fl FO σ) deep c tc) (cong (Data.Maybe.Base.map (λ x → Meaning.bool (mach F σ) (x ≡ᵇ 0))) h))
  flip-go {σ} {c} tc (gIfF h) = gIfT {v = 0} (run (VL.notE-ok (mach F σ) (fl FO σ) deep c tc) (cong (Data.Maybe.Base.map (λ x → Meaning.bool (mach F σ) (x ≡ᵇ 0))) h))

  onward-go : ∀ (next : HP.Maybe Integer) σ t nx → TermT t → Go σ t nx → Go σ (onwardT next t) nx
  onward-go next σ (TFall n) nx T gFall      = go-if (next /= HP.Just n) gGoto gFall
  onward-go next σ (TIf c t n) nx T G        = go-if (next /= HP.Just n && next == HP.Just t) (flip-go T G) G
  onward-go next σ (TGoto _) nx T G          = G
  onward-go next σ (TSwitch _ _) nx T G      = G
  onward-go next σ (TRet _) nx T G           = G
  onward-go next σ TEnd nx T G               = G

  like-onward : ∀ (bs : List Block) → CondsT bs → Like bs (onward bs)
  like-onward []           T = l-nil
  like-onward (b ∷ [])     T = l-cons (blike refl refl (λ σ nx → onward-go HP.Nothing σ (bTerm b) nx (T b in-here))) l-nil
  like-onward (b ∷ c ∷ bs) T =
    l-cons (blike refl refl (λ σ nx → onward-go (HP.Just (bStart c)) σ (bTerm b) nx (T b in-here))) (like-onward (c ∷ bs) (λ x i → T x (in-there i)))

  onward-sim : ∀ {bs a σ e fin} → CondsT bs → Runs bs a σ e fin → Runs (onward bs) a σ e fin
  onward-sim {bs} T r = like-sim (like-by (like-onward bs T)) r

  -- -------------------------------------------------------------------------
  -- What a run cannot reach, dropped

  Q : AddrMap Bool → Integer HT.× Block → Bool
  Q seen kv = memberM (HT.fst kv) seen

  filter-T : ∀ {A : Set} (q : A → Bool) x ys → q x ≡ True → filter q (x ∷ ys) ≡ x ∷ filter q ys
  filter-T q x ys e = if-T′ e

  filter-F : ∀ {A : Set} (q : A → Bool) x ys → q x ≡ False → filter q (x ∷ ys) ≡ filter q ys
  filter-F q x ys e = if-F′ e

  filter-rev′ : ∀ {A : Set} (q : A → Bool) (acc : List A) x xs → (c : Bool) → q x ≡ c
              → (∀ acc′ → filter q (foldl (flip _∷_) acc′ xs) ≡ foldl (flip _∷_) (filter q acc′) (filter q xs))
              → filter q (foldl (flip _∷_) (x ∷ acc) xs) ≡ foldl (flip _∷_) (filter q acc) (filter q (x ∷ xs))
  filter-rev′ q acc x xs True  e ih =
    trans (ih (x ∷ acc)) (trans (cong (λ z → foldl (flip _∷_) z (filter q xs)) (filter-T q x acc e))
                                (cong (foldl (flip _∷_) (filter q acc)) (sym (filter-T q x xs e))))
  filter-rev′ q acc x xs False e ih =
    trans (ih (x ∷ acc)) (trans (cong (λ z → foldl (flip _∷_) z (filter q xs)) (filter-F q x acc e))
                                (cong (foldl (flip _∷_) (filter q acc)) (sym (filter-F q x xs e))))

  filter-rev : ∀ {A : Set} (q : A → Bool) (xs acc : List A) → filter q (foldl (flip _∷_) acc xs) ≡ foldl (flip _∷_) (filter q acc) (filter q xs)
  filter-rev q []       acc = refl
  filter-rev q (x ∷ xs) acc = filter-rev′ q acc x xs (q x) refl (filter-rev q xs)

  mutual
    map-filter : ∀ (seen : AddrMap Bool) (bs : List Block)
               → HP.map pair (filter (λ b → memberM (bStart b) seen) bs) ≡ filter (Q seen) (HP.map pair bs)
    map-filter seen []       = refl
    map-filter seen (b ∷ bs) = map-filter-c seen b bs (memberM (bStart b) seen) refl

    map-filter-c : ∀ (seen : AddrMap Bool) (b : Block) (bs : List Block) (c : Bool) → memberM (bStart b) seen ≡ c
                 → HP.map pair (filter (λ b → memberM (bStart b) seen) (b ∷ bs)) ≡ filter (Q seen) (HP.map pair (b ∷ bs))
    map-filter-c seen b bs True  e =
      trans (cong (HP.map pair) (filter-T (λ b → memberM (bStart b) seen) b bs e))
            (trans (cong (pair b ∷_) (map-filter seen bs)) (sym (filter-T (Q seen) (pair b) (HP.map pair bs) e)))
    map-filter-c seen b bs False e =
      trans (cong (HP.map pair) (filter-F (λ b → memberM (bStart b) seen) b bs e))
            (trans (map-filter seen bs) (sym (filter-F (Q seen) (pair b) (HP.map pair bs) e)))

  by-kept : ∀ (seen : AddrMap Bool) (bs : List Block) → byAddr (keptBy seen bs) ≡ filter (Q seen) (byAddr bs)
  by-kept seen bs = trans (cong (foldl (flip _∷_) []) (map-filter seen bs)) (sym (filter-rev (Q seen) (HP.map pair bs) []))

  -- Kept: found as before; not a block: not found.
  tf : True ≡ False → ⊥
  tf ()

  mutual
    fk1 : ∀ (seen : AddrMap Bool) a (m : AddrMap Block) → memberM a seen ≡ True → lookupM a (filter (Q seen) m) ≡ lookupM a m
    fk1 seen a [] e = refl
    fk1 seen a (HT._,_ k v ∷ m) e = fk1-c seen a k v m e (memberM k seen) refl (a == k) refl

    fk1-c : ∀ (seen : AddrMap Bool) a k v (m : AddrMap Block) → memberM a seen ≡ True → (c : Bool) → memberM k seen ≡ c → (d : Bool) → (a == k) ≡ d
          → lookupM a (filter (Q seen) (HT._,_ k v ∷ m)) ≡ lookupM a (HT._,_ k v ∷ m)
    fk1-c seen a k v m e True  c True  d = trans (cong (lookupM a) (filter-T (Q seen) (HT._,_ k v) m c)) (trans (if-T′ d) (sym (if-T′ d)))
    fk1-c seen a k v m e True  c False d =
      trans (cong (lookupM a) (filter-T (Q seen) (HT._,_ k v) m c)) (trans (if-F′ d) (trans (fk1 seen a m e) (sym (if-F′ d))))
    fk1-c seen a k v m e False c True  d = magic (tf (trans (sym e) (trans (cong (λ x → memberM x seen) (equality a k d)) c)))
    fk1-c seen a k v m e False c False d = trans (cong (lookupM a) (filter-F (Q seen) (HT._,_ k v) m c)) (trans (fk1 seen a m e) (sym (if-F′ d)))

  mutual
    fk3 : ∀ (seen : AddrMap Bool) a (m : AddrMap Block) → lookupM a m ≡ HM.Nothing → lookupM a (filter (Q seen) m) ≡ HM.Nothing
    fk3 seen a [] e = refl
    fk3 seen a (HT._,_ k v ∷ m) e = fk3-c seen a k v m (memberM k seen) refl (a == k) refl e

    fk3-c : ∀ (seen : AddrMap Bool) a k v (m : AddrMap Block) → (c : Bool) → memberM k seen ≡ c → (d : Bool) → (a == k) ≡ d
          → lookupM a (HT._,_ k v ∷ m) ≡ HM.Nothing → lookupM a (filter (Q seen) (HT._,_ k v ∷ m)) ≡ HM.Nothing
    fk3-c seen a k v m c ce True  d e = nj (trans (sym (if-T′ d)) e)
    fk3-c seen a k v m True  ce False d e =
      trans (cong (lookupM a) (filter-T (Q seen) (HT._,_ k v) m ce)) (trans (if-F′ d) (fk3 seen a m (trans (sym (if-F′ d)) e)))
    fk3-c seen a k v m False ce False d e =
      trans (cong (lookupM a) (filter-F (Q seen) (HT._,_ k v) m ce)) (fk3 seen a m (trans (sym (if-F′ d)) e))

    -- Where a run goes from a block kept.

  NextK : AddrMap Block → AddrMap Bool → Next → Set
  NextK byA seen (goTo a)  = keptOrOut byA seen a ≡ True
  NextK byA seen (goRet _) = ⊤
  NextK byA seen goEnd     = ⊤

  next-k : ∀ {σ} (byA : AddrMap Block) (seen : AddrMap Bool) (t : Term) nx → all (keptOrOut byA seen) (succsOf t) ≡ True → Go σ t nx → NextK byA seen nx
  next-k byA seen t (goTo a)  A g = all-In (keptOrOut byA seen) (succsOf t) a A (go-succ t g)
  next-k byA seen t (goRet _) A g = tt
  next-k byA seen t goEnd     A g = tt

  ft : False ≡ True → ⊥
  ft ()

  member-nothing : ∀ a (m : AddrMap Block) b → lookupM a m ≡ HM.Just b → not (memberM a m) ≡ True → ⊥
  member-nothing a m b l e = ft (subst (λ x → not (isJust x) ≡ True) l e)

  or-not : ∀ (x : Bool) {y : Bool} → x ≡ True → (not x || y) ≡ True → y ≡ True
  or-not True e h = h

  kept-succs : ∀ entry bs seen → closedUnder entry bs seen ≡ True → ∀ a b → lookupM a (byAddr bs) ≡ HM.Just b → memberM a seen ≡ True
             → all (keptOrOut (byAddr bs) seen) (succsOf (bTerm b)) ≡ True
  kept-succs entry bs seen C a b l m =
    or-not (memberM (bStart b) seen) (trans (cong (λ x → memberM x seen) (found-at bs a b l)) m)
      (all-In (λ b → not (memberM (bStart b) seen) || all (keptOrOut (byAddr bs) seen) (succsOf (bTerm b))) bs b
              (HP.snd (&&-T {keptOrOut (byAddr bs) seen entry} C)) (found-in bs a b l))

  mutual
    kept-sim : ∀ {entry bs seen} → closedUnder entry bs seen ≡ True → ∀ {a σ e fin} → keptOrOut (byAddr bs) seen a ≡ True
             → Runs bs a σ e fin → Runs (keptBy seen bs) a σ e fin
    kept-sim C k rCut = rCut
    kept-sim {entry} {bs} {seen} C k (rOut {a} n) = rOut (trans (cong (lookupM a) (by-kept seen bs)) (fk3 seen a (byAddr bs) n))
    kept-sim {entry} {bs} {seen} C k (rBlock {a} {b} l x g t) = kept-blk {entry} {bs} {seen} C (||-T {memberM a seen} k) l x g t
    kept-sim {entry} {bs} {seen} C k (rStop {a} {b} l x) = kept-stop {bs} {seen} (||-T {memberM a seen} k) l x
    kept-sim {entry} {bs} {seen} C k (rStopIn {a} {b} l c) = kept-cut {bs} {seen} (||-T {memberM a seen} k) l c

    kept-cut : ∀ {bs seen a b σ e} → memberM a seen ≡ True ⊎ not (memberM a (byAddr bs)) ≡ True
             → lookupM a (byAddr bs) ≡ HM.Just b → ExecCut σ (bStmts b) e → Runs (keptBy seen bs) a σ e fCut
    kept-cut {bs} {seen} {a} (inj₁ m) l c = rStopIn (trans (cong (lookupM a) (by-kept seen bs)) (trans (fk1 seen a (byAddr bs) m) l)) c
    kept-cut {bs} {seen} {a} {b} (inj₂ o) l c = magic (member-nothing a (byAddr bs) b l o)

    kept-stop : ∀ {bs seen a b σ σ′ e} → memberM a seen ≡ True ⊎ not (memberM a (byAddr bs)) ≡ True
              → lookupM a (byAddr bs) ≡ HM.Just b → Exec σ (bStmts b) σ′ e → Runs (keptBy seen bs) a σ e fCut
    kept-stop {bs} {seen} {a} (inj₁ m) l x = rStop (trans (cong (lookupM a) (by-kept seen bs)) (trans (fk1 seen a (byAddr bs) m) l)) x
    kept-stop {bs} {seen} {a} {b} (inj₂ o) l x = magic (member-nothing a (byAddr bs) b l o)

    kept-blk : ∀ {entry bs seen} → closedUnder entry bs seen ≡ True → ∀ {a b σ σ′ e e′ nx fin}
             → memberM a seen ≡ True ⊎ not (memberM a (byAddr bs)) ≡ True
             → lookupM a (byAddr bs) ≡ HM.Just b → Exec σ (bStmts b) σ′ e → Go σ′ (bTerm b) nx → Then bs nx σ′ e′ fin
             → Runs (keptBy seen bs) a σ (e ++ˡ e′) fin
    kept-blk {entry} {bs} {seen} C {a} {b} (inj₁ m) l x g t =
      rBlock (trans (cong (lookupM a) (by-kept seen bs)) (trans (fk1 seen a (byAddr bs) m) l)) x g
             (kept-then {entry} {bs} {seen} C (next-k (byAddr bs) seen (bTerm b) _ (kept-succs entry bs seen C a b l m) g) t)
    kept-blk {entry} {bs} {seen} C {a} {b} (inj₂ o) l x g t = magic (member-nothing a (byAddr bs) b l o)

    kept-then : ∀ {entry bs seen} → closedUnder entry bs seen ≡ True → ∀ {nx σ e fin} → NextK (byAddr bs) seen nx
              → Then bs nx σ e fin → Then (keptBy seen bs) nx σ e fin
    kept-then {entry} {bs} {seen} C k (tTo r) = tTo (kept-sim {entry} {bs} {seen} C k r)
    kept-then C k tRet    = tRet
    kept-then C k tEnd    = tEnd

  prune-c : ∀ {entry bs σ e fin} (seen : AddrMap Bool) (c : Bool) → closedUnder entry bs seen ≡ c → Runs bs entry σ e fin
          → Runs (prunedBy entry bs seen) entry σ e fin
  prune-c {entry} {bs} {σ} {e} {fin} seen True  c r =
    subst (λ z → Runs z entry σ e fin) (sym (if-T′ c)) (kept-sim {entry} {bs} {seen} c (HP.fst (&&-T {keptOrOut (byAddr bs) seen entry} c)) r)
  prune-c {entry} {bs} {σ} {e} {fin} seen False c r = subst (λ z → Runs z entry σ e fin) (sym (if-F′ c)) r

  -- pruneUnreachable: every run from the entry is one of what it keeps.
  prune-sim : ∀ {entry bs σ e fin} → Runs bs entry σ e fin → Runs (pruneUnreachable entry bs) entry σ e fin
  prune-sim {entry} {bs} r = prune-c (reached entry bs) (closedUnder entry bs (reached entry bs)) refl r

  -- constBranches.
  const-sim : ∀ {entry bs σ e fin} → Runs bs entry σ e fin → Runs (constBranches entry bs) entry σ e fin
  const-sim r = prune-sim (fixed-sim r)

  -- -------------------------------------------------------------------------
  -- Jumps to jumps

  hopT-inv : ∀ (c : Bool) (t′ : Term) {t : Integer} → hopT c t′ ≡ HP.Just t → (c ≡ True) × (t′ ≡ TGoto t)
  hopT-inv True  (TGoto g)     refl = refl , refl
  hopT-inv False (TGoto g)     ()
  hopT-inv c     (TRet _)      ()
  hopT-inv c     (TFall _)     ()
  hopT-inv c     (TIf _ _ _)   ()
  hopT-inv c     (TSwitch _ _) ()
  hopT-inv c     TEnd          ()

  null-nil : ∀ {A : Set} (xs : List A) → null xs ≡ True → xs ≡ []
  null-nil []       e = refl
  null-nil (x ∷ xs) ()

  -- No statements: none is cut.
  cut-nil : ∀ {σ e} {ss : List Stmt} → ss ≡ [] → ExecCut σ ss e → ∀ {A : Set} → A
  cut-nil () (cHere _)
  cut-nil () (cThere _ _)

  exec-nil : ∀ {σ σ′ e} {ss : List Stmt} → ss ≡ [] → Exec σ ss σ′ e → (σ′ ≡ σ) × (e ≡ [])
  exec-nil refl xNil = refl , refl

  go-goto : ∀ {σ t′ nx} {t : Integer} → t′ ≡ TGoto t → Go σ t′ nx → nx ≡ goTo t
  go-goto refl gGoto = refl

  goto-inj : ∀ {a t : Integer} → goTo a ≡ goTo t → a ≡ t
  goto-inj refl = refl

  jb-inj : ∀ {x y : Block} → HM.Just x ≡ HM.Just y → x ≡ y
  jb-inj refl = refl

  mapNext : (Integer → Integer) → Next → Next
  mapNext h (goTo a)   = goTo (h a)
  mapNext h (goRet xs) = goRet xs
  mapNext h goEnd      = goEnd

  map-go : ∀ {σ t nx} (h : Integer → Integer) → Go σ t nx → Go σ (mapTargets h t) (mapNext h nx)
  map-go h gRet         = gRet
  map-go h gEnd         = gEnd
  map-go h gFall        = gFall
  map-go h gGoto        = gGoto
  map-go h (gIfT e)     = gIfT e
  map-go h (gIfF e)     = gIfF e
  map-go {t = TSwitch e cs} h (gSw {v = x} {a = a} v i) = gSw v (trans (case-map h cs (+ x)) (cong (fmap h) i))

  term-map : ∀ (h : Integer → Integer) t → TermT t → TermT (mapTargets h t)
  term-map h (TIf c g n)    T = T
  term-map h (TRet _)       T = tt
  term-map h (TFall _)      T = tt
  term-map h (TGoto _)      T = tt
  term-map h (TSwitch _ _)  T = tt
  term-map h TEnd           T = tt

  module Thread (bs : List Block) where
    byA : AddrMap Block
    byA = byAddr bs

    fo : Integer → Integer
    fo = followAll bs

    out : List Block
    out = HP.map (withTerm (mapTargets fo)) bs

    by-out : byAddr out ≡ keyed bStart (withTerm (mapTargets fo)) bs
    by-out = cong fromListM (map-map (λ b → HT._,_ (bStart b) b) (withTerm (mapTargets fo)) bs)

    mutual
      mt-sim : ∀ {a σ e fin} → Runs bs a σ e fin → Runs out a σ e fin
      mt-sim rCut = rCut
      mt-sim (rOut {a} n) = rOut (trans (cong (lookupM a) by-out) (trans (lookup-keyed bStart (withTerm (mapTargets fo)) a bs) (cong (fmapM (withTerm (mapTargets fo))) n)))
      mt-sim (rStop {a} {b} l x) = rStop (trans (cong (lookupM a) by-out) (lookup-keyed-just bStart (withTerm (mapTargets fo)) a bs b l)) x
      mt-sim (rStopIn {a} {b} l c) = rStopIn (trans (cong (lookupM a) by-out) (lookup-keyed-just bStart (withTerm (mapTargets fo)) a bs b l)) c
      mt-sim (rBlock {a} {b} l x g t) = rBlock (trans (cong (lookupM a) by-out) (lookup-keyed-just bStart (withTerm (mapTargets fo)) a bs b l)) x (map-go fo g) (mt-then t)

      mt-then : ∀ {nx σ e fin} → Then bs nx σ e fin → Then out (mapNext fo nx) σ e fin
      mt-then (tTo r) = tTo (mt-to (More (fuelL bs Done)) emptyM r)
      mt-then tRet    = tRet
      mt-then tEnd    = tEnd

      -- From where a jump went, the run from where following it goes.
      mt-to : ∀ (f : Fuel) (seen : AddrMap Bool) {x σ e fin} → Runs bs x σ e fin → Runs out (follow f seen byA x) σ e fin
      mt-to Done     seen r = mt-sim r
      mt-to (More f) seen {x} r = mt-b f seen x (lookupM x byA) refl r

      mt-b : ∀ (f : Fuel) (seen : AddrMap Bool) x (mb : HP.Maybe Block) → lookupM x byA ≡ mb → ∀ {σ e fin} → Runs bs x σ e fin
           → Runs out (followB f seen byA x mb) σ e fin
      mt-b f seen x HP.Nothing  l r = mt-sim r
      mt-b f seen x (HP.Just b) l r = mt-h f seen x b l (hopTo b) refl r

      mt-h : ∀ (f : Fuel) (seen : AddrMap Bool) x b → lookupM x byA ≡ HP.Just b → (mt : HP.Maybe Integer) → hopTo b ≡ mt
           → ∀ {σ e fin} → Runs bs x σ e fin → Runs out (followH f seen byA x mt) σ e fin
      mt-h f seen x b l HP.Nothing  ht r = mt-sim r
      mt-h f seen x b l (HP.Just t) ht r = mt-if f seen x b t l ht (memberM x seen) refl r

      mt-if : ∀ (f : Fuel) (seen : AddrMap Bool) x b t → lookupM x byA ≡ HP.Just b → hopTo b ≡ HP.Just t → (c : Bool) → memberM x seen ≡ c
            → ∀ {σ e fin} → Runs bs x σ e fin → Runs out (if memberM x seen then x else follow f (insertM x True seen) byA t) σ e fin
      mt-if f seen x b t l ht True  c {σ} {e} {fin} r = subst (λ z → Runs out z σ e fin) (sym (if-T′ c)) (mt-sim r)
      mt-if f seen x b t l ht False c {σ} {e} {fin} r =
        subst (λ z → Runs out z σ e fin) (sym (if-F′ c)) (mt-hop f (insertM x True seen) x b t l ht r)

      -- A block that only jumps: the run goes on from where it jumps.
      mt-hop : ∀ (f : Fuel) (seen : AddrMap Bool) x b t → lookupM x byA ≡ HP.Just b → hopTo b ≡ HP.Just t
             → ∀ {σ e fin} → Runs bs x σ e fin → Runs out (follow f seen byA t) σ e fin
      mt-hop f seen x b t l ht rCut = rCut
      mt-hop f seen x b t l ht (rOut n) = nj (trans (sym l) n)
      mt-hop f seen x b t l ht (rStop {b = b′} l′ ex) =
        stop-nil (exec-nil (subst (λ z → bStmts z ≡ []) (jb-inj (trans (sym l) l′)) (null-nil (bStmts b) (proj₁ (hopT-inv (null (bStmts b)) (bTerm b) ht)))) ex)
      mt-hop f seen x b t l ht (rStopIn {b = b′} l′ c) =
        cut-nil (subst (λ z → bStmts z ≡ []) (jb-inj (trans (sym l) l′)) (null-nil (bStmts b) (proj₁ (hopT-inv (null (bStmts b)) (bTerm b) ht)))) c
      mt-hop f seen x b t l ht (rBlock {b = b′} {σ′ = σ′} {e = e₁} {e′ = e₂} l′ ex g th) =
        mt-hop′ f seen t (exec-nil (subst (λ z → bStmts z ≡ []) (jb-inj (trans (sym l) l′)) (null-nil (bStmts b) (proj₁ (hopT-inv (null (bStmts b)) (bTerm b) ht)))) ex)
          (go-goto (subst (λ z → bTerm z ≡ TGoto t) (jb-inj (trans (sym l) l′)) (proj₂ (hopT-inv (null (bStmts b)) (bTerm b) ht))) g) th

      stop-nil : ∀ {a σ σ′ e} → (σ′ ≡ σ) × (e ≡ []) → Runs out a σ e fCut
      stop-nil (refl , refl) = rCut

      mt-hop′ : ∀ (f : Fuel) (seen : AddrMap Bool) t {σ σ′ e₁ e₂ nx fin} → (σ′ ≡ σ) × (e₁ ≡ []) → nx ≡ goTo t → Then bs nx σ′ e₂ fin
              → Runs out (follow f seen byA t) σ (e₁ ++ˡ e₂) fin
      mt-hop′ f seen t {σ} {σ′} {e₁} {e₂} {fin = fin} (refl , refl) eq (tTo {a} r) =
        subst (λ z → Runs out (follow f seen byA z) σ e₂ fin) (goto-inj eq) (mt-to f seen r)

    -- The conditions, as they were.
    conds-map′ : ∀ {b} → Σ Block (λ b0 → In b0 bs × b ≡ withTerm (mapTargets fo) b0) → CondsT bs → TermT (bTerm b)
    conds-map′ (b0 , i , refl) T = term-map fo (bTerm b0) (T b0 i)

    conds-map : CondsT bs → CondsT out
    conds-map T b i = conds-map′ (in-map-inv′ (withTerm (mapTargets fo)) b bs i) T

  mutual
    in-filter-t : ∀ {A : Set} (q : A → Bool) (x y : A) (xs : List A) → In x (y ∷ filter q xs) → In x (y ∷ xs)
    in-filter-t q x y xs in-here      = in-here
    in-filter-t q x y xs (in-there i) = in-there (in-filter q x xs i)

    in-filter : ∀ {A : Set} (q : A → Bool) (x : A) (xs : List A) → In x (filter q xs) → In x xs
    in-filter q x (y ∷ xs) i = in-filter-c q x y xs (q y) refl i

    in-filter-c : ∀ {A : Set} (q : A → Bool) (x y : A) (xs : List A) (c : Bool) → q y ≡ c → In x (filter q (y ∷ xs)) → In x (y ∷ xs)
    in-filter-c q x y xs True  c i = in-filter-t q x y xs (subst (In x) (filter-T q y xs c) i)
    in-filter-c q x y xs False c i = in-there (in-filter q x xs (subst (In x) (filter-F q y xs c) i))

  conds-pc : ∀ entry xs seen (c : Bool) → closedUnder entry xs seen ≡ c → CondsT xs → CondsT (prunedBy entry xs seen)
  conds-pc entry xs seen True  c T b i = T b (in-filter (λ b → memberM (bStart b) seen) b xs (subst (In b) (if-T′ c) i))
  conds-pc entry xs seen False c T b i = T b (subst (In b) (if-F′ c) i)

  conds-prune : ∀ entry xs → CondsT xs → CondsT (pruneUnreachable entry xs)
  conds-prune entry xs T = conds-pc entry xs (reached entry xs) (closedUnder entry xs (reached entry xs)) refl T

  -- threadJumps.
  thread-sim : ∀ {entry bs σ e fin} → CondsT bs → Runs bs entry σ e fin → Runs (threadJumps entry bs) entry σ e fin
  thread-sim {entry} {bs} T r =
    onward-sim (conds-prune entry (Thread.out bs) (Thread.conds-map bs T)) (prune-sim (Thread.mt-sim bs r))

  -- -------------------------------------------------------------------------
  -- Short-circuit conditions

  -- How LOr and LAnd evaluate, by the first operand.
  or-T′ : ∀ (M : _) (ma mb : Maybe ℕ) {v} → ma ≡ just (1+ v) → VB.evL M LOr ma mb ≡ just 1
  or-T′ M .(just (1+ _)) mb refl = refl

  or-F′ : ∀ (M : _) (ma mb : Maybe ℕ) {x} → ma ≡ just 0 → mb ≡ just x → VB.evL M LOr ma mb ≡ just (Meaning.bool M (Meaning.nonzero M x))
  or-F′ M .(just 0) .(just _) refl refl = refl

  and-0′ : ∀ (M : _) (ma mb : Maybe ℕ) → ma ≡ just 0 → VB.evL M LAnd ma mb ≡ just 0
  and-0′ M .(just 0) mb refl = refl

  and-1′ : ∀ (M : _) (ma mb : Maybe ℕ) {x} → ma ≡ just 1 → mb ≡ just x → VB.evL M LAnd ma mb ≡ just (Meaning.bool M (Meaning.nonzero M x))
  and-1′ M .(just 1) .(just _) refl refl = refl

  not-0 : ∀ σ c {v} → c ∶ W1 → evalS σ c ≡ just (1+ v) → evalS σ (notE deep c) ≡ just 0
  not-0 σ c tc h = run (VL.notE-ok (mach F σ) (fl FO σ) deep c tc) (cong (Data.Maybe.Base.map (λ x → Meaning.bool (mach F σ) (x ≡ᵇ 0))) h)

  not-1 : ∀ σ c → c ∶ W1 → evalS σ c ≡ just 0 → evalS σ (notE deep c) ≡ just 1
  not-1 σ c tc h = run (VL.notE-ok (mach F σ) (fl FO σ) deep c tc) (cong (Data.Maybe.Base.map (λ x → Meaning.bool (mach F σ) (x ≡ᵇ 0))) h)

  lg : ∀ σ o c d {v} → c ∶ W1 → d ∶ W1 → VB.evL (mach F σ) o (evalS σ c) (evalS σ d) ≡ just v → evalS σ (logicE deep o c d) ≡ just v
  lg σ o c d tc td h = run (VL.logicE-ok (mach F σ) (fl FO σ) deep o c d tc td) (trans (VB.evalLogic (mach F σ) o c d) h)

  comb-t : ∀ {c1 t1 c2 t2 n2 tt} → c1 ∶ W1 → c2 ∶ W1 → Comb c1 t1 c2 t2 n2 tt → TermT tt
  comb-t {c1} {c2 = c2} tc1 tc2 (cb-or e)  = logicE-t deep LOr c1 c2 tc1 tc2
  comb-t {c1} {c2 = c2} tc1 tc2 (cb-and e) = logicE-t deep LAnd (notE deep c1) c2 (notE-t deep c1 tc1) tc2

  -- The merged end, where the first condition holds: where the first went.
  go-T′ : ∀ {σ c1 t1 c2 t2 n2 tt v} → c1 ∶ W1 → c2 ∶ W1 → Comb c1 t1 c2 t2 n2 tt → evalS σ c1 ≡ just (1+ v) → Go σ tt (goTo t1)
  go-T′ {σ} {c1} {c2 = c2} tc1 tc2 (cb-or e) h =
    gIfT {v = 0} (lg σ LOr c1 c2 tc1 tc2 (or-T′ (mach F σ) (evalS σ c1) (evalS σ c2) h))
  go-T′ {σ} {c1} {t1} {c2} {t2} {n2} tc1 tc2 (cb-and e) h =
    subst (λ z → Go σ (TIf (logicE deep LAnd (notE deep c1) c2) t2 n2) (goTo z)) e
      (gIfF (lg σ LAnd (notE deep c1) c2 (notE-t deep c1 tc1) tc2 (and-0′ (mach F σ) (evalS σ (notE deep c1)) (evalS σ c2) (not-0 σ c1 tc1 h))))

  -- Where it does not: where the second branch went.
  go-F′ : ∀ {σ c1 t1 c2 t2 n2 tt nx} → c1 ∶ W1 → c2 ∶ W1 → Comb c1 t1 c2 t2 n2 tt → evalS σ c1 ≡ just 0 → Go σ (TIf c2 t2 n2) nx → Go σ tt nx
  go-F′ {σ} {c1} {t1} {c2} {t2} {n2} tc1 tc2 (cb-or e) h (gIfT h2) =
    subst (λ z → Go σ (TIf (logicE deep LOr c1 c2) t1 n2) (goTo z)) (sym e)
      (gIfT {v = 0} (lg σ LOr c1 c2 tc1 tc2 (or-F′ (mach F σ) (evalS σ c1) (evalS σ c2) h h2)))
  go-F′ {σ} {c1} {c2 = c2} tc1 tc2 (cb-or e) h (gIfF h2) =
    gIfF (lg σ LOr c1 c2 tc1 tc2 (or-F′ (mach F σ) (evalS σ c1) (evalS σ c2) h h2))
  go-F′ {σ} {c1} {c2 = c2} tc1 tc2 (cb-and e) h (gIfT h2) =
    gIfT {v = 0} (lg σ LAnd (notE deep c1) c2 (notE-t deep c1 tc1) tc2 (and-1′ (mach F σ) (evalS σ (notE deep c1)) (evalS σ c2) (not-1 σ c1 tc1 h) h2))
  go-F′ {σ} {c1} {c2 = c2} tc1 tc2 (cb-and e) h (gIfF h2) =
    gIfF (lg σ LAnd (notE deep c1) c2 (notE-t deep c1 tc1) tc2 (and-1′ (mach F σ) (evalS σ (notE deep c1)) (evalS σ c2) (not-1 σ c1 tc1 h) h2))

  module Fold (entry : Integer) (bs bs2 : List Block) (Mg : Merge entry (predMap bs) bs bs2) (ND : NoDupK bStart bs) (T : CondsT bs) where
    ba : Block
    ba = m-a Mg
    bb : Block
    bb = m-b Mg
    t′ : Term
    t′ = m-t Mg
    at : MergeAt ba bb t′ bs bs2
    at = m-at Mg
    K : MOK entry (predMap bs) ba bb t′
    K = mok-a entry (predMap bs) ba bb t′ (bTerm ba) refl (m-ok Mg)
    open MergeL {ba} {bb} {t′}

    c1 : Expr
    c1 = k-c1 K
    c2 : Expr
    c2 = k-c2 K
    tc1 : c1 ∶ W1
    tc1 = subst TermT (k-ta K) (T ba (ml-a at))
    tc2 : c2 ∶ W1
    tc2 = subst TermT (k-tb K) (T bb (ml-b at))
    CB : Comb c1 (k-t1 K) c2 (k-t2 K) (k-n2 K) t′
    CB = comb-inv c1 (k-t1 K) c2 (k-t2 K) (k-n2 K) (k-cb K)

    U : UniqK bStart bs
    U = nodup-uniq bStart bs ND
    nd2 : NoDupK bStart bs2
    nd2 = ml-nd ND at
    U2 : UniqK bStart bs2
    U2 = nodup-uniq bStart bs2 nd2

    look-a′ : lookupM (bStart ba) (byAddr bs2) ≡ HM.Just a′
    look-a′ = lookup-uniq bStart bs2 a′ U2 (ml-a′ at)

    n1b : k-n1 K ≡ bStart bb
    n1b = equality (k-n1 K) (bStart bb) (k-nb K)

    look-b : lookupM (k-n1 K) (byAddr bs) ≡ HM.Just bb
    look-b = subst (λ zq → lookupM zq (byAddr bs) ≡ HM.Just bb) (sym n1b) (lookup-uniq bStart bs bb U (ml-b at))

    b-nil : ∀ w → lookupM (k-n1 K) (byAddr bs) ≡ HM.Just w → bStmts w ≡ []
    b-nil w l = subst (λ zq → bStmts zq ≡ []) (jb-inj (trans (sym look-b) l)) (null-nil (bStmts bb) (k-sb K))

    b-term : ∀ w → lookupM (k-n1 K) (byAddr bs) ≡ HM.Just w → bTerm w ≡ TIf c2 (k-t2 K) (k-n2 K)
    b-term w l = subst (λ zq → bTerm zq ≡ TIf c2 (k-t2 K) (k-n2 K)) (jb-inj (trans (sym look-b) l)) (k-tb K)

    t1-not-b : k-t1 K ≡ bStart bb → ⊥
    t1-not-b e = neqI (k-t1 K) (k-n1 K) (k-tn K) (trans e (sym n1b))

    entry-not-b : entry ≡ bStart bb → ⊥
    entry-not-b e = neqI (bStart bb) entry (k-en K) (sym e)

    -- A block that goes to bb: ba.
    nb-of : ∀ w → In w bs → ∀ zq → In zq (succsOf (bTerm w)) → zq ≡ bStart bb → bStart w ≡ bStart ba
    nb-of w iw zq iz e = pred-one bs w bb (bStart ba) iw (subst (λ q → In q (succsOf (bTerm w))) e iz) (k-pr K)

    -- Not ba block before: not one after.
    out-none″ : ∀ y zq → lookupM y (byAddr bs) ≡ HM.Nothing → bStart zq ≡ y
              → (zq ≡ a′) ⊎ (In zq bs × ((bStart zq ≡ bStart ba → ⊥) × (bStart zq ≡ bStart bb → ⊥))) → lookupM y (byAddr bs2) ≡ HM.Nothing
    out-none″ y .a′ n e (inj₁ refl)        = nj (trans (sym (subst (λ q → lookupM q (byAddr bs) ≡ HM.Just ba) e (lookup-uniq bStart bs ba U (ml-a at)))) n)
    out-none″ y zq   n e (inj₂ (iz , _ , _)) = nj (trans (sym (subst (λ q → lookupM q (byAddr bs) ≡ HM.Just zq) e (lookup-uniq bStart bs zq U iz))) n)

    out-none′ : ∀ y → lookupM y (byAddr bs) ≡ HM.Nothing → (mb : HP.Maybe Block) → lookupM y (byAddr bs2) ≡ mb → lookupM y (byAddr bs2) ≡ HM.Nothing
    out-none′ y n HP.Nothing  e = e
    out-none′ y n (HP.Just zq) e = out-none″ y zq n (found-at bs2 y zq e) (ml-in ND at zq (found-in bs2 y zq e))

    out-none : ∀ y → lookupM y (byAddr bs) ≡ HM.Nothing → lookupM y (byAddr bs2) ≡ HM.Nothing
    out-none y n = out-none′ y n (lookupM y (byAddr bs2)) refl

    -- The block ba run finds: ba, or one kept as it was.
    data Cls (y : Integer) (w : Block) : Set where
      c-a : w ≡ ba → y ≡ bStart ba → Cls y w
      c-o : lookupM y (byAddr bs2) ≡ HM.Just w → (bStart w ≡ bStart ba → ⊥) → In w bs → Cls y w

    ne-a : ∀ w → (bStart w == bStart ba) ≡ False → bStart w ≡ bStart ba → ⊥
    ne-a w e q = tf (trans (sym (subst (λ zq → (bStart w == zq) ≡ True) q (eqReflexivity (bStart w)))) e)

    cls-c : ∀ y w → lookupM y (byAddr bs) ≡ HM.Just w → (y ≡ bStart bb → ⊥) → (c : Bool) → (bStart w == bStart ba) ≡ c → Cls y w
    cls-c y w l ny True  e = c-a (U w ba (found-in bs y w l) (ml-a at) (equality (bStart w) (bStart ba) e)) (trans (sym (found-at bs y w l)) (equality (bStart w) (bStart ba) e))
    cls-c y w l ny False e =
      c-o (subst (λ zq → lookupM zq (byAddr bs2) ≡ HM.Just w) (found-at bs y w l)
                 (lookup-uniq bStart bs2 w U2 (ml-out at w (found-in bs y w l) (ne-a w e) (λ q → ny (trans (sym (found-at bs y w l)) q)))))
          (ne-a w e) (found-in bs y w l)

    classify : ∀ y w → lookupM y (byAddr bs) ≡ HM.Just w → (y ≡ bStart bb → ⊥) → Cls y w
    classify y w l ny = cls-c y w l ny (bStart w == bStart ba) refl

    stop-b : ∀ {y σ σ′ σ″ e e″} → lookupM y (byAddr bs2) ≡ HM.Just a′ → Exec σ (bStmts ba) σ′ e → (σ″ ≡ σ′) × (e″ ≡ [])
           → Runs bs2 y σ (e ++ˡ e″) fCut
    stop-b {e = e} l2 x (refl , refl) = subst (λ q → Runs bs2 _ _ q fCut) (sym (++-identityʳ e)) (rStop l2 x)

    mutual
      ms : ∀ {y σ e fin} → (y ≡ bStart bb → ⊥) → Runs bs y σ e fin → Runs bs2 y σ e fin
      ms ny rCut = rCut
      ms {y} ny (rOut n) = rOut (out-none y n)
      ms {y} ny (rStop {b = w} l x) = ms-stop (classify y w l ny) x
      ms {y} ny (rStopIn {b = w} l c) = ms-cut (classify y w l ny) c
      ms {y} ny (rBlock {b = w} l x g th) = ms-blk (classify y w l ny) x g th

      ms-stop : ∀ {y w σ σ′ e} → Cls y w → Exec σ (bStmts w) σ′ e → Runs bs2 y σ e fCut
      ms-stop (c-a refl ya) x = rStop (subst (λ zq → lookupM zq (byAddr bs2) ≡ HM.Just a′) (sym ya) look-a′) x
      ms-stop (c-o l2 na iw) x = rStop l2 x

      ms-cut : ∀ {y w σ e} → Cls y w → ExecCut σ (bStmts w) e → Runs bs2 y σ e fCut
      ms-cut (c-a refl ya) c = rStopIn (subst (λ zq → lookupM zq (byAddr bs2) ≡ HM.Just a′) (sym ya) look-a′) c
      ms-cut (c-o l2 na iw) c = rStopIn l2 c

      ms-blk : ∀ {y w σ σ′ e e′ nx fin} → Cls y w → Exec σ (bStmts w) σ′ e → Go σ′ (bTerm w) nx → Then bs nx σ′ e′ fin
             → Runs bs2 y σ (e ++ˡ e′) fin
      ms-blk (c-o l2 na iw) x g th = rBlock l2 x g (ms-then-o iw na g th)
      ms-blk {σ′ = σ′} (c-a refl ya) x g th =
        ms-a (subst (λ zq → lookupM zq (byAddr bs2) ≡ HM.Just a′) (sym ya) look-a′) x (subst (λ t → Go σ′ t _) (k-ta K) g) th

      ms-then-o : ∀ {w σ′ e′ nx fin} → In w bs → (bStart w ≡ bStart ba → ⊥) → Go σ′ (bTerm w) nx → Then bs nx σ′ e′ fin → Then bs2 nx σ′ e′ fin
      ms-then-o {w} iw na g (tTo {zq} r) = tTo (ms (λ e → na (nb-of w iw zq (go-succ (bTerm w) g) e)) r)
      ms-then-o iw na g tRet = tRet
      ms-then-o iw na g tEnd = tEnd

      ms-a : ∀ {y σ σ′ e e′ nx fin} → lookupM y (byAddr bs2) ≡ HM.Just a′ → Exec σ (bStmts ba) σ′ e → Go σ′ (TIf c1 (k-t1 K) (k-n1 K)) nx
           → Then bs nx σ′ e′ fin → Runs bs2 y σ (e ++ˡ e′) fin
      ms-a l2 x (gIfT h) (tTo r) = rBlock l2 x (go-T′ tc1 tc2 CB h) (tTo (ms t1-not-b r))
      ms-a l2 x (gIfF h) (tTo r) = ms-b l2 x h r

      ms-b : ∀ {y σ σ′ e e′ fin} → lookupM y (byAddr bs2) ≡ HM.Just a′ → Exec σ (bStmts ba) σ′ e → evalS σ′ c1 ≡ just 0
           → Runs bs (k-n1 K) σ′ e′ fin → Runs bs2 y σ (e ++ˡ e′) fin
      ms-b {e = e} l2 x h rCut = subst (λ q → Runs bs2 _ _ q fCut) (sym (++-identityʳ e)) (rStop l2 x)
      ms-b l2 x h (rOut n) = nj (trans (sym look-b) n)
      ms-b l2 x h (rStop {b = w} l′ x′) = stop-b l2 x (exec-nil (b-nil w l′) x′)
      ms-b l2 x h (rStopIn {b = w} l′ c′) = cut-nil (b-nil w l′) c′
      ms-b l2 x h (rBlock {b = w} l′ x′ g′ th′) =
        blk-b l2 x h (exec-nil (b-nil w l′) x′) (subst (λ t → Go _ t _) (b-term w l′) g′) th′

      blk-b : ∀ {y σ σ′ σ″ e e″ e‴ nx fin} → lookupM y (byAddr bs2) ≡ HM.Just a′ → Exec σ (bStmts ba) σ′ e → evalS σ′ c1 ≡ just 0
            → (σ″ ≡ σ′) × (e″ ≡ []) → Go σ″ (TIf c2 (k-t2 K) (k-n2 K)) nx → Then bs nx σ″ e‴ fin
            → Runs bs2 y σ (e ++ˡ (e″ ++ˡ e‴)) fin
      blk-b l2 x h (refl , refl) g2 th′ = rBlock l2 x (go-F′ tc1 tc2 CB h g2) (ms-then-b g2 th′)

      ms-then-b : ∀ {σ′ e′ nx fin} → Go σ′ (TIf c2 (k-t2 K) (k-n2 K)) nx → Then bs nx σ′ e′ fin → Then bs2 nx σ′ e′ fin
      ms-then-b g (tTo {zq} r) =
        tTo (ms (λ e → ml-ab ND at (nb-of bb (ml-b at) zq (subst (λ t → In zq (succsOf t)) (sym (k-tb K)) (go-succ (TIf c2 (k-t2 K) (k-n2 K)) g)) e)) r)

    conds2′ : ∀ {y} → (y ≡ a′) ⊎ (In y bs × ((bStart y ≡ bStart ba → ⊥) × (bStart y ≡ bStart bb → ⊥))) → TermT (bTerm y)
    conds2′ (inj₁ refl)        = comb-t tc1 tc2 CB
    conds2′ (inj₂ (i , _ , _)) = T _ i

    conds2 : CondsT bs2
    conds2 y i = conds2′ (ml-in ND at y i)

  mutual
    fold-go : ∀ (f : Fuel) entry bs → NoDupK bStart bs → CondsT bs → ∀ {σ e fin} → Runs bs entry σ e fin → Runs (foldGo f entry bs) entry σ e fin
    fold-go Done     entry bs ND T r = r
    fold-go (More f) entry bs ND T r = fold-nx f entry bs ND T (mergeIn entry (predMap bs) bs) refl r

    fold-nx : ∀ (f : Fuel) entry bs → NoDupK bStart bs → CondsT bs → (mb : HP.Maybe (List Block)) → mergeIn entry (predMap bs) bs ≡ mb
            → ∀ {σ e fin} → Runs bs entry σ e fin → Runs (foldNext f entry bs mb) entry σ e fin
    fold-nx f entry bs ND T HP.Nothing    e r = r
    fold-nx f entry bs ND T (HP.Just bs2) e r =
      fold-go f entry bs2 (Fold.nd2 entry bs bs2 (mg-in entry (predMap bs) bs e) ND T) (Fold.conds2 entry bs bs2 (mg-in entry (predMap bs) bs e) ND T)
        (Fold.ms entry bs bs2 (mg-in entry (predMap bs) bs e) ND T (Fold.entry-not-b entry bs bs2 (mg-in entry (predMap bs) bs e) ND T) r)

  -- joinConds: where the blocks have each their own start.
  join-sim : ∀ {entry bs σ e fin} → NoDupK bStart bs → CondsT bs → Runs bs entry σ e fin → Runs (joinConds entry bs) entry σ e fin
  join-sim {entry} {bs} ND T r = fold-go (More (fuelL bs Done)) entry bs ND T r

  -- And what it gives has too, and its conditions are of one bit.
  mutual
    inv-go : ∀ (f : Fuel) entry bs → NoDupK bStart bs → CondsT bs → NoDupK bStart (foldGo f entry bs) × CondsT (foldGo f entry bs)
    inv-go Done     entry bs ND T = ND , T
    inv-go (More f) entry bs ND T = inv-nx f entry bs ND T (mergeIn entry (predMap bs) bs) refl

    inv-nx : ∀ (f : Fuel) entry bs → NoDupK bStart bs → CondsT bs → (mb : HP.Maybe (List Block)) → mergeIn entry (predMap bs) bs ≡ mb
           → NoDupK bStart (foldNext f entry bs mb) × CondsT (foldNext f entry bs mb)
    inv-nx f entry bs ND T HP.Nothing    e = ND , T
    inv-nx f entry bs ND T (HP.Just bs2) e =
      inv-go f entry bs2 (Fold.nd2 entry bs bs2 (mg-in entry (predMap bs) bs e) ND T) (Fold.conds2 entry bs bs2 (mg-in entry (predMap bs) bs e) ND T)

  join-inv : ∀ entry bs → NoDupK bStart bs → CondsT bs → NoDupK bStart (joinConds entry bs) × CondsT (joinConds entry bs)
  join-inv entry bs ND T = inv-go (More (fuelL bs Done)) entry bs ND T
