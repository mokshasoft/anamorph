-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Prop, which agda2hs compiles.)
--
-- Every block propagated: the seed propGo gives each
-- block, and the end environments it has when it does; the blocks found by
-- address; what the seeds agree on.
module Anamorph.Flow.Prop.Seeds where

open import Haskell.Prelude hiding (Eq; _>>=_; map; Maybe; Just; Nothing; _,_; _×_; _,_,_; _<_; reverse)
open import Haskell.Prim using (magic)
open import Haskell.Law.Eq.Def using (equality; eqReflexivity)
open import Haskell.Law.Eq.Instances using (iLawfulEqInteger)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (sym; cong; cong₂; trans; subst; subst₂)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
import Haskell.Prelude as HP
open import Haskell.Data.Maybe using (mapMaybe)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Target using (byAddr)
open import Anamorph.Flow.Prop renaming (subst to substE)
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws using (bool; if-T; if-F; T≢F; ||-T)
open import Anamorph.Prim.Names.Maps using (in-rev; lookup-in)
open import Anamorph.Prim.Names.Member using (In; in-here; in-there; keyed)

private variable
  A B : Set

-- ---------------------------------------------------------------------------
-- Lists

in-map′ : ∀ (f : A → B) (x : A) (xs : List A) → In x xs → In (f x) (HP.map f xs)
in-map′ f x (x ∷ xs) in-here      = in-here
in-map′ f x (y ∷ xs) (in-there t) = in-there (in-map′ f x xs t)

in-map-inv-c : ∀ (f : A → B) (y : B) (x : A) (xs : List A) → Σ A (λ z → In z xs × y ≡ f z) → Σ A (λ z → In z (x ∷ xs) × y ≡ f z)
in-map-inv-c f y x xs (z , t , e) = z , in-there t , e

in-map-inv′ : ∀ (f : A → B) (y : B) (xs : List A) → In y (HP.map f xs) → Σ A (λ x → In x xs × y ≡ f x)
in-map-inv′ f y (x ∷ xs) in-here      = x , in-here , refl
in-map-inv′ f y (x ∷ xs) (in-there t) = in-map-inv-c f y x xs (in-map-inv′ f y xs t)

pair-inj : ∀ {a c : A} {b d : B} → HT._,_ a b ≡ HT._,_ c d → (a ≡ c) × (b ≡ d)
pair-inj refl = refl , refl

just-inj‴ : ∀ {x y : A} → HM.Just x ≡ HM.Just y → x ≡ y
just-inj‴ refl = refl

-- A reversal keeps what is in it.
rev-in′ : ∀ {x : A} (acc xs : List A) → In x xs ⊎ In x acc → In x (HP.foldl (λ ys y → y ∷ ys) acc xs)
rev-in′ acc []       (inj₁ ())
rev-in′ acc []       (inj₂ t)            = t
rev-in′ acc (y ∷ xs) (inj₁ in-here)      = rev-in′ (y ∷ acc) xs (inj₂ in-here)
rev-in′ acc (y ∷ xs) (inj₁ (in-there t)) = rev-in′ (y ∷ acc) xs (inj₁ t)
rev-in′ acc (y ∷ xs) (inj₂ t)            = rev-in′ (y ∷ acc) xs (inj₂ (in-there t))

rev-out′ : ∀ {x : A} {xs : List A} → In x [] ⊎ In x xs → In x xs
rev-out′ (inj₁ ())
rev-out′ (inj₂ t′) = t′

rev-out : ∀ {x : A} (xs : List A) → In x (HP.foldl (λ ys y → y ∷ ys) [] xs) → In x xs
rev-out {x = x} xs t = rev-out′ (in-rev x [] xs t)

-- ---------------------------------------------------------------------------
-- Found by address

-- No two of a list at one address.
data NoDupK (key : A → Integer) : List A → Set where
  nd-nil  : NoDupK key []
  nd-cons : ∀ {x xs} → (∀ y → In y xs → key y ≡ key x → HP.⊥) → NoDupK key xs → NoDupK key (x ∷ xs)

UniqK : (A → Integer) → List A → Set
UniqK {A} key xs = ∀ (y z : A) → In y xs → In z xs → key y ≡ key z → y ≡ z

uniq-there : ∀ (key : A → Integer) (x : A) (xs : List A) → UniqK key (x ∷ xs) → UniqK key xs
uniq-there key x xs U y z i j e = U y z (in-there i) (in-there j) e

nodup-uniq : ∀ (key : A → Integer) (xs : List A) → NoDupK key xs → UniqK key xs
nodup-uniq key (x ∷ xs) (nd-cons n d) .x .x in-here      in-here      e = refl
nodup-uniq key (x ∷ xs) (nd-cons n d) .x z  in-here      (in-there j) e = magic (n z j (sym e))
nodup-uniq key (x ∷ xs) (nd-cons n d) y  .x (in-there i) in-here      e = magic (n y i e)
nodup-uniq key (x ∷ xs) (nd-cons n d) y  z  (in-there i) (in-there j) e = nodup-uniq key xs d y z i j e

-- A key's pairs: of the list's members.
PairsOf : (A → Integer) → List A → AddrMap A → Set
PairsOf {A} key xs ps = ∀ (p : Integer HT.× A) → In p ps → Σ A (λ y → In y xs × p ≡ HT._,_ (key y) y)

pairs-there : ∀ (key : A → Integer) (xs : List A) (j : Integer) (v : A) (m : AddrMap A) → PairsOf key xs (HT._,_ j v ∷ m) → PairsOf key xs m
pairs-there key xs j v m P p t = P p (in-there t)

pairs-keyed : ∀ (key : A → Integer) (xs : List A) → PairsOf key xs (keyed key id xs)
pairs-keyed key xs p t = in-map-inv′ (λ y → HT._,_ (key y) y) p xs (rev-out (HP.map (λ y → HT._,_ (key y) y) xs) t)

-- What a key finds: the one at it.
lookup-pr-t′ : ∀ (key : A → Integer) (xs : List A) (x : A) (j : Integer) (v : A) → UniqK key xs → In x xs → key x ≡ j
             → Σ A (λ y → In y xs × HT._,_ j v ≡ HT._,_ (key y) y) → HM.Just v ≡ HM.Just x
lookup-pr-t′ key xs x j v U ix e (y , iy , pe) =
  cong HM.Just (trans (proj₂ (pair-inj pe)) (U y x iy ix (trans (sym (proj₁ (pair-inj pe))) (sym e))))

lookup-pr-t : ∀ (key : A → Integer) (xs : List A) (x : A) (j : Integer) (v : A) (m : AddrMap A) → UniqK key xs → In x xs
            → PairsOf key xs (HT._,_ j v ∷ m) → key x ≡ j → HM.Just v ≡ HM.Just x
lookup-pr-t key xs x j v m U ix P e = lookup-pr-t′ key xs x j v U ix e (P (HT._,_ j v) in-here)

lookup-pr-c : ∀ (key : A → Integer) (xs : List A) (x : A) (j : Integer) (v : A) (m : AddrMap A) → UniqK key xs → In x xs
            → PairsOf key xs (HT._,_ j v ∷ m) → In (HT._,_ (key x) x) (HT._,_ j v ∷ m)
            → (In (HT._,_ (key x) x) m → lookupM (key x) m ≡ HM.Just x)
            → (c : Bool) → (key x == j) ≡ c → (if c then HM.Just v else lookupM (key x) m) ≡ HM.Just x
lookup-pr-c key xs x j v m U ix P t ih True  c = lookup-pr-t key xs x j v m U ix P (equality (key x) j c)
lookup-pr-c key xs x j v m U ix P in-here      ih False c = magic (T≢F (eqReflexivity (key x)) c)
lookup-pr-c key xs x j v m U ix P (in-there t) ih False c = ih t

lookup-pr : ∀ (key : A → Integer) (xs : List A) (x : A) (ps : AddrMap A) → UniqK key xs → In x xs → PairsOf key xs ps
          → In (HT._,_ (key x) x) ps → lookupM (key x) ps ≡ HM.Just x
lookup-pr key xs x (HT._,_ j v ∷ m) U ix P t =
  lookup-pr-c key xs x j v m U ix P t (lookup-pr key xs x m U ix (pairs-there key xs j v m P)) (key x == j) refl

-- Of no two at one address, each is found at its own.
lookup-uniq : ∀ (key : A → Integer) (xs : List A) (x : A) → UniqK key xs → In x xs → lookupM (key x) (keyed key id xs) ≡ HM.Just x
lookup-uniq key xs x U ix =
  lookup-pr key xs x (keyed key id xs) U ix (pairs-keyed key xs)
    (rev-in′ [] (HP.map (λ y → HT._,_ (key y) y) xs) (inj₁ (in-map′ (λ y → HT._,_ (key y) y) x xs ix)))

-- What an address finds is at it.
lookup-at-c : ∀ (a j : Integer) (v x : A) (m : AddrMap A) → (lookupM a m ≡ HM.Just x → In (HT._,_ a x) m)
            → (c : Bool) → (a == j) ≡ c → (if c then HM.Just v else lookupM a m) ≡ HM.Just x → In (HT._,_ a x) (HT._,_ j v ∷ m)
lookup-at-c a j v x m ih True  c h = subst₂ (λ u w → In (HT._,_ u w) (HT._,_ j v ∷ m)) (sym (equality a j c)) (just-inj‴ h) in-here
lookup-at-c a j v x m ih False c h = in-there (ih h)

lookup-at : ∀ (a : Integer) (m : AddrMap A) (x : A) → lookupM a m ≡ HM.Just x → In (HT._,_ a x) m
lookup-at a []               x ()
lookup-at a (HT._,_ j v ∷ m) x h = lookup-at-c a j v x m (lookup-at a m x) (a == j) refl h

lookup-key″ : ∀ (key : A → Integer) (xs : List A) (a : Integer) (x : A) → Σ A (λ y → In y xs × HT._,_ a x ≡ HT._,_ (key y) y) → key x ≡ a
lookup-key″ key xs a x (y , _ , e) = subst (λ z → key z ≡ a) (sym (proj₂ (pair-inj e))) (sym (proj₁ (pair-inj e)))

lookup-key : ∀ (key : A → Integer) (xs : List A) (a : Integer) (x : A) → lookupM a (keyed key id xs) ≡ HM.Just x → key x ≡ a
lookup-key key xs a x h = lookup-key″ key xs a x (pairs-keyed key xs (HT._,_ a x) (lookup-at a (keyed key id xs) x h))


-- ---------------------------------------------------------------------------
-- The seed of each block

SB : Set
SB = Env HT.× Block

module SeedsOf (pc : PropCfg) (entry : Integer) (seeds : AddrMap Env) (preds : AddrMap (List Integer)) where

  outOf : SB → Block
  outOf sb = fst (propagateBlock pc (HT.fst sb) (HT.snd sb))

  endOf : SB → Env
  endOf sb = snd (propagateBlock pc (HT.fst sb) (HT.snd sb))

  predsOf : Integer → List Integer
  predsOf a = nubI [] (findWithDefaultM [] a preds)

  seedAt : AddrMap Env → Integer → Env
  seedAt ends a = seedOf entry seeds ends a (predsOf a)

  mutual
    seedsGo : AddrMap Env → List Block → List SB
    seedsGo ends []         = []
    seedsGo ends (b ∷ rest) = seedsNext ends rest b (seedAt ends (bStart b))

    seedsNext : AddrMap Env → List Block → Block → Env → List SB
    seedsNext ends rest b s = HT._,_ s b ∷ seedsGo (insertM (bStart b) (endOf (HT._,_ s b)) ends) rest

  go-seeds : ∀ (ends : AddrMap Env) (bs : List Block) → propGo pc entry seeds preds ends bs ≡ HP.map outOf (seedsGo ends bs)
  go-seeds ends []         = refl
  go-seeds ends (b ∷ rest) =
    cong (outOf (HT._,_ (seedAt ends (bStart b)) b) ∷_) (go-seeds (insertM (bStart b) (endOf (HT._,_ (seedAt ends (bStart b)) b)) ends) rest)

  snd-seeds : ∀ (ends : AddrMap Env) (bs : List Block) → HP.map HT.snd (seedsGo ends bs) ≡ bs
  snd-seeds ends []         = refl
  snd-seeds ends (b ∷ rest) = cong (b ∷_) (snd-seeds (insertM (bStart b) (endOf (HT._,_ (seedAt ends (bStart b)) b)) ends) rest)

  -- The end environments propGo has: of blocks before, at their starts.
  EndsOK : List SB → AddrMap Env → Set
  EndsOK all ends = ∀ q e → lookupM q ends ≡ HM.Just e → Σ SB (λ sb → In sb all × (bStart (HT.snd sb) ≡ q × e ≡ endOf sb))

  SeedFrom : List SB → SB → Set
  SeedFrom all sb = Σ (AddrMap Env) (λ ends → EndsOK all ends × HT.fst sb ≡ seedAt ends (bStart (HT.snd sb)))

  ends-ins-c : ∀ (all : List SB) (ends : AddrMap Env) (sb : SB) → In sb all → EndsOK all ends → ∀ q e
             → (c : Bool) → (q == bStart (HT.snd sb)) ≡ c → (if c then HM.Just (endOf sb) else lookupM q ends) ≡ HM.Just e
             → Σ SB (λ sb′ → In sb′ all × (bStart (HT.snd sb′) ≡ q × e ≡ endOf sb′))
  ends-ins-c all ends sb i E q e True  c h = sb , i , sym (equality q (bStart (HT.snd sb)) c) , sym (just-inj‴ h)
  ends-ins-c all ends sb i E q e False c h = E q e h

  ends-ins : ∀ (all : List SB) (ends : AddrMap Env) (sb : SB) → In sb all → EndsOK all ends
           → EndsOK all (insertM (bStart (HT.snd sb)) (endOf sb) ends)
  ends-ins all ends sb i E q e h = ends-ins-c all ends sb i E q e (q == bStart (HT.snd sb)) refl h

  seeds-from : ∀ (all : List SB) (ends : AddrMap Env) (rest : List Block) → EndsOK all ends
             → (∀ x → In x (seedsGo ends rest) → In x all) → ∀ sb → In sb (seedsGo ends rest) → SeedFrom all sb
  seeds-from all ends (b ∷ rest) E S .(HT._,_ (seedAt ends (bStart b)) b) in-here = ends , E , refl
  seeds-from all ends (b ∷ rest) E S sb (in-there t) =
    seeds-from all (insertM (bStart b) (endOf (HT._,_ (seedAt ends (bStart b)) b)) ends) rest
      (ends-ins all ends (HT._,_ (seedAt ends (bStart b)) b) (S _ in-here) E)
      (λ x i → S x (in-there i)) sb t

  -- Every block's seed: from the ends of blocks of the list.
  seed-from : ∀ (bs : List Block) → ∀ sb → In sb (seedsGo emptyM bs) → SeedFrom (seedsGo emptyM bs) sb
  seed-from bs = seeds-from (seedsGo emptyM bs) emptyM bs (λ q e ()) (λ x i → i)

  -- No two blocks at one address: no two seeded ones.
  nodup-snd : ∀ (xs : List SB) → NoDupK bStart (HP.map HT.snd xs) → NoDupK (λ sb → bStart (HT.snd sb)) xs
  nodup-snd []       nd-nil         = nd-nil
  nodup-snd (x ∷ xs) (nd-cons n d) = nd-cons (λ y i e → n (HT.snd y) (in-map′ HT.snd y xs i) e) (nodup-snd xs d)

-- ---------------------------------------------------------------------------
-- What the seeds agree on

fmap-just : ∀ (f : A → B) (m : HM.Maybe A) {y : B} → fmap f m ≡ HM.Just y → Σ A (λ x → m ≡ HM.Just x × f x ≡ y)
fmap-just f HM.Nothing  ()
fmap-just f (HM.Just x) refl = x , refl , refl

mm-there : ∀ (f : A → HM.Maybe B) (x : A) (xs : List A) {y : B} → Σ A (λ z → In z xs × f z ≡ HM.Just y) → Σ A (λ z → In z (x ∷ xs) × f z ≡ HM.Just y)
mm-there f x xs (z , i , e) = z , in-there i , e

mutual
  in-mapMaybe : ∀ (f : A → HM.Maybe B) (xs : List A) {y : B} → In y (mapMaybe f xs) → Σ A (λ z → In z xs × f z ≡ HM.Just y)
  in-mapMaybe f (x ∷ xs) t = in-mm-c f x xs (f x) refl t

  in-mm-c : ∀ (f : A → HM.Maybe B) (x : A) (xs : List A) {y : B} (m : HM.Maybe B) → f x ≡ m
          → In y (maybe id _∷_ m (mapMaybe f xs)) → Σ A (λ z → In z (x ∷ xs) × f z ≡ HM.Just y)
  in-mm-c f x xs HM.Nothing  e t            = mm-there f x xs (in-mapMaybe f xs t)
  in-mm-c f x xs (HM.Just z) e in-here      = x , in-here , e
  in-mm-c f x xs (HM.Just z) e (in-there t) = mm-there f x xs (in-mapMaybe f xs t)

-- A binding the two agree on: the first's, and the second has one eqBind says is it.
agreeG : Bind → Bind → HM.Maybe Bind
agreeG u v = if eqBind u v then HM.Just u else HM.Nothing

g-just : ∀ (u0 u : Bind) (c : Bool) → (if c then HM.Just u0 else HM.Nothing) ≡ HM.Just u → (u0 ≡ u) × (c ≡ True)
g-just u0 .u0 True  refl = refl , refl
g-just u0 u   False ()

AgreeAt : Env → Env → String → Bind → Set
AgreeAt x y k u = In (HT._,_ k u) x × Σ Bind (λ v → lookupNM k y ≡ HM.Just v × eqBind u v ≡ True)

agree-e : ∀ (x y : Env) (k k0 : String) (u u0 v : Bind) → In (HT._,_ k0 u0) x → lookupNM k0 y ≡ HM.Just v → k0 ≡ k
        → (u0 ≡ u) × (eqBind u0 v ≡ True) → AgreeAt x y k u
agree-e x y k .k u .u v i lk refl (refl , t) = i , v , lk , t

agree-d : ∀ (x y : Env) (k k0 : String) (u u0 : Bind) → In (HT._,_ k0 u0) x
        → Σ Bind (λ v → lookupNM k0 y ≡ HM.Just v × HT._,_ k0 (agreeG u0 v) ≡ HT._,_ k (HM.Just u)) → AgreeAt x y k u
agree-d x y k k0 u u0 i (v , lk , e) =
  agree-e x y k k0 u u0 v i lk (proj₁ (pair-inj e)) (g-just u0 u (eqBind u0 v) (proj₂ (pair-inj e)))

agree-c : ∀ (x y : Env) (k : String) (u : Bind)
        → Σ (String HT.× Bind) (λ kv → In kv x × fmap (λ v → HT._,_ (HT.fst kv) (agreeG (HT.snd kv) v)) (lookupNM (HT.fst kv) y) ≡ HM.Just (HT._,_ k (HM.Just u)))
        → AgreeAt x y k u
agree-c x y k u (HT._,_ k0 u0 , i , e) = agree-d x y k k0 u u0 i (fmap-just _ (lookupNM k0 y) e)

agree-b : ∀ (x y : Env) (k : String) (u : Bind) (k′ : String) (mb : HM.Maybe Bind)
        → In (HT._,_ k′ mb) (intersectionWithNM agreeG x y)
        → Σ Bind (λ u′ → mb ≡ HM.Just u′ × HT._,_ k′ u′ ≡ HT._,_ k u) → AgreeAt x y k u
agree-b x y k u .k .(HM.Just u) i (.u , refl , refl) = agree-c x y k u (in-mapMaybe _ x i)

agree-a : ∀ (x y : Env) (k : String) (u : Bind)
        → Σ (String HT.× HM.Maybe Bind) (λ kv → In kv (intersectionWithNM agreeG x y) × fmap (λ w → HT._,_ (HT.fst kv) w) (id (HT.snd kv)) ≡ HM.Just (HT._,_ k u))
        → AgreeAt x y k u
agree-a x y k u (HT._,_ k′ mb , i , e) = agree-b x y k u k′ mb i (fmap-just _ mb e)

agree-in : ∀ (x y : Env) (k : String) (u : Bind) → In (HT._,_ k u) (agreeE x y) → AgreeAt x y k u
agree-in x y k u t = agree-a x y k u (in-mapMaybe _ (intersectionWithNM agreeG x y) t)

-- What allJust gives: one for each.
allJust-in-e : ∀ {x : Env} {ws : List Env} {m : HM.Maybe Env} → Σ Env (λ v → m ≡ HM.Just v × In v ws) → Σ Env (λ v → m ≡ HM.Just v × In v (x ∷ ws))
allJust-in-e (v , e , i) = v , e , in-there i

allJust-in-d : ∀ (f : Integer → HM.Maybe Env) (q : Integer) (qs : List Integer) (vs : List Env) (q′ : Integer) (x : Env)
             → (∀ ws → allJust (HP.map f qs) ≡ HM.Just ws → In q′ qs → Σ Env (λ v → f q′ ≡ HM.Just v × In v ws))
             → f q ≡ HM.Just x → Σ (List Env) (λ ws → allJust (HP.map f qs) ≡ HM.Just ws × (x ∷ ws) ≡ vs) → In q′ (q ∷ qs)
             → Σ Env (λ v → f q′ ≡ HM.Just v × In v vs)
allJust-in-d f q qs .(x ∷ ws) .q x ih e (ws , h , refl) in-here      = x , e , in-here
allJust-in-d f q qs .(x ∷ ws) q′ x ih e (ws , h , refl) (in-there t) = allJust-in-e (ih ws h t)

allJust-in-c : ∀ (f : Integer → HM.Maybe Env) (q : Integer) (qs : List Integer) (vs : List Env) (q′ : Integer)
             → (∀ ws → allJust (HP.map f qs) ≡ HM.Just ws → In q′ qs → Σ Env (λ v → f q′ ≡ HM.Just v × In v ws))
             → (m : HM.Maybe Env) → f q ≡ m → allJust (m ∷ HP.map f qs) ≡ HM.Just vs → In q′ (q ∷ qs)
             → Σ Env (λ v → f q′ ≡ HM.Just v × In v vs)
allJust-in-c f q qs vs q′ ih HM.Nothing  e () t
allJust-in-c f q qs vs q′ ih (HM.Just x) e h t = allJust-in-d f q qs vs q′ x ih e (fmap-just (x ∷_) (allJust (HP.map f qs)) h) t

allJust-in : ∀ (f : Integer → HM.Maybe Env) (qs : List Integer) (vs : List Env) (q : Integer)
           → allJust (HP.map f qs) ≡ HM.Just vs → In q qs → Σ Env (λ v → f q ≡ HM.Just v × In v vs)
allJust-in f (q ∷ qs) vs q′ h t = allJust-in-c f q qs vs q′ (λ ws h′ t′ → allJust-in f qs ws q′ h′ t′) (f q) refl h t

-- ---------------------------------------------------------------------------
-- A block's predecessors

in-++l : ∀ {x : A} (xs ys : List A) → In x xs → In x (xs ++ ys)
in-++l (x ∷ xs) ys in-here      = in-here
in-++l (y ∷ xs) ys (in-there t) = in-there (in-++l xs ys t)

in-++r : ∀ {x : A} (xs ys : List A) → In x ys → In x (xs ++ ys)
in-++r []       ys t = t
in-++r (y ∷ xs) ys t = in-there (in-++r xs ys t)

ins-look : ∀ (k s : Integer) (v : List Integer) (m : AddrMap (List Integer)) (mo : HM.Maybe (List Integer))
         → lookupM s (insertWithAt _++_ k v m mo) ≡ (if s == k then HM.Just (maybe v (v ++_) mo) else lookupM s m)
ins-look k s v m HM.Nothing  = refl
ins-look k s v m (HM.Just o) = refl

mb-in : ∀ {x : Integer} (v : List Integer) (mo : HM.Maybe (List Integer)) → In x v → In x (maybe v (v ++_) mo)
mb-in v HM.Nothing  t = t
mb-in v (HM.Just o) t = in-++l v o t

PredAt : AddrMap (List Integer) → Integer → Integer → Set
PredAt m s x = Σ (List Integer) (λ L → lookupM s m ≡ HM.Just L × In x L)

pm-here : ∀ (k x : Integer) (v : List Integer) (m : AddrMap (List Integer)) → In x v → PredAt (insertWithM _++_ k v m) k x
pm-here k x v m ix =
  maybe v (v ++_) (lookupM k m) , trans (ins-look k k v m (lookupM k m)) (if-T (eqReflexivity k)) , mb-in v (lookupM k m) ix

pm-old-c : ∀ (k s x : Integer) (v L : List Integer) (m : AddrMap (List Integer)) → lookupM s m ≡ HM.Just L → In x L
         → (c : Bool) → (s == k) ≡ c → (if c then HM.Just (maybe v (v ++_) (lookupM k m)) else lookupM s m) ≡ HM.Just (if c then v ++ L else L)
pm-old-c k s x v L m lk ix True  c = cong (λ z → HM.Just (maybe v (v ++_) z)) (trans (cong (λ z → lookupM z m) (sym (equality s k c))) lk)
pm-old-c k s x v L m lk ix False c = lk

pm-in : ∀ {x : Integer} (v L : List Integer) (c : Bool) → In x L → In x (if c then v ++ L else L)
pm-in v L True  t = in-++r v L t
pm-in v L False t = t

pm-old : ∀ (k s x : Integer) (v : List Integer) (m : AddrMap (List Integer)) → PredAt m s x → PredAt (insertWithM _++_ k v m) s x
pm-old k s x v m (L , lk , ix) =
  (if (s == k) then v ++ L else L) ,
  trans (ins-look k s v m (lookupM k m)) (pm-old-c k s x v L m lk ix (s == k) refl) ,
  pm-in v L (s == k) ix

PM : ∀ (ps : List (Integer HT.× List Integer)) (m : AddrMap (List Integer)) (s x : Integer)
   → Σ (List Integer) (λ l → In (HT._,_ s l) ps × In x l) ⊎ PredAt m s x
   → PredAt (HP.foldl (λ m′ kv → insertWithM _++_ (HT.fst kv) (HT.snd kv) m′) m ps) s x
PM []                     m s x (inj₁ (l , () , _))
PM []                     m s x (inj₂ r)                       = r
PM (HT._,_ k v ∷ ps) m .k x (inj₁ (.v , in-here , ix))     = PM ps (insertWithM _++_ k v m) k x (inj₂ (pm-here k x v m ix))
PM (HT._,_ k v ∷ ps) m s  x (inj₁ (l , in-there t , ix))   = PM ps (insertWithM _++_ k v m) s x (inj₁ (l , t , ix))
PM (HT._,_ k v ∷ ps) m s  x (inj₂ r)                       = PM ps (insertWithM _++_ k v m) s x (inj₂ (pm-old k s x v m r))

-- nubI keeps each.
nubI-seen : ∀ (seen : List Integer) (y x : Integer) (ys : List Integer) → (x == y) ≡ True ⊎ elem x seen ≡ True
          → elem x seen ≡ True ⊎ In x (y ∷ nubI (y ∷ seen) ys)
nubI-seen seen y x ys (inj₁ e) = inj₂ (subst (λ z → In z (y ∷ nubI (y ∷ seen) ys)) (sym (equality x y e)) in-here)
nubI-seen seen y x ys (inj₂ h) = inj₁ h

nubI-there : ∀ (seen : List Integer) (y x : Integer) (ys : List Integer) → elem x (y ∷ seen) ≡ True ⊎ In x (nubI (y ∷ seen) ys)
           → elem x seen ≡ True ⊎ In x (y ∷ nubI (y ∷ seen) ys)
nubI-there seen y x ys (inj₁ h) = nubI-seen seen y x ys (||-T {x == y} h)
nubI-there seen y x ys (inj₂ t) = inj₂ (in-there t)

mutual
  nubI-cover : ∀ (seen xs : List Integer) (x : Integer) → In x xs → elem x seen ≡ True ⊎ In x (nubI seen xs)
  nubI-cover seen (y ∷ ys) x i = nubI-c seen y ys x i (elem y seen) refl

  nubI-c : ∀ (seen : List Integer) (y : Integer) (ys : List Integer) (x : Integer) → In x (y ∷ ys) → (b : Bool) → elem y seen ≡ b
         → elem x seen ≡ True ⊎ In x (if b then nubI seen ys else y ∷ nubI (y ∷ seen) ys)
  nubI-c seen y ys .y in-here      True  e = inj₁ e
  nubI-c seen y ys x  (in-there t) True  e = nubI-cover seen ys x t
  nubI-c seen y ys .y in-here      False e = inj₂ in-here
  nubI-c seen y ys x  (in-there t) False e = nubI-there seen y x ys (nubI-cover (y ∷ seen) ys x t)
