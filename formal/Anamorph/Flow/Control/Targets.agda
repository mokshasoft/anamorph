-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The passes on the control flow name no target their input did not, or
-- the entry (Sem.Tails's TargetsIn): pruning keeps blocks, a constant
-- condition keeps one of its sides, a jump through hops goes where a hop
-- does, the order of the blocks swaps a condition's sides, and a merged
-- condition goes where the two it merges did.
module Anamorph.Flow.Control.Targets where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Empty using (⊥)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (subst; sym; trans; cong)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.IR.Simplify using (Fuel; Done; More)
open import Anamorph.IR.Simplify.Typing using (if-elim)
open import Anamorph.IR.Cases using (uniq-in)
open import Anamorph.Flow.Live using (byAddr; predMap)
open import Anamorph.Flow.Control
open import Anamorph.Flow.Prop.GraphSim using (found-in)
open import Anamorph.Flow.Control.Value using (site-inv; module IsSite; valued-eq)
open import Anamorph.Flow.Sem.Tails using (TargetIn; TargetsIn; tgt-trans; tgt-refl)
open import Anamorph.Prim.Names using (AddrMap; emptyM; lookupM; memberM; insertM)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there)

-- ---------------------------------------------------------------------------
-- Lists

map-there : ∀ {A B : Set} {f : A → B} {y : B} {x : A} {xs : List A} → Σ A (λ z → In z xs × y ≡ f z) → Σ A (λ z → In z (x ∷ xs) × y ≡ f z)
map-there (z , i , e) = z , in-there i , e

in-map-inv : ∀ {A B : Set} (f : A → B) (y : B) (xs : List A) → In y (map f xs) → Σ A (λ x → In x xs × y ≡ f x)
in-map-inv f y (x ∷ xs) in-here      = x , in-here , refl
in-map-inv f y (x ∷ xs) (in-there i) = map-there (in-map-inv f y xs i)

in-map : ∀ {A B : Set} (f : A → B) (x : A) (xs : List A) → In x xs → In (f x) (map f xs)
in-map f x (x ∷ xs) in-here      = in-here
in-map f x (y ∷ xs) (in-there i) = in-there (in-map f x xs i)

mutual
  in-filter-inv : ∀ {A : Set} (p : A → Bool) (y : A) (xs : List A) → In y (filter p xs) → In y xs
  in-filter-inv p y (x ∷ xs) = if-elim (λ l → In y l → In y (x ∷ xs)) (p x) (λ _ → in-cons p y x xs) (λ _ j → in-there (in-filter-inv p y xs j))

  in-cons : ∀ {A : Set} (p : A → Bool) (y x : A) (xs : List A) → In y (x ∷ filter p xs) → In y (x ∷ xs)
  in-cons p y x xs in-here      = in-here
  in-cons p y x xs (in-there j) = in-there (in-filter-inv p y xs j)

in-app-l : ∀ {A : Set} (y : A) (xs ys : List A) → In y xs → In y (xs ++ ys)
in-app-l y (x ∷ xs) ys in-here      = in-here
in-app-l y (x ∷ xs) ys (in-there i) = in-there (in-app-l y xs ys i)

in-app-r : ∀ {A : Set} (y : A) (xs ys : List A) → In y ys → In y (xs ++ ys)
in-app-r y []       ys i = i
in-app-r y (x ∷ xs) ys i = in-there (in-app-r y xs ys i)

app-there : ∀ {A : Set} {y x : A} {xs ys : List A} → In y xs ⊎ In y ys → In y (x ∷ xs) ⊎ In y ys
app-there (inj₁ i) = inj₁ (in-there i)
app-there (inj₂ i) = inj₂ i

in-app-inv : ∀ {A : Set} (y : A) (xs ys : List A) → In y (xs ++ ys) → In y xs ⊎ In y ys
in-app-inv y []       ys i            = inj₂ i
in-app-inv y (x ∷ xs) ys in-here      = inj₁ in-here
in-app-inv y (x ∷ xs) ys (in-there i) = app-there (in-app-inv y xs ys i)

in-once : ∀ (a : Integer) (xs : List Integer) → In a (targetsOnce xs) → In a xs
in-once a (x ∷ xs) in-here      = in-here
in-once a (x ∷ xs) (in-there i) = in-there (in-once a xs (in-filter-inv (λ y → not (y == x)) a (targetsOnce xs) i))

-- ---------------------------------------------------------------------------
-- Ends and blocks

-- An end's targets are the blocks' or the entry.
TermIn : Integer → List Block → Term → Set
TermIn entry bs t = ∀ x → In x (succsOf t) → (x ≡ entry) ⊎ TargetIn bs x

-- The second end's targets are the first's.
SubT : Term → Term → Set
SubT t t′ = ∀ x → In x (succsOf t′) → In x (succsOf t)

own : ∀ entry bs b t → In b bs → SubT (bTerm b) t → TermIn entry bs t
own entry bs b t i s x j = inj₂ (b , i , s x j)

sub-blocks : ∀ entry bs bs′ → (∀ b → In b bs′ → In b bs) → TargetsIn entry bs bs′
sub-blocks entry bs bs′ s x (b , i , j) = inj₂ (b , s b i , j)

wt-at : ∀ entry bs (h : Term → Term) b′ b → b′ ≡ withTerm h b → TermIn entry bs (h (bTerm b)) → TermIn entry bs (bTerm b′)
wt-at entry bs h .(withTerm h b) b refl T = T

mt-at : ∀ entry bs (h : Term → Term) bs₀ → (∀ b → In b bs₀ → TermIn entry bs (h (bTerm b))) → ∀ x b′ → In x (succsOf (bTerm b′))
      → Σ Block (λ b → In b bs₀ × b′ ≡ withTerm h b) → (x ≡ entry) ⊎ TargetIn bs x
mt-at entry bs h bs₀ T x b′ j (b , i , e) = wt-at entry bs h b′ b e (T b i) x j

-- Each block's end mapped.
map-term : ∀ entry bs (h : Term → Term) bs₀ → (∀ b → In b bs₀ → TermIn entry bs (h (bTerm b))) → TargetsIn entry bs (map (withTerm h) bs₀)
map-term entry bs h bs₀ T x (b′ , i , j) = mt-at entry bs h bs₀ T x b′ j (in-map-inv (withTerm h) b′ bs₀ i)

-- ---------------------------------------------------------------------------
-- Pruning

prune-sub : ∀ entry bs b → In b (pruneUnreachable entry bs) → In b bs
prune-sub entry bs b =
  if-elim (λ l → In b l → In b bs) (closedUnder entry bs (reached entry bs))
    (λ _ → in-filter-inv (λ b → memberM (bStart b) (reached entry bs)) b bs) (λ _ i → i)

prune-tgt : ∀ entry bs → TargetsIn entry bs (pruneUnreachable entry bs)
prune-tgt entry bs = sub-blocks entry bs (pruneUnreachable entry bs) (prune-sub entry bs)

-- ---------------------------------------------------------------------------
-- Constant conditions

fixedIf-sub : ∀ m c g n → SubT (TIf c g n) (fixedIf m c g n)
fixedIf-sub HM.Nothing      c g n x j                  = j
fixedIf-sub (HM.Just True)  c g n x in-here            = in-there in-here
fixedIf-sub (HM.Just True)  c g n x (in-there ())
fixedIf-sub (HM.Just False) c g n x in-here            = in-here
fixedIf-sub (HM.Just False) c g n x (in-there ())

fixed-sub : ∀ t → SubT t (fixedT t)
fixed-sub (TIf c g n)    = fixedIf-sub (constCond c) c g n
fixed-sub (TRet xs)      x j = j
fixed-sub (TFall n)      x j = j
fixed-sub (TGoto g)      x j = j
fixed-sub (TSwitch e ts) x j = j
fixed-sub TEnd           x j = j

const-tgt : ∀ entry bs → TargetsIn entry bs (constBranches entry bs)
const-tgt entry bs =
  tgt-trans (map-term entry bs fixedT bs (λ b i → own entry bs b (fixedT (bTerm b)) i (fixed-sub (bTerm b))))
            (prune-tgt entry (map (withTerm fixedT) bs))

-- ---------------------------------------------------------------------------
-- Jumps to jumps

just-eq : ∀ {A : Set} {x y : A} → HM.Just x ≡ HM.Just y → x ≡ y
just-eq refl = refl

hopT-in : ∀ c tm t → hopT c tm ≡ HM.Just t → In t (succsOf tm)
hopT-in c (TGoto g) t =
  if-elim (λ m → m ≡ HM.Just t → In t (g ∷ [])) c (λ _ e → subst (λ z → In z (g ∷ [])) (just-eq e) in-here) (λ _ ())
hopT-in c (TRet _)      t ()
hopT-in c (TFall _)     t ()
hopT-in c (TIf _ _ _)   t ()
hopT-in c (TSwitch _ _) t ()
hopT-in c TEnd          t ()

hop-or : ∀ bs b → In b bs → ∀ t → In t (succsOf (bTerm b)) → ∀ {r} → (r ≡ t) ⊎ TargetIn bs r → TargetIn bs r
hop-or bs b i t j (inj₁ refl) = b , i , j
hop-or bs b i t j (inj₂ T)    = T

mutual
  follow-in : ∀ bs fu seen a → (follow fu seen (byAddr bs) a ≡ a) ⊎ TargetIn bs (follow fu seen (byAddr bs) a)
  follow-in bs Done     seen a = inj₁ refl
  follow-in bs (More f) seen a = followB-in bs f seen a (lookupM a (byAddr bs)) refl

  followB-in : ∀ bs f seen a m → lookupM a (byAddr bs) ≡ m
             → (followB f seen (byAddr bs) a m ≡ a) ⊎ TargetIn bs (followB f seen (byAddr bs) a m)
  followB-in bs f seen a HM.Nothing  e = inj₁ refl
  followB-in bs f seen a (HM.Just b) e = followH-in bs f seen a b (found-in bs a b e) (hopTo b) refl

  followH-in : ∀ bs f seen a b → In b bs → ∀ m → hopTo b ≡ m
             → (followH f seen (byAddr bs) a m ≡ a) ⊎ TargetIn bs (followH f seen (byAddr bs) a m)
  followH-in bs f seen a b i HM.Nothing  e = inj₁ refl
  followH-in bs f seen a b i (HM.Just t) e =
    if-elim (λ r → (r ≡ a) ⊎ TargetIn bs r) (memberM a seen) (λ _ → inj₁ refl)
      (λ _ → inj₂ (hop-or bs b i t (hopT-in (null (bStmts b)) (bTerm b) t e) (follow-in bs f (insertM a True seen) t)))

-- A switch's targets mapped: each the map of one of its own.
armK : (Integer → Integer) → List Integer HT.× Integer → List Integer HT.× Integer
armK h a = (fst a HT., h (snd a))

arm2 : ∀ h arms other x p → x ≡ snd p → Σ (List Integer HT.× Integer) (λ a → In a arms × p ≡ armK h a)
     → Σ Integer (λ y → In y (caseTargets (MkCases arms other)) × x ≡ h y)
arm2 h arms other x .(armK h a) e (a , ia , refl) =
  snd a , uniq-in (snd a) (map snd arms ++ maybeL other) (in-app-l (snd a) (map snd arms) (maybeL other) (in-map snd a arms ia)) , e

arm1 : ∀ h arms other x → Σ (List Integer HT.× Integer) (λ p → In p (map (armK h) arms) × x ≡ snd p)
     → Σ Integer (λ y → In y (caseTargets (MkCases arms other)) × x ≡ h y)
arm1 h arms other x (p , ip , e) = arm2 h arms other x p e (in-map-inv (armK h) p arms ip)

mb : ∀ (h : Integer → Integer) (other : HM.Maybe Integer) x → In x (maybeL (fmap h other)) → Σ Integer (λ y → In y (maybeL other) × x ≡ h y)
mb h (HM.Just o) x in-here      = o , in-here , refl
mb h (HM.Just o) x (in-there ())
mb h HM.Nothing  x ()

mb-lift : ∀ (h : Integer → Integer) arms (other : HM.Maybe Integer) x → Σ Integer (λ y → In y (maybeL other) × x ≡ h y)
        → Σ Integer (λ y → In y (caseTargets (MkCases arms other)) × x ≡ h y)
mb-lift h arms other x (o , io , e) = o , uniq-in o (map snd arms ++ maybeL other) (in-app-r o (map snd arms) (maybeL other) io) , e

ci-or : ∀ (h : Integer → Integer) arms (other : HM.Maybe Integer) x → In x (map snd (map (armK h) arms)) ⊎ In x (maybeL (fmap h other))
      → Σ Integer (λ y → In y (caseTargets (MkCases arms other)) × x ≡ h y)
ci-or h arms other x (inj₁ i) = arm1 h arms other x (in-map-inv snd x (map (armK h) arms) i)
ci-or h arms other x (inj₂ i) = mb-lift h arms other x (mb h other x i)

cases-in : ∀ h cs x → In x (caseTargets (mapCases h cs)) → Σ Integer (λ y → In y (caseTargets cs) × x ≡ h y)
cases-in h (MkCases arms other) x j =
  ci-or h arms other x (in-app-inv x (map snd (map (armK h) arms)) (maybeL (fmap h other)) (in-once x _ j))

mt-in : ∀ h t x → In x (succsOf (mapTargets h t)) → Σ Integer (λ y → In y (succsOf t) × x ≡ h y)
mt-in h (TFall n)      x in-here                = n , in-here , refl
mt-in h (TFall n)      x (in-there ())
mt-in h (TGoto g)      x in-here                = g , in-here , refl
mt-in h (TGoto g)      x (in-there ())
mt-in h (TIf c g n)    x in-here                = g , in-here , refl
mt-in h (TIf c g n)    x (in-there in-here)     = n , in-there in-here , refl
mt-in h (TIf c g n)    x (in-there (in-there ()))
mt-in h (TSwitch e cs) x j                      = cases-in h cs x j
mt-in h (TRet xs)      x ()
mt-in h TEnd           x ()

ft-at : ∀ entry bs b → In b bs → ∀ x → Σ Integer (λ y → In y (succsOf (bTerm b)) × x ≡ followAll bs y) → (x ≡ entry) ⊎ TargetIn bs x
ft-at entry bs b i .(followAll bs y) (y , iy , refl) = inj₂ (hop-or bs b i y iy (follow-in bs (More (fuelL bs Done)) emptyM y))

follow-term : ∀ entry bs b → In b bs → TermIn entry bs (mapTargets (followAll bs) (bTerm b))
follow-term entry bs b i x j = ft-at entry bs b i x (mt-in (followAll bs) (bTerm b) x j)

-- The order of the blocks: a condition's sides swapped.
swap2 : ∀ {x : Integer} (a b : Integer) → In x (b ∷ a ∷ []) → In x (a ∷ b ∷ [])
swap2 a b in-here                = in-there in-here
swap2 a b (in-there in-here)     = in-here
swap2 a b (in-there (in-there ()))

onwardT-sub : ∀ m t → SubT t (onwardT m t)
onwardT-sub m (TFall n)      = if-elim (λ t′ → SubT (TFall n) t′) (m /= HM.Just n) (λ _ x j → j) (λ _ x j → j)
onwardT-sub m (TIf c t n)    =
  if-elim (λ t′ → SubT (TIf c t n) t′) (m /= HM.Just n && m == HM.Just t) (λ _ x j → swap2 t n j) (λ _ x j → j)
onwardT-sub m (TGoto g)      x j = j
onwardT-sub m (TSwitch e ts) x j = j
onwardT-sub m (TRet xs)      x j = j
onwardT-sub m TEnd           x j = j

on-there : ∀ {bs : List Block} {b′ c : Block} → Σ Block (λ b → In b bs × SubT (bTerm b) (bTerm b′)) → Σ Block (λ b → In b (c ∷ bs) × SubT (bTerm b) (bTerm b′))
on-there (b , i , s) = b , in-there i , s

onward-in : ∀ bs b′ → In b′ (onward bs) → Σ Block (λ b → In b bs × SubT (bTerm b) (bTerm b′))
onward-in (b ∷ [])     .(withTerm (onwardT HM.Nothing) b) in-here = b , in-here , onwardT-sub HM.Nothing (bTerm b)
onward-in (b ∷ [])     b′ (in-there ())
onward-in (b ∷ c ∷ bs) .(withTerm (onwardT (HM.Just (bStart c))) b) in-here = b , in-here , onwardT-sub (HM.Just (bStart c)) (bTerm b)
onward-in (b ∷ c ∷ bs) b′ (in-there i) = on-there {c ∷ bs} {b′} {b} (onward-in (c ∷ bs) b′ i)

on-at : ∀ bs x b′ → In x (succsOf (bTerm b′)) → Σ Block (λ b → In b bs × SubT (bTerm b) (bTerm b′)) → TargetIn bs x
on-at bs x b′ j (b , i , s) = b , i , s x j

onward-tgt : ∀ entry bs → TargetsIn entry bs (onward bs)
onward-tgt entry bs x (b′ , i , j) = inj₂ (on-at bs x b′ j (onward-in bs b′ i))

thread-tgt : ∀ entry bs → TargetsIn entry bs (threadJumps entry bs)
thread-tgt entry bs =
  tgt-trans (tgt-trans (map-term entry bs (mapTargets (followAll bs)) bs (follow-term entry bs))
                       (prune-tgt entry (map (withTerm (mapTargets (followAll bs))) bs)))
            (onward-tgt entry (pruneUnreachable entry (map (withTerm (mapTargets (followAll bs))) bs)))

-- ---------------------------------------------------------------------------
-- Short-circuit conditions

Or2 : Integer → Term → Term → Set
Or2 t1 tb t′ = ∀ x → In x (succsOf t′) → (x ≡ t1) ⊎ In x (succsOf tb)

c-one : ∀ c t1 n2 t′ (c2 : Expr) (t2 : Integer) → HM.Just (TIf c t1 n2) ≡ HM.Just t′ → Or2 t1 (TIf c2 t2 n2) t′
c-one c t1 n2 .(TIf c t1 n2) c2 t2 refl x in-here                = inj₁ refl
c-one c t1 n2 .(TIf c t1 n2) c2 t2 refl x (in-there in-here)     = inj₂ (in-there in-here)
c-one c t1 n2 .(TIf c t1 n2) c2 t2 refl x (in-there (in-there ()))

c-two : ∀ c t1 t2 n2 t′ (c2 : Expr) → HM.Just (TIf c t2 n2) ≡ HM.Just t′ → Or2 t1 (TIf c2 t2 n2) t′
c-two c t1 t2 n2 .(TIf c t2 n2) c2 refl x in-here                = inj₂ in-here
c-two c t1 t2 n2 .(TIf c t2 n2) c2 refl x (in-there in-here)     = inj₂ (in-there in-here)
c-two c t1 t2 n2 .(TIf c t2 n2) c2 refl x (in-there (in-there ()))

combine-sub : ∀ c1 t1 c2 t2 n2 t′ → combine c1 t1 c2 t2 n2 ≡ HM.Just t′ → Or2 t1 (TIf c2 t2 n2) t′
combine-sub c1 t1 c2 t2 n2 t′ =
  if-elim (λ m → m ≡ HM.Just t′ → Or2 t1 (TIf c2 t2 n2) t′) (t2 == t1)
    (λ _ → c-one _ t1 n2 t′ c2 t2)
    (λ _ → if-elim (λ m → m ≡ HM.Just t′ → Or2 t1 (TIf c2 t2 n2) t′) (n2 == t1) (λ _ → c-two _ t1 t2 n2 t′ c2) (λ _ ()))

mergeB-sub : ∀ entry preds a c1 t1 b tb t′ → mergeB entry preds a c1 t1 b tb ≡ HM.Just t′ → Or2 t1 tb t′
mergeB-sub entry preds a c1 t1 b (TIf c2 t2 n2) t′ =
  if-elim (λ m → m ≡ HM.Just t′ → Or2 t1 (TIf c2 t2 n2) t′)
    (null (bStmts b) && bStart b /= entry && lookupM (bStart b) preds == HM.Just (bStart a ∷ []))
    (λ _ → combine-sub c1 t1 c2 t2 n2 t′) (λ _ ())
mergeB-sub entry preds a c1 t1 b (TRet _)      t′ ()
mergeB-sub entry preds a c1 t1 b (TFall _)     t′ ()
mergeB-sub entry preds a c1 t1 b (TGoto _)     t′ ()
mergeB-sub entry preds a c1 t1 b (TSwitch _ _) t′ ()
mergeB-sub entry preds a c1 t1 b TEnd          t′ ()

t1-or : ∀ {x t1 : Integer} {c1 : Expr} {n1 : Integer} {tb : Term} → (x ≡ t1) ⊎ In x (succsOf tb) → In x (succsOf (TIf c1 t1 n1)) ⊎ In x (succsOf tb)
t1-or (inj₁ refl) = inj₁ in-here
t1-or (inj₂ i)    = inj₂ i

mergeA-sub : ∀ entry preds a b ta t′ → mergeA entry preds a b ta ≡ HM.Just t′
           → ∀ x → In x (succsOf t′) → In x (succsOf ta) ⊎ In x (succsOf (bTerm b))
mergeA-sub entry preds a b (TIf c1 t1 n1) t′ =
  if-elim (λ m → m ≡ HM.Just t′ → ∀ x → In x (succsOf t′) → In x (succsOf (TIf c1 t1 n1)) ⊎ In x (succsOf (bTerm b)))
    (n1 == bStart b && t1 /= n1)
    (λ _ e x j → t1-or {x = x} {t1 = t1} {c1 = c1} {n1 = n1} {tb = bTerm b} (mergeB-sub entry preds a c1 t1 b (bTerm b) t′ e x j)) (λ _ ())
mergeA-sub entry preds a b (TRet _)      t′ ()
mergeA-sub entry preds a b (TFall _)     t′ ()
mergeA-sub entry preds a b (TGoto _)     t′ ()
mergeA-sub entry preds a b (TSwitch _ _) t′ ()
mergeA-sub entry preds a b TEnd          t′ ()

ab-or : ∀ {bs₀ : List Block} {a b : Block} {x} → In a bs₀ → In b bs₀ → In x (succsOf (bTerm a)) ⊎ In x (succsOf (bTerm b)) → TargetIn bs₀ x
ab-or {a = a} ia ib (inj₁ j) = a , ia , j
ab-or {b = b} ia ib (inj₂ j) = b , ib , j

mutual
  mergeAt-ok : ∀ entry preds bs₀ a bs → In a bs₀ → (∀ c → In c bs → In c bs₀) → ∀ out
             → mergeAt entry preds a bs ≡ HM.Just out → ∀ x → TargetIn out x → TargetIn bs₀ x
  mergeAt-ok entry preds bs₀ a []       ia s out ()
  mergeAt-ok entry preds bs₀ a (b ∷ bs) ia s out e =
    mergeHere-ok entry preds bs₀ a b bs ia (s b in-here) (λ c i → s c (in-there i)) (mergeA entry preds a b (bTerm a)) refl out e

  mergeHere-ok : ∀ entry preds bs₀ a b bs → In a bs₀ → In b bs₀ → (∀ c → In c bs → In c bs₀) → ∀ m → mergeA entry preds a b (bTerm a) ≡ m
               → ∀ out → mergeHere entry preds a b bs m ≡ HM.Just out → ∀ x → TargetIn out x → TargetIn bs₀ x
  mergeHere-ok entry preds bs₀ a b bs ia ib s (HM.Just t) em .(MkBlock (bStart a) (bStmts a) t ∷ bs) refl x (b′ , in-here , j) =
    ab-or ia ib (mergeA-sub entry preds a b (bTerm a) t em x j)
  mergeHere-ok entry preds bs₀ a b bs ia ib s (HM.Just t) em .(MkBlock (bStart a) (bStmts a) t ∷ bs) refl x (b′ , in-there i , j) =
    b′ , s b′ i , j
  mergeHere-ok entry preds bs₀ a b bs ia ib s HM.Nothing em out e =
    mergeNo-ok entry preds bs₀ a b bs ia ib s (mergeAt entry preds b bs) refl out e

  mergeNo-ok : ∀ entry preds bs₀ a b bs → In a bs₀ → In b bs₀ → (∀ c → In c bs → In c bs₀) → ∀ m → mergeAt entry preds b bs ≡ m
             → ∀ out → fmap (a ∷_) m ≡ HM.Just out → ∀ x → TargetIn out x → TargetIn bs₀ x
  mergeNo-ok entry preds bs₀ a b bs ia ib s (HM.Just out′) em .(a ∷ out′) refl x (b′ , in-here , j) = a , ia , j
  mergeNo-ok entry preds bs₀ a b bs ia ib s (HM.Just out′) em .(a ∷ out′) refl x (b′ , in-there i , j) =
    mergeAt-ok entry preds bs₀ b bs ib s out′ em x (b′ , i , j)

mergeIn-ok : ∀ entry preds bs out → mergeIn entry preds bs ≡ HM.Just out → ∀ x → TargetIn out x → TargetIn bs x
mergeIn-ok entry preds []       out ()
mergeIn-ok entry preds (a ∷ bs) out e = mergeAt-ok entry preds (a ∷ bs) a bs in-here (λ c i → in-there i) out e

mutual
  foldGo-tgt : ∀ fu entry bs → TargetsIn entry bs (foldGo fu entry bs)
  foldGo-tgt Done     entry bs = tgt-refl entry bs
  foldGo-tgt (More f) entry bs = foldNext-tgt f entry bs (mergeIn entry (predMap bs) bs) refl

  foldNext-tgt : ∀ f entry bs m → mergeIn entry (predMap bs) bs ≡ m → TargetsIn entry bs (foldNext f entry bs m)
  foldNext-tgt f entry bs HM.Nothing     e = tgt-refl entry bs
  foldNext-tgt f entry bs (HM.Just bs2) e =
    tgt-trans (λ x t → inj₂ (mergeIn-ok entry (predMap bs) bs bs2 e x t)) (foldGo-tgt f entry bs2)

join-tgt : ∀ entry bs → TargetsIn entry bs (joinConds entry bs)
join-tgt entry bs = foldGo-tgt (More (fuelL bs Done)) entry bs

-- A branch that is a value goes where its first side did.
site-first : ∀ entry bm preds a t g e → siteT entry bm preds a t ≡ HM.Just (HT._,_ g e) → In g (succsOf t)
site-first entry bm preds a t g e h = subst (λ q → In g (succsOf q)) (sym (IsSite.s-t (site-inv entry bm preds a t h))) in-here

value-at : ∀ entry bs b → In b bs → (s : HM.Maybe (HT._×_ Integer Expr)) → siteT entry (byAddr bs) (predMap bs) (bStart b) (bTerm b) ≡ s
         → ∀ x → In x (succsOf (endV (bTerm b) s)) → TargetIn bs x
value-at entry bs b i HM.Nothing              e x j       = b , i , j
value-at entry bs b i (HM.Just (HT._,_ g x₁)) e .g in-here = b , i , site-first entry (byAddr bs) (predMap bs) (bStart b) (bTerm b) g x₁ e
value-at entry bs b i (HM.Just (HT._,_ g x₁)) e x (in-there ())

values-tgt : ∀ entry bs → TargetsIn entry bs (values entry bs)
values-tgt entry bs x (b′ , i , j) = inj₂ (go (in-map-inv (valueB entry (byAddr bs) (predMap bs)) b′ bs i) j)
  where
    go : Σ Block (λ b → In b bs × (b′ ≡ valueB entry (byAddr bs) (predMap bs) b)) → In x (succsOf (bTerm b′)) → TargetIn bs x
    go (b , ib , refl) j = value-at entry bs b ib (siteT entry (byAddr bs) (predMap bs) (bStart b) (bTerm b)) refl x j

conds-tgt : ∀ entry bs → TargetsIn entry bs (foldConds entry bs)
conds-tgt entry bs =
  subst (TargetsIn entry bs) (sym (valued-eq entry (joinConds entry bs))) (tgt-trans (tgt-trans (join-tgt entry bs) (values-tgt entry (joinConds entry bs))) (prune-tgt entry (values entry (joinConds entry bs))))
