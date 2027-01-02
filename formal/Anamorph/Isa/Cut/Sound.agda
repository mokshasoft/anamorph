-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads modules agda2hs compiles; formal/check.sh refuses
-- what --safe would.)
--
-- The blocks Anamorph.Isa.Cut makes are chains of their pieces, and each
-- head with a piece has its block: so a machine whose every instruction is
-- lifted right runs as the function's blocks do (`cut-ok`).
open import Anamorph.Flow.Live using (LiveCfg; byAddr)
open import Anamorph.Flow.Sem hiding (cut)

module Anamorph.Isa.Cut.Sound (cfg : LiveCfg) {cp : _} (F : Floats cp) (RF : RegFile cfg) (Wd : World) where

open import Haskell.Prim using (Bool; True; False; if_then_else_; id; flip)
import Haskell.Prelude as H
open H using (_==_; not; _&&_; foldl)
open import Haskell.Data.Maybe using (isJust; isNothing)
open import Haskell.Law.Eq.Def using (equality; eqReflexivity)
open import Haskell.Law.Eq.Instances using (iLawfulEqInteger)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base using (ℤ; +_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import Anamorph.Flow.Sem.Graph
open import Anamorph.IR.Cases using (case-in)
open import Anamorph.IR.Stmt
open import Anamorph.Isa.Block cfg F RF Wd
open import Anamorph.Isa.Cut
open import Anamorph.Prim.Names using (AddrMap; lookupM; memberM; fromListM)
open import Anamorph.Prim.Names.Maps using (In; in-here; in-there; lookup-in)

open Run cfg F RF Wd
open Graph cfg F RF Wd

-- ---------------------------------------------------------------------------
-- Lists and maps

private
  T≢F : ∀ {b} → b ≡ True → b ≡ False → ⊥
  T≢F refl ()

  &&-T : ∀ {a b} → (a && b) ≡ True → (a ≡ True) × (b ≡ True)
  &&-T {True} h = refl , h

  app : ∀ {A : Set} (a b : List A) → a ++ b ≡ a H.++ b
  app []      b = refl
  app (s ∷ a) b = cong (s ∷_) (app a b)

  in-l : ∀ {A : Set} {x : A} xs {ys} → In x xs → In x (xs H.++ ys)
  in-l (x ∷ xs) in-here      = in-here
  in-l (x ∷ xs) (in-there i) = in-there (in-l xs i)

  in-r : ∀ {A : Set} {x : A} xs {ys} → In x ys → In x (xs H.++ ys)
  in-r []       i = i
  in-r (x ∷ xs) i = in-there (in-r xs i)

  in-split : ∀ {A : Set} {x : A} xs {ys} → In x (xs H.++ ys) → In x xs ⊎ In x ys
  in-split []       i            = inj₂ i
  in-split (x ∷ xs) in-here      = inj₁ in-here
  in-split (x ∷ xs) (in-there i) = on (in-split xs i)
    where on : ∀ {y ys} → In y xs ⊎ In y ys → In y (x ∷ xs) ⊎ In y ys
          on (inj₁ j) = inj₁ (in-there j)
          on (inj₂ j) = inj₂ j

  in-map : ∀ {A B : Set} (f : A → B) {x} xs → In x xs → In (f x) (H.map f xs)
  in-map f (x ∷ xs) in-here      = in-here
  in-map f (x ∷ xs) (in-there i) = in-there (in-map f xs i)

  in-unmap : ∀ {A B : Set} (f : A → B) {y} xs → In y (H.map f xs) → ∃ λ x → In x xs × y ≡ f x
  in-unmap f (x ∷ xs) in-here      = x , in-here , refl
  in-unmap f (x ∷ xs) (in-there i) = on (in-unmap f xs i)
    where on : ∀ {y} → (∃ λ z → In z xs × y ≡ f z) → ∃ λ z → In z (x ∷ xs) × y ≡ f z
          on (z , j , e) = z , in-there j , e

  in-filter : ∀ (p : ℤ → Bool) {a} ys → In a (H.filter p ys) → In a ys × p a ≡ True
  in-filter p (y ∷ ys) i = by (p y) refl i
    where
    by : ∀ b {a} → p y ≡ b → In a (if b then y ∷ H.filter p ys else H.filter p ys) → In a (y ∷ ys) × p a ≡ True
    by True  e in-here      = in-here , e
    by True  e (in-there j) = in-there (proj₁ (in-filter p ys j)) , proj₂ (in-filter p ys j)
    by False e j            = in-there (proj₁ (in-filter p ys j)) , proj₂ (in-filter p ys j)

  in-once : ∀ {a} xs → In a (targetsOnce xs) → In a xs
  in-once (x ∷ xs) in-here      = in-here
  in-once (x ∷ xs) (in-there i) = in-there (in-once xs (proj₁ (in-filter (λ y → not (y == x)) (targetsOnce xs) i)))

  -- a reversed list has what the list has
  rev-acc : ∀ {A : Set} {x : A} (acc ys : List A) → In x acc → In x (foldl (flip _∷_) acc ys)
  rev-acc acc []       i = i
  rev-acc acc (y ∷ ys) i = rev-acc (y ∷ acc) ys (in-there i)

  in-to-rev : ∀ {A : Set} {x : A} (acc ys : List A) → In x ys → In x (foldl (flip _∷_) acc ys)
  in-to-rev acc (y ∷ ys) in-here      = rev-acc (y ∷ acc) ys in-here
  in-to-rev acc (y ∷ ys) (in-there i) = in-to-rev (y ∷ acc) ys i

  -- a key that is there is found
  found : ∀ {A : Set} {a : ℤ} {v : A} (m : AddrMap A) → In (a HT., v) m → ∃ λ w → lookupM a m ≡ HM.Just w
  found {a = a} ((j HT., w) ∷ m) i = by (a == j) refl i
    where
    by : ∀ b {v} → (a == j) ≡ b → In (a HT., v) ((j HT., w) ∷ m) → ∃ λ u → (if b then HM.Just w else lookupM a m) ≡ HM.Just u
    by True  e _            = w , refl
    by False e in-here      = ⊥-elim (T≢F (eqReflexivity a) e)
    by False e (in-there k) = found m k

  -- and what is found has the key
  key-of : ∀ {A : Set} (k : A → ℤ) a (m : AddrMap A) {x} → (∀ {j v} → In (j HT., v) m → j ≡ k v) → lookupM a m ≡ HM.Just x → a ≡ k x
  key-of k a ((j HT., v) ∷ m) h e = by (a == j) refl e
    where
    by : ∀ b {x} → (a == j) ≡ b → (if b then HM.Just v else lookupM a m) ≡ HM.Just x → a ≡ k x
    by True  q refl = trans (equality a j q) (h in-here)
    by False q f    = key-of k a m (λ i → h (in-there i)) f

  found-start : ∀ bs {b} → In b bs → ∃ λ c → lookupM (bStart b) (byAddr bs) ≡ HM.Just c
  found-start bs i = found (byAddr bs) (in-to-rev [] _ (in-map (λ c → bStart c HT., c) bs i))

  start-of : ∀ bs a {b} → lookupM a (byAddr bs) ≡ HM.Just b → a ≡ bStart b
  start-of bs a = key-of bStart a (byAddr bs) keys
    where
    open import Anamorph.Prim.Names.Maps using (in-rev)
    pairs = H.map (λ c → bStart c HT., c) bs
    of : ∀ {j v} → (∃ λ c → In c bs × (j HT., v) ≡ (bStart c HT., c)) → j ≡ bStart v
    of (c , _ , refl) = refl
    un : ∀ {j v} → In (j HT., v) [] ⊎ In (j HT., v) pairs → j ≡ bStart v
    un (inj₂ i) = of (in-unmap (λ c → bStart c HT., c) bs i)
    keys : ∀ {j v} → In (j HT., v) (byAddr bs) → j ≡ bStart v
    keys i = un (in-rev _ [] pairs i)

  member-in : ∀ {a} as → In a as → memberM a (setOf as) ≡ True
  member-in {a} as i = by (found (setOf as) (in-to-rev [] _ (in-map (λ x → x HT., x) as i)))
    where by : (∃ λ w → lookupM a (setOf as) ≡ HM.Just w) → memberM a (setOf as) ≡ True
          by (w , e) = cong isJust e

  isT : ∀ {b} → (b ≡ False → ⊥) → b ≡ True
  isT {True}  _ = refl
  isT {False} h = ⊥-elim (h refl)

  not-T : ∀ {b} → not b ≡ True → b ≡ False
  not-T {False} _ = refl

-- ---------------------------------------------------------------------------
-- The blocks

-- where an end goes is among its targets
go-in : ∀ {σ t a} → Go σ t (goTo a) → In a (succsOf t)
go-in (GraphCore.gFall)                     = in-here
go-in (GraphCore.gGoto)                     = in-here
go-in (GraphCore.gIfT _)                    = in-here
go-in (GraphCore.gIfF _)                    = in-there in-here
go-in (GraphCore.gSw {cs = cs} {v = v} {a = a} _ h) = case-in cs (+ v) a h

module _ {S : Set} (M : Machine S) (A : St → S → Set) where

  -- | A piece lifted right.
  data Right (a n : ℤ) (ss : List Stmt) : HM.Maybe Term → Set where
    on  : Falls M A a ss n → Right a n ss HM.Nothing
    off : ∀ {t} → Ends M A a ss t → Right a n ss (HM.Just t)

  RightP : Piece → Set
  RightP p = Right (pcAt p) (pcNext p) (pcStmts p) (pcEnd p)

  private
    fall : ∀ {a ss n} → Falls M A a ss n → Ends M A a ss (TFall n)
    fall {a} {ss} {n} f = record { runs = λ ag go₁ → by (Falls.runs f ag go₁) ; cuts = Falls.cuts f }
      where
      by : ∀ {σ e o s′} → (o ≡ to n) × (∃ λ τ → Exec σ ss τ e × A τ s′) → ∃ λ τ → ∃ λ nx → Exec σ ss τ e × Go τ (TFall n) nx × Meets M A nx o × A τ s′
      by (refl , τ , x , ag) = τ , goTo n , x , gFall , mTo , ag

    ends : ∀ {a n ss} m → Right a n ss m → Ends M A a ss (endOr n m)
    ends HM.Nothing  (on f)  = fall f
    ends (HM.Just t) (off e) = e

  module _ (m : AddrMap ℤ) (is-head : ∀ {a} → memberM a m ≡ True → Head M a) (head-is : ∀ {a} → Head M a → memberM a m ≡ True) where

    ChainB : Block → Set
    ChainB b = Chain M A (bStart b) (bStmts b) (bTerm b)

    -- the first block starts where the first piece does
    first : ∀ p bs → ∃ λ c → ∃ λ cs → glue m p bs ≡ c ∷ cs × bStart c ≡ pcAt p
    first p []       = own p , [] , refl , refl
    first p (b ∷ bs) = by (joins m p (bStart b))
      where by : ∀ j → ∃ λ c → ∃ λ cs → (if j then MkBlock (pcAt p) (pcStmts p H.++ bStmts b) (bTerm b) ∷ bs else own p ∷ b ∷ bs) ≡ c ∷ cs × bStart c ≡ pcAt p
            by True  = _ , _ , refl , refl
            by False = _ , _ , refl , refl

    private
      -- a piece as a block of its own, if where it goes is a head
      alone : ∀ p → RightP p → (∀ {a} → In a (succsOf (endOr (pcNext p) (pcEnd p))) → memberM a m ≡ True) → ChainB (own p)
      alone p r h = last (ends (pcEnd p) r) (λ g → is-head (h (go-in g)))

      next-of : ∀ p → RightP p → isNothing (pcEnd p) ≡ True → Falls M A (pcAt p) (pcStmts p) (pcNext p)
      next-of p r e = by (pcEnd p) r e
        where by : ∀ x → Right (pcAt p) (pcNext p) (pcStmts p) x → isNothing x ≡ True → Falls M A (pcAt p) (pcStmts p) (pcNext p)
              by HM.Nothing  (on f) _ = f
              by (HM.Just t) _      ()

      -- where a piece goes is a head, unless it runs into the next
      outs : ∀ p ps → (∀ {a} → In a (goesTo (pcNext p) (pcEnd p) (follows (pcNext p) ps)) → memberM a m ≡ True)
           → (pcEnd p ≡ HM.Nothing → follows (pcNext p) ps ≡ True → memberM (pcNext p) m ≡ True)
           → ∀ {a} → In a (succsOf (endOr (pcNext p) (pcEnd p))) → memberM a m ≡ True
      outs p ps h k = by (pcEnd p) (follows (pcNext p) ps) refl refl h
        where
        by : ∀ x f → pcEnd p ≡ x → follows (pcNext p) ps ≡ f → (∀ {a} → In a (goesTo (pcNext p) x f) → memberM a m ≡ True)
           → ∀ {a} → In a (succsOf (endOr (pcNext p) x)) → memberM a m ≡ True
        by (HM.Just t) f     e q h i       = h i
        by HM.Nothing  False e q h i       = h i
        by HM.Nothing  True  e q h in-here = k e q

    Chains : List Block → Set
    Chains bs = ∀ {b} → In b bs → ChainB b

    chains : ∀ ps → (∀ {p} → In p ps → RightP p) → (∀ {a} → In a (headsOf ps) → memberM a m ≡ True) → Chains (cutAt m ps)
    chains []       r h ()
    chains (p ∷ ps) r h = by ps refl (cutAt m ps) refl (chains ps (λ i → r (in-there i)) (λ i → h (in-r go i)))
      where
      go = goesTo (pcNext p) (pcEnd p) (follows (pcNext p) ps)
      by : ∀ qs → ps ≡ qs → ∀ bs → cutAt m ps ≡ bs → Chains bs → Chains (glue m p bs)
      by [] refl .[] refl _ in-here = alone p (r in-here) (outs p [] (λ i → h (in-l go i)) (λ _ ()))
      by [] refl .[] refl _ (in-there ())
      by (q ∷ qs) refl [] e _ = ⊥-elim (empty (first q (cutAt m qs)))
        where empty : (∃ λ c → ∃ λ cs → glue m q (cutAt m qs) ≡ c ∷ cs × bStart c ≡ pcAt q) → ⊥
              empty (c , cs , e′ , _) = bad (trans (sym e) e′)
                where bad : ∀ {c : Block} {cs} → [] ≡ c ∷ cs → ⊥
                      bad ()
      by (q ∷ qs) refl (b ∷ bs) e tails = at (joins m p (bStart b)) refl
        where
        starts : bStart b ≡ pcAt q
        starts = of (first q (cutAt m qs))
          where of : (∃ λ c → ∃ λ cs → glue m q (cutAt m qs) ≡ c ∷ cs × bStart c ≡ pcAt q) → bStart b ≡ pcAt q
                of (c , cs , e′ , s) = trans (cong bStart (hd (trans (sym e) e′))) s
                  where hd : ∀ {x y : Block} {xs ys} → x ∷ xs ≡ y ∷ ys → x ≡ y
                        hd refl = refl
        at : ∀ j → joins m p (bStart b) ≡ j → Chains (if j then MkBlock (pcAt p) (pcStmts p H.++ bStmts b) (bTerm b) ∷ bs else own p ∷ b ∷ bs)
        at True  j (in-there i) = tails (in-there i)
        at True  j in-here      = subst (λ ss → Chain M A (pcAt p) ss (bTerm b)) (app (pcStmts p) (bStmts b))
          (next (subst (Falls M A (pcAt p) (pcStmts p)) here-at (next-of p (r in-here) (proj₁ both)))
            (λ hd → T≢F (head-is hd) (not-T (proj₂ rest))) (tails in-here))
          where
          both = &&-T {isNothing (pcEnd p)} j
          rest = &&-T {pcNext p == bStart b} (proj₂ both)
          here-at : pcNext p ≡ bStart b
          here-at = equality (pcNext p) (bStart b) (proj₁ rest)
        at False j (in-there i) = tails i
        at False j in-here      = alone p (r in-here) (outs p (q ∷ qs) (λ i → h (in-l go i)) (λ e₁ f → isT (λ nm → T≢F (would e₁ f nm) j)))
          where
          would : pcEnd p ≡ HM.Nothing → (pcNext p == pcAt q) ≡ True → memberM (pcNext p) m ≡ False → joins m p (bStart b) ≡ True
          would e₁ f nm = trans (cong (λ x → isNothing x && (pcNext p == bStart b && not (memberM (bStart b) m))) e₁)
            (trans (cong (λ x → (pcNext p == x) && not (memberM x m)) (trans starts (sym (equality (pcNext p) (pcAt q) f))))
              (trans (cong (λ x → x && not (memberM (pcNext p) m)) (eqReflexivity (pcNext p))) (cong not nm)))

    -- a piece at a head has a block
    has-block : ∀ ps {p} → In p ps → memberM (pcAt p) m ≡ True → ∃ λ b → In b (cutAt m ps) × bStart b ≡ pcAt p
    has-block (p ∷ ps) in-here      h = of (first p (cutAt m ps))
      where of : (∃ λ c → ∃ λ cs → glue m p (cutAt m ps) ≡ c ∷ cs × bStart c ≡ pcAt p) → ∃ λ b → In b (glue m p (cutAt m ps)) × bStart b ≡ pcAt p
            of (c , cs , e , s) = c , subst (In c) (sym e) in-here , s
    has-block (p ∷ ps) {p = q} (in-there i) h = keep (cutAt m ps) (has-block ps i h)
      where
      keep : ∀ bs → (∃ λ b → In b bs × bStart b ≡ pcAt q) → ∃ λ b → In b (glue m p bs) × bStart b ≡ pcAt q
      keep (c ∷ bs) (b , j , s) = at (joins m p (bStart c)) refl j
        where
        at : ∀ x → joins m p (bStart c) ≡ x → In b (c ∷ bs)
           → ∃ λ b → In b (if x then MkBlock (pcAt p) (pcStmts p H.++ bStmts c) (bTerm c) ∷ bs else own p ∷ c ∷ bs) × bStart b ≡ pcAt q
        at False _ j            = b , in-there j , s
        at True  _ (in-there j) = b , in-there j , s
        at True  x in-here      = ⊥-elim (T≢F (trans (cong (λ z → memberM z m) s) h)
          (not-T (proj₂ (&&-T {pcNext p == bStart b} (proj₂ (&&-T {isNothing (pcEnd p)} x))))))

  -- -------------------------------------------------------------------------
  -- The function

  module _ (hole : ℤ → List Stmt) (entry : ℤ) (ps : List Piece)
    (is-head : ∀ {a} → memberM a (setOf (entry ∷ headsOf ps)) ≡ True → Head M a)
    (head-is : ∀ {a} → Head M a → memberM a (setOf (entry ∷ headsOf ps)) ≡ True)
    (right   : ∀ {p} → In p ps → RightP p)
    (stepped : ∀ {a s e o s′} → step M a s e o s′ → ∃ λ p → In p ps × pcAt p ≡ a)
    (halted  : ∀ {a s e} → halt M a s e → ∃ λ p → In p ps × pcAt p ≡ a) where

    private
      hs = entry ∷ headsOf ps
      m  = setOf hs
      bs = cutAt m ps
      all = cut hole entry ps

    -- | Each head has its block, or the machine has no step there.
    blocks-at : ∀ a → Head M a → At M A all a
    blocks-at a h = by (lookupM a (byAddr all)) refl
      where
      empty : ((∃ λ p → In p ps × pcAt p ≡ a) → ⊥) → At M A all a
      empty no = none (λ x → no (stepped x)) (λ x → no (halted x))

      block-of : (∃ λ p → In p ps × pcAt p ≡ a) → ∃ λ b → In b bs × bStart b ≡ a
      block-of (p , i , refl) = has-block m is-head head-is ps i (head-is h)

      by : ∀ x → lookupM a (byAddr all) ≡ x → At M A all a
      by HM.Nothing  e = empty (λ q → no (block-of q))
        where
        no : (∃ λ b → In b bs × bStart b ≡ a) → ⊥
        no (b , i , refl) = jn (found-start all (in-l bs i))
          where jn : (∃ λ c → lookupM (bStart b) (byAddr all) ≡ HM.Just c) → ⊥
                jn (c , f) = bad (trans (sym e) f)
                  where bad : ∀ {c : Block} → HM.Nothing ≡ HM.Just c → ⊥
                        bad ()
      by (HM.Just b) e = at (in-split bs (lookup-in bStart a all b e))
        where
        start : a ≡ bStart b
        start = start-of all a e
        at : In b bs ⊎ In b (holesAt hole hs bs) → At M A all a
        at (inj₁ i) = block b e (subst (λ z → Chain M A z (bStmts b) (bTerm b)) (sym start) (chains m is-head head-is ps right (λ j → member-in hs (in-there j)) i))
        at (inj₂ i) = empty (λ q → no (block-of q))
          where
          un = in-unmap (λ x → MkBlock x (hole x) TEnd) (targetsOnce (H.filter (λ x → not (memberM x (setOf (H.map bStart bs)))) hs)) i
          free : memberM a (setOf (H.map bStart bs)) ≡ False
          free = not-T (subst (λ z → not (memberM z (setOf (H.map bStart bs))) ≡ True) (sym (trans start (cong bStart (proj₂ (proj₂ un)))))
                         (proj₂ (in-filter (λ x → not (memberM x (setOf (H.map bStart bs)))) hs (in-once _ (proj₁ (proj₂ un))))))
          no : (∃ λ c → In c bs × bStart c ≡ a) → ⊥
          no (c , j , refl) = T≢F (member-in (H.map bStart bs) (in-map bStart bs j)) free

    -- | A machine's run from the entry is a run of the function's blocks.
    cut-ok : ∀ {σ s e end} → A σ s → MRuns M entry s e end → Like M A all entry σ e end
    cut-ok = machine-ok M A all blocks-at (is-head (member-in hs in-here))
