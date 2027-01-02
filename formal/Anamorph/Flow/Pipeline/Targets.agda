-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The pipeline's steps on the data name no target their input did not
-- (Sem.Tails's TargetsIn): each keeps every block's end but its
-- expressions, or a jump table's cases fewer.
module Anamorph.Flow.Pipeline.Targets where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (subst; sym; trans; cong)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT
import Haskell.Prelude as HP

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Fuel using (Done; Fuel; More)
open import Anamorph.IR.Simplify.Typing using (if-elim)
open import Anamorph.IR.Cases using (uniq-in)
open import Anamorph.Flow.Bits.Live using (liveBits; trimBits; validBits) renaming (trimBlock to trimBits1)
open import Anamorph.Flow.Live using (anyLive; dse; dseFrom; dseWith; liveness; validLive; startsOf)
open import Anamorph.Flow.Target using (byAddr; LiveCfg)
open import Anamorph.Flow.Bound using (boundStep; trimBlock; trimTerm; trimCases; trimArms; keepArm)
open import Anamorph.Flow.Control using (pruneUnreachable)
open import Anamorph.Flow.Control.Targets
open import Anamorph.Flow.Fold
open import Anamorph.Flow.Prop using (mapTerm; mapStmtE)
open import Anamorph.Flow.Rets using (retsKept)
open import Anamorph.Flow.Control using (fuelL)
open import Anamorph.Flow.Sep using (SepCfg; separate; rewriteB; rewriteWith; viewsOf; insOf; body)
open import Anamorph.Flow.Webs using (checked; WebCfg; webs; websWith; renB; renT; tableOf)
open import Anamorph.Flow.Pipeline using (choose; kept; guardM; orKeep; preWith; Passes; psBound; psPrune; psWebs; psCases; pruneM; stepAt; casesLoop; casesNext; casesFrom; knownT; anyB; allB)
open import Anamorph.Flow.Pipeline.Cases using (guard-inv; prune-inv; Pruned; pruned)
open import Anamorph.Flow.Pipeline.Dse using (and-r)
open import Anamorph.Flow.Cases using (casesStep; casesOut; setTermAt; pureX; checkTree; treeOf)
open import Anamorph.Flow.Live.PartOf using (eqI-sound)
open import Anamorph.Prim using (eqI)
open import Anamorph.Flow.Sem.Tails using (TargetIn; TargetsIn; tgt-trans; tgt-refl)
open import Anamorph.Prim.Names using (AddrMap; lookupM)
open import Anamorph.Prim.Names.Member using (In; in-here; in-there)

-- ---------------------------------------------------------------------------
-- Each block mapped

mb-at : ∀ (k : Block → Block) b′ b x → b′ ≡ k b → In x (succsOf (bTerm b′)) → In x (succsOf (bTerm (k b)))
mb-at k .(k b) b x refl j = j

mb-or : ∀ entry bs (k : Block → Block) → (∀ b → SubT (bTerm b) (bTerm (k b))) → ∀ x b′ → In x (succsOf (bTerm b′))
      → Σ Block (λ b → In b bs × b′ ≡ k b) → (x ≡ entry) ⊎ TargetIn bs x
mb-or entry bs k s x b′ j (b , i , e) = inj₂ (b , i , s b x (mb-at k b′ b x e j))

map-blk : ∀ entry bs (k : Block → Block) → (∀ b → SubT (bTerm b) (bTerm (k b))) → TargetsIn entry bs (map k bs)
map-blk entry bs k s x (b′ , i , j) = mb-or entry bs k s x b′ j (in-map-inv k b′ bs i)

choose-tgt : ∀ entry c (pass : List Block → List Block) bs → TargetsIn entry bs (pass bs) → TargetsIn entry bs (choose c pass bs)
choose-tgt entry True  pass bs T = T
choose-tgt entry False pass bs T = tgt-refl entry bs

kept-tgt : ∀ entry ok (lf : LiveCfg) rets (pass : List Block → List Block) bs → TargetsIn entry bs (pass bs)
         → TargetsIn entry bs (kept ok lf rets pass bs)
kept-tgt entry ok lf rets pass bs T = choose-tgt entry (ok && retsKept lf rets bs) pass bs T

-- ---------------------------------------------------------------------------
-- dse

dse-tgt : ∀ entry (cfg : LiveCfg) bs → TargetsIn entry bs (dse cfg bs)
dse-tgt entry cfg bs =
  if-elim (λ l → TargetsIn entry bs l) (validLive cfg bs (liveness cfg bs))
    (λ _ → map-blk entry bs (dseWith cfg (liveness cfg bs)) (λ b x j → j)) (λ _ → tgt-refl entry bs)

-- ---------------------------------------------------------------------------
-- trimBits

trim-tgt : ∀ entry (cfg : LiveCfg) bs → TargetsIn entry bs (trimBits cfg bs)
trim-tgt entry cfg bs =
  if-elim (λ l → TargetsIn entry bs l) (validBits cfg bs (liveBits cfg bs))
    (λ _ → map-blk entry bs (trimBits1 cfg (liveBits cfg bs)) (λ b x j → j)) (λ _ → tgt-refl entry bs)

-- ---------------------------------------------------------------------------
-- bound

keep-sub : ∀ (fks : List Integer) t rest x → In x (map snd (keepArm fks t rest)) → (x ≡ t) ⊎ In x (map snd rest)
keep-sub []       t rest x i            = inj₂ i
keep-sub (k ∷ ks) t rest x in-here      = inj₁ refl
keep-sub (k ∷ ks) t rest x (in-there i) = inj₂ i

arms-or : ∀ {x t : Integer} {ks : List Integer} {arms : List (List Integer HT.× Integer)}
        → (x ≡ t) ⊎ In x (map snd arms) → In x (map snd ((ks HT., t) ∷ arms))
arms-or (inj₁ refl) = in-here
arms-or (inj₂ i)    = in-there i

mutual
  arms-sub : ∀ (dr : Integer → Bool) arms x → In x (map snd (trimArms dr arms)) → In x (map snd arms)
  arms-sub dr ((ks HT., t) ∷ arms) x i =
    arms-or {x = x} {t = t} {ks = ks} {arms = arms} (arms-map dr t arms x (keep-sub (filter (λ k → not (dr k)) ks) t (trimArms dr arms) x i))

  arms-map : ∀ (dr : Integer → Bool) t arms x → (x ≡ t) ⊎ In x (map snd (trimArms dr arms)) → (x ≡ t) ⊎ In x (map snd arms)
  arms-map dr t arms x (inj₁ e) = inj₁ e
  arms-map dr t arms x (inj₂ j) = inj₂ (arms-sub dr arms x j)

trim-or : ∀ (dr : Integer → Bool) arms x → In x (map snd (trimArms dr arms)) ⊎ In x [] → In x (caseTargets (MkCases arms HM.Nothing))
trim-or dr arms x (inj₁ i) = uniq-in x (map snd arms ++ []) (in-app-l x (map snd arms) [] (arms-sub dr arms x i))
trim-or dr arms x (inj₂ ())

trimCases-sub : ∀ (dr : Integer → Bool) cs x → In x (caseTargets (trimCases dr cs)) → In x (caseTargets cs)
trimCases-sub dr (MkCases arms HM.Nothing)  x j = trim-or dr arms x (in-app-inv x (map snd (trimArms dr arms)) [] (in-once x _ j))
trimCases-sub dr (MkCases arms (HM.Just d)) x j = j

trim-sub : ∀ cfg bs entry k s ss t → SubT t (trimTerm cfg bs entry k s ss t)
trim-sub cfg bs entry k s ss (TSwitch e cs) x j = trimCases-sub _ cs x j
trim-sub cfg bs entry k s ss (TRet rs)      x j = j
trim-sub cfg bs entry k s ss (TFall m)      x j = j
trim-sub cfg bs entry k s ss (TGoto m)      x j = j
trim-sub cfg bs entry k s ss (TIf c t n)    x j = j
trim-sub cfg bs entry k s ss TEnd           x j = j

bound-tgt : ∀ entry (cfg : LiveCfg) e kept bs → TargetsIn entry bs (boundStep cfg e kept bs)
bound-tgt entry cfg e kept bs =
  map-blk entry bs (trimBlock cfg bs e kept) (λ b → trim-sub cfg bs e _ (bStart b) (bStmts b) (bTerm b))

pre-tgt : ∀ (cfg : LiveCfg) entry kept bs → TargetsIn entry bs (pruneUnreachable entry (boundStep cfg entry kept bs))
pre-tgt cfg entry kept bs = tgt-trans (bound-tgt entry cfg entry kept bs) (prune-tgt entry (boundStep cfg entry kept bs))

-- ---------------------------------------------------------------------------
-- separate, and the ends' expressions

mapTerm-sub : ∀ f t → SubT t (mapTerm f t)
mapTerm-sub f (TRet xs)      x j = j
mapTerm-sub f (TIf c g n)    x j = j
mapTerm-sub f (TSwitch e ts) x j = j
mapTerm-sub f (TFall n)      x j = j
mapTerm-sub f (TGoto g)      x j = j
mapTerm-sub f TEnd           x j = j

sep-tgt : ∀ entry (sc : SepCfg) bs → TargetsIn entry bs (separate sc bs)
sep-tgt entry sc bs =
  if-elim (λ l → TargetsIn entry bs l) (null (viewsOf sc)) (λ _ → tgt-refl entry bs)
    (λ _ → map-blk entry bs (rewriteB sc (viewsOf sc) (insOf sc (viewsOf sc) bs)) (λ b → mapTerm-sub _ (bTerm b)))

-- ---------------------------------------------------------------------------
-- foldTemps: an end's expressions, a temporary folded into them

sub-trans : ∀ {t₁ t₂ t₃} → SubT t₁ t₂ → SubT t₂ t₃ → SubT t₁ t₃
sub-trans s₁ s₂ x j = s₁ x (s₂ x j)

just-snd : ∀ {p q : List Stmt HT.× Term} → HM.Just p ≡ HM.Just q → HT.snd p ≡ HT.snd q
just-snd refl = refl

after-sub : ∀ fc out r e between after t p → afterFold fc out r e between after t ≡ HM.Just p → SubT t (HT.snd p)
after-sub fc out r e between (u ∷ rest) t p =
  if-elim (λ m → m ≡ HM.Just p → SubT t (HT.snd p))
    (useOK fc r e u && deadAfter fc out (regName r) u rest t && fcInOrder fc e (map single (stmtExprs (mapStmtE (subF fc r e) u))))
    (λ _ h x j → subst (λ t′ → In x (succsOf t′)) (sym (just-snd h)) j) (λ _ ())
after-sub fc out r e between [] t p =
  if-elim (λ m → m ≡ HM.Just p → SubT t (HT.snd p))
    (termOK fc r t && not (anyLive out (ovs fc (regName r))) && fcInOrder fc e (map single (termExprs (mapTerm (subF fc r e) t))))
    (λ _ h x j → mapTerm-sub (subF fc r e) t x (subst (λ t′ → In x (succsOf t′)) (sym (just-snd h)) j)) (λ _ ())

try-sub : ∀ fc out r e rest t p → tryFold fc out r e rest t ≡ HM.Just p → SubT t (HT.snd p)
try-sub fc out r e rest t p =
  if-elim (λ m → m ≡ HM.Just p → SubT t (HT.snd p)) (all (okMid fc r e) (HT.fst (cutAt (readsR fc (regName r)) rest)))
    (λ _ → after-sub fc out r e (HT.fst (cutAt (readsR fc (regName r)) rest)) (HT.snd (cutAt (readsR fc (regName r)) rest)) t p) (λ _ ())

mutual
  goF-sub : ∀ fc out n ss t → SubT t (HT.snd (goF fc out n ss t))
  goF-sub fc out Done     ss       t x j = j
  goF-sub fc out (More n) []       t x j = j
  goF-sub fc out (More n) (s ∷ rest) t = goS-sub fc out n s rest t

  goS-sub : ∀ fc out n s rest t → SubT t (HT.snd (goS fc out n s rest t))
  goS-sub fc out n (Assign r e) rest t =
    if-elim (λ p → SubT t (HT.snd p)) (fcVirtual fc (regName r)) (λ _ → goF-sub fc out n rest t)
      (λ _ → goTry-sub fc out n (Assign r e) rest t (tryFold fc out r e rest t) (try-sub fc out r e rest t))
  goS-sub fc out n (Store a e)        rest t = goF-sub fc out n rest t
  goS-sub fc out n Ret                rest t = goF-sub fc out n rest t
  goS-sub fc out n (Call g c args was) rest t = goF-sub fc out n rest t
  goS-sub fc out n (Goto g)           rest t = goF-sub fc out n rest t
  goS-sub fc out n (IfGoto c g)       rest t = goF-sub fc out n rest t
  goS-sub fc out n (Switch e ts)      rest t = goF-sub fc out n rest t
  goS-sub fc out n (Intrinsic x)      rest t = goF-sub fc out n rest t
  goS-sub fc out n (Comment x)        rest t = goF-sub fc out n rest t
  goS-sub fc out n (Todo x rd)        rest t = goF-sub fc out n rest t

  goTry-sub : ∀ fc out n s rest t m → (∀ p → m ≡ HM.Just p → SubT t (HT.snd p)) → SubT t (HT.snd (goTry fc out n s rest t m))
  goTry-sub fc out n s rest t HM.Nothing             H = goF-sub fc out n rest t
  goTry-sub fc out n s rest t (HM.Just (ss HT., t2)) H = sub-trans {t} {t2} {HT.snd (goF fc out n ss t2)} (H (ss HT., t2) refl) (goF-sub fc out n ss t2)

foldOnce-tgt : ∀ entry fc bs → TargetsIn entry bs (foldOnce fc bs)
foldOnce-tgt entry fc bs =
  if-elim (λ l → TargetsIn entry bs l) (validLive (fcLive fc) bs (liveness (fcLive fc) bs))
    (λ _ → map-blk entry bs (foldBlock fc (byAddr bs) (startsOf (fcLive fc) (liveness (fcLive fc) bs) bs) (liveness (fcLive fc) bs))
             (λ b → goF-sub fc (outFor (fcLive fc) (byAddr bs) (startsOf (fcLive fc) (liveness (fcLive fc) bs) bs) (bTerm b))
                              (fuelL (bStmts (dseWith (fcLive fc) (liveness (fcLive fc) bs) b)) (More Done)) (bStmts (dseWith (fcLive fc) (liveness (fcLive fc) bs) b)) (bTerm b)))
    (λ _ → tgt-refl entry bs)

mutual
  ftIter-tgt : ∀ entry fc fu bs → TargetsIn entry bs (foldIter fc fu bs)
  ftIter-tgt entry fc Done     bs = tgt-refl entry bs
  ftIter-tgt entry fc (More n) bs = ftNext-tgt entry fc n bs (foldOnce fc bs) (foldOnce-tgt entry fc bs)

  ftNext-tgt : ∀ entry fc n bs next → TargetsIn entry bs next → TargetsIn entry bs (foldNext fc n bs next)
  ftNext-tgt entry fc n bs next T =
    if-elim (λ l → TargetsIn entry bs l) (countS next HP.< countS bs) (λ _ → tgt-trans T (ftIter-tgt entry fc n next)) (λ _ → T)

fold-tgt : ∀ entry fc bs → TargetsIn entry bs (foldTemps fc bs)
fold-tgt entry fc bs = ftIter-tgt entry fc (fuelL (concatMap bStmts bs) (More Done)) bs

-- ---------------------------------------------------------------------------
-- splitPointers

renT-sub : ∀ m t → SubT t (renT m t)
renT-sub m (TRet xs)      x j = j
renT-sub m (TFall n)      x j = j
renT-sub m (TGoto g)      x j = j
renT-sub m (TIf c g n)    x j = j
renT-sub m (TSwitch e ts) x j = j
renT-sub m TEnd           x j = j

webs-tgt : ∀ entry (wc : WebCfg) bs us → webs wc bs ≡ HM.Just us → TargetsIn entry bs us
webs-tgt entry wc bs us =
  if-elim (λ m → m ≡ HM.Just us → TargetsIn entry bs us) (checked wc bs (tableOf wc bs))
    (λ _ h → subst (TargetsIn entry bs) (just-eq h) (map-blk entry bs (renB wc (tableOf wc bs)) (λ b → renT-sub _ (bTerm b))))
    (λ _ ())

orKeep-tgt : ∀ entry bs (b : Bool) (m : HM.Maybe (List Block)) → (∀ us → m ≡ HM.Just us → TargetsIn entry bs us)
           → TargetsIn entry bs (orKeep bs (guardM b m))
orKeep-tgt entry bs True  (HM.Just us) H = H us refl
orKeep-tgt entry bs True  HM.Nothing   H = tgt-refl entry bs
orKeep-tgt entry bs False m            H = tgt-refl entry bs

-- ---------------------------------------------------------------------------
-- casesFromTests's driver: the switch's targets are known (knownT, its
-- guard), every other end as it was

and2 : ∀ (a b : Bool) → (a && b) ≡ True → (a ≡ True) × (b ≡ True)
and2 True b h = refl , h

or2 : ∀ (a b : Bool) → (a || b) ≡ True → (a ≡ True) ⊎ (b ≡ True)
or2 True  b h = inj₁ refl
or2 False b h = inj₂ h

allB-in : ∀ {A : Set} (p : A → Bool) (xs : List A) (x : A) → allB p xs ≡ True → In x xs → p x ≡ True
allB-in p (y ∷ xs) x h in-here      = proj₁ (and2 (p y) (allB p xs) h)
allB-in p (y ∷ xs) x h (in-there i) = allB-in p xs x (proj₂ (and2 (p y) (allB p xs) h)) i

any-there : ∀ {A : Set} {p : A → Bool} {y : A} {xs : List A} → Σ A (λ x → In x xs × p x ≡ True) → Σ A (λ x → In x (y ∷ xs) × p x ≡ True)
any-there (x , i , e) = x , in-there i , e

any-or : ∀ {A : Set} (p : A → Bool) (y : A) (xs : List A) → (p y ≡ True) ⊎ (anyB p xs ≡ True)
       → (anyB p xs ≡ True → Σ A (λ x → In x xs × p x ≡ True)) → Σ A (λ x → In x (y ∷ xs) × p x ≡ True)
any-or p y xs (inj₁ e) ih = y , in-here , e
any-or p y xs (inj₂ h) ih = any-there (ih h)

anyB-in : ∀ {A : Set} (p : A → Bool) (xs : List A) → anyB p xs ≡ True → Σ A (λ x → In x xs × p x ≡ True)
anyB-in p (y ∷ xs) h = any-or p y xs (or2 (p y) (anyB p xs) h) (anyB-in p xs)

k-tgt : ∀ x b → Σ Integer (λ y → In y (succsOf (bTerm b)) × eqI x y ≡ True) → In x (succsOf (bTerm b))
k-tgt x b (y , iy , e) = subst (λ z → In z (succsOf (bTerm b))) (sym (eqI-sound x y e)) iy

k-blk : ∀ bs x → Σ Block (λ b → In b bs × anyB (eqI x) (succsOf (bTerm b)) ≡ True) → TargetIn bs x
k-blk bs x (b , ib , h) = b , ib , k-tgt x b (anyB-in (eqI x) (succsOf (bTerm b)) h)

k-or : ∀ entry bs x → (eqI x entry ≡ True) ⊎ (anyB (λ b → anyB (eqI x) (succsOf (bTerm b))) bs ≡ True) → (x ≡ entry) ⊎ TargetIn bs x
k-or entry bs x (inj₁ e) = inj₁ (eqI-sound x entry e)
k-or entry bs x (inj₂ h) = inj₂ (k-blk bs x (anyB-in (λ b → anyB (eqI x) (succsOf (bTerm b))) bs h))

known-at : ∀ entry bs cs x → knownT entry bs cs ≡ True → In x (caseTargets cs) → (x ≡ entry) ⊎ TargetIn bs x
known-at entry bs cs x k i =
  k-or entry bs x (or2 (eqI x entry) _ (allB-in (λ t → eqI t entry || anyB (λ b → anyB (eqI t) (succsOf (bTerm b))) bs) (caseTargets cs) x k i))

-- each block mapped, its end's targets the blocks'
mt-or : ∀ entry bs (k : Block → Block) → (∀ b → In b bs → TermIn entry bs (bTerm (k b))) → ∀ x b′ → In x (succsOf (bTerm b′))
      → Σ Block (λ b → In b bs × b′ ≡ k b) → (x ≡ entry) ⊎ TargetIn bs x
mt-or entry bs k T x b′ j (b , i , e) = T b i x (mb-at k b′ b x e j)

mapT-blk : ∀ entry bs (k : Block → Block) → (∀ b → In b bs → TermIn entry bs (bTerm (k b))) → TargetsIn entry bs (map k bs)
mapT-blk entry bs k T x (b′ , i , j) = mt-or entry bs k T x b′ j (in-map-inv k b′ bs i)

set-term : ∀ entry bs a x cs → knownT entry bs cs ≡ True → ∀ b → In b bs → TermIn entry bs (bTerm (setTermAt a (TSwitch x cs) b))
set-term entry bs a x cs k b i =
  if-elim (λ b′ → TermIn entry bs (bTerm b′)) (bStart b == a) (λ _ y j → known-at entry bs cs y k j) (λ _ y j → inj₂ (b , i , j))

out-tgt : ∀ entry (cfg : LiveCfg) bs a x cs → knownT entry bs cs ≡ True
        → TargetsIn entry bs (map (dseWith cfg (liveness cfg (casesOut a x cs bs))) (casesOut a x cs bs))
out-tgt entry cfg bs a x cs k =
  tgt-trans (mapT-blk entry bs (setTermAt a (TSwitch x cs)) (set-term entry bs a x cs k))
            (map-blk entry (casesOut a x cs bs) (dseWith cfg (liveness cfg (casesOut a x cs bs))) (λ b y j → j))

casesStep-tgt : ∀ entry (cfg : LiveCfg) bs a x cs us → knownT entry bs cs ≡ True → casesStep cfg bs a x cs ≡ HM.Just us → TargetsIn entry bs us
casesStep-tgt entry cfg bs a x cs us k =
  if-elim (λ m → m ≡ HM.Just us → TargetsIn entry bs us)
    (pureX x && checkTree cfg bs (casesOut a x cs bs) (liveness cfg (casesOut a x cs bs)) x cs (treeOf cfg bs a x cs (lookupM a (byAddr bs))))
    (λ _ h → subst (TargetsIn entry bs) (just-eq h) (out-tgt entry cfg bs a x cs k)) (λ _ ())

-- The driver, at each step and so in all.
module CasesT (ps : Passes) (eC : psCases ps ≡ casesStep) (eP : psPrune ps ≡ pruneUnreachable)
              (ok : Bool) (cfg : LiveCfg) (rets : List String) (entry : Integer) (bs0 : List Block) where

  pr-tgt : ∀ bs bs′ a x cs → knownT entry bs cs ≡ True → Pruned ps entry (psCases ps cfg bs a x cs) bs′ → TargetsIn entry bs bs′
  pr-tgt bs bs′ a x cs k (pruned us m e) =
    tgt-trans (casesStep-tgt entry cfg bs a x cs us k (trans (cong (λ C → C cfg bs a x cs) (sym eC)) m))
              (subst (TargetsIn entry us) (trans (cong (λ Q → Q entry us) (sym eP)) e) (prune-tgt entry us))

  g-tgt : ∀ bs bs′ a x cs → (ok && retsKept cfg rets bs && knownT entry bs cs) ≡ True × (pruneM ps entry (psCases ps cfg bs a x cs) ≡ HM.Just bs′)
        → TargetsIn entry bs bs′
  g-tgt bs bs′ a x cs (g , h) =
    pr-tgt bs bs′ a x cs (proj₂ (and2 (retsKept cfg rets bs) _ (and-r ok _ g))) (prune-inv ps entry (psCases ps cfg bs a x cs) bs′ h)

  step-tgt : ∀ bs bs′ a (m : HM.Maybe (Expr HT.× Cases)) → stepAt ps ok cfg rets entry a m bs ≡ HM.Just bs′ → TargetsIn entry bs bs′
  step-tgt bs bs′ a (HM.Just (x HT., cs)) h =
    g-tgt bs bs′ a x cs (guard-inv (ok && retsKept cfg rets bs && knownT entry bs cs) (pruneM ps entry (psCases ps cfg bs a x cs)) bs′ h)

  mutual
    loop-t : ∀ {l : Set} (look : List Block → l) (pick : l → Integer → HM.Maybe (Expr HT.× Cases)) as bs st → TargetsIn entry bs0 bs
           → TargetsIn entry bs0 (casesLoop ps look pick ok cfg rets entry as bs st)
    loop-t look pick []       bs st T = T
    loop-t look pick (a ∷ as) bs st T = next-t look pick a as bs st (stepAt ps ok cfg rets entry a (pick st a) bs) refl T

    next-t : ∀ {l : Set} (look : List Block → l) (pick : l → Integer → HM.Maybe (Expr HT.× Cases)) a as bs st m
           → stepAt ps ok cfg rets entry a (pick st a) bs ≡ m → TargetsIn entry bs0 bs
           → TargetsIn entry bs0 (casesNext ps look pick ok cfg rets entry as bs st m)
    next-t look pick a as bs st HM.Nothing    e T = loop-t look pick as bs st T
    next-t look pick a as bs st (HM.Just bs′) e T =
      loop-t look pick as bs′ (look bs′) (tgt-trans T (step-tgt bs bs′ a (pick st a) e))

  driver-tgt : ∀ {l : Set} (look : List Block → l) (pick : l → Integer → HM.Maybe (Expr HT.× Cases))
             → TargetsIn entry bs0 (casesFrom ps look pick ok cfg rets entry bs0)
  driver-tgt look pick = loop-t look pick (map bStart bs0) bs0 (look bs0) (tgt-refl entry bs0)
