-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- framePass's code reads its configuration through three of its fields
-- alone (plan 0.16, section 3): the returns' check, a name's register
-- and overlaps (Frame/Rets.agda); step 1, the overlaps and what a call
-- clobbers (Frame/Sp.agda). So two configurations alike there give the
-- same output (`framePassA-same`): Frame.hs's (the model's, no
-- signatures, no names: liveCfgA) and the semantics' (the model's too,
-- with the program's: propagation's), whose fields these are the
-- model's alike.
module Anamorph.Flow.Frame.Same where

open import Haskell.Prelude hiding (Eq)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans)
open import Anamorph.Flow.Frame.Sp using (SpCfg; scSp; scOver; sp0Name; isSpR; valAt; setFr; dropAll; plainR; exprOk; spStep; rewriteStmts; rewriteAt; rewriteBlock; rewriteTerm; stmtOk; stmtsOk; blockOk; spOk; spRewrite; isSpSet; consS; withDepth; spSubst; entryOk; outsOk; argsOk; widthsOf; regsIn)
open import Anamorph.Flow.Prop using (mapStmtE)
import Anamorph.Flow.Frame.Pass as FP
open import Anamorph.Flow.Pipeline using (kept)
open import Anamorph.Flow.Live using (dse)
open import Haskell.Data.Maybe using (fromMaybe)
open import Anamorph.Prim.Names using (lookupM; lookupNM)
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Live using (LiveCfg; lcRegAt; lcOverlaps; lcClobbers)
open import Anamorph.Flow.FixCall using (sameReg)
open import Anamorph.Flow.Frame.Rets using (ownReg; apartFrom; termApart; annOk; annWith; retsAnn)

-- (lists)
all-cong : ∀ {A : Set} {f g : A → Bool} → (∀ x → f x ≡ g x) → ∀ (xs : List A) → all f xs ≡ all g xs
all-cong h []       = refl
all-cong h (x ∷ xs) = cong₂ _&&_ (h x) (all-cong h xs)

module Same (c1 c2 : LiveCfg)
  (eR : lcRegAt c1 ≡ lcRegAt c2) (eO : lcOverlaps c1 ≡ lcOverlaps c2) (eC : lcClobbers c1 ≡ lcClobbers c2) where

  -- the returns given the results
  ownReg-same : ∀ r → ownReg c1 r ≡ ownReg c2 r
  ownReg-same r = cong (λ ra → maybe False (sameReg r) (ra (regName r))) eR

  apart-same : ∀ rs g → apartFrom c1 rs g ≡ apartFrom c2 rs g
  apart-same rs g = cong (λ ov → all (λ r → not (elem (regName r) (ov (regName g)))) rs) eO

  term-same : ∀ rs t → termApart c1 rs t ≡ termApart c2 rs t
  term-same rs (TRet xs)      = all-cong (apart-same rs) (map argReg xs)
  term-same rs (TFall n)      = refl
  term-same rs (TGoto g)      = refl
  term-same rs (TIf c g n)    = refl
  term-same rs (TSwitch e cs) = refl
  term-same rs TEnd           = refl

  annOk-same : ∀ rs bs → annOk c1 rs bs ≡ annOk c2 rs bs
  annOk-same rs bs = cong₂ _&&_ (all-cong ownReg-same rs) (all-cong (λ b → term-same rs (bTerm b)) bs)

  retsAnn-same : ∀ rs bs → retsAnn c1 rs bs ≡ retsAnn c2 rs bs
  retsAnn-same rs bs = cong (λ k → annWith k rs bs) (annOk-same rs bs)

-- (Maybe, lists, three equalities)
maybe-cong : ∀ {A B : Set} (d : B) {f g : A → B} → (∀ x → f x ≡ g x) → ∀ (m : Maybe A) → maybe d f m ≡ maybe d g m
maybe-cong d h Nothing  = refl
maybe-cong d h (Just x) = h x

mapL-cong : ∀ {A B : Set} {f g : A → B} → (∀ x → f x ≡ g x) → ∀ (xs : List A) → map f xs ≡ map g xs
mapL-cong h []       = refl
mapL-cong h (x ∷ xs) = cong₂ _∷_ (h x) (mapL-cong h xs)

cong3 : ∀ {A B C D : Set} (f : A → B → C → D) {a a′ b b′ c c′} → a ≡ a′ → b ≡ b′ → c ≡ c′ → f a b c ≡ f a′ b′ c′
cong3 f refl refl refl = refl

-- Step 1, of two configurations alike in its fields: its code is the
-- same case by case (a name's overlaps, what a call clobbers).
module SameSp (c1 c2 : LiveCfg)
  (eR : lcRegAt c1 ≡ lcRegAt c2) (eO : lcOverlaps c1 ≡ lcOverlaps c2) (eC : lcClobbers c1 ≡ lcClobbers c2) where

  spStep-eq : ∀ sc st s → spStep c1 sc st s ≡ spStep c2 sc st s
  spStep-eq sc st (Assign r e)    =
    cong (λ ov → if isSpR sc r then fmap (λ o → (o , snd st)) (valAt sc st e)
                 else Just (fst st , setFr (regName r) (valAt sc st e) (dropAll (ov (regName r)) (snd st)))) eO
  spStep-eq sc st (Call t c a rs) =
    cong₂ (λ ov cl → Just (fst st , dropAll (concatMap ov (cl c ++ map (λ x → regName (resVar x)) rs)) (snd st))) eO eC
  spStep-eq sc st (Todo m n)      = refl
  spStep-eq sc st (Store a e)     = refl
  spStep-eq sc st Ret             = refl
  spStep-eq sc st (Goto g)        = refl
  spStep-eq sc st (IfGoto c g)    = refl
  spStep-eq sc st (Switch e ts)    = refl
  spStep-eq sc st (Intrinsic t)    = refl
  spStep-eq sc st (Comment t)      = refl

  rewriteStmts-eq : ∀ sc st ss → rewriteStmts c1 sc st ss ≡ rewriteStmts c2 sc st ss
  rewriteStmts-eq sc st []       = refl
  rewriteStmts-eq sc st (s ∷ ss) =
    trans (cong (λ m → if isSpSet sc s then rewriteStmts c1 sc (fromMaybe st m) ss
                       else consS (withDepth (fst st) (mapStmtE (spSubst sc st) s)) (rewriteStmts c1 sc (fromMaybe st m) ss))
                (spStep-eq sc st s))
          (cong (λ R → if isSpSet sc s then R else consS (withDepth (fst st) (mapStmtE (spSubst sc st) s)) R)
                (rewriteStmts-eq sc (fromMaybe st (spStep c2 sc st s)) ss))

  rewriteAt-eq : ∀ sc st0 b → rewriteAt c1 sc st0 b ≡ rewriteAt c2 sc st0 b
  rewriteAt-eq sc st0 b = cong (λ p → MkBlock (bStart b) (fst p) (rewriteTerm sc (snd p) (bTerm b))) (rewriteStmts-eq sc st0 (bStmts b))

  rewriteBlock-eq : ∀ sc offs b → rewriteBlock c1 sc offs b ≡ rewriteBlock c2 sc offs b
  rewriteBlock-eq sc offs b = maybe-cong b (λ st0 → rewriteAt-eq sc st0 b) (lookupM (bStart b) offs)

  stmtOk-eq : ∀ sc ws st s → stmtOk c1 sc ws st s ≡ stmtOk c2 sc ws st s
  stmtOk-eq sc ws st (Assign r e)    =
    cong (λ ov → ((if isSpR sc r then eqW (regW r) (regW (scSp sc))
                   else not (elem (regName r) (scOver sc)) && not (elem (regName (scSp sc)) (ov (regName r)))
                        && maybe False (eqW (regW r)) (lookupNM (regName r) ws))
                  && not (regName r == sp0Name) && not (elem sp0Name (ov (regName r))))
                 && exprOk sc ws st e && eqW (widthOf e) (regW r)) eO
  stmtOk-eq sc ws st (Store a e)     = refl
  stmtOk-eq sc ws st (Call t c a rs) =
    cong (λ k → (exprOk sc ws st t && all (λ a′ → exprOk sc ws st (argVal a′)) a) && k)
         (all-cong (λ x → cong (λ ov → plainR sc (resReg x) && not (elem (regName (scSp sc)) (ov (regName (resVar x))))
                                       && not (elem sp0Name (ov (regName (resVar x))))) eO) rs)
  stmtOk-eq sc ws st (Todo m n)      = refl
  stmtOk-eq sc ws st Ret             = refl
  stmtOk-eq sc ws st (Goto g)        = refl
  stmtOk-eq sc ws st (IfGoto c g)    = refl
  stmtOk-eq sc ws st (Switch e ts)    = refl
  stmtOk-eq sc ws st (Intrinsic t)    = refl
  stmtOk-eq sc ws st (Comment t)      = refl

  stmtsOk-eq : ∀ sc ws offs st ss t → stmtsOk c1 sc ws offs st ss t ≡ stmtsOk c2 sc ws offs st ss t
  stmtsOk-eq sc ws offs st []       t = refl
  stmtsOk-eq sc ws offs st (s ∷ ss) t =
    cong₂ _&&_ (stmtOk-eq sc ws st s)
      (trans (cong (λ m → maybe False (λ st2 → stmtsOk c1 sc ws offs st2 ss t) m) (spStep-eq sc st s))
             (maybe-cong False (λ st2 → stmtsOk-eq sc ws offs st2 ss t) (spStep c2 sc st s)))

  blockOk-eq : ∀ sc ws offs b → blockOk c1 sc ws offs b ≡ blockOk c2 sc ws offs b
  blockOk-eq sc ws offs b = maybe-cong True (λ st0 → stmtsOk-eq sc ws offs st0 (bStmts b) (bTerm b)) (lookupM (bStart b) offs)

  spOk-eq : ∀ sc entry offs bs → spOk c1 sc entry offs bs ≡ spOk c2 sc entry offs bs
  spOk-eq sc entry offs bs =
    cong (λ k → entryOk offs entry && (k && (outsOk offs bs && argsOk bs)))
         (all-cong (blockOk-eq sc (widthsOf (concatMap regsIn bs)) offs) bs)

  spRewrite-eq : ∀ sc entry offs bs → spRewrite c1 sc entry offs bs ≡ spRewrite c2 sc entry offs bs
  spRewrite-eq sc entry offs bs =
    cong₂ (λ k m → if k then Just m else Nothing) (spOk-eq sc entry offs bs) (mapL-cong (rewriteBlock-eq sc offs) bs)

  spRewrite-same : ∀ sc entry offs bs → spRewrite c1 sc entry offs bs ≡ spRewrite c2 sc entry offs bs
  spRewrite-same = spRewrite-eq

-- The whole pass (Frame/Pass.agda's framePre, framePassA): the same
-- output of two configurations alike in the three fields, given the
-- same others (dse's, step 3's: Frame.hs's per function).
module FrameSame (u : Integer) (dn : Bool) (c1 c2 : LiveCfg)
  (eR : lcRegAt c1 ≡ lcRegAt c2) (eO : lcOverlaps c1 ≡ lcOverlaps c2) (eC : lcClobbers c1 ≡ lcClobbers c2) where
  open Same c1 c2 eR eO eC using (retsAnn-same)
  open SameSp c1 c2 eR eO eC using (spRewrite-same)

  framePre-same : ∀ cfgD sc entry offs rs bs → FP.framePre u dn c1 cfgD sc entry offs rs bs ≡ FP.framePre u dn c2 cfgD sc entry offs rs bs
  framePre-same cfgD sc entry offs rs bs =
    cong (fmap (kept True cfgD (map regName rs) (dse cfgD)))
      (trans (cong (spRewrite c1 sc entry offs) (retsAnn-same rs bs)) (spRewrite-same sc entry offs (retsAnn c2 rs bs)))

  framePassA-same : ∀ cfgD cfgS sc entry offs rs fr bs
                  → FP.framePassA u dn c1 cfgD cfgS sc entry offs rs fr bs ≡ FP.framePassA u dn c2 cfgD cfgS sc entry offs rs fr bs
  framePassA-same cfgD cfgS sc entry offs rs fr bs =
    trans (cong₂ (λ a m → maybe a (FP.frameSlots u dn (lcOverlaps c1) cfgS sc (map regName rs) fr) m) (retsAnn-same rs bs) (framePre-same cfgD sc entry offs rs bs))
          (cong (λ o → maybe (retsAnn c2 rs bs) (FP.frameSlots u dn o cfgS sc (map regName rs) fr) (FP.framePre u dn c2 cfgD sc entry offs rs bs)) eO)
