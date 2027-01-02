-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- foldTemps's premise of a function's code (Fold.Graph's ProgOK: each
-- expression typed, each assignment of its register's width, a call's
-- results registers it changes), by a check that runs: where `foldB`
-- passes the blocks, the premise holds (`foldB-ok`), of any model. What the
-- configuration may give a call as results is a function of its own
-- (`lcResults`): the check of it (`givB`) comes with its proof.
module Anamorph.Flow.Fold.FnOk where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; ⊥; ⊤; tt)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_; _×_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym; trans)

open import Anamorph.Flow.Cases using (typedE)
open import Anamorph.Flow.Cases.Typed using (typedE-ok)
open import Anamorph.Flow.Fold using (FoldCfg; fcLive)
open import Anamorph.Flow.Fold.Block using (module FoldBlock)
open import Anamorph.Flow.Fold.Graph using (module FoldGraph)
open import Anamorph.Flow.Live
open import Anamorph.Flow.Target
open import Anamorph.Flow.Live.Parts using (FloatsOK)
open import Anamorph.Flow.Live.Sets using (Killed; killedBy; killed-there)
open import Anamorph.Flow.Sem using (Floats; RegFile)
open import Anamorph.Flow.Sem.FactsB
open import Anamorph.Flow.Sem.Prog
open import Anamorph.IR.Expr
open import Anamorph.IR.Simplify.Typing using (&&-l; &&-r; eqW-sound)
open import Anamorph.IR.Stmt
open import Anamorph.IR.Typing using (_∶_)
open import Anamorph.Prim.Names using (memberN)
open import Anamorph.Prim.Names.Laws using (∈-here)
open import Anamorph.Prim.Names.Member using (_∈N_; In)

killB : LiveCfg → String → List String → Bool
killB cfg n []       = False
killB cfg n (r ∷ rs) = memberN n (lcParts cfg r) || killB cfg n rs

kill-ok : ∀ cfg n rs → killB cfg n rs ≡ True → Killed cfg n rs
kill-or : ∀ cfg n r rs → (memberN n (lcParts cfg r) ≡ True) ⊎ (killB cfg n rs ≡ True) → Killed cfg n (r ∷ rs)
kill-ok cfg n []       ()
kill-ok cfg n (r ∷ rs) h = kill-or cfg n r rs (or-two (memberN n (lcParts cfg r)) h)
kill-or cfg n r rs (inj₁ p) = killedBy r (∈-here r rs) p
kill-or cfg n r rs (inj₂ k) = killed-there cfg n r rs (kill-ok cfg n rs k)

module FoldChecks (cfg cfgA : LiveCfg) (spName : String) (fitsB : Reg → Bool) (givB : Expr → List Reg → Bool) where
  module C = Checks cfg cfgA spName fitsB using (resB; orderB)

  regsN : List Res → List String
  regsN was = map (λ x → regName (resReg x)) was

  knownB : String → Bool
  knownB n = memberN n (lcAll cfgA)

  moreB : Stmt → Bool
  moreB (Assign r e) = eqW (widthOf e) (regW r)
  moreB (Call t (Std ks) args was) = all (λ n → killB cfgA n (lcClobbers cfgA (Std ks))) (regsN was) && (givB t ks && (all C.resB was && C.orderB was))
  moreB (Call t (Own ks) args was) = all knownB (concatMap namesE (t ∷ map argVal args)) && (all knownB (regsN was) && (all C.resB was && C.orderB was))
  moreB _ = True

  foldS : Stmt → Bool
  foldS s = all typedE (stmtExprs s) && moreB s

  foldBl : Block → Bool
  foldBl b = all foldS (bStmts b) && all typedE (termExprs (bTerm b))

  foldB : List Block → Bool
  foldB = all foldBl

module _ (cfg : LiveCfg) {cp : ℕ} (F : Floats cp) (RFof : ℕ → RegFile cfg) (P : Proto) (E : Env cp) (prog : List Func)
  (selfPart : SelfPart cfg) (fc : FoldCfg) (k : ℕ) (rfA : RegFile (fcLive fc)) (FOA : FloatsOK (fcLive fc) F)
  (okTo : ∀ ρ → RegFile.Ok rfA ρ → RegFile.Ok (RFof k) ρ) (okFrom : ∀ ρ → RegFile.Ok (RFof k) ρ → RegFile.Ok rfA ρ)
  (clobA : ∀ c → lcClobbers (fcLive fc) c ≡ lcClobbers cfg c) (partsA : ∀ x → lcParts (fcLive fc) x ≡ lcParts cfg x)
  (fitsB : Reg → Bool) (fits-ok : ∀ r → fitsB r ≡ True → RegFile.Fits rfA r) (n : ℕ)
  (givB : Expr → List Reg → Bool)
  (giv-ok : ∀ t ks → givB t ks ≡ True → FoldGraph.Gives fc F rfA (Prog.callsAt cfg F RFof P E prog n k) FOA t ks) where
  open FoldChecks cfg (fcLive fc) (regName (pSp P)) fitsB givB

  private
    cA = fcLive fc
  module G = FoldGraph fc F rfA (Prog.callsAt cfg F RFof P E prog n k) FOA using (Good; CallG; ProgOK)
  module B = FoldBlock fc F rfA (Prog.callsAt cfg F RFof P E prog n k) FOA using (WOK)

  good : ∀ s → foldS s ≡ True → G.Good s
  good s h = ((λ x i → widthOf x , typedE-ok x (all-in typedE (stmtExprs s) (&&-l (all typedE (stmtExprs s)) _ h) i)) , proj₁′ (more s (&&-r (all typedE (stmtExprs s)) _ h) (&&-l (all typedE (stmtExprs s)) _ h)))
           , proj₂′ (more s (&&-r (all typedE (stmtExprs s)) _ h) (&&-l (all typedE (stmtExprs s)) _ h))
    where
      proj₁′ : ∀ {A B : Set} → A × B → A
      proj₁′ (a , b) = a
      proj₂′ : ∀ {A B : Set} → A × B → B
      proj₂′ (a , b) = b
      rs = facts cfg F RFof P E prog selfPart cA k rfA okTo okFrom clobA partsA fitsB fits-ok n
      more : ∀ s → moreB s ≡ True → all typedE (stmtExprs s) ≡ True → B.WOK s × G.CallG s
      more (Assign r e) m t = subst (e ∶_) (eqW-sound (widthOf e) (regW r) m) (typedE-ok e (&&-l (typedE e) _ t)) , tt
      more (Call t (Std ks) args was) m _ = kl , (kl , (rs was (&&-l (all C.resB was) _ m3) (&&-r (all C.resB was) _ m3) , giv-ok t ks (&&-l (givB t ks) _ m2)))
        where
          p = λ n → killB cA n (lcClobbers cA (Std ks))
          m2 = &&-r (all p (regsN was)) _ m
          m3 = &&-r (givB t ks) _ m2
          kl : ∀ n → n ∈N regsN was → Killed cA n (lcClobbers cA (Std ks))
          kl n i = kill-ok cA n (lcClobbers cA (Std ks)) (all-name p (regsN was) n (&&-l (all p (regsN was)) _ m) i)
      more (Call t (Own ks) args was) m _ =
        tt , ((λ n i → all-name knownB as n (&&-l (all knownB as) _ m) i)
             , ((λ n i → all-name knownB (regsN was) n (&&-l (all knownB (regsN was)) _ m2) i) , rs was (&&-l (all C.resB was) _ m3) (&&-r (all C.resB was) _ m3)))
        where
          as = concatMap namesE (t ∷ map argVal args)
          m2 = &&-r (all knownB as) _ m
          m3 = &&-r (all knownB (regsN was)) _ m2
      more (Store _ _)   m _ = tt , tt
      more Ret           m _ = tt , tt
      more (Goto _)      m _ = tt , tt
      more (IfGoto _ _)  m _ = tt , tt
      more (Switch _ _)  m _ = tt , tt
      more (Intrinsic _) m _ = tt , tt
      more (Comment _)   m _ = tt , tt
      more (Todo _ _)    m _ = tt , tt

  foldB-ok : ∀ bs → foldB bs ≡ True → G.ProgOK bs
  foldB-ok bs h b i =
      (λ s j → good s (all-in foldS (bStmts b) (&&-l (all foldS (bStmts b)) _ hb) j))
    , (λ x j → widthOf x , typedE-ok x (all-in typedE (termExprs (bTerm b)) (&&-r (all foldS (bStmts b)) _ hb) j))
    where
      hb = all-in foldBl bs h i
