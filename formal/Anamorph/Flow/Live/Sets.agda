-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: it reads Anamorph.Flow.Live, which agda2hs compiles.)
--
-- What is a member of the sets liveness makes:
-- killAll, readsE, anyLive, the halves of expandLive.
module Anamorph.Flow.Live.Sets where

open import Haskell.Prelude hiding (Eq)
open import Haskell.Prim using (magic)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (sym; cong; trans; subst)

open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Flow.Live
open import Anamorph.Flow.Target
open import Anamorph.Prim.Names
open import Anamorph.Prim.Names.Laws
open import Anamorph.Prim.Names.Member using (_∈N_; _∉N_)

-- ---------------------------------------------------------------------------
-- Deleting a list of names

dels-∈ : ∀ (n : String) (ps : List String) (l : NameSet) → n ∈N foldr deleteN l ps → n ∈N l
dels-∈ n []       l h = h
dels-∈ n (p ∷ ps) l h = dels-∈ n ps l (fst (∈-delete n p (foldr deleteN l ps) h))

eqS-at : ∀ (n p : String) → n ≡ p → (n == p) ≡ True
eqS-at n .n refl = eqS-refl n

mutual
  dels-∉ : ∀ (n : String) (ps : List String) (l : NameSet) → n ∈N foldr deleteN l ps → n ∉N ps
  dels-∉ n []       l h = refl
  dels-∉ n (p ∷ ps) l h = ¬∈→∉ n (p ∷ ps) (λ t → dels-∉-∷ n p ps l h (∈-∷ n p ps t))

  dels-∉-∷ : ∀ (n p : String) (ps : List String) (l : NameSet) → n ∈N deleteN p (foldr deleteN l ps) → n ≡ p ⊎ n ∈N ps → ⊥
  dels-∉-∷ n p ps l h (inj₁ e) = snd (∈-delete n p (foldr deleteN l ps) h) e
  dels-∉-∷ n p ps l h (inj₂ t) = ∉→¬∈ n ps (dels-∉ n ps l (fst (∈-delete n p (foldr deleteN l ps) h))) t

dels-I : ∀ (n : String) (ps : List String) (l : NameSet) → n ∈N l → n ∉N ps → n ∈N foldr deleteN l ps
dels-I n []       l h f = h
dels-I n (p ∷ ps) l h f =
  ∈-delete-I n p (foldr deleteN l ps) (dels-I n ps l h (snd (||-F {n == p} f)))
    (λ e → T≢F (eqS-at n p e) (fst (||-F {n == p} f)))

-- ---------------------------------------------------------------------------
-- killAll: what a write wholly covers is not live before it

killAll-∈ : ∀ cfg (n : String) (live : NameSet) (rs : List String) → n ∈N killAll cfg live rs → n ∈N live
killAll-∈ cfg n live []       h = h
killAll-∈ cfg n live (r ∷ rs) h = killAll-∈ cfg n live rs (dels-∈ n (lcParts cfg r) (killAll cfg live rs) h)

-- What was live is still, or one of the writes covers it wholly.
data Killed (cfg : LiveCfg) (n : String) (rs : List String) : Set where
  killedBy : ∀ r → r ∈N rs → n ∈N lcParts cfg r → Killed cfg n rs

killed-there : ∀ cfg n r rs → Killed cfg n rs → Killed cfg n (r ∷ rs)
killed-there cfg n r rs (killedBy q hq hp) = killedBy q (∈-there q r rs hq) hp

mutual
  killAll-or : ∀ cfg (n : String) (live : NameSet) (rs : List String) → n ∈N live
             → n ∈N killAll cfg live rs ⊎ Killed cfg n rs
  killAll-or cfg n live []       h = inj₁ h
  killAll-or cfg n live (r ∷ rs) h = killAll-or-∷ cfg n live r rs (killAll-or cfg n live rs h) (bool (memberN n (lcParts cfg r)))

  killAll-or-∷ : ∀ cfg (n : String) (live : NameSet) (r : String) (rs : List String)
               → n ∈N killAll cfg live rs ⊎ Killed cfg n rs
               → n ∈N lcParts cfg r ⊎ n ∉N lcParts cfg r
               → n ∈N killAll cfg live (r ∷ rs) ⊎ Killed cfg n (r ∷ rs)
  killAll-or-∷ cfg n live r rs (inj₂ k) _        = inj₂ (killed-there cfg n r rs k)
  killAll-or-∷ cfg n live r rs (inj₁ t) (inj₁ p) = inj₂ (killedBy r (∈-here r rs) p)
  killAll-or-∷ cfg n live r rs (inj₁ t) (inj₂ f) = inj₁ (dels-I n (lcParts cfg r) (killAll cfg live rs) t f)

-- ---------------------------------------------------------------------------
-- anyLive

mutual
  anyLive-F : ∀ (live : NameSet) (xs : List String) (n : String) → anyLive live xs ≡ False → n ∈N live → n ∉N xs
  anyLive-F live []       n h t = refl
  anyLive-F live (x ∷ xs) n h t =
    ¬∈→∉ n (x ∷ xs) (λ u → anyLive-F-∷ live x xs n h t (∈-∷ n x xs u))

  anyLive-F-∷ : ∀ (live : NameSet) (x : String) (xs : List String) (n : String) → anyLive live (x ∷ xs) ≡ False → n ∈N live → n ≡ x ⊎ n ∈N xs → ⊥
  anyLive-F-∷ live x xs n h t (inj₁ refl) = T≢F t (fst (||-F {memberN n live} h))
  anyLive-F-∷ live x xs n h t (inj₂ u)    = ∉→¬∈ n xs (anyLive-F live xs n (snd (||-F {memberN x live} h)) t) u
