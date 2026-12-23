-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The passes in sequence (plan 0.16, section 3, the whole program, item
-- 4): each pass's theorem (linking's `prog-sim`) says that a run of the
-- input program from a state is matched by a run of the output program
-- from any state related to it at the entry, with the same events, the
-- results related. Two such in sequence are one, its relations composed:
-- at the entry, a state between the two; at the end, a result between.
-- Each pass's programs may be over its own register file (separate's).
module Anamorph.Flow.Sem.Compose where

open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_)
open import Data.Product.Base using (Σ; _,_; _×_)
open import Data.Nat.Base using (ℕ)
import Haskell.Prim.Maybe as HM

open import Anamorph.Flow.Sem using (St; Event)

-- A program's meaning: its runs at each depth of calls, from each entry.
Runs : Set₁
Runs = ℕ → ℕ → St → List Event → HM.Maybe St → Set

-- One program keeps another's meaning: from states related at the entry,
-- the same events, results related.
Keeps : Runs → Runs → (St → St → Set) → (ℕ → HM.Maybe St → HM.Maybe St → Set) → Set
Keeps RP RQ Ent Res = ∀ n tv {σ τ e r} → Ent σ τ → RP n tv σ e r → Σ (HM.Maybe St) (λ r′ → RQ n tv τ e r′ × Res tv r r′)

-- Relations composed.
_⨾_ : (St → St → Set) → (St → St → Set) → St → St → Set
(A ⨾ B) σ ρ = Σ St (λ τ → A σ τ × B τ ρ)

_⨾ᴿ_ : (ℕ → HM.Maybe St → HM.Maybe St → Set) → (ℕ → HM.Maybe St → HM.Maybe St → Set) → ℕ → HM.Maybe St → HM.Maybe St → Set
(A ⨾ᴿ B) tv r r″ = Σ (HM.Maybe St) (λ r′ → A tv r r′ × B tv r′ r″)

keeps-fin : ∀ {RR : Runs} {ResA ResB : ℕ → HM.Maybe St → HM.Maybe St → Set} n tv {ρ e r r′}
          → ResA tv r r′ → Σ (HM.Maybe St) (λ r″ → RR n tv ρ e r″ × ResB tv r′ r″)
          → Σ (HM.Maybe St) (λ r″ → RR n tv ρ e r″ × (ResA ⨾ᴿ ResB) tv r r″)
keeps-fin n tv {r′ = r′} ra (r″ , q , rb) = r″ , q , r′ , ra , rb

keeps-step : ∀ {RQ RR : Runs} {EntB} {ResA ResB : ℕ → HM.Maybe St → HM.Maybe St → Set} → Keeps RQ RR EntB ResB
           → ∀ n tv {τ ρ e r} → EntB τ ρ → Σ (HM.Maybe St) (λ r′ → RQ n tv τ e r′ × ResA tv r r′)
           → Σ (HM.Maybe St) (λ r″ → RR n tv ρ e r″ × (ResA ⨾ᴿ ResB) tv r r″)
keeps-step {RR = RR} {ResA = ResA} {ResB} kb n tv b (r′ , q , ra) = keeps-fin {RR} {ResA} {ResB} n tv ra (kb n tv b q)

-- Two passes in sequence.
keeps-trans : ∀ {RP RQ RR : Runs} {EntA EntB} {ResA ResB : ℕ → HM.Maybe St → HM.Maybe St → Set}
            → Keeps RP RQ EntA ResA → Keeps RQ RR EntB ResB → Keeps RP RR (EntA ⨾ EntB) (ResA ⨾ᴿ ResB)
keeps-trans {RR = RR} {ResA = ResA} {ResB} ka kb n tv (τ , a , b) p =
  keeps-step {RR = RR} {ResA = ResA} {ResB} kb n tv b (ka n tv a p)

kw-fin : ∀ {RQ : Runs} {Res Res′ : ℕ → HM.Maybe St → HM.Maybe St → Set} {n tv τ e r}
       → (∀ {tv r r′} → Res tv r r′ → Res′ tv r r′)
       → Σ (HM.Maybe St) (λ r′ → RQ n tv τ e r′ × Res tv r r′) → Σ (HM.Maybe St) (λ r′ → RQ n tv τ e r′ × Res′ tv r r′)
kw-fin wr (r′ , q , x) = r′ , q , wr x

-- Weaker relations, as each pass's are read by the next.
keeps-weaken : ∀ {RP RQ : Runs} {Ent Ent′ : St → St → Set} {Res Res′ : ℕ → HM.Maybe St → HM.Maybe St → Set}
             → (∀ {σ τ} → Ent′ σ τ → Ent σ τ) → (∀ {tv r r′} → Res tv r r′ → Res′ tv r r′)
             → Keeps RP RQ Ent Res → Keeps RP RQ Ent′ Res′
keeps-weaken {RQ = RQ} {Res′ = Res′} we wr k n tv e p = kw-fin {RQ} {Res′ = Res′} wr (k n tv (we e) p)
