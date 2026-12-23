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
open import Anamorph.Flow.Sem.Eval using (SameMem)
open import Relation.Binary.PropositionalEquality using (trans)
open import Anamorph.IR.Expr using (Reg)
open import Anamorph.IR.Stmt using (Conv)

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

-- ---------------------------------------------------------------------------
-- A call into the program, as its caller sees it (`done` and `cut` of
-- `callsAt n`): from caller states and arguments related, the same events,
-- and after the return, states related. The whole program's meaning to
-- what calls it.

Dones : Set₁
Dones = ℕ → ℕ → List Reg → List ℕ → Conv → St → St → List Event → Set

Cuts : Set₁
Cuts = ℕ → ℕ → List Reg → List ℕ → Conv → St → List Event → Set

CallRel : Set₁
CallRel = St → List Reg → List ℕ → St → List Reg → List ℕ → Set

AfterRel : Set₁
AfterRel = Conv → St → St → St → St → Set

record CallKeeps (D₁ D₂ : Dones) (K₁ K₂ : Cuts) (CR : CallRel) (AR : AfterRel) : Set where
  field
    ck-done : ∀ n {tv args avs args′ avs′ c σ τ σ′ ev} → CR σ args avs τ args′ avs′ → D₁ n tv args avs c σ σ′ ev
            → Σ St (λ τ′ → D₂ n tv args′ avs′ c τ τ′ ev × AR c σ τ σ′ τ′)
    ck-cut  : ∀ n {tv args avs args′ avs′ c σ τ ev} → CR σ args avs τ args′ avs′ → K₁ n tv args avs c σ ev → K₂ n tv args′ avs′ c τ ev

-- Related through a middle caller.
_⨾ᶜ_ : CallRel → CallRel → CallRel
(A ⨾ᶜ B) σ args avs ρ args″ avs″ = Σ St (λ τ → Σ (List Reg) (λ args′ → Σ (List ℕ) (λ avs′ → A σ args avs τ args′ avs′ × B τ args′ avs′ ρ args″ avs″)))

_⨾ᵃ_ : AfterRel → AfterRel → AfterRel
(A ⨾ᵃ B) c σ ρ σ′ ρ′ = Σ St (λ τ → Σ St (λ τ′ → A c σ τ σ′ τ′ × B c τ ρ τ′ ρ′))

ck-fin : ∀ {D₃ : Dones} {A B : AfterRel} n {tv args avs c σ τ ρ σ′ τ′ ev}
       → A c σ τ σ′ τ′ → Σ St (λ ρ′ → D₃ n tv args avs c ρ ρ′ ev × B c τ ρ τ′ ρ′)
       → Σ St (λ ρ′ → D₃ n tv args avs c ρ ρ′ ev × (A ⨾ᵃ B) c σ ρ σ′ ρ′)
ck-fin n {τ = τ} {τ′ = τ′} a (ρ′ , d , b) = ρ′ , d , τ , τ′ , a , b

ck-mid : ∀ {D₂ D₃ : Dones} {K₂ K₃ : Cuts} {CB : CallRel} {A B : AfterRel} → CallKeeps D₂ D₃ K₂ K₃ CB B
       → ∀ n {tv args′ avs′ args″ avs″ c σ τ ρ σ′ ev} → CB τ args′ avs′ ρ args″ avs″
       → Σ St (λ τ′ → D₂ n tv args′ avs′ c τ τ′ ev × A c σ τ σ′ τ′)
       → Σ St (λ ρ′ → D₃ n tv args″ avs″ c ρ ρ′ ev × (A ⨾ᵃ B) c σ ρ σ′ ρ′)
ck-mid {D₃ = D₃} {A = A} {B} kb n b (τ′ , d , a) = ck-fin {D₃} {A} {B} n a (CallKeeps.ck-done kb n b d)

-- Two passes in sequence, as callers see them.
calls-trans : ∀ {D₁ D₂ D₃ : Dones} {K₁ K₂ K₃ : Cuts} {CA CB : CallRel} {A B : AfterRel}
            → CallKeeps D₁ D₂ K₁ K₂ CA A → CallKeeps D₂ D₃ K₂ K₃ CB B → CallKeeps D₁ D₃ K₁ K₃ (CA ⨾ᶜ CB) (A ⨾ᵃ B)
calls-trans {D₃ = D₃} {CB = CB} {A} {B} ka kb = record
  { ck-done = λ n (τ , args′ , avs′ , a , b) d → ck-mid {D₃ = D₃} {CB = CB} {A} {B} kb n b (CallKeeps.ck-done ka n a d)
  ; ck-cut  = λ n (τ , args′ , avs′ , a , b) k → CallKeeps.ck-cut kb n b (CallKeeps.ck-cut ka n a k) }

ckw-fin : ∀ {D : Dones} {AR AR′ : AfterRel} {n tv args avs c σ τ σ′ ev}
        → (∀ {c σ τ σ′ τ′} → AR c σ τ σ′ τ′ → AR′ c σ τ σ′ τ′)
        → Σ St (λ τ′ → D n tv args avs c τ τ′ ev × AR c σ τ σ′ τ′) → Σ St (λ τ′ → D n tv args avs c τ τ′ ev × AR′ c σ τ σ′ τ′)
ckw-fin wa (τ′ , d , a) = τ′ , d , wa a

-- Weaker relations.
ck-weaken : ∀ {D₁ D₂ : Dones} {K₁ K₂ : Cuts} {CR CR′ : CallRel} {AR AR′ : AfterRel}
          → (∀ {σ args avs τ args′ avs′} → CR′ σ args avs τ args′ avs′ → CR σ args avs τ args′ avs′)
          → (∀ {c σ τ σ′ τ′} → AR c σ τ σ′ τ′ → AR′ c σ τ σ′ τ′)
          → CallKeeps D₁ D₂ K₁ K₂ CR AR → CallKeeps D₁ D₂ K₁ K₂ CR′ AR′
ck-weaken {D₂ = D₂} {AR = AR} {AR′} wc wa k = record
  { ck-done = λ n {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} r d →
      ckw-fin {D₂} {AR} {AR′} wa (CallKeeps.ck-done k n (wc {σ} {args} {avs} {τ} {args′} {avs′} r) d)
  ; ck-cut  = λ n {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} r x →
      CallKeeps.ck-cut k n (wc {σ} {args} {avs} {τ} {args′} {avs′} r) x }

-- ---------------------------------------------------------------------------
-- The end every pass keeps: memory after the call the same. Through any
-- chain of passes, a call into the program makes the same events and
-- leaves the same memory (registers are each pass's names: separate
-- renames them, so what the chain keeps of them is its relations).

MemKept : AfterRel → Set
MemKept AR = ∀ {c σ τ σ′ τ′} → AR c σ τ σ′ τ′ → SameMem σ′ τ′

mem-⨾ : ∀ {A B : AfterRel} → MemKept A → MemKept B → MemKept (A ⨾ᵃ B)
mem-⨾ ma mb (τ , τ′ , a , b) x = trans (ma a x) (mb b x)

MemAfter : AfterRel
MemAfter c σ τ σ′ τ′ = SameMem σ′ τ′

calls-mem : ∀ {D₁ D₂ : Dones} {K₁ K₂ : Cuts} {CR : CallRel} {AR : AfterRel}
          → MemKept AR → CallKeeps D₁ D₂ K₁ K₂ CR AR → CallKeeps D₁ D₂ K₁ K₂ CR MemAfter
calls-mem {CR = CR} {AR} m k = ck-weaken {CR = CR} {CR} {AR} {MemAfter} (λ r → r) m k

-- ---------------------------------------------------------------------------
-- The pipeline: a chain of passes, each with its theorem as callers see
-- it, memory kept after a call, and a caller related to itself where `G`
-- holds (what every pass asks of the program's callers: a state that can
-- be, arguments machine registers). From the same caller as the first
-- program's, the last program makes the same events and leaves the same
-- memory.

Good : Set₁
Good = St → List Reg → List ℕ → Set

record Pass (G : Good) (D₁ : Dones) (K₁ : Cuts) (D₂ : Dones) (K₂ : Cuts) : Set₁ where
  field
    p-call  : CallRel
    p-after : AfterRel
    p-keeps : CallKeeps D₁ D₂ K₁ K₂ p-call p-after
    p-mem   : MemKept p-after
    p-refl  : ∀ σ args avs → G σ args avs → p-call σ args avs σ args avs

data Chain (G : Good) : Dones → Cuts → Dones → Cuts → Set₂ where
  only : ∀ {D₁ K₁ D₂ K₂} → Pass G D₁ K₁ D₂ K₂ → Chain G D₁ K₁ D₂ K₂
  _▸_  : ∀ {D₁ K₁ D₂ K₂ D₃ K₃} → Pass G D₁ K₁ D₂ K₂ → Chain G D₂ K₂ D₃ K₃ → Chain G D₁ K₁ D₃ K₃

pass-done : ∀ {G D₁ K₁ D₂ K₂} → (p : Pass G D₁ K₁ D₂ K₂) → ∀ n {tv args avs c σ σ′ ev} → G σ args avs → D₁ n tv args avs c σ σ′ ev
          → Σ St (λ τ′ → D₂ n tv args avs c σ τ′ ev × SameMem σ′ τ′)
pass-done {D₂ = D₂} p n {tv} {args} {avs} {c} {σ} {σ′} {ev} g d =
  ckw-fin {D = D₂} {AR = Pass.p-after p} {MemAfter} {n} {tv} {args} {avs} {c} {σ} {σ} {σ′} {ev} (Pass.p-mem p)
    (CallKeeps.ck-done (Pass.p-keeps p) n {tv} {args} {avs} {args} {avs} {c} {σ} {σ} {σ′} {ev} (Pass.p-refl p σ args avs g) d)

chain-fin : ∀ {D : Dones} {n tv args avs c σ σ′ τ′ ev} → SameMem σ′ τ′
          → Σ St (λ ρ′ → D n tv args avs c σ ρ′ ev × SameMem τ′ ρ′)
          → Σ St (λ ρ′ → D n tv args avs c σ ρ′ ev × SameMem σ′ ρ′)
chain-fin m (ρ′ , d , m′) = ρ′ , d , (λ a → trans (m a) (m′ a))

chain-done : ∀ {G D₁ K₁ D₂ K₂} → Chain G D₁ K₁ D₂ K₂ → ∀ n {tv args avs c σ σ′ ev} → G σ args avs → D₁ n tv args avs c σ σ′ ev
           → Σ St (λ ρ′ → D₂ n tv args avs c σ ρ′ ev × SameMem σ′ ρ′)
chain-mid  : ∀ {G D₂ K₂ D₃ K₃} → Chain G D₂ K₂ D₃ K₃ → ∀ n {tv args avs c σ σ′ ev} → G σ args avs
           → Σ St (λ τ′ → D₂ n tv args avs c σ τ′ ev × SameMem σ′ τ′)
           → Σ St (λ ρ′ → D₃ n tv args avs c σ ρ′ ev × SameMem σ′ ρ′)
chain-done (only p) n {tv} {args} {avs} {c} {σ} {σ′} {ev} g d = pass-done p n {tv} {args} {avs} {c} {σ} {σ′} {ev} g d
chain-done (p ▸ ps) n {tv} {args} {avs} {c} {σ} {σ′} {ev} g d =
  chain-mid ps n {tv} {args} {avs} {c} {σ} {σ′} {ev} g (pass-done p n {tv} {args} {avs} {c} {σ} {σ′} {ev} g d)
chain-mid {D₃ = D₃} ps n {tv} {args} {avs} {c} {σ} {σ′} {ev} g (τ′ , d , m) =
  chain-fin {D₃} {n} {tv} {args} {avs} {c} {σ} {σ′} {τ′} {ev} m (chain-done ps n {tv} {args} {avs} {c} {σ} {τ′} {ev} g d)

chain-cut : ∀ {G D₁ K₁ D₂ K₂} → Chain G D₁ K₁ D₂ K₂ → ∀ n {tv args avs c σ ev} → G σ args avs → K₁ n tv args avs c σ ev → K₂ n tv args avs c σ ev
chain-cut (only p) n {args = args} {avs} {σ = σ} g k = CallKeeps.ck-cut (Pass.p-keeps p) n (Pass.p-refl p σ args avs g) k
chain-cut (p ▸ ps) n {args = args} {avs} {σ = σ} g k = chain-cut ps n g (CallKeeps.ck-cut (Pass.p-keeps p) n (Pass.p-refl p σ args avs g) k)
