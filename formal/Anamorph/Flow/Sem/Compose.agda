-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The passes in sequence:
-- each pass's theorem (linking's `prog-sim`) says that a run of the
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

open import Anamorph.Flow.FixCall using (isSlot)
open import Anamorph.Flow.Live using (LiveCfg; lcClobbers)
open import Anamorph.Flow.Sem using (Event; Name; St; regs)
open import Anamorph.Flow.Sem.Eval using (SameMem)
open import Anamorph.Flow.Sem.Prog using (module Clob)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; trans)
open import Anamorph.IR.Expr using (Reg)
open import Anamorph.IR.Simplify.Typing using (&&-l; &&-r)
open import Anamorph.IR.Stmt using (Conv)

-- A program's meaning: its runs at each depth of calls, from each entry.
-- (Each function has its own register file: what relates states at an
-- entry, a caller and after a call is the function's, by its entry.)
Runs : Set₁
Runs = ℕ → ℕ → St → List Event → HM.Maybe St → Set

EntRel : Set₁
EntRel = ℕ → St → St → Set

ResRel : Set₁
ResRel = ℕ → HM.Maybe St → HM.Maybe St → Set

-- One program keeps another's meaning: from states related at the entry,
-- the same events, results related.
Keeps : Runs → Runs → EntRel → ResRel → Set
Keeps RP RQ Ent Res = ∀ n tv {σ τ e r} → Ent tv σ τ → RP n tv σ e r → Σ (HM.Maybe St) (λ r′ → RQ n tv τ e r′ × Res tv r r′)

-- Relations composed.
_⨾_ : EntRel → EntRel → EntRel
(A ⨾ B) k σ ρ = Σ St (λ τ → A k σ τ × B k τ ρ)

_⨾ᴿ_ : ResRel → ResRel → ResRel
(A ⨾ᴿ B) tv r r″ = Σ (HM.Maybe St) (λ r′ → A tv r r′ × B tv r′ r″)

keeps-fin : ∀ {RR : Runs} {ResA ResB : ResRel} n tv {ρ e r r′}
          → ResA tv r r′ → Σ (HM.Maybe St) (λ r″ → RR n tv ρ e r″ × ResB tv r′ r″)
          → Σ (HM.Maybe St) (λ r″ → RR n tv ρ e r″ × (ResA ⨾ᴿ ResB) tv r r″)
keeps-fin n tv {r′ = r′} ra (r″ , q , rb) = r″ , q , r′ , ra , rb

keeps-step : ∀ {RQ RR : Runs} {EntB : EntRel} {ResA ResB : ResRel} → Keeps RQ RR EntB ResB
           → ∀ n tv {τ ρ e r} → EntB tv τ ρ → Σ (HM.Maybe St) (λ r′ → RQ n tv τ e r′ × ResA tv r r′)
           → Σ (HM.Maybe St) (λ r″ → RR n tv ρ e r″ × (ResA ⨾ᴿ ResB) tv r r″)
keeps-step {RR = RR} {ResA = ResA} {ResB} kb n tv b (r′ , q , ra) = keeps-fin {RR} {ResA} {ResB} n tv ra (kb n tv b q)

-- Two passes in sequence.
keeps-trans : ∀ {RP RQ RR : Runs} {EntA EntB : EntRel} {ResA ResB : ResRel}
            → Keeps RP RQ EntA ResA → Keeps RQ RR EntB ResB → Keeps RP RR (EntA ⨾ EntB) (ResA ⨾ᴿ ResB)
keeps-trans {RR = RR} {ResA = ResA} {ResB} ka kb n tv (τ , a , b) p =
  keeps-step {RR = RR} {ResA = ResA} {ResB} kb n tv b (ka n tv a p)

kw-fin : ∀ {RQ : Runs} {Res Res′ : ResRel} {n tv τ e r}
       → (∀ {tv r r′} → Res tv r r′ → Res′ tv r r′)
       → Σ (HM.Maybe St) (λ r′ → RQ n tv τ e r′ × Res tv r r′) → Σ (HM.Maybe St) (λ r′ → RQ n tv τ e r′ × Res′ tv r r′)
kw-fin wr (r′ , q , x) = r′ , q , wr x

-- Weaker relations, as each pass's are read by the next.
keeps-weaken : ∀ {RP RQ : Runs} {Ent Ent′ : EntRel} {Res Res′ : ResRel}
             → (∀ {k σ τ} → Ent′ k σ τ → Ent k σ τ) → (∀ {tv r r′} → Res tv r r′ → Res′ tv r r′)
             → Keeps RP RQ Ent Res → Keeps RP RQ Ent′ Res′
keeps-weaken {RQ = RQ} {Res′ = Res′} we wr k n tv e p = kw-fin {RQ} {Res′ = Res′} wr (k n tv (we e) p)

-- ---------------------------------------------------------------------------
-- A call into the program, as its caller sees it (`done` and `cut` of
-- `callsAt n k`, the calls of the function at k): from caller states and
-- arguments related, the same events, and after the return, states
-- related. The whole program's meaning to what calls it.

Dones : Set₁
Dones = ℕ → ℕ → ℕ → List Reg → List ℕ → Conv → St → St → List Event → Set

Cuts : Set₁
Cuts = ℕ → ℕ → ℕ → List Reg → List ℕ → Conv → St → List Event → Set

CallRel : Set₁
CallRel = ℕ → St → List Reg → List ℕ → St → List Reg → List ℕ → Set

AfterRel : Set₁
AfterRel = ℕ → Conv → St → St → St → St → Set

record CallKeeps (D₁ D₂ : Dones) (K₁ K₂ : Cuts) (CR : CallRel) (AR : AfterRel) : Set where
  field
    ck-done : ∀ n k {tv args avs args′ avs′ c σ τ σ′ ev} → CR k σ args avs τ args′ avs′ → D₁ n k tv args avs c σ σ′ ev
            → Σ St (λ τ′ → D₂ n k tv args′ avs′ c τ τ′ ev × AR k c σ τ σ′ τ′)
    ck-cut  : ∀ n k {tv args avs args′ avs′ c σ τ ev} → CR k σ args avs τ args′ avs′ → K₁ n k tv args avs c σ ev → K₂ n k tv args′ avs′ c τ ev

-- Related through a middle caller.
_⨾ᶜ_ : CallRel → CallRel → CallRel
(A ⨾ᶜ B) k σ args avs ρ args″ avs″ = Σ St (λ τ → Σ (List Reg) (λ args′ → Σ (List ℕ) (λ avs′ → A k σ args avs τ args′ avs′ × B k τ args′ avs′ ρ args″ avs″)))

_⨾ᵃ_ : AfterRel → AfterRel → AfterRel
(A ⨾ᵃ B) k c σ ρ σ′ ρ′ = Σ St (λ τ → Σ St (λ τ′ → A k c σ τ σ′ τ′ × B k c τ ρ τ′ ρ′))

ck-fin : ∀ {D₃ : Dones} {A B : AfterRel} n k {tv args avs c σ τ ρ σ′ τ′ ev}
       → A k c σ τ σ′ τ′ → Σ St (λ ρ′ → D₃ n k tv args avs c ρ ρ′ ev × B k c τ ρ τ′ ρ′)
       → Σ St (λ ρ′ → D₃ n k tv args avs c ρ ρ′ ev × (A ⨾ᵃ B) k c σ ρ σ′ ρ′)
ck-fin n k {τ = τ} {τ′ = τ′} a (ρ′ , d , b) = ρ′ , d , τ , τ′ , a , b

ck-mid : ∀ {D₂ D₃ : Dones} {K₂ K₃ : Cuts} {CB : CallRel} {A B : AfterRel} → CallKeeps D₂ D₃ K₂ K₃ CB B
       → ∀ n k {tv args′ avs′ args″ avs″ c σ τ ρ σ′ ev} → CB k τ args′ avs′ ρ args″ avs″
       → Σ St (λ τ′ → D₂ n k tv args′ avs′ c τ τ′ ev × A k c σ τ σ′ τ′)
       → Σ St (λ ρ′ → D₃ n k tv args″ avs″ c ρ ρ′ ev × (A ⨾ᵃ B) k c σ ρ σ′ ρ′)
ck-mid {D₃ = D₃} {A = A} {B} kb n k b (τ′ , d , a) = ck-fin {D₃} {A} {B} n k a (CallKeeps.ck-done kb n k b d)

-- Two passes in sequence, as callers see them.
calls-trans : ∀ {D₁ D₂ D₃ : Dones} {K₁ K₂ K₃ : Cuts} {CA CB : CallRel} {A B : AfterRel}
            → CallKeeps D₁ D₂ K₁ K₂ CA A → CallKeeps D₂ D₃ K₂ K₃ CB B → CallKeeps D₁ D₃ K₁ K₃ (CA ⨾ᶜ CB) (A ⨾ᵃ B)
calls-trans {D₃ = D₃} {CB = CB} {A} {B} ka kb = record
  { ck-done = λ n k (τ , args′ , avs′ , a , b) d → ck-mid {D₃ = D₃} {CB = CB} {A} {B} kb n k b (CallKeeps.ck-done ka n k a d)
  ; ck-cut  = λ n k (τ , args′ , avs′ , a , b) x → CallKeeps.ck-cut kb n k b (CallKeeps.ck-cut ka n k a x) }

ckw-fin : ∀ {D : Dones} {AR AR′ : AfterRel} {n k tv args avs c σ τ σ′ ev}
        → (∀ {c σ τ σ′ τ′} → AR k c σ τ σ′ τ′ → AR′ k c σ τ σ′ τ′)
        → Σ St (λ τ′ → D n k tv args avs c τ τ′ ev × AR k c σ τ σ′ τ′) → Σ St (λ τ′ → D n k tv args avs c τ τ′ ev × AR′ k c σ τ σ′ τ′)
ckw-fin wa (τ′ , d , a) = τ′ , d , wa a

-- Weaker relations.
ck-weaken : ∀ {D₁ D₂ : Dones} {K₁ K₂ : Cuts} {CR CR′ : CallRel} {AR AR′ : AfterRel}
          → (∀ {k σ args avs τ args′ avs′} → CR′ k σ args avs τ args′ avs′ → CR k σ args avs τ args′ avs′)
          → (∀ {k c σ τ σ′ τ′} → AR k c σ τ σ′ τ′ → AR′ k c σ τ σ′ τ′)
          → CallKeeps D₁ D₂ K₁ K₂ CR AR → CallKeeps D₁ D₂ K₁ K₂ CR′ AR′
ck-weaken {D₂ = D₂} {AR = AR} {AR′} wc wa x = record
  { ck-done = λ n k {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} r d →
      ckw-fin {D₂} {AR} {AR′} {n} {k} (λ {c₁} {σ₁} {τ₁} {σ₁′} {τ₁′} a → wa {k} {c₁} {σ₁} {τ₁} {σ₁′} {τ₁′} a)
        (CallKeeps.ck-done x n k (wc {k} {σ} {args} {avs} {τ} {args′} {avs′} r) d)
  ; ck-cut  = λ n k {tv} {args} {avs} {args′} {avs′} {c} {σ} {τ} r y →
      CallKeeps.ck-cut x n k (wc {k} {σ} {args} {avs} {τ} {args′} {avs′} r) y }

-- ---------------------------------------------------------------------------
-- The end every pass keeps, seen by one caller of both programs: memory
-- after the call the same, and the registers the call gives back (its
-- results among them: what it clobbers). Through any chain of passes, a
-- call into the program makes the same events, leaves the same memory and
-- returns the same. (What a call keeps is the caller's own in both.)

-- the registers a call gives back, by its convention
Back : Set
Back = Conv → Name → Bool

-- a configuration's: each register the call clobbers, but no stack slot's
-- own variable (framePass's: no register of the machine)
backOf : LiveCfg → Back
backOf cfg c n = elem n (lcClobbers cfg c) && not (isSlot n)

-- each is one the call clobbers, by a configuration that clobbers alike
back-clob : ∀ cfg cfg′ → (∀ c → lcClobbers cfg c ≡ lcClobbers cfg′ c) → ∀ c n → backOf cfg c n ≡ True → Clob.clobB cfg′ c n ≡ True
back-clob cfg cfg′ e c n h = or-l (subst (λ (ns : List Name) → elem n ns ≡ True) (e c) (&&-l (elem n (lcClobbers cfg c)) _ h))
  where
    or-l : ∀ {a b} → a ≡ True → (a || b) ≡ True
    or-l refl = refl

back-slot : ∀ cfg c n → backOf cfg c n ≡ True → isSlot n ≡ False
back-slot cfg c n h = not-t (isSlot n) (&&-r (elem n (lcClobbers cfg c)) _ h)
  where
    not-t : ∀ b → not b ≡ True → b ≡ False
    not-t False _ = refl

record SameEnd (B : Back) (c : Conv) (σ τ : St) : Set where
  constructor same-end
  field
    e-mem  : SameMem σ τ
    e-regs : ∀ n → B c n ≡ True → regs σ n ≡ regs τ n

end-trans : ∀ {B c σ τ ρ} → SameEnd B c σ τ → SameEnd B c τ ρ → SameEnd B c σ ρ
end-trans a b = same-end (λ x → trans (SameEnd.e-mem a x) (SameEnd.e-mem b x))
                         (λ n h → trans (SameEnd.e-regs a n h) (SameEnd.e-regs b n h))

-- (of one caller: the same state before the call)
EndKept : Back → AfterRel → Set
EndKept B AR = ∀ {k c σ σ′ τ′} → AR k c σ σ σ′ τ′ → SameEnd B c σ′ τ′

-- ---------------------------------------------------------------------------
-- The pipeline: a chain of passes, each with its theorem as callers see
-- it, its end kept after a call, and a caller related to itself where `G`
-- holds (what every pass asks of the program's callers: a state that can
-- be, of the caller's file, arguments machine registers). From the same
-- caller as the first program's, the last program makes the same events
-- and ends the same (SameEnd).

Good : Set₁
Good = ℕ → St → List Reg → List ℕ → Set

record Pass (G : Good) (B : Back) (D₁ : Dones) (K₁ : Cuts) (D₂ : Dones) (K₂ : Cuts) : Set₁ where
  field
    p-call  : CallRel
    p-after : AfterRel
    p-keeps : CallKeeps D₁ D₂ K₁ K₂ p-call p-after
    p-end   : EndKept B p-after
    p-refl  : ∀ k σ args avs → G k σ args avs → p-call k σ args avs σ args avs

data Chain (G : Good) (B : Back) : Dones → Cuts → Dones → Cuts → Set₂ where
  only : ∀ {D₁ K₁ D₂ K₂} → Pass G B D₁ K₁ D₂ K₂ → Chain G B D₁ K₁ D₂ K₂
  _▸_  : ∀ {D₁ K₁ D₂ K₂ D₃ K₃} → Pass G B D₁ K₁ D₂ K₂ → Chain G B D₂ K₂ D₃ K₃ → Chain G B D₁ K₁ D₃ K₃

-- one chain after another
_++C_ : ∀ {G B D₁ K₁ D₂ K₂ D₃ K₃} → Chain G B D₁ K₁ D₂ K₂ → Chain G B D₂ K₂ D₃ K₃ → Chain G B D₁ K₁ D₃ K₃
only p  ++C c = p ▸ c
(p ▸ q) ++C c = p ▸ (q ++C c)

pass-fin : ∀ {G B D₁ K₁ D₂ K₂ n k tv args avs c σ σ′ ev} → (p : Pass G B D₁ K₁ D₂ K₂)
         → Σ St (λ τ′ → D₂ n k tv args avs c σ τ′ ev × Pass.p-after p k c σ σ σ′ τ′)
         → Σ St (λ τ′ → D₂ n k tv args avs c σ τ′ ev × SameEnd B c σ′ τ′)
pass-fin {k = k} {c = c} {σ} {σ′} p (τ′ , d , a) = τ′ , d , Pass.p-end p {k} {c} {σ} {σ′} {τ′} a

pass-done : ∀ {G B D₁ K₁ D₂ K₂} → (p : Pass G B D₁ K₁ D₂ K₂) → ∀ n k {tv args avs c σ σ′ ev} → G k σ args avs → D₁ n k tv args avs c σ σ′ ev
          → Σ St (λ τ′ → D₂ n k tv args avs c σ τ′ ev × SameEnd B c σ′ τ′)
pass-done p n k {tv} {args} {avs} {c} {σ} {σ′} {ev} g d =
  pass-fin {n = n} {k} {tv} {args} {avs} {c} {σ} {σ′} {ev} p
    (CallKeeps.ck-done (Pass.p-keeps p) n k {tv} {args} {avs} {args} {avs} {c} {σ} {σ} {σ′} {ev} (Pass.p-refl p k σ args avs g) d)

chain-fin : ∀ {B : Back} {D : Dones} {n k tv args avs c σ σ′ τ′ ev} → SameEnd B c σ′ τ′
          → Σ St (λ ρ′ → D n k tv args avs c σ ρ′ ev × SameEnd B c τ′ ρ′)
          → Σ St (λ ρ′ → D n k tv args avs c σ ρ′ ev × SameEnd B c σ′ ρ′)
chain-fin m (ρ′ , d , m′) = ρ′ , d , end-trans m m′

chain-done : ∀ {G B D₁ K₁ D₂ K₂} → Chain G B D₁ K₁ D₂ K₂ → ∀ n k {tv args avs c σ σ′ ev} → G k σ args avs → D₁ n k tv args avs c σ σ′ ev
           → Σ St (λ ρ′ → D₂ n k tv args avs c σ ρ′ ev × SameEnd B c σ′ ρ′)
chain-mid  : ∀ {G B D₂ K₂ D₃ K₃} → Chain G B D₂ K₂ D₃ K₃ → ∀ n k {tv args avs c σ σ′ ev} → G k σ args avs
           → Σ St (λ τ′ → D₂ n k tv args avs c σ τ′ ev × SameEnd B c σ′ τ′)
           → Σ St (λ ρ′ → D₃ n k tv args avs c σ ρ′ ev × SameEnd B c σ′ ρ′)
chain-done (only p) n k {tv} {args} {avs} {c} {σ} {σ′} {ev} g d = pass-done p n k {tv} {args} {avs} {c} {σ} {σ′} {ev} g d
chain-done (p ▸ ps) n k {tv} {args} {avs} {c} {σ} {σ′} {ev} g d =
  chain-mid ps n k {tv} {args} {avs} {c} {σ} {σ′} {ev} g (pass-done p n k {tv} {args} {avs} {c} {σ} {σ′} {ev} g d)
chain-mid {D₃ = D₃} ps n k {tv} {args} {avs} {c} {σ} {σ′} {ev} g (τ′ , d , m) =
  chain-fin {_} {D₃} {n} {k} {tv} {args} {avs} {c} {σ} {σ′} {τ′} {ev} m (chain-done ps n k {tv} {args} {avs} {c} {σ} {τ′} {ev} g d)

chain-cut : ∀ {G B D₁ K₁ D₂ K₂} → Chain G B D₁ K₁ D₂ K₂ → ∀ n k {tv args avs c σ ev} → G k σ args avs → K₁ n k tv args avs c σ ev → K₂ n k tv args avs c σ ev
chain-cut (only p) n k {args = args} {avs} {σ = σ} g x = CallKeeps.ck-cut (Pass.p-keeps p) n k (Pass.p-refl p k σ args avs g) x
chain-cut (p ▸ ps) n k {args = args} {avs} {σ = σ} g x = chain-cut ps n k g (CallKeeps.ck-cut (Pass.p-keeps p) n k (Pass.p-refl p k σ args avs g) x)
