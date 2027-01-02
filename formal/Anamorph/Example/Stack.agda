-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The trusted premise of step 3 (Slots.Link.Top's RunC), proved of the
-- example: of every run of `main` from a stack pointer of 65536, whatever
-- its argument and however many turns its loop takes, done or cut, and of
-- each call of `inc` in it. Every access of theirs is at the entry stack
-- pointer and a constant, in the function's own frame, so what is followed
-- along a run is one register's value (`Z`).
-- The program is a parameter, known by what its two entries find: nothing
-- here runs a pass.
module Anamorph.Example.Stack where

open import Haskell.Data.Maybe using (isJust)
open import Haskell.Prelude hiding (Eq; _>>=_; foldr; _++_; Maybe; Just; Nothing; _,_; _×_; _×_×_; _,_,_; _<_; _+_; _-_; _<=_; ⊥; ⊤; tt; abs)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base as ℤ using (+_)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Maybe.Properties using (just-injective)
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Nat.Properties using (≤ᵇ⇒≤; ≤⇒≤ᵇ) renaming (≤-trans to ℕ≤-trans)
import Data.Integer.Properties as ℤP
open import Data.Bool.Base using (T)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_])
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst; sym; trans)
import Haskell.Prim.Maybe as HM
import Haskell.Prim.Tuple as HT

open import Anamorph.Example.Lifted using (sc; io)
open import Anamorph.Example.Machine
open import Anamorph.Flow.Frame.Slots 8 True using (inside; leafT; regionAt)
open import Anamorph.Flow.Frame.Slots.Expr 7 True using (accIdx; module AccDef)
open import Anamorph.Flow.Frame.Slots.Ints 7 True using (&&-l; le-ok)
open import Anamorph.Flow.Frame.Slots.Link.Defs 7 True using (module SlotsDefs)
open import Anamorph.Flow.Frame.Slots.Link.Out 7 True using (rwFrOf; ClosedOut)
open import Anamorph.Flow.Frame.Slots.Link.Top 7 True using (module SlotsTop)
open import Anamorph.Flow.Frame.Slots.Run 7 True using (module RunAcc)
open import Anamorph.Flow.Frame.Slots.Stmt 7 True using (module StmtAcc)
open import Anamorph.Flow.Frame.Slots.Types
open import Anamorph.Flow.Frame.Sp using (slotOff)
open import Anamorph.Flow.Target using (byAddr)
open import Anamorph.Flow.Model.RegFile using (module ModelRF)
open import Anamorph.Flow.Sem
open import Anamorph.Flow.Sem.Graph
open import Anamorph.Flow.Sem.LinkP using (module LinkP)
open import Anamorph.Flow.Sem.Prog hiding (depthOf)
open import Anamorph.IR.Eval using (module Meaning)
open import Anamorph.IR.Expr
open import Anamorph.IR.Stmt
open import Anamorph.Prim using (leI)
open import Anamorph.Prim.Names using (lookupM)
open import Anamorph.Prim.Names.Member using (In; in-here; in-there)
open import Anamorph.Word using (mod2)

sp0 : Reg
sp0 = r32 "sp0"

-- the address n above the entry stack pointer (modulo 2^32)
adr : Integer → Expr
adr n = Bin Add (RegE sp0) (Const W32 n)

ld : Integer → Expr
ld n = MemE W32 (adr n)

sv : Integer → String → Stmt
sv n m = Store (adr n) (RegE (r32 m))

mov : String → Expr → Stmt
mov m e = Assign (r32 m) e

r : String → Expr
r m = RegE (r32 m)

callS : Stmt
callS = Call (Const W32 256) (Std []) (MkArg r0 (r "r0") ∷ MkArg (MkReg "@sp" W64) (Const W64 18446744073709551608) ∷ []) (MkRes r0 r0 ∷ [])

-- what step 3 is given: -8 is the sum's slot and -4 the count's in
-- `main`, -4 the argument's in `inc`
mainS incS : Func
mainS = MkFunc 16
  ( MkBlock 16 (mov "r1" (Const W32 0) ∷ sv 4294967288 "r1" ∷ sv 4294967292 "r0" ∷ []) (TFall 32)
  ∷ MkBlock 32 (mov "r1" (ld 4294967292) ∷ []) (TIf (Rel Ne (r "r1") (Const W32 0)) 48 64)
  ∷ MkBlock 48 ( mov "r0" (ld 4294967292) ∷ callS ∷ mov "r1" (ld 4294967288) ∷ mov "r1" (Bin Add (r "r1") (r "r0")) ∷ sv 4294967288 "r1"
               ∷ mov "r0" (ld 4294967292) ∷ mov "r0" (Bin Sub (r "r0") (Const W32 1)) ∷ sv 4294967292 "r0" ∷ []) (TGoto 32)
  ∷ MkBlock 64 (mov "r0" (ld 4294967288) ∷ []) (TRet (MkArg r0 (r "r0") ∷ []))
  ∷ []) ("r0" ∷ [])
incS = MkFunc 256
  (MkBlock 256 (sv 4294967292 "r0" ∷ mov "r1" (ld 4294967292) ∷ mov "r0" (Bin Add (r "r1") (Const W32 1)) ∷ []) (TRet (MkArg r0 (r "r0") ∷ [])) ∷ []) ("r0" ∷ [])

-- ---------------------------------------------------------------------------
-- The address at a known entry stack pointer

Z : ℕ → St → Set
Z s0 σ = regs σ "sp0" ≡ + s0

ev : St → Expr → Maybe ℕ
ev σ e = Meaning.eval (mach F σ) e

-- (what an address is depends on one register)
at-z : Integer → Integer → Maybe ℕ
at-z n z = ev (st (λ _ → z) (λ _ → + 0)) (adr n)

adr-z : ∀ n {s0} σ → Z s0 σ → ev σ (adr n) ≡ at-z n (+ s0)
adr-z n σ z = cong (at-z n) z

-- ---------------------------------------------------------------------------
-- The frames: -8 and -4 of `main` from 65536, -4 of `inc` from 65528

gs16 gs256 : List Region
gs16  = MkRegion -8 W32 "s" ∷ MkRegion -4 W32 "i" ∷ []
gs256 = MkRegion -4 W32 "a" ∷ []

data S16 : Integer → Set where
  s8 : S16 4294967288
  s4 : S16 4294967292

data S256 : Integer → Set where
  a4 : S256 4294967292

-- a byte of `main`'s frame is at or above its call's base
in-frame : ∀ y → isJust (regionAt gs16 (+ y ℤ.- + 65536) (+ 1)) ≡ True → (65528 ℕ.≤ᵇ y) ≡ True
in-frame y h = [ up (-8) {65528} {"s"} refl , (λ q → ≤ᵇ-t (ℕ≤-trans (≤ᵇ⇒≤ 65528 65532 tt) (≤ᵇ⇒≤ 65532 y (t-≤ᵇ (up (-4) {65532} {"i"} refl q))))) ] (two (inside off (+ 1) (MkRegion -8 W32 "s")) _ h)
  where
    off = + y ℤ.- + 65536
    t-≤ᵇ : ∀ {b} → b ≡ True → T b
    t-≤ᵇ refl = tt
    t-tr : ∀ b → T b → b ≡ True
    t-tr True _ = refl
    ≤ᵇ-t : ∀ {m n} → m ℕ.≤ n → (m ℕ.≤ᵇ n) ≡ True
    ≤ᵇ-t p = t-tr _ (≤⇒≤ᵇ p)
    back : (+ y ℤ.- + 65536) ℤ.+ + 65536 ≡ + y
    back = trans (ℤP.+-assoc (+ y) (ℤ.- (+ 65536)) (+ 65536)) (ℤP.+-identityʳ (+ y))
    -- what is at or above an offset o is at or above 65536 + o
    up : ∀ o {m g} → o ℤ.+ + 65536 ≡ + m → inside off (+ 1) (MkRegion o W32 g) ≡ True → (m ℕ.≤ᵇ y) ≡ True
    up o {m} {g} e q = ≤ᵇ-t (ℤP.drop‿+≤+ (subst (ℤ._≤ + y) e (subst (o ℤ.+ + 65536 ℤ.≤_) back (ℤP.+-monoˡ-≤ (+ 65536) {o} {off} (le-ok {o} {off} (&&-l (leI o off) _ q))))))
    two : ∀ a b {g h : Region} → isJust (if a then HM.Just g else (if b then HM.Just h else HM.Nothing)) ≡ True → a ≡ True ⊎ b ≡ True
    two True  b     _ = inj₁ refl
    two False True  _ = inj₂ refl
    two False False ()

-- a run that does not leave its function by a jump
NoOut : Final → Set
NoOut (fOut _ _) = ⊥
NoOut _          = ⊤

module Prem (progP : List Func) (frOf : Func → HM.Maybe (List Region HT.× FrameIO))
  (closed : ∀ tv f → lookupM (+ tv) (Prog.byEntry cfg F RFof Pr E progP) ≡ HM.Just f → ClosedOut (rwFrOf sc frOf fBlocks) (Prog.byEntry cfg F RFof Pr E progP) fEntry fBlocks f)
  (push : Conv → Integer) (pointed : List Integer) (own : Integer → List (Integer HT.× W)) (isC2 : Integer → Bool) where

  module Df = SlotsDefs cfg F RFof Pr refl E progP sc frOf closed push pointed own isC2
    using (G; Site; Kof; Dof; s0g; flo; enterG; tailG; CallK; SlotAcc; NoWrapS; FrameFits; FrameDisc; baseOf; module Disc; module PP; case1; C1; ExtP; callPartD; regPartD)
  module Tp = SlotsTop cfg F RFof Pr refl E progP sc frOf closed push pointed own isC2 using (CaseC; RunC)
  open Df

  DoneT CutT : ℕ → ℕ → Set₁
  DoneT n tv = Site → ∀ {t args avs c σ σ′ ev} → done (PP.callsAt n tv) t args avs c σ σ′ ev → Set
  CutT  n tv = Site → ∀ {t args avs c σ ev} → cut (PP.callsAt n tv) t args avs c σ ev → Set

  -- -------------------------------------------------------------------------
  -- A function whose every access is at a slot of its own frame gs, from
  -- s0: the run premise of its runs, given its calls'

  module Fn (n tv : ℕ) (K D : ℕ → Bool) (fl s0 : ℕ) (r1 : C1) (DW : DoneT n tv) (DK : CutT n tv) where
    g : G
    g = K , (D , (fl , s0))

    gs = HT.fst r1

    module A = RunAcc cfg F (RFof tv) (PP.callsAt n tv) sc gs (HT.fst (HT.snd r1)) s0 (baseOf s0) D
      (λ t c xs {tv = t′} {gs′ = gs} {avs = vs} {σ = σ} dn → DW (t , c , xs) dn × (SlotAcc r1 s0 (t , c , xs) σ × (CallK tv g (t , c , xs) t′ σ gs vs c × NoWrapS r1 (t , c , xs) σ gs vs c)))
      (λ t c xs {tv = t′} {gs′ = gs} {avs = vs} {σ = σ} k → DK (t , c , xs) k × (SlotAcc r1 s0 (t , c , xs) σ × (CallK tv g (t , c , xs) t′ σ gs vs c × NoWrapS r1 (t , c , xs) σ gs vs c)))
    module B = StmtAcc cfg F (RFof tv) (PP.callsAt n tv) sc gs (HT.fst (HT.snd r1)) s0 (baseOf s0) D
      (λ t c xs {tv = t′} {gs′ = gs} {avs = vs} {σ = σ} dn → DW (t , c , xs) dn × (SlotAcc r1 s0 (t , c , xs) σ × (CallK tv g (t , c , xs) t′ σ gs vs c × NoWrapS r1 (t , c , xs) σ gs vs c)))
      (λ t c xs {tv = t′} {gs′ = gs} {avs = vs} {σ = σ} k → DK (t , c , xs) k × (SlotAcc r1 s0 (t , c , xs) σ × (CallK tv g (t , c , xs) t′ σ gs vs c × NoWrapS r1 (t , c , xs) σ gs vs c)))
    module Dc = Disc n tv g DW
    open Graph cfg F (RFof tv) (PP.callsAt n tv)
    open Run cfg F (RFof tv) (PP.callsAt n tv) using (Exec; Exec1; ExecCut; Cut1; setReg)

    module With
      -- the constants it adds to its entry stack pointer: each a slot's,
      -- in the frame and none of what must be kept
      (Slot : Integer → Set)
      (slot-acc  : ∀ {m} → Slot m → ∀ {σ} → Z s0 σ → AccDef.AccAt cfg F (RFof tv) sc gs s0 (baseOf s0) D σ W32 (adr m) (slotOff sc (adr m)))
      (slot-kept : ∀ {m} → Slot m → ∀ {x} → at-z m (+ s0) ≡ just x → ∀ i → In i (accIdx W32) → K (mod2 64 (+ x ℤ.+ + i)) ≡ False)
      -- its calls
      (IsCall : Stmt → Set)
      (call-ok : ∀ {σ s σ′ e} → IsCall s → Z s0 σ → (x : Exec1 σ s σ′ e) → Dc.DS x × ((B.AccS σ s × B.AccE x) × Z s0 σ′))
      (cut-ok  : ∀ {σ s e} → IsCall s → Z s0 σ → (x : Cut1 σ s e) → B.AccS σ s × B.AccE1 x) where

      open AccDef cfg F (RFof tv) sc gs s0 (baseOf s0) D using (Acc)

      -- its expressions and statements
      data QE : Expr → Set where
        qK : ∀ {w m} → QE (Const w m)
        qR : ∀ {x} → QE (RegE x)
        qL : ∀ {m} → Slot m → QE (ld m)
        qB : ∀ {o a b} → QE a → QE b → QE (Bin o a b)
        qN : ∀ {o a b} → QE a → QE b → QE (Rel o a b)

      data QS : Stmt → Set where
        qA : ∀ {m e} → (∀ x σ → regs (setReg (r32 m) x σ) "sp0" ≡ regs σ "sp0") → QE e → QS (mov m e)
        qS : ∀ {k m} → Slot k → QS (sv k m)
        qC : ∀ {s} → IsCall s → QS s

      data QL : List Stmt → Set where
        []  : QL []
        _∷_ : ∀ {s ss} → QS s → QL ss → QL (s ∷ ss)

      acc : ∀ {σ e} → Z s0 σ → QE e → Acc σ e
      acc z qK           = tt
      acc z qR           = tt
      acc {σ} z (qL s)   = slot-acc s {σ} z , (tt , tt)
      acc {σ} z (qB a b) = acc {σ} z a , acc {σ} z b
      acc {σ} z (qN a b) = acc {σ} z a , acc {σ} z b

      one : ∀ {σ s σ′ e} → QS s → Z s0 σ → (x : Exec1 σ s σ′ e) → Dc.DS x × ((B.AccS σ s × B.AccE x) × Z s0 σ′)
      one (qA keep e)   z (RunCore.xAssign {σ = σ} {v = v} h fr) = tt , ((acc {σ} z e , tt) , trans (keep v σ) z)
      one (qS {k} sl)   z (RunCore.xStore {σ = σ} ha he)         = slot-kept sl (trans (sym (adr-z k σ z)) ha) , ((((slot-acc sl {σ} z) , ((tt , tt) , tt)) , tt) , z)
      one (qC c)        z x                              = call-ok c z x

      all1 : ∀ {σ ss σ′ e} → QL ss → Z s0 σ → (x : Exec σ ss σ′ e) → Dc.DX x × (A.AccX x × Z s0 σ′)
      all1 []       z RunCore.xNil         = tt , (tt , z)
      all1 (q ∷ qs) z (RunCore.xCons x xs) =
        let (d , ((a , w) , z′)) = one q z x ; (ds , (as , z″)) = all1 qs z′ xs in (d , ds) , ((a , (w , as)) , z″)

      cut1 : ∀ {σ s e} → QS s → Z s0 σ → (x : Cut1 σ s e) → B.AccS σ s × B.AccE1 x
      cut1 (qC c) z x = cut-ok c z x

      cuts : ∀ {σ ss e} → QL ss → Z s0 σ → (x : ExecCut σ ss e) → Dc.DC x × A.AccC x
      cuts (q ∷ qs) z (RunCore.cHere k)     = tt , cut1 q z k
      cuts (q ∷ qs) z (RunCore.cThere x xs) =
        let (d , ((a , w) , z′)) = one q z x ; (ds , as) = cuts qs z′ xs in (d , ds) , (a , (w , as))

      -- its blocks: where each goes is one of them
      module Blocks (bs : List Block) (At : Integer → Set) where
        To : Next → Set
        To (goTo a) = At a
        To _        = ⊤

        QB : Block → Set
        QB b = QL (bStmts b) × ((∀ σ → A.AccT σ (leafT sc (fiLeaves (HT.fst (HT.snd r1))) (bTerm b))) × (∀ {σ nx} → Go σ (bTerm b) nx → To nx))

        module Rn (there : ∀ {a} → At a → lookupM a (byAddr bs) ≡ HM.Nothing → ⊥)
                  (find  : ∀ {a b} → At a → lookupM a (byAddr bs) ≡ HM.Just b → QB b) where
          mutual
            run : ∀ {a σ e fin} → At a → Z s0 σ → (x : Runs bs a σ e fin) → Dc.DBlocks.DR bs x × (A.BlocksA.AccR bs x × NoOut fin)
            run i z GraphCore.rCut          = tt , (tt , tt)
            run i z (GraphCore.rStop h x)   = let (d , (a , _)) = all1 (proj₁ (find i h)) z x in d , (a , tt)
            run i z (GraphCore.rStopIn h c) = let (d , a) = cuts (proj₁ (find i h)) z c in d , (a , tt)
            run i z (GraphCore.rOut h)      = ⊥-elim (there i h)
            run i z (GraphCore.rBlock {σ′ = σ′} h x go th) =
              let (qs , (qt , to)) = find i h ; (d , (a , z′)) = all1 qs z x ; (dt , (at , no)) = then′ (to go) z′ th in
              (d , dt) , ((a , (qt σ′ , at)) , no)

            then′ : ∀ {nx σ e fin} → To nx → Z s0 σ → (x : Then bs nx σ e fin) → Dc.DBlocks.DTh bs x × (A.BlocksA.AccTh bs x × NoOut fin)
            then′ i z (GraphCore.tTo r) = run i z r
            then′ i z GraphCore.tRet    = tt , (tt , tt)
            then′ i z GraphCore.tEnd    = tt , (tt , tt)

  -- -------------------------------------------------------------------------
  -- The two functions, where step 3 takes both

  module Two (lk16 : lookupM (+ 16) PP.byEntry ≡ HM.Just mainS) (lk256 : lookupM (+ 256) PP.byEntry ≡ HM.Just incS) (us16 us256 : List Block)
    (c0 : case1 0 ≡ HM.Nothing) (c16 : case1 16 ≡ HM.Just (gs16 HT., (io HT., us16))) (c256 : case1 256 ≡ HM.Just (gs256 HT., (io HT., us256))) where

    no-tv : ∀ {A : Set} {m : HM.Maybe Func} {f} → m ≡ HM.Just f → m ≡ HM.Nothing → A
    no-tv refl ()

    same-f : ∀ {m : HM.Maybe Func} {f f′} → m ≡ HM.Just f → m ≡ HM.Just f′ → f ≡ f′
    same-f refl refl = refl

    -- the case of step 3's choice, from its value
    to-case : ∀ {n tv g DW DK bs a σ e fin} (x : Graph.Runs cfg F (RFof tv) (PP.callsAt n tv) bs a σ e fin) {r1}
            → (∀ q → Tp.CaseC n tv g DW DK (HM.Just r1) q x) → ∀ m (q : case1 tv ≡ m) → m ≡ HM.Just r1 → Tp.CaseC n tv g DW DK m q x
    to-case x h ._ q refl = h q

    -- what is below a bound is not kept, where what is kept is at or above
    below : ∀ {K : ℕ → Bool} {b} → (∀ y → K y ≡ True → (b ℕ.≤ᵇ y) ≡ True) → ∀ y → (b ℕ.≤ᵇ y) ≡ False → K y ≡ False
    below {K} h y e = go (K y) refl
      where
        tf : ∀ {x} → x ≡ True → x ≡ False → ⊥
        tf refl ()
        go : ∀ k → K y ≡ k → K y ≡ False
        go True  q = ⊥-elim (tf (h y q) e)
        go False q = q

    -- ---- inc
    module Inc (n : ℕ) (K D : ℕ → Bool) (hK : ∀ y → K y ≡ True → (65528 ℕ.≤ᵇ y) ≡ True) (DW : DoneT n 256) (DK : CutT n 256) where
      module I = Fn n 256 K D 65528 65528 (gs256 HT., (io HT., us256)) DW DK

      acc4 : ∀ {m} → S256 m → ∀ {σ} → Z 65528 σ → AccDef.AccAt cfg F (RFof 256) sc gs256 65528 (baseOf 65528) D σ W32 (adr m) (slotOff sc (adr m))
      acc4 a4 {σ} z = 65524 , (adr-z 4294967292 σ z , (refl , (≤ᵇ⇒≤ 65528 (2 ℕ.^ 64) tt , λ ())))

      kept4 : ∀ {m} → S256 m → ∀ {x} → at-z m (+ 65528) ≡ just x → ∀ i → In i (accIdx W32) → K (mod2 64 (+ x ℤ.+ + i)) ≡ False
      kept4 a4 refl ._ in-here                                  = below hK 65524 refl
      kept4 a4 refl ._ (in-there in-here)                       = below hK 65525 refl
      kept4 a4 refl ._ (in-there (in-there in-here))            = below hK 65526 refl
      kept4 a4 refl ._ (in-there (in-there (in-there in-here))) = below hK 65527 refl
      kept4 a4 refl i  (in-there (in-there (in-there (in-there ()))))

      module Q = I.With S256 acc4 kept4 (λ _ → ⊥) (λ ()) (λ ())

      data At : Integer → Set where
        i256 : At 256

      module B = Q.Blocks (fBlocks incS) At

      there : ∀ {a} → At a → lookupM a (byAddr (fBlocks incS)) ≡ HM.Nothing → ⊥
      there i256 ()

      find : ∀ {a b} → At a → lookupM a (byAddr (fBlocks incS)) ≡ HM.Just b → B.QB b
      find i256 refl = (Q.qS a4 Q.∷ (Q.qA (λ _ _ → refl) (Q.qL a4) Q.∷ (Q.qA (λ _ _ → refl) (Q.qB Q.qR Q.qK) Q.∷ Q.[])))
                     , ((λ _ → tt , tt) , λ { GraphCore.gRet → tt })

      module R = B.Rn there find

      fits : FrameFits 65528 gs256
      fits = (λ { _ in-here → refl ; _ (in-there ()) }) , (λ { _ in-here → ≤ᵇ⇒≤ 65528 (2 ℕ.^ 64) tt ; _ (in-there ()) })

      disc : FrameDisc 65528 65528 gs256
      disc = (λ { _ in-here _ → ≤ᵇ⇒≤ 65528 65528 tt ; _ (in-there ()) _ }) , (λ { _ in-here → ≤ᵇ⇒≤ 65528 (2 ℕ.^ 32) tt ; _ (in-there ()) })

      runI : ∀ {σ e fin} → Z 65528 σ → (x : Graph.Runs cfg F (RFof 256) (PP.callsAt n 256) (fBlocks incS) (+ 256) σ e fin)
           → Tp.RunC n 256 (K , (D , (65528 , 65528))) DW DK x × NoOut fin
      runI z x = let (d , (a , no)) = R.run i256 z x in
        (d , to-case x (λ _ → fits , (disc , a)) (case1 256) refl c256) , no

      -- of an index whose floor and entry stack pointer are these
      runI′ : ∀ {fl s0 σ e fin} → fl ≡ 65528 → s0 ≡ 65528 → Z 65528 σ → (x : Graph.Runs cfg F (RFof 256) (PP.callsAt n 256) (fBlocks incS) (+ 256) σ e fin)
            → Tp.RunC n 256 (K , (D , (fl , s0))) DW DK x × NoOut fin
      runI′ refl refl = runI

    -- ---- main
    d8 : ℕ
    d8 = 18446744073709551608

    argsC : List Reg
    argsC = r0 ∷ MkReg "@sp" W64 ∷ []

    siteC : Site
    siteC = Const W32 256 , (Std [] , MkArg r0 (r "r0") ∷ MkArg (MkReg "@sp" W64) (Const W64 (+ d8)) ∷ [])

    -- what its call must keep is its own frame, at or above the call's base
    keeps : ∀ {K : ℕ → Bool} → (∀ y → K y ≡ False) → ∀ y → (K y || callPartD 16 65536 siteC y) ≡ True → (65528 ℕ.≤ᵇ y) ≡ True
    keeps {K} hK y h = in-frame y (&&-l (isJust (regionAt gs16 (+ y ℤ.- + 65536) (+ 1))) _
      (trans (sym (trans (cong (_|| callPartD 16 65536 siteC y) (hK y)) (cong (HM.maybe False (λ r1 → Df.regPartD (HT.fst r1) (HT.fst (HT.snd r1)) 65536 siteC y)) c16))) h))

    module Main (n : ℕ) (K D : ℕ → Bool) (hK : ∀ y → K y ≡ False) (DW : DoneT n 16) (DK : CutT n 16)
      (dw : ∀ {a σ σ′ e} → Z 65536 σ → (d : done (PP.callsAt n 16) 256 argsC (a ∷ d8 ∷ []) (Std []) σ σ′ e) → DW siteC d × Z 65536 σ′)
      (dk : ∀ {a σ e} → Z 65536 σ → (k : cut (PP.callsAt n 16) 256 argsC (a ∷ d8 ∷ []) (Std []) σ e) → DK siteC k) where
      module M = Fn n 16 K D 65536 65536 (gs16 HT., (io HT., us16)) DW DK

      acc2 : ∀ {m} → S16 m → ∀ {σ} → Z 65536 σ → AccDef.AccAt cfg F (RFof 16) sc gs16 65536 (baseOf 65536) D σ W32 (adr m) (slotOff sc (adr m))
      acc2 s8 {σ} z = 65528 , (adr-z 4294967288 σ z , (refl , (≤ᵇ⇒≤ 65532 (2 ℕ.^ 64) tt , λ ())))
      acc2 s4 {σ} z = 65532 , (adr-z 4294967292 σ z , (refl , (≤ᵇ⇒≤ 65536 (2 ℕ.^ 64) tt , λ ())))

      callK : ∀ {a σ} → Z 65536 σ → CallK 16 M.g siteC 256 σ argsC (a ∷ d8 ∷ []) (Std [])
      callK {a} {σ} z = (λ y h → subst (λ b → (mod2 32 (b ℤ.+ s64 d8) ℕ.≤ᵇ y) ≡ True) (sym z) (keeps hK y h)) , (λ y h → refl)

      module Q = M.With S16 acc2 (λ _ _ _ _ → hK _) (_≡ callS)
        (λ { refl z (RunCore.xCall {σ = σ} refl refl dn w) → let (q , z′) = dw z dn in
               (callK {mod2 32 (regs σ "r0")} {σ} z , q) , (((tt , ((tt , (tt , tt)) , (_ , refl))) , (q , ((λ { _ refl _ () }) , (callK {mod2 32 (regs σ "r0")} {σ} z , (λ { _ refl _ () }))))) , z′) })
        (λ { refl z (RunCore.xCallCut {σ = σ} refl refl k) →
               (tt , ((tt , (tt , tt)) , (_ , refl))) , (dk z k , ((λ { _ refl _ () }) , (callK {mod2 32 (regs σ "r0")} {σ} z , (λ { _ refl _ () })))) })

      data At : Integer → Set where
        i16 : At 16
        i32 : At 32
        i48 : At 48
        i64 : At 64

      module B = Q.Blocks (fBlocks mainS) At

      there : ∀ {a} → At a → lookupM a (byAddr (fBlocks mainS)) ≡ HM.Nothing → ⊥
      there i16 ()
      there i32 ()
      there i48 ()
      there i64 ()

      find : ∀ {a b} → At a → lookupM a (byAddr (fBlocks mainS)) ≡ HM.Just b → B.QB b
      find i16 refl = (Q.qA (λ _ _ → refl) Q.qK Q.∷ (Q.qS s8 Q.∷ (Q.qS s4 Q.∷ Q.[]))) , ((λ _ → tt) , λ { GraphCore.gFall → i32 })
      find i32 refl = (Q.qA (λ _ _ → refl) (Q.qL s4) Q.∷ Q.[]) , ((λ _ → (tt , tt) , tt) , λ { (GraphCore.gIfT _) → i48 ; (GraphCore.gIfF _) → i64 })
      find i48 refl =
        (Q.qA (λ _ _ → refl) (Q.qL s4) Q.∷ (Q.qC refl Q.∷ (Q.qA (λ _ _ → refl) (Q.qL s8) Q.∷ (Q.qA (λ _ _ → refl) (Q.qB Q.qR Q.qR) Q.∷ (Q.qS s8 Q.∷
          (Q.qA (λ _ _ → refl) (Q.qL s4) Q.∷ (Q.qA (λ _ _ → refl) (Q.qB Q.qR Q.qK) Q.∷ (Q.qS s4 Q.∷ Q.[]))))))))
        , ((λ _ → tt) , λ { GraphCore.gGoto → i32 })
      find i64 refl = (Q.qA (λ _ _ → refl) (Q.qL s8) Q.∷ Q.[]) , ((λ _ → tt , tt) , λ { GraphCore.gRet → tt })

      module R = B.Rn there find

      fits : FrameFits 65536 gs16
      fits = (λ { _ in-here → refl ; _ (in-there in-here) → refl ; _ (in-there (in-there ())) })
           , (λ { _ in-here → ≤ᵇ⇒≤ 65532 (2 ℕ.^ 64) tt ; _ (in-there in-here) → ≤ᵇ⇒≤ 65536 (2 ℕ.^ 64) tt ; _ (in-there (in-there ())) })

      disc : FrameDisc 65536 65536 gs16
      disc = (λ { _ in-here _ → ≤ᵇ⇒≤ 65532 65536 tt ; _ (in-there in-here) _ → ≤ᵇ⇒≤ 65536 65536 tt ; _ (in-there (in-there ())) _ })
           , (λ { _ in-here → ≤ᵇ⇒≤ 65532 (2 ℕ.^ 32) tt ; _ (in-there in-here) → ≤ᵇ⇒≤ 65536 (2 ℕ.^ 32) tt ; _ (in-there (in-there ())) })

      runM : ∀ {fl s0 σ e fin} → fl ≡ 65536 → s0 ≡ 65536 → Z 65536 σ → (x : Graph.Runs cfg F (RFof 16) (PP.callsAt n 16) (fBlocks mainS) (+ 16) σ e fin)
           → Tp.RunC n 16 (K , (D , (fl , s0))) DW DK x × NoOut fin
      runM refl refl z x = let (d , (a , no)) = R.run i16 z x in
        (d , to-case x (λ _ → fits , (disc , a)) (case1 16) refl c16) , no
