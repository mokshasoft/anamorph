-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- Plan 0.16, section 0: the typed IR through agda2hs.
--
-- agda2hs 1.4 refuses indexed datatypes ("Not supported: indexed
-- datatypes"), so `Expr w` cannot come out as a GADT. This is the second
-- shape the plan names: the width is a value in the nodes that fix it, and
-- "e has width w" is a relation beside the type (_∶_), erased, which the
-- proofs carry and the compiled code never sees.
--
-- Only the definitions marked COMPILE go to Haskell; the relation and the
-- proofs stay here.
module Spike.Expr where

open import Haskell.Prelude

-- ---------------------------------------------------------------------------
-- Widths

data W : Set where
  W1 W8 W16 W32 W64 : W
{-# COMPILE AGDA2HS W deriving (Eq, Show) #-}

bitsW : W → Int
bitsW W1  = 1
bitsW W8  = 8
bitsW W16 = 16
bitsW W32 = 32
bitsW W64 = 64
{-# COMPILE AGDA2HS bitsW #-}

-- | The same width.
eqW : W → W → Bool
eqW W1  W1  = True
eqW W8  W8  = True
eqW W16 W16 = True
eqW W32 W32 = True
eqW W64 W64 = True
eqW _   _   = False
{-# COMPILE AGDA2HS eqW #-}

-- | Strictly narrower: the run-time test (today's `narrower`).
ltW : W → W → Bool
ltW W1  W8  = True
ltW W1  W16 = True
ltW W1  W32 = True
ltW W1  W64 = True
ltW W8  W16 = True
ltW W8  W32 = True
ltW W8  W64 = True
ltW W16 W32 = True
ltW W16 W64 = True
ltW W32 W64 = True
ltW _   _   = False
{-# COMPILE AGDA2HS ltW #-}

-- | Strictly narrower: the fact the proofs use (today's type family `Lt`).
data _<W_ : W → W → Set where
  1<8   : W1  <W W8
  1<16  : W1  <W W16
  1<32  : W1  <W W32
  1<64  : W1  <W W64
  8<16  : W8  <W W16
  8<32  : W8  <W W32
  8<64  : W8  <W W64
  16<32 : W16 <W W32
  16<64 : W16 <W W64
  32<64 : W32 <W W64

-- ---------------------------------------------------------------------------
-- Registers and expressions

record Reg : Set where
  no-eta-equality
  constructor MkReg
  field
    regName : String
    regW    : W
open Reg public
{-# COMPILE AGDA2HS Reg #-}

data BinOp : Set where
  Add Sub Mul And Or Xor : BinOp
{-# COMPILE AGDA2HS BinOp deriving (Eq, Show) #-}

-- | The width is a field only where no operand fixes it: a constant, a
-- load, a widening or narrowing, a hole.
data Expr : Set where
  Const : W → Integer → Expr
  RegE  : Reg → Expr
  MemE  : W → Expr → Expr
  Bin   : BinOp → Expr → Expr → Expr
  ZExt  : W → Expr → Expr
  SExt  : W → Expr → Expr
  Trunc : W → Expr → Expr
  Sel   : Expr → Expr → Expr → Expr
  Unk   : W → String → Expr
{-# COMPILE AGDA2HS Expr #-}

widthOf : Expr → W
widthOf (Const w _) = w
widthOf (RegE r)    = regW r
widthOf (MemE w _)  = w
widthOf (Bin _ a _) = widthOf a
widthOf (ZExt w _)  = w
widthOf (SExt w _)  = w
widthOf (Trunc w _) = w
widthOf (Sel _ a _) = widthOf a
widthOf (Unk w _)   = w
{-# COMPILE AGDA2HS widthOf #-}

-- | e has width w: what today's GADT index says, as a relation.
data _∶_ : Expr → W → Set where
  tConst : ∀ {w k} → Const w k ∶ w
  tReg   : ∀ {r} → RegE r ∶ regW r
  tMem   : ∀ {w a u} → a ∶ u → MemE w a ∶ w
  tBin   : ∀ {o a b w} → a ∶ w → b ∶ w → Bin o a b ∶ w
  tZExt  : ∀ {w v a} → v <W w → a ∶ v → ZExt w a ∶ w
  tSExt  : ∀ {w v a} → v <W w → a ∶ v → SExt w a ∶ w
  tTrunc : ∀ {w v a} → w <W v → a ∶ v → Trunc w a ∶ w
  tSel   : ∀ {c a b w} → c ∶ W1 → a ∶ w → b ∶ w → Sel c a b ∶ w
  tUnk   : ∀ {w s} → Unk w s ∶ w

-- ---------------------------------------------------------------------------
-- The rule: zero-extending twice is zero-extending once
-- (core/Disasm/IR/Typed/Simplify.hs, `ZExt x | Just y <- zextTo w x -> y`)

-- | Today's `zextTo`: keep, widen, or nothing if x is wider.
zextTo : W → Expr → Maybe Expr
zextTo w x =
  if eqW (widthOf x) w then Just x
  else if ltW (widthOf x) w then Just (ZExt w x)
  else Nothing
{-# COMPILE AGDA2HS zextTo #-}

-- | One step of the rule at the root.
zextTwice : Expr → Expr
zextTwice (ZExt w (ZExt v x)) = maybe (ZExt w (ZExt v x)) id (zextTo w x)
zextTwice e = e
{-# COMPILE AGDA2HS zextTwice #-}

-- ---------------------------------------------------------------------------
-- Meaning: enough of the evaluator for the rule (Eval.hs: ZExt keeps the
-- value; a hole has none). Not compiled: the spike asks whether proof and
-- extraction meet on zextTwice, not on the evaluator.

Env : Set
Env = Reg → Maybe Integer

eval : Env → Expr → Maybe Integer
eval ρ (Const _ k)  = Just k
eval ρ (RegE r)     = ρ r
eval ρ (MemE _ _)   = Nothing
eval ρ (Bin _ _ _)  = Nothing
eval ρ (ZExt _ a)   = eval ρ a
eval ρ (SExt _ _)   = Nothing
eval ρ (Trunc _ _)  = Nothing
eval ρ (Sel _ _ _)  = Nothing
eval ρ (Unk _ _)    = Nothing

-- ---------------------------------------------------------------------------
-- Proofs

<W-trans : ∀ {a b c} → a <W b → b <W c → a <W c
<W-trans 1<8   8<16  = 1<16
<W-trans 1<8   8<32  = 1<32
<W-trans 1<8   8<64  = 1<64
<W-trans 1<16  16<32 = 1<32
<W-trans 1<16  16<64 = 1<64
<W-trans 1<32  32<64 = 1<64
<W-trans 8<16  16<32 = 8<32
<W-trans 8<16  16<64 = 8<64
<W-trans 8<32  32<64 = 8<64
<W-trans 16<32 32<64 = 16<64

-- The width field the code reads is the width the relation says.
widthOf-sound : ∀ {e w} → e ∶ w → widthOf e ≡ w
widthOf-sound tConst         = refl
widthOf-sound tReg           = refl
widthOf-sound (tMem _)       = refl
widthOf-sound (tBin ta _)    = widthOf-sound ta
widthOf-sound (tZExt _ _)    = refl
widthOf-sound (tSExt _ _)    = refl
widthOf-sound (tTrunc _ _)   = refl
widthOf-sound (tSel _ ta _)  = widthOf-sound ta
widthOf-sound tUnk           = refl

-- The run-time tests agree with the facts.
eqW-sound : ∀ a b → eqW a b ≡ True → a ≡ b
eqW-sound W1  W1  _ = refl
eqW-sound W8  W8  _ = refl
eqW-sound W16 W16 _ = refl
eqW-sound W32 W32 _ = refl
eqW-sound W64 W64 _ = refl
eqW-sound W1  W8  ()
eqW-sound W1  W16 ()
eqW-sound W1  W32 ()
eqW-sound W1  W64 ()
eqW-sound W8  W1  ()
eqW-sound W8  W16 ()
eqW-sound W8  W32 ()
eqW-sound W8  W64 ()
eqW-sound W16 W1  ()
eqW-sound W16 W8  ()
eqW-sound W16 W32 ()
eqW-sound W16 W64 ()
eqW-sound W32 W1  ()
eqW-sound W32 W8  ()
eqW-sound W32 W16 ()
eqW-sound W32 W64 ()
eqW-sound W64 W1  ()
eqW-sound W64 W8  ()
eqW-sound W64 W16 ()
eqW-sound W64 W32 ()

ltW-sound : ∀ a b → ltW a b ≡ True → a <W b
ltW-sound W1  W8  _ = 1<8
ltW-sound W1  W16 _ = 1<16
ltW-sound W1  W32 _ = 1<32
ltW-sound W1  W64 _ = 1<64
ltW-sound W8  W16 _ = 8<16
ltW-sound W8  W32 _ = 8<32
ltW-sound W8  W64 _ = 8<64
ltW-sound W16 W32 _ = 16<32
ltW-sound W16 W64 _ = 16<64
ltW-sound W32 W64 _ = 32<64
ltW-sound W1  W1  ()
ltW-sound W8  W1  ()
ltW-sound W8  W8  ()
ltW-sound W16 W1  ()
ltW-sound W16 W8  ()
ltW-sound W16 W16 ()
ltW-sound W32 W1  ()
ltW-sound W32 W8  ()
ltW-sound W32 W16 ()
ltW-sound W32 W32 ()
ltW-sound W64 W1  ()
ltW-sound W64 W8  ()
ltW-sound W64 W16 ()
ltW-sound W64 W32 ()
ltW-sound W64 W64 ()

-- zextTo gives an expression of the asked width, when it gives one.
zextTo-typed : ∀ {x u w y} → x ∶ u → zextTo w x ≡ Just y → y ∶ w
zextTo-typed {x} {u} {w} tx eq
  with eqW (widthOf x) w in e1
... | True with refl ← eq
           with refl ← eqW-sound (widthOf x) w e1
           with refl ← widthOf-sound tx = tx
... | False with ltW (widthOf x) w in e2
...   | True with refl ← eq
                 with refl ← widthOf-sound tx = tZExt (ltW-sound _ _ e2) tx
...   | False with () ← eq

-- What zextTo gives has x's value.
zextTo-eval : ∀ ρ {w x y} → zextTo w x ≡ Just y → eval ρ y ≡ eval ρ x
zextTo-eval ρ {w} {x} eq with eqW (widthOf x) w
... | True with refl ← eq = refl
... | False with ltW (widthOf x) w
...   | True with refl ← eq = refl
...   | False with () ← eq

-- The rule keeps the width: at every width, a well-typed expression stays
-- well typed at the same width.
zextTwice-typed : ∀ {e w} → e ∶ w → zextTwice e ∶ w
zextTwice-typed {ZExt w (ZExt v x)} t@(tZExt _ (tZExt _ tx))
  with zextTo w x in eq
... | Just y  = zextTo-typed tx eq
... | Nothing = t
zextTwice-typed {Const _ _} t = t
zextTwice-typed {RegE _} t = t
zextTwice-typed {MemE _ _} t = t
zextTwice-typed {Bin _ _ _} t = t
zextTwice-typed {ZExt _ (Const _ _)} t = t
zextTwice-typed {ZExt _ (RegE _)} t = t
zextTwice-typed {ZExt _ (MemE _ _)} t = t
zextTwice-typed {ZExt _ (Bin _ _ _)} t = t
zextTwice-typed {ZExt _ (SExt _ _)} t = t
zextTwice-typed {ZExt _ (Trunc _ _)} t = t
zextTwice-typed {ZExt _ (Sel _ _ _)} t = t
zextTwice-typed {ZExt _ (Unk _ _)} t = t
zextTwice-typed {SExt _ _} t = t
zextTwice-typed {Trunc _ _} t = t
zextTwice-typed {Sel _ _ _} t = t
zextTwice-typed {Unk _ _} t = t

-- The rule keeps the value, in every environment.
zextTwice-eval : ∀ ρ e → eval ρ (zextTwice e) ≡ eval ρ e
zextTwice-eval ρ (ZExt w (ZExt v x)) with zextTo w x in eq
... | Just y  = zextTo-eval ρ {w} {x} eq
... | Nothing = refl
zextTwice-eval ρ (Const _ _) = refl
zextTwice-eval ρ (RegE _) = refl
zextTwice-eval ρ (MemE _ _) = refl
zextTwice-eval ρ (Bin _ _ _) = refl
zextTwice-eval ρ (ZExt _ (Const _ _)) = refl
zextTwice-eval ρ (ZExt _ (RegE _)) = refl
zextTwice-eval ρ (ZExt _ (MemE _ _)) = refl
zextTwice-eval ρ (ZExt _ (Bin _ _ _)) = refl
zextTwice-eval ρ (ZExt _ (SExt _ _)) = refl
zextTwice-eval ρ (ZExt _ (Trunc _ _)) = refl
zextTwice-eval ρ (ZExt _ (Sel _ _ _)) = refl
zextTwice-eval ρ (ZExt _ (Unk _ _)) = refl
zextTwice-eval ρ (SExt _ _) = refl
zextTwice-eval ρ (Trunc _ _) = refl
zextTwice-eval ρ (Sel _ _ _) = refl
zextTwice-eval ρ (Unk _ _) = refl
