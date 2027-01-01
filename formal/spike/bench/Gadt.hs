-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds, GADTs, KindSignatures, TypeFamilies, TypeOperators,
             ConstraintKinds, ScopedTypeVariables, TypeApplications,
             RankNTypes #-}
-- | Today's shape, cut down to the constructors the spike has
-- (core/Disasm/IR/Typed.hs): the width in the type, strict fields.
module Gadt where

import           Data.Type.Equality ((:~:)(Refl))

data W = W1 | W8 | W16 | W32 | W64

data SW (w :: W) where
  SW1 :: SW 'W1
  SW8 :: SW 'W8
  SW16 :: SW 'W16
  SW32 :: SW 'W32
  SW64 :: SW 'W64

class KnownW (w :: W) where sw :: SW w
instance KnownW 'W1 where sw = SW1
instance KnownW 'W8 where sw = SW8
instance KnownW 'W16 where sw = SW16
instance KnownW 'W32 where sw = SW32
instance KnownW 'W64 where sw = SW64

withKnown :: SW w -> (KnownW w => r) -> r
withKnown w k = case w of { SW1 -> k; SW8 -> k; SW16 -> k; SW32 -> k; SW64 -> k }

bitsW :: SW w -> Int
bitsW w = case w of { SW1 -> 1; SW8 -> 8; SW16 -> 16; SW32 -> 32; SW64 -> 64 }

type family Lt (a :: W) (b :: W) :: Bool where
  Lt 'W1 'W8 = 'True
  Lt 'W1 'W16 = 'True
  Lt 'W1 'W32 = 'True
  Lt 'W1 'W64 = 'True
  Lt 'W8 'W16 = 'True
  Lt 'W8 'W32 = 'True
  Lt 'W8 'W64 = 'True
  Lt 'W16 'W32 = 'True
  Lt 'W16 'W64 = 'True
  Lt 'W32 'W64 = 'True
  Lt a b = 'False
type a <: b = Lt a b ~ 'True

data Narrower (a :: W) (b :: W) where
  Narrower :: (a <: b) => Narrower a b

narrower :: SW a -> SW b -> Maybe (Narrower a b)
narrower a b = case (a, b) of
  (SW1, SW8) -> Just Narrower
  (SW1, SW16) -> Just Narrower
  (SW1, SW32) -> Just Narrower
  (SW1, SW64) -> Just Narrower
  (SW8, SW16) -> Just Narrower
  (SW8, SW32) -> Just Narrower
  (SW8, SW64) -> Just Narrower
  (SW16, SW32) -> Just Narrower
  (SW16, SW64) -> Just Narrower
  (SW32, SW64) -> Just Narrower
  _ -> Nothing

same :: SW a -> SW b -> Maybe (a :~: b)
same a b = case (a, b) of
  (SW1, SW1) -> Just Refl
  (SW8, SW8) -> Just Refl
  (SW16, SW16) -> Just Refl
  (SW32, SW32) -> Just Refl
  (SW64, SW64) -> Just Refl
  _ -> Nothing

data Reg (w :: W) = Reg { regName :: !String, regW :: !(SW w) }

data BinOp = Add | Sub | Mul | And | Or | Xor

data Expr (w :: W) where
  Const :: KnownW w => !Integer -> Expr w
  RegE  :: !(Reg w) -> Expr w
  MemE  :: KnownW w => !(Expr a) -> Expr w
  Bin   :: !BinOp -> !(Expr w) -> !(Expr w) -> Expr w
  ZExt  :: (KnownW w, v <: w) => !(Expr v) -> Expr w
  SExt  :: (KnownW w, v <: w) => !(Expr v) -> Expr w
  Trunc :: (KnownW w, w <: v) => !(Expr v) -> Expr w
  Sel   :: !(Expr 'W1) -> !(Expr w) -> !(Expr w) -> Expr w
  Unk   :: KnownW w => !String -> Expr w

widthOf :: Expr w -> SW w
widthOf e = case e of
  Const _ -> sw
  RegE r -> regW r
  MemE _ -> sw
  Bin _ a _ -> widthOf a
  ZExt _ -> sw
  SExt _ -> sw
  Trunc _ -> sw
  Sel _ a _ -> widthOf a
  Unk _ -> sw

zextTo :: SW v -> Expr w -> Maybe (Expr v)
zextTo v e = case same (widthOf e) v of
  Just Refl -> Just e
  Nothing -> case narrower (widthOf e) v of
    Just Narrower -> Just (withKnown v (ZExt e))
    Nothing -> Nothing

-- | The rule, as Simplify.hs has it, at the root.
zextTwice :: Expr w -> Expr w
zextTwice e = case e of
  ZExt (ZExt x) | Just y <- zextTo (widthOf e) x -> y
  _ -> e

-- | Bottom-up, as mapExpr.
mapExpr :: (forall v. Expr v -> Expr v) -> Expr w -> Expr w
mapExpr f = go
  where
    go :: Expr v -> Expr v
    go e = f $ case e of
      MemE a -> MemE (go a)
      Bin o a b -> Bin o (go a) (go b)
      ZExt a -> ZExt (go a)
      SExt a -> SExt (go a)
      Trunc a -> Trunc (go a)
      Sel c a b -> Sel (go c) (go a) (go b)
      _ -> e

-- | A sum over every node, to force the whole tree.
weigh :: Expr w -> Int
weigh e = bitsW (widthOf e) + case e of
  Const k -> fromInteger k
  RegE r -> length (regName r)
  MemE a -> weigh a
  Bin _ a b -> weigh a + weigh b
  ZExt a -> weigh a
  SExt a -> weigh a
  Trunc a -> weigh a
  Sel c a b -> weigh c + weigh a + weigh b
  Unk s -> length s
