-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | What an address looks like: a fixed one plus an index (an array), a
-- variable plus a constant (a pointer to a struct), a variable plus an
-- index. And which reads are not only for their value.
module Disasm.Decompile.Access
  ( addrSum
  , arrayAccess
  , elementIndex
  , indexedAccess
  , stridedAccess
  , pointerBase
  , loadedBase
  , pointerOf
  , ioRead
  , universeE
  ) where

import           Data.Maybe (isNothing)
import           Disasm.Decompile.Expr (regsOf)
import           Disasm.IR
  ( BinOp(Add, And, Mul, Shl, Sub)
  , Expr(Bin, Const, MemE, RegE, Sel, Un)
  , MemSym(MemVar)
  , RegModel(rmAddrBits, rmMemSym)
  , unitsIn
  )

-- | An address as a sum: its terms and its constant part, modulo the
-- CPU's address size (masks that keep every address bit drop out).
addrSum :: RegModel -> Expr -> ([Expr], Integer)
addrSum rm a0 = let (ts, k) = go a0 in (ts, k `mod` size)
  where
    size = 2 ^ rmAddrBits rm :: Integer
    go a = case a of
      Const k   -> ([], k)
      Bin Add x y -> let { (s, j) = go x; (t, k) = go y } in (s ++ t, j + k)
      Bin Sub x (Const k) -> let (s, j) = go x in (s, j - k)
      Bin And x (Const m) | m `mod` size == size - 1 -> go x
      _         -> ([a], 0)

-- | An access to an array at a fixed address: the address of element 0 and
-- the index, when the variable part of the address is a whole number of
-- elements. (A small constant is an offset from a pointer, not an array's
-- address: RAM starts at 0 on some chips.)
--
-- It prints as @arr_8000[i]@, where @arr_8000@ is a macro for the address
-- as a pointer. Declaring an @extern@ array instead would be wrong C: a
-- compiler takes it for an object apart from every other global, and the
-- same memory is also accessed under other names (@arr_8000[0x50]@ is
-- @g_8050@).
arrayAccess :: RegModel -> Int -> Expr -> Int -> Maybe (Integer, Expr)
arrayAccess rm unitBits a n
  | k >= 0x1000, not (null ts), "sp0" `notElem` regsOf a, n >= unitBits, r == 0, k `mod` size == 0
  , Just (MemVar _) <- rmMemSym rm k n
  , Just is <- mapM element ts = Just (k, total [ i | i <- is, i /= Const 0 ])
  | otherwise = Nothing
  where
    (ts, k) = addrSum rm a
    (size, r) = toInteger n `divMod` toInteger unitBits
    element = elementIndex size
    total is = if null is then Const 0 else foldl1 (Bin Add) is

-- | A term of an address, in elements of that size.
elementIndex :: Integer -> Expr -> Maybe Expr
elementIndex size t
  | size == 1 = Just (case t of { Bin Mul x (Const 1) -> x; _ -> t })
  | otherwise = case t of
      Bin Shl x (Const c) | c >= 0, c < 32, Just j <- over (2 ^ c) -> Just (times x j)
      Bin Mul x (Const c) | Just j <- over c -> Just (times x j)
      Bin Mul (Const c) x | Just j <- over c -> Just (times x j)
      _ -> Nothing
  where
    over c = case c `divMod` size of { (j, 0) | c > 0 -> Just j; _ -> Nothing }
    times x j = if j == 1 then x else Bin Mul (Const j) x

-- | An access at a variable plus an index, @p[i + k]@: the variable, i and
-- k. (Of two plain variables neither says which is the pointer.)
indexedAccess :: RegModel -> Int -> Expr -> Int -> Maybe (String, Expr, Integer)
indexedAccess rm unitBits a n = case [ (r, is) | (RegE r, others) <- picks ts, not (null others), Just is <- [mapM (elementIndex size) others] ] of
  [(r, is)] | n >= unitBits, abs k < 0x1000, k `mod` size == 0 -> Just (r, foldl1 (Bin Add) is, k `div` size)
  _ -> Nothing
  where
    (ts, k) = addrSum rm a
    size = unitsIn unitBits n
    picks xs = [ (x, take i xs ++ drop (i + 1) xs) | (i, x) <- zip [0 ..] xs ]

-- | An array access that steps over more than its own element, @x * stride@
-- from a fixed address: the address, the stride (in address units) and x.
stridedAccess :: RegModel -> Int -> Expr -> Int -> Maybe (Integer, Integer, Expr)
stridedAccess rm unitBits a n = case (arrayAccess rm unitBits a n, addrSum rm a) of
  (Just (k, _), ([t], _)) -> case t of
    Bin Mul x (Const c) | wide c -> Just (k, c, x)
    Bin Mul (Const c) x | wide c -> Just (k, c, x)
    Bin Shl x (Const c) | c < 32, wide (2 ^ c) -> Just (k, 2 ^ c, x)
    _ -> Nothing
  _ -> Nothing
  where wide c = c > unitsIn unitBits n && c < 0x10000

-- | An address that is a variable, or one at a constant distance from it. (A
-- large constant is the address, and the variable an index: an array.)
pointerBase :: Expr -> Maybe (String, Integer)
pointerBase a = case a of
  RegE r -> Just (r, 0)
  Bin Add (RegE r) (Const k) | abs k < 0x1000 -> Just (r, k)
  Bin Sub (RegE r) (Const k) | abs k < 0x1000 -> Just (r, negate k)
  _ -> Nothing

-- | The variable an access has for its pointer. The one place that says
-- so: what becomes a variable of its own and what gets a pointer's type
-- must be the same.
pointerOf :: RegModel -> Int -> Expr -> Int -> Maybe String
pointerOf rm unitBits a n
  | Just _ <- arrayAccess rm unitBits a n = Nothing
  | Just (r, _) <- pointerBase a = Just r
  | Just (r, _, _) <- indexedAccess rm unitBits a n = Just r
  | otherwise = Nothing

-- | An address at a constant distance from one just read from memory, of
-- so many bits.
loadedBase :: Int -> Expr -> Maybe (Expr, Integer)
loadedBase bits a = case a of
  MemE _ n | n == bits -> Just (a, 0)
  Bin Add m@(MemE _ n) (Const k) | n == bits, abs k < 0x1000 -> Just (m, k)
  Bin Sub m@(MemE _ n) (Const k) | n == bits, abs k < 0x1000 -> Just (m, negate k)
  _ -> Nothing

universeE :: Expr -> [Expr]
universeE x = x : case x of
  MemE a _  -> universeE a
  Bin _ a b -> universeE a ++ universeE b
  Un _ a    -> universeE a
  Sel c a b -> universeE c ++ universeE a ++ universeE b
  _         -> []

-- | A read from a device register (or an unknown address) must stay even
-- when its value is unused: reading can have side effects.
ioRead :: RegModel -> Int -> Expr -> Bool
ioRead rm unitBits e = any volatileLoad (universeE e)
  where
    volatileLoad (MemE (Const k) n) = case rmMemSym rm k n of
      Just (MemVar _) -> False
      _               -> True
    volatileLoad (MemE a n) = not (frameAddr a) && isNothing (arrayAccess rm unitBits a n)
    volatileLoad _ = False
    frameAddr a = "sp0" `elem` regsOf a
