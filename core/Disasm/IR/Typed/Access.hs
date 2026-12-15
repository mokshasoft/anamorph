-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds, GADTs, RankNTypes, ScopedTypeVariables #-}
-- | Memory accesses of one lifted instruction.
--
-- A CPU reads each memory operand of an instruction once, and computes
-- everything else (the result, every flag) from that one value. A lifter
-- that writes each flag from the operand writes a load per flag instead.
-- That is wrong for a device register (each read is an access, and may
-- return another value), and dead-code removal cannot drop a load that may
-- be such an access, so the extra loads also stay in the output.
--
-- The same holds after a store: what the instruction computes from the
-- value it stored, it computes from that value, not from a second read.
--
-- 'oneAccess' gives an instruction's statements that form ('storeOnce',
-- then 'loadOnce'), and 'extraLoads' checks it. "Disasm.Core" applies
-- 'oneAccess' to every lifter's output, so no ISA can break the rule.
module Disasm.IR.Typed.Access
  ( oneAccess
  , isAccessReg
  , extraLoads
  ) where

import           Data.Char (isDigit)
import           Data.List (stripPrefix)
import           Data.Type.Equality ((:~:)(Refl), testEquality)
import           Disasm.IR.Typed
  ( Expr(Bin, Logic, MemE, Not, RegE, Rel, Sel, SExt, Shift, Trunc, Un, ZExt)
  , KnownW
  , Reg(Reg, regName)
  , SomeExpr(SomeExpr)
  , SomeReg(SomeReg)
  , Stmt(Set, Store)
  , SW()
  , bitsW
  , children
  , mapStmtExprs
  , regsOf
  , stmtExprs
  , stmtReads
  , subExprs
  , widthOf
  , withKnown
  )

-- | The registers 'oneAccess' uses, each at the width of the value it
-- holds (so it needs no mask): @loaded16@, @stored32@, a second repeated
-- load of a width in @loaded16_1@, ...
accessReg :: String -> Int -> SW w -> Reg w
accessReg base i w = Reg (base ++ show (bitsW w) ++ (if i == 0 then "" else '_' : show i)) w

-- | A name 'accessReg' makes. These are variables of the decompiled
-- function, not machine registers: a call does not change them.
isAccessReg :: String -> Bool
isAccessReg n = case [ r | b <- ["loaded", "stored"], Just r <- [stripPrefix b n] ] of
  [r] -> let (w, i) = span isDigit r
         in not (null w) && (null i || (take 1 i == "_" && not (null (drop 1 i)) && all isDigit (drop 1 i)))
  _ -> False

-- | One read per memory operand, none after a store to it.
oneAccess :: [Stmt] -> [Stmt]
oneAccess ss
  | any (\st -> any isAccessReg (names st)) ss = ss
  | otherwise = loadOnce (storeOnce ss)
  where names st = [ n | SomeReg r <- stmtReads st ++ [ SomeReg r | Set r _ <- [st] ], let n = regName r ]

-- | After a store, a load of the same address and width (before anything
-- could change the address) is the stored value: keep it in a register
-- and use that.
storeOnce :: [Stmt] -> [Stmt]
storeOnce = go
  where
    -- every store in turn (a store ends the stretch of the one before, so
    -- the register is free again; the next store's value may still read it)
    go (Store a e : rest) | Just (here, rest') <- withKnown (widthOf e) (afterStore a e rest) = here ++ go rest'
    go (x : rest) = x : go rest
    go [] = []
    afterStore :: KnownW w => Expr u -> Expr w -> [Stmt] -> Maybe ([Stmt], [Stmt])
    afterStore a e rest =
      let m = MemE a `asWidthOf` e
          st = accessReg "stored" 0 (widthOf e)
          v = RegE st
          (win, after) = splitWindow a rest
      in if any (\w -> or [ True | SomeExpr x <- stmtExprs w, SomeExpr y <- subExprs x, sameLoad m y ]) win
           then Just ([Set st e, Store a v], map (mapStmtExprs (replaceLoad m v)) win ++ after)
           else Nothing
    asWidthOf :: Expr v -> Expr v -> Expr v
    asWidthOf m _ = m

-- | Read a load that occurs more than once into a register of its width
-- (one per such load), before the first statement that reads it, and use
-- the register in its place. Only as far as the loads certainly see the
-- same memory: up to a store, or a write to a register of the address
-- (that statement included, as it reads first). Loads in the two arms of a
-- 'Sel' count once ('readsOf'). A load hoisted from two statements that
-- each read it only under the same condition is read unconditionally: no
-- lifter writes that shape.
loadOnce :: [Stmt] -> [Stmt]
loadOnce = go 0
  where
    go _ [] = []
    go i (st : rest) = case [ m | m <- distinctLoads st, sum (map (readsOf m) (st : within m st rest)) > 1 ] of
      (SomeExpr m@(MemE a) : _) ->
        let (win, after) = stretch a st rest
            ld = accessReg "loaded" i (widthOf m)
        in Set ld m : go (i + 1) (map (mapStmtExprs (replaceLoad m (RegE ld))) (st : win) ++ after)
      _ -> st : go i rest
    within (SomeExpr (MemE a)) st rest = fst (stretch a st rest)
    within _ _ _ = []

-- | Loads that repeat a load of the same address and width, or read an
-- address back at the width stored to it, within one instruction ('loadOnce' and the
-- lifter's 'wrv' leave none).
extraLoads :: [Stmt] -> [SomeExpr]
extraLoads ss = case ss of
  [] -> []
  st : rest ->
    let repeated = [ m | m@(SomeExpr (MemE a)) <- distinctLoads st
                       , readsOf m st + sum (map (readsOf m) (fst (stretch a st rest))) > 1 ]
        afterStore = case st of
          Store a v -> [ SomeExpr y | let (win, _) = splitWindow a rest
                                    , w <- win, SomeExpr e <- stmtExprs w, SomeExpr y@(MemE b) <- subExprs e, sameAddr a b
                                    , Just Refl <- [testEquality (widthOf y) (widthOf v)] ]
          _ -> []
    in repeated ++ afterStore ++ extraLoads rest

-- | The loads in a statement, each once.
distinctLoads :: Stmt -> [SomeExpr]
distinctLoads st = foldr add [] [ SomeExpr x | SomeExpr e <- stmtExprs st, SomeExpr x@(MemE _) <- subExprs e ]
  where add m@(SomeExpr x) acc = if any (\(SomeExpr y) -> sameLoad x y) acc then acc else m : acc

-- | How many times a statement reads a load when it runs: the two arms of
-- a 'Sel' exclude each other (@sxm ? sext(m) : zext(m)@ reads @m@ once).
readsOf :: SomeExpr -> Stmt -> Int
readsOf (SomeExpr m) st = sum [ go e | SomeExpr e <- stmtExprs st ]
  where
    go :: Expr x -> Int
    go x
      | sameLoad m x = 1
      | otherwise = case x of
          Sel c p q -> go c + max (go p) (go q)
          _         -> sum [ go y | SomeExpr y <- children x ]

-- | The statements after @st@ that still see the memory @st@ reads at @a@:
-- none if @st@ itself ends that ('splitWindow').
stretch :: Expr u -> Stmt -> [Stmt] -> ([Stmt], [Stmt])
stretch a st rest
  | isEnder a st = ([], rest)
  | otherwise    = splitWindow a rest

-- | The statements after one that still see the same memory at address @a@
-- (the one that ends the stretch included: it reads before it writes), and
-- the rest.
splitWindow :: Expr u -> [Stmt] -> ([Stmt], [Stmt])
splitWindow a rest = case break (isEnder a) rest of
  (xs, y : ys) -> (xs ++ [y], ys)
  (xs, [])     -> (xs, [])

isEnder :: Expr u -> Stmt -> Bool
isEnder a st = case st of
  Store{} -> True
  Set r _ -> SomeReg r `elem` regsOf a
  _       -> False


sameAddr :: Expr u -> Expr v -> Bool
sameAddr a b = case testEquality (widthOf a) (widthOf b) of
  Just Refl -> a == b
  Nothing   -> False

-- | The same load: the same address, the same width.
sameLoad :: Expr u -> Expr v -> Bool
sameLoad x y = case (x, y) of
  (MemE a, MemE b) | Just Refl <- testEquality (widthOf x) (widthOf y) -> sameAddr a b
  _ -> False

replaceLoad :: Expr u -> Expr u -> Expr x -> Expr x
replaceLoad m v x
  | sameLoad m x, Just Refl <- testEquality (widthOf m) (widthOf x) = v
  | otherwise = case x of
      MemE b      -> MemE (replaceLoad m v b)
      Bin o p q   -> Bin o (replaceLoad m v p) (replaceLoad m v q)
      Shift o p q -> Shift o (replaceLoad m v p) (replaceLoad m v q)
      Rel o p q   -> Rel o (replaceLoad m v p) (replaceLoad m v q)
      Logic o p q -> Logic o (replaceLoad m v p) (replaceLoad m v q)
      Not p       -> Not (replaceLoad m v p)
      Un o p      -> Un o (replaceLoad m v p)
      ZExt p      -> ZExt (replaceLoad m v p)
      SExt p      -> SExt (replaceLoad m v p)
      Trunc p     -> Trunc (replaceLoad m v p)
      Sel c p q   -> Sel (replaceLoad m v c) (replaceLoad m v p) (replaceLoad m v q)
      _           -> x
