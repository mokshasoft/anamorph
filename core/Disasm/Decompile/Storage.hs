-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
{-# LANGUAGE DataKinds, GADTs, RankNTypes, ScopedTypeVariables #-}
-- | From overlapping registers to variables.
--
-- On the machine a register and its named parts ('Disasm.IR.rmViews': C28x
-- ACC is AH:AL) are one piece of storage: writing ACC changes AL. In C each
-- name is a variable of its own. 'separate' is the one place that crosses
-- from the first reading to the second. Before it, every pass asks the
-- register model what overlaps; after it nothing does, and the passes run
-- with 'Disasm.IR.flatModel'.
--
-- For every part, at every point, it knows which variable holds the
-- current bits: the part's own, the whole's, or both. Then
--
--  * a read of a part held by the whole becomes a narrowing of the whole:
--    @ACC = x; y = AL@ gives @y = (uint16_t)ACC@;
--  * before a read of the whole, parts newer than it are merged into it:
--    @AL = x; f(ACC)@ gives @ACC = (uint32_t)AH << 16 | AL; f(ACC)@;
--  * where paths meet that hold the bits in different variables, the
--    predecessors copy them into one.
--
-- So code that only uses ACC, or only AL, reads exactly as before.
module Disasm.Decompile.Storage
  ( separate
  ) where

import           Data.List (nub)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import           Data.Word (Word64)
import           Disasm.Decompile.CFG
  ( BlockOf(Block, bStart, bTerm)
  , CfgStmt(succsOf)
  , TBlock
  , mapTTerm
  , ttermExprs
  )
import           Disasm.IR (RegModel(rmRegs, rmViews), callClobbers, viewRows)
import           Disasm.IR.Typed
  ( BinOp(And, Or)
  , Expr(Bin, RegE, Shift)
  , Reg(regName, regW)
  , ShOp(Shl, Shr)
  , SomeExpr(SomeExpr)
  , SomeReg(SomeReg)
  , Stmt(Call, Set)
  , W(W8)
  , bitsW
  , cnst
  , mapStmtExprs
  , regsOf
  , resize
  , resVar
  , someBits
  , someName
  , stmtExprs
  , substWith
  , withKnown
  )
import           Disasm.IR.Typed.Simplify (simplifyT)

-- | Which variable holds a part's current bits. The order is how much is
-- known to be usable, and what paths that disagree settle on: the part's
-- own variable (a path that has the bits in the whole can copy them there).
data Holder = InPart | InWhole | InBoth
  deriving (Eq, Ord, Show)

-- | The holder of each part; a part not listed is 'InBoth' (nothing wrote
-- it yet, so both variables are as they were).
type Held = M.Map String Holder

data View = View
  { vWhole :: SomeReg
  , vParts :: [(SomeReg, Int)]        -- ^ each part and its lowest bit
  }

viewsOf :: RegModel -> [View]
viewsOf rm =
  [ View w (zip ps (scanl (+) 0 (map someBits ps)))
  | (n, ns) <- viewRows (rmViews rm), Just w <- [M.lookup n (rmRegs rm)], Just ps <- [mapM (`M.lookup` rmRegs rm) ns] ]

heldAt :: Held -> String -> Holder
heldAt h p = M.findWithDefault InBoth p h

meet :: Held -> Held -> Held
meet = M.unionWith min

-- | Rewrite a function so that no read depends on a write to an
-- overlapping register. The parameters (by name: those variables hold a
-- value at entry) and the registers live on entry to each block are given;
-- nothing is copied for a block that does not need it.
separate :: RegModel -> [String] -> M.Map Word64 (S.Set String) -> Word64 -> [TBlock] -> [TBlock]
separate rm params live entry bs
  | null views = bs
  | otherwise  = map rewrite bs
  where
    views   = viewsOf rm
    ofWhole = M.fromList [ (someName (vWhole v), v) | v <- views ]
    ofPart  = M.fromList [ (someName p, (v, sh)) | v <- views, (p, sh) <- vParts v ]
    partsOf v = [ someName p | (p, _) <- vParts v ]

    -- A parameter's value is in the variable the signature names. There is
    -- no edge into the entry to put a copy on, so this is not up for
    -- negotiation when the function loops back to its first instruction.
    atEntry = foldl wrote M.empty params
    start a h | a == entry = M.union atEntry h
              | otherwise  = h

    wrote h r
      | Just v <- M.lookup r ofWhole = foldr (`M.insert` InWhole) h (partsOf v)
      | M.member r ofPart            = M.insert r InPart h
      | otherwise                    = h

    -- Holders only ever sink while this runs (each round meets the last
    -- one), so it ends; what a block starts with is something every
    -- predecessor has, or can make with a copy.
    ins = settle (M.singleton entry (start entry M.empty))
    settle m = if m' == m then m else settle m'
      where m' = M.mapWithKey start (M.unionWith meet m (M.fromListWith meet
                   [ (s, h) | b <- bs, Just h0 <- [M.lookup (bStart b) m]
                            , let h = snd (body h0 b), s <- succsOf (bTerm b) ]))

    body h0 (Block _ ss t) =
      let (out, h) = foldl (\(acc, k) s -> let (s', k') = stmt k s in (reverse s' ++ acc, k')) ([], h0) ss
          (syncs, h') = syncFor h (ttermExprs t)
      in (reverse out ++ syncs, h')

    rewrite b@(Block a _ t) = case M.lookup a ins of
      Nothing -> b                          -- not reached
      Just h0 ->
        let (ss, h) = body h0 b
            nexts = [ (s, hs) | s <- nub (succsOf t), Just hs <- [M.lookup s ins] ]
            -- the entry may insist on the whole
            lift v = or [ heldAt hs p /= InPart && heldAt h p == InPart && needed s v p
                        | (s, hs) <- nexts, p <- partsOf v ]
            (syncs, h1) = foldl merge ([], h) (filter lift views)
            copies = [ Set pr (narrow v sh pr)
                     | v <- views, (SomeReg pr, sh) <- vParts v, let p = regName pr
                     , heldAt h1 p == InWhole
                     , or [ heldAt hs p == InPart && needed s v p | (s, hs) <- nexts ] ]
        in Block a (ss ++ syncs ++ copies) (mapTTerm (readsIn h) t)
    needed s v p = let l = M.findWithDefault S.empty s live
                   in p `S.member` l || someName (vWhole v) `S.member` l

    stmt h s =
      let (syncs, h1) = syncFor h (stmtExprs s)
          h2 = case s of
            Set r _         -> wrote h1 (regName r)
            -- a result is in the variable the call assigns; the rest of
            -- what it changes has no value, in either variable
            Call _ c _ rs   -> foldl wrote (foldr M.delete h1 (callClobbers rm c)) (map (someName . resVar) rs)
            _               -> h1
      in (syncs ++ [mapStmtExprs (readsIn h1) s], h2)

    -- merge the newer parts into each whole these expressions read
    syncFor h es = foldl merge ([], h)
      [ v | r <- nub (concat [ map someName (regsOf e) | SomeExpr e <- es ]), Just v <- [M.lookup r ofWhole]
          , any ((== InPart) . heldAt h) (partsOf v) ]
    merge (acc, h) v = case vWhole v of
      SomeReg w -> (acc ++ [Set w (joined h v w)], foldr (`M.insert` InWhole) h (partsOf v))

    -- the whole's value: each part from a variable that holds it
    joined :: forall w. Held -> View -> Reg w -> Expr w
    joined h v w = withKnown (regW w) $
      let own = [ (p, sh) | (p, sh) <- vParts v, heldAt h (someName p) /= InWhole ]
          placed (SomeReg p, sh) = shl sh (resize (regW w) (RegE p))
          mask = sum [ (2 ^ someBits p - 1) * 2 ^ sh | (p, sh) <- own ] :: Integer
          full = 2 ^ bitsW (regW w) - 1
          parts = map placed (reverse own)
          rest = [ Bin And (RegE w) (cnst (full - mask)) | mask /= full ]
      in simplifyT (foldr1 (Bin Or) (rest ++ parts))
    shl sh e = if sh == 0 then e else Shift Shl e (amount sh)
    amount :: Int -> Expr 'W8
    amount = cnst . toInteger

    -- a part's value, taken from the whole
    narrow :: forall w. View -> Int -> Reg w -> Expr w
    narrow v sh p = case vWhole v of
      SomeReg w -> simplifyT (resize (regW p) (if sh == 0 then RegE w else Shift Shr (RegE w) (amount sh)))

    readsIn :: forall w. Held -> Expr w -> Expr w
    readsIn h e
      | any (stale . someName) (regsOf e) = simplifyT (substWith view e)
      | otherwise                         = e
      where
        stale r = M.member r ofPart && heldAt h r == InWhole
        view :: forall u. Reg u -> Maybe (Expr u)
        view r = do
          (v, sh) <- M.lookup (regName r) ofPart
          if heldAt h (regName r) == InWhole then Just (narrow v sh r) else Nothing
