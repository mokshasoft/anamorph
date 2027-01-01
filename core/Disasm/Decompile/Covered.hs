-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Globals that lie inside what another one's type covers. An array typed
-- too long hides them: the code's accesses to them print as elements of the
-- array, and nothing asks for their names again.
module Disasm.Decompile.Covered
  ( Covered(..)
  , covered
  ) where

import qualified Data.Map.Strict as M
import qualified Data.Set as S
import           Disasm.IR (unitsIn)
import           Disasm.Notes
  ( GlobalNote(gnType)
  , Notes(nGlobals, nStructs)
  , Struct(stFields, stSize)
  , Type(Array, Pointer, Scalar, Structs)
  , fdOffset
  , fdType
  , scalarBits
  )

-- | A global with a type, and in it: those that have notes of their own, and
-- what else code reads or writes there that is no element or field of it
-- (the address and the bits).
data Covered = Covered { cvBy :: !Integer, cvNoted :: ![Integer], cvMisfits :: ![(Integer, Int)] }
  deriving (Eq, Show)

-- | On a machine with address units of so many bits and addresses of so many;
-- given the accesses to fixed addresses in the image's code.
covered :: Int -> Int -> Notes -> S.Set (Integer, Int) -> [Covered]
covered unitBits addrBits notes accesses =
  [ c | (a, g) <- M.toList (nGlobals notes), Just t <- [gnType g], let c = at a t, not (null (cvNoted c) && null (cvMisfits c)) ]
  where
    at a t =
      let end = a + size t
          noted = M.keysSet (inside a end (nGlobals notes))
      in Covered a (S.toList noted)
                   [ (b, n) | (b, n) <- S.toList (S.takeWhileAntitone ((< end) . fst) (S.dropWhileAntitone ((<= a) . fst) accesses))
                            , b `S.notMember` noted, not (fits t (b - a) n) ]
    inside a end = M.takeWhileAntitone (< end) . M.dropWhileAntitone (<= a)
    units = unitsIn unitBits
    size t = case t of
      Scalar s    -> units (scalarBits s)
      Array s k   -> units (scalarBits s) * k
      Structs n k -> maybe 0 stSize (M.lookup n (nStructs notes)) * k
      Pointer _   -> units addrBits
    -- (a part of an element is the compiler's way to get at it)
    fits t o n = case t of
      Scalar s    -> within (units (scalarBits s)) o n
      Array s _   -> within (units (scalarBits s)) (o `mod` units (scalarBits s)) n
      Pointer _   -> within (units addrBits) o n
      Structs m _ -> case M.lookup m (nStructs notes) of
        Nothing -> True
        Just st -> let o' = o `mod` max 1 (stSize st)
                   in or [ within (units (scalarBits (fdType f))) (o' - fdOffset f) n | f <- stFields st ]
    within whole o n = o >= 0 && o + units n <= whole
