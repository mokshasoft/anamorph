-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Putting another function in the place of one of an image's: how much
-- room there is, and whether C can take its place at all.
module Disasm.Decompile.Place
  ( room
  , replaceable
  ) where

import           Data.List (intercalate)
import qualified Data.Map.Strict as M
import           Data.Maybe (listToMaybe)
import qualified Data.Set as S
import           Data.Word (Word64)
import           Disasm.Core
  ( Assembler(asPassed)
  , Image
  , Instruction(insnAddr, insnUnits)
  , Isa(isaAsm)
  , Passed(Passed)
  , Semantics(semRegs)
  )
import           Disasm.Decompile.Assembly
  ( Joined(Both, Kept)
  , conventional
  , instructionsOf
  , joined
  )
import           Disasm.Decompile.Program
  ( Program(pFuncs, pKept)
  , Sig(sigHandler)
  , callersOf
  , sigOf
  )
import           Disasm.IR (RegModel(rmFloatReg, rmPointerArgs, rmRegs))
import qualified Disasm.IR.Typed as T
import           Numeric (showHex)

-- | How many units from the entry on are only this function's: its
-- instructions, one after the other, up to the first gap or the first that
-- another function shares. (A gap may be its constants. It may also be a
-- function that nobody found.)
room :: Isa -> Semantics -> Program -> Image -> Word64 -> Word64
room isa sem prog img entry = fromIntegral (length (takeWhile (\a -> a `S.member` own && a `S.notMember` others) [entry ..]))
  where
    units f = S.fromList [ a | i <- fst (instructionsOf isa sem (pFuncs prog) img f), a <- take (max 1 (insnUnits i)) [insnAddr i ..] ]
    own = units entry
    others = S.unions [ units f | f <- S.toList (pFuncs prog), f /= entry ]

-- | Why a compiled function could not be called as this one is, if so: the
-- arguments are in registers of their own, or the callers know more about it
-- than the calling convention says. Given which parameters of a function are
-- declared pointers, and what the function's calls through pointers pass.
replaceable :: Isa -> Semantics -> Program -> (Word64 -> String -> Bool) -> [[String]] -> Image -> Word64 -> Either String ()
replaceable isa sem prog isPointer via img entry = case (isaAsm isa, sigOf prog entry) of
  (Nothing, _) -> Left "not for this CPU"
  (_, Nothing) -> Left "no such function"
  (_, Just s) | sigHandler s -> Right ()
  -- (what it is compiled from has its parameters where C puts them)
  (Just a, Just s) | not (conventional a (semRegs sem) (isPointer entry) s) -> Left "it takes or gives values where C would not put them"
                   | Just why <- throughPointers a -> Left why
  -- (a caller in code no known function contains: never printed, so the
  -- check of the callers below does not see it, and its code stays)
  (Just _, _) | r : _ <- M.findWithDefault [] entry (pKept prog) ->
    Left ("it is called, or calls, in a way C has no words for: a caller keeps " ++ r ++ " across the call")
  (Just a, _)  -> case [ (f, why) | f <- entry : callersOf prog entry, why <- meets a f ] of
    [] -> Right ()
    fs -> Left ("it is called, or calls, in a way C has no words for: " ++ intercalate "; " [ "with sub_" ++ showHex f "" ++ ", " ++ why | (f, why) <- take 3 fs ])
  where
    -- what it calls through a pointer gets its arguments by the type the C
    -- gives the pointer: a register for pointers only takes a pointer, and
    -- of one on the stack nothing says how wide it is
    throughPointers a = listToMaybe
      [ why | ns <- via
            , Just why <- [ if any isStack ns then Just "it calls through a pointer with arguments on the stack"
                            else if asPassed a [ Passed n (bits n) (n `elem` rmPointerArgs rm) (rmFloatReg rm n) Nothing | n <- ns ] then Nothing
                            else Just "it calls through a pointer with arguments where C would not put them" ] ]
    isStack n = M.notMember n (rmRegs rm)
    bits n = maybe 0 T.someBits (M.lookup n (rmRegs rm))
    rm = semRegs sem
    ownWay a f = joined isa sem a prog isPointer img f
    meets a f = map why (if f == entry then take 1 (M.elems (ownWay a f)) else maybe [] pure (M.lookup entry (ownWay a f)))
    why j = case j of { Both w -> w; Kept w -> w }
