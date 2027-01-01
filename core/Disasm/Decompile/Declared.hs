-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | The globals a function declares, and the only way for the printer to say
-- one by its name. It is a type of its own, made in one way, so that what
-- other functions declare cannot be taken for it: a name said and not
-- declared is C that does not compile.
module Disasm.Decompile.Declared
  ( Declared
  , declare
  , noneDeclared
  , declarations
  , declaredAs
  ) where

import qualified Data.Map.Strict as M
import qualified Data.Set as S

newtype Declared = Declared (M.Map String Int)

-- | The globals of these names, which the function uses itself, each with
-- the size that all functions together give it.
declare :: S.Set String -> M.Map String Int -> Declared
declare own sizes = Declared (M.restrictKeys sizes own)

noneDeclared :: Declared
noneDeclared = Declared M.empty

-- | Each to be declared, with its size in bits.
declarations :: Declared -> [(String, Int)]
declarations (Declared m) = M.toList m

-- | The size a global is declared with; nothing if it is not, and then it
-- has no name here and is said by its address.
declaredAs :: Declared -> String -> Maybe Int
declaredAs (Declared m) v = M.lookup v m
