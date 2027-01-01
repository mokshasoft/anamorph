-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Functions that were kept between runs (Cli.Analysis) print as those
-- decompiled now: each goes to bytes and back before the notes come in.
module Kept (keptSame) where

import           Data.Maybe (fromMaybe)
import           Data.Word (Word64)
import           Disasm.Core (Image, Isa)
import           Disasm.Decompile
  ( Form(AsC)
  , analyse
  , decompileFrom
  , decompileNoted
  , frontOfReady
  , prText
  , ready
  )
import           Disasm.Decompile.Front (packed, unpacked)
import           Disasm.Notes (Notes)
import           Test.Tasty.QuickCheck (Property, (===), counterexample)

-- | These functions of an image, with these notes.
keptSame :: Isa -> Image -> Notes -> [Word64] -> Property
keptSame isa img notes entries = counterexample "a kept function prints differently" $
  text (snd <$> decompileFrom prog kept AsC isa img notes entries) === text (decompileNoted isa img notes entries)
  where
    prog = ready isa img (analyse isa img entries)
    kept e = fromMaybe (error "not read back") (unpacked (packed (frontOfReady isa img prog e)))
    text = fmap (map prText)
