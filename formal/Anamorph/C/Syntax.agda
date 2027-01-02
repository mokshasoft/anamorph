-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
--
-- (Not --safe: agda2hs's Prelude is not; formal/check.sh refuses what --safe would.)
--
-- The C expressions the printer writes: their
-- syntax, compiled, so that the printer (Agda) builds them and the
-- Haskell prints their text. Their meaning is Anamorph.C.Int's.
module Anamorph.C.Syntax where

open import Haskell.Prelude hiding (Eq)

-- An integer type: its signedness and its bits (8, 16, 32, 64; after the
-- promotions, the machine's int's or more).
record CTy : Set where
  no-eta-equality
  pattern
  constructor Ty
  field
    sgn  : Bool
    bits : Integer
open CTy public
{-# COMPILE AGDA2HS CTy deriving (Eq, Show) #-}

-- (the shifts a helper prints: left, right, right arithmetically)
data CSh : Set where
  CSl CSr CSa : CSh
{-# COMPILE AGDA2HS CSh deriving (Eq, Show) #-}

data COp : Set where
  CAdd CSub CMul CDiv CMod CShl CShr CAnd COr CXor : COp
  CLt CLe CGt CGe CEq CNe : COp
  CLAnd CLOr : COp
  -- the high half of the n-bit product of the arguments converted to
  -- uint64_t (their low n bits), unsigned or (true) of the signed n-bit
  -- numbers (fwdec.h's fw_umulhi, fw_smulhi), of type uint64_t
  CMulHi : Bool → Integer → COp
  -- the low n bits of the left argument converted to uint64_t, shifted by
  -- the right one converted to uint64_t, as the IR shifts a value of n
  -- bits (0, or all sign bits, by n or more), its low n bits (fwdec.h's
  -- fw_shl, fw_shr, fw_sar), of type uint64_t
  CShv : CSh → Integer → COp
  -- the quotient of the arguments converted to uint32_t, unsigned or of the
  -- signed 32-bit numbers, as ARM divides (by zero 0, and the least number
  -- by -1 itself: fwdec.h's fw_udiv, fw_sdiv), of type uint32_t
  CUdz CSdz : COp
{-# COMPILE AGDA2HS COp deriving (Eq, Show) #-}

data CUop : Set where
  CNeg CInv CNot : CUop
  -- a count over the low n bits of the argument converted to uint64_t:
  -- leading zeros, trailing zeros, ones (fwdec.h's fw_clz, fw_ctz,
  -- fw_popcnt; n for a zero), of type uint64_t
  CClz CCtz CPop : Integer → CUop
  -- the low n bits of the argument converted to uint64_t, as a signed
  -- n-bit number made the nearest int32_t, its low n bits (fwdec.h's
  -- fw_sat32), of type uint64_t
  CSat : Integer → CUop
{-# COMPILE AGDA2HS CUop deriving (Eq, Show) #-}

-- How a load through a pointer variable reads: *v, v[j], v->f.
data AtS : Set where
  ADeref : AtS
  AIdx   : Integer → AtS
  AFld   : String → AtS
{-# COMPILE AGDA2HS AtS deriving (Eq, Show) #-}

data CE : Set where
  -- a literal: its number (not negative: C has none) and the type C
  -- gives it (with its suffix)
  ELit  : Integer → CTy → CE
  -- a variable of its declared type
  EVar  : String → CTy → CE
  -- a load of its declared type, from an address (an unsigned number)
  ELoad : CTy → CE → CE
  -- an object in memory by its name (a global variable, a device
  -- register), of its declared type: a load from where it is
  EGlob : String → CTy → CE
  -- a variable declared a pointer, read as a number of the type (the
  -- address it holds): (uintN_t)v
  EPVar : String → CTy → CE
  -- a load of its declared type through a variable declared a pointer, at
  -- an offset (in address units, addresses of aw bits), read as the shape
  -- says: what Print.hs declares v to point at has it there
  EPAt : String → Integer → Integer → AtS → CTy → CE
  -- an indexed load of its declared type at a fixed address: the object
  -- of the name (an array, records), the address bits, the index, the
  -- scale and offset (in address units), read as the shape says:
  -- nm[i], nm[i].f
  EIx : String → Integer → CE → Integer → Integer → AtS → CTy → CE
  -- an indexed load of its declared type through a variable declared a
  -- pointer to it: the address bits, the index and the scale (the size of
  -- what it points at, in address units): v[i]
  EPIx : String → Integer → CE → Integer → CTy → CE
  -- a value the decompiler does not know, of the type: unknown("what")
  -- (fwdec.h's, which stops the program): it has no value
  EUnk : String → CTy → CE
  -- a cast to a declared type
  ECast : CTy → CE → CE
  EBin  : COp → CE → CE → CE
  EUn   : CUop → CE → CE
  -- c ? a : b
  ESel  : CE → CE → CE → CE
{-# COMPILE AGDA2HS CE deriving (Eq, Show) #-}

-- What a variable declared a pointer is given: a pointer of the same kind,
-- some elements on from one (q + j, q - j), or a number converted to the
-- pointer's type (its text given), of addresses of aw bits.
data PE : Set where
  PVar  : String → PE
  PStep : String → Integer → Integer → Integer → PE   -- q, aw, j, the element's size
  PCast : String → Integer → CE → PE
{-# COMPILE AGDA2HS PE deriving (Eq, Show) #-}
