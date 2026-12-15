-- Copyright (C) 2026 Jonas Claeson
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- | Demand-driven decompiler: lift a function to IR, build a control-flow
-- graph, recover the stack frame, propagate copies, remove dead code,
-- recover structure (loops, if/else, && / ||, switch) and emit C.
-- Shapes the structurer does not prove stay labelled @goto@: always
-- correct, just less sugar. Nothing is guessed: unmodelled instructions
-- stay @/* TODO */@.
--
-- Everything CPU-specific comes from the ISA plugin ('Semantics': the
-- lifter and the 'RegModel'); this module and Disasm.Decompile.* know no
-- CPU.
module Disasm.Decompile
  ( decompileFunc
  , decompileMany
  , printExpr
  , printExprN
  ) where

import           Data.Char (isAlphaNum)
import           Data.List (intercalate, nub, sortOn)
import qualified Data.Map.Strict as M
import           Data.Maybe (isNothing)
import qualified Data.Set as S
import           Data.Word (Word64)
import           Numeric (readHex, showHex)

import           Disasm.Core
import           Disasm.Decompile.CFG
import           Disasm.Decompile.Expr
import           Disasm.Decompile.Flow
import           Disasm.Decompile.Program
import           Disasm.Decompile.Structure
import           Disasm.IR

-- ---------------------------------------------------------------------------
-- Entry points
-- ---------------------------------------------------------------------------

decompileFunc :: Isa -> Image -> Word64 -> Either String String
decompileFunc isa img entry = fmap (snd . head) (decompileMany isa img [entry])

-- | Decompile several functions sharing one whole-image analysis.
decompileMany :: Isa -> Image -> [Word64] -> Either String [(Word64, String)]
decompileMany isa img entries = case isaSem isa of
  Nothing  -> Left ("no decompiler semantics for ISA " ++ isaName isa)
  Just sem ->
    let prog = buildProgram isa sem img entries
        fs   = [ (e, decompileWith isa sem img prog e) | e <- entries ]
        -- every function declares a global with the same (widest) size
        gl   = M.unionsWith max [ g | (_, (g, _)) <- fs ]
    in Right [ (e, render' gl) | (e, (_, render')) <- fs ]

-- | One function: the globals it uses (with their widest access) and its
-- text, given the declared sizes of all globals.
decompileWith :: Isa -> Semantics -> Image -> Program -> Word64 -> (M.Map String Int, M.Map String Int -> String)
decompileWith isa sem img prog entry =
  let rm0      = (semRegs sem) { rmClobbersOf = \t -> case t of
                     Const g -> M.lookup (fromInteger g) (pClobbers prog)
                     _       -> Nothing }
      unitBits = case isaUnit isa of { ByteAddressed -> 8; WordAddressed n -> n }
      raw      = functionBlocks isa (semLift sem) (pFuncs prog) img entry
      ann      = map (annotateCalls rm0 (`M.lookup` pParams prog)) raw
      slotsOf t = case t of
        Const g -> M.findWithDefault [] (fromInteger g) (pStackSlots prog)
        _       -> []
      frame    = framePass rm0 unitBits slotsOf entry ann
      locals   = frLocals frame
      rm       = rm0 { rmRegBits = \r -> M.findWithDefault (rmRegBits rm0 r) r locals }
      retsKnown = M.lookup entry (pRets prog)
      -- no direct callers (called through a pointer, or an interrupt
      -- handler): whether a value is returned is unknown, so the first
      -- return register is returned when the function writes it (a caller
      -- through a pointer may read it; returning it is never wrong)
      rets     = maybe unknownRets id retsKnown
      unknownRets = [ r | r <- take 1 (rmRetRegs rm0)
                        , any (\b -> or [ w `elem` rmOverlaps rm0 r | Set w _ <- bStmts b ]) (frBlocks frame) ]
      bs1      = [ case bTerm b of
                     TRet _ -> b { bTerm = TRet [ (r, RegE r) | r <- take 4 rets ] }
                     _      -> b
                 | b <- frBlocks frame ]
      seeds    = modeDataflow rm entry bs1
      bs2      = pruneUnreachable entry (boundSwitches (map resolved (propagateAll rm entry seeds bs1)))
      -- an indirect call whose target propagation made constant gets the
      -- callee's real parameters instead of the heuristic argument list
      resolved b = b { bStmts = map fixCall (bStmts b) }
      fixCall (Call t@(Const g) ks args res)
        | Just ps <- M.lookup (fromInteger g) (pParams prog), not (all (`elem` ps) (map fst args) && length ps == length args) =
            Call t ks ([ (r, maybe (RegE r) id (lookup r args)) | r <- ps ] ++ [ a | a@("stk", _) <- args ]) res
      fixCall s = s
      callerSave = S.fromList (rmCallerSave rm)
      written  = nub [ r | b <- bs2, Set r _ <- bStmts b ]
      keptAtRet = S.fromList
        ([ r | r <- written, not (r `S.member` callerSave), not (rmVirtual rm r)
             , not (rmVirtual rm (map (\c -> if c == '_' then '.' else c) r))   -- a flag's copy
             , not (M.member r locals), r `notElem` frSaved frame ]
         ++ (if isNothing retsKnown then take 1 (rmRetRegs rm) else drop 1 rets))
      allRegs  = S.fromList (concat [ concatMap stmtReads (bStmts b) ++ [ r | Set r _ <- bStmts b ] | b <- bs2 ]
                             ++ rmRetRegs rm ++ rmArgRegs rm ++ rmCallerSave rm)
      cfg = LiveCfg
        { lcRm      = rm
        , lcAll     = allRegs
        , lcAtRet   = \rs -> S.union keptAtRet (S.fromList (concatMap (regsOf . snd) rs))
        , lcCallRd  = \t -> case t of
            -- a direct call's stack arguments are explicit; an indirect
            -- call may read any slot of the frame
            Const _ -> S.empty
            _       -> S.fromList (M.keys locals)
        , lcResults = \t live ->
            let cands = case t of
                  Const g -> M.findWithDefault [] (fromInteger g) (pRets prog)
                  _       -> take 1 (rmRetRegs rm)
            in [ r | r <- cands, any (`S.member` live) (rmOverlaps rm r) ]
        , lcKeep    = ioRead rm
        }
      bs3      = foldConds entry (foldTemps cfg (dse cfg bs2))
      retBs    = M.fromList [ (bStart b, rs) | b <- bs3, null (bStmts b), TRet rs <- [bTerm b], bStart b /= entry ]
      cs       = sugar (structure retBs Nothing bs3)
      used     = gotoCounts cs
      stkParams = map snd (sortOn fst [ (abs c, nm) | (nm, c) <- M.toList (frSlots frame)
                                                    , c `elem` M.findWithDefault [] entry (pStackSlots prog) ])
      params   = M.findWithDefault [] entry (pParams prog) ++ stkParams
      ctx gl   = Ctx rm gl used varBits (\g -> M.findWithDefault [] g (pRets prog))
      varBits v | v == "sp0" = 64
                | otherwise  = M.findWithDefault (rmRegBits rm v) v locals
      retType  = case rets of
                   [r]     -> ctype (rmRegBits rm r)
                   []      -> "void"
                   _       -> "fw_ret"
      sig      = retType ++ " sub_" ++ hexA entry ++ "("
                 ++ (if null params then "void" else intercalate ", " [ ctype (rmRegBits rm r) ++ " " ++ r | r <- params ])
                 ++ ")"
      notes    = [ "/* " ++ n ++ " */" | Just n <- [frNote frame] ]
                 ++ [ "/* no direct callers (interrupt handler or called through a pointer): return value unknown */"
                    | isNothing retsKnown ]
      used'    = usedRegs cs
      decls    = [ ctype n ++ " " ++ v ++ ";" | (v, n) <- sortOn fst (M.toList locals), v `S.member` used'
                                            , v `notElem` stkParams ]
      -- registers used as variables, by width
      regVars  = [ (rmRegBits rm r, r) | r <- S.toList used', r `notElem` params, not (M.member r locals)
                                       , r /= "sp0", all (\c -> c == '_' || isAlphaNum c) r ]
      regDecls = [ ctype n ++ " " ++ intercalate ", " [ r | (n', r) <- regVars, n' == n ] ++ ";"
                 | n <- nub (sortOn id (map fst regVars)) ]
      -- a frame whose address escapes stays memory: give it storage
      frameDecl = frameStorage unitBits (rmStackDown rm) (concatMap cExprs cs)
      text gl  = unlines $ [ "extern " ++ ctype n ++ " " ++ g ++ ";" | (g, _) <- M.toList (globalSizes rm cs)
                           , let n = M.findWithDefault 8 g gl ]
             ++ notes ++ [sig, "{"]
             ++ map ("    " ++) (regDecls ++ decls ++ frameDecl
                                ++ [ "" | not (null (regDecls ++ decls ++ frameDecl)) ]
                                ++ concatMap (render (ctx gl) 0) cs)
             ++ ["}"]
  in (globalSizes rm cs, text)

-- | Storage for a stack frame kept as memory: a buffer covering every
-- offset from sp0 that is accessed, and sp0 pointing into it.
frameStorage :: Int -> Bool -> [Expr] -> [String]
frameStorage unitBits down es
  | null offs = []
  | otherwise =
      [ elemT ++ " frame[0x" ++ showHex size "" ++ "];  /* the stack frame; sp0 = stack pointer on entry */"
      , "uintptr_t sp0 = (uintptr_t)&frame[0x" ++ showHex (negate lo) "" ++ "];" ]
  where
    elemT = if unitBits == 8 then "uint8_t" else "uint" ++ show unitBits ++ "_t"
    offs  = [ (k, n) | e <- es, x <- universe e, Just (k, n) <- [access x] ]
    access x = case x of
      MemE a n | Just k <- off a -> Just (k, toInteger (max 1 (n `div` unitBits)))
      _ | Just k <- off x -> Just (k, 1)
      _ -> Nothing
    -- offsets are 64-bit patterns (constant folding wraps): read as signed
    off a = case a of
      RegE "sp0" -> Just 0
      Bin Add (RegE "sp0") (Const k) -> Just (signed64 k)
      Bin Sub (RegE "sp0") (Const k) -> Just (negate (signed64 k))
      _ -> Nothing
    signed64 k = let m = k `mod` 2 ^ (64 :: Int) in if m >= 2 ^ (63 :: Int) then m - 2 ^ (64 :: Int) else m
    lo0  = minimum (0 : [ k | (k, _) <- offs ])
    hi0  = maximum (0 : [ k + n | (k, n) <- offs ])
    lo   = if down then lo0 - (lo0 `mod` 16) else lo0
    size = (hi0 - lo + 15) `div` 16 * 16
    universe x = x : case x of
      MemE a _  -> universe a
      Bin _ a b -> universe a ++ universe b
      Un _ a    -> universe a
      Sel c a b -> universe c ++ universe a ++ universe b
      _         -> []

-- | A read from a device register (or an unknown address) must stay even
-- when its value is unused: reading can have side effects.
ioRead :: RegModel -> Expr -> Bool
ioRead rm e = any volatileLoad (subs e)
  where
    volatileLoad (MemE (Const k) n) = case rmMemSym rm k n of
      Just (MemVar _) -> False
      _               -> True
    volatileLoad (MemE a _) = not (frameAddr a)
    volatileLoad _ = False
    frameAddr a = "sp0" `elem` regsOf a
    subs x = x : case x of
      MemE a _  -> subs a
      Bin _ a b -> subs a ++ subs b
      Un _ a    -> subs a
      Sel c a b -> subs c ++ subs a ++ subs b
      _         -> []

-- ---------------------------------------------------------------------------
-- Rendering to C text
-- ---------------------------------------------------------------------------

data Ctx = Ctx
  { cxRm      :: RegModel
  , cxGlobals :: M.Map String Int      -- ^ global variables: declared size
  , cxUsed    :: M.Map Word64 Int      -- ^ labels jumped to
  , cxBits    :: String -> Int         -- ^ declared width of a variable
  , cxRets    :: Word64 -> [String]    -- ^ a function's return registers
  }

-- | Global variables used, each declared with its widest access.
globalSizes :: RegModel -> [C] -> M.Map String Int
globalSizes rm cs = M.fromListWith max
  [ (g, n) | e <- concatMap cExprs cs, MemE (Const k) n <- universe e
           , Just (MemVar g) <- [rmMemSym rm k n] ]
  where
    universe x = x : case x of
      MemE a _  -> universe a
      Bin _ a b -> universe a ++ universe b
      Un _ a    -> universe a
      Sel c a b -> universe c ++ universe a ++ universe b
      _         -> []

-- | Registers mentioned anywhere (to declare only locals still used).
usedRegs :: [C] -> S.Set String
usedRegs cs = S.fromList (concatMap regsOf (concatMap cExprs cs) ++ concatMap setRegs cs)
  where
    setRegs c = case c of
      CStmt (Set r _) -> [r]
      CStmt (Call _ _ _ rs) -> rs
      CIf _ a b -> concatMap setRegs a ++ concatMap setRegs b
      CSwitchS _ arms -> concatMap (concatMap setRegs . snd) arms
      CLoop k b -> loopSets k ++ concatMap setRegs b
      _ -> []
    loopSets (For (Set a _) _ (Set b _)) = [a, b]
    loopSets _ = []

cExprs :: C -> [Expr]
cExprs c = case c of
  CStmt s      -> stmtE s
  CIf e a b    -> e : concatMap cExprs a ++ concatMap cExprs b
  CLoop k b    -> loopE k ++ concatMap cExprs b
  CIfGoto e _  -> [e]
  CIfBreak e   -> [e]
  CRet rs      -> map snd rs
  CSwitch e _  -> [e]
  CRetCall s   -> stmtE s
  CSwitchS e arms -> e : concatMap (concatMap cExprs . snd) arms
  _            -> []
  where
    stmtE s = case s of
      Set _ e         -> [e]
      Store a n e     -> [MemE a n, e]
      Call t _ args _ -> t : map snd args
      _               -> []
    loopE k = case k of
      DoWhile e -> [e]
      While e   -> [e]
      For a e b -> e : stmtE a ++ stmtE b
      Forever   -> []

render :: Ctx -> Int -> C -> [String]
render ctx ind c = case c of
  CStmt s     -> map pad (emitStmt ctx s)
  CRet []     -> [pad "return;"]
  CRet [(r0, e)] -> [pad ("return " ++ cValN ctx (rmRegBits (cxRm ctx) r0) e ++ ";")]
  -- several return registers: a struct (fw_ret, include/fwdec.h)
  CRet rs     -> [pad ("return (fw_ret){{" ++ intercalate ", " [ cValN ctx (rmRegBits (cxRm ctx) r) e | (r, e) <- rs ] ++ "}};")]
  CRetCall s@(Call _ _ _ [r]) | Just rs <- multiRet ctx s, Just i <- retIndex rs r ->
    [pad ("{ fw_ret ret_ = " ++ callText ctx s ++ "; return ret_.r[" ++ show i ++ "]; }")]
  CRetCall s  -> [pad ("return " ++ callText ctx s ++ ";")]
  CGoto t     -> [pad ("goto L_" ++ hexA t ++ ";")]
  CIfGoto e t -> [pad ("if (" ++ cCond ctx e ++ ") goto L_" ++ hexA t ++ ";")]
  CLabel a
    | M.member a (cxUsed ctx) -> ["L_" ++ hexA a ++ ":;"]
    | otherwise               -> []
  CBreak      -> [pad "break;"]
  CIfBreak e  -> [pad ("if (" ++ cCond ctx e ++ ") break;")]
  CSwitch e ts ->
    [pad ("switch (" ++ cCond ctx e ++ ") {")]
    ++ [ pad ("    " ++ unwords [ "case " ++ show i ++ ":" | (i, t') <- zip [0 :: Int ..] ts, t' == t ]
              ++ " goto L_" ++ hexA t ++ ";")
       | t <- nub ts ]
    ++ [pad "}"]
  CSwitchS e arms ->
    [pad ("switch (" ++ cCond ctx e ++ ") {")]
    ++ concat [ pad (unwords [ "case " ++ show i ++ ":" | i <- ls ]) : concatMap (render ctx (ind + 1)) body
              | (ls, body) <- arms ]
    ++ [pad "}"]
  CLoop k body ->
    let inner = concatMap (render ctx (ind + 1)) body
    in case k of
         DoWhile e -> [pad "do {"] ++ inner ++ [pad ("} while (" ++ cCond ctx e ++ ");")]
         Forever   -> [pad "for (;;) {"] ++ inner ++ [pad "}"]
         While e   -> [pad ("while (" ++ cCond ctx e ++ ") {")] ++ inner ++ [pad "}"]
         For a e b -> [pad ("for (" ++ assign a ++ "; " ++ cCond ctx e ++ "; " ++ assign b ++ ") {")] ++ inner ++ [pad "}"]
  CIf cnd th el ->
    [pad ("if (" ++ cCond ctx cnd ++ ") {")]
    ++ concatMap (render ctx (ind + 1)) th
    ++ (if null el then [pad "}"]
        else [pad "} else {"] ++ concatMap (render ctx (ind + 1)) el ++ [pad "}"])
  where
    pad s = replicate (ind * 4) ' ' ++ s
    assign s = case emitStmt ctx s of
      [l] -> init l
      ls  -> concat ls

emitStmt :: Ctx -> Stmt -> [String]
emitStmt ctx s = case s of
  Set _ (Unk t) | take 1 (reverse t) == "?" -> []   -- "unknown after the TODO above"
  Set r e       -> [r ++ " = " ++ cValN ctx (cxBits ctx r) e ++ ";"]
  Store a n e   -> [cLval ctx a n ++ " = " ++ cValN ctx n e ++ ";"]
  Ret           -> ["return;"]
  Call _ _ _ res@(_ : _) | Just rs <- multiRet ctx s ->
    ["{ fw_ret ret_ = " ++ callText ctx s ++ ";"
     ++ concat [ " " ++ r ++ " = ret_.r[" ++ show i ++ "];" | r <- res, Just i <- [retIndex rs r] ] ++ " }"]
  Call _ _ _ (r : _) -> [r ++ " = " ++ callText ctx s ++ ";"]
  Call{}        -> [callText ctx s ++ ";"]
  Goto a        -> ["goto L_" ++ hexA a ++ ";"]
  IfGoto e a    -> ["if (" ++ cCond ctx e ++ ") goto L_" ++ hexA a ++ ";"]
  Switch e _    -> ["switch (" ++ cCond ctx e ++ ") /* ... */;"]
  Comment t     -> ["/* " ++ t ++ " */"]
  Intrinsic t   -> [t ++ ";"]
  Todo t _      -> ["/* TODO: " ++ t ++ " */"]

-- | A direct call to a function returning several registers: its return
-- registers (the call's results are some of them, by position).
multiRet :: Ctx -> Stmt -> Maybe [String]
multiRet ctx (Call (Const g) _ _ _) | rs@(_ : _ : _) <- take 4 (cxRets ctx (fromInteger g)) = Just rs
multiRet _ _ = Nothing

-- | Which of a callee's return registers holds a result register.
retIndex :: [String] -> String -> Maybe Int
retIndex rs r = lookup r (zip rs [0 ..])

callText :: Ctx -> Stmt -> String
callText ctx (Call t _ args res) = callee t ++ "(" ++ intercalate ", " (map arg args) ++ ")"
  where
    callee (Const a) = "sub_" ++ showHex a ""
    callee e         = "(*(" ++ retT ++ " (*)())" ++ cExpr ctx e ++ ")"
    retT = case res of
      (r : _) -> ctype (rmRegBits (cxRm ctx) r)
      []      -> "void"
    arg (r, e)
      | rmArgsPositional (cxRm ctx) = cValN ctx (argBits r) e
      | otherwise                   = "/*" ++ r ++ "*/ " ++ cValN ctx (argBits r) e
    argBits r = if r == "stk" then 64 else rmRegBits (cxRm ctx) r
callText _ _ = ""

-- | A value: a constant that is a known address prints as its name.
-- | A value of which only the low nd bits are kept (an assignment to an
-- nd-bit variable, an nd-bit store, an nd-bit argument).
cValN :: Ctx -> Int -> Expr -> String
cValN ctx _ (Const k) | Just n <- rmPtrSym (cxRm ctx) k = n
cValN ctx nd e = strip (pTxt (cP ctx nd e))

cLval :: Ctx -> Expr -> Int -> String
cLval ctx (Const a) n | a >= 0 = case rmMemSym (cxRm ctx) a n of
  Just (MemIO nm)  -> nm
  Just (MemVar nm)
    | M.lookup nm (cxGlobals ctx) == Just n -> nm
    | otherwise -> "*(" ++ ctype n ++ " *)&" ++ nm
  Nothing -> "*(volatile " ++ ctype n ++ " *)0x" ++ showHex a ""
cLval ctx e n
  | "sp0" `elem` regsOf e = "*(" ++ ctype n ++ " *)(" ++ cAddr ctx e ++ ")"
  | otherwise             = "*(volatile " ++ ctype n ++ " *)(" ++ cAddr ctx e ++ ")"

ctype :: Int -> String
ctype bits = "uint" ++ show bits ++ "_t"

-- ---------------------------------------------------------------------------
-- Expressions: C text with the IR's meaning
--
-- The IR's meaning ('Disasm.IR.Eval') is that every value is a 64-bit
-- pattern. C instead computes in the operands' promoted types (int,
-- unsigned, 64-bit) and may overflow, wrap at 32 bits, or shift past the
-- width (undefined). So every printed subexpression carries its C type and
-- a bound on its value, and the invariant
--
--     (uint64_t)(the C value) == the IR value,  with no undefined behaviour
--
-- is kept at each operator: an operation is printed in its natural C type
-- when the bound proves C computes the same value there (small firmware
-- arithmetic stays readable), and otherwise one operand is widened to
-- uint64_t first, which makes C compute modulo 2^64 like the IR. Checked
-- by property P3 (random expressions compiled with UBSan against Eval).
-- ---------------------------------------------------------------------------

-- | A C arithmetic type after integer promotion: signedness and width
-- (int, unsigned, int64_t, uint64_t).
data CT = CT { ctSigned :: !Bool, ctBits :: !Int }
  deriving Eq

u64T :: CT
u64T = CT False 64

-- | A printed subexpression. If not 'pNeg' its C value v satisfies
-- 0 <= v < 2^pW; if 'pNeg' it may be negative, in pW-bit signed range.
data P = P { pTxt :: String, pTy :: !CT, pNeg :: !Bool, pW :: !Int }

-- | The type of a variable or load of n bits, after promotion.
promoted :: Int -> CT
promoted n | n < 32    = CT True 32
           | n == 32   = CT False 32
           | otherwise = u64T

varP :: String -> Int -> P
varP t n = P t (promoted n) False (min 64 n)

-- | The usual arithmetic conversions of two promoted types.
common :: CT -> CT -> CT
common a b
  | ctBits a /= ctBits b = if ctBits a > ctBits b then a else b
  | otherwise            = CT (ctSigned a && ctSigned b) (ctBits a)

-- | Bits a non-negative value can have in the type without overflow.
cap :: CT -> Int
cap (CT sg n) = if sg then n - 1 else n

-- | Bits of the value as a signed number (a sign bit for non-negatives).
sw :: P -> Int
sw p = if pNeg p then pW p else pW p + 1

bitLen :: Integer -> Int
bitLen k = length (takeWhile (> 0) (iterate (`div` 2) k))

isLit :: String -> Bool
isLit t = not (null t) && all (`elem` "0123456789abcdefx") t

-- | Widen to uint64_t: the C value then equals the IR's pattern exactly.
widen :: P -> P
widen p
  | pTy p == u64T = p
  | isLit (pTxt p) = P (pTxt p ++ "ULL") u64T False (pW p)
  | otherwise = P ("(uint64_t)" ++ pTxt p) u64T False (if pNeg p then 64 else pW p)

-- | The unsigned type that computes the low nd bits right.
wideT :: Int -> CT
wideT nd = if nd <= 32 then CT False 32 else u64T

-- | Widen for a demand of nd bits: to unsigned (32-bit) when that is enough.
widenTo :: Int -> P -> P
widenTo nd p
  | nd > 32 = widen p
  | not (ctSigned (pTy p)) = p
  | isLit (pTxt p) = P (pTxt p ++ "u") (CT False 32) False (min 32 (pW p))
  | otherwise = P ("(uint32_t)" ++ pTxt p) (CT False 32) False (if pNeg p then 32 else min 32 (pW p))

-- | How many low bits of its left operand a non-modular operator reads.
lowBits :: BinOp -> Int
lowBits op = case op of
  Sar16 -> 16
  Sar32 -> 32
  SDiv  -> 32
  SMod  -> 32
  _     -> 64

unDemand :: UnOp -> Int
unDemand op = case op of
  SExt8  -> 8
  SExt16 -> 16
  SExt32 -> 32
  _      -> 64

modular :: BinOp -> Bool
modular op = op `elem` [Add, Sub, Mul, And, Or, Xor, Shl]

-- | A binary operator applied in uint64_t: widening one operand is enough,
-- the usual conversions then turn the other into its pattern mod 2^64.
-- (A literal is never the one widened when the other side can be.)
in64 :: String -> P -> P -> Int -> P
in64 = inW 64

-- | The same with a demand of nd bits: for a modular operator and nd <= 32,
-- unsigned 32-bit arithmetic gives the low bits right.
inW :: Int -> String -> P -> P -> Int -> P
inW nd op a b w =
  let ty = wideT nd
      ok p = not (ctSigned (pTy p)) && ctBits (pTy p) >= ctBits ty
      -- a signed 64-bit operand would make the common type signed 64-bit
      fix p = if ctSigned (pTy p) && ctBits (pTy p) == 64 then widenTo nd p else p
      (a0, b0) = (fix a, fix b)
      (a', b') | ok a0 || ok b0  = (a0, b0)
               | isLit (pTxt a0) = (a0, widenTo nd b0)
               | otherwise       = (widenTo nd a0, b0)
      t = common (pTy a') (pTy b')
  in P ("(" ++ pTxt a' ++ " " ++ op ++ " " ++ pTxt b' ++ ")") t False (min (ctBits t) w)

-- | In the natural common type.
nat :: String -> P -> P -> CT -> Bool -> Int -> P
nat op a b t neg w = P ("(" ++ pTxt a ++ " " ++ op ++ " " ++ pTxt b ++ ")") t neg w

relP :: String -> P -> P -> P
relP op a b = P ("(" ++ pTxt a ++ " " ++ op ++ " " ++ pTxt b ++ ")") (CT True 32) False 1

-- | Is the count's value certainly below 2^k?
below :: P -> Int -> Bool
below c k = not (pNeg c) && pW c <= k

cExpr :: Ctx -> Expr -> String
cExpr ctx e = pTxt (cP ctx 64 e)

-- | Print with a demand: only the low @nd@ bits of the value matter (the
-- context truncates, e.g. an assignment to a 32-bit variable). Operators
-- whose low bits depend only on their operands' low bits (+ - * & | ^ <<
-- ~ neg) pass the demand down and may then compute in a narrower unsigned
-- type; every other operator demands all 64 bits of its operands.
cP :: Ctx -> Int -> Expr -> P
cP ctx nd ex = case ex of
  Const k
    | k < 0, k >= negate (2 ^ (31 :: Int)) -> P ("-0x" ++ showHex (negate k) "") (CT True 32) True (bitLen (negate k) + 1)
    | k < 0          -> P ("0x" ++ showHex (k `mod` 2 ^ (64 :: Int)) "" ++ "ULL") u64T False 64
    | k < 10         -> P (show k) (CT True 32) False (bitLen k)
    | k < 2 ^ (31 :: Int) -> P ("0x" ++ showHex k "") (CT True 32) False (bitLen k)
    | k < 2 ^ (32 :: Int) -> P ("0x" ++ showHex k "") (CT False 32) False 32
    | k < 2 ^ (63 :: Int) -> P ("0x" ++ showHex k "") (CT True 64) False (bitLen k)
    | otherwise      -> P ("0x" ++ showHex (k `mod` 2 ^ (64 :: Int)) "" ++ "ULL") u64T False 64
  RegE r             -> varP r (cxBits ctx r)
  MemE (Const a) n | a >= 0, Just (MemVar nm) <- rmMemSym (cxRm ctx) a n
                   , M.lookup nm (cxGlobals ctx) /= Just n -> varP ("(" ++ ctype n ++ ")" ++ nm) n
  MemE a n           -> varP (cLval ctx a n) n
  -- x + 0xfff...f68 is x - 0x98 modulo 2^64
  Bin Add a (Const k) | k >= 2 ^ (63 :: Int), k < 2 ^ (64 :: Int) -> cP ctx nd (Bin Sub a (Const (2 ^ (64 :: Int) - k)))
  -- a constant mask needs only its own bits of the other operand
  Bin And a (Const m) | m > 0, m < 2 ^ (64 :: Int) ->
    binP nd And (cP ctx (min nd (bitLen m)) a) (cP ctx 64 (Const m))
  Bin op a b         -> let na | modular op = nd
                                 | otherwise  = lowBits op
                            nb | modular op && op /= Shl = nd
                               | op `elem` [SDiv, SMod] = 32
                               | otherwise = 64
                        in binP nd op (cP ctx na a) (cP ctx nb b)
  Un op a            -> unP nd op (cP ctx (if op `elem` [Neg, Inv] then nd else unDemand op) a)
  Sel c (Un SExt16 a) b | a == b ->
    -- c ? (sign-extended low 16 bits of a) : a, as a uint64_t
    P ("sext_if(" ++ cCond ctx c ++ ", " ++ cCond ctx a ++ ")") u64T False 64
  Sel c a b          ->
    let pc = cP ctx 64 c; pa = cP ctx nd a; pb = cP ctx nd b
        t = common (pTy pa) (pTy pb)
        sel x y ty neg w = P ("(" ++ pTxt pc ++ " ? " ++ pTxt x ++ " : " ++ pTxt y ++ ")") ty neg w
    in if not (pNeg pa) && not (pNeg pb) then sel pa pb t False (max (pW pa) (pW pb))
       else if ctSigned t then sel pa pb t True (max (sw pa) (sw pb))
       else let pa' = widenTo nd pa; pb' = widenTo nd pb; t' = common (pTy pa') (pTy pb')
            in sel pa' pb' t' False (ctBits t')
  Unk s              -> P s u64T False 64

binP :: Int -> BinOp -> P -> P -> P
binP nd op a b = case op of
  Add | nonneg, w1 <= cap t       -> nat "+" a b t False w1
      | ctSigned t, sgn1 <= ctBits t -> nat "+" a b t True sgn1
      | otherwise                 -> inW (if nonneg then min nd w1 else nd) "+" a b (if nonneg then w1 else 64)
  Sub | ctSigned t, sgn1 <= ctBits t -> nat "-" a b t True sgn1
      | otherwise                 -> inW nd "-" a b 64
  Mul | nonneg, pW a + pW b <= cap t -> nat "*" a b t False (pW a + pW b)
      | ctSigned t, sw a + sw b <= ctBits t -> nat "*" a b t True (sw a + sw b)
      | otherwise                 -> inW (if nonneg then min nd (pW a + pW b) else nd) "*" a b (if nonneg then pW a + pW b else 64)
  And | not (pNeg a) || not (pNeg b) ->
          let w = minimum ([ pW a | not (pNeg a) ] ++ [ pW b | not (pNeg b) ])
          in case b of
               -- a mask clearing low bits of a 32-bit unsigned value
               -- (a non-negative value below 2^32 is unchanged by unsigned)
               P t' _ _ _ | not (pNeg a), pW a <= 32, Just k <- litVal t', k >= 0xFF000000, k < 0xFFFFFFFF ->
                 P ("(" ++ pTxt a ++ " & ~" ++ (if 0xFFFFFFFF - k < 10 then show (0xFFFFFFFF - k) else "0x" ++ showHex (0xFFFFFFFF - k) "") ++ "u)") (common (pTy a) (CT False 32)) False (pW a)
               _ -> nat "&" a b t False w
      | ctSigned t                 -> nat "&" a b t True (max (sw a) (sw b))
      | otherwise                  -> inW nd "&" a b 64
  Or  -> orLike "|"
  Xor -> orLike "^"
  Shl -> case litVal (pTxt b) of
    Just k | k >= 64 -> P "0" (CT True 32) False 0
           | not (pNeg a), pW a + fromInteger k <= cap (pTy a) ->
               P ("(" ++ pTxt a ++ " << " ++ pTxt b ++ ")") (pTy a) False (pW a + fromInteger k)
           -- only the low nd bits are wanted: a shift in 32-bit unsigned
           | min nd (if pNeg a then 64 else pW a + fromInteger k) <= 32, k < 32 -> let a' = widenTo 32 a in
               P ("(" ++ pTxt a' ++ " << " ++ pTxt b ++ ")") (pTy a') False 32
           | otherwise -> shiftIn64 "<<" (if pNeg a then 64 else pW a + fromInteger k)
    Nothing -> shiftIn64 "<<" 64
  Shr -> case litVal (pTxt b) of
    Just k | k >= 64 -> P "0" (CT True 32) False 0
           | not (pNeg a), k >= toInteger (pW a) -> P "0" (CT True 32) False 0
           | not (pNeg a), k < toInteger (ctBits (pTy a)) ->
               P ("(" ++ pTxt a ++ " >> " ++ pTxt b ++ ")") (pTy a) False (pW a - fromInteger k)
           | otherwise -> shiftIn64 ">>" (64 - fromInteger k)
    Nothing | not (pNeg a), below b (log2 (ctBits (pTy a))) ->
                P ("(" ++ pTxt a ++ " >> " ++ pTxt b ++ ")") (pTy a) False (pW a)
            | otherwise -> shiftIn64 ">>" (if pNeg a then 64 else pW a)
  Sar16 -> sar 16
  Sar32 -> sar 32
  Sar64 -> sar 64
  SDiv  -> P ("((int32_t)" ++ pTxt a ++ " / " ++ s32 b ++ ")") (CT True 32) True 32
  SMod  -> P ("((int32_t)" ++ pTxt a ++ " % " ++ s32 b ++ ")") (CT True 32) True 32
  SDiv64 -> P ("((int64_t)" ++ pTxt a ++ " / " ++ s64 b ++ ")") (CT True 64) True 64
  SMod64 -> P ("((int64_t)" ++ pTxt a ++ " % " ++ s64 b ++ ")") (CT True 64) True 64
  UDiv | nonneg    -> nat "/" a b t False (pW a)
       | otherwise -> in64 "/" a b 64
  UMod | nonneg    -> nat "%" a b t False (min (pW a) (pW b))
       | otherwise -> in64 "%" a b 64
  UMulHi64 -> P ("(uint64_t)(((unsigned __int128)" ++ pTxt (widen a) ++ " * " ++ pTxt (widen b) ++ ") >> 64)") u64T False 64
  SMulHi64 -> P ("(uint64_t)(((__int128)(int64_t)" ++ pTxt a ++ " * (int64_t)" ++ pTxt b ++ ") >> 64)") u64T False 64
  Eq  -> eqLike "=="
  Ne  -> eqLike "!="
  Lt  -> sRel "<"
  Gt  -> sRel ">"
  Le  -> sRel "<="
  Ge  -> sRel ">="
  ULt -> uRel "<"
  UGt -> uRel ">"
  ULe -> uRel "<="
  UGe -> uRel ">="
  LAnd -> relP "&&" a b
  LOr  -> relP "||" a b
  where
    t = common (pTy a) (pTy b)
    nonneg = not (pNeg a) && not (pNeg b)
    w1 = max (pW a) (pW b) + 1
    sgn1 = max (sw a) (sw b) + 1
    orLike o
      | nonneg     = nat o a b t False (max (pW a) (pW b))
      | ctSigned t = nat o a b t True (max (sw a) (sw b))
      | otherwise  = inW nd o a b 64
    -- a shift computed in uint64_t; a count not known below 64 is guarded
    -- (the IR gives 0 for counts of 64 or more)
    shiftIn64 o w
      | Just _ <- litVal (pTxt b) = P ("(" ++ pTxt (widen a) ++ " " ++ o ++ " " ++ pTxt b ++ ")") u64T False (min 64 w)
      | below b 6 = P ("(" ++ pTxt (widen a) ++ " " ++ o ++ " " ++ pTxt b ++ ")") u64T False (min 64 w)
      | otherwise = P ((if o == "<<" then "shl64(" else "shr64(") ++ strip (pTxt a) ++ ", " ++ strip (pTxt b) ++ ")") u64T False (min 64 w)
    -- arithmetic shift of the low n bits, sign-extended; counts saturate
    sar n =
      let cnt = case litVal (pTxt b) of
                  Just k -> if k > 63 then "63" else pTxt b
                  Nothing -> pTxt b
          narrow = n < 64 && (maybe (below b 5) (< 32) (litVal (pTxt b)))
          plain = isLit (pTxt b) || below b 6
      in if not plain
           then P ("sar64(" ++ (if n < 64 then "(int" ++ show n ++ "_t)" else "") ++ pTxt a ++ ", " ++ strip (pTxt b) ++ ")") u64T False 64
         else if narrow
           then P ("((int" ++ show n ++ "_t)" ++ pTxt a ++ " >> " ++ cnt ++ ")") (CT True 32) True n
           else P ("((int64_t)" ++ (if n < 64 then "(int" ++ show n ++ "_t)" else "") ++ pTxt a ++ " >> " ++ cnt ++ ")")
                  (CT True 64) True 64
    s32 x = if isLit (pTxt x) && maybe False (< 2 ^ (31 :: Int)) (litVal (pTxt x)) then pTxt x else "(int32_t)" ++ pTxt x
    s64 x = if isLit (pTxt x) && maybe False (< 2 ^ (63 :: Int)) (litVal (pTxt x)) then pTxt x else "(int64_t)" ++ pTxt x
    eqLike o
      | nonneg || ctSigned t = relP o a b
      | otherwise            = relP o (fst (pair64 a b)) (snd (pair64 a b))
    sRel o
      | nonneg, pW a <= 63, pW b <= 63 = relP o a b
      | ctSigned t                     = relP o a b
      | otherwise = relP o (P ("(int64_t)" ++ pTxt a) (CT True 64) True 64) (P ("(int64_t)" ++ pTxt b) (CT True 64) True 64)
    uRel o
      | nonneg    = relP o a b
      | otherwise = relP o (fst (pair64 a b)) (snd (pair64 a b))
    pair64 x y | isLit (pTxt x) = (x, widen y)
               | otherwise      = (widen x, y)

unP :: Int -> UnOp -> P -> P
unP nd op a = case op of
  Neg | ctSigned (pTy a), sw a < ctBits (pTy a) -> P (minus (pTxt a)) (pTy a) True (sw a + 1)
      | otherwise -> let a' = widenTo nd a in P (minus (pTxt a')) (pTy a') False (ctBits (pTy a'))
  Not -> P ("!" ++ pTxt a) (CT True 32) False 1
  Inv | ctSigned (pTy a) -> P ("~" ++ pTxt a) (pTy a) True (sw a)
      | otherwise        -> let a' = widenTo nd a in P ("~" ++ pTxt a') (pTy a') False (ctBits (pTy a'))
  SExt8  -> P ("(int8_t)" ++ pTxt a) (CT True 32) True 8
  SExt16 -> P ("(int16_t)" ++ pTxt a) (CT True 32) True 16
  SExt32 -> P ("(int32_t)" ++ pTxt a) (CT True 32) True 32
  SExt64 -> a
  Popcnt -> P ("__builtin_popcountll(" ++ pTxt a ++ ")") (CT True 32) False 7
  -- the builtins are undefined for 0; the IR says 64 (GNU statement
  -- expression, so the operand is evaluated once)
  Ctz64  -> P ("({ uint64_t z_ = " ++ pTxt a ++ "; z_ ? (uint64_t)__builtin_ctzll(z_) : 64; })") u64T False 7
  Clz64  -> P ("({ uint64_t z_ = " ++ pTxt a ++ "; z_ ? (uint64_t)__builtin_clzll(z_) : 64; })") u64T False 7

-- | Negation: "- -x", never "--x" (a decrement).
minus :: String -> String
minus t@('-' : _) = "-(" ++ t ++ ")"
minus t = "-" ++ t

litVal :: String -> Maybe Integer
litVal t = case t of
  ('0' : 'x' : h) | not (null h), all (`elem` "0123456789abcdef") h -> Just (fst (head (readHex h)))
  _ | not (null t), all (`elem` "0123456789") t -> Just (read t)
  _ -> Nothing

log2 :: Int -> Int
log2 n = length (takeWhile (< n) (iterate (* 2) 1))

-- | Print one expression as C (for tests): variable widths from the
-- function given.
printExpr :: RegModel -> (String -> Int) -> Expr -> String
printExpr rm bits = cCond (Ctx rm M.empty M.empty bits (const []))

-- | Print one expression whose value is kept only to its low nd bits.
printExprN :: RegModel -> (String -> Int) -> Int -> Expr -> String
printExprN rm bits nd = cValN (Ctx rm M.empty M.empty bits (const [])) nd

-- | An expression in a position that supplies its own parentheses.
cCond :: Ctx -> Expr -> String
cCond ctx e = strip (cExpr ctx e)

-- | An address: only the CPU's address bits matter.
cAddr :: Ctx -> Expr -> String
cAddr ctx e = strip (pTxt (cP ctx (rmAddrBits (cxRm ctx)) e))

strip :: String -> String
strip str = case str of
  s@('(' : '{' : _) -> s                     -- a GNU statement expression
  s@('(' : _) | balanced (init (tail s)) -> init (tail s)
  s -> s
  where
    balanced = go (0 :: Int)
    go n [] = n == 0
    go n (c:cs) | c == '(' = go (n + 1) cs
                | c == ')' = n > 0 && go (n - 1) cs
                | otherwise = go n cs

hexA :: Word64 -> String
hexA = flip showHex ""
