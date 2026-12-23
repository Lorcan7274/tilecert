/-
  TileCert/Isa/Sass/Types.lean — SASS audit data structures and low-level
  SASS line, register, and operand parsers.
-/
import TileCert.Hardware.BankModel
import TileCert.Hardware.CoalesceModel
import TileCert.Hardware.DescriptorModel
import TileCert.Hardware.TmemModel
import TileCert.Hardware.OptimizerModel
import TileCert.Hardware.Parametric
import TileCert.Isa.Common
import TileCert.Isa.OverflowSoundness
import TileCert.Isa.BarrierSoundness
import TileCert.Isa.Sass.Semantics

namespace TileCert.Isa

open TileCert.Hardware

/-! ### 2. SASS Audit Data Structures -/

/-- Shared-memory access site result from auditing a compiled NVIDIA SASS function. -/
structure SassSiteResult where
  pc               : Nat
  opcode           : String
  kind             : AccessKind
  accessWidth      : AccessWidth
  activeMask       : Nat
  activeLanes      : Nat
  inLoop           : Bool
  sampleAddrs      : Array Nat      -- 32-lane byte addresses
  bankConflictFree : Bool
  maxWay           : Nat
  excessWavefronts : Nat
  misaligned       : Bool
  writeRace        : Bool
  hasParamBase     : Bool           -- address includes a uniform constant-bank base
  resolved         : Bool           -- true if concrete 32-lane address was recovered
  idempotentRedMask : Option Nat := none -- non-zero XOR symmetry mask when colliding STS is proved idempotent
  sourceFile       : Option String := none
  sourceLine       : Option Nat := none
  deriving Repr

/-- Parametric shared-memory access site whose address is affine in a `c[0x0][off]` runtime stride. -/
structure SassParamSiteResult where
  pc                : Nat
  opcode            : String
  kind              : AccessKind
  accessWidth       : AccessWidth
  accessBytes       : Nat
  isStore           : Bool
  activeMask        : Nat
  activeLanes       : Nat
  inLoop            : Bool
  paramName         : String
  modulus           : Nat
  alignStep         : Nat
  verdict           : ParamVerdict
  precondition      : String
  goodResidues      : List Nat
  badResidues       : List Nat
  worstWay          : Nat
  worstWitness      : Option Nat
  periodicityProved : Bool := false
  proofMethod       : String := "bounded_sample"
  sourceFile        : Option String := none
  sourceLine        : Option Nat := none
  deriving Repr

/-- Global-memory access site result (32-byte sector coalescing via `CoalesceModel`). -/
structure SassGlobalSiteResult where
  pc              : Nat
  opcode          : String
  isStore         : Bool
  bytesPerLane    : Nat
  inLoop          : Bool
  distinctSectors : Nat
  optimalSectors  : Nat
  coalesced       : Bool
  resolved        : Bool
  sourceFile      : Option String := none
  sourceLine      : Option Nat := none
  deriving Repr

/-- SASS TMA / bulk-copy site audit result (`UTMALDG`, `UTMASTG`, `UBLKCP`). -/
structure SassTmaSiteResult where
  pc         : Nat
  opcode     : String
  direction  : String           -- "load" or "store"
  smemAddr   : Option Nat := none
  aligned16  : Option Bool := none
  kbMask     : UInt32 := 0
  kbVal      : UInt32 := 0
  ok         : Bool := true
  errors     : Array String := #[]
  sourceFile : Option String := none
  sourceLine : Option Nat := none
  deriving Repr

/-- SASS 64-bit matrix descriptor site audit result (`HGMMA`/`QGMMA`/`IGMMA`/`BGMMA` & `UTC*MMA`/`UTCCP`). -/
structure SassDescSiteResult where
  pc             : Nat
  opcode         : String
  kind           : String           -- "wgmma" or "umma"
  regName        : String           -- e.g. "UR12"
  swizzleMode    : String
  lboBytes       : Option Nat := none
  sboBytes       : Option Nat := none
  baseOffset     : Option Nat := none
  startAddrBytes : Option Nat := none
  kbMask         : UInt64 := 0
  kbVal          : UInt64 := 0
  status         : String           -- "certified" | "verified_hi32" | "unresolved" | "invalid"
  ok             : Bool := true
  errors         : Array String := #[]
  sourceFile     : Option String := none
  sourceLine     : Option Nat := none
  deriving Repr

/-- SASS Blackwell Tensor Memory site audit result (`LDTM`, `STTM`, `UTCCP`, `UTC*MMA`). -/
structure SassTmemSiteResult where
  pc         : Nat
  opcode     : String
  kind       : String           -- "ldtm" | "sttm" | "utccp" | "mma"
  row        : Option Nat := none
  col        : Option Nat := none
  cols       : Nat := 0
  rawAddr    : Option UInt32 := none
  shape      : Option TmemShape := none
  mult       : Nat := 1
  packing    : TmemPacking := .packed
  inBounds   : Option Bool := none
  waitHazard : Bool := false
  ok         : Bool := true
  errors     : Array String := #[]
  sourceFile : Option String := none
  sourceLine : Option Nat := none
  deriving Repr

/-- Per-kernel SASS instruction & `sass-king` anti-pattern summary. -/
structure SassPatternStats where
  lds8       : Nat := 0
  lds16      : Nat := 0
  lds32      : Nat := 0
  lds64      : Nat := 0
  lds128     : Nat := 0
  sts8       : Nat := 0
  sts16      : Nat := 0
  sts32      : Nat := 0
  sts64      : Nat := 0
  sts128     : Nat := 0
  ldsm       : Nat := 0
  stsm       : Nat := 0
  ldgsts     : Nat := 0
  atoms      : Nat := 0
  ldgNarrow            : Nat := 0   -- LDG.E.{U8,S8,U16,S16} narrow global loads
  ldg32                : Nat := 0
  ldg64                : Nat := 0
  ldg128               : Nat := 0
  stgNarrow            : Nat := 0   -- STG.E.{U8,S8,U16,S16} narrow global stores
  stg32                : Nat := 0
  stg64                : Nat := 0
  stg128               : Nat := 0
  globalDevecBursts    : Nat := 0   -- >=4 contiguous same-base narrow global ops (vectorizable)
  globalDevecHotBursts : Nat := 0   -- hot-loop global de-vectorization bursts
  ldlSpills  : Nat := 0   -- PATTERN-09: local-memory register spill loads
  stlSpills  : Nat := 0   -- PATTERN-09: local-memory register spill stores
  hotSpills  : Nat := 0   -- PATTERN-09: LDL/STL inside detected loops
  mufuOps    : Nat := 0   -- PATTERN-12: MUFU slowpath ops
  localCalls : Nat := 0   -- PATTERN-26: local CALL instructions
  mmaOps     : Nat := 0   -- PATTERN-02/03/04: HMMA/QMMA/OMMA/WGMMA/UTC*MMA
  tmaOps               : Nat := 0   -- SM90+/SM100+ TMA & bulk-copy ops (UTMALDG/UTMASTG/UBLKCP)
  tmemOps              : Nat := 0   -- SM100+ Blackwell TMEM ops (LDTM/STTM/UTCCP)
  hotNumericSlowpaths  : Nat := 0   -- hot-loop CALL slowpaths (IEEE div/transcendentals)
  hotAccidentalFp64    : Nat := 0   -- hot-loop F32->F64->DALU->F32 accidental promotion ops
  hotIntDivOps         : Nat := 0   -- hot-loop emulated int div/rem (I2F + MUFU.RCP + F2I)
  hotFp16ScalarOps     : Nat := 0   -- hot-loop scalar HADD/HMUL/HFMA ops (with 0 packed H*2)
  deriving Repr

/-- Complete audit report for one SASS function (`Function : <name>`). -/
structure SassKernelResult where
  name             : String
  arch             : String
  totalInstrs      : Nat
  sites            : Array SassSiteResult
  parametricSites  : Array SassParamSiteResult := #[]
  globalSites      : Array SassGlobalSiteResult
  tmaSites         : Array SassTmaSiteResult := #[]
  descSites        : Array SassDescSiteResult := #[]
  tmemSites        : Array SassTmemSiteResult := #[]
  stats            : SassPatternStats
  conflictSites    : Nat
  unresolvedSites  : Nat
  errorSites       : Nat
  warnings         : Array String
  overflowFindings : Array IsaOverflowFinding := #[]
  verifiedAddressBounds : Array VerifiedAddressBound := #[]
  verifiedAddrIr   : List AddrIrInstr := []
  addrIrCertStatus : String := "none"
  loopWarFindings  : Array LoopWarFinding := #[]
  barrierCertStatus : String := "none"
  deriving Repr

/-! ### 3. Low-Level SASS Line & Operand Parsing -/

/-- Parse decimal or `0x`-prefixed hex integer (with optional leading `-`). -/
@[inline] def parseSassInt (raw : String) : Option Int := parseIntHexDec? raw

def intToU32 (x : Int) : UInt32 :=
  if x ≥ 0 then UInt32.ofNat x.toNat
  else 0 - UInt32.ofNat (-x).toNat

/-- Parse hex PC token like `/*00a0*/` at the start of a trimmed SASS line. -/
def parseLeadingPc (s : String) : Option (Nat × String) := Id.run do
  let n := s.utf8ByteSize
  if n < 5 || fastByteAt s 0 != 47 || fastByteAt s 1 != 42 then return none
  let mut i := 2
  let mut acc : Nat := 0
  let mut digits := 0
  while i < n do
    let b := fastByteAt s i
    if b == 42 && i + 1 < n && fastByteAt s (i + 1) == 47 then -- "*/"
      return if digits == 0 then none else some (acc, fastTrimSlice s (i + 2) n)
    let some d := hexDigitVal? b | return none
    acc := acc * 16 + d
    digits := digits + 1
    i := i + 1
  return none

/-- Strip trailing `; /* 0x... */` and SM120 `&wr=...`/`?trans1` scoreboard annotations from a SASS line. -/
def stripSassTrail (s : String) : String := Id.run do
  let n := s.utf8ByteSize
  let mut i := 0
  let mut depth : Nat := 0
  while i < n do
    let b := fastByteAt s i
    if b == 91 then depth := depth + 1 -- '['
    else if b == 93 && depth > 0 then depth := depth - 1 -- ']'
    else if depth == 0 then
      if b == 59 || b == 38 || b == 63 then -- ';', '&', '?'
        return fastTrimSlice s 0 i
      if b == 47 && i + 1 < n && fastByteAt s (i + 1) == 42 then -- "/*"
        return fastTrimSlice s 0 i
    i := i + 1
  return trimStr s

/-- Split comma-separated operands respecting `[...]` brackets. -/
@[inline] def splitSassOps (s : String) : Array String :=
  splitDelimitedOps s 91 93

/-- Strip SASS operand suffixes like `.reuse`, `.64`, `.X16`, `.H1_H0`, `.B0`. -/
@[inline] def stripRegModifiers (tok : String) : String :=
  fastBeforeDot (trimStr tok)

/-- Parse a SASS vector/uniform register name (`R0`..`R255`, `RZ`, `UR0`..`UR63`, `URZ`). -/
inductive SassReg where
  | r (idx : Nat)
  | rz
  | ur (idx : Nat)
  | urz
  deriving Repr, BEq

def parseSassReg (raw : String) : Option SassReg := Id.run do
  let s := stripRegModifiers raw
  if s == "RZ" then return some .rz
  if s == "URZ" then return some .urz
  let n := s.utf8ByteSize
  if n ≥ 2 && fastByteAt s 0 == 82 then -- 'R'
    match parseSassInt (fastSlice s 1 n) with
    | some k => if k ≥ 0 then return some (.r k.toNat) else return none
    | none => return none
  if n ≥ 3 && fastByteAt s 0 == 85 && fastByteAt s 1 == 82 then -- "UR"
    match parseSassInt (fastSlice s 2 n) with
    | some k => if k ≥ 0 then return some (.ur k.toNat) else return none
    | none => return none
  return none

/-- Parse predicate name `P0`..`P6`, `PT`, `UP0`..`UP6`, `UPT` (with optional `!`). -/
def parsePredToken (raw : String) : Option (Bool × Bool × Nat) := Id.run do
  -- Returns (isNegated, isUniform, predIdx) where predIdx = 7 means PT/UPT.
  let s0 := trimStr raw
  if s0.isEmpty then return none
  let neg := fastByteAt s0 0 == 33 -- '!'
  let s := if neg then fastSlice s0 1 s0.utf8ByteSize else s0
  if s == "PT" then return some (neg, false, 7)
  if s == "UPT" then return some (neg, true, 7)
  let n := s.utf8ByteSize
  if n ≥ 2 && fastByteAt s 0 == 80 then -- 'P'
    match parseSassInt (fastSlice s 1 n) with
    | some k => if k ≥ 0 && k ≤ 6 then return some (neg, false, k.toNat) else return none
    | none => return none
  if n ≥ 3 && fastByteAt s 0 == 85 && fastByteAt s 1 == 80 then -- "UP"
    match parseSassInt (fastSlice s 2 n) with
    | some k => if k ≥ 0 && k ≤ 6 then return some (neg, true, k.toNat) else return none
    | none => return none
  return none

/-- Parsed single SASS instruction. -/
structure SassInstr where
  pc         : Nat
  guard      : Option (Bool × Bool × Nat) -- optional `@P0` / `@!P0` / `@UP0`
  opcode     : String
  baseOp     : String                     -- prefix before first `.`
  operands   : Array String
  sourceFile : Option String := none
  sourceLine : Option Nat := none
  deriving Repr, Inhabited

/-- Parse `cuobjdump --dump-sass -lineinfo` / `nvdisasm -g` directive:
    `//## File "/path/to/file.cu", line 142[, inlined at ...]` -/
def parseLineInfoComment (line : String) : Option (String × Nat) := Id.run do
  let s := trimStr line
  if !fastHasSub s "//## File \"" then return none
  let parts := s.splitOn "//## File \""
  if parts.length < 2 then return none
  let rest := parts[1]!
  let qParts := rest.splitOn "\""
  if qParts.length < 2 then return none
  let filePath := qParts[0]!
  let afterFile := qParts[1]!
  let lParts := afterFile.splitOn "line "
  if lParts.length < 2 then return none
  let numTail := trimStr lParts[1]!
  let n := numTail.utf8ByteSize
  let mut acc : Nat := 0
  let mut digits := 0
  for i in [0:n] do
    let b := fastByteAt numTail i
    if 48 ≤ b && b ≤ 57 then
      acc := acc * 10 + (b.toNat - 48)
      digits := digits + 1
    else
      break
  if digits == 0 then return none
  return some (filePath, acc)

def parseSassLine (line : String) (srcFile : Option String := none)
    (srcLine : Option Nat := none) : Option SassInstr := Id.run do
  let s0 := trimStr line
  let some (pc, rest0) := parseLeadingPc s0 | return none
  let rest1 := stripSassTrail rest0
  if rest1.isEmpty then return none
  let mut guard : Option (Bool × Bool × Nat) := none
  let mut rest := rest1
  if fastByteAt rest 0 == 64 then -- '@'
    let (gTok, afterG) := fastSplitFirstWs rest
    guard := parsePredToken (fastSlice gTok 1 gTok.utf8ByteSize)
    rest := trimStr afterG
  if rest.isEmpty then return none
  let (op, opStr) := fastSplitFirstWs rest
  if op.isEmpty then return none
  let baseOp := fastBeforeDot op
  let operands := if opStr.isEmpty then #[] else splitSassOps opStr
  return some { pc, guard, opcode := op, baseOp, operands, sourceFile := srcFile, sourceLine := srcLine }


end TileCert.Isa
