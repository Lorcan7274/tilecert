/-
  TileCert.Isa.SassIsa
  ====================
  Native NVIDIA SASS (`cuobjdump --dump-sass` / `nvdisasm`) parser, abstract
  evaluator, bank-conflict & coalescing auditor, and Lean 4 certificate emitter.

  Addresses NVIDIA's `ptxas` PTX -> SASS gap by auditing compiled machine
  instructions directly across SM80–SM121a (Ampere, Ada, Hopper, Blackwell),
  grounded in `florianmattana/sass-king` SM89/SM120 ISA pattern specs.

  Zero external dependencies (Lean 4 core `Init` + `Std` only).
  All theorems are kernel-checked with zero `sorry` and zero `native_decide`.
-/

import Std.Data.HashMap
import TileCert.Hardware.BankModel
import TileCert.Hardware.CoalesceModel
import TileCert.Hardware.OptimizerModel
import TileCert.Hardware.Parametric
import TileCert.Isa.Common

namespace TileCert.Isa

open TileCert.Hardware

/-! ### 1. Verified `LOP3.LUT` Semantics (`BitVec 32`) -/

/-- Exact 3-input NVIDIA `LOP3.LUT` bitwise truth-table evaluator on `BitVec 32`.
    Matches PTX `lop3.b32` and SASS `LOP3.LUT`:
    `Ta = 0xF0` (bits 4..7), `Tb = 0xCC` (bits 2,3,6,7), `Tc = 0xAA` (bits 1,3,5,7). -/
def evalLop3Bv (a b c : BitVec 32) (lut : UInt8) : BitVec 32 :=
  let m (bit : Nat) : BitVec 32 :=
    if (lut.toNat >>> bit) &&& 1 == 1 then ~~~(0#32) else 0#32
  (m 0 &&& (~~~a &&& ~~~b &&& ~~~c)) |||
  (m 1 &&& (~~~a &&& ~~~b &&&    c)) |||
  (m 2 &&& (~~~a &&&    b &&& ~~~c)) |||
  (m 3 &&& (~~~a &&&    b &&&    c)) |||
  (m 4 &&& (   a &&& ~~~b &&& ~~~c)) |||
  (m 5 &&& (   a &&& ~~~b &&&    c)) |||
  (m 6 &&& (   a &&&    b &&& ~~~c)) |||
  (m 7 &&& (   a &&&    b &&&    c))

/-- Fast `UInt32` wrapper around `evalLop3Bv` for compiled SASS auditing. -/
@[inline] def evalLop3U32 (a b c : UInt32) (lut : UInt8) : UInt32 :=
  UInt32.ofBitVec (evalLop3Bv a.toBitVec b.toBitVec c.toBitVec lut)

private theorem bv32_allOnes_getElem (i : Nat) (hi : i < 32) : (4294967295#32)[i] = true := by
  revert i hi; decide

theorem evalLop3Bv_and (a b c : BitVec 32) :
    evalLop3Bv a b c 0xc0 = a &&& b := by
  ext i; simp [evalLop3Bv, bv32_allOnes_getElem]; cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl

theorem evalLop3Bv_or (a b c : BitVec 32) :
    evalLop3Bv a b c 0xfc = a ||| b := by
  ext i; simp [evalLop3Bv, bv32_allOnes_getElem]; cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl

theorem evalLop3Bv_xor (a b c : BitVec 32) :
    evalLop3Bv a b c 0x3c = a ^^^ b := by
  ext i; simp [evalLop3Bv, bv32_allOnes_getElem]; cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl

theorem evalLop3Bv_xor3 (a b c : BitVec 32) :
    evalLop3Bv a b c 0x96 = a ^^^ b ^^^ c := by
  ext i; simp [evalLop3Bv, bv32_allOnes_getElem]; cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl

theorem evalLop3Bv_not_b (a b c : BitVec 32) :
    evalLop3Bv a b c 0x33 = ~~~b := by
  ext i; simp [evalLop3Bv, bv32_allOnes_getElem]; cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl

theorem evalLop3Bv_xor_or (a b c : BitVec 32) :
    evalLop3Bv a b c 0x1e = a ^^^ (b ||| c) := by
  ext i; simp [evalLop3Bv, bv32_allOnes_getElem]; cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl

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
  ldg32      : Nat := 0
  ldg64      : Nat := 0
  ldg128     : Nat := 0
  stg32      : Nat := 0
  stg64      : Nat := 0
  stg128     : Nat := 0
  ldlSpills  : Nat := 0   -- PATTERN-09: local-memory register spill loads
  stlSpills  : Nat := 0   -- PATTERN-09: local-memory register spill stores
  hotSpills  : Nat := 0   -- PATTERN-09: LDL/STL inside detected loops
  mufuOps    : Nat := 0   -- PATTERN-12: MUFU slowpath ops
  localCalls : Nat := 0   -- PATTERN-26: local CALL instructions
  mmaOps     : Nat := 0   -- PATTERN-02/03/04: HMMA/QMMA/OMMA/WGMMA/UTC*MMA
  deriving Repr

/-- Complete audit report for one SASS function (`Function : <name>`). -/
structure SassKernelResult where
  name             : String
  arch             : String
  totalInstrs      : Nat
  sites            : Array SassSiteResult
  parametricSites  : Array SassParamSiteResult := #[]
  globalSites      : Array SassGlobalSiteResult
  stats            : SassPatternStats
  conflictSites    : Nat
  unresolvedSites  : Nat
  errorSites       : Nat
  warnings         : Array String
  deriving Repr

/-! ### 3. Low-Level SASS Line & Operand Parsing -/

private def hexDigitVal (b : UInt8) : Option Nat :=
  if 48 ≤ b && b ≤ 57 then some (b.toNat - 48)
  else if 97 ≤ b && b ≤ 102 then some (b.toNat - 87)
  else if 65 ≤ b && b ≤ 70 then some (b.toNat - 55)
  else none

/-- Parse decimal or `0x`-prefixed hex integer (with optional leading `-`). -/
private def parseSassInt (raw : String) : Option Int := Id.run do
  let s := trimStr raw
  if s.isEmpty then return none
  let neg := fastByteAt s 0 == 45 -- '-'
  let body := if neg then fastSlice s 1 s.utf8ByteSize else s
  let n := body.utf8ByteSize
  if n == 0 then return none
  let mut acc : Nat := 0
  if n ≥ 2 && fastByteAt body 0 == 48 &&
     (fastByteAt body 1 == 120 || fastByteAt body 1 == 88) then
    if n == 2 then return none
    for i in [2:n] do
      let some d := hexDigitVal (fastByteAt body i) | return none
      acc := acc * 16 + d
  else
    for i in [0:n] do
      let b := fastByteAt body i
      if 48 ≤ b && b ≤ 57 then acc := acc * 10 + (b.toNat - 48)
      else return none
  return some (if neg then -(Int.ofNat acc) else Int.ofNat acc)

private def intToU32 (x : Int) : UInt32 :=
  if x ≥ 0 then UInt32.ofNat x.toNat
  else 0 - UInt32.ofNat (-x).toNat

/-- Parse hex PC token like `/*00a0*/` at the start of a trimmed SASS line. -/
private def parseLeadingPc (s : String) : Option (Nat × String) := Id.run do
  let n := s.utf8ByteSize
  if n < 5 || fastByteAt s 0 != 47 || fastByteAt s 1 != 42 then return none
  let mut i := 2
  let mut acc : Nat := 0
  let mut digits := 0
  while i < n do
    let b := fastByteAt s i
    if b == 42 && i + 1 < n && fastByteAt s (i + 1) == 47 then -- "*/"
      return if digits == 0 then none else some (acc, fastTrimSlice s (i + 2) n)
    let some d := hexDigitVal b | return none
    acc := acc * 16 + d
    digits := digits + 1
    i := i + 1
  return none

/-- Strip trailing `; /* 0x... */` and SM120 `&wr=...`/`?trans1` scoreboard annotations from a SASS line. -/
private def stripSassTrail (s : String) : String := Id.run do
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
private def splitSassOps (s : String) : Array String := Id.run do
  let n := s.utf8ByteSize
  let mut out : Array String := #[]
  let mut start := 0
  let mut depth : Nat := 0
  let mut i := 0
  while i < n do
    let b := fastByteAt s i
    if b == 91 then depth := depth + 1 -- '['
    else if b == 93 && depth > 0 then depth := depth - 1 -- ']'
    else if b == 44 && depth == 0 then -- ','
      let tok := fastTrimSlice s start i
      if !tok.isEmpty then out := out.push tok
      start := i + 1
    i := i + 1
  let tail := fastTrimSlice s start n
  if !tail.isEmpty then out := out.push tail
  return out

/-- Strip SASS operand suffixes like `.reuse`, `.64`, `.X16`, `.H1_H0`, `.B0`. -/
private def stripRegModifiers (tok : String) : String := Id.run do
  let s := trimStr tok
  let n := s.utf8ByteSize
  for i in [0:n] do
    if fastByteAt s i == 46 then -- '.'
      return fastSlice s 0 i
  return s

/-- Parse a SASS vector/uniform register name (`R0`..`R255`, `RZ`, `UR0`..`UR63`, `URZ`). -/
private inductive SassReg where
  | r (idx : Nat)
  | rz
  | ur (idx : Nat)
  | urz
  deriving Repr, BEq

private def parseSassReg (raw : String) : Option SassReg := Id.run do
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
private def parsePredToken (raw : String) : Option (Bool × Bool × Nat) := Id.run do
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
private structure SassInstr where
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
private def parseLineInfoComment (line : String) : Option (String × Nat) := Id.run do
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

private def parseSassLine (line : String) (srcFile : Option String := none)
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

/-! ### 4. Abstract 32-Lane Register Evaluator -/

/-- 32-lane abstract value for NVIDIA SASS vector & uniform registers.
    `affine paramName base coeff` tracks exact linear dependence `base[l] + coeff[l] * P`
    on a constant-bank runtime parameter `c[0x0][off]`. -/
private inductive SassVal where
  | unif (v : UInt32) (paramBase : Bool := false)
  | vec (vals : Array UInt32) (paramBase : Bool := false)
  | affine (paramName : String) (base : Array UInt32) (coeff : Array UInt32) (paramBase : Bool := true)
  | unknown
  deriving Repr, BEq

namespace SassVal

@[inline] def isParamBase : SassVal → Bool
  | .unif _ pb | .vec _ pb | .affine _ _ _ pb => pb
  | .unknown => false

/-- Return `some v` if all 32 elements of `a` equal `v`. -/
def uniformElem? (a : Array UInt32) : Option UInt32 := Id.run do
  if a.size != 32 then return none
  let v0 := a[0]!
  for i in [1:32] do
    if a[i]! != v0 then return none
  return some v0

/-- Return `true` if all active lanes in `mask` share the same value in `a`. -/
def uniformOnMask (mask : Nat) (a : Array UInt32) : Bool := Id.run do
  if a.size != 32 then return false
  let mut first : Option UInt32 := none
  for i in [0:32] do
    if mask.testBit i then
      match first with
      | none => first := some a[i]!
      | some v0 => if a[i]! != v0 then return false
  return true

private def zip32 (f : UInt32 → UInt32 → UInt32) (a b : Array UInt32) : Array UInt32 := Id.run do
  let mut out := Array.mkEmpty 32
  for i in [0:32] do out := out.push (f a[i]! b[i]!)
  return out

def toVec32 : SassVal → Option (Array UInt32)
  | .unif v _ => some (Array.replicate 32 v)
  | .vec a _  => if a.size == 32 then some a else none
  | .affine _ _ _ _ | .unknown => none

def mapUnary (f : UInt32 → UInt32) : SassVal → SassVal
  | .unif v pb => .unif (f v) pb
  | .vec a pb  => .vec (a.map f) pb
  | .affine _ _ _ _ | .unknown => .unknown

def mapBinary (f : UInt32 → UInt32 → UInt32) : SassVal → SassVal → SassVal
  | .unif a pa, .unif b pb => .unif (f a b) (pa || pb)
  | .unif a pa, .vec bs pb => .vec (bs.map (fun b => f a b)) (pa || pb)
  | .vec as pa, .unif b pb => .vec (as.map (fun a => f a b)) (pa || pb)
  | .vec as pa, .vec bs pb =>
      if as.size == 32 && bs.size == 32 then .vec (zip32 f as bs) (pa || pb) else .unknown
  | _, _ => .unknown

def mapTernary (f : UInt32 → UInt32 → UInt32 → UInt32) (x y z : SassVal) : SassVal :=
  match x, y, z with
  | .unif a pa, .unif b pb, .unif c pc => .unif (f a b c) (pa || pb || pc)
  | _, _, _ =>
      match x.toVec32, y.toVec32, z.toVec32 with
      | some ax, some ay, some az => Id.run do
          let mut out := Array.mkEmpty 32
          for i in [0:32] do out := out.push (f ax[i]! ay[i]! az[i]!)
          return .vec out (x.isParamBase || y.isParamBase || z.isParamBase)
      | _, _, _ => .unknown

/-- Exact negation preserving 1-parameter affine form. -/
def neg : SassVal → SassVal
  | .affine pn b c pb => .affine pn (b.map (0 - ·)) (c.map (0 - ·)) pb
  | v => v.mapUnary (0 - ·)

/-- Exact constant left-shift (`* 2^s`) preserving 1-parameter affine form. -/
def shlConst (x : SassVal) (s : UInt32) : SassVal :=
  match x with
  | .affine pn b c pb => .affine pn (b.map (· <<< s)) (c.map (· <<< s)) pb
  | v => v.mapUnary (· <<< s)

/-- Exact addition preserving 1-parameter affine constant-bank expressions. -/
def add (x y : SassVal) : SassVal :=
  match x, y with
  | .affine p1 b1 c1 pb1, .affine p2 b2 c2 pb2 =>
      if p1 == p2 then
        let b := zip32 (· + ·) b1 b2
        let c := zip32 (· + ·) c1 c2
        if uniformElem? c == some 0 then .vec b (pb1 || pb2)
        else .affine p1 b c (pb1 || pb2)
      else if (uniformElem? c1).isSome then
        -- Uniform constant-bank base `p1` + strided `p2`: bank differences depend only on `p2`.
        .affine p2 (zip32 (· + ·) b1 b2) c2 true
      else if (uniformElem? c2).isSome then
        .affine p1 (zip32 (· + ·) b1 b2) c1 true
      else .unknown
  | .affine pn b c pb, other =>
      match other.toVec32 with
      | some ov => .affine pn (zip32 (· + ·) b ov) c (pb || other.isParamBase)
      | none    => .unknown
  | other, .affine pn b c pb =>
      match other.toVec32 with
      | some ov => .affine pn (zip32 (· + ·) ov b) c (pb || other.isParamBase)
      | none    => .unknown
  | _, _ => mapBinary (· + ·) x y

/-- Sound multiplication:
    1. ONLY true constant `0` (`paramBase == false`, e.g. `RZ`/`URZ`/`SR_CTAID.X=0`) annihilates.
       Constant-bank parameters (`c[0x0][off]`) NEVER annihilate!
    2. Multiplying a concrete non-param value by a 1-parameter `.affine` preserves affine form. -/
def mul (x y : SassVal) : SassVal :=
  match x, y with
  | .unif 0 false, _ => .unif 0 false
  | _, .unif 0 false => .unif 0 false
  | .affine pn b c _, other =>
      if other.isParamBase then .unknown
      else match other.toVec32 with
        | some ov => .affine pn (zip32 (· * ·) b ov) (zip32 (· * ·) c ov) true
        | none    => .unknown
  | other, .affine pn b c _ =>
      if other.isParamBase then .unknown
      else match other.toVec32 with
        | some ov => .affine pn (zip32 (· * ·) ov b) (zip32 (· * ·) ov c) true
        | none    => .unknown
  | _, _ => mapBinary (· * ·) x y

end SassVal

private structure SassState where
  rRegs          : Std.HashMap Nat SassVal := {}
  urRegs         : Std.HashMap Nat SassVal := {}
  pMasks         : Std.HashMap Nat Nat     := {}  -- P0..P6 32-lane active masks
  upVals         : Std.HashMap Nat Bool    := {}  -- UP0..UP6 uniform predicates
  localMem       : Std.HashMap Nat SassVal := {}  -- stack slots `[R1+off]` from `STL`/`LDL`
  activeWarpMask : Nat                     := fullWarpMask32
  seenCondBranch : Bool                    := false

private instance : Inhabited SassState := ⟨{}⟩

namespace SassState

def getReg (st : SassState) : SassReg → SassVal
  | .rz     => .unif 0 false
  | .urz    => .unif 0 false
  | .r idx  => st.rRegs.getD idx .unknown
  | .ur idx => st.urRegs.getD idx .unknown

def setReg (st : SassState) (reg : SassReg) (v : SassVal) : SassState :=
  match reg with
  | .rz | .urz => st
  | .r idx     => { st with rRegs := st.rRegs.insert idx v }
  | .ur idx    => { st with urRegs := st.urRegs.insert idx v }

/-- Write a register with exact per-lane SASS predication semantics:
    on active lanes (`mask.testBit i`) store `v[i]`; on inactive lanes keep `old[i]` (or `0` if uninit). -/
def setRegMasked (st : SassState) (reg : SassReg) (mask : Nat) (v : SassVal) : SassState :=
  if mask == 0 then st
  else if mask == fullWarpMask32 then st.setReg reg v
  else
    match reg with
    | .rz | .urz => st
    | .ur idx =>
        -- Uniform register write under non-zero mask
        { st with urRegs := st.urRegs.insert idx v }
    | .r idx =>
        match v.toVec32 with
        | some nv =>
            let oldv := (st.getReg reg).toVec32.getD (Array.replicate 32 0)
            let merged := Id.run do
              let mut out := Array.mkEmpty 32
              for i in [0:32] do
                out := out.push (if mask.testBit i then nv[i]! else oldv[i]!)
              return out
            { st with rRegs := st.rRegs.insert idx (.vec merged (v.isParamBase || (st.getReg reg).isParamBase)) }
        | none => { st with rRegs := st.rRegs.insert idx .unknown }

/-- Extract optional `.X4` / `.X8` / `.X16` addressing scale factor from a SASS register token. -/
private def regScaleFactor (tok : String) : UInt32 :=
  if fastHasSub tok ".X16" then 16
  else if fastHasSub tok ".X8" then 8
  else if fastHasSub tok ".X4" then 4
  else 1

/-- Evaluate an atomic SASS operand (register with optional `.X4`/`.X8`/`.X16` scale, immediate, or `c[0x0][off]`). -/
def evalAtomOperand (st : SassState) (s0 : String) : SassVal := Id.run do
  if s0.isEmpty then return .unknown
  -- Constant-bank load operand `c[0x0][0x...]` (warp-uniform runtime parameter; never zero-annihilated).
  if fastHasSub s0 "c[" then
    -- Reject lane-varying vector-register indexed constant loads like `c[0x0][R4]`.
    if fastHasSub s0 "[R" || fastHasSub s0 "+R" || fastHasSub s0 "-R" then
      return .unknown
    return .affine s0 (Array.replicate 32 0) (Array.replicate 32 1) true
  -- Register (with optional `.X4`/`.X8`/`.X16` memory-operand scale)
  if let some reg := parseSassReg s0 then
    let v := st.getReg reg
    let sc := regScaleFactor s0
    if sc != 1 then return SassVal.mul v (.unif sc false)
    return v
  -- Integer immediate
  if let some k := parseSassInt s0 then
    return .unif (intToU32 k) false
  return .unknown

/-- Evaluate a SASS source operand (register, immediate, `c[0x0][off]`, or unary `-`/`~`). -/
def evalOperand (st : SassState) (raw : String) : SassVal := Id.run do
  let s0 := trimStr raw
  if s0.isEmpty then return .unknown
  let b0 := fastByteAt s0 0
  if b0 == 126 then -- '~'
    return (st.evalAtomOperand (fastTrimSlice s0 1 s0.utf8ByteSize)).mapUnary (fun x => ~~~x)
  if b0 == 45 then -- '-'
    match parseSassInt s0 with
    | some k => return .unif (intToU32 k) false
    | none   => return (st.evalAtomOperand (fastTrimSlice s0 1 s0.utf8ByteSize)).neg
  return st.evalAtomOperand s0

/-- Resolve active 32-lane warp mask for an optional `@P0` / `@!P0` guard (`none` if predicate is unknown). -/
def evalGuardMask (st : SassState) : Option (Bool × Bool × Nat) → Option Nat
  | none => some fullWarpMask32
  | some (neg, isUnif, idx) =>
      if idx == 7 then
        some (if neg then 0 else fullWarpMask32)
      else if isUnif then
        st.upVals.get? idx |>.map fun b => if (if neg then !b else b) then fullWarpMask32 else 0
      else
        st.pMasks.get? idx |>.map fun m => if neg then fullWarpMask32 ^^^ m else m

/-- Active 32-lane warp mask for a guard, defaulting to full warp when predicate is unknown. -/
def guardMask (st : SassState) (g : Option (Bool × Bool × Nat)) : Nat :=
  (st.evalGuardMask g).getD fullWarpMask32

/-- Write a predicate destination (`P0..P6` / `UP0..UP6`, ignoring `PT`/`UPT`) with per-lane
    masking under `gMask`. Passing `m? = none` soundly erases the predicate. -/
def setPredMasked (st : SassState) (pTok : String) (gMask : Nat) (m? : Option Nat) : SassState :=
  if gMask == 0 then st
  else match parsePredToken pTok with
    | some (neg, isUnif, idx) =>
        if idx ≥ 7 then st
        else match m? with
          | none =>
              if isUnif then { st with upVals := st.upVals.erase idx }
              else { st with pMasks := st.pMasks.erase idx }
          | some m0 =>
              let m := if neg then fullWarpMask32 ^^^ m0 else m0
              if isUnif then { st with upVals := st.upVals.insert idx (m != 0) }
              else if gMask == fullWarpMask32 then { st with pMasks := st.pMasks.insert idx m }
              else match st.pMasks.get? idx with
                | some oldM =>
                    let merged := (m &&& gMask) ||| (oldM &&& (fullWarpMask32 ^^^ gMask))
                    { st with pMasks := st.pMasks.insert idx merged }
                | none => { st with pMasks := st.pMasks.erase idx }
    | none => st

end SassState

/-- Parse a SASS memory address expression `[R0]`, `[R0+0x8]`, `[R7+UR5]`, `[R7+UR5+0x10]`,
    `desc[UR6][R2.64+0x80]`, `[R2.64]`, etc. -/
private def evalMemAddr (st : SassState) (raw : String) : SassVal := Id.run do
  let s := trimStr raw
  let n := s.utf8ByteSize
  -- Find the LAST `[...]` pair (handles both `[R0+0x8]` and `desc[UR6][R2.64+0x80]`).
  let mut lb : Option Nat := none
  let mut rb : Option Nat := none
  for i in [0:n] do
    let b := fastByteAt s i
    if b == 91 then lb := some i
    else if b == 93 then rb := some i
  let (some l, some r) := (lb, rb) | return .unknown
  if r ≤ l + 1 then return .unknown
  let inner := fastTrimSlice s (l + 1) r
  -- Split inner on `+` / `-` signs into additive terms
  let m := inner.utf8ByteSize
  let mut acc : SassVal := .unif 0 false
  let mut termStart := 0
  let mut termNeg := false
  let mut i := 0
  while i ≤ m do
    let isEnd := i == m
    let b := if isEnd then 0 else fastByteAt inner i
    if isEnd || (i > termStart && (b == 43 || b == 45)) then -- '+' or '-'
      let tok := fastTrimSlice inner termStart i
      if !tok.isEmpty then
        let tv := st.evalOperand tok
        let signed := if termNeg then tv.neg else tv
        acc := SassVal.add acc signed
      termStart := i + 1
      termNeg := (b == 45)
    i := i + 1
  return acc

/-- Decode width suffix of `LDS`/`STS` into `AccessWidth`. -/
private def sassLdsStsWidth (opcode : String) : AccessWidth :=
  if fastHasSub opcode ".128" then .b128
  else if fastHasSub opcode ".64" then .b64
  else if fastHasSub opcode ".U16" || fastHasSub opcode ".S16" then .b16
  else if fastHasSub opcode ".U8" || fastHasSub opcode ".S8" then .b8
  else .b32

/-- Classify shared-memory SASS opcodes into `(AccessKind, AccessWidth)`. -/
private def classifySassSmemOp (opcode baseOp : String) : Option (AccessKind × AccessWidth) :=
  if baseOp == "LDS" then some (.load, sassLdsStsWidth opcode)
  else if baseOp == "STS" then some (.store, sassLdsStsWidth opcode)
  else if baseOp == "LDSM" || baseOp == "STSM" then
    let kind := if baseOp == "LDSM" then AccessKind.load else AccessKind.store
    let w :=
      if fastHasSub opcode ".4" then AccessWidth.ldmatrix_x4
      else if fastHasSub opcode ".2" then AccessWidth.ldmatrix_x2
      else AccessWidth.ldmatrix_x1
    some (kind, w)
  else if baseOp == "LDGSTS" then
    let w :=
      if fastHasSub opcode ".128" then AccessWidth.b128
      else if fastHasSub opcode ".64" then AccessWidth.b64
      else AccessWidth.b32
    some (.store, w)
  else if baseOp == "ATOMS" || baseOp == "REDS" then
    some (.atomic, if fastHasSub opcode ".64" then .b64 else .b32)
  else
    none

/-- Classify global-memory SASS opcodes (`LDG`, `STG`) into `(isStore, bytesPerLane)`. -/
private def classifySassGlobalOp (opcode baseOp : String) : Option (Bool × Nat) :=
  if baseOp == "LDG" || baseOp == "STG" then
    let isSt := baseOp == "STG"
    let bpl :=
      if fastHasSub opcode ".256" then 32
      else if fastHasSub opcode ".128" then 16
      else if fastHasSub opcode ".64" then 8
      else if fastHasSub opcode ".U16" || fastHasSub opcode ".S16" || fastHasSub opcode ".16" then 2
      else if fastHasSub opcode ".U8" || fastHasSub opcode ".S8" || fastHasSub opcode ".8" then 1
      else 4
    some (isSt, bpl)
  else
    none

/-- Count active lanes in a 32-bit warp mask. -/
private def popcount32 (m : Nat) : Nat := Id.run do
  let mut c := 0
  for i in [0:32] do
    if m.testBit i then c := c + 1
  return c

/-- Evaluate `ISETP.<cmp>` on two `SassVal`s into a 32-bit lane mask if concrete (non-param). -/
private def evalIsetpMask (opcode : String) (va vb : SassVal) : Option Nat := do
  if va.isParamBase || vb.isParamBase then none
  let aa ← va.toVec32
  let bb ← vb.toVec32
  let isSigned := !fastHasSub opcode ".U32" && !fastHasSub opcode ".U64"
  let cmp (x y : UInt32) : Bool :=
    if fastHasSub opcode ".EQ." then x == y
    else if fastHasSub opcode ".NE." then x != y
    else if fastHasSub opcode ".LT." then
      if isSigned then (x.toInt32 < y.toInt32) else (x < y)
    else if fastHasSub opcode ".LE." then
      if isSigned then (x.toInt32 ≤ y.toInt32) else (x ≤ y)
    else if fastHasSub opcode ".GT." then
      if isSigned then (x.toInt32 > y.toInt32) else (x > y)
    else if fastHasSub opcode ".GE." then
      if isSigned then (x.toInt32 ≥ y.toInt32) else (x ≥ y)
    else false
  Id.run do
    let mut m : Nat := 0
    for i in [0:32] do
      if cmp aa[i]! bb[i]! then m := m ||| (1 <<< i)
    return some m

/-- Exact 32-bit arithmetic right shift (for `LEA.HI.SX32` / signed `SHF.R.S32`). -/
private def asrU32 (x : UInt32) (shift : Nat) : UInt32 :=
  let s := shift % 32
  if s == 0 then x
  else
    let lo := x >>> UInt32.ofNat s
    if (x &&& (0x80000000 : UInt32)) != 0 then
      lo ||| ((0xffffffff : UInt32) <<< UInt32.ofNat (32 - s))
    else
      lo

/-- Exact NVIDIA SASS `PRMT` default byte-permute (`PRMT Rd, Ra, sel, Rb`). -/
private def evalPrmtU32 (a b sel : UInt32) : UInt32 := Id.run do
  let mut out : UInt32 := 0
  for k in [0:4] do
    let nib := ((sel >>> UInt32.ofNat (4 * k)) &&& 0xf).toNat
    let idx := nib &&& 0x7
    let srcByte : UInt32 :=
      if idx < 4 then (a >>> UInt32.ofNat (8 * idx)) &&& 0xff
      else (b >>> UInt32.ofNat (8 * (idx - 4))) &&& 0xff
    let outByte : UInt32 :=
      if (nib &&& 0x8) != 0 then
        if (srcByte &&& 0x80) != 0 then 0xff else 0x00
      else srcByte
    out := out ||| (outByte <<< UInt32.ofNat (8 * k))
  return out

/-- Exact NVIDIA SASS `SGXT` / `SGXT.U32` bit-width zero/sign extension. -/
private def evalSgxtU32 (x width : UInt32) (isUnsigned : Bool) : UInt32 :=
  let w := width.toNat
  if w == 0 then 0
  else if w ≥ 32 then x
  else
    let mask : UInt32 := ((1 : UInt32) <<< UInt32.ofNat w) - 1
    let lo := x &&& mask
    if isUnsigned then lo
    else
      let signBit : UInt32 := (1 : UInt32) <<< UInt32.ofNat (w - 1)
      if (lo &&& signBit) != 0 then lo ||| (~~~mask) else lo

/-- Exact 64-bit high-word multiply-add for NVIDIA SASS `IMAD.HI` / `IMAD.HI.U32`:
    returns `((a * b) >>> 32) + c` in 32-bit two's complement (signed or unsigned). -/
def evalImadHiU32 (a b c : UInt32) (isUnsigned : Bool) : UInt32 :=
  let a64 : UInt64 :=
    if !isUnsigned && (a &&& (0x80000000 : UInt32)) != 0 then
      a.toUInt64 ||| (0xffffffff00000000 : UInt64)
    else a.toUInt64
  let b64 : UInt64 :=
    if !isUnsigned && (b &&& (0x80000000 : UInt32)) != 0 then
      b.toUInt64 ||| (0xffffffff00000000 : UInt64)
    else b.toUInt64
  let prod64 : UInt64 := a64 * b64
  (prod64 >>> 32).toUInt32 + c

/-- Mechanized spec for unsigned `IMAD.HI.U32`: exact upper 32 bits of 64-bit product plus `c`. -/
theorem evalImadHiU32_unsigned_spec (a b c : UInt32) :
    evalImadHiU32 a b c true = ((a.toUInt64 * b.toUInt64) >>> 32).toUInt32 + c := rfl

/-- Exact NVIDIA SASS `SHFL.{IDX,BFLY,UP,DOWN}` lane selector.
    Returns `(inBounds, srcLane)` for lane `l ∈ [0..31]`. -/
def evalSassShflLane (opcode : String) (l : Nat) (b c : UInt32) : Bool × Nat :=
  let bval := (b.toNat) &&& 0x1f
  let cval := (c.toNat) &&& 0x1f
  let segMask := ((c.toNat) >>> 8) &&& 0x1f
  let clampLane := (l &&& segMask) ||| (cval &&& (31 ^^^ segMask))
  if fastHasSub opcode ".UP" then
    if l ≥ bval && l - bval ≥ clampLane then (true, l - bval) else (false, l)
  else if fastHasSub opcode ".DOWN" then
    if l + bval ≤ clampLane then (true, l + bval) else (false, l)
  else if fastHasSub opcode ".BFLY" then
    let j := l ^^^ bval
    if j ≤ clampLane then (true, j) else (false, l)
  else
    -- `SHFL.IDX`
    let j := (l &&& segMask) ||| (bval &&& (31 ^^^ segMask))
    if j ≤ clampLane then (true, j) else (false, l)

private theorem and_31_lt32 (x : Nat) : (x &&& 0x1f) < 32 := by
  have h : x &&& 31 = x % 32 := Nat.and_two_pow_sub_one_eq_mod x 5
  change x &&& 31 < 32
  rw [h]
  exact Nat.mod_lt x (by decide)

private theorem clampLane_lt32 (l cval segMask : Nat) (hl : l < 32) (hc : cval < 32) :
    ((l &&& segMask) ||| (cval &&& (31 ^^^ segMask))) < 32 := by
  have h1 : (l &&& segMask) < 2 ^ 5 := by rw [Nat.and_comm]; exact Nat.and_lt_two_pow segMask hl
  have h2 : (cval &&& (31 ^^^ segMask)) < 2 ^ 5 := by rw [Nat.and_comm]; exact Nat.and_lt_two_pow (31 ^^^ segMask) hc
  exact Nat.or_lt_two_pow h1 h2

/-- Mechanized safety theorem: for any valid lane `l < 32` and arbitrary 32-bit `b, c`,
    `evalSassShflLane` always selects a valid warp lane `< 32`. -/
theorem evalSassShflLane_lt (opcode : String) (l : Nat) (hl : l < 32) (b c : UInt32) :
    (evalSassShflLane opcode l b c).2 < 32 := by
  unfold evalSassShflLane
  dsimp only
  have hclamp : ((l &&& ((c.toNat >>> 8) &&& 0x1f)) ||| ((c.toNat &&& 0x1f) &&& (31 ^^^ ((c.toNat >>> 8) &&& 0x1f)))) < 32 :=
    clampLane_lt32 l (c.toNat &&& 0x1f) ((c.toNat >>> 8) &&& 0x1f) hl (and_31_lt32 _)
  split
  · split <;> dsimp only <;> omega
  · split
    · split <;> dsimp only <;> omega
    · split
      · split <;> dsimp only <;> omega
      · split <;> dsimp only <;> omega

/-- Exact 32-bit population count (for NVIDIA SASS `POPC`). -/
private def popcU32 (x : UInt32) : UInt32 := Id.run do
  let mut c : UInt32 := 0
  let n := x.toNat
  for i in [0:32] do
    if n.testBit i then c := c + 1
  return c

/-- Exact NVIDIA SASS `FLO[.U32][.SH]` / `UFLO` find-leading-one bit position. -/
private def evalFloU32 (x : UInt32) (isUnsigned isShift : Bool) : UInt32 := Id.run do
  let n := x.toNat
  let target : Bool := if isUnsigned then true else !(n.testBit 31)
  let top := if isUnsigned then 31 else 30
  let mut i : Nat := top + 1
  while i > 0 do
    i := i - 1
    if n.testBit i == target then
      return UInt32.ofNat (if isShift then 31 - i else i)
  return 0xffffffff

/-- Sound 3-input predicate `PLOP3.LUT`/`UPLOP3.LUT` evaluator over optional 32-lane masks:
    returns `some r` iff every concrete instantiation of any `none` input produces the same mask `r`. -/
private def evalPlop3Opt (ma? mb? mc? : Option Nat) (lut : UInt8) : Option Nat :=
  let cands (o : Option Nat) : List UInt32 :=
    match o with
    | some m => [UInt32.ofNat m]
    | none   => [0, 0xffffffff]
  let vals := (cands ma?).flatMap fun a =>
    (cands mb?).flatMap fun b =>
      (cands mc?).map fun c => (evalLop3U32 a b c lut).toNat
  match vals with
  | [] => none
  | v0 :: vs => if vs.all (· == v0) then some v0 else none

/-- Parse a constant local-memory stack offset `[R1+off]` / `[R1]` / `[off]` for `STL`/`LDL` forwarding. -/
private def evalLocalSlot? (st : SassState) (raw : String) : Option Nat :=
  let stWithSp :=
    match st.rRegs.get? 1 with
    | some .unknown | none => { st with rRegs := st.rRegs.insert 1 (.unif 0 false) }
    | some _ => st
  match evalMemAddr stWithSp raw with
  | .unif off false => some off.toNat
  | _ => none

/-- Exact NVIDIA SASS `BFE` / `BFE.U32` bitfield extract (`pos = desc[7:0], len = desc[15:8]`). -/
private def evalBfeU32 (x desc : UInt32) (isUnsigned : Bool) : UInt32 :=
  let pos := (desc &&& 0xff).toNat
  let len := ((desc >>> 8) &&& 0xff).toNat
  if len == 0 then 0
  else if pos ≥ 32 then
    if isUnsigned then 0
    else if (x &&& (0x80000000 : UInt32)) != 0 then 0xffffffff else 0
  else
    let shifted := if isUnsigned then x >>> UInt32.ofNat pos else asrU32 x pos
    evalSgxtU32 shifted (UInt32.ofNat len) isUnsigned

/-- High register of a 64-bit register pair (`R(idx+1)` / `UR(idx+1)`). -/
private def nextReg? : SassReg → Option SassReg
  | .r idx  => some (.r (idx + 1))
  | .ur idx => some (.ur (idx + 1))
  | _       => none

/-- Invalidate a destination register (plus optional high word `idx + 1` for 64-bit pair writes). -/
private def invalidateDst (st : SassState) (dst : SassReg) (wide64 : Bool := false) : SassState :=
  let st1 := st.setReg dst .unknown
  if !wide64 then st1
  else match nextReg? dst with
    | some hi => st1.setReg hi .unknown
    | none    => st1

/-- Count leading predicate operands (e.g. carry-out predicates on `IADD3`/`LEA`/`VIMNMX`) starting at `start`. -/
private def skipPredPrefix (ops : Array String) (start : Nat) : Nat := Id.run do
  let mut off := 0
  while start + off < ops.size && (parsePredToken ops[start + off]!).isSome do
    off := off + 1
  return off

/-- Return whether `baseOp` is a non-register-writing instruction (stores, branches, barriers). -/
private def isNonRegWriteOp (base : String) : Bool :=
  base == "STS" || base == "STSM" || base == "STG" || base == "STL" ||
  base == "STTM" || base == "STAS" || base == "REDG" ||
  base == "BRA" || base == "BRX" || base == "BRXU" ||
  base == "BAR" || base == "EXIT" || base == "RET" || base == "PREEXIT" ||
  base == "NOP" || base == "CALL" || base == "LDGSTS" || base == "MEMBAR" ||
  base == "FENCE" || base == "BSYNC" || base == "BSSY" || base == "WARPSYNC" ||
  base == "DEPBAR" || base == "LDGDEPBAR" || base == "UTMALDG" || base == "UTMASTG" ||
  base == "UTMACCTL" || base == "UBLKCP" || base == "ENDCOLLECTIVE" ||
  base == "ACQBULK" || base == "BPT" || base == "NANOSLEEP" || base == "YIELD" ||
  base == "BREAK" || base == "CCTL" || base == "ARRIVES" || base == "USETMAXREG"

/-- Step abstract SASS state over one instruction (pure register/predicate update). -/
private def stepSassState (st : SassState) (ins : SassInstr)
    (tidY : UInt32 := 0) (warpId : UInt32 := 0) : SassState := Id.run do
  let op := ins.opcode
  let base := ins.baseOp
  let ops := ins.operands
  -- Distinguish statically-false guard (no-op) from unknown guard (must soundly invalidate dst!).
  let gMask : Nat ← match st.evalGuardMask ins.guard with
    | some 0 => return st
    | some m => pure m
    | none =>
        -- Unknown predicate: soundly invalidate any destination register/predicate so stale values never leak.
        if base == "STL" then
          return { st with localMem := {} }
        if base == "PLOP3" || base == "UPLOP3" then
          let mut s1 := st
          for j in [0:min 2 ops.size] do
            if let some (_, isUnif, idx) := parsePredToken ops[j]! then
              if idx < 7 then
                s1 := if isUnif then { s1 with upVals := s1.upVals.erase idx }
                      else { s1 with pMasks := s1.pMasks.erase idx }
          return s1
        if base == "LOP3" || base == "ULOP3" then
          let mut s1 := st
          let off := skipPredPrefix ops 0
          if off ≥ 1 then
            if let some (_, isUnif, idx) := parsePredToken ops[0]! then
              if idx < 7 then
                s1 := if isUnif then { s1 with upVals := s1.upVals.erase idx }
                      else { s1 with pMasks := s1.pMasks.erase idx }
          if ops.size > off then
            if let some dst := parseSassReg ops[off]! then s1 := invalidateDst s1 dst false
          return s1
        if base == "SHFL" then
          let mut s1 := st
          if ops.size ≥ 1 then
            if let some (_, isUnif, idx) := parsePredToken ops[0]! then
              if !isUnif && idx < 7 then s1 := { s1 with pMasks := s1.pMasks.erase idx }
          if ops.size ≥ 2 then
            if let some dst := parseSassReg ops[1]! then s1 := invalidateDst s1 dst false
          return s1
        if base == "ISETP" || base == "UISETP" || base == "VOTEU" || base == "VOTE" then
          if ops.size ≥ 1 then
            if let some (_, isUnif, idx) := parsePredToken ops[0]! then
              if idx < 7 then
                return if isUnif then { st with upVals := st.upVals.erase idx }
                       else { st with pMasks := st.pMasks.erase idx }
          return st
        if !isNonRegWriteOp base && ops.size ≥ 1 then
          if let some dst := parseSassReg ops[0]! then
            let is64 := fastHasSub op ".64" || fastHasSub op ".WIDE" || base == "CS2R"
            return invalidateDst st dst is64
        return st
  let setDst (s : SassState) (dst : SassReg) (v : SassVal) : SassState :=
    s.setRegMasked dst gMask v
  let setDstPair (s : SassState) (dst : SassReg) (lo hi : SassVal) : SassState :=
    let s1 := setDst s dst lo
    match nextReg? dst with
    | some hiReg => setDst s1 hiReg hi
    | none       => s1
  -- Special register reads: S2R / S2UR / CS2R
  if base == "CS2R" then
    if ops.size ≥ 2 then
      if let some dst := parseSassReg ops[0]! then
        if trimStr ops[1]! == "SRZ" then
          return setDstPair st dst (.unif 0 false) (.unif 0 false)
        return invalidateDst st dst true
    return st
  if base == "S2R" || base == "S2UR" then
    if ops.size ≥ 2 then
      if let some dst := parseSassReg ops[0]! then
        let sr := trimStr ops[1]!
        let val : SassVal :=
          if sr == "SR_TID.X" || sr == "SR_LANEID" then
            .vec (Array.ofFn fun (i : Fin 32) => UInt32.ofNat i.val) false
          else if sr == "SR_TID.Y" then
            .unif tidY false
          else if sr == "SR_WARPID" then
            .unif warpId false
          else if sr == "SR_TID.Z" || fastHasSub sr "SR_CTAID" || sr == "SR_CgaCtaId" ||
                  sr == "SR_TID" || sr == "SRZ" then
            .unif 0 false
          else
            .unknown
        return setDst st dst val
    return st
  -- MOV / UMOV / R2UR
  if base == "MOV" || base == "UMOV" || base == "R2UR" then
    if ops.size ≥ 2 then
      if let some dst := parseSassReg ops[0]! then
        return setDst st dst (st.evalOperand ops[1]!)
    return st
  -- Constant-bank loads: LDC / LDCU / ULDC (track exact `c[0x0][off]` as 1-param affine)
  if base == "LDC" || base == "LDCU" || base == "ULDC" then
    if ops.size ≥ 2 then
      if let some dst := parseSassReg ops[0]! then
        let srcTok := trimStr ops[1]!
        let pVal : SassVal :=
          if fastHasSub srcTok "c[" &&
             !(fastHasSub srcTok "[R" || fastHasSub srcTok "+R" || fastHasSub srcTok "-R") then
            .affine srcTok (Array.replicate 32 0) (Array.replicate 32 1) true
          else .unknown
        if fastHasSub op ".64" then
          return setDstPair st dst pVal .unknown
        return setDst st dst pVal
    return st
  -- VOTEU.ALL / VOTEU.ANY: `VOTEU.ALL UP0, P0`
  if base == "VOTEU" || base == "VOTE" then
    if ops.size ≥ 2 then
      if let some (_, isUnifDst, dstIdx) := parsePredToken ops[0]! then
        if isUnifDst && dstIdx < 7 then
          if let some (srcNeg, srcUnif, srcIdx) := parsePredToken ops[1]! then
            if !srcUnif && srcIdx < 7 then
              if let some m0 := st.pMasks.get? srcIdx then
                let m := if srcNeg then fullWarpMask32 ^^^ m0 else m0
                let res :=
                  if fastHasSub op ".ALL" then m == fullWarpMask32
                  else if fastHasSub op ".ANY" then m != 0
                  else false
                return { st with upVals := st.upVals.insert dstIdx res }
    return st
  -- SHFL.{IDX,BFLY,UP,DOWN}: `SHFL.<MODE> Pdst, Rd, Ra, b, c`
  if base == "SHFL" then
    if ops.size ≥ 5 then
      let srcV := st.evalOperand ops[2]!
      let bV := st.evalOperand ops[3]!
      let cV := st.evalOperand ops[4]!
      let mut stOut := st
      -- Compute per-lane `(inBounds, srcLane)` if `b` and `c` are concrete (non-param).
      let laneMap? : Option (Nat × Array Nat) :=
        if bV.isParamBase || cV.isParamBase then none
        else match bV.toVec32, cV.toVec32 with
          | some bv, some cv => Id.run do
              let mut pMask : Nat := 0
              let mut lanes := Array.mkEmpty 32
              for l in [0:32] do
                let (ok, srcL) := evalSassShflLane op l bv[l]! cv[l]!
                if ok then pMask := pMask ||| (1 <<< l)
                lanes := lanes.push srcL
              return some (pMask, lanes)
          | _, _ => none
      -- Update optional in-bounds predicate destination `ops[0]`.
      stOut := stOut.setPredMasked ops[0]! gMask (laneMap?.map Prod.fst)
      -- Update destination register `ops[1]`.
      if let some dst := parseSassReg ops[1]! then
        let res : SassVal :=
          match srcV with
          | .unif v pb => .unif v pb
          | .vec a pb =>
              match laneMap? with
              | some (_, lanes) =>
                  if a.size == 32 then
                    .vec (Array.ofFn fun (i : Fin 32) => a[lanes[i.val]!]!) pb
                  else .unknown
              | none => .unknown
          | .affine pn baseA coeffA pb =>
              match laneMap? with
              | some (_, lanes) =>
                  if baseA.size == 32 && coeffA.size == 32 then
                    .affine pn
                      (Array.ofFn fun (i : Fin 32) => baseA[lanes[i.val]!]!)
                      (Array.ofFn fun (i : Fin 32) => coeffA[lanes[i.val]!]!)
                      pb
                  else .unknown
              | none => .unknown
          | .unknown => .unknown
        return setDst stOut dst res
      return stOut
    return st
  -- IMAD / UIMAD (covers IMAD, IMAD.MOV.U32, IMAD.SHL.U32, IMAD.IADD, IMAD.WIDE, IMAD.HI[.U32])
  if base == "IMAD" || base == "UIMAD" then
    if ops.size ≥ 4 then
      if let some dst := parseSassReg ops[0]! then
        let a := st.evalOperand ops[1]!
        let b := st.evalOperand ops[2]!
        let c := st.evalOperand ops[3]!
        if fastHasSub op ".HI" then
          if a.isParamBase || b.isParamBase || c.isParamBase then
            return setDst st dst .unknown
          let isU := fastHasSub op ".U32"
          return setDst st dst (SassVal.mapTernary (fun x y z => evalImadHiU32 x y z isU) a b c)
        let res := SassVal.add (SassVal.mul a b) c
        let s1 := setDst st dst res
        if fastHasSub op ".WIDE" then
          match nextReg? dst with
          | some hi => return s1.setReg hi .unknown
          | none    => return s1
        return s1
    return st
  -- IADD / UIADD / VIADD / UVIADD (2-input integer add, including Blackwell VIADD)
  if base == "IADD" || base == "UIADD" || base == "VIADD" || base == "UVIADD" then
    if ops.size ≥ 3 then
      if let some dst := parseSassReg ops[0]! then
        return setDst st dst (SassVal.add (st.evalOperand ops[1]!) (st.evalOperand ops[2]!))
    return st
  -- IADD3 / UIADD3 (3-input; carry-in `.X` is conservative `.unknown`; skip 0..2 carry-out preds)
  if base == "IADD3" || base == "UIADD3" then
    if ops.size ≥ 4 then
      if let some dst := parseSassReg ops[0]! then
        if fastHasSub op ".X" then return setDst st dst .unknown
        let off := skipPredPrefix ops 1
        if ops.size ≥ 4 + off then
          let a := st.evalOperand ops[1 + off]!
          let b := st.evalOperand ops[2 + off]!
          let c := st.evalOperand ops[3 + off]!
          return setDst st dst (SassVal.add (SassVal.add a b) c)
    return st
  -- LEA / ULEA:
  --   non-HI: `LEA Rd, [P0,] Ra, Rb, immShift` => `(Ra <<< immShift) + Rb`
  --   .HI 5-op: `LEA.HI Rd, [P0,] Ra, Rb, Rc, immShift` => `(Ra >>> (32 - immShift)) + (Rc <<< immShift) + Rb`
  --   .HI 4-op: `LEA.HI[.SX32] Rd, [P0,] Ra, Rb, immShift` => `(asr/lsr Ra (32 - immShift)) + Rb`
  if base == "LEA" || base == "ULEA" then
    if ops.size ≥ 4 then
      if let some dst := parseSassReg ops[0]! then
        let off := skipPredPrefix ops 1
        if fastHasSub op ".HI" then
          if ops.size ≥ 5 + off then
            let a := st.evalOperand ops[1 + off]!
            let b := st.evalOperand ops[2 + off]!
            let c := st.evalOperand ops[3 + off]!
            match parseSassInt ops[4 + off]! with
            | some sh =>
                let s := sh.toNat % 32
                let res := SassVal.mapTernary (fun va vb vc =>
                  let loCarry := if s == 0 then 0 else va >>> UInt32.ofNat (32 - s)
                  let hiShift := vc <<< UInt32.ofNat s
                  loCarry + hiShift + vb) a b c
                return setDst st dst res
            | none =>
                return setDst st dst .unknown
          else if ops.size == 4 + off then
            let a := st.evalOperand ops[1 + off]!
            let b := st.evalOperand ops[2 + off]!
            let isSx := fastHasSub op ".SX32"
            match parseSassInt ops[3 + off]! with
            | some sh =>
                let s := sh.toNat % 32
                let res := SassVal.mapBinary (fun va vb =>
                  let hiPart :=
                    if s == 0 then 0
                    else if isSx then asrU32 va (32 - s)
                    else va >>> UInt32.ofNat (32 - s)
                  hiPart + vb) a b
                return setDst st dst res
            | none =>
                return setDst st dst .unknown
        else if ops.size ≥ 4 + off then
          let a := st.evalOperand ops[1 + off]!
          let b := st.evalOperand ops[2 + off]!
          match parseSassInt ops[3 + off]! with
          | some sh =>
              let shU := UInt32.ofNat (sh.toNat % 32)
              return setDst st dst (SassVal.add (a.shlConst shU) b)
          | none =>
              return setDst st dst .unknown
    return st
  -- PRMT / UPRMT: default byte permute `PRMT Rd, Ra, sel, Rb`
  if base == "PRMT" || base == "UPRMT" then
    if ops.size ≥ 4 then
      if let some dst := parseSassReg ops[0]! then
        if fastHasSub op ".F4E" || fastHasSub op ".B4E" || fastHasSub op ".RC8" ||
           fastHasSub op ".ECL" || fastHasSub op ".ECR" || fastHasSub op ".RC16" then
          return setDst st dst .unknown
        let a := st.evalOperand ops[1]!
        let sel := st.evalOperand ops[2]!
        let b := st.evalOperand ops[3]!
        return setDst st dst (SassVal.mapTernary (fun va vs vb => evalPrmtU32 va vb vs) a sel b)
    return st
  -- SGXT / USGXT: bitfield sign/zero extend `SGXT[.U32] Rd, Ra, width`
  if base == "SGXT" || base == "USGXT" then
    if ops.size ≥ 3 then
      if let some dst := parseSassReg ops[0]! then
        let a := st.evalOperand ops[1]!
        let w := st.evalOperand ops[2]!
        let isU := fastHasSub op ".U32"
        return setDst st dst (SassVal.mapBinary (fun va vw => evalSgxtU32 va vw isU) a w)
    return st
  -- BFE / UBFE: bitfield extract `BFE[.U32] Rd, Ra, posLen`
  if base == "BFE" || base == "UBFE" then
    if ops.size ≥ 3 then
      if let some dst := parseSassReg ops[0]! then
        let a := st.evalOperand ops[1]!
        let desc := st.evalOperand ops[2]!
        let isU := fastHasSub op ".U32"
        return setDst st dst (SassVal.mapBinary (fun va vd => evalBfeU32 va vd isU) a desc)
    return st
  -- VIMNMX / IMNMX: integer min/max (`!PT` selects min, `PT` selects max)
  if base == "VIMNMX" || base == "IMNMX" then
    if ops.size ≥ 4 then
      if let some dst := parseSassReg ops[0]! then
        let off := skipPredPrefix ops 1
        if ops.size ≥ 4 + off then
          let a := st.evalOperand ops[1 + off]!
          let b := st.evalOperand ops[2 + off]!
          let isU := fastHasSub op ".U32"
          match parsePredToken ops[3 + off]! with
          | some (neg, _, 7) =>
              -- `!PT` => min, `PT` => max
              let res := SassVal.mapBinary (fun x y =>
                let lt := if isU then x < y else x.toInt32 < y.toInt32
                if neg then (if lt then x else y) else (if lt then y else x)) a b
              return setDst st dst res
          | _ => return setDst st dst .unknown
    return st
  -- LOP3 / ULOP3: `LOP3.LUT [Pdst,] Rd, Ra, Rb, Rc, immLut, !PT`
  if base == "LOP3" || base == "ULOP3" then
    let off := skipPredPrefix ops 0
    if ops.size ≥ 5 + off then
      let a := st.evalOperand ops[1 + off]!
      let b := st.evalOperand ops[2 + off]!
      let c := st.evalOperand ops[3 + off]!
      let res : SassVal :=
        match parseSassInt ops[4 + off]! with
        | some lutInt =>
            let lut := UInt8.ofNat (lutInt.toNat % 256)
            SassVal.mapTernary (fun x y z => evalLop3U32 x y z lut) a b c
        | none => .unknown
      let mut s1 := st
      if let some dst := parseSassReg ops[off]! then
        s1 := setDst s1 dst res
      if off ≥ 1 then
        let pm? : Option Nat :=
          if res.isParamBase then none
          else res.toVec32.map fun rv => Id.run do
            let mut pm : Nat := 0
            for l in [0:32] do
              if rv[l]! != (0 : UInt32) then pm := pm ||| (1 <<< l)
            return pm
        s1 := s1.setPredMasked ops[0]! gMask pm?
      return s1
    return st
  -- SHF / USHF: funnel shift `SHF.L.U32 Rd, Ra, sh, Rb` / `SHF.R.U32.HI Rd, Ra, sh, Rb`
  if base == "SHF" || base == "USHF" then
    if ops.size ≥ 4 then
      if let some dst := parseSassReg ops[0]! then
        let lo := st.evalOperand ops[1]!
        let shv := st.evalOperand ops[2]!
        let hi := st.evalOperand ops[3]!
        if fastHasSub op ".L." then
          if !fastHasSub op ".HI" then
            if let .unif sh false := shv then
              return setDst st dst (lo.shlConst (UInt32.ofNat (sh.toNat % 32)))
          let res := SassVal.mapTernary (fun a sh b =>
            let s := sh.toNat % 32
            if fastHasSub op ".HI" then
              if s == 0 then b else (b <<< UInt32.ofNat s) ||| (a >>> UInt32.ofNat (32 - s))
            else
              a <<< UInt32.ofNat s) lo shv hi
          return setDst st dst res
        else if fastHasSub op ".R." then
          let isSigned := fastHasSub op ".S32"
          let res := SassVal.mapTernary (fun a sh b =>
            let s := sh.toNat % 32
            if fastHasSub op ".HI" then
              if isSigned then asrU32 b s else b >>> UInt32.ofNat s
            else
              if s == 0 then a else (a >>> UInt32.ofNat s) ||| (b <<< UInt32.ofNat (32 - s))) lo shv hi
          return setDst st dst res
    return st
  -- SEL / USEL: `SEL Rd, Ra, Rb, P0`
  if base == "SEL" || base == "USEL" then
    if ops.size ≥ 4 then
      if let some dst := parseSassReg ops[0]! then
        let va := st.evalOperand ops[1]!
        let vb := st.evalOperand ops[2]!
        let pMask := st.guardMask (parsePredToken ops[3]!)
        match va.toVec32, vb.toVec32 with
        | some aa, some bb =>
            let merged := Id.run do
              let mut out := Array.mkEmpty 32
              for i in [0:32] do
                out := out.push (if pMask.testBit i then aa[i]! else bb[i]!)
              return out
            return setDst st dst (.vec merged (va.isParamBase || vb.isParamBase))
        | _, _ => return setDst st dst .unknown
    return st
  -- STL / LDL: local-memory stack-slot forwarding for spilled 32/64/128-bit registers (`[R1+off]`)
  if base == "STL" then
    if ops.size ≥ 2 then
      let isSubWord := fastHasSub op ".U8" || fastHasSub op ".S8" || fastHasSub op ".U16" || fastHasSub op ".S16"
      let words : Nat :=
        if fastHasSub op ".128" then 4 else if fastHasSub op ".64" then 2 else 1
      match evalLocalSlot? st ops[0]! with
      | some off =>
          let mut lm := st.localMem
          if isSubWord then
            lm := lm.erase (off - off % 4)
          else if gMask == fullWarpMask32 then
            match parseSassReg ops[1]! with
            | some (SassReg.r rIdx) =>
                for w in [0:words] do
                  lm := lm.insert (off + 4 * w) (st.getReg (.r (rIdx + w)))
            | _ =>
                if words == 1 then lm := lm.insert off (st.evalOperand ops[1]!)
                else for w in [0:words] do lm := lm.erase (off + 4 * w)
          else
            for w in [0:words] do lm := lm.erase (off + 4 * w)
          return { st with localMem := lm }
      | none =>
          return { st with localMem := {} }
    return st
  if base == "LDL" then
    if ops.size ≥ 2 then
      if let some dst := parseSassReg ops[0]! then
        let isSubWord := fastHasSub op ".U8" || fastHasSub op ".S8" || fastHasSub op ".U16" || fastHasSub op ".S16"
        if isSubWord then return invalidateDst st dst false
        let words : Nat :=
          if fastHasSub op ".128" then 4 else if fastHasSub op ".64" then 2 else 1
        match evalLocalSlot? st ops[1]! with
        | some off =>
            match dst with
            | .r rIdx =>
                let mut s1 := st
                for w in [0:words] do
                  s1 := setDst s1 (.r (rIdx + w)) (st.localMem.getD (off + 4 * w) .unknown)
                return s1
            | _ => return invalidateDst st dst (words ≥ 2)
        | none =>
            match dst with
            | .r rIdx =>
                let mut s1 := st
                for w in [0:words] do s1 := s1.setReg (.r (rIdx + w)) .unknown
                return s1
            | _ => return invalidateDst st dst (words ≥ 2)
    return st
  -- VIADDMNMX: `VIADDMNMX[.U32] Rd, Ra, Rb, Rc, [!PT|PT]` => min/max(Ra + Rb, Rc)
  if base == "VIADDMNMX" then
    if ops.size ≥ 5 then
      if let some dst := parseSassReg ops[0]! then
        let off := skipPredPrefix ops 1
        if ops.size ≥ 5 + off then
          let a := st.evalOperand ops[1 + off]!
          let b := st.evalOperand ops[2 + off]!
          let c := st.evalOperand ops[3 + off]!
          let isU := fastHasSub op ".U32"
          match parsePredToken ops[4 + off]! with
          | some (neg, _, 7) =>
              let res := SassVal.mapTernary (fun x y z =>
                let s := x + y
                let lt := if isU then s < z else s.toInt32 < z.toInt32
                if neg then (if lt then s else z) else (if lt then z else s)) a b c
              return setDst st dst res
          | _ => return setDst st dst .unknown
    return st
  -- POPC: 32-bit population count `POPC Rd, Ra`
  if base == "POPC" then
    if ops.size ≥ 2 then
      if let some dst := parseSassReg ops[0]! then
        return setDst st dst ((st.evalOperand ops[1]!).mapUnary popcU32)
    return st
  -- FLO / UFLO: find leading one `FLO[.U32][.SH] Rd, Ra`
  if base == "FLO" || base == "UFLO" then
    if ops.size ≥ 2 then
      if let some dst := parseSassReg ops[0]! then
        let isU := fastHasSub op ".U32"
        let isSh := fastHasSub op ".SH"
        return setDst st dst ((st.evalOperand ops[1]!).mapUnary (fun x => evalFloU32 x isU isSh))
    return st
  -- REDUX / CREDUX: warp-wide reduction from vector `Ra` into uniform `URd`
  if base == "REDUX" || base == "CREDUX" then
    if ops.size ≥ 2 then
      if let some dst := parseSassReg ops[0]! then
        let srcV := st.evalOperand ops[1]!
        if srcV.isParamBase then return setDst st dst .unknown
        match srcV.toVec32 with
        | some av =>
            let isSigned := fastHasSub op ".S32"
            let res? : Option UInt32 :=
              if fastHasSub op ".AND" then some (av.foldl (· &&& ·) 0xffffffff)
              else if fastHasSub op ".OR" then some (av.foldl (· ||| ·) 0)
              else if fastHasSub op ".XOR" then some (av.foldl (· ^^^ ·) 0)
              else if fastHasSub op ".SUM" || fastHasSub op ".ADD" then some (av.foldl (· + ·) 0)
              else if fastHasSub op ".MIN" then
                some (av.foldl (fun acc x =>
                  if (if isSigned then x.toInt32 < acc.toInt32 else x < acc) then x else acc) av[0]!)
              else if fastHasSub op ".MAX" then
                some (av.foldl (fun acc x =>
                  if (if isSigned then x.toInt32 > acc.toInt32 else x > acc) then x else acc) av[0]!)
              else none
            match res? with
            | some r => return setDst st dst (.unif r false)
            | none   => return setDst st dst .unknown
        | none => return setDst st dst .unknown
    return st
  -- PLOP3 / UPLOP3: `PLOP3.LUT Pdst0, Pdst1, Pa, Pb, Pc, immLut0, immLut1`
  if base == "PLOP3" || base == "UPLOP3" then
    if ops.size ≥ 6 then
      let ma? := st.evalGuardMask (parsePredToken ops[2]!)
      let mb? := st.evalGuardMask (parsePredToken ops[3]!)
      let mc? := st.evalGuardMask (parsePredToken ops[4]!)
      let evalLut (lutTok : String) : Option Nat :=
        (parseSassInt lutTok).bind fun li => evalPlop3Opt ma? mb? mc? (UInt8.ofNat (li.toNat % 256))
      let s1 := st.setPredMasked ops[0]! gMask (evalLut ops[5]!)
      return if ops.size ≥ 7 then s1.setPredMasked ops[1]! gMask (evalLut ops[6]!) else s1
    return st
  -- ISETP / UISETP: track warp-active predicate masks on lane-dependent comparisons (with `.AND`/`.OR`/`.XOR` combiner)
  if base == "ISETP" || base == "UISETP" then
    if ops.size ≥ 4 then
      let va := st.evalOperand ops[2]!
      let vb := st.evalOperand ops[3]!
      let combMask? : Option Nat :=
        if ops.size ≥ 5 then st.evalGuardMask (parsePredToken ops[4]!)
        else some fullWarpMask32
      let effMask? : Option Nat := do
        let m ← evalIsetpMask op va vb
        let cm ← combMask?
        if fastHasSub op ".OR" then pure (m ||| cm)
        else if fastHasSub op ".XOR" then pure (m ^^^ cm)
        else pure (m &&& cm)
      let s1 := st.setPredMasked ops[0]! gMask effMask?
      return s1.setPredMasked ops[1]! gMask (effMask?.map (fullWarpMask32 ^^^ ·))
    return st
  -- Any other instruction writing a vector/uniform destination register invalidates it
  if !isNonRegWriteOp base then
    if ops.size ≥ 1 then
      if let some dst := parseSassReg ops[0]! then
        let is64 := fastHasSub op ".64" || fastHasSub op ".128"
        return invalidateDst st dst is64
  return st

/-! ### 5. Function Splitter & Loop Detector -/

/-- Parse `EF_CUDA_SM<N>` architecture tag from an `nvdisasm` `.headerflags` line. -/
private def parseNvdisasmArch? (line : String) : Option String := Id.run do
  if !fastHasSub line "EF_CUDA_SM" then return none
  let parts := line.splitOn "EF_CUDA_SM"
  if parts.length < 2 then return none
  let tail := parts[1]!
  let n := tail.utf8ByteSize
  let mut k := 0
  while k < n do
    let b := fastByteAt tail k
    if 48 ≤ b && b ≤ 57 then k := k + 1 else break
  if k == 0 then return none
  return some s!"sm_{fastSlice tail 0 k}"

/-- Parse an `nvdisasm` `.section` directive:
    - `.section .text.<name>,...` → `some (some name)` (starts a new kernel)
    - `.section <other>,...`      → `some none` (ends current kernel; skips `.nv.info`/`.rodata`/etc.) -/
private def parseNvdisasmSection? (t : String) : Option (Option String) := Id.run do
  if !t.startsWith ".section" then return none
  -- Must be `.section` followed by whitespace (not `.sectioninfo`)
  if t.utf8ByteSize ≤ 8 then return none
  let b8 := fastByteAt t 8
  if b8 != 32 && b8 != 9 then return none
  let (_, rest0) := fastSplitFirstWs t
  let rest := trimStr rest0
  if rest.startsWith ".text." then
    let after := fastSlice rest 6 rest.utf8ByteSize
    let n := after.utf8ByteSize
    let mut k := 0
    while k < n do
      let b := fastByteAt after k
      if b == 44 || b == 32 || b == 9 || b == 34 then break
      k := k + 1
    if k > 0 then return some (some (fastSlice after 0 k))
  return some none

/-- Split a `cuobjdump --dump-sass` / `nvdisasm` dump into `(arch, funcName, lines)`. -/
def splitSassFunctions (text : String) : Array (String × String × Array String) := Id.run do
  let rawLines := fastSplitLines text
  let mut curArch := "sm_90a"
  let mut curName : Option String := none
  let mut curBody : Array String := #[]
  let mut out : Array (String × String × Array String) := #[]
  for ln in rawLines do
    let t := trimStr ln
    if fastHasSub t "arch = sm_" then
      let parts := t.splitOn "arch = "
      if parts.length ≥ 2 then
        curArch := trimStr parts[1]!
    else if fastHasSub t "code for sm_" then
      let parts := t.splitOn "code for "
      if parts.length ≥ 2 then
        curArch := trimStr parts[1]!
    else if let some a := parseNvdisasmArch? t then
      curArch := a
    else if t.startsWith ".target" then
      let (_, rest) := fastSplitFirstWs t
      let a := trimStr rest
      if a.startsWith "sm_" then curArch := a
    else if fastHasSub t "Function : " then
      if let some nm := curName then
        if !curBody.isEmpty then out := out.push (curArch, nm, curBody)
      let parts := t.splitOn "Function : "
      curName := some (if parts.length ≥ 2 then trimStr parts[1]! else "sass_kernel")
      curBody := #[]
    else if let some secName? := parseNvdisasmSection? t then
      if let some nm := curName then
        if !curBody.isEmpty then out := out.push (curArch, nm, curBody)
      curName := secName?
      curBody := #[]
    else if curName.isSome then
      curBody := curBody.push ln
    else if (parseLeadingPc t).isSome then
      -- Bare nvdisasm snippet without `Function :` or `.section .text.` header
      curName := some "sass_kernel"
      curBody := #[ln]
  if let some nm := curName then
    if !curBody.isEmpty then out := out.push (curArch, nm, curBody)
  return out

/-- Resolve a SASS `BRA` target token: either a hex/decimal PC (`0x1a0`) from `cuobjdump`,
    or a symbolic label (`.L_x_12` / `` `(.L_x_12) ``) from `nvdisasm`. -/
private def resolveBranchTarget? (labelToPc : Std.HashMap String Nat) (rawTok : String) : Option Nat := Id.run do
  if let some k := parseSassInt rawTok then
    return if k ≥ 0 then some k.toNat else none
  let s0 := trimStr rawTok
  let n := s0.utf8ByteSize
  let mut lo := 0
  let mut hi := n
  while lo < hi && (fastByteAt s0 lo == 96 || fastByteAt s0 lo == 40) do -- '`' or '('
    lo := lo + 1
  while hi > lo && fastByteAt s0 (hi - 1) == 41 do -- ')'
    hi := hi - 1
  if lo < hi then
    return labelToPc.get? (fastSlice s0 lo hi)
  return none

/-- Detect backward `BRA` loop intervals `(targetPc, branchPc)` in a SASS instruction list. -/
private def detectSassLoops (instrs : Array SassInstr) (labelToPc : Std.HashMap String Nat := {}) :
    Array (Nat × Nat) := Id.run do
  let mut loops : Array (Nat × Nat) := #[]
  for ins in instrs do
    if ins.baseOp == "BRA" && ins.operands.size ≥ 1 then
      let targetTok := ins.operands[ins.operands.size - 1]!
      if let some tgt := resolveBranchTarget? labelToPc targetTok then
        if tgt ≤ ins.pc then
          loops := loops.push (tgt, ins.pc)
  return loops

private def pcInLoop (loops : Array (Nat × Nat)) (pc : Nat) : Bool :=
  loops.any fun (lo, hi) => lo ≤ pc && pc ≤ hi

/-! ### 5.5. Basic-Block CFG, Sound Join & Dead-Branch Pruning -/

/-- Sound lattice join of two abstract `SassState`s at a CFG merge point:
    entries agreeing across both predecessors survive; differing or missing entries drop to `.unknown`. -/
private def joinSassState (s1 s2 : SassState) : SassState := Id.run do
  let mut rRegs : Std.HashMap Nat SassVal := {}
  for (k, v1) in s1.rRegs.toList do
    if let some v2 := s2.rRegs.get? k then
      if v1 == v2 then rRegs := rRegs.insert k v1
  let mut urRegs : Std.HashMap Nat SassVal := {}
  for (k, v1) in s1.urRegs.toList do
    if let some v2 := s2.urRegs.get? k then
      if v1 == v2 then urRegs := urRegs.insert k v1
  let mut pMasks : Std.HashMap Nat Nat := {}
  for (k, m1) in s1.pMasks.toList do
    if let some m2 := s2.pMasks.get? k then
      if m1 == m2 then pMasks := pMasks.insert k m1
  let mut upVals : Std.HashMap Nat Bool := {}
  for (k, b1) in s1.upVals.toList do
    if let some b2 := s2.upVals.get? k then
      if b1 == b2 then upVals := upVals.insert k b1
  let mut localMem : Std.HashMap Nat SassVal := {}
  for (k, v1) in s1.localMem.toList do
    if let some v2 := s2.localMem.get? k then
      if v1 == v2 then localMem := localMem.insert k v1
  return {
    rRegs, urRegs, pMasks, upVals, localMem,
    activeWarpMask := s1.activeWarpMask ||| s2.activeWarpMask,
    seenCondBranch := s1.seenCondBranch || s2.seenCondBranch
  }

/-- Merge `incoming` into an optional accumulated block-entry state. -/
private def mergeIntoOpt (cur : Option SassState) (inc : SassState) : Option SassState :=
  match cur with
  | none    => some inc
  | some s0 => some (joinSassState s0 inc)

/-- Extract `(targetPc?, hasFallthrough, condPred?, isIndirect)` for a block terminator
    (`BRA`/`BRX`/`BRXU`/`EXIT`/`RET`). -/
private def analyzeTerminator (labelToPc : Std.HashMap String Nat) (ins : SassInstr) :
    Option (Option Nat × Bool × Option (Bool × Bool × Nat) × Bool) :=
  let b := ins.baseOp
  if b == "EXIT" || b == "RET" then
    let cond? := ins.guard
    some (none, cond?.isSome, cond?, false)
  else if b == "BRX" || b == "BRXU" then
    -- Indirect switch jump table (`BRX R10 -0x6570` / `BRXU UR4 -0x1f0`).
    let cond? := ins.guard
    some (none, cond?.isSome, cond?, true)
  else if b == "BRA" then
    let tgt? : Option Nat :=
      if ins.operands.size ≥ 1 then
        resolveBranchTarget? labelToPc ins.operands[ins.operands.size - 1]!
      else none
    -- `BRA.U [!]UP0, 0x...` carries its uniform predicate in operand 0; `@P0 BRA 0x...` in `ins.guard`.
    let cond? : Option (Bool × Bool × Nat) :=
      match ins.guard with
      | some g => some g
      | none   => if ins.operands.size ≥ 2 then parsePredToken ins.operands[0]! else none
    let falls := cond?.isSome || fastHasSub ins.opcode ".DIV"
    some (tgt?, falls, cond?, false)
  else
    none

/-- Refine uniform predicates (`UP0..UP6`) and the SIMT active-lane mask along the taken
    or fallthrough edge of a conditional terminator (`@P EXIT`, `@P BRA`, `BRA.U`). -/
private def refineBranchEdge (st : SassState) (pred? : Option (Bool × Bool × Nat))
    (taken : Bool) : SassState :=
  let s1 :=
    match pred? with
    | some (neg, true, idx) =>
        if idx < 7 then
          let val := if taken then !neg else neg
          { st with upVals := st.upVals.insert idx val }
        else st
    | _ => st
  match st.evalGuardMask pred? with
  | some gm =>
      let laneMask := if taken then gm else fullWarpMask32 ^^^ gm
      { s1 with activeWarpMask := st.activeWarpMask &&& laneMask }
  | none => s1

private def preserveNonZeroMask (baseMask : Nat) (s : SassState) : SassState :=
  if s.activeWarpMask == 0 then { s with activeWarpMask := baseMask } else s

/-- Split a SASS instruction array into basic blocks `(blocks, pcToBlockIdx)` at `BRA` targets
    and immediately after `BRA`/`EXIT`/`RET` terminators. -/
private def buildSassBlocks (instrs : Array SassInstr) (labelToPc : Std.HashMap String Nat := {}) :
    Array (Array SassInstr) × Std.HashMap Nat Nat := Id.run do
  if instrs.isEmpty then return (#[], {})
  let mut pcToIdx : Std.HashMap Nat Nat := {}
  for i in [0:instrs.size] do
    pcToIdx := pcToIdx.insert instrs[i]!.pc i
  let mut isLeader : Array Bool := Array.replicate instrs.size false
  isLeader := isLeader.set! 0 true
  for i in [0:instrs.size] do
    let ins := instrs[i]!
    if let some (tgt?, _, _, _) := analyzeTerminator labelToPc ins then
      if let some tpc := tgt? then
        if let some tidx := pcToIdx.get? tpc then
          isLeader := isLeader.set! tidx true
      if i + 1 < instrs.size then
        isLeader := isLeader.set! (i + 1) true
  let mut blocks : Array (Array SassInstr) := #[]
  let mut pcToBlk : Std.HashMap Nat Nat := {}
  let mut cur : Array SassInstr := #[]
  for i in [0:instrs.size] do
    if i > 0 && isLeader[i]! && !cur.isEmpty then
      let bIdx := blocks.size
      pcToBlk := pcToBlk.insert cur[0]!.pc bIdx
      blocks := blocks.push cur
      cur := #[]
    cur := cur.push instrs[i]!
  if !cur.isEmpty then
    let bIdx := blocks.size
    pcToBlk := pcToBlk.insert cur[0]!.pc bIdx
    blocks := blocks.push cur
  return (blocks, pcToBlk)

/-- Resolve a `SassVal` to concrete 32-lane addresses `(addrsU32, isUniformAddr)` when either
    concrete or uniform-coefficient affine (uniform constant-bank base offset). -/
private def resolveConcreteAddr? (mask : Nat) (aval : SassVal) : Option (Array UInt32 × Bool) :=
  match aval with
  | .unif v _ => some (Array.replicate 32 v, true)
  | .vec a _  => if a.size == 32 then some (a, SassVal.uniformOnMask mask a) else none
  | .affine _ base coeff _ =>
      if base.size == 32 && coeff.size == 32 && SassVal.uniformOnMask mask coeff then
        some (base, SassVal.uniformOnMask mask base)
      else none
  | .unknown => none

/-- Concrete SMEM site evaluation shared across Pass 0, multi-iteration loop IV checks,
    and non-zero `(tid.y, warpid)` probes. -/
private structure ConcreteSmemEval where
  addrsNat         : Array Nat
  bankConflictFree : Bool
  maxWay           : Nat
  excessWavefronts : Nat
  misaligned       : Bool
  writeRace        : Bool
  activeMask       : Nat
  activeLanes      : Nat
  hasParamBase     : Bool

private def evalSmemSiteConcrete (st : SassState) (ins : SassInstr)
    (kind : AccessKind) (width : AccessWidth) : Option ConcreteSmemEval := Id.run do
  let some addrTok := ins.operands.find? (fun tok => fastHasSub tok "[") | return none
  let rawMask := st.guardMask ins.guard &&& st.activeWarpMask
  let mask :=
    match width with
    | .ldmatrix_x1 => rawMask &&& 0xff
    | .ldmatrix_x2 => rawMask &&& 0xffff
    | _ => rawMask
  let actLanes := popcount32 mask
  let aval := evalMemAddr st addrTok
  let some (addrsU32, isUnifAddr) := resolveConcreteAddr? mask aval | return none
  let addrsNat := addrsU32.map UInt32.toNat
  let (bcf0, mw0, ex0) := fastMaskedBankStatsArr kind width mask addrsNat
  let hasUnknownGuard := ins.guard.isSome && (st.evalGuardMask ins.guard).isNone
  let electedUnif := isUnifAddr && (st.seenCondBranch || ins.guard.isSome)
  let (bcf, mw, ex) :=
    if kind == .atomic && (electedUnif || hasUnknownGuard) then (true, 1, 0)
    else (bcf0, mw0, ex0)
  let alignBytes := width.bytesPerAccess
  let mut mis := false
  for i in [0:32] do
    if mask.testBit i && alignBytes > 1 && addrsNat[i]! % alignBytes != 0 then
      mis := true
  let wr :=
    if kind == .store then
      if hasUnknownGuard || electedUnif then false
      else !fastCheckMaskedWarpByteWriteRaceFreeArr width mask addrsNat
    else false
  return some {
    addrsNat, bankConflictFree := bcf, maxWay := mw, excessWavefronts := ex,
    misaligned := mis, writeRace := wr, activeMask := mask, activeLanes := actLanes,
    hasParamBase := aval.isParamBase
  }

/-- Build the next-iteration loop-header state from `hdrSt` and `latchSt`:
    preserves loop-invariant registers from `hdrSt` while advancing concrete loop-carried registers. -/
private def advanceLoopHeaderState (hdrSt latchSt : SassState) : Option SassState := Id.run do
  let mut changed := false
  let mut rRegs := hdrSt.rRegs
  for (k, vLatch) in latchSt.rRegs.toList do
    if vLatch != .unknown then
      if let some vHdr := hdrSt.rRegs.get? k then
        if vHdr != .unknown && vLatch != vHdr then
          rRegs := rRegs.insert k vLatch
          changed := true
  let mut urRegs := hdrSt.urRegs
  for (k, vLatch) in latchSt.urRegs.toList do
    if vLatch != .unknown then
      if let some vHdr := hdrSt.urRegs.get? k then
        if vHdr != .unknown && vLatch != vHdr then
          urRegs := urRegs.insert k vLatch
          changed := true
  if !changed then return none
  return some {
    rRegs, urRegs,
    pMasks := latchSt.pMasks,
    upVals := latchSt.upVals,
    localMem := latchSt.localMem,
    activeWarpMask := hdrSt.activeWarpMask,
    seenCondBranch := hdrSt.seenCondBranch || latchSt.seenCondBranch
  }

/-- Merge a secondary concrete evaluation (from loop iteration `k ≥ 1` or non-zero `tid.y`/`warpid`)
    into the recorded `sites` array, keeping worst-case conflict/alignment/write-race findings. -/
private def mergeSecondarySiteEval (sites : Array SassSiteResult)
    (siteIdxByPc : Std.HashMap Nat Nat) (pc : Nat) (ev : ConcreteSmemEval)
    (conflictSites unresolvedSites errorSites : Nat) :
    Array SassSiteResult × Nat × Nat × Nat :=
  match siteIdxByPc.get? pc with
  | none => (sites, conflictSites, unresolvedSites, errorSites)
  | some sIdx =>
      match sites[sIdx]? with
      | none => (sites, conflictSites, unresolvedSites, errorSites)
      | some prev =>
          if !prev.resolved then
            let updated : SassSiteResult := {
              prev with
              activeMask := ev.activeMask, activeLanes := ev.activeLanes,
              sampleAddrs := ev.addrsNat, bankConflictFree := ev.bankConflictFree,
              maxWay := ev.maxWay, excessWavefronts := ev.excessWavefronts,
              misaligned := ev.misaligned, writeRace := ev.writeRace,
              hasParamBase := ev.hasParamBase, resolved := true
            }
            let c' := if !ev.bankConflictFree then conflictSites + 1 else conflictSites
            let u' := if unresolvedSites > 0 then unresolvedSites - 1 else 0
            let e' := if ev.misaligned || ev.writeRace then errorSites + 1 else errorSites
            (sites.set! sIdx updated, c', u', e')
          else
            let worseConf := (!ev.bankConflictFree && prev.bankConflictFree) ||
              ev.maxWay > prev.maxWay || ev.excessWavefronts > prev.excessWavefronts
            let newMis := prev.misaligned || ev.misaligned
            let newWr := prev.writeRace || ev.writeRace
            let prevErr := prev.misaligned || prev.writeRace
            let newErr := newMis || newWr
            if !worseConf && newErr == prevErr then
              (sites, conflictSites, unresolvedSites, errorSites)
            else
              let updated : SassSiteResult := {
                prev with
                sampleAddrs := if worseConf || (!prevErr && newErr) then ev.addrsNat else prev.sampleAddrs,
                bankConflictFree := prev.bankConflictFree && ev.bankConflictFree,
                maxWay := max prev.maxWay ev.maxWay,
                excessWavefronts := max prev.excessWavefronts ev.excessWavefronts,
                misaligned := newMis, writeRace := newWr
              }
              let c' := if prev.bankConflictFree && !ev.bankConflictFree then conflictSites + 1 else conflictSites
              let e' := if !prevErr && newErr then errorSites + 1 else errorSites
              (sites.set! sIdx updated, c', unresolvedSites, e')

/-! ### 6. Main SASS Kernel & File Auditor -/

/-- Audit one parsed SASS function and produce bank-conflict, parametric, coalescing, and anti-pattern findings. -/
def auditSassFunction (arch name : String) (lines : Array String) (checkGlobal : Bool := false) :
    SassKernelResult := Id.run do
  let mut instrs : Array SassInstr := #[]
  let mut labelToPc : Std.HashMap String Nat := {}
  let mut pendingLabels : Array String := #[]
  let mut curFile : Option String := none
  let mut curLine : Option Nat := none
  let mut hasTidY := false
  let mut hasWarpId := false
  for ln in lines do
    let tl := trimStr ln
    if let some (sf, sl) := parseLineInfoComment tl then
      curFile := some sf
      curLine := some sl
    else if tl.startsWith ".L" && tl.endsWith ":" && !fastHasSub tl " " then
      pendingLabels := pendingLabels.push (fastSlice tl 0 (tl.utf8ByteSize - 1))
    else if let some ins := parseSassLine tl curFile curLine then
      if !pendingLabels.isEmpty then
        for lbl in pendingLabels do
          labelToPc := labelToPc.insert lbl ins.pc
        pendingLabels := #[]
      if (ins.baseOp == "S2R" || ins.baseOp == "S2UR") && ins.operands.size ≥ 2 then
        let sr := trimStr ins.operands[1]!
        if sr == "SR_TID.Y" then hasTidY := true
        else if sr == "SR_WARPID" then hasWarpId := true
      instrs := instrs.push ins
  let loops := detectSassLoops instrs labelToPc
  let (blocks, pcToBlk) := buildSassBlocks instrs labelToPc
  let numBlks := blocks.size
  -- Forward DAG dataflow tables: feasible incoming states + structural fallback + BRX switch join.
  let mut feasIn   : Array (Option SassState) := Array.replicate numBlks none
  let mut structIn : Array (Option SassState) := Array.replicate numBlks none
  let mut blkEntry : Array SassState          := Array.replicate numBlks {}
  let mut brxJoin  : Option SassState := none
  if numBlks > 0 then
    feasIn := feasIn.set! 0 (some {})
    structIn := structIn.set! 0 (some {})

  let mut sites : Array SassSiteResult := #[]
  let mut siteIdxByPc : Std.HashMap Nat Nat := {}
  let mut parametricSites : Array SassParamSiteResult := #[]
  let mut globalSites : Array SassGlobalSiteResult := #[]
  let mut stats : SassPatternStats := {}
  let mut conflictSites : Nat := 0
  let mut unresolvedSites : Nat := 0
  let mut errorSites : Nat := 0
  let mut warnings : Array String := #[]

  for bi in [0:numBlks] do
    let blk := blocks[bi]!
    let (st0, enteredViaStatic) : SassState × Bool :=
      match feasIn[bi]! with
      | some s => (s, true)
      | none   =>
          match structIn[bi]! with
          | some s => (s, true)
          | none   => (brxJoin.getD {}, false)
    blkEntry := blkEntry.set! bi st0
    let mut st : SassState := st0
    -- Track previous LDS/STS `(pc, sampleAddrs)` within a basic block to flag `ptxas` split-load patterns.
    let mut prevLds32 : Option (Nat × Array Nat) := none

    for ins in blk do
      -- Skip statically dead `@!PT` / `@!UPT` hardware delay/padding ops (e.g. `@!PT LDS RZ, [RZ]`)
      let deadGuard :=
        match ins.guard with
        | some (true, _, 7) => true
        | _ => false
      if deadGuard then continue
      let inLoop := pcInLoop loops ins.pc
      let b := ins.baseOp
      let op := ins.opcode
      if b == "BRA" || b == "ELECT" || b == "BSSY" || b == "BSYNC" then
        st := { st with seenCondBranch := true }

      -- Update `sass-king` pattern counters
      if b == "LDS" then
        match sassLdsStsWidth op with
        | .b128 => stats := { stats with lds128 := stats.lds128 + 1 }
        | .b64  => stats := { stats with lds64 := stats.lds64 + 1 }
        | .b16  => stats := { stats with lds16 := stats.lds16 + 1 }
        | .b8   => stats := { stats with lds8 := stats.lds8 + 1 }
        | _     => stats := { stats with lds32 := stats.lds32 + 1 }
      else if b == "STS" then
        match sassLdsStsWidth op with
        | .b128 => stats := { stats with sts128 := stats.sts128 + 1 }
        | .b64  => stats := { stats with sts64 := stats.sts64 + 1 }
        | .b16  => stats := { stats with sts16 := stats.sts16 + 1 }
        | .b8   => stats := { stats with sts8 := stats.sts8 + 1 }
        | _     => stats := { stats with sts32 := stats.sts32 + 1 }
      else if b == "LDSM" then stats := { stats with ldsm := stats.ldsm + 1 }
      else if b == "STSM" then stats := { stats with stsm := stats.stsm + 1 }
      else if b == "LDGSTS" then stats := { stats with ldgsts := stats.ldgsts + 1 }
      else if b == "ATOMS" || b == "REDS" then stats := { stats with atoms := stats.atoms + 1 }
      else if b == "LDG" then
        if fastHasSub op ".128" then stats := { stats with ldg128 := stats.ldg128 + 1 }
        else if fastHasSub op ".64" then stats := { stats with ldg64 := stats.ldg64 + 1 }
        else stats := { stats with ldg32 := stats.ldg32 + 1 }
      else if b == "STG" then
        if fastHasSub op ".128" then stats := { stats with stg128 := stats.stg128 + 1 }
        else if fastHasSub op ".64" then stats := { stats with stg64 := stats.stg64 + 1 }
        else stats := { stats with stg32 := stats.stg32 + 1 }
      else if b == "LDL" then
        stats := { stats with ldlSpills := stats.ldlSpills + 1,
                              hotSpills := stats.hotSpills + (if inLoop then 1 else 0) }
      else if b == "STL" then
        stats := { stats with stlSpills := stats.stlSpills + 1,
                              hotSpills := stats.hotSpills + (if inLoop then 1 else 0) }
      else if b == "MUFU" then stats := { stats with mufuOps := stats.mufuOps + 1 }
      else if b == "CALL" then stats := { stats with localCalls := stats.localCalls + 1 }
      else if b == "HMMA" || b == "QMMA" || b == "OMMA" || b == "IMMA" || b == "DMMA" ||
              fastHasSub b "WGMMA" || fastHasSub b "UTCMMA" || fastHasSub b "UTCQMMA" then
        stats := { stats with mmaOps := stats.mmaOps + 1 }

      -- Audit shared-memory access sites
      if let some (kind, width) := classifySassSmemOp op b then
        let pushUnresolved (mask actLanes : Nat) : SassSiteResult := {
          pc := ins.pc, opcode := op, kind, accessWidth := width,
          activeMask := mask, activeLanes := actLanes, inLoop,
          sampleAddrs := #[], bankConflictFree := true,
          maxWay := 1, excessWavefronts := 0,
          misaligned := false, writeRace := false,
          hasParamBase := false, resolved := false,
          sourceFile := ins.sourceFile, sourceLine := ins.sourceLine
        }
        match evalSmemSiteConcrete st ins kind width with
        | some ev =>
            if !ev.bankConflictFree then conflictSites := conflictSites + 1
            if ev.misaligned || ev.writeRace then errorSites := errorSites + 1
            -- Detect split `LDS.32` pairs (e.g. `FBGEMM#6979` broken `LDS.64` alignment)
            if b == "LDS" && width == .b32 then
              match prevLds32 with
              | some (prevPc, prevAddrs) =>
                  let mut allAdj4 := true
                  for i in [0:32] do
                    if ev.addrsNat[i]! != prevAddrs[i]! + 4 then allAdj4 := false
                  if allAdj4 && ins.pc ≤ prevPc + 0x40 then
                    warnings := warnings.push s!"pc=0x{Nat.toDigits 16 prevPc |> String.ofList}/0x{Nat.toDigits 16 ins.pc |> String.ofList}: consecutive 32-bit `LDS` at +4B offset (possible `ptxas` `LDS.64` de-vectorization)"
              | none => pure ()
              prevLds32 := some (ins.pc, ev.addrsNat)
            else
              prevLds32 := none
            siteIdxByPc := siteIdxByPc.insert ins.pc sites.size
            sites := sites.push {
              pc := ins.pc, opcode := op, kind, accessWidth := width,
              activeMask := ev.activeMask, activeLanes := ev.activeLanes, inLoop,
              sampleAddrs := ev.addrsNat, bankConflictFree := ev.bankConflictFree,
              maxWay := ev.maxWay, excessWavefronts := ev.excessWavefronts,
              misaligned := ev.misaligned, writeRace := ev.writeRace,
              hasParamBase := ev.hasParamBase, resolved := true,
              sourceFile := ins.sourceFile, sourceLine := ins.sourceLine
            }
        | none =>
            let rawMask := st.guardMask ins.guard &&& st.activeWarpMask
            let mask :=
              match width with
              | .ldmatrix_x1 => rawMask &&& 0xff
              | .ldmatrix_x2 => rawMask &&& 0xffff
              | _ => rawMask
            let actLanes := popcount32 mask
            match ins.operands.find? (fun tok => fastHasSub tok "[") with
            | none => unresolvedSites := unresolvedSites + 1
            | some addrTok =>
                -- Check if `aval` is a 1-parameter strided affine `c[0x0][off]` expression;
                -- verify universally over all `P : Nat` via mod-128B periodicity (`Parametric.lean`).
                match evalMemAddr st addrTok with
                | .affine pname baseA coeffA _ =>
                    if baseA.size == 32 && coeffA.size == 32 then
                      let alignReq := width.bytesPerAccess
                      let evalAt (pVal : Nat) (l : Fin 32) : Nat :=
                        (baseA[l.val]! + coeffA[l.val]! * UInt32.ofNat pVal).toNat
                      let allAlignedAt (pVal : Nat) : Bool := Id.run do
                        for li in [0:32] do
                          if mask.testBit li then
                            if (baseA[li]! + coeffA[li]! * UInt32.ofNat pVal).toNat % alignReq != 0 then
                              return false
                        return true
                      let paramStep :=
                        (([1, 2, 4, 8, 16] : List Nat).find? (fun s => allAlignedAt (128 + s))).getD (max 4 alignReq)
                      let coeffGcd := Id.run do
                        let mut g : Nat := 128
                        for li in [0:32] do
                          if mask.testBit li then g := Nat.gcd g coeffA[li]!.toNat
                        return max 1 g
                      let effPeriod := max paramStep (128 / coeffGcd)
                      let analysis := analyzeNvidiaSymbolicParam pname kind width mask evalAt paramStep effPeriod
                      parametricSites := parametricSites.push {
                        pc := ins.pc, opcode := op, kind, accessWidth := width,
                        accessBytes := alignReq, isStore := kind == .store,
                        activeMask := mask, activeLanes := actLanes, inLoop,
                        paramName := analysis.paramName, modulus := analysis.modulus,
                        alignStep := analysis.alignStep, verdict := analysis.verdict,
                        precondition := analysis.precondition,
                        goodResidues := analysis.goodResidues, badResidues := analysis.badResidues,
                        worstWay := analysis.worstWay, worstWitness := analysis.worstWitness,
                        sourceFile := ins.sourceFile, sourceLine := ins.sourceLine
                      }
                    else
                      unresolvedSites := unresolvedSites + 1
                      siteIdxByPc := siteIdxByPc.insert ins.pc sites.size
                      sites := sites.push (pushUnresolved mask actLanes)
                | _ =>
                    unresolvedSites := unresolvedSites + 1
                    siteIdxByPc := siteIdxByPc.insert ins.pc sites.size
                    sites := sites.push (pushUnresolved mask actLanes)

      -- Optional global-memory 32B sector coalescing audit
      if checkGlobal then
        if let some (isSt, bpl) := classifySassGlobalOp op b then
          let addrOp? := ins.operands.find? (fun tok => fastHasSub tok "[")
          match addrOp? with
          | some addrTok =>
              let aval := evalMemAddr st addrTok
              match resolveConcreteAddr? fullWarpMask32 aval with
              | some (addrsU32, _) =>
                  let addrsNat := addrsU32.map UInt32.toNat
                  let fn : Fin 32 → Nat := fun l => addrsNat[l.val]!
                  let secs := (touchedSectors bpl fn).length
                  let opt := optimalSectorCount bpl
                  globalSites := globalSites.push {
                    pc := ins.pc, opcode := op, isStore := isSt,
                    bytesPerLane := bpl, inLoop,
                    distinctSectors := secs, optimalSectors := opt,
                    coalesced := secs ≤ opt, resolved := true,
                    sourceFile := ins.sourceFile, sourceLine := ins.sourceLine
                  }
              | none =>
                  globalSites := globalSites.push {
                    pc := ins.pc, opcode := op, isStore := isSt,
                    bytesPerLane := bpl, inLoop,
                    distinctSectors := 0, optimalSectors := optimalSectorCount bpl,
                    coalesced := true, resolved := false,
                    sourceFile := ins.sourceFile, sourceLine := ins.sourceLine
                  }
          | none => pure ()

      -- Advance register / predicate state
      st := stepSassState st ins

    -- Propagate block-exit state along forward CFG edges (ignoring back-edges to preserve loop-entry state).
    let term? := if blk.isEmpty then none else analyzeTerminator labelToPc blk[blk.size - 1]!
    match term? with
    | none =>
        if bi + 1 < numBlks then
          feasIn := feasIn.set! (bi + 1) (mergeIntoOpt feasIn[bi + 1]! st)
          structIn := structIn.set! (bi + 1) (mergeIntoOpt structIn[bi + 1]! st)
    | some (tgt?, falls, cond?, isIndirect) =>
        let stTaken := refineBranchEdge st cond? true
        let stFall := refineBranchEdge st cond? false
        let takenFeasible := stTaken.activeWarpMask != 0
        let fallFeasible := falls && stFall.activeWarpMask != 0
        if isIndirect && takenFeasible then
          let stBrx := { stTaken with seenCondBranch := true }
          brxJoin := if enteredViaStatic then some stBrx else mergeIntoOpt brxJoin stBrx
        if let some tpc := tgt? then
          if let some dstBlk := pcToBlk.get? tpc then
            if dstBlk > bi then
              structIn := structIn.set! dstBlk
                (mergeIntoOpt structIn[dstBlk]! (preserveNonZeroMask st.activeWarpMask stTaken))
              if takenFeasible then
                feasIn := feasIn.set! dstBlk (mergeIntoOpt feasIn[dstBlk]! stTaken)
            else if takenFeasible && bi - dstBlk ≤ 16 then
              -- Multi-iteration loop IV verification (`k = 1, 2, 3`) on inner loops:
              -- catches odd-stride bank conflicts or misalignments that only appear on `k ≥ 1`.
              if let some nextSt0 := advanceLoopHeaderState blkEntry[dstBlk]! stTaken then
                let mut curHdr := nextSt0
                let span := bi - dstBlk + 1
                for _iter in [0:3] do
                  let mut lFeas : Array (Option SassState) := Array.replicate span none
                  lFeas := lFeas.set! 0 (some curHdr)
                  let mut latchExit? : Option SassState := none
                  for offB in [0:span] do
                    let lj := dstBlk + offB
                    if let some ls0 := lFeas[offB]! then
                      let mut lst := ls0
                      let lblk := blocks[lj]!
                      for lins in lblk do
                        let deadG := match lins.guard with | some (true, _, 7) => true | _ => false
                        if deadG then continue
                        if lins.baseOp == "BRA" || lins.baseOp == "ELECT" ||
                           lins.baseOp == "BSSY" || lins.baseOp == "BSYNC" then
                          lst := { lst with seenCondBranch := true }
                        if let some (lkind, lwidth) := classifySassSmemOp lins.opcode lins.baseOp then
                          if let some ev := evalSmemSiteConcrete lst lins lkind lwidth then
                            let (s', c', u', e') :=
                              mergeSecondarySiteEval sites siteIdxByPc lins.pc ev conflictSites unresolvedSites errorSites
                            sites := s'; conflictSites := c'; unresolvedSites := u'; errorSites := e'
                        lst := stepSassState lst lins
                      if lj == bi then
                        latchExit? := some lst
                      else
                        let lterm? := if lblk.isEmpty then none else analyzeTerminator labelToPc lblk[lblk.size - 1]!
                        match lterm? with
                        | none =>
                            if offB + 1 < span then
                              lFeas := lFeas.set! (offB + 1) (mergeIntoOpt lFeas[offB + 1]! lst)
                        | some (ltgt?, lfalls, lcond?, _) =>
                            let lTaken := refineBranchEdge lst lcond? true
                            let lFall := refineBranchEdge lst lcond? false
                            if let some ltpc := ltgt? then
                              if let some ldst := pcToBlk.get? ltpc then
                                if ldst > lj && ldst ≤ bi && lTaken.activeWarpMask != 0 then
                                  let lOff := ldst - dstBlk
                                  lFeas := lFeas.set! lOff (mergeIntoOpt lFeas[lOff]! lTaken)
                            if lfalls && lFall.activeWarpMask != 0 && offB + 1 < span then
                              lFeas := lFeas.set! (offB + 1) (mergeIntoOpt lFeas[offB + 1]! lFall)
                  match latchExit? with
                  | none => break
                  | some lstEnd =>
                      let endTaken := refineBranchEdge lstEnd cond? true
                      if endTaken.activeWarpMask == 0 then break
                      match advanceLoopHeaderState curHdr endTaken with
                      | some nextHdr => curHdr := nextHdr
                      | none => break
        if falls && bi + 1 < numBlks then
          structIn := structIn.set! (bi + 1)
            (mergeIntoOpt structIn[bi + 1]! (preserveNonZeroMask st.activeWarpMask stFall))
          if fallFeasible then
            feasIn := feasIn.set! (bi + 1) (mergeIntoOpt feasIn[bi + 1]! stFall)

  -- Non-zero `(tid.y, warpid)` feasible-path probing when the kernel reads `SR_TID.Y` or `SR_WARPID`:
  -- catches unpadded row/warp strides and resolves warpspecialized consumer blocks (`warpid ≥ 1`).
  let probes : List (UInt32 × UInt32) :=
    (if hasTidY then [(1, 0)] else []) ++ (if hasWarpId then [(0, 1)] else [])
  for (pTidY, pWarpId) in probes do
    if numBlks == 0 then break
    let mut pFeas : Array (Option SassState) := Array.replicate numBlks none
    pFeas := pFeas.set! 0 (some {})
    for bi in [0:numBlks] do
      let some pst0 := pFeas[bi]! | continue
      let mut pst := pst0
      let blk := blocks[bi]!
      for ins in blk do
        let deadG := match ins.guard with | some (true, _, 7) => true | _ => false
        if deadG then continue
        if ins.baseOp == "BRA" || ins.baseOp == "ELECT" ||
           ins.baseOp == "BSSY" || ins.baseOp == "BSYNC" then
          pst := { pst with seenCondBranch := true }
        if let some (kind, width) := classifySassSmemOp ins.opcode ins.baseOp then
          if let some ev := evalSmemSiteConcrete pst ins kind width then
            let (s', c', u', e') :=
              mergeSecondarySiteEval sites siteIdxByPc ins.pc ev conflictSites unresolvedSites errorSites
            sites := s'; conflictSites := c'; unresolvedSites := u'; errorSites := e'
        pst := stepSassState pst ins pTidY pWarpId
      let term? := if blk.isEmpty then none else analyzeTerminator labelToPc blk[blk.size - 1]!
      match term? with
      | none =>
          if bi + 1 < numBlks then
            pFeas := pFeas.set! (bi + 1) (mergeIntoOpt pFeas[bi + 1]! pst)
      | some (tgt?, falls, cond?, _) =>
          let pTaken := refineBranchEdge pst cond? true
          let pFall := refineBranchEdge pst cond? false
          if let some tpc := tgt? then
            if let some dstBlk := pcToBlk.get? tpc then
              if dstBlk > bi && pTaken.activeWarpMask != 0 then
                pFeas := pFeas.set! dstBlk (mergeIntoOpt pFeas[dstBlk]! pTaken)
          if falls && pFall.activeWarpMask != 0 && bi + 1 < numBlks then
            pFeas := pFeas.set! (bi + 1) (mergeIntoOpt pFeas[bi + 1]! pFall)

  if stats.hotSpills > 0 then
    warnings := warnings.push s!"PATTERN-09: {stats.hotSpills} local-memory register spill op(s) (`LDL`/`STL`) inside detected loop(s)"
  else if stats.ldlSpills + stats.stlSpills > 0 then
    warnings := warnings.push s!"PATTERN-09: {stats.ldlSpills} `LDL` + {stats.stlSpills} `STL` local-memory register spill op(s)"

  return {
    name, arch, totalInstrs := instrs.size,
    sites, parametricSites, globalSites, stats,
    conflictSites, unresolvedSites, errorSites, warnings
  }

/-- Audit all functions in a `cuobjdump --dump-sass` / `nvdisasm` text dump. -/
def auditSassText (text : String) (archOverride : Option String := none)
    (checkGlobal : Bool := false) : Array SassKernelResult := Id.run do
  let funcs := splitSassFunctions text
  let mut out : Array SassKernelResult := #[]
  for (detectedArch, fnName, bodyLines) in funcs do
    let arch := archOverride.getD detectedArch
    out := out.push (auditSassFunction arch fnName bodyLines checkGlobal)
  return out

/-! ### 7. Proof-Carrying Lean 4 Certificate Emission -/

private def sassWidthCtor : AccessWidth → String
  | .b8 => ".b8"
  | .b16 => ".b16"
  | .b32 => ".b32"
  | .b64 => ".b64"
  | .b128 => ".b128"
  | .b256 => ".b256"
  | .ldmatrix_x1 => ".ldmatrix_x1"
  | .ldmatrix_x2 => ".ldmatrix_x2"
  | .ldmatrix_x4 => ".ldmatrix_x4"

private def sassKindCtor : AccessKind → String
  | .load => ".load"
  | .store => ".store"
  | .atomic => ".atomic"

/-- Emit a standalone kernel-checkable Lean 4 certificate for verified SASS SMEM sites. -/
def emitSassLeanCert (ks : Array SassKernelResult) (maxCertSites : Nat := 32) : String := Id.run do
  let mut lines : Array String := #[
    "import TileCert.Hardware.BankModel",
    "",
    "/-!",
    "  Auto-generated TileCert Proof-Carrying NVIDIA SASS Audit Certificate",
    "  Independently kernel-checkable via `lake env lean <this_file.lean>`.",
    "  Zero `sorry`, zero `native_decide`.",
    "-/",
    "",
    "open TileCert.Hardware",
    "set_option maxRecDepth 8192",
    "",
    "namespace TileCert.Cert.Sass",
    ""
  ]
  let mut emitted := 0
  let mut kIdx := 0
  for k in ks do
    let kTag := sanitizeIdent k.name
    for s in k.sites do
      if emitted ≥ maxCertSites then break
      if !s.resolved || !s.bankConflictFree || s.sampleAddrs.size != 32 then continue
      -- Only emit kernel-checked certificates when the concrete masked bank predicate actually holds
      -- (skips elected single-lane uniform `ATOMS` whose conflict was suppressed heuristically).
      if !(fastMaskedBankStatsArr s.kind s.accessWidth s.activeMask s.sampleAddrs).1 then continue
      let kC := sassKindCtor s.kind
      let wC := sassWidthCtor s.accessWidth
      let arrStr := String.intercalate ", " (s.sampleAddrs.toList.map toString)
      let thmName := s!"k{kIdx}_{kTag}_pc{s.pc}_bcf"
      let opDoc := sanitizeCommentStr s.opcode
      lines := lines.push s!"/-- Verified NVIDIA SASS `{opDoc}` at pc={s.pc} (arch={sanitizeCommentStr k.arch}, active_lanes={s.activeLanes}). -/"
      lines := lines.push s!"theorem {thmName} :"
      lines := lines.push s!"    MaskedBankConflictFree {kC} {wC} {s.activeMask} (fun l => (#[{arrStr}] : Array Nat)[l.val]!) :="
      lines := lines.push s!"  (fastMaskedBankStats_bcf_iff {kC} {wC} {s.activeMask} _).mp (by decide)"
      lines := lines.push ""
      emitted := emitted + 1
    kIdx := kIdx + 1
  lines := lines.push "end TileCert.Cert.Sass"
  return String.intercalate "\n" lines.toList ++ "\n"

/-! ### 8. JSON Serialization -/

private def optJsonStr : Option String → String
  | some s => s!"\"{jsonEscape s}\""
  | none   => "null"

private def optJsonNat : Option Nat → String
  | some n => toString n
  | none   => "null"

private def sassParamSiteToJson (p : SassParamSiteResult) : String :=
  let kindStr := match p.kind with | .load => "load" | .store => "store" | .atomic => "atomic"
  let goodJson := "[" ++ String.intercalate "," (p.goodResidues.map toString) ++ "]"
  let badJson := "[" ++ String.intercalate "," (p.badResidues.map toString) ++ "]"
  "{" ++
  s!"\"pc\":{p.pc}," ++
  s!"\"opcode\":\"{jsonEscape p.opcode}\"," ++
  s!"\"kind\":\"{kindStr}\"," ++
  s!"\"access_bytes\":{p.accessBytes}," ++
  s!"\"is_store\":{p.isStore}," ++
  s!"\"active_mask\":{p.activeMask}," ++
  s!"\"active_lanes\":{p.activeLanes}," ++
  s!"\"in_loop\":{p.inLoop}," ++
  s!"\"param_name\":\"{jsonEscape p.paramName}\"," ++
  s!"\"param2_name\":null," ++
  s!"\"modulus\":{p.modulus}," ++
  s!"\"align_step\":{p.alignStep}," ++
  s!"\"periodicity_proved\":true," ++
  s!"\"proof_method\":\"periodic_exact\"," ++
  s!"\"verdict\":\"{p.verdict.toStr}\"," ++
  s!"\"precondition\":\"{jsonEscape p.precondition}\"," ++
  s!"\"good_residues\":{goodJson}," ++
  s!"\"bad_residues\":{badJson}," ++
  s!"\"worst_way\":{p.worstWay}," ++
  s!"\"worst_witness\":{optJsonNat p.worstWitness}," ++
  s!"\"source_file\":{optJsonStr p.sourceFile}," ++
  s!"\"source_line\":{optJsonNat p.sourceLine}" ++
  "}"

def sassKernelToJson (k : SassKernelResult) : String := Id.run do
  let siteJsons := k.sites.toList.map fun s =>
    let isSt := s.kind == .store
    "{" ++
    s!"\"pc\":{s.pc}," ++
    s!"\"opcode\":\"{jsonEscape s.opcode}\"," ++
    s!"\"kind\":\"{reprStr s.kind}\"," ++
    s!"\"is_store\":{isSt}," ++
    s!"\"width\":\"{reprStr s.accessWidth}\"," ++
    s!"\"active_lanes\":{s.activeLanes}," ++
    s!"\"in_loop\":{s.inLoop}," ++
    s!"\"resolved\":{s.resolved}," ++
    s!"\"bank_conflict_free\":{s.bankConflictFree}," ++
    s!"\"max_way\":{s.maxWay}," ++
    s!"\"excess_wavefronts\":{s.excessWavefronts}," ++
    s!"\"misaligned\":{s.misaligned}," ++
    s!"\"write_race\":{s.writeRace}," ++
    s!"\"source_file\":{optJsonStr s.sourceFile}," ++
    s!"\"source_line\":{optJsonNat s.sourceLine}" ++
    "}"
  let paramJsons := k.parametricSites.toList.map sassParamSiteToJson
  let mut errList : List String := []
  for s in k.sites do
    let pcHex := String.ofList (Nat.toDigits 16 s.pc)
    if s.misaligned then
      errList := errList ++ [s!"pc=0x{pcHex} {s.opcode}: misaligned shared-memory access"]
    if s.writeRace then
      errList := errList ++ [s!"pc=0x{pcHex} {s.opcode}: intra-warp shared-memory write race"]
  let errJsons := errList.map (fun e => s!"\"{jsonEscape e}\"")
  let gJsons := k.globalSites.toList.map fun g =>
    "{" ++
    s!"\"pc\":{g.pc}," ++
    s!"\"opcode\":\"{jsonEscape g.opcode}\"," ++
    s!"\"is_store\":{g.isStore}," ++
    s!"\"bytes_per_lane\":{g.bytesPerLane}," ++
    s!"\"in_loop\":{g.inLoop}," ++
    s!"\"resolved\":{g.resolved}," ++
    s!"\"distinct_sectors\":{g.distinctSectors}," ++
    s!"\"optimal_sectors\":{g.optimalSectors}," ++
    s!"\"coalesced\":{g.coalesced}," ++
    s!"\"source_file\":{optJsonStr g.sourceFile}," ++
    s!"\"source_line\":{optJsonNat g.sourceLine}" ++
    "}"
  let warnJsons := k.warnings.toList.map (fun w => s!"\"{jsonEscape w}\"")
  let st := k.stats
  let opsB32 := st.lds32 + st.sts32
  let opsB64 := st.lds64 + st.sts64
  let opsB128 := st.lds128 + st.sts128 + st.ldsm + st.stsm + st.ldgsts
  let spillOps := st.ldlSpills + st.stlSpills
  let resolvedConcrete := k.sites.size - k.unresolvedSites
  let totalSmemSites := k.sites.size + k.parametricSites.size
  let resolvedTotal := resolvedConcrete + k.parametricSites.size
  let statsJson :=
    "{" ++
    s!"\"lds_32\":{st.lds32},\"lds_64\":{st.lds64},\"lds_128\":{st.lds128}," ++
    s!"\"sts_32\":{st.sts32},\"sts_64\":{st.sts64},\"sts_128\":{st.sts128}," ++
    s!"\"ldsm\":{st.ldsm},\"stsm\":{st.stsm},\"ldgsts\":{st.ldgsts},\"atoms\":{st.atoms}," ++
    s!"\"ldg_32\":{st.ldg32},\"ldg_64\":{st.ldg64},\"ldg_128\":{st.ldg128}," ++
    s!"\"stg_32\":{st.stg32},\"stg_64\":{st.stg64},\"stg_128\":{st.stg128}," ++
    s!"\"ldl_spills\":{st.ldlSpills},\"stl_spills\":{st.stlSpills},\"hot_spills\":{st.hotSpills}," ++
    s!"\"mufu\":{st.mufuOps},\"local_calls\":{st.localCalls},\"mma\":{st.mmaOps}" ++
    "}"
  let sitesArr := "[" ++ String.intercalate "," siteJsons ++ "]"
  let paramArr := "[" ++ String.intercalate "," paramJsons ++ "]"
  return "{" ++
    s!"\"name\":\"{jsonEscape k.name}\"," ++
    s!"\"arch\":\"{jsonEscape k.arch}\"," ++
    s!"\"total_instrs\":{k.totalInstrs}," ++
    s!"\"conflict_sites\":{k.conflictSites}," ++
    s!"\"unresolved_sites\":{k.unresolvedSites}," ++
    s!"\"error_sites\":{k.errorSites}," ++
    s!"\"smem_sites_total\":{totalSmemSites}," ++
    s!"\"smem_sites_sliced\":{resolvedConcrete}," ++
    s!"\"resolved_sites\":{resolvedTotal}," ++
    s!"\"smem_sites_bank_conflicts\":{k.conflictSites}," ++
    s!"\"smem_ops_b32\":{opsB32}," ++
    s!"\"smem_ops_b64\":{opsB64}," ++
    s!"\"smem_ops_b128\":{opsB128}," ++
    s!"\"local_spill_ops\":{spillOps}," ++
    s!"\"errors\":[{String.intercalate "," errJsons}]," ++
    s!"\"stats\":{statsJson}," ++
    s!"\"sites\":{sitesArr}," ++
    s!"\"parametric_sites\":{paramArr}," ++
    s!"\"global_sites\":[{String.intercalate "," gJsons}]," ++
    s!"\"warnings\":[{String.intercalate "," warnJsons}]" ++
    "}"

end TileCert.Isa
