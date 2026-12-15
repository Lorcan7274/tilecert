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
  globalSites      : Array SassGlobalSiteResult
  stats            : SassPatternStats
  conflictSites    : Nat
  unresolvedSites  : Nat
  errorSites       : Nat
  warnings         : Array String
  deriving Repr

/-! ### 3. Low-Level SASS Line & Operand Parsing -/

/-- Parse decimal or `0x`-prefixed hex integer (with optional leading `-`). -/
private def parseSassInt (raw : String) : Option Int := Id.run do
  let s := trimStr raw
  if s.isEmpty then return none
  let neg := fastByteAt s 0 == 45 -- '-'
  let body := if neg then fastSlice s 1 s.utf8ByteSize else s
  if body.isEmpty then return none
  let mut acc : Nat := 0
  if body.utf8ByteSize ≥ 2 && fastByteAt body 0 == 48 &&
     (fastByteAt body 1 == 120 || fastByteAt body 1 == 88) then
    let n := body.utf8ByteSize
    if n == 2 then return none
    for i in [2:n] do
      let b := fastByteAt body i
      if 48 ≤ b && b ≤ 57 then
        acc := acc * 16 + (b.toNat - 48)
      else if 97 ≤ b && b ≤ 102 then
        acc := acc * 16 + (b.toNat - 87)
      else if 65 ≤ b && b ≤ 70 then
        acc := acc * 16 + (b.toNat - 55)
      else
        return none
  else
    let n := body.utf8ByteSize
    for i in [0:n] do
      let b := fastByteAt body i
      if 48 ≤ b && b ≤ 57 then
        acc := acc * 10 + (b.toNat - 48)
      else
        return none
  return some (if neg then -(Int.ofNat acc) else Int.ofNat acc)

private def intToU32 (x : Int) : UInt32 :=
  if x ≥ 0 then UInt32.ofNat x.toNat
  else 0 - UInt32.ofNat (-x).toNat

/-- Parse hex PC token like `/*00a0*/` at the start of a trimmed SASS line. -/
private def parseLeadingPc (s : String) : Option (Nat × String) := Id.run do
  let n := s.utf8ByteSize
  if n < 5 then return none
  if fastByteAt s 0 != 47 || fastByteAt s 1 != 42 then return none -- "/*"
  let mut i := 2
  let mut acc : Nat := 0
  let mut digits := 0
  while i < n do
    let b := fastByteAt s i
    if b == 42 && i + 1 < n && fastByteAt s (i + 1) == 47 then -- "*/"
      if digits == 0 then return none
      return some (acc, fastTrimSlice s (i + 2) n)
    else if 48 ≤ b && b ≤ 57 then
      acc := acc * 16 + (b.toNat - 48); digits := digits + 1
    else if 97 ≤ b && b ≤ 102 then
      acc := acc * 16 + (b.toNat - 87); digits := digits + 1
    else if 65 ≤ b && b ≤ 70 then
      acc := acc * 16 + (b.toNat - 55); digits := digits + 1
    else
      return none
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
  pc       : Nat
  guard    : Option (Bool × Bool × Nat) -- optional `@P0` / `@!P0` / `@UP0`
  opcode   : String
  baseOp   : String                     -- prefix before first `.`
  operands : Array String
  deriving Repr

private def parseSassLine (line : String) : Option SassInstr := Id.run do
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
  return some { pc, guard, opcode := op, baseOp, operands }

/-! ### 4. Abstract 32-Lane Register Evaluator -/

/-- 32-lane abstract value for NVIDIA SASS vector & uniform registers. -/
private inductive SassVal where
  | unif (v : UInt32) (paramBase : Bool := false)
  | vec (vals : Array UInt32) (paramBase : Bool := false)
  | unknown
  deriving Repr

namespace SassVal

@[inline] def isParamBase : SassVal → Bool
  | .unif _ pb | .vec _ pb => pb
  | .unknown => false

def toVec32 : SassVal → Option (Array UInt32)
  | .unif v _ => some (Array.replicate 32 v)
  | .vec a _  => if a.size == 32 then some a else none
  | .unknown  => none

def mapUnary (f : UInt32 → UInt32) : SassVal → SassVal
  | .unif v pb => .unif (f v) pb
  | .vec a pb  => .vec (a.map f) pb
  | .unknown   => .unknown

def mapBinary (f : UInt32 → UInt32 → UInt32) : SassVal → SassVal → SassVal
  | .unif a pa, .unif b pb => .unif (f a b) (pa || pb)
  | .unif a pa, .vec bs pb => .vec (bs.map (fun b => f a b)) (pa || pb)
  | .vec as pa, .unif b pb => .vec (as.map (fun a => f a b)) (pa || pb)
  | .vec as pa, .vec bs pb =>
      if as.size == 32 && bs.size == 32 then
        Id.run do
          let mut out := Array.mkEmpty 32
          for i in [0:32] do out := out.push (f as[i]! bs[i]!)
          return .vec out (pa || pb)
      else .unknown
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

/-- Multiplication that annihilates unknown/param operands when multiplied by `unif 0`
    (critical for `IMAD R5, R9(ntid.x), UR4(ctaid.x=0), R0(tid.x)`). -/
def mulZeroAnnihilate (x y : SassVal) : SassVal :=
  match x, y with
  | .unif 0 _, _ => .unif 0 false
  | _, .unif 0 _ => .unif 0 false
  | _, _         => mapBinary (· * ·) x y

end SassVal

private structure SassState where
  rRegs  : Std.HashMap Nat SassVal := {}
  urRegs : Std.HashMap Nat SassVal := {}
  pMasks : Std.HashMap Nat Nat     := {}  -- P0..P6 32-lane active masks
  upVals : Std.HashMap Nat Bool    := {}  -- UP0..UP6 uniform predicates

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
  -- Constant-bank load operand `c[0x0][0x...]` (e.g. SM89 inline kernarg / ntid.x)
  if fastHasSub s0 "c[" then
    -- Treat as aligned warp-uniform parameter base (0 mod 128B)
    return .unif 0 true
  -- Register (with optional `.X4`/`.X8`/`.X16` memory-operand scale)
  if let some reg := parseSassReg s0 then
    let v := st.getReg reg
    let sc := regScaleFactor s0
    if sc != 1 then return v.mapUnary (fun x => x * sc)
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
    | none   => return (st.evalAtomOperand (fastTrimSlice s0 1 s0.utf8ByteSize)).mapUnary (fun x => 0 - x)
  return st.evalAtomOperand s0

/-- Resolve active 32-lane warp mask for an optional `@P0` / `@!P0` guard. -/
def guardMask (st : SassState) : Option (Bool × Bool × Nat) → Nat
  | none => fullWarpMask32
  | some (neg, isUnif, idx) =>
      if idx == 7 then
        if neg then 0 else fullWarpMask32
      else if isUnif then
        match st.upVals.get? idx with
        | some b => if (if neg then !b else b) then fullWarpMask32 else 0
        | none   => fullWarpMask32
      else
        match st.pMasks.get? idx with
        | some m => if neg then fullWarpMask32 ^^^ m else m
        | none   => fullWarpMask32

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
        let signed := if termNeg then tv.mapUnary (fun x => 0 - x) else tv
        acc := SassVal.mapBinary (· + ·) acc signed
      termStart := i + 1
      termNeg := (b == 45)
    i := i + 1
  return acc

/-- Classify shared-memory SASS opcodes into `(AccessKind, AccessWidth, isMatrix)`. -/
private def classifySassSmemOp (opcode baseOp : String) : Option (AccessKind × AccessWidth) :=
  if baseOp == "LDS" then
    let w :=
      if fastHasSub opcode ".128" then AccessWidth.b128
      else if fastHasSub opcode ".64" then AccessWidth.b64
      else if fastHasSub opcode ".U16" || fastHasSub opcode ".S16" then AccessWidth.b16
      else if fastHasSub opcode ".U8" || fastHasSub opcode ".S8" then AccessWidth.b8
      else AccessWidth.b32
    some (.load, w)
  else if baseOp == "STS" then
    let w :=
      if fastHasSub opcode ".128" then AccessWidth.b128
      else if fastHasSub opcode ".64" then AccessWidth.b64
      else if fastHasSub opcode ".U16" || fastHasSub opcode ".S16" then AccessWidth.b16
      else if fastHasSub opcode ".U8" || fastHasSub opcode ".S8" then AccessWidth.b8
      else AccessWidth.b32
    some (.store, w)
  else if baseOp == "LDSM" then
    let w :=
      if fastHasSub opcode ".4" then AccessWidth.ldmatrix_x4
      else if fastHasSub opcode ".2" then AccessWidth.ldmatrix_x2
      else AccessWidth.ldmatrix_x1
    some (.load, w)
  else if baseOp == "STSM" then
    let w :=
      if fastHasSub opcode ".4" then AccessWidth.ldmatrix_x4
      else if fastHasSub opcode ".2" then AccessWidth.ldmatrix_x2
      else AccessWidth.ldmatrix_x1
    some (.store, w)
  else if baseOp == "LDGSTS" then
    let w :=
      if fastHasSub opcode ".128" then AccessWidth.b128
      else if fastHasSub opcode ".64" then AccessWidth.b64
      else AccessWidth.b32
    some (.store, w)
  else if baseOp == "ATOMS" || baseOp == "REDS" then
    let w :=
      if fastHasSub opcode ".64" then AccessWidth.b64
      else AccessWidth.b32
    some (.atomic, w)
  else
    none

/-- Classify global-memory SASS opcodes (`LDG`, `STG`) into `(isStore, bytesPerLane)`. -/
private def classifySassGlobalOp (opcode baseOp : String) : Option (Bool × Nat) :=
  if baseOp == "LDG" || baseOp == "STG" then
    let isSt := baseOp == "STG"
    let bpl :=
      if fastHasSub opcode ".128" then 16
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

/-- Invalidate a destination register (plus optional high word `idx + 1` for 64-bit pair writes). -/
private def invalidateDst (st : SassState) (dst : SassReg) (wide64 : Bool := false) : SassState :=
  let st1 := st.setReg dst .unknown
  if !wide64 then st1
  else
    match dst with
    | .r idx  => st1.setReg (.r (idx + 1)) .unknown
    | .ur idx => st1.setReg (.ur (idx + 1)) .unknown
    | _       => st1

/-- Return whether `baseOp` is a non-register-writing instruction (stores, branches, barriers). -/
private def isNonRegWriteOp (base : String) : Bool :=
  base == "STS" || base == "STSM" || base == "STG" || base == "STL" ||
  base == "BRA" || base == "BAR" || base == "EXIT" || base == "RET" ||
  base == "NOP" || base == "CALL" || base == "LDGSTS" || base == "MEMBAR" ||
  base == "FENCE" || base == "BSYNC" || base == "BSSY" || base == "WARPSYNC" ||
  base == "DEPBAR" || base == "LDGDEPBAR" || base == "UTMALDG" || base == "UTMASTG" ||
  base == "UTMACCTL" || base == "UBLKCP"

/-- Step abstract SASS state over one instruction (pure register/predicate update). -/
private def stepSassState (st : SassState) (ins : SassInstr) : SassState := Id.run do
  let op := ins.opcode
  let base := ins.baseOp
  let ops := ins.operands
  -- Distinguish statically-false guard (no-op) from unknown guard (must soundly invalidate dst!).
  let guardRes : Option Nat :=
    match ins.guard with
    | none => some fullWarpMask32
    | some (neg, isUnif, idx) =>
        if idx == 7 then
          some (if neg then 0 else fullWarpMask32)
        else if isUnif then
          match st.upVals.get? idx with
          | some b => some (if (if neg then !b else b) then fullWarpMask32 else 0)
          | none   => none
        else
          match st.pMasks.get? idx with
          | some m => some (if neg then fullWarpMask32 ^^^ m else m)
          | none   => none
  let gMask : Nat ← match guardRes with
    | some 0 => return st
    | some m => pure m
    | none =>
        -- Unknown predicate: soundly invalidate any destination register/predicate so stale values never leak.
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
  -- Special register reads: S2R / S2UR / CS2R
  if base == "CS2R" then
    if ops.size ≥ 2 then
      if let some dst := parseSassReg ops[0]! then
        let sr := trimStr ops[1]!
        if sr == "SRZ" then
          let s1 := setDst st dst (.unif 0 false)
          match dst with
          | .r idx  => return setDst s1 (.r (idx + 1)) (.unif 0 false)
          | .ur idx => return setDst s1 (.ur (idx + 1)) (.unif 0 false)
          | _       => return s1
        return invalidateDst st dst true
    return st
  if base == "S2R" || base == "S2UR" then
    if ops.size ≥ 2 then
      if let some dst := parseSassReg ops[0]! then
        let sr := trimStr ops[1]!
        let val : SassVal :=
          if sr == "SR_TID.X" || sr == "SR_LANEID" then
            .vec (Array.ofFn fun (i : Fin 32) => UInt32.ofNat i.val) false
          else if sr == "SR_TID.Y" || sr == "SR_TID.Z" || sr == "SR_WARPID" ||
                  fastHasSub sr "SR_CTAID" || sr == "SR_CgaCtaId" ||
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
  -- Constant-bank loads: LDC / LDCU / ULDC (handle 64-bit pair writes for `.64`)
  if base == "LDC" || base == "LDCU" || base == "ULDC" then
    if ops.size ≥ 2 then
      if let some dst := parseSassReg ops[0]! then
        let s1 := setDst st dst (.unif 0 true)
        if fastHasSub op ".64" then
          match dst with
          | .r idx  => return setDst s1 (.r (idx + 1)) (.unif 0 true)
          | .ur idx => return setDst s1 (.ur (idx + 1)) (.unif 0 true)
          | _       => return s1
        return s1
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
  -- IMAD / UIMAD (covers IMAD, IMAD.MOV.U32, IMAD.SHL.U32, IMAD.IADD, IMAD.WIDE)
  if base == "IMAD" || base == "UIMAD" then
    if ops.size ≥ 4 then
      if let some dst := parseSassReg ops[0]! then
        if fastHasSub op ".HI" then
          return setDst st dst .unknown
        let a := st.evalOperand ops[1]!
        let b := st.evalOperand ops[2]!
        let c := st.evalOperand ops[3]!
        let prod := SassVal.mulZeroAnnihilate a b
        let res := SassVal.mapBinary (· + ·) prod c
        let s1 := setDst st dst res
        if fastHasSub op ".WIDE" then
          match dst with
          | .r idx  => return s1.setReg (.r (idx + 1)) .unknown
          | .ur idx => return s1.setReg (.ur (idx + 1)) .unknown
          | _       => return s1
        return s1
    return st
  -- IADD / UIADD / VIADD / UVIADD (2-input integer add, including Blackwell VIADD)
  if base == "IADD" || base == "UIADD" || base == "VIADD" || base == "UVIADD" then
    if ops.size ≥ 3 then
      if let some dst := parseSassReg ops[0]! then
        let a := st.evalOperand ops[1]!
        let b := st.evalOperand ops[2]!
        return setDst st dst (SassVal.mapBinary (· + ·) a b)
    return st
  -- IADD3 / UIADD3 (3-input; carry-in `.X` is conservative `.unknown`; skip 0..2 carry-out preds)
  if base == "IADD3" || base == "UIADD3" then
    if ops.size ≥ 4 then
      if let some dst := parseSassReg ops[0]! then
        if fastHasSub op ".X" then
          return setDst st dst .unknown
        let mut off := 0
        while 1 + off < ops.size && (parsePredToken ops[1 + off]!).isSome do
          off := off + 1
        if ops.size ≥ 4 + off then
          let a := st.evalOperand ops[1 + off]!
          let b := st.evalOperand ops[2 + off]!
          let c := st.evalOperand ops[3 + off]!
          return setDst st dst (SassVal.mapTernary (fun x y z => x + y + z) a b c)
    return st
  -- LEA / ULEA:
  --   non-HI: `LEA Rd, [P0,] Ra, Rb, immShift` => `(Ra <<< immShift) + Rb`
  --   .HI 5-op: `LEA.HI Rd, [P0,] Ra, Rb, Rc, immShift` => `(Ra >>> (32 - immShift)) + (Rc <<< immShift) + Rb`
  --   .HI 4-op: `LEA.HI[.SX32] Rd, [P0,] Ra, Rb, immShift` => `(asr/lsr Ra (32 - immShift)) + Rb` (e.g. CUB `idx + (idx >> 5)`)
  if base == "LEA" || base == "ULEA" then
    if ops.size ≥ 4 then
      if let some dst := parseSassReg ops[0]! then
        let mut off := 0
        while 1 + off < ops.size && (parsePredToken ops[1 + off]!).isSome do
          off := off + 1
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
              let shifted := a.mapUnary (fun x => x <<< shU)
              return setDst st dst (SassVal.mapBinary (· + ·) shifted b)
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
        let mut off := 0
        while 1 + off < ops.size && (parsePredToken ops[1 + off]!).isSome do
          off := off + 1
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
  -- LOP3 / ULOP3: `LOP3.LUT Rd, Ra, Rb, Rc, immLut, !PT`
  if base == "LOP3" || base == "ULOP3" then
    if ops.size ≥ 5 then
      if let some dst := parseSassReg ops[0]! then
        let a := st.evalOperand ops[1]!
        let b := st.evalOperand ops[2]!
        let c := st.evalOperand ops[3]!
        match parseSassInt ops[4]! with
        | some lutInt =>
            let lut := UInt8.ofNat (lutInt.toNat % 256)
            return setDst st dst (SassVal.mapTernary (fun x y z => evalLop3U32 x y z lut) a b c)
        | none =>
            return setDst st dst .unknown
    return st
  -- SHF / USHF: funnel shift `SHF.L.U32 Rd, Ra, sh, Rb` / `SHF.R.U32.HI Rd, Ra, sh, Rb`
  if base == "SHF" || base == "USHF" then
    if ops.size ≥ 4 then
      if let some dst := parseSassReg ops[0]! then
        let lo := st.evalOperand ops[1]!
        let shv := st.evalOperand ops[2]!
        let hi := st.evalOperand ops[3]!
        if fastHasSub op ".L." then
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
  -- ISETP / UISETP: track warp-active predicate masks on lane-dependent comparisons
  if base == "ISETP" || base == "UISETP" then
    if ops.size ≥ 4 then
      let va := st.evalOperand ops[2]!
      let vb := st.evalOperand ops[3]!
      if let some (neg, isUnif, idx) := parsePredToken ops[0]! then
        if idx < 7 then
          if let some m := evalIsetpMask op va vb then
            let eff := if neg then fullWarpMask32 ^^^ m else m
            if isUnif then
              return { st with upVals := st.upVals.insert idx (eff != 0) }
            else
              return { st with pMasks := st.pMasks.insert idx eff }
          else
            if isUnif then
              return { st with upVals := st.upVals.erase idx }
            else
              return { st with pMasks := st.pMasks.erase idx }
    return st
  -- Any other instruction writing a vector/uniform destination register invalidates it
  if !isNonRegWriteOp base then
    if ops.size ≥ 1 then
      if let some dst := parseSassReg ops[0]! then
        let is64 := fastHasSub op ".64" || fastHasSub op ".128"
        return invalidateDst st dst is64
  return st

/-! ### 5. Function Splitter & Loop Detector -/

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
    else if curName.isSome then
      curBody := curBody.push ln
    else if (parseLeadingPc t).isSome then
      -- Bare nvdisasm snippet without `Function :` header
      curName := some "sass_kernel"
      curBody := #[ln]
  if let some nm := curName then
    if !curBody.isEmpty then out := out.push (curArch, nm, curBody)
  return out

/-- Detect backward `BRA` loop intervals `(targetPc, branchPc)` in a SASS instruction list. -/
private def detectSassLoops (instrs : Array SassInstr) : Array (Nat × Nat) := Id.run do
  let mut loops : Array (Nat × Nat) := #[]
  for ins in instrs do
    if ins.baseOp == "BRA" && ins.operands.size ≥ 1 then
      let targetTok := ins.operands[ins.operands.size - 1]!
      if let some tgt := parseSassInt targetTok then
        if tgt ≥ 0 && tgt.toNat ≤ ins.pc then
          loops := loops.push (tgt.toNat, ins.pc)
  return loops

private def pcInLoop (loops : Array (Nat × Nat)) (pc : Nat) : Bool :=
  loops.any fun (lo, hi) => lo ≤ pc && pc ≤ hi

/-! ### 6. Main SASS Kernel & File Auditor -/

/-- Audit one parsed SASS function and produce bank-conflict, coalescing, and anti-pattern findings. -/
def auditSassFunction (arch name : String) (lines : Array String) (checkGlobal : Bool := false) :
    SassKernelResult := Id.run do
  let mut instrs : Array SassInstr := #[]
  for ln in lines do
    if let some ins := parseSassLine ln then
      instrs := instrs.push ins
  let loops := detectSassLoops instrs
  let mut st : SassState := {}
  let mut sites : Array SassSiteResult := #[]
  let mut globalSites : Array SassGlobalSiteResult := #[]
  let mut stats : SassPatternStats := {}
  let mut conflictSites : Nat := 0
  let mut unresolvedSites : Nat := 0
  let mut errorSites : Nat := 0
  let mut warnings : Array String := #[]
  -- Track previous LDS/STS `(pc, sampleAddrs)` to flag `ptxas` split-load patterns
  let mut prevLds32 : Option (Nat × Array Nat) := none
  -- Track whether conditional branch / warp-leader election has occurred (guards uniform `STS [UR*]`)
  let mut seenCondBranch : Bool := false

  for ins in instrs do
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
      seenCondBranch := true

    -- Update `sass-king` pattern counters
    if b == "LDS" then
      if fastHasSub op ".128" then stats := { stats with lds128 := stats.lds128 + 1 }
      else if fastHasSub op ".64" then stats := { stats with lds64 := stats.lds64 + 1 }
      else if fastHasSub op ".U16" || fastHasSub op ".S16" then stats := { stats with lds16 := stats.lds16 + 1 }
      else if fastHasSub op ".U8" || fastHasSub op ".S8" then stats := { stats with lds8 := stats.lds8 + 1 }
      else stats := { stats with lds32 := stats.lds32 + 1 }
    else if b == "STS" then
      if fastHasSub op ".128" then stats := { stats with sts128 := stats.sts128 + 1 }
      else if fastHasSub op ".64" then stats := { stats with sts64 := stats.sts64 + 1 }
      else if fastHasSub op ".U16" || fastHasSub op ".S16" then stats := { stats with sts16 := stats.sts16 + 1 }
      else if fastHasSub op ".U8" || fastHasSub op ".S8" then stats := { stats with sts8 := stats.sts8 + 1 }
      else stats := { stats with sts32 := stats.sts32 + 1 }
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
      -- Locate the `[...]` address operand
      let addrOp? := ins.operands.find? (fun tok => fastHasSub tok "[")
      -- Hardware-accurate pointer-lane mask for `LDSM`/`STSM`: x1 uses lanes 0..7, x2 uses lanes 0..15.
      let rawMask := st.guardMask ins.guard
      let mask :=
        match width with
        | .ldmatrix_x1 => rawMask &&& 0xff
        | .ldmatrix_x2 => rawMask &&& 0xffff
        | _ => rawMask
      let actLanes := popcount32 mask
      match addrOp? with
      | some addrTok =>
          let aval := evalMemAddr st addrTok
          match aval.toVec32 with
          | some addrsU32 =>
              let addrsNat := addrsU32.map UInt32.toNat
              let (bcf, mw, ex) := fastMaskedBankStatsArr kind width mask addrsNat
              let alignBytes := width.bytesPerAccess
              let mut mis := false
              for i in [0:32] do
                if mask.testBit i && alignBytes > 1 && addrsNat[i]! % alignBytes != 0 then
                  mis := true
              let isUnifAddr :=
                match aval with
                | .unif _ _ => true
                | _ => false
              let wr :=
                if kind == .store then
                  if isUnifAddr && (seenCondBranch || ins.guard.isSome) then false
                  else !fastCheckMaskedWarpByteWriteRaceFreeArr width mask addrsNat
                else false
              if !bcf then conflictSites := conflictSites + 1
              if mis || wr then errorSites := errorSites + 1
              -- Detect split `LDS.32` pairs (e.g. `FBGEMM#6979` broken `LDS.64` alignment)
              if b == "LDS" && width == .b32 then
                match prevLds32 with
                | some (prevPc, prevAddrs) =>
                    let mut allAdj4 := true
                    for i in [0:32] do
                      if addrsNat[i]! != prevAddrs[i]! + 4 then allAdj4 := false
                    if allAdj4 && ins.pc ≤ prevPc + 0x40 then
                      warnings := warnings.push s!"pc=0x{Nat.toDigits 16 prevPc |> String.ofList}/0x{Nat.toDigits 16 ins.pc |> String.ofList}: consecutive 32-bit `LDS` at +4B offset (possible `ptxas` `LDS.64` de-vectorization)"
                | none => pure ()
                prevLds32 := some (ins.pc, addrsNat)
              else
                prevLds32 := none
              sites := sites.push {
                pc := ins.pc, opcode := op, kind, accessWidth := width,
                activeMask := mask, activeLanes := actLanes, inLoop,
                sampleAddrs := addrsNat, bankConflictFree := bcf,
                maxWay := mw, excessWavefronts := ex,
                misaligned := mis, writeRace := wr,
                hasParamBase := aval.isParamBase, resolved := true
              }
          | none =>
              unresolvedSites := unresolvedSites + 1
              sites := sites.push {
                pc := ins.pc, opcode := op, kind, accessWidth := width,
                activeMask := mask, activeLanes := actLanes, inLoop,
                sampleAddrs := #[], bankConflictFree := true,
                maxWay := 1, excessWavefronts := 0,
                misaligned := false, writeRace := false,
                hasParamBase := false, resolved := false
              }
      | none =>
          unresolvedSites := unresolvedSites + 1

    -- Optional global-memory 32B sector coalescing audit
    if checkGlobal then
      if let some (isSt, bpl) := classifySassGlobalOp op b then
        let addrOp? := ins.operands.find? (fun tok => fastHasSub tok "[")
        match addrOp? with
        | some addrTok =>
            let aval := evalMemAddr st addrTok
            match aval.toVec32 with
            | some addrsU32 =>
                let addrsNat := addrsU32.map UInt32.toNat
                let fn : Fin 32 → Nat := fun l => addrsNat[l.val]!
                let secs := (touchedSectors bpl fn).length
                let opt := optimalSectorCount bpl
                globalSites := globalSites.push {
                  pc := ins.pc, opcode := op, isStore := isSt,
                  bytesPerLane := bpl, inLoop,
                  distinctSectors := secs, optimalSectors := opt,
                  coalesced := secs ≤ opt, resolved := true
                }
            | none =>
                globalSites := globalSites.push {
                  pc := ins.pc, opcode := op, isStore := isSt,
                  bytesPerLane := bpl, inLoop,
                  distinctSectors := 0, optimalSectors := optimalSectorCount bpl,
                  coalesced := true, resolved := false
                }
        | none => pure ()

    -- Advance register / predicate state
    st := stepSassState st ins

  if stats.hotSpills > 0 then
    warnings := warnings.push s!"PATTERN-09: {stats.hotSpills} local-memory register spill op(s) (`LDL`/`STL`) inside detected loop(s)"
  else if stats.ldlSpills + stats.stlSpills > 0 then
    warnings := warnings.push s!"PATTERN-09: {stats.ldlSpills} `LDL` + {stats.stlSpills} `STL` local-memory register spill op(s)"

  return {
    name, arch, totalInstrs := instrs.size,
    sites, globalSites, stats,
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
    s!"\"write_race\":{s.writeRace}" ++
    "}"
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
    s!"\"coalesced\":{g.coalesced}" ++
    "}"
  let warnJsons := k.warnings.toList.map (fun w => s!"\"{jsonEscape w}\"")
  let st := k.stats
  let opsB32 := st.lds32 + st.sts32
  let opsB64 := st.lds64 + st.sts64
  let opsB128 := st.lds128 + st.sts128 + st.ldsm + st.stsm + st.ldgsts
  let spillOps := st.ldlSpills + st.stlSpills
  let resolvedCnt := k.sites.size - k.unresolvedSites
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
  return "{" ++
    s!"\"name\":\"{jsonEscape k.name}\"," ++
    s!"\"arch\":\"{jsonEscape k.arch}\"," ++
    s!"\"total_instrs\":{k.totalInstrs}," ++
    s!"\"conflict_sites\":{k.conflictSites}," ++
    s!"\"unresolved_sites\":{k.unresolvedSites}," ++
    s!"\"error_sites\":{k.errorSites}," ++
    s!"\"smem_sites_total\":{k.sites.size}," ++
    s!"\"smem_sites_sliced\":{k.sites.size}," ++
    s!"\"resolved_sites\":{resolvedCnt}," ++
    s!"\"smem_sites_bank_conflicts\":{k.conflictSites}," ++
    s!"\"smem_ops_b32\":{opsB32}," ++
    s!"\"smem_ops_b64\":{opsB64}," ++
    s!"\"smem_ops_b128\":{opsB128}," ++
    s!"\"local_spill_ops\":{spillOps}," ++
    s!"\"errors\":[{String.intercalate "," errJsons}]," ++
    s!"\"stats\":{statsJson}," ++
    s!"\"sites\":{sitesArr}," ++
    s!"\"smem_site_reports\":{sitesArr}," ++
    s!"\"global_sites\":[{String.intercalate "," gJsons}]," ++
    s!"\"warnings\":[{String.intercalate "," warnJsons}]" ++
    "}"

end TileCert.Isa
