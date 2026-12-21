/-
  TileCert/Isa/Sass/Eval.lean — Abstract 32-lane NVIDIA SASS register evaluator.
-/
import Std.Data.HashMap
import TileCert.Isa.Sass.Types

namespace TileCert.Isa

open TileCert.Hardware

/-! ### 4. Abstract 32-Lane Register Evaluator -/

/-- 32-lane abstract value for NVIDIA SASS vector & uniform registers.
    `affine paramName base coeff` tracks exact linear dependence `base[l] + coeff[l] * P`
    on a constant-bank runtime parameter `c[0x0][off]`. -/
inductive SassVal where
  | unif (v : UInt32) (paramBase : Bool := false)
  | vec (vals : Array UInt32) (paramBase : Bool := false) (defMask : Nat := fullWarpMask32)
  | affine (paramName : String) (base : Array UInt32) (coeff : Array UInt32) (paramBase : Bool := true)
  | unknown
  deriving Repr, BEq

namespace SassVal

@[inline] def isParamBase : SassVal → Bool
  | .unif _ pb | .vec _ pb _ | .affine _ _ _ pb => pb
  | .unknown => false

@[inline] def defMaskOf : SassVal → Nat
  | .unif _ _ | .affine _ _ _ _ => fullWarpMask32
  | .vec _ _ dm => dm
  | .unknown => 0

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

def zip32 (f : UInt32 → UInt32 → UInt32) (a b : Array UInt32) : Array UInt32 := Id.run do
  let mut out := Array.mkEmpty 32
  for i in [0:32] do out := out.push (f a[i]! b[i]!)
  return out

def toVec32 : SassVal → Option (Array UInt32)
  | .unif v _ => some (Array.replicate 32 v)
  | .vec a _ dm => if a.size == 32 && dm == fullWarpMask32 then some a else none
  | .affine _ _ _ _ | .unknown => none

def toVec32Partial : SassVal → Option (Array UInt32 × Nat)
  | .unif v _ => some (Array.replicate 32 v, fullWarpMask32)
  | .vec a _ dm => if a.size == 32 && dm != 0 then some (a, dm) else none
  | .affine _ _ _ _ | .unknown => none

def mapUnary (f : UInt32 → UInt32) : SassVal → SassVal
  | .unif v pb => .unif (f v) pb
  | .vec a pb dm => .vec (a.map f) pb dm
  | .affine _ _ _ _ | .unknown => .unknown

def mapBinary (f : UInt32 → UInt32 → UInt32) : SassVal → SassVal → SassVal
  | .unif a pa, .unif b pb => .unif (f a b) (pa || pb)
  | .unif a pa, .vec bs pb dm => .vec (bs.map (fun b => f a b)) (pa || pb) dm
  | .vec as pa dm, .unif b pb => .vec (as.map (fun a => f a b)) (pa || pb) dm
  | .vec as pa dm1, .vec bs pb dm2 =>
      let dm := dm1 &&& dm2
      if as.size == 32 && bs.size == 32 && dm != 0 then .vec (zip32 f as bs) (pa || pb) dm else .unknown
  | _, _ => .unknown

def mapTernary (f : UInt32 → UInt32 → UInt32 → UInt32) (x y z : SassVal) : SassVal :=
  match x, y, z with
  | .unif a pa, .unif b pb, .unif c pc => .unif (f a b c) (pa || pb || pc)
  | _, _, _ =>
      match x.toVec32Partial, y.toVec32Partial, z.toVec32Partial with
      | some (ax, dmx), some (ay, dmy), some (az, dmz) =>
          let dm := dmx &&& dmy &&& dmz
          if dm == 0 then .unknown
          else Id.run do
            let mut out := Array.mkEmpty 32
            for i in [0:32] do out := out.push (f ax[i]! ay[i]! az[i]!)
            return .vec out (x.isParamBase || y.isParamBase || z.isParamBase) dm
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

structure SassState where
  rRegs          : Std.HashMap Nat SassVal       := {}
  urRegs         : Std.HashMap Nat SassVal       := {}
  urKb           : Std.HashMap Nat KnownBits32   := {}  -- 32-bit known bits for `UR0..UR63`
  bflySym        : Std.HashMap Nat Nat           := {}  -- 5-bit lane-XOR symmetry mask (`0..0x1f`) for `R0..R255`
  bflyPartner    : Std.HashMap Nat (Nat × Nat)   := {}  -- `Rdst -> (Rsrc, dist)` from `SHFL.BFLY`
  pMasks         : Std.HashMap Nat KnownBits32   := {}  -- P0..P6 3-valued 32-lane predicate masks
  upVals         : Std.HashMap Nat Bool          := {}  -- UP0..UP6 uniform predicates
  localMem       : Std.HashMap Nat SassVal       := {}  -- stack slots `[R1+off]` from `STL`/`LDL`
  activeWarpMask : Nat                           := fullWarpMask32
  seenCondBranch : Bool                          := false
  sttmPending    : Bool                          := false  -- `STTM` issued without intervening TMEM fence/sync

instance : Inhabited SassState := ⟨{}⟩

namespace SassState

def getReg (st : SassState) : SassReg → SassVal
  | .rz     => .unif 0 false
  | .urz    => .unif 0 false
  | .r idx  => st.rRegs.getD idx .unknown
  | .ur idx => st.urRegs.getD idx .unknown

def getUrKb (st : SassState) (idx : Nat) : KnownBits32 :=
  match st.urRegs.get? idx with
  | some (.unif v false) => KnownBits32.const v
  | _ => st.urKb.getD idx KnownBits32.top

def setUrKb (st : SassState) (idx : Nat) (kb : KnownBits32) : SassState :=
  if kb.mask == 0 then { st with urKb := st.urKb.erase idx }
  else { st with urKb := st.urKb.insert idx kb }

def evalUrKbAtom (st : SassState) (s0 : String) : KnownBits32 :=
  match parseSassReg s0 with
  | some .rz | some .urz => KnownBits32.const 0
  | some (.ur idx) => st.getUrKb idx
  | some (.r idx) =>
      match st.rRegs.get? idx with
      | some (.unif v false) => KnownBits32.const v
      | _ => KnownBits32.top
  | none =>
      match parseSassInt s0 with
      | some k => KnownBits32.const (intToU32 k)
      | none   => KnownBits32.top

def evalUrKbOperand (st : SassState) (raw : String) : KnownBits32 :=
  let s0 := trimStr raw
  if s0.isEmpty then KnownBits32.top
  else if fastByteAt s0 0 == 126 then
    let inner := st.evalUrKbAtom (fastTrimSlice s0 1 s0.utf8ByteSize)
    ⟨inner.mask, (~~~inner.val) &&& inner.mask⟩
  else st.evalUrKbAtom s0

/-- Project a `SassVal` to a warp-uniform scalar for hardware uniform registers (`UR0..UR63`),
    reading the lowest active defined lane in `mask` (matching NVIDIA `R2UR` hardware semantics). -/
def projectUniformVal (v : SassVal) (mask : Nat) : SassVal := Id.run do
  match v with
  | .unif _ _ | .unknown => return v
  | .vec a pb dm =>
      if a.size != 32 then return .unknown
      let eff := mask &&& dm
      for i in [0:32] do
        if eff.testBit i then
          return .unif a[i]! pb
      return .unknown
  | .affine pn baseA coeffA pb =>
      if baseA.size != 32 || coeffA.size != 32 then return .unknown
      for i in [0:32] do
        if mask.testBit i then
          return .affine pn (Array.replicate 32 baseA[i]!) (Array.replicate 32 coeffA[i]!) pb
      return .unknown

def setReg (st : SassState) (reg : SassReg) (v : SassVal) : SassState :=
  match reg with
  | .rz | .urz => st
  | .r idx     => { st with rRegs := st.rRegs.insert idx v }
  | .ur idx    =>
      -- Hardware `UR0..UR63` are physically scalar across all 32 lanes; never store a lane-varying `.vec`.
      let uv := projectUniformVal v st.activeWarpMask
      let kb := match uv with | .unif c false => KnownBits32.const c | _ => KnownBits32.top
      let st1 := { st with urRegs := st.urRegs.insert idx uv }
      st1.setUrKb idx kb

/-- Write a register with exact per-lane SASS predication semantics:
    on active lanes (`mask.testBit i`) store `v[i]`; on inactive lanes preserve `old[i]`.
    Per-lane definedness is tracked in `defMask` so inactive lanes of a previously-`.unknown`
    register are never read as fabricated `0` addresses. -/
def setRegMasked (st : SassState) (reg : SassReg) (mask : Nat) (v : SassVal) : SassState :=
  if mask == 0 then st
  else if mask == fullWarpMask32 then st.setReg reg v
  else
    match reg with
    | .rz | .urz => st
    | .ur idx =>
        -- Uniform register write under non-zero mask projects from lowest active lane in `mask`.
        let uv := projectUniformVal v (st.activeWarpMask &&& mask)
        let kb := match uv with | .unif c false => KnownBits32.const c | _ => KnownBits32.top
        let st1 := { st with urRegs := st.urRegs.insert idx uv }
        st1.setUrKb idx kb
    | .r idx =>
        let oldReg := st.getReg reg
        let (oldv, oldDm) : (Array UInt32 × Nat) :=
          match oldReg.toVec32Partial with
          | some p => p
          | none => (Array.replicate 32 0, 0)
        match v.toVec32Partial with
        | some (nv, newDm) =>
            let outDm := (oldDm &&& (fullWarpMask32 ^^^ mask)) ||| (newDm &&& mask)
            if outDm == 0 then { st with rRegs := st.rRegs.insert idx .unknown }
            else
              let merged := Id.run do
                let mut out := Array.mkEmpty 32
                for i in [0:32] do
                  out := out.push (if mask.testBit i then nv[i]! else oldv[i]!)
                return out
              { st with rRegs := st.rRegs.insert idx (.vec merged (v.isParamBase || oldReg.isParamBase) outDm) }
        | none =>
            let outDm := oldDm &&& (fullWarpMask32 ^^^ mask)
            if outDm == 0 then { st with rRegs := st.rRegs.insert idx .unknown }
            else { st with rRegs := st.rRegs.insert idx (.vec oldv oldReg.isParamBase outDm) }

/-- Extract optional `.X4` / `.X8` / `.X16` addressing scale factor from a SASS register token. -/
def regScaleFactor (tok : String) : UInt32 :=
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

/-- Resolve 3-valued 32-lane `KnownBits32` mask for an optional `@P0` / `@!P0` / `@UP0` predicate. -/
def evalPredKb (st : SassState) : Option (Bool × Bool × Nat) → KnownBits32
  | none => KnownBits32.const 0xffffffff
  | some (neg, _, 7) => KnownBits32.const (if neg then 0 else 0xffffffff)
  | some (neg, true, idx) =>
      match st.upVals.get? idx with
      | some b => KnownBits32.const (if (if neg then !b else b) then 0xffffffff else 0)
      | none   => KnownBits32.top
  | some (neg, false, idx) =>
      let kb := st.pMasks.getD idx KnownBits32.top
      if neg then kb32Not kb else kb

/-- Resolve exact active 32-lane warp mask for an optional `@P0` / `@!P0` guard (`none` if any lane is unknown). -/
def evalGuardMask (st : SassState) (g : Option (Bool × Bool × Nat)) : Option Nat :=
  let kb := st.evalPredKb g
  if kb.mask == 0xffffffff then some kb.val.toNat else none

/-- Sound upper-bound 32-lane warp mask of lanes that MAY satisfy guard `g`
    (excludes all provably-false lanes even when other lanes are unknown). -/
def guardMask (st : SassState) (g : Option (Bool × Bool × Nat)) : Nat :=
  (kb32MayBeTrue (st.evalPredKb g)).toNat

/-- Write a 3-valued predicate destination (`P0..P6` / `UP0..UP6`, ignoring `PT`/`UPT`) with per-lane
    masking under `gMask`. -/
def setPredKbMasked (st : SassState) (pTok : String) (gMask : Nat) (kb : KnownBits32) : SassState :=
  if gMask == 0 then st
  else match parsePredToken pTok with
    | some (neg, isUnif, idx) =>
        if idx ≥ 7 then st
        else
          let eff := if neg then kb32Not kb else kb
          if isUnif then
            if eff.mask == 0xffffffff then { st with upVals := st.upVals.insert idx (eff.val != 0) }
            else { st with upVals := st.upVals.erase idx }
          else if gMask == fullWarpMask32 then
            if eff.mask == 0 then { st with pMasks := st.pMasks.erase idx }
            else { st with pMasks := st.pMasks.insert idx eff }
          else
            let oldKb := st.pMasks.getD idx KnownBits32.top
            let gm := UInt32.ofNat gMask
            let newMask := (eff.mask &&& gm) ||| (oldKb.mask &&& ~~~gm)
            let newVal := ((eff.val &&& eff.mask) &&& gm) ||| ((oldKb.val &&& oldKb.mask) &&& ~~~gm)
            if newMask == 0 then { st with pMasks := st.pMasks.erase idx }
            else { st with pMasks := st.pMasks.insert idx ⟨newMask, newVal⟩ }
    | none => st

/-- Write a predicate destination (`P0..P6` / `UP0..UP6`, ignoring `PT`/`UPT`) with per-lane
    masking under `gMask`. Passing `m? = none` soundly erases the predicate. -/
def setPredMasked (st : SassState) (pTok : String) (gMask : Nat) (m? : Option Nat) : SassState :=
  st.setPredKbMasked pTok gMask
    (match m? with | some m => KnownBits32.const (UInt32.ofNat m) | none => KnownBits32.top)

end SassState

/-- Extract signed additive terms from the last `[...]` memory expression in `raw`
    (handles `[R0+0x8]`, `[R7+UR5+0x10]`, `desc[UR6][R2.64+0x80]`, `tmem[UR4+0x40]`). -/
def parseSassMemTerms? (raw : String) : Option (Array (Bool × String)) := Id.run do
  let s := trimStr raw
  let n := s.utf8ByteSize
  let mut lb : Option Nat := none
  let mut rb : Option Nat := none
  for i in [0:n] do
    let b := fastByteAt s i
    if b == 91 then lb := some i
    else if b == 93 then rb := some i
  let (some l, some r) := (lb, rb) | return none
  if r ≤ l + 1 then return none
  let inner := fastTrimSlice s (l + 1) r
  let m := inner.utf8ByteSize
  let mut terms : Array (Bool × String) := #[]
  let mut termStart := 0
  let mut termNeg := false
  let mut i := 0
  while i ≤ m do
    let isEnd := i == m
    let b := if isEnd then 0 else fastByteAt inner i
    if isEnd || (i > termStart && (b == 43 || b == 45)) then -- '+' or '-'
      let tok := fastTrimSlice inner termStart i
      if !tok.isEmpty then terms := terms.push (termNeg, tok)
      termStart := i + 1
      termNeg := (b == 45)
    i := i + 1
  return some terms

/-- Parse a SASS memory address expression `[R0]`, `[R0+0x8]`, `[R7+UR5]`, `[R7+UR5+0x10]`,
    `desc[UR6][R2.64+0x80]`, `[R2.64]`, etc. -/
def evalMemAddr (st : SassState) (raw : String) : SassVal := Id.run do
  let some terms := parseSassMemTerms? raw | return .unknown
  let mut acc : SassVal := .unif 0 false
  for (isNeg, tok) in terms do
    let tv := st.evalOperand tok
    acc := SassVal.add acc (if isNeg then tv.neg else tv)
  return acc

/-- Decode width suffix of `LDS`/`STS` into `AccessWidth`. -/
def sassLdsStsWidth (opcode : String) : AccessWidth :=
  if fastHasSub opcode ".128" then .b128
  else if fastHasSub opcode ".64" then .b64
  else if fastHasSub opcode ".U16" || fastHasSub opcode ".S16" then .b16
  else if fastHasSub opcode ".U8" || fastHasSub opcode ".S8" then .b8
  else .b32

/-- Classify shared-memory SASS opcodes into `(AccessKind, AccessWidth)`. -/
def classifySassSmemOp (opcode baseOp : String) : Option (AccessKind × AccessWidth) :=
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
def classifySassGlobalOp (opcode baseOp : String) : Option (Bool × Nat) :=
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

/-- Evaluate `ISETP.<cmp>` on two `SassVal`s into a 32-bit lane mask if concrete (non-param). -/
def evalIsetpMask (opcode : String) (va vb : SassVal) : Option Nat := do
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
def asrU32 (x : UInt32) (shift : Nat) : UInt32 :=
  let s := shift % 32
  if s == 0 then x
  else
    let lo := x >>> UInt32.ofNat s
    if (x &&& (0x80000000 : UInt32)) != 0 then
      lo ||| ((0xffffffff : UInt32) <<< UInt32.ofNat (32 - s))
    else
      lo

/-- Exact NVIDIA SASS `PRMT` default byte-permute (`PRMT Rd, Ra, sel, Rb`). -/
def evalPrmtU32 (a b sel : UInt32) : UInt32 := Id.run do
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
def evalSgxtU32 (x width : UInt32) (isUnsigned : Bool) : UInt32 :=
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
@[inline] def popcU32 (x : UInt32) : UInt32 := UInt32.ofNat (popcount32 x.toNat)

/-- Exact 32-bit bit reversal (`BREV` / `UBREV`). -/
def brevU32 (x : UInt32) : UInt32 := Id.run do
  let mut r : UInt32 := 0
  for i in [0:32] do
    if ((x >>> UInt32.ofNat i) &&& 1) != 0 then
      r := r ||| ((1 : UInt32) <<< UInt32.ofNat (31 - i))
  return r

/-- Sound 32-bit bitmask (`BMSK` / `UBMSK`) for non-wrapping in-range `(pos, width)`. -/
def evalBmskU32? (pos width : UInt32) : Option UInt32 :=
  let p := pos.toNat
  let w := width.toNat
  if w == 0 then some 0
  else if p < 32 && w < 32 && p + w ≤ 32 then
    some (UInt32.ofNat (((1 <<< w) - 1) <<< p))
  else none

/-- Exact NVIDIA SASS `FLO[.U32][.SH]` / `UFLO` find-leading-one bit position. -/
def evalFloU32 (x : UInt32) (isUnsigned isShift : Bool) : UInt32 := Id.run do
  let n := x.toNat
  let target : Bool := if isUnsigned then true else !(n.testBit 31)
  let top := if isUnsigned then 31 else 30
  let mut i : Nat := top + 1
  while i > 0 do
    i := i - 1
    if n.testBit i == target then
      return UInt32.ofNat (if isShift then 31 - i else i)
  return 0xffffffff

/-- Parse a constant stack-pointer-relative local-memory slot (`[R1+off]`, `[R75+off]`, `[off]`)
    for `STL`/`LDL` forwarding, supporting `LDC R1, c[0x0][0x37c]` and `local_window_base` rebasing. -/
def evalLocalSlot? (st : SassState) (raw : String) : Option Nat :=
  let stWithSp :=
    match st.rRegs.get? 1 with
    | some .unknown | none => { st with rRegs := st.rRegs.insert 1 (.unif 0 false) }
    | some _ => st
  match evalMemAddr stWithSp raw with
  | .unif off _ => some off.toNat
  | .vec a _ dm => if dm == fullWarpMask32 then (SassVal.uniformElem? a).map UInt32.toNat else none
  | .affine _ base coeff _ =>
      if SassVal.uniformElem? coeff == some 1 then
        (SassVal.uniformElem? base).map UInt32.toNat
      else none
  | .unknown => none

/-- Exact NVIDIA SASS `BFE` / `BFE.U32` bitfield extract (`pos = desc[7:0], len = desc[15:8]`). -/
def evalBfeU32 (x desc : UInt32) (isUnsigned : Bool) : UInt32 :=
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
def nextReg? : SassReg → Option SassReg
  | .r idx  => some (.r (idx + 1))
  | .ur idx => some (.ur (idx + 1))
  | _       => none

/-- Invalidate a destination register (plus optional high word `idx + 1` for 64-bit pair writes). -/
def invalidateDst (st : SassState) (dst : SassReg) (wide64 : Bool := false) : SassState :=
  let st1 := st.setReg dst .unknown
  if !wide64 then st1
  else match nextReg? dst with
    | some hi => st1.setReg hi .unknown
    | none    => st1

/-- Count leading predicate operands (e.g. carry-out predicates on `IADD3`/`LEA`/`VIMNMX`) starting at `start`. -/
def skipPredPrefix (ops : Array String) (start : Nat) : Nat := Id.run do
  let mut off := 0
  while start + off < ops.size && (parsePredToken ops[start + off]!).isSome do
    off := off + 1
  return off

/-- Return whether `baseOp` is a non-register-writing instruction (stores, branches, barriers). -/
def isNonRegWriteOp (base : String) : Bool :=
  base == "ST" || base == "STS" || base == "STSM" || base == "STG" || base == "STL" ||
  base == "STTM" || base == "STT" || base == "STAS" || base == "REDG" ||
  base == "REDS" || base == "REDAS" || base == "UREDGR" || base == "USTGR" ||
  base == "UMEMSETS" ||
  base == "BRA" || base == "BRX" || base == "BRXU" || base == "JMP" ||
  base == "JMX" || base == "JMXU" ||
  base == "BAR" || base == "EXIT" || base == "RET" || base == "PREEXIT" ||
  base == "NOP" || base == "CALL" || base == "LDGSTS" || base == "MEMBAR" ||
  base == "FENCE" || base == "BSYNC" || base == "BSSY" || base == "WARPSYNC" ||
  base == "DEPBAR" || base == "LDGDEPBAR" || base == "UTMALDG" || base == "UTMASTG" ||
  base == "UTMAREDG" || base == "UTMACCTL" || base == "UBLKCP" || base == "UBLKRED" ||
  base == "UBLKPF" || base == "ENDCOLLECTIVE" ||
  base == "ACQBULK" || base == "ACQSHMINIT" || base == "BPT" || base == "NANOSLEEP" ||
  base == "YIELD" || base == "BREAK" || base == "CCTL" || base == "ARRIVES" ||
  base == "USETMAXREG" || base == "USETSHMSZ" || base == "PMTRIG" ||
  base == "UTCBAR" || base == "UTCCP" || base == "UTCHMMA" || base == "UTCQMMA" ||
  base == "UTCOMMA" || base == "UTCIMMA" || base == "UTCDMMA" || base == "UTCMMA" ||
  base == "UTCMXQMMA" || base == "UTCSHIFT" || base == "UTCSTSWS" ||
  base == "UTMAPF" || base == "UTMACMDFLUSH" || base == "WARPGROUP" ||
  base == "WARPGROUPSET" || base == "SYNCS" || base == "CGAERRBAR" || base == "ERRBAR" ||
  base == "UCGABAR_ARV" || base == "UCGABAR_WAIT" || base == "UVIRTCOUNT"

/-- Return whether `baseOp` writes ONLY predicate destination(s) (`P0..P6`/`UP0..UP6`),
    never a vector (`R`) or uniform (`UR`) register. -/
def isPredOnlyWriteOp (base : String) : Bool :=
  base == "FSETP" || base == "DSETP" || base == "HSETP2" || base == "UFSETP" ||
  base == "FCHK" || base == "CSMTEST"

/-- 5-bit lane-XOR symmetry mask of a vector register (`0x1f` = warp-uniform, `0x7` = 8-lane butterfly-reduced). -/
def getRegBflySym (st : SassState) (idx : Nat) : Nat :=
  match st.rRegs.get? idx with
  | some (.unif _ _) => 0x1f
  | _ => st.bflySym.getD idx 0

/-- Strip unary SASS arithmetic modifiers (`-`, `|...|`, `~`) to recover a bare register token. -/
def stripArithWrap (raw : String) : String := Id.run do
  let mut s := trimStr raw
  if s.utf8ByteSize ≥ 1 && (fastByteAt s 0 == 45 || fastByteAt s 0 == 126) then
    s := fastTrimSlice s 1 s.utf8ByteSize
  if s.utf8ByteSize ≥ 2 && fastByteAt s 0 == 124 && fastByteAt s (s.utf8ByteSize - 1) == 124 then
    s := fastTrimSlice s 1 (s.utf8ByteSize - 1)
  return s

def getOpBflySym (st : SassState) (raw : String) : Nat :=
  let s := stripArithWrap raw
  if fastHasSub s "c[" then
    if fastHasSub s "[R" || fastHasSub s "+R" || fastHasSub s "-R" then 0 else 0x1f
  else match parseSassReg s with
  | some .rz | some .urz | some (.ur _) => 0x1f
  | some (.r idx) => getRegBflySym st idx
  | none =>
      if (parseSassInt s).isSome || (parsePredToken s).isSome then 0x1f else 0

def isBflyCombineOp (base : String) : Bool :=
  base == "FADD" || base == "FMNMX" || base == "FMUL" || base == "DADD" || base == "HADD2" ||
  base == "IADD" || base == "IADD3" || base == "VIADD" || base == "IMNMX" ||
  base == "VIMNMX" || base == "LOP3"

def isPureLaneIndepOp (base : String) : Bool :=
  isBflyCombineOp base ||
  base == "MOV" || base == "FFMA" || base == "F2F" || base == "F2FP" || base == "F2I" ||
  base == "I2F" || base == "MUFU" || base == "DMUL" || base == "DFMA" || base == "HMUL2" ||
  base == "HFMA2" || base == "IMAD" || base == "LEA" || base == "SHF" || base == "PRMT" ||
  base == "SGXT" || base == "BFE" || base == "POPC" || base == "FLO" || base == "VIADDMNMX"

def eraseBflyReg (sym : Std.HashMap Nat Nat) (part : Std.HashMap Nat (Nat × Nat))
    (idx : Nat) : Std.HashMap Nat Nat × Std.HashMap Nat (Nat × Nat) := Id.run do
  let sym' := sym.erase idx
  let mut part' := part.erase idx
  for (k, (srcIdx, _)) in part.toList do
    if srcIdx == idx then part' := part'.erase k
  return (sym', part')

/-- Soundly track 5-bit lane-XOR symmetry across `SHFL.BFLY` butterfly warp-reduction chains
    and pure lane-independent ALU/FP instructions. -/
def stepBflySym (pre post : SassState) (ins : SassInstr) : SassState := Id.run do
  let base := ins.baseOp
  let op := ins.opcode
  let ops := ins.operands
  if isNonRegWriteOp base then return post
  let fullWarp := pre.evalGuardMask ins.guard == some fullWarpMask32
  -- `SHFL.BFLY Pdst, Rd, Ra, dist, clamp`
  if base == "SHFL" then
    if ops.size ≥ 5 then
      if let some (.r dstIdx) := parseSassReg ops[1]! then
        let (sym0, part0) := eraseBflyReg post.bflySym post.bflyPartner dstIdx
        if fullWarp && fastHasSub op ".BFLY" then
          if let (some (.r srcIdx), .unif dU false, .unif cU false) :=
              (parseSassReg ops[2]!, pre.evalOperand ops[3]!, pre.evalOperand ops[4]!) then
            let d := dU.toNat
            let c := cU.toNat
            if c == 0x1f && (d == 1 || d == 2 || d == 4 || d == 8 || d == 16) then
              let sSym := getRegBflySym pre srcIdx
              let sym1 := if sSym == 0 then sym0 else sym0.insert dstIdx sSym
              let part1 := part0.insert dstIdx (srcIdx, d)
              return { post with bflySym := sym1, bflyPartner := part1 }
        return { post with bflySym := sym0, bflyPartner := part0 }
    return post
  -- `LDS[.64|.128] Rd, [addr]`: lanes reading the exact same concrete SMEM address read identical words!
  if base == "LDS" && fullWarp && ops.size ≥ 2 then
    if let some (.r dstIdx) := parseSassReg ops[0]! then
      let words := if fastHasSub op ".128" then 4 else if fastHasSub op ".64" then 2 else 1
      let mut sym0 := post.bflySym
      let mut part0 := post.bflyPartner
      for w in [0:words] do
        let (s', p') := eraseBflyReg sym0 part0 (dstIdx + w)
        sym0 := s'; part0 := p'
      if let some addrTok := ops.find? (fun tok => fastHasSub tok "[") then
        let aval := evalMemAddr pre addrTok
        let addrsOpt : Option (Array UInt32) :=
          match aval with
          | .unif v _ => some (Array.replicate 32 v)
          | .vec vs _ dm => if vs.size == 32 && dm == fullWarpMask32 then some vs else none
          | _ => none
        if let some addrsU32 := addrsOpt then
          let mut m : Nat := 0
          for bit in [0:5] do
            let d := 1 <<< bit
            let mut ok := true
            for l in [0:32] do
              if addrsU32[l]! != addrsU32[l ^^^ d]! then ok := false
            if ok then m := m ||| d
          if m != 0 then
            for w in [0:words] do
              sym0 := sym0.insert (dstIdx + w) m
      return { post with bflySym := sym0, bflyPartner := part0 }
  let off := skipPredPrefix ops 0
  if ops.size ≤ off then return post
  let some (.r dstIdx) := parseSassReg ops[off]! | return post
  let isWide := fastHasSub op ".64" || fastHasSub op ".128" || fastHasSub op ".WIDE" || base == "CS2R"
  let (sym0Init, part0Init) := eraseBflyReg post.bflySym post.bflyPartner dstIdx
  let mut sym0 := sym0Init
  let mut part0 := part0Init
  if isWide then
    let words := if fastHasSub op ".128" then 4 else 2
    for w in [1:words] do
      let (s', p') := eraseBflyReg sym0 part0 (dstIdx + w)
      sym0 := s'; part0 := p'
  if !fullWarp || isWide || !isPureLaneIndepOp base then
    return { post with bflySym := sym0, bflyPartner := part0 }
  let srcStart := off + 1 + skipPredPrefix ops (off + 1)
  if srcStart ≥ ops.size then
    return { post with bflySym := sym0, bflyPartner := part0 }
  -- Check for a butterfly combine `(src, SHFL.BFLY(src, dist))`
  let mut newSym : Option Nat := none
  if isBflyCombineOp base then
    let mut srcRIdxs : Array Nat := #[]
    for j in [srcStart:ops.size] do
      if let some (.r rIdx) := parseSassReg (stripArithWrap ops[j]!) then
        srcRIdxs := srcRIdxs.push rIdx
    for aIdx in srcRIdxs do
      if let some (origIdx, dist) := pre.bflyPartner.get? aIdx then
        if srcRIdxs.any (· == origIdx) then
          newSym := some (getRegBflySym pre origIdx ||| dist)
          break
  let finalSym : Nat :=
    match newSym with
    | some m => m &&& 0x1f
    | none => Id.run do
        let mut m := 0x1f
        for j in [srcStart:ops.size] do
          m := m &&& getOpBflySym pre ops[j]!
        return m
  let sym1 := if finalSym == 0 then sym0 else sym0.insert dstIdx finalSym
  return { post with bflySym := sym1, bflyPartner := part0 }

/-- Soundly erase all leading writable predicate destinations (`P0..P6`/`UP0..UP6`) in `ops`. -/
def eraseLeadingPredDsts (st : SassState) (ops : Array String) : SassState := Id.run do
  let off := skipPredPrefix ops 0
  let mut s := st
  for j in [0:off] do
    if let some (_, isUnif, idx) := parsePredToken ops[j]! then
      if idx < 7 then
        s := if isUnif then { s with upVals := s.upVals.erase idx }
             else { s with pMasks := s.pMasks.erase idx }
  return s

/-- Step abstract SASS state over one instruction (pure register/predicate update). -/
def stepSassStateCore (st : SassState) (ins : SassInstr)
    (tidY : UInt32 := 0) (warpId : UInt32 := 0) (tidXBase : UInt32 := 0) : SassState := Id.run do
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
        if base == "SYNCS" || base == "USETMAXREG" then
          let s0 := if base == "SYNCS" then { st with sttmPending := false } else st
          let mut s1 := eraseLeadingPredDsts s0 ops
          if base == "SYNCS" then
            let off := skipPredPrefix ops 0
            if ops.size > off then
              if let some dst := parseSassReg ops[off]! then
                let is64 := fastHasSub op ".64" || fastHasSub op ".TRANS64"
                s1 := invalidateDst s1 dst is64
          return s1
        if base == "UR2UP" then
          return { st with upVals := {} }
        if base == "R2P" then
          return { st with pMasks := {} }
        if base == "UCLEA" then
          let mut s1 := st
          if ops.size ≥ 1 then
            if let some dst := parseSassReg ops[0]! then s1 := invalidateDst s1 dst true
          if ops.size ≥ 2 then
            if let some (_, true, pIdx) := parsePredToken ops[1]! then
              if pIdx < 7 then s1 := { s1 with upVals := s1.upVals.erase pIdx }
          return s1
        if base == "UTCATOMSWS" then
          let mut s1 := eraseLeadingPredDsts st ops
          let off := skipPredPrefix ops 0
          if ops.size > off then
            if let some dst := parseSassReg ops[off]! then
              let is64 := fastHasSub op ".CAS" || fastHasSub op ".64"
              s1 := invalidateDst s1 dst is64
          return s1
        if isPredOnlyWriteOp base then
          return eraseLeadingPredDsts st ops
        if base == "SHFL" then
          let mut s1 := st
          if ops.size ≥ 1 then
            if let some (_, isUnif, idx) := parsePredToken ops[0]! then
              if !isUnif && idx < 7 then s1 := { s1 with pMasks := s1.pMasks.erase idx }
          if ops.size ≥ 2 then
            if let some dst := parseSassReg ops[1]! then s1 := invalidateDst s1 dst false
          return s1
        if !isNonRegWriteOp base && ops.size ≥ 1 then
          let mut s1 := eraseLeadingPredDsts st ops
          let off := skipPredPrefix ops 0
          if ops.size > off then
            if let some dst := parseSassReg ops[off]! then
              let is64 := fastHasSub op ".64" || fastHasSub op ".WIDE" ||
                          base == "CS2R" || base == "MOV64IUR"
              s1 := invalidateDst s1 dst is64
          return s1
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
          if sr == "SR_TID.X" then
            .vec (Array.ofFn fun (i : Fin 32) => tidXBase + UInt32.ofNat i.val) false
          else if sr == "SR_LANEID" then
            .vec (Array.ofFn fun (i : Fin 32) => UInt32.ofNat i.val) false
          else if sr == "SR_TID.Y" then
            .unif tidY false
          else if sr == "SR_WARPID" then
            .unif warpId false
          else if sr == "SR_TID.Z" || fastHasSub sr "SR_CTAID" || sr == "SR_CgaCtaId" ||
                  sr == "SR_SWINHI" || sr == "SR_TID" || sr == "SRZ" then
            .unif 0 false
          else
            .unknown
        return setDst st dst val
    return st
  -- Track Blackwell `STTM`/`STT` -> `FENCE.VIEW.ASYNC.T` / sync ordering for TMEM wait-hazard auditing
  if base == "STTM" || base == "STT" then
    return { st with sttmPending := true }
  if base == "FENCE" || base == "MEMBAR" || base == "SYNCS" || base == "DEPBAR" ||
     base == "BAR" || base == "UTCBAR" || base == "WARPSYNC" then
    let s0 := { st with sttmPending := false }
    -- `SYNCS.PHASECHK Pdst, ...` writes a predicate; `SYNCS.ARRIVE.TRANS64`/`SYNCS.LD.64`/`SYNCS.CAS.64`/`SYNCS.EXCH.64`
    -- write a 32/64-bit register destination (no-op when `RZ` or `[...]`).
    if base == "SYNCS" then
      let mut s1 := eraseLeadingPredDsts s0 ops
      let off := skipPredPrefix ops 0
      if ops.size > off then
        if let some dst := parseSassReg ops[off]! then
          let is64 := fastHasSub op ".64" || fastHasSub op ".TRANS64"
          s1 := invalidateDst s1 dst is64
      return s1
    return s0
  -- `USETMAXREG.TRY_ALLOC.CTAPOOL UP1, 0x90` writes a uniform predicate; soundly erase it.
  if base == "USETMAXREG" then
    return eraseLeadingPredDsts st ops
  -- `UR2UP UPR, URsrc[.B1], mask`: updates masked uniform predicates `UP0..UP6` from bits of `URsrc`.
  if base == "UR2UP" then
    if ops.size ≥ 3 then
      if let .unif maskU false := st.evalOperand ops[2]! then
        let srcVal := if fastHasSub ops[1]! ".B" then .unknown else st.evalOperand ops[1]!
        let mut ups := st.upVals
        for k in [0:7] do
          if ((maskU.toNat >>> k) &&& 1) == 1 then
            match srcVal with
            | .unif v false =>
                if gMask == fullWarpMask32 then
                  ups := ups.insert k (((v.toNat >>> k) &&& 1) == 1)
                else
                  ups := ups.erase k
            | _ => ups := ups.erase k
        return { st with upVals := ups }
    return { st with upVals := {} }
  -- `R2P PR, Rsrc[.B1], mask`: updates masked vector predicates `P0..P6`; soundly erase masked predicates.
  if base == "R2P" then
    if ops.size ≥ 3 then
      if let .unif maskU false := st.evalOperand ops[2]! then
        let mut pms := st.pMasks
        for k in [0:7] do
          if ((maskU.toNat >>> k) &&& 1) == 1 then
            pms := pms.erase k
        return { st with pMasks := pms }
    return { st with pMasks := {} }
  -- `UCLEA URd, UPd, URa, src, imm`: writes 64-bit `URd..UR(d+1)` and carry predicate `UPd` at `ops[1]`.
  if base == "UCLEA" then
    let mut s1 := st
    if ops.size ≥ 1 then
      if let some dst := parseSassReg ops[0]! then s1 := invalidateDst s1 dst true
    if ops.size ≥ 2 then
      if let some (_, true, pIdx) := parsePredToken ops[1]! then
        if pIdx < 7 then s1 := { s1 with upVals := s1.upVals.erase pIdx }
    return s1
  -- `UTCATOMSWS.{FIND_AND_SET,CAS,AND} [UPd,] URd, ...`: Blackwell TMEM/SWS atomic; writes pred + UR.
  if base == "UTCATOMSWS" then
    let mut s1 := eraseLeadingPredDsts st ops
    let off := skipPredPrefix ops 0
    if ops.size > off then
      if let some dst := parseSassReg ops[off]! then
        let is64 := fastHasSub op ".CAS" || fastHasSub op ".64"
        s1 := invalidateDst s1 dst is64
    return s1
  -- `ELECT Pdst, URdst, Psrc`: Hopper/Blackwell warp-leader election (elects lowest active lane where Psrc holds).
  if base == "ELECT" then
    if ops.size ≥ 3 then
      let srcKb := st.evalPredKb (parsePredToken ops[2]!)
      let effActive := st.activeWarpMask &&& gMask
      let mustTrue := (srcKb.mask &&& srcKb.val).toNat &&& effActive
      let mayTrue := (kb32MayBeTrue srcKb).toNat &&& effActive
      let electedKb : KnownBits32 := Id.run do
        if mayTrue == 0 then return KnownBits32.const 0
        for l in [0:32] do
          if mayTrue.testBit l then
            if mustTrue.testBit l then
              return KnownBits32.const (UInt32.ofNat (1 <<< l))
            else
              return KnownBits32.top
        return KnownBits32.top
      let mut s1 := st.setPredKbMasked ops[0]! gMask electedKb
      if let some dst := parseSassReg ops[1]! then
        s1 := invalidateDst s1 dst false
      return s1
    return eraseLeadingPredDsts st ops
  -- MOV / UMOV / R2UR (handles both `R2UR URd, Rs` and predicated `R2UR Pdst, URd, Rs`)
  if base == "MOV" || base == "UMOV" || base == "R2UR" then
    let off := skipPredPrefix ops 0
    if ops.size ≥ 2 + off then
      if let some dst := parseSassReg ops[off]! then
        let s1 := setDst st dst (st.evalOperand ops[1 + off]!)
        if let .ur idx := dst then
          let kb := st.evalUrKbOperand ops[1 + off]!
          if kb.mask != 0 then return s1.setUrKb idx kb
        return s1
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
  -- VOTEU.ALL / VOTEU.ANY: `VOTEU.ALL UP0, P0` (3-valued sound; erases UPd when indeterminate)
  if base == "VOTEU" || base == "VOTE" then
    if ops.size ≥ 2 then
      if let some (_, isUnifDst, dstIdx) := parsePredToken ops[0]! then
        if isUnifDst && dstIdx < 7 then
          let kb := st.evalPredKb (parsePredToken ops[1]!)
          let res? : Option Bool :=
            if fastHasSub op ".ALL" then
              if (kb.mask &&& ~~~kb.val) != 0 then some false
              else if kb.mask == 0xffffffff && kb.val == 0xffffffff then some true
              else none
            else if fastHasSub op ".ANY" then
              if (kb.mask &&& kb.val) != 0 then some true
              else if kb.mask == 0xffffffff && kb.val == 0 then some false
              else none
            else none
          return match res? with
            | some b => { st with upVals := st.upVals.insert dstIdx b }
            | none   => { st with upVals := st.upVals.erase dstIdx }
    return eraseLeadingPredDsts st ops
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
          | .vec a pb dm =>
              match laneMap? with
              | some (_, lanes) =>
                  if a.size == 32 then
                    let outDm := Id.run do
                      let mut m : Nat := 0
                      for i in [0:32] do
                        if dm.testBit lanes[i]! then m := m ||| (1 <<< i)
                      return m
                    if outDm == 0 then .unknown
                    else .vec (Array.ofFn fun (i : Fin 32) => a[lanes[i.val]!]!) pb outDm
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
        let s1 := setDst st dst (SassVal.add (st.evalOperand ops[1]!) (st.evalOperand ops[2]!))
        if let .ur idx := dst then
          let kb := kb32Add (st.evalUrKbOperand ops[1]!) (st.evalUrKbOperand ops[2]!)
          if kb.mask != 0 then return s1.setUrKb idx kb
        return s1
    return st
  -- IADD3 / UIADD3 (3-input; carry-in `.X` is conservative `.unknown`; skip 0..2 carry-out preds;
  -- handles 64-bit uniform pair add `UIADD3.64 URd, URa, URb, URc` used by Hopper `HGMMA` descriptors)
  if base == "IADD3" || base == "UIADD3" then
    if ops.size ≥ 4 then
      if let some dst := parseSassReg ops[0]! then
        if fastHasSub op ".X" then return setDst st dst .unknown
        let off := skipPredPrefix ops 1
        if ops.size ≥ 4 + off then
          let a := st.evalOperand ops[1 + off]!
          let b := st.evalOperand ops[2 + off]!
          let c := st.evalOperand ops[3 + off]!
          let mut s1 := setDst st dst (SassVal.add (SassVal.add a b) c)
          if let .ur idx := dst then
            let ka := st.evalUrKbOperand ops[1 + off]!
            let kb := st.evalUrKbOperand ops[2 + off]!
            let kc := st.evalUrKbOperand ops[3 + off]!
            let ksum := kb32Add (kb32Add ka kb) kc
            if ksum.mask != 0 then s1 := s1.setUrKb idx ksum
            if fastHasSub op ".64" then
              let evalHiKb (tok : String) : KnownBits32 :=
                let s := trimStr tok
                if s == "URZ" || s == "RZ" || s == "0" || s == "0x0" then KnownBits32.const 0
                else match parseSassReg s with
                  | some (.ur k) => st.getUrKb (k + 1)
                  | some .urz | some .rz => KnownBits32.const 0
                  | _ => KnownBits32.top
              let evalHiVal (tok : String) : SassVal :=
                let s := trimStr tok
                if s == "URZ" || s == "RZ" || s == "0" || s == "0x0" then .unif 0 false
                else match parseSassReg s with
                  | some (.ur k) => st.getReg (.ur (k + 1))
                  | some .urz | some .rz => .unif 0 false
                  | _ => .unknown
              let ha := evalHiKb ops[1 + off]!
              let hb := evalHiKb ops[2 + off]!
              let hc := evalHiKb ops[3 + off]!
              let hiKb := kb32Add64Hi ka kb kc ha hb hc
              let hiVal : SassVal :=
                match a, b, c, evalHiVal ops[1 + off]!, evalHiVal ops[2 + off]!, evalHiVal ops[3 + off]! with
                | .unif va false, .unif vb false, .unif vc false,
                  .unif vha false, .unif vhb false, .unif vhc false =>
                    let carry : UInt32 := UInt32.ofNat ((va.toNat + vb.toNat + vc.toNat) / 4294967296)
                    .unif (vha + vhb + vhc + carry) false
                | _, _, _, _, _, _ => .unknown
              s1 := setDst s1 (.ur (idx + 1)) hiVal
              if hiKb.mask != 0 then s1 := s1.setUrKb (idx + 1) hiKb
          return s1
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
              let shNat := sh.toNat % 32
              let shU := UInt32.ofNat shNat
              let s1 := setDst st dst (SassVal.add (a.shlConst shU) b)
              if let .ur idx := dst then
                let ka := kb32Shl (st.evalUrKbOperand ops[1 + off]!) shNat
                let kb := st.evalUrKbOperand ops[2 + off]!
                let kres := kb32Add ka kb
                if kres.mask != 0 then return s1.setUrKb idx kres
              return s1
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
        if let .ur idx := dst then
          if let some lutInt := parseSassInt ops[4 + off]! then
            let lut := UInt8.ofNat (lutInt.toNat % 256)
            let kb := evalLop3Kb32
              (st.evalUrKbOperand ops[1 + off]!)
              (st.evalUrKbOperand ops[2 + off]!)
              (st.evalUrKbOperand ops[3 + off]!) lut
            if kb.mask != 0 then s1 := s1.setUrKb idx kb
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
              let shNat := sh.toNat % 32
              let s1 := setDst st dst (lo.shlConst (UInt32.ofNat shNat))
              if let .ur idx := dst then
                let kb := kb32Shl (st.evalUrKbOperand ops[1]!) shNat
                if kb.mask != 0 then return s1.setUrKb idx kb
              return s1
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
          let s1 := setDst st dst res
          if !isSigned && fastHasSub op ".HI" then
            if let .ur idx := dst then
              if let .unif sh false := shv then
                let kb := kb32Shr (st.evalUrKbOperand ops[3]!) (sh.toNat % 32)
                if kb.mask != 0 then return s1.setUrKb idx kb
          return s1
    return st
  -- SEL / USEL: `SEL Rd, Ra, Rb, P0` (soundly drops to `.unknown` on indeterminate predicate when `va != vb`)
  if base == "SEL" || base == "USEL" then
    if ops.size ≥ 4 then
      if let some dst := parseSassReg ops[0]! then
        let va := st.evalOperand ops[1]!
        let vb := st.evalOperand ops[2]!
        match st.evalGuardMask (parsePredToken ops[3]!) with
        | some pMask =>
            match va.toVec32Partial, vb.toVec32Partial with
            | some (aa, dma), some (bb, dmb) =>
                let outDm := (dma &&& pMask) ||| (dmb &&& (fullWarpMask32 ^^^ pMask))
                if outDm == 0 then return setDst st dst .unknown
                let merged := Id.run do
                  let mut out := Array.mkEmpty 32
                  for i in [0:32] do
                    out := out.push (if pMask.testBit i then aa[i]! else bb[i]!)
                  return out
                return setDst st dst (.vec merged (va.isParamBase || vb.isParamBase) outDm)
            | _, _ => return setDst st dst .unknown
        | none =>
            if va == vb then return setDst st dst va
            else return setDst st dst .unknown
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
  -- POPC / UPOPC: 32-bit population count `POPC Rd, Ra` / `UPOPC URd, URa`
  if base == "POPC" || base == "UPOPC" then
    if ops.size ≥ 2 then
      if let some dst := parseSassReg ops[0]! then
        return setDst st dst ((st.evalOperand ops[1]!).mapUnary popcU32)
    return st
  -- BREV / UBREV: 32-bit bit reversal `BREV Rd, Ra` / `UBREV URd, URa`
  if base == "BREV" || base == "UBREV" then
    if ops.size ≥ 2 then
      if let some dst := parseSassReg ops[0]! then
        return setDst st dst ((st.evalOperand ops[1]!).mapUnary brevU32)
    return st
  -- BMSK / UBMSK: 32-bit bitmask `BMSK Rd, pos, width` / `UBMSK URd, pos, width`
  if base == "BMSK" || base == "UBMSK" then
    if ops.size ≥ 3 then
      if let some dst := parseSassReg ops[0]! then
        let posV := st.evalOperand ops[1]!
        let widV := st.evalOperand ops[2]!
        let res : SassVal :=
          match posV, widV with
          | .unif p false, .unif w false =>
              match evalBmskU32? p w with
              | some m => .unif m false
              | none   => .unknown
          | _, _ => .unknown
        return setDst st dst res
    return st
  -- IABS / UIABS: signed 32-bit integer magnitude `UIABS URd, URa`
  if base == "IABS" || base == "UIABS" then
    if ops.size ≥ 2 then
      if let some dst := parseSassReg ops[0]! then
        return setDst st dst ((st.evalOperand ops[1]!).mapUnary (fun x =>
          if x.toInt32 < 0 then 0 - x else x))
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
  -- PLOP3 / UPLOP3: `PLOP3.LUT Pdst0, Pdst1, Pa, Pb, Pc, immLut0, immLut1` (exact 3-valued KnownBits32)
  if base == "PLOP3" || base == "UPLOP3" then
    if ops.size ≥ 6 then
      let ka := st.evalPredKb (parsePredToken ops[2]!)
      let kb := st.evalPredKb (parsePredToken ops[3]!)
      let kc := st.evalPredKb (parsePredToken ops[4]!)
      let evalLut (lutTok : String) : KnownBits32 :=
        match parseSassInt lutTok with
        | some li => evalLop3Kb32 ka kb kc (UInt8.ofNat (li.toNat % 256))
        | none    => KnownBits32.top
      let s1 := st.setPredKbMasked ops[0]! gMask (evalLut ops[5]!)
      return if ops.size ≥ 7 then s1.setPredKbMasked ops[1]! gMask (evalLut ops[6]!) else s1
    return eraseLeadingPredDsts st ops
  -- ISETP / UISETP: 3-valued KnownBits32 predicate tracking with `.AND`/`.OR`/`.XOR` combiner
  -- Preserves known-true lanes across `ISETP.*.OR` and known-false lanes across `ISETP.*.AND`
  -- even when the comparison operands are runtime-unknown.
  if base == "ISETP" || base == "UISETP" then
    if ops.size ≥ 4 then
      let va := st.evalOperand ops[2]!
      let vb := st.evalOperand ops[3]!
      let cmpKb : KnownBits32 :=
        if fastHasSub op ".EX" then KnownBits32.top
        else match evalIsetpMask op va vb with
          | some m => KnownBits32.const (UInt32.ofNat m)
          | none   => KnownBits32.top
      let combKb : KnownBits32 :=
        if ops.size ≥ 5 then st.evalPredKb (parsePredToken ops[4]!)
        else KnownBits32.const 0xffffffff
      let combLut : UInt8 :=
        if fastHasSub op ".OR" then 0xfc
        else if fastHasSub op ".XOR" then 0x3c
        else 0xc0
      let p0Kb := evalLop3Kb32 cmpKb combKb (KnownBits32.const 0) combLut
      let p1Kb := evalLop3Kb32 (kb32Not cmpKb) combKb (KnownBits32.const 0) combLut
      let s1 := st.setPredKbMasked ops[0]! gMask p0Kb
      return s1.setPredKbMasked ops[1]! gMask p1Kb
    return eraseLeadingPredDsts st ops
  -- Pred-only comparison / test ops write ONLY leading predicate(s), never `ops[off]` (which is a source reg)
  if isPredOnlyWriteOp base then
    return eraseLeadingPredDsts st ops
  -- Any other instruction writing leading predicate(s) or a vector/uniform destination register invalidates them
  if !isNonRegWriteOp base then
    let mut s1 := eraseLeadingPredDsts st ops
    let off := skipPredPrefix ops 0
    if ops.size > off then
      if let some dst := parseSassReg ops[off]! then
        let is64 := fastHasSub op ".64" || fastHasSub op ".128" || fastHasSub op ".WIDE" ||
                    base == "MOV64IUR"
        s1 := invalidateDst s1 dst is64
    return s1
  return st

def stepSassState (st : SassState) (ins : SassInstr)
    (tidY : UInt32 := 0) (warpId : UInt32 := 0) (tidXBase : UInt32 := 0) : SassState :=
  let post := stepSassStateCore st ins tidY warpId tidXBase
  stepBflySym st post ins


end TileCert.Isa
