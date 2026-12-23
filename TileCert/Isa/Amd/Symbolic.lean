/-
  TileCert/Isa/Amd/Symbolic.lean — AMDGPU audit types, symbolic expressions,
  loop/DWARF analysis, and CFG join helpers.
-/
import Std.Data.HashSet
import TileCert.Hardware.Parametric
import TileCert.Isa.OverflowSoundness
import TileCert.Isa.BarrierSoundness
import TileCert.Isa.Amd.Parse

namespace TileCert.Isa

open TileCert.Hardware

/-! ### 5. Fast Array-Backed Runtime Executor & Module Auditor -/

structure AmdSiteResult where
  pc                    : Nat
  opcode                : String
  width                 : AmdLdsWidth
  isStore               : Bool
  accessBytes           : Nat
  offset                : Nat
  maxWay                : Nat
  excessWavefronts      : Nat
  bankConflictFree      : Bool
  aligned               : Bool
  activeMask            : Nat
  activeLanes           : Nat
  inLoop                : Bool
  sampleAddrs           : Array Nat := #[]
  offset1               : Option Nat := none
  sampleAddrs1          : Array Nat := #[]
  sourceFile            : Option String := none
  sourceLine            : Option Nat := none
  loopDepth             : Nat := 0
  impactTier            : String := "clean"
  priorityScore         : Nat := 0
  boundsOk              : Bool := true
  boundsViolationMaxEnd : Option Nat := none
  uninitRead            : Bool := false
  isDirectLds           : Bool := false
  isTranspose           : Bool := false
  writeCollision        : Bool := false
  ivStrides             : List Nat := []
  stageMod              : Option Nat := none
  kind                  : AccessKind := .load
  hasAlignedBase        : Bool := false
  deriving Repr

structure AmdGlobalSiteResult where
  pc                   : Nat
  opcode               : String
  accessBytes          : Nat
  distinctCacheLines64 : Nat
  idealCacheLines64    : Nat
  coalesced            : Bool
  deriving Repr

structure AmdKernelMeta where
  lds                  : Nat := 0
  scratch              : Nat := 0
  vgpr                 : Nat := 0
  sgpr                 : Nat := 0
  vgprSpills           : Nat := 0
  sgprSpills           : Nat := 0
  maxFlatWorkgroupSize : Option Nat := none
  wavefrontSize        : Nat := 64
  deriving Repr

def AmdKernelMeta.ldsBytes (m : AmdKernelMeta) : Nat := m.lds

structure AmdParamSiteResult where
  pc               : Nat
  opcode           : String
  width            : AmdLdsWidth
  isStore          : Bool
  offset           : Nat
  activeMask       : Nat
  activeLanes      : Nat
  inLoop           : Bool
  paramName        : String
  modulus          : Nat
  alignStep        : Nat
  verdict          : ParamVerdict
  precondition     : String
  goodResidues     : List Nat
  badResidues      : List Nat
  worstWay         : Nat
  worstWitness     : Option Nat
  sourceFile       : Option String := none
  sourceLine       : Option Nat := none
  kind              : AccessKind := .load
  sampleGoodAddrs?  : Option (Nat × Array Nat) := none
  affineColBase?    : Option (Nat × Nat) := none
  periodicityProved : Bool := true
  param2Name        : Option String := none
  alignStep2        : Nat := 1
  proofMethod       : String := "periodic_exact"
  bvCertExpr?       : Option String := none
  deriving Repr

structure AmdKernelResult where
  name                 : String
  arch                 : AmdGpuArch
  isaLines             : Nat
  staticLdsBytes       : Nat
  scratchBytes         : Nat
  vgprCount            : Nat
  sgprCount            : Nat
  dsReadOps            : Nat
  dsWriteOps           : Nat
  dsTransposeOps       : Nat
  globalMemOps         : Nat
  bufferLdsOps         : Nat
  mfmaOps              : Nat
  scratchOps           : Nat
  scratchLoadOps       : Nat := 0
  scratchStoreOps      : Nat := 0
  scratchHotOps        : Nat := 0
  globalDevecBursts    : Nat := 0
  globalDevecHotBursts : Nat := 0
  hotNumericSlowpaths  : Nat := 0
  hotAccidentalFp64    : Nat := 0
  hotIntDivOps         : Nat := 0
  hotFp16ScalarOps     : Nat := 0
  ldsSitesTotal        : Nat
  ldsSitesSliced       : Nat
  ldsSitesBcf          : Nat
  ldsSitesConf         : Nat
  ldsSitesHotConf      : Nat
  ldsSitesMisaligned   : Nat
  maskedSites          : Nat
  sites                : Array AmdSiteResult
  globalSites          : Array AmdGlobalSiteResult
  errors               : Array String
  warnings             : Array String
  ldsBoundsViolations  : Nat := 0
  ldsUninitReads       : Nat := 0
  directLdsSitesTotal  : Nat := 0
  directLdsSitesSliced : Nat := 0
  certAstOps           : Array String := #[]
  certAstHasBcfSite    : Bool := false
  certAstEligible      : Bool := false
  dsAtomicOps          : Nat := 0
  unmodeledLdsOps      : Nat := 0
  assumptions          : Array String := #[]
  constAssumptions     : List (String × Nat) := []
  alignedAssumptions   : List (String × Nat) := []
  parametricSites      : Array AmdParamSiteResult := #[]
  overflowFindings     : Array IsaOverflowFinding := #[]
  verifiedAddressBounds : Array VerifiedAddressBound := #[]
  verifiedAddrIr       : List AddrIrInstr := []
  addrIrCertStatus     : String := "none"
  loopWarFindings      : Array LoopWarFinding := #[]
  deriving Repr

def stripInlineComment (s : String) : String := Id.run do
  let n := s.utf8ByteSize
  let mut hi := n
  let mut i := 0
  while i < n do
    let b := fastByteAt s i
    if b == ';'.toUInt8 || b == '#'.toUInt8 then
      hi := i
      break
    if b == '/'.toUInt8 && i + 1 < n && fastByteAt s (i + 1) == '/'.toUInt8 then
      hi := i
      break
    i := i + 1
  return fastTrimSlice s 0 hi

def isUniform64 (arr : Array UInt32) : Bool := Id.run do
  if arr.size == 0 then return true
  let v0 := arr[0]!
  for i in [1:arr.size] do
    if arr[i]! != v0 then return false
  return true

inductive AmdSymExpr where
  | const (v : Nat)
  | lane (waveOff : Nat)
  | concrete (vals : Array UInt32)
  | param (name : String)
  | bin (op : AmdBinOp) (a b : AmdSymExpr)
  | tri (op : AmdTriOp) (a b c : AmdSymExpr)
  deriving Repr, BEq

def AmdSymExpr.usesParam : AmdSymExpr → Bool
  | .const _ | .lane _ | .concrete _ => false
  | .param _ => true
  | .bin _ a b => a.usesParam || b.usesParam
  | .tri _ a b c => a.usesParam || b.usesParam || c.usesParam

@[inline] def amdTrailingZeros32 (c : Nat) : Nat := trailingZeros32 c
@[inline] def amdBitWidth32 (m : Nat) : Nat := bitWidth32 (m &&& 0xFFFFFFFF)

def AmdSymExpr.constValOpt : AmdSymExpr → Option Nat
  | .const v => some v
  | .concrete arr =>
      if arr.size > 0 && isUniform64 arr then some arr[0]!.toNat else none
  | _ => none

/-- Exact bottom-up bit-window periodicity for AMDGPU symbolic expressions. -/
def AmdSymExpr.reqParamBits : AmdSymExpr → Nat → Option Nat
  | .const _, _ | .lane _, _ | .concrete _, _ => some 0
  | .param _, needBits => if needBits == 0 then some 0 else some needBits
  | .bin op a b, needBits =>
      if needBits == 0 then some 0
      else
        let comb (ra rb : Option Nat) : Option Nat :=
          match ra, rb with
          | some x, some y => some (max x y)
          | _, _ => none
        match op with
        | .add | .sub | .subrev | .bor | .bxor => comb (a.reqParamBits needBits) (b.reqParamBits needBits)
        | .band =>
            match a.constValOpt, b.constValOpt with
            | _, some m => a.reqParamBits (min needBits (amdBitWidth32 m))
            | some m, _ => b.reqParamBits (min needBits (amdBitWidth32 m))
            | _, _ => comb (a.reqParamBits needBits) (b.reqParamBits needBits)
        | .mul =>
            match a.constValOpt, b.constValOpt with
            | _, some c =>
                let tz := amdTrailingZeros32 c
                if tz ≥ needBits then some 0 else a.reqParamBits (needBits - tz)
            | some c, _ =>
                let tz := amdTrailingZeros32 c
                if tz ≥ needBits then some 0 else b.reqParamBits (needBits - tz)
            | _, _ => comb (a.reqParamBits needBits) (b.reqParamBits needBits)
        | .lshl =>
            match b.constValOpt with
            | some s =>
                let sh := s &&& 31
                if sh ≥ needBits then some 0 else a.reqParamBits (needBits - sh)
            | none => if !b.usesParam then a.reqParamBits needBits else none
        | .lshlrev =>
            match a.constValOpt with
            | some s =>
                let sh := s &&& 31
                if sh ≥ needBits then some 0 else b.reqParamBits (needBits - sh)
            | none => if !a.usesParam then b.reqParamBits needBits else none
        | .lshr =>
            match b.constValOpt with
            | some s =>
                let sh := s &&& 31
                if needBits + sh ≤ 32 then a.reqParamBits (needBits + sh) else none
            | none => if !a.usesParam && !b.usesParam then some 0 else none
        | .lshrrev =>
            match a.constValOpt with
            | some s =>
                let sh := s &&& 31
                if needBits + sh ≤ 32 then b.reqParamBits (needBits + sh) else none
            | none => if !a.usesParam && !b.usesParam then some 0 else none
        | .bnot => a.reqParamBits needBits
        | .ashr | .ashrrev | .minU | .minS | .maxU | .maxS | .mulHiU | .mulHiS
        | .bcnt | .bfrev | .clz | .ctz | .absS =>
            if !a.usesParam && !b.usesParam then some 0 else none
  | .tri op a b c, needBits =>
      if needBits == 0 then some 0
      else
        let comb3 (ra rb rc : Option Nat) : Option Nat :=
          match ra, rb, rc with
          | some x, some y, some z => some (max x (max y z))
          | _, _, _ => none
        match op with
        | .lshlAdd | .lshlOr =>
            let ra := match b.constValOpt with
              | some s =>
                  let sh := s &&& 31
                  if sh ≥ needBits then some 0 else a.reqParamBits (needBits - sh)
              | none => if !b.usesParam then a.reqParamBits needBits else none
            match ra, c.reqParamBits needBits with
            | some x, some z => some (max x z)
            | _, _ => none
        | .addLshl =>
            match c.constValOpt with
            | some s =>
                let sh := s &&& 31
                if sh ≥ needBits then some 0
                else match a.reqParamBits (needBits - sh), b.reqParamBits (needBits - sh) with
                  | some x, some y => some (max x y)
                  | _, _ => none
            | none =>
                if !c.usesParam then
                  match a.reqParamBits needBits, b.reqParamBits needBits with
                  | some x, some y => some (max x y)
                  | _, _ => none
                else none
        | .andOr | .or3 | .add3 | .mad | .addc =>
            comb3 (a.reqParamBits needBits) (b.reqParamBits needBits) (c.reqParamBits needBits)
        | .bfe =>
            match b.constValOpt, c.constValOpt with
            | some p, some l =>
                let sh := p &&& 31
                let effL := min needBits (min 32 (l &&& 31))
                if effL == 0 then some 0
                else if effL + sh ≤ 32 then a.reqParamBits (effL + sh)
                else none
            | _, _ => if !a.usesParam && !b.usesParam && !c.usesParam then some 0 else none
        | .bfi | .alignbit | .perm | .med3U | .med3S =>
            if !a.usesParam && !b.usesParam && !c.usesParam then some 0 else none

def AmdSymExpr.isLaneFree : AmdSymExpr → Bool
  | .const _ | .param _ => true
  | .lane _ => false
  | .concrete arr => arr.size > 0 && isUniform64 arr
  | .bin _ a b => a.isLaneFree && b.isLaneFree
  | .tri _ a b c => a.isLaneFree && b.isLaneFree && c.isLaneFree

def AmdSymExpr.abstractUniformNonPeriodic (needBits : Nat) (e : AmdSymExpr) :
    AmdSymExpr × Array AmdSymExpr :=
  let rec go (cur : AmdSymExpr) (seen : Array AmdSymExpr) : AmdSymExpr × Array AmdSymExpr :=
    if !cur.usesParam then (cur, seen)
    else if (cur.reqParamBits needBits).isSome then (cur, seen)
    else
      let abstractThis : AmdSymExpr × Array AmdSymExpr :=
        match seen.findIdx? (fun s => s == cur) with
        | some idx => (.param s!"__u{idx}", seen)
        | none => (.param s!"__u{seen.size}", seen.push cur)
      match cur with
      | .bin op a b =>
          let isWrap := match op with
            | .add | .sub | .subrev | .mul | .band | .bor | .bxor | .bnot => true
            | .lshl => !b.usesParam
            | .lshlrev => !a.usesParam
            | _ => false
          if isWrap then
            let (a', s1) := go a seen
            let (b', s2) := go b s1
            (.bin op a' b', s2)
          else if cur.isLaneFree then abstractThis
          else (cur, seen)
      | .tri op a b c =>
          let isWrap := match op with
            | .lshlAdd | .lshlOr => !b.usesParam
            | .addLshl => !c.usesParam
            | .andOr | .or3 | .add3 | .mad | .addc => true
            | _ => false
          if isWrap then
            let (a', s1) := go a seen
            let (b', s2) := go b s1
            let (c', s3) := go c s2
            (.tri op a' b' c', s3)
          else if cur.isLaneFree then abstractThis
          else (cur, seen)
      | _ =>
          if cur.isLaneFree then abstractThis
          else (cur, seen)
  go e #[]

def AmdSymExpr.toBv32Lean? (pMap : List (String × String)) : AmdSymExpr → Option String
  | .const v => some s!"({v % 0x100000000}#32)"
  | .lane off => if off == 0 then some "l" else some s!"(l + {off % 0x100000000}#32)"
  | .concrete arr =>
      if arr.size == 64 then
        if isUniform64 arr then some s!"({arr[0]!.toNat}#32)"
        else
          let b0 := arr[0]!
          let d := arr[1]! - b0
          let isAff := Id.run do
            for i in [0:64] do
              if arr[i]! != b0 + UInt32.ofNat i * d then return false
            return true
          if isAff then
            if b0 == 0 && d == 1 then some "l"
            else if b0 == 0 then some s!"(l * {d.toNat}#32)"
            else if d == 1 then some s!"(l + {b0.toNat}#32)"
            else some s!"({b0.toNat}#32 + l * {d.toNat}#32)"
          else none
      else none
  | .param nm => pMap.lookup nm
  | .bin op a b => do
      let sa ← a.toBv32Lean? pMap
      let sb ← b.toBv32Lean? pMap
      match op with
      | .add => some s!"({sa} + {sb})"
      | .sub => some s!"({sa} - {sb})"
      | .subrev => some s!"({sb} - {sa})"
      | .mul => some s!"({sa} * {sb})"
      | .band => some s!"({sa} &&& {sb})"
      | .bor => some s!"({sa} ||| {sb})"
      | .bxor => some s!"({sa} ^^^ {sb})"
      | .lshl => some s!"({sa} <<< ({sb} &&& 31#32))"
      | .lshlrev => some s!"({sb} <<< ({sa} &&& 31#32))"
      | .lshr => some s!"({sa} >>> ({sb} &&& 31#32))"
      | .lshrrev => some s!"({sb} >>> ({sa} &&& 31#32))"
      | .bnot => some s!"(~~~{sa})"
      | .minU => some s!"(if {sa} < {sb} then {sa} else {sb})"
      | .maxU => some s!"(if {sa} < {sb} then {sb} else {sa})"
      | .minS => some s!"(if BitVec.slt {sa} {sb} then {sa} else {sb})"
      | .maxS => some s!"(if BitVec.slt {sa} {sb} then {sb} else {sa})"
      | .mulHiU => some s!"(((BitVec.zeroExtend 64 {sa} * BitVec.zeroExtend 64 {sb}) >>> 32#64).truncate 32)"
      | _ => none
  | .tri op a b c => do
      let sa ← a.toBv32Lean? pMap
      let sb ← b.toBv32Lean? pMap
      let sc ← c.toBv32Lean? pMap
      match op with
      | .lshlAdd => some s!"(({sa} <<< ({sb} &&& 31#32)) + {sc})"
      | .lshlOr => some s!"(({sa} <<< ({sb} &&& 31#32)) ||| {sc})"
      | .addLshl => some s!"(({sa} + {sb}) <<< ({sc} &&& 31#32))"
      | .andOr => some s!"(({sa} &&& {sb}) ||| {sc})"
      | .or3 => some s!"({sa} ||| {sb} ||| {sc})"
      | .add3 => some s!"({sa} + {sb} + {sc})"
      | .mad => some s!"(({sa} * {sb}) + {sc})"
      | _ => none

@[inline] def amdPow2Factor256 (c : Nat) : Nat := pow2Factor256 c

@[inline] def AmdSymExpr.constVal? (e : AmdSymExpr) : Option Nat := e.constValOpt

def AmdSymExpr.paramMulPow2 (pv : String) : AmdSymExpr → Nat
  | .const _ | .lane _ | .concrete _ => 256
  | .param nm => if nm == pv then 1 else 256
  | .bin op a b =>
      match op with
      | .add | .sub | .subrev | .band | .bor | .bxor => min (a.paramMulPow2 pv) (b.paramMulPow2 pv)
      | .mul =>
          match a.constVal?, b.constVal? with
          | _, some c => min 256 (a.paramMulPow2 pv * amdPow2Factor256 c)
          | some c, _ => min 256 (b.paramMulPow2 pv * amdPow2Factor256 c)
          | _, _ => min (a.paramMulPow2 pv) (b.paramMulPow2 pv)
      | .lshl =>
          match b.constVal? with
          | some s => min 256 (a.paramMulPow2 pv * (1 <<< min 8 (s &&& 31)))
          | none => 1
      | .lshlrev =>
          match a.constVal? with
          | some s => min 256 (b.paramMulPow2 pv * (1 <<< min 8 (s &&& 31)))
          | none => 1
      | .bnot => a.paramMulPow2 pv
      | _ => 1
  | .tri op a b c =>
      match op with
      | .lshlAdd | .lshlOr =>
          let ga := match b.constVal? with
            | some s => min 256 (a.paramMulPow2 pv * (1 <<< min 8 (s &&& 31)))
            | none => 1
          min ga (c.paramMulPow2 pv)
      | .addLshl =>
          match c.constVal? with
          | some s => min 256 (min (a.paramMulPow2 pv) (b.paramMulPow2 pv) * (1 <<< min 8 (s &&& 31)))
          | none => 1
      | .add3 | .or3 | .andOr | .addc =>
          min (a.paramMulPow2 pv) (min (b.paramMulPow2 pv) (c.paramMulPow2 pv))
      | .mad =>
          let gab := match a.constVal?, b.constVal? with
            | _, some k => min 256 (a.paramMulPow2 pv * amdPow2Factor256 k)
            | some k, _ => min 256 (b.paramMulPow2 pv * amdPow2Factor256 k)
            | _, _ => min (a.paramMulPow2 pv) (b.paramMulPow2 pv)
          min gab (c.paramMulPow2 pv)
      | _ => 1

def AmdSymExpr.additiveUniformInfo (pv : String) : AmdSymExpr → Bool × Bool × Bool
  | .const _ => (false, false, true)
  | .lane _ => (false, true, true)
  | .concrete arr => (false, !isUniform64 arr, true)
  | .param nm => (nm == pv, false, true)
  | .bin op a b =>
      let (ua, la, okA) := a.additiveUniformInfo pv
      let (ub, lb, okB) := b.additiveUniformInfo pv
      let u := ua || ub
      let l := la || lb
      let ok :=
        if !u || !l then true
        else match op with
          | .add | .sub | .subrev => okA && okB
          | .mul =>
              if !ub && !lb then okA
              else if !ua && !la then okB
              else false
          | .lshl => if !ub && !lb then okA else false
          | .lshlrev => if !ua && !la then okB else false
          | _ => false
      (u, l, ok)
  | .tri op a b c =>
      let (ua, la, okA) := a.additiveUniformInfo pv
      let (ub, lb, okB) := b.additiveUniformInfo pv
      let (uc, lc, okC) := c.additiveUniformInfo pv
      let u := ua || ub || uc
      let l := la || lb || lc
      let ok :=
        if !u || !l then true
        else match op with
          | .add3 => okA && okB && okC
          | .lshlAdd => (!ub && !lb) && okA && okC
          | .addLshl => (!uc && !lc) && okA && okB
          | .mad => okC && (if !ub && !lb then okA else if !ua && !la then okB else false)
          | _ => false
      (u, l, ok)

def AmdSymExpr.isAdditiveUniformInParam (pv : String) (e : AmdSymExpr) : Bool :=
  (e.additiveUniformInfo pv).2.2

/-- Exact structural bilinear polynomial `(c0, cL, cP, cLP)` over `Nat` representing
    `c0 + cL * lane + cP * p + cLP * lane * p` for AMDGPU symbolic expressions. Rejects
    every bitwise, shift-right, clamp, or nonlinear op so affine certificates can never be
    inferred from finite sample points. -/
private def AmdSymExpr.matchBilinLP (pv : String) : AmdSymExpr → Option (Nat × Nat × Nat × Nat)
  | .const c => some (c, 0, 0, 0)
  | .lane wOff => some (wOff, 1, 0, 0)
  | .concrete arr =>
      if arr.size == 64 then
        let a0 := arr[0]!.toNat
        let a1 := arr[1]!.toNat
        if a1 ≥ a0 then
          let st := a1 - a0
          if (List.range 64).all (fun i => arr[i]!.toNat == a0 + i * st) then
            some (a0, st, 0, 0)
          else none
        else none
      else none
  | .param nm => if nm == pv then some (0, 0, 1, 0) else none
  | .bin .add a b => do
      let (a0, aL, aP, aLP) ← a.matchBilinLP pv
      let (b0, bL, bP, bLP) ← b.matchBilinLP pv
      some (a0 + b0, aL + bL, aP + bP, aLP + bLP)
  | .bin .lshl a b =>
      match b.constValOpt with
      | some s =>
          if s ≤ 20 then do
            let (a0, aL, aP, aLP) ← a.matchBilinLP pv
            let f := 1 <<< s
            some (a0 * f, aL * f, aP * f, aLP * f)
          else none
      | none => none
  | .bin .lshlrev a b =>
      match a.constValOpt with
      | some s =>
          if s ≤ 20 then do
            let (b0, bL, bP, bLP) ← b.matchBilinLP pv
            let f := 1 <<< s
            some (b0 * f, bL * f, bP * f, bLP * f)
          else none
      | none => none
  | .bin .mul a b => do
      let (a0, aL, aP, aLP) ← a.matchBilinLP pv
      let (b0, bL, bP, bLP) ← b.matchBilinLP pv
      if aL == 0 && aP == 0 && aLP == 0 then
        some (a0 * b0, a0 * bL, a0 * bP, a0 * bLP)
      else if bL == 0 && bP == 0 && bLP == 0 then
        some (a0 * b0, aL * b0, aP * b0, aLP * b0)
      else if aP == 0 && aLP == 0 && bL == 0 && bLP == 0 then
        some (a0 * b0, aL * b0, a0 * bP, aL * bP)
      else if aL == 0 && aLP == 0 && bP == 0 && bLP == 0 then
        some (a0 * b0, a0 * bL, aP * b0, aP * bL)
      else none
  | .tri .lshlAdd a b c =>
      match b.constValOpt with
      | some s =>
          if s ≤ 20 then do
            let (a0, aL, aP, aLP) ← a.matchBilinLP pv
            let (c0, cL, cP, cLP) ← c.matchBilinLP pv
            let f := 1 <<< s
            some (a0 * f + c0, aL * f + cL, aP * f + cP, aLP * f + cLP)
          else none
      | none => none
  | .tri .addLshl a b c =>
      match c.constValOpt with
      | some s =>
          if s ≤ 20 then do
            let (a0, aL, aP, aLP) ← a.matchBilinLP pv
            let (b0, bL, bP, bLP) ← b.matchBilinLP pv
            let f := 1 <<< s
            some ((a0 + b0) * f, (aL + bL) * f, (aP + bP) * f, (aLP + bLP) * f)
          else none
      | none => none
  | .tri .add3 a b c => do
      let (a0, aL, aP, aLP) ← a.matchBilinLP pv
      let (b0, bL, bP, bLP) ← b.matchBilinLP pv
      let (c0, cL, cP, cLP) ← c.matchBilinLP pv
      some (a0 + b0 + c0, aL + bL + cL, aP + bP + cP, aLP + bLP + cLP)
  | .tri .mad a b c => do
      let (a0, aL, aP, aLP) ← a.matchBilinLP pv
      let (b0, bL, bP, bLP) ← b.matchBilinLP pv
      let (c0, cL, cP, cLP) ← c.matchBilinLP pv
      let (p0, pL, pP, pLP) ←
        if aL == 0 && aP == 0 && aLP == 0 then
          some (a0 * b0, a0 * bL, a0 * bP, a0 * bLP)
        else if bL == 0 && bP == 0 && bLP == 0 then
          some (a0 * b0, aL * b0, aP * b0, aLP * b0)
        else if aP == 0 && aLP == 0 && bL == 0 && bLP == 0 then
          some (a0 * b0, aL * b0, a0 * bP, aL * bP)
        else if aL == 0 && aLP == 0 && bP == 0 && bLP == 0 then
          some (a0 * b0, a0 * bL, aP * b0, aP * bL)
        else none
      some (p0 + c0, pL + cL, pP + cP, pLP + cLP)
  | _ => none

/-- Structurally recognize an exact affine column-stride expression `(base + o0) + lane * (pv * sc)`
    (`sc > 0`, `cL = 0`, `cP = 0`) without finite sampling. -/
def AmdSymExpr.matchExactAffineCol? (pv : String) (o0 : Nat) (e : AmdSymExpr) : Option (Nat × Nat) :=
  match e.matchBilinLP pv with
  | some (c0, 0, 0, cLP) =>
      let base := c0 + o0
      if cLP > 0 && base < 0x80000000 && cLP < 0x100000 then some (base, cLP) else none
  | _ => none

def AmdSymExpr.paramVars? (e : AmdSymExpr) : Option (List String) :=
  let rec go (x : AmdSymExpr) (acc : List String) : Option (List String) :=
    match x with
    | .const _ | .lane _ | .concrete _ => some acc
    | .param nm =>
        if acc.contains nm then some acc
        else if acc.length < 2 then some (acc ++ [nm])
        else none
    | .bin _ a b => (go a acc).bind (go b)
    | .tri _ a b c => ((go a acc).bind (go b)).bind (go c)
  match go e [] with
  | some vs => if vs.isEmpty then none else some vs
  | none => none

def AmdSymExpr.evalWithParam2 (e : AmdSymExpr) (pv1 pv2 : String) (p1Val p2Val lane : Nat) : UInt32 :=
  match e with
  | .const v => UInt32.ofNat v
  | .lane wOff => UInt32.ofNat (wOff + lane)
  | .concrete arr => if h : lane < arr.size then arr[lane] else 0
  | .param nm =>
      if nm == pv1 then UInt32.ofNat p1Val
      else if nm == pv2 then UInt32.ofNat p2Val
      else 0
  | .bin op a b => evalAmdBinOp op (a.evalWithParam2 pv1 pv2 p1Val p2Val lane) (b.evalWithParam2 pv1 pv2 p1Val p2Val lane)
  | .tri op a b c =>
      evalAmdTriOp op
        (a.evalWithParam2 pv1 pv2 p1Val p2Val lane)
        (b.evalWithParam2 pv1 pv2 p1Val p2Val lane)
        (c.evalWithParam2 pv1 pv2 p1Val p2Val lane)

def AmdSymExpr.evalWithParam (e : AmdSymExpr) (pVal lane : Nat) : UInt32 :=
  match e with
  | .const v => UInt32.ofNat v
  | .lane wOff => UInt32.ofNat (wOff + lane)
  | .concrete arr => if h : lane < arr.size then arr[lane] else 0
  | .param _ => UInt32.ofNat pVal
  | .bin op a b => evalAmdBinOp op (a.evalWithParam pVal lane) (b.evalWithParam pVal lane)
  | .tri op a b c =>
      evalAmdTriOp op (a.evalWithParam pVal lane) (b.evalWithParam pVal lane) (c.evalWithParam pVal lane)

def parseKernargLoad? (raw : String) : Option (AmdRegRange × String) :=
  let clean := stripCommentsAndObjdump raw
  if clean.isEmpty || clean.endsWith ":" || clean.startsWith "." then none
  else
    let (opRaw, opsTail) := splitFirstWs clean
    let op := stripEncSuffix opRaw.toLower
    if op == "s_load_dword" || op == "s_load_dwordx2" || op == "s_load_dwordx4" || op == "s_load_dwordx8" ||
       op == "s_load_b32" || op == "s_load_b64" || op == "s_load_b128" || op == "s_load_b256" then
      let ops := splitOperands opsTail
      match ops[0]?.bind parseRegRange?, ops[2]? with
      | some rng, some offTok =>
          let offClean := (splitFirstWs (trimStr offTok)).1
          if offClean.isEmpty then none
          else some (rng, "kernarg_" ++ offClean)
      | _, _ => none
    else none

inductive M0Update where
  | mov (src : String)
  | bin (op : AmdBinOp) (a b : String)
  | readfirstlane (src : String)
  | unknown

def parseM0Update? (raw : String) : Option M0Update :=
  let clean := stripCommentsAndObjdump raw
  if clean.isEmpty || clean.endsWith ":" || clean.startsWith "." then none
  else
    let (opRaw, opsTail) := splitFirstWs clean
    let op := stripEncSuffix opRaw.toLower
    let ops := splitOperands opsTail
    match ops with
    | d :: rest =>
        if trimStr d != "m0" then none
        else if op == "s_mov_b32" || op == "s_movk_i32" then
          match rest with | s :: _ => some (.mov (trimStr s)) | _ => some .unknown
        else if op == "v_readfirstlane_b32" then
          match rest with | s :: _ => some (.readfirstlane (trimStr s)) | _ => some .unknown
        else if op == "s_add_u32" || op == "s_add_i32" || op == "s_addk_i32" then
          match rest with
          | [a, b] => some (.bin .add (trimStr a) (trimStr b))
          | [imm]  => some (.bin .add "m0" (trimStr imm))
          | _      => some .unknown
        else if op == "s_sub_u32" || op == "s_sub_i32" then
          match rest with
          | [a, b] => some (.bin .sub (trimStr a) (trimStr b))
          | _      => some .unknown
        else if op == "s_and_b32" then
          match rest with | [a, b] => some (.bin .band (trimStr a) (trimStr b)) | _ => some .unknown
        else if op == "s_or_b32" then
          match rest with | [a, b] => some (.bin .bor (trimStr a) (trimStr b)) | _ => some .unknown
        else if op == "s_xor_b32" then
          match rest with | [a, b] => some (.bin .bxor (trimStr a) (trimStr b)) | _ => some .unknown
        else if op == "s_lshl_b32" then
          match rest with | [a, b] => some (.bin .lshl (trimStr a) (trimStr b)) | _ => some .unknown
        else if op == "s_lshr_b32" then
          match rest with | [a, b] => some (.bin .lshr (trimStr a) (trimStr b)) | _ => some .unknown
        else some .unknown
    | [] => none

def directLdsWidthOf (op : String) : AmdLdsWidth × Nat :=
  let s := op.toLower
  if hasSubstr s "dwordx4" || hasSubstr s "b128" then (.b128, 16)
  else if hasSubstr s "dwordx3" || hasSubstr s "b96" then (.b96, 12)
  else if hasSubstr s "dwordx2" || hasSubstr s "b64" then (.b64, 8)
  else if hasSubstr s "dword" || hasSubstr s "b32" then (.b32, 4)
  else if hasSubstr s "short" || hasSubstr s "u16" || hasSubstr s "i16" || hasSubstr s "b16" then (.b16, 2)
  else if hasSubstr s "byte" || hasSubstr s "u8" || hasSubstr s "i8" || hasSubstr s "b8" then (.b8, 1)
  else (.b32, 4)

def parseDirectLdsInfo? (raw : String) : Option (String × AmdLdsWidth × Nat × Nat) :=
  let clean := stripCommentsAndObjdump raw
  if clean.isEmpty || clean.endsWith ":" || clean.startsWith "." then none
  else
    let (opRaw, opsTail) := splitFirstWs clean
    let op := stripEncSuffix opRaw.toLower
    let isBufLds :=
      op.startsWith "buffer_load_" &&
      (opsTail.splitOn " ").any (fun t => let tt := stripTrailComma t; tt == "lds" || tt.endsWith ",lds")
    let isGlobLds := op.startsWith "global_load_lds_"
    if isBufLds || isGlobLds then
      let (w, eb) := directLdsWidthOf op
      let (off, _, _, _) := extractModifiersAndClean opsTail
      some (op, w, eb, off)
    else none

def isBarrierLine (raw : String) : Bool :=
  let clean := stripCommentsAndObjdump raw
  if clean.isEmpty || clean.endsWith ":" || clean.startsWith "." then false
  else
    let (opRaw, _) := splitFirstWs clean
    let op := stripEncSuffix opRaw.toLower
    op == "s_barrier" || op.startsWith "s_barrier_wait"

def isUnknownDsWriteLine (raw : String) (ins : AmdInstr) : Bool :=
  match ins with
  | .dsMem _ _ _ _ _ _ | .laneShuffle _ _ _ _ _ | .permlaneSwap _ _ _ => false
  | _ =>
    let clean := stripCommentsAndObjdump raw
    if clean.isEmpty || clean.endsWith ":" || clean.startsWith "." then false
    else
      let (opRaw, _) := splitFirstWs clean
      let op := stripEncSuffix opRaw.toLower
      op.startsWith "ds_" &&
      !(op.startsWith "ds_read" || op.startsWith "ds_load" ||
        op.startsWith "ds_swizzle" || op.startsWith "ds_permute" ||
        op.startsWith "ds_bpermute" || op.startsWith "ds_nop")

def isUnmodeledLdsOrFlatLine (raw : String) (ins : AmdInstr) : Bool :=
  match ins with
  | .dsMem _ _ _ _ _ _ | .laneShuffle _ _ _ _ _ | .permlaneSwap _ _ _ => false
  | _ =>
    let clean := stripCommentsAndObjdump raw
    if clean.isEmpty || clean.endsWith ":" || clean.startsWith "." then false
    else
      let (opRaw, _) := splitFirstWs clean
      let op := stripEncSuffix opRaw.toLower
      if op == "ds_nop" then false
      else if op.startsWith "ds_" then true
      else if op.startsWith "flat_load_" || op.startsWith "flat_store_" || op.startsWith "flat_atomic_" then true
      else false

/-- Parse a `path:line[:col]` frame extracted from a DWARF `.loc` inline comment
    (e.g. `kimi_sparse_mla_gluon.py:446:22` or `/abs/path/kernel.py:120`). -/
def parseInlineLocFrame? (raw : String) : Option (String × Nat) :=
  let beforeClose :=
    match raw.splitOn "]" with
    | h :: _ => h
    | [] => raw
  let s := trimStr beforeClose
  if s.isEmpty then none
  else
    let parts := s.splitOn ":"
    let rev := parts.reverse
    match rev with
    | colTok :: lineTok :: f0 :: restRev =>
        match colTok.toNat?, lineTok.toNat? with
        | some _, some lnum =>
            let fpath := trimStr (String.intercalate ":" (f0 :: restRev).reverse)
            if fpath.isEmpty then none else some (fpath, lnum)
        | some lnum, none =>
            let fpath := trimStr (String.intercalate ":" (lineTok :: f0 :: restRev).reverse)
            if fpath.isEmpty then none else some (fpath, lnum)
        | none, some lnum =>
            let fpath := trimStr (String.intercalate ":" (f0 :: restRev).reverse)
            if fpath.isEmpty then none else some (fpath, lnum)
        | none, none => none
    | [lineTok, fpathRaw] =>
        match lineTok.toNat? with
        | some lnum =>
            let fpath := trimStr fpathRaw
            if fpath.isEmpty then none else some (fpath, lnum)
        | none => none
    | _ => none

/-- Extract inline callsite frames from a `.loc` line's trailing comment, e.g.
    `.loc 1 293 12 ; triton/language/standard.py:293:12 @[ kimi_sparse_mla_gluon.py:446:22 ]`.
    Returns `(primaryFileId, primaryLine, inlineFramesInnermostFirst)`. -/
def parseDwarfLoc? (raw : String) : Option (Nat × Nat × List (String × Nat)) :=
  let ln := trimStr (stripCommentsAndObjdump raw)
  if ln.startsWith ".loc" then
    let (_, rest) := splitFirstWs ln
    let (fTok, rest2) := splitFirstWs rest
    let (lTok, _) := splitFirstWs rest2
    match fTok.toNat?, lTok.toNat? with
    | some fid, some lnum =>
        let inlineFrames : List (String × Nat) :=
          match raw.splitOn "@[" with
          | [] | [_] => []
          | _ :: tailParts =>
              tailParts.filterMap parseInlineLocFrame?
        some (fid, lnum, inlineFrames)
    | _, _ => none
  else none

def parseDwarfFileTable (lines : Array String) : Std.HashMap Nat String := Id.run do
  let mut tbl : Std.HashMap Nat String := {}
  for raw in lines do
    if firstNonWsByte raw != 46 then continue
    let ln := trimStr raw
    if ln.startsWith ".file" then
      let (_, rest) := splitFirstWs ln
      let (idTok, afterId) := splitFirstWs rest
      if let some fid := idTok.toNat? then
        let qStrs := extractQuotedStrings afterId
        match qStrs with
        | [path] =>
            tbl := tbl.insert fid path
        | dir :: fname :: _ =>
            let full :=
              if dir.isEmpty || fname.startsWith "/" then fname
              else if dir.endsWith "/" then dir ++ fname
              else dir ++ "/" ++ fname
            tbl := tbl.insert fid full
        | [] => pure ()
  return tbl

def amdRegKey (r : AmdReg) : Nat :=
  match r.kind with
  | .vgpr => r.idx
  | .sgpr => 1000 + r.idx

structure LoopAnalysis where
  depths    : Array Nat
  loopTails : Std.HashMap Nat Nat
  regIvs    : Array (Nat × Nat × Nat × Nat)  -- (hdr, tail, regKey, stride)
  m0Ivs     : Array (Nat × Nat × Nat)        -- (hdr, tail, stride)
  blkStart  : Array Nat := #[]
  blkEnd    : Array Nat := #[]
  pcToBb    : Array Nat := #[]
  succs     : Array (Array Nat) := #[]
  preds     : Array (Array Nat) := #[]
  loopHdrs  : Std.HashMap Nat (Array Nat) := {}

/-- Parse exact ELF byte address from an `llvm-objdump -d` comment (`// 00000004FA7C: ...`). -/
def parseObjdumpByteAddr? (rawLine : String) : Option Nat :=
  match rawLine.splitOn "//" with
  | _ :: rest :: _ =>
      let tail := trimStr rest
      match tail.splitOn ":" with
      | hexTok :: _ :: _ =>
          let h := trimStr hexTok
          if h.isEmpty then none
          else
            let hClean := if h.startsWith "0x" || h.startsWith "0X" then h else "0x" ++ h
            parseNatHexOrDec? hClean
      | _ => none
  | _ => none

/-- Parse a relative AMDGPU `s_branch` / `s_cbranch_*` `simm16` dword offset (`-42`, `65494`, `0xffd6`). -/
def parseRelBranchSimm16? (tgt : String) : Option Int :=
  let t := trimStr tgt
  if t.isEmpty then none
  else if t.startsWith "-" then
    (parseNatHexOrDec? (t.drop 1).toString).map (fun n => -(Int.ofNat n))
  else
    match parseNatHexOrDec? t with
    | some u =>
        if u ≥ 32768 && u < 65536 then some (Int.ofNat u - 65536)
        else if u < 32768 then some (Int.ofNat u)
        else none
    | none => none

def isBackwardRelBranch (tgt : String) : Bool :=
  match parseRelBranchSimm16? tgt with
  | some simm => simm < 0
  | none => false

def computeLoopAnalysis (instrs : Array AmdInstr) (lines : Array String) : LoopAnalysis := Id.run do
  let n := instrs.size
  if n == 0 then return { depths := #[], loopTails := {}, regIvs := #[], m0Ivs := #[] }
  let mut lblPc : Std.HashMap String Nat := {}
  let mut addrToPc : Std.HashMap Nat Nat := {}
  let mut pcToAddr : Array (Option Nat) := Array.replicate n none
  for pc in [0:n] do
    match instrs[pc]! with
    | .label nm => lblPc := lblPc.insert nm pc
    | _ => pure ()
    if pc < lines.size then
      if let some bAddr := parseObjdumpByteAddr? lines[pc]! then
        addrToPc := addrToPc.insert bAddr pc
        pcToAddr := pcToAddr.set! pc (some bAddr)
  let resolveAmdBranchTgt? (pc : Nat) (tgt : String) : Option Nat :=
    match lblPc[tgt]? with
    | some tpc => some tpc
    | none =>
        match parseRelBranchSimm16? tgt with
        | some simm =>
            match pcToAddr[pc]! with
            | some curAddr =>
                let tgtAddr : Int := Int.ofNat curAddr + 4 + 4 * simm
                if tgtAddr ≥ 0 then addrToPc[tgtAddr.toNat]? else none
            | none =>
                if simm < 0 then
                  let backSteps := (-simm).toNat
                  some (if backSteps ≤ pc then pc - backSteps else 0)
                else
                  let fwd := pc + 1 + simm.toNat
                  if fwd < n then some fwd else none
        | none => none
  let isAmdEndLine (pc : Nat) : Bool :=
    if pc < lines.size then fastHasSub lines[pc]!.toLower "s_endpgm" else false
  let isAmdCondBranch (pc : Nat) : Bool :=
    if pc < lines.size then fastHasSub lines[pc]!.toLower "s_cbranch" else true
  -- Build AMDGPU basic-block CFG for exact dominator natural-loop detection
  let mut isLeader := Array.replicate n false
  isLeader := isLeader.set! 0 true
  for pc in [0:n] do
    match instrs[pc]! with
    | .label _ => isLeader := isLeader.set! pc true
    | .branch tgt =>
        if let some tpc := resolveAmdBranchTgt? pc tgt then
          if tpc < n then isLeader := isLeader.set! tpc true
        if pc + 1 < n then isLeader := isLeader.set! (pc + 1) true
    | _ =>
        if isAmdEndLine pc && pc + 1 < n then
          isLeader := isLeader.set! (pc + 1) true
  let mut blkStart : Array Nat := #[]
  let mut blkEnd : Array Nat := #[]
  let mut pcToBb := Array.replicate n 0
  let mut curStart := 0
  for pc in [0:n] do
    if pc > curStart && isLeader[pc]! then
      let bIdx := blkStart.size
      blkStart := blkStart.push curStart
      blkEnd := blkEnd.push pc
      for p in [curStart:pc] do pcToBb := pcToBb.set! p bIdx
      curStart := pc
  let lastIdx := blkStart.size
  blkStart := blkStart.push curStart
  blkEnd := blkEnd.push n
  for p in [curStart:n] do pcToBb := pcToBb.set! p lastIdx
  let numBbs := blkStart.size
  let mut succs : Array (Array Nat) := Array.replicate numBbs #[]
  for bi in [0:numBbs] do
    let en := blkEnd[bi]!
    let mut s : Array Nat := #[]
    if en > blkStart[bi]! then
      let lastPc := en - 1
      match instrs[lastPc]! with
      | .branch tgt =>
          if let some tpc := resolveAmdBranchTgt? lastPc tgt then
            if tpc < n then
              let tbb := pcToBb[tpc]!
              if !s.contains tbb then s := s.push tbb
          if isAmdCondBranch lastPc && bi + 1 < numBbs then
            if !s.contains (bi + 1) then s := s.push (bi + 1)
      | _ =>
          if !isAmdEndLine lastPc && bi + 1 < numBbs then
            s := s.push (bi + 1)
    succs := succs.set! bi s
  let (_, loopHdrs, bbLoopDepth) := computeNaturalLoops succs
  let mut depths := Array.replicate n 0
  for pc in [0:n] do
    let bb := pcToBb[pc]!
    if bb < bbLoopDepth.size then
      depths := depths.set! pc bbLoopDepth[bb]!
  let mut loopTails : Std.HashMap Nat Nat := {}
  for (hdrBb, backBbs) in loopHdrs.toList do
    if hdrBb < numBbs then
      let hdrPc := blkStart[hdrBb]!
      let mut maxTail := hdrPc
      for bb in backBbs do
        if bb < numBbs && blkEnd[bb]! > 0 then
          maxTail := max maxTail (blkEnd[bb]! - 1)
      loopTails := loopTails.insert hdrPc maxTail
  let loops := loopTails.toList
  let mut regIvs : Array (Nat × Nat × Nat × Nat) := #[]
  let mut m0Ivs : Array (Nat × Nat × Nat) := #[]
  for (hdr, tail) in loops do
    let hi := min (tail + 1) n
    for j in [hdr : hi] do
      if depths[j]! == 0 then continue
      match instrs[j]! with
      | .binOp .add dst a b =>
          match a, b with
          | .reg r, .lit c =>
              if r == dst && c.toNat > 0 then regIvs := regIvs.push (hdr, tail, amdRegKey dst, c.toNat)
          | .lit c, .reg r =>
              if r == dst && c.toNat > 0 then regIvs := regIvs.push (hdr, tail, amdRegKey dst, c.toNat)
          | _, _ => pure ()
      | .binOp .sub dst a b =>
          match a, b with
          | .reg r, .lit c =>
              if r == dst && c.toNat > 0 then
                let s := (256 - (c.toNat % 256)) % 256
                if s > 0 then regIvs := regIvs.push (hdr, tail, amdRegKey dst, s)
          | _, _ => pure ()
      | _ => pure ()
      if j < lines.size && fastHasSub lines[j]! "m0" then
        match parseM0Update? lines[j]! with
        | some (.bin .add a b) =>
            if a == "m0" then
              if let some c := parseUInt32Lit? b then
                if c.toNat > 0 then m0Ivs := m0Ivs.push (hdr, tail, c.toNat)
            else if b == "m0" then
              if let some c := parseUInt32Lit? a then
                if c.toNat > 0 then m0Ivs := m0Ivs.push (hdr, tail, c.toNat)
        | _ => pure ()
  let mut preds : Array (Array Nat) := Array.replicate numBbs #[]
  for u in [0:numBbs] do
    for v in succs[u]! do
      if v < numBbs && !(preds[v]!.contains u) then
        preds := preds.set! v (preds[v]!.push u)
  return {
    depths := depths,
    loopTails := loopTails,
    regIvs := regIvs,
    m0Ivs := m0Ivs,
    blkStart := blkStart,
    blkEnd := blkEnd,
    pcToBb := pcToBb,
    succs := succs,
    preds := preds,
    loopHdrs := loopHdrs
  }

def mergeIvList (xs ys : List (Nat × Nat)) : List (Nat × Nat) :=
  ys.foldl (fun acc (hdr, st) =>
    if st == 0 then acc
    else if acc.any (fun p => p.1 == hdr && p.2 == st) then acc
    else acc ++ [(hdr, st)]) xs

def scaleIvList (xs : List (Nat × Nat)) (factor : Nat) : List (Nat × Nat) :=
  if factor == 0 then []
  else xs.map (fun (hdr, st) => (hdr, st * factor))

def scaleStage (st? : Option (Nat × Nat)) (factor : Nat) : Option (Nat × Nat) :=
  if factor == 0 then none
  else st?.map (fun (n, s) => (n, s * factor))

def isStageMask (v : Nat) : Bool :=
  v == 1 || v == 3 || v == 7 || v == 15

def checkLdsAddrsBounds (ldsBytes execMask elemBytes : Nat)
    (addrFn : Fin 64 → Nat) : Bool × Option Nat := Id.run do
  if ldsBytes == 0 then return (true, none)
  let mut ok := true
  let mut maxEnd : Nat := 0
  for i in [0:64] do
    if h : i < 64 then
      if execMask.testBit i then
        let a := addrFn ⟨i, h⟩
        let wrap := ldsBytes < 0x10000000 && a ≥ 0x80000000
        let endByte := a + elemBytes
        if wrap || endByte > ldsBytes then
          ok := false
          if endByte > maxEnd then maxEnd := endByte
  return (ok, if ok then none else some maxEnd)

def markWordsWritten (written : Array Bool) (execMask elemBytes : Nat)
    (addrFn : Fin 64 → Nat) : Array Bool := Id.run do
  if written.size == 0 then return written
  let mut w := written
  let eb := max 1 elemBytes
  for i in [0:64] do
    if h : i < 64 then
      if execMask.testBit i then
        let a := addrFn ⟨i, h⟩
        if a < 0x80000000 then
          let wLo := a / 4
          let wHi := (a + eb - 1) / 4
          if wLo < w.size then
            let hiClamped := min wHi (w.size - 1)
            for wi in [wLo : hiClamped + 1] do
              w := w.set! wi true
  return w

def checkWordsWritten (written : Array Bool) (execMask elemBytes : Nat)
    (addrFn : Fin 64 → Nat) : Bool := Id.run do
  if written.size == 0 then return true
  let eb := max 1 elemBytes
  for i in [0:64] do
    if h : i < 64 then
      if execMask.testBit i then
        let a := addrFn ⟨i, h⟩
        if a < 0x80000000 then
          let wLo := a / 4
          let wHi := (a + eb - 1) / 4
          if wLo < written.size then
            let hiClamped := min wHi (written.size - 1)
            for wi in [wLo : hiClamped + 1] do
              if !written[wi]! then return false
  return true

/-- Hardware LDS alignment requirement on AMD CDNA3/CDNA4 (GCN/CDNA ISA):
    `b8` requires 1B, `b16` requires 2B, and all 32/64/96/128-bit LDS ops require 4B (dword) alignment. -/
def widthAlign : AmdLdsWidth → Nat
  | .b8 => 1 | .b16 => 2 | .b32 => 4 | .b64 => 4 | .b96 => 4 | .b128 => 4

def amdWidthStr : AmdLdsWidth → String
  | .b8 => "b8" | .b16 => "b16" | .b32 => "b32" | .b64 => "b64" | .b96 => "b96" | .b128 => "b128"

def amdArchStr : AmdGpuArch → String
  | .cdna3 => "cdna3" | .cdna4 => "cdna4"

def fastDistinctCacheLines (lineBytes : Nat) (addrs : Array Nat) (elemBytes : Nat) : Nat := Id.run do
  let lb := max 1 lineBytes
  let eb := max 1 elemBytes
  let mut seen : List Nat := []
  for a in addrs do
    let lo := a / lb
    let hi := (a + eb - 1) / lb
    for cl in [lo : hi + 1] do
      if !seen.contains cl then seen := cl :: seen
  return seen.length

def fmtCertReg (r : AmdReg) : String :=
  let k := match r.kind with | .vgpr => ".vgpr" | .sgpr => ".sgpr"
  s!"⟨{k}, {r.idx}⟩"

def fmtCertRange (rng : AmdRegRange) : String :=
  let k := match rng.kind with | .vgpr => ".vgpr" | .sgpr => ".sgpr"
  s!"⟨{k}, {rng.lo}, {rng.hi}⟩"

def fmtCertOp : AmdOperand → String
  | .reg r    => s!"(.reg {fmtCertReg r})"
  | .lit v    => s!"(.lit {v.toNat})"
  | .execHalf => ".execHalf"
  | .unknown  => ".unknown"

def fmtCertBinOp : AmdBinOp → String
  | .lshl => ".lshl" | .lshlrev => ".lshlrev"
  | .lshr => ".lshr" | .lshrrev => ".lshrrev"
  | .band => ".band" | .bor => ".bor" | .bxor => ".bxor"
  | .add  => ".add"  | .sub => ".sub" | .subrev => ".subrev" | .mul => ".mul"
  | .minU => ".minU" | .minS => ".minS" | .maxU => ".maxU" | .maxS => ".maxS"
  | .mulHiU => ".mulHiU" | .mulHiS => ".mulHiS"
  | .ashr => ".ashr" | .ashrrev => ".ashrrev"
  | .bcnt => ".bcnt" | .bfrev => ".bfrev" | .clz => ".clz" | .ctz => ".ctz"
  | .bnot => ".bnot" | .absS => ".absS"

def fmtCertTriOp : AmdTriOp → String
  | .lshlAdd => ".lshlAdd" | .addLshl => ".addLshl" | .lshlOr => ".lshlOr"
  | .andOr   => ".andOr"   | .or3     => ".or3"     | .add3   => ".add3"
  | .mad     => ".mad"     | .bfi     => ".bfi"     | .bfe    => ".bfe"
  | .alignbit => ".alignbit" | .perm => ".perm"
  | .med3U => ".med3U" | .med3S => ".med3S" | .addc => ".addc"

def fmtCertWidth : AmdLdsWidth → String
  | .b8 => ".b8" | .b16 => ".b16" | .b32 => ".b32"
  | .b64 => ".b64" | .b96 => ".b96" | .b128 => ".b128"

def fmtCertOptRange : Option AmdRegRange → String
  | none => "none"
  | some rng => s!"(some {fmtCertRange rng})"

def fmtCertNatList (xs : List Nat) : String :=
  "[" ++ String.intercalate ", " (xs.map toString) ++ "]"

def regInArrayBounds (r : AmdReg) : Bool :=
  match r.kind with
  | .vgpr => r.idx < 256
  | .sgpr => r.idx < 128

def activeSweepParams (ivList : List (Nat × Nat)) (stage? : Option (Nat × Nat)) :
    (Nat × Nat × Nat × Nat × List Nat × Option Nat) :=
  let strides := ivList.foldl (fun acc (_, st) =>
    if st > 0 && !acc.contains st then acc ++ [st] else acc) []
  let s1 := match strides with | a :: _ => a | [] => 0
  let s2 := match strides with | _ :: b :: _ => b | _ => 0
  let (stN, stStride, stMod?) :=
    match stage? with
    | some (n, ss) => if n > 1 && ss > 0 then (n, ss, some n) else (1, 0, none)
    | none => (1, 0, none)
  (s1, s2, stN, stStride, strides, stMod?)

def boundedSweepTriples (s1 s2 stN : Nat) : (Nat × Nat × Nat) :=
  let rawP1 := if s1 == 0 then 1 else amdPeriod256 s1
  let rawP2 := if s2 == 0 then 1 else amdPeriod256 s2
  let p1 := min rawP1 16
  let p2 := min rawP2 (max 1 (64 / p1))
  let stLim := min (max 1 stN) (max 1 (64 / (p1 * p2)))
  (p1, p2, stLim)

def boundedMultiIvDeltas (ivStrides : List Nat) (stN stStride : Nat) : List Nat := Id.run do
  if ivStrides.length ≤ 2 then
    let s1 := match ivStrides with | a :: _ => a | [] => 0
    let s2 := match ivStrides with | _ :: b :: _ => b | _ => 0
    let (p1, p2, stLim) := boundedSweepTriples s1 s2 stN
    let mut out : Array Nat := #[]
    for r1 in [0:p1] do
      for r2 in [0:p2] do
        for st in [0:stLim] do
          out := out.push (r1 * s1 + r2 * s2 + st * stStride)
    return out.toList
  let maxTuples : Nat := 512
  let effStN := max 1 stN
  let fullProd :=
    ivStrides.foldl (fun acc s =>
      let p := if s == 0 then 1 else amdPeriod256 s
      min (maxTuples + 1) (acc * p)) 1
  let totalProd := min (maxTuples + 1) (fullProd * effStN)
  let numDims := ivStrides.length + (if effStN > 1 then 1 else 0)
  let perDimCap :=
    if totalProd ≤ maxTuples then maxTuples
    else if numDims ≤ 3 then 8
    else if numDims == 4 then 4
    else if numDims ≤ 6 then 3
    else 2
  let mut acc : Array Nat := #[0]
  for s in ivStrides do
    let rawP := if s == 0 then 1 else amdPeriod256 s
    let budget := max 1 (maxTuples / max 1 acc.size)
    let p := min rawP (min perDimCap budget)
    if p > 1 then
      let mut next : Array Nat := #[]
      for d in acc do
        for r in [0:p] do
          next := next.push (d + r * s)
      acc := next
  if effStN > 1 && stStride > 0 then
    let budget := max 1 (maxTuples / max 1 acc.size)
    let stLim := min effStN (min perDimCap budget)
    if stLim > 1 then
      let mut next : Array Nat := #[]
      for d in acc do
        for st in [0:stLim] do
          next := next.push (d + st * stStride)
      acc := next
  return acc.toList

/-- Parse a single AMDGPU register name (`"s4"` → `some ⟨.sgpr, 4⟩`, `"v1"` → `some ⟨.vgpr, 1⟩`). -/
def parseRegName? (nm : String) : Option AmdReg :=
  let t := (trimStr nm).toLower
  if t.startsWith "s" then
    match (t.drop 1).toString.toNat? with
    | some idx => some ⟨.sgpr, idx⟩
    | none => none
  else if t.startsWith "v" then
    match (t.drop 1).toString.toNat? with
    | some idx => some ⟨.vgpr, idx⟩
    | none => none
  else none

def parseScalarCmp? (rawLine : String) : Option (String × AmdOperand × AmdOperand) :=
  let ln := trimStr (stripCommentsAndObjdump rawLine)
  if ln.isEmpty || ln.startsWith "." || ln.endsWith ":" then none
  else
    let (op0, rest) := splitFirstWs ln
    let op := op0.toLower
    if op.startsWith "s_cmp_" then
      let ops := splitOperands rest
      match ops[0]?, ops[1]? with
      | some a, some b => some (op, parseOperand a, parseOperand b)
      | _, _ => none
    else none

def evalScalarCmp32 (op : String) (a b : UInt32) : Option Bool :=
  let asI : Int := if a.toNat ≥ 0x80000000 then Int.ofNat a.toNat - 0x100000000 else Int.ofNat a.toNat
  let bsI : Int := if b.toNat ≥ 0x80000000 then Int.ofNat b.toNat - 0x100000000 else Int.ofNat b.toNat
  if op == "s_cmp_eq_u32" || op == "s_cmp_eq_i32" then some (a == b)
  else if op == "s_cmp_lg_u32" || op == "s_cmp_lg_i32" then some (a != b)
  else if op == "s_cmp_gt_u32" then some (a.toNat > b.toNat)
  else if op == "s_cmp_ge_u32" then some (a.toNat ≥ b.toNat)
  else if op == "s_cmp_lt_u32" then some (a.toNat < b.toNat)
  else if op == "s_cmp_le_u32" then some (a.toNat ≤ b.toNat)
  else if op == "s_cmp_gt_i32" then some (asI > bsI)
  else if op == "s_cmp_ge_i32" then some (asI ≥ bsI)
  else if op == "s_cmp_lt_i32" then some (asI < bsI)
  else if op == "s_cmp_le_i32" then some (asI ≤ bsI)
  else none

def isScalarAluClobberingScc (rawLine : String) : Bool :=
  let ln := trimStr (stripCommentsAndObjdump rawLine)
  let (op0, _) := splitFirstWs ln
  let op := op0.toLower
  op.startsWith "s_add" || op.startsWith "s_sub" || op.startsWith "s_and" ||
  op.startsWith "s_or" || op.startsWith "s_xor" || op.startsWith "s_lsh" ||
  op.startsWith "s_ash" || op.startsWith "s_min" || op.startsWith "s_max" ||
  op.startsWith "s_abs" || op.startsWith "s_not" || op.startsWith "s_bitcmp" ||
  op.startsWith "s_cmpk_"

structure AmdJoinSnap where
  vregs      : Array (Option (Array UInt32))
  sregs      : Array (Option (Array UInt32))
  vAligned   : Array Bool
  sAligned   : Array Bool
  vIvStrides : Array (List (Nat × Nat))
  sIvStrides : Array (List (Nat × Nat))
  vStage     : Array (Option (Nat × Nat))
  sStage     : Array (Option (Nat × Nat))
  execMask   : Nat
  sgprMasks  : Std.HashMap String Nat
  savedExec  : Std.HashMap String Nat
  laneSpills : Std.HashMap (Nat × Nat) UInt32 := {}
  scc?       : Option Bool := none
  vSym       : Array (Option (AmdSymExpr × Nat)) := #[]
  sSym       : Array (Option (AmdSymExpr × Nat)) := #[]
  vVer       : Array UInt64 := #[]
  sVer       : Array UInt64 := #[]

def joinSymArrays (snaps : Array (Array (Option (AmdSymExpr × Nat)))) (sz : Nat) :
    Array (Option (AmdSymExpr × Nat)) := Id.run do
  if snaps.isEmpty || snaps.all (·.isEmpty) then return #[]
  let mut out : Array (Option (AmdSymExpr × Nat)) := Array.replicate sz none
  for i in [0:sz] do
    let first? : Option (AmdSymExpr × Nat) :=
      if i < snaps[0]!.size then snaps[0]![i]! else none
    match first? with
    | none => pure ()
    | some e0 =>
        let allEq := snaps.all fun a => (if i < a.size then a[i]! else none) == some e0
        if allEq then out := out.set! i (some e0)
  return out

def alistToMap (xs : List (String × Nat)) : Std.HashMap String Nat :=
  xs.foldl (fun m (k, v) => m.insert k v) {}

def mapToAlist (m : Std.HashMap String Nat) : List (String × Nat) :=
  m.toList

def joinRegArrays
    (snaps : Array (Array (Option (Array UInt32))))
    (alignSnaps : Array (Array Bool))
    (ivSnaps : Array (Array (List (Nat × Nat))))
    (stSnaps : Array (Array (Option (Nat × Nat))))
    (verSnaps : Array (Array UInt64))
    (sz : Nat) :
    Array (Option (Array UInt32)) × Array Bool × Array (List (Nat × Nat)) × Array (Option (Nat × Nat)) × Array UInt64 := Id.run do
  let mut outRegs : Array (Option (Array UInt32)) := Array.replicate sz none
  let mut outAl   : Array Bool := Array.replicate sz false
  let mut outIvs  : Array (List (Nat × Nat)) := Array.replicate sz []
  let mut outSt   : Array (Option (Nat × Nat)) := Array.replicate sz none
  let mut outVer  : Array UInt64 := Array.replicate sz 0
  if snaps.isEmpty then
    return (outRegs, outAl, outIvs, outSt, outVer)
  let s0 := snaps[0]!
  let hasVers := verSnaps.size == snaps.size && !verSnaps[0]!.isEmpty
  for i in [0:sz] do
    let first? : Option (Array UInt32) :=
      if i < s0.size then s0[i]! else none
    match first? with
    | none => pure ()
    | some firstArr =>
        let v0 : UInt64 := if hasVers && i < verSnaps[0]!.size then verSnaps[0]![i]! else 0
        let mut allEq := true
        let mut allSameVer := (v0 != 0)
        for k in [1:snaps.size] do
          let vk : UInt64 := if hasVers && i < verSnaps[k]!.size then verSnaps[k]![i]! else 0
          if allSameVer && vk == v0 then
            pure ()
          else
            allSameVer := false
            let other? : Option (Array UInt32) :=
              if i < snaps[k]!.size then snaps[k]![i]! else none
            match other? with
            | some arr =>
                if arr != firstArr then
                  allEq := false
                  break
            | none =>
                allEq := false
                break
        if allEq then
          outRegs := outRegs.set! i (some firstArr)
          if allSameVer then outVer := outVer.set! i v0
          let al := alignSnaps.any fun a => if i < a.size then a[i]! else false
          if al then outAl := outAl.set! i true
          let mut mergedIvs : List (Nat × Nat) := []
          for ivA in ivSnaps do
            if i < ivA.size then
              let ivs := ivA[i]!
              if !ivs.isEmpty then
                mergedIvs := mergeIvList mergedIvs ivs
          if !mergedIvs.isEmpty then outIvs := outIvs.set! i mergedIvs
          let firstSt : Option (Nat × Nat) :=
            if !stSnaps.isEmpty && i < stSnaps[0]!.size then stSnaps[0]![i]! else none
          if firstSt.isSome then
            let stAgree := stSnaps.all fun stA =>
              (if i < stA.size then stA[i]! else none) == firstSt
            if stAgree then outSt := outSt.set! i firstSt
  return (outRegs, outAl, outIvs, outSt, outVer)

def joinMaskMaps (maps : Array (Std.HashMap String Nat)) : Std.HashMap String Nat := Id.run do
  if h : 0 < maps.size then
    let first := maps[0]
    let mut out : Std.HashMap String Nat := {}
    for (k, v) in first.toList do
      if maps.all (fun m => m[k]? == some v) then
        out := out.insert k v
    return out
  else
    return {}

def joinLaneSpills (maps : Array (Std.HashMap (Nat × Nat) UInt32)) :
    Std.HashMap (Nat × Nat) UInt32 := Id.run do
  if h : 0 < maps.size then
    let first := maps[0]
    let mut out : Std.HashMap (Nat × Nat) UInt32 := {}
    for (k, v) in first.toList do
      if maps.all (fun m => m[k]? == some v) then
        out := out.insert k v
    return out
  else
    return {}

def parseWritelane? (rawLine : String) : Option (Nat × AmdOperand × Nat) :=
  let ln := trimStr (stripInlineComment rawLine)
  if ln.isEmpty || ln.startsWith "." || ln.endsWith ":" then none
  else
    let (op0, rest) := splitFirstWs ln
    let op := op0.toLower
    if op == "v_writelane_b32" || op == "v_writelane_b32_e32" || op == "v_writelane_b32_e64" then
      let ops := splitOperands rest
      match ops[0]?, ops[1]?, ops[2]? with
      | some dstTok, some srcTok, some laneTok =>
          match parseRegBase? dstTok with
          | some ⟨.vgpr, vIdx⟩ =>
              let lt := (splitFirstWs (trimStr laneTok)).1
              match parseUInt32Lit? lt with
              | some k => if k.toNat < 64 then some (vIdx, parseOperand srcTok, k.toNat) else none
              | none => none
          | _ => none
      | _, _, _ => none
    else none

def eraseVgprLaneSpills (spills : Std.HashMap (Nat × Nat) UInt32) (vIdx : Nat) :
    Std.HashMap (Nat × Nat) UInt32 :=
  if spills.isEmpty then spills
  else Id.run do
    let mut out : Std.HashMap (Nat × Nat) UInt32 := {}
    for (k, v) in spills.toList do
      if k.1 != vIdx then out := out.insert k v
    return out

def eraseSgprPairMasks (al : List (String × Nat)) (sIdx : Nat) : List (String × Nat) :=
  let al1 := alistErase al s!"s[{sIdx}:{sIdx + 1}]"
  if sIdx > 0 then alistErase al1 s!"s[{sIdx - 1}:{sIdx}]" else al1

def syncSgprPairSregs (sregs : Array (Option (Array UInt32))) (dstTok : String)
    (m? : Option Nat) : Array (Option (Array UInt32)) :=
  match parseRegRange? dstTok with
  | some ⟨.sgpr, lo, hi⟩ =>
      if hi == lo + 1 && hi < sregs.size then
        match m? with
        | some m =>
            let loArr := Array.replicate 64 (UInt32.ofNat (m &&& 0xFFFFFFFF))
            let hiArr := Array.replicate 64 (UInt32.ofNat ((m >>> 32) &&& 0xFFFFFFFF))
            (sregs.set! lo (some loArr)).set! hi (some hiArr)
        | none =>
            (sregs.set! lo none).set! hi none
      else sregs
  | _ => sregs

def syncSgprPairSregsVer (sregs : Array (Option (Array UInt32))) (sVer : Array UInt64)
    (regVer : UInt64) (dstTok : String) (m? : Option Nat) :
    Array (Option (Array UInt32)) × Array UInt64 × UInt64 :=
  match parseRegRange? dstTok with
  | some ⟨.sgpr, lo, hi⟩ =>
      if hi == lo + 1 && hi < sregs.size then
        let v1 := regVer
        let v2 := regVer + 1
        let sVer' := (sVer.set! lo v1).set! hi v2
        match m? with
        | some m =>
            let loArr := Array.replicate 64 (UInt32.ofNat (m &&& 0xFFFFFFFF))
            let hiArr := Array.replicate 64 (UInt32.ofNat ((m >>> 32) &&& 0xFFFFFFFF))
            ((sregs.set! lo (some loArr)).set! hi (some hiArr), sVer', regVer + 2)
        | none =>
            ((sregs.set! lo none).set! hi none, sVer', regVer + 2)
      else (sregs, sVer, regVer)
  | _ => (sregs, sVer, regVer)

def joinSnaps (snaps : Array AmdJoinSnap) : AmdJoinSnap :=
  if h1 : snaps.size = 1 then snaps[0]'(by omega)
  else
  let (vregs, vAl, vIvs, vSt, vVerJ) := joinRegArrays
    (snaps.map (·.vregs)) (snaps.map (·.vAligned))
    (snaps.map (·.vIvStrides)) (snaps.map (·.vStage)) (snaps.map (·.vVer)) 256
  let (sregs, sAl, sIvs, sSt, sVerJ) := joinRegArrays
    (snaps.map (·.sregs)) (snaps.map (·.sAligned))
    (snaps.map (·.sIvStrides)) (snaps.map (·.sStage)) (snaps.map (·.sVer)) 128
  let em :=
    if snaps.isEmpty then fullWaveMask64
    else snaps.foldl (fun acc s => acc ||| s.execMask) 0
  let sgprM := joinMaskMaps (snaps.map (·.sgprMasks))
  let savedE := joinMaskMaps (snaps.map (·.savedExec))
  let spills := joinLaneSpills (snaps.map (·.laneSpills))
  let sccJoined : Option Bool :=
    if h : 0 < snaps.size then
      let first := snaps[0].scc?
      if snaps.all (fun s => s.scc? == first) then first else none
    else none
  let vSymJ := joinSymArrays (snaps.map (·.vSym)) 256
  let sSymJ := joinSymArrays (snaps.map (·.sSym)) 128
  { vregs := vregs, sregs := sregs,
    vAligned := vAl, sAligned := sAl,
    vIvStrides := vIvs, sIvStrides := sIvs,
    vStage := vSt, sStage := sSt,
    execMask := em, sgprMasks := sgprM, savedExec := savedE, laneSpills := spills, scc? := sccJoined,
    vSym := vSymJ, sSym := sSymJ,
    vVer := vVerJ, sVer := sVerJ }

end TileCert.Isa
