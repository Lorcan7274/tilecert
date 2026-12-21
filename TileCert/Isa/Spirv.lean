/-
  TileCert/Isa/Spirv.lean
  =======================
  Zero-dependency pure-Lean binary SPIR-V (`.spv`) compute-shader & kernel auditor
  covering Vulkan (`GLCompute`: `llama.cpp` `ggml-vulkan`, `IREE`, `wgpu`/`naga`)
  and OpenCL/SYCL (`Kernel`: Intel Xe/XPU `torch-xpu-ops`, `oneDNN`).

  Features (zero `sorry`, zero `admit`, zero `native_decide`):
  1. Pure-Lean binary `.spv` word-stream decoder (`decodeSpirvBytes`, auto LE/BE).
  2. Full SSA type, decoration (`BuiltIn`, `ArrayStride`, `Offset`), constant,
     and `Workgroup` (shared memory / LDS / SLM) variable layout resolver.
  3. Multi-target subgroup bank-conflict, alignment, and write-race verification
     reusing `BankModel.lean` (NVIDIA Wave32, AMD RDNA3/4 Wave32, Intel Xe
     Subgroup16/32) and `AmdLdsModel.lean` (AMD CDNA3/CDNA4 Wave64).
  4. CFG natural-loop & `OpControlBarrier` (`Scope.Workgroup`) loop-carried WAR
     data-race detection via the shared `LoopWarCommon` + `BarrierSoundness` engine.
  5. JSON serialization + standalone kernel-checkable Lean 4 certificate emission.
-/
import TileCert.Hardware.BankModel
import TileCert.Hardware.AmdLdsModel
import TileCert.Isa.Common
import TileCert.Isa.LoopWarCommon

namespace TileCert.Isa.Spirv

open TileCert.Hardware TileCert.Isa

/-! ### 1. Multi-Vendor SPIR-V Target Architecture Model -/

/-- Target hardware memory model for auditing portable SPIR-V compute shaders / kernels. -/
inductive SpirvTarget where
  | nvidiaSm80   -- NVIDIA Ampere/Ada (32-lane warp, 32 banks x 4B, 100-164 KiB SMEM)
  | nvidiaSm90   -- NVIDIA Hopper/Blackwell (32-lane warp, 32 banks x 4B, 228 KiB SMEM)
  | amdRdna3     -- AMD RDNA3 gfx1100 (32-lane wave32, 32 banks x 4B, 64 KiB LDS)
  | amdRdna4     -- AMD RDNA4 gfx1200 (32-lane wave32, 32 banks x 4B, 64 KiB LDS)
  | amdCdna3     -- AMD CDNA3 gfx942 (64-lane wave64, 32 banks x 4B, 64 KiB LDS)
  | amdCdna4     -- AMD CDNA4 gfx950 (64-lane wave64, 32/64 banks x 4B, 160 KiB LDS)
  | intelXe16    -- Intel Xe/Xe2 subgroup16 (16-lane subgroup, 32 banks x 4B SLM, 64 KiB SLM)
  | intelXe32    -- Intel Xe/Xe2 subgroup32 (32-lane subgroup, 32 banks x 4B SLM, 128 KiB SLM)
  deriving Repr, BEq, DecidableEq

namespace SpirvTarget

def toArchString : SpirvTarget → String
  | .nvidiaSm80 => "sm_80"
  | .nvidiaSm90 => "sm_90a"
  | .amdRdna3   => "gfx1100"
  | .amdRdna4   => "gfx1200"
  | .amdCdna3   => "gfx942"
  | .amdCdna4   => "gfx950"
  | .intelXe16  => "xe_sg16"
  | .intelXe32  => "xe_sg32"

def subgroupSize : SpirvTarget → Nat
  | .intelXe16 => 16
  | .amdCdna3 | .amdCdna4 => 64
  | _ => 32

def activeMask : SpirvTarget → Nat
  | .intelXe16 => (1 <<< 16) - 1
  | .amdCdna3 | .amdCdna4 => fullWaveMask64
  | _ => (1 <<< 32) - 1

def maxWorkgroupBytes : SpirvTarget → Nat
  | .nvidiaSm80 => 100 * 1024
  | .nvidiaSm90 => 228 * 1024
  | .amdRdna3 | .amdRdna4 | .amdCdna3 => 64 * 1024
  | .amdCdna4 => 160 * 1024
  | .intelXe16 => 64 * 1024
  | .intelXe32 => 128 * 1024

def isWave64 : SpirvTarget → Bool
  | .amdCdna3 | .amdCdna4 => true
  | _ => false

def parse? (s : String) : Option SpirvTarget :=
  let low := s.toLower
  if low == "auto" || low == "vulkan" || low == "spirv" ||
     fastHasSub low "sm_90" || fastHasSub low "sm90" ||
     fastHasSub low "sm_100" || fastHasSub low "sm100" ||
     fastHasSub low "sm_103" || fastHasSub low "sm_110" ||
     fastHasSub low "sm_120" || fastHasSub low "nvidia" ||
     fastHasSub low "hopper" || fastHasSub low "blackwell" then some .nvidiaSm90
  else if fastHasSub low "sm_80" || fastHasSub low "sm80" ||
          fastHasSub low "sm_86" || fastHasSub low "sm_89" ||
          fastHasSub low "ampere" || fastHasSub low "ada" then some .nvidiaSm80
  else if fastHasSub low "gfx120" || fastHasSub low "rdna4" then some .amdRdna4
  else if fastHasSub low "gfx110" || fastHasSub low "gfx115" || fastHasSub low "rdna3" then some .amdRdna3
  else if fastHasSub low "gfx950" || fastHasSub low "cdna4" || fastHasSub low "mi350" then some .amdCdna4
  else if fastHasSub low "gfx942" || fastHasSub low "cdna3" || fastHasSub low "mi300" then some .amdCdna3
  else if fastHasSub low "xe32" || fastHasSub low "xe_sg32" || fastHasSub low "xpu32" then some .intelXe32
  else if fastHasSub low "xe" || fastHasSub low "xpu" || fastHasSub low "intel" || fastHasSub low "arc" then some .intelXe16
  else none

end SpirvTarget

/-- Soundness bridge for Intel Xe 16-lane subgroup SLM (32 banks x 4B):
    checking `fastMaskedBankStats` with `mask = 0xFFFF` is equivalent to formal
    `MaskedBankConflictFree` across all 16 subgroup lanes. -/
theorem intel_xe16_slm_sound (kind : AccessKind) (w : AccessWidth) (addr : Fin 32 → Nat) :
    (fastMaskedBankStats kind w SpirvTarget.intelXe16.activeMask addr).1 = true ↔
    MaskedBankConflictFree kind w SpirvTarget.intelXe16.activeMask addr :=
  fastMaskedBankStats_bcf_iff kind w SpirvTarget.intelXe16.activeMask addr

/-! ### 2. Binary SPIR-V Decoder (Khronos SPIR-V 1.0–1.6 Word Stream) -/

/-- Decoded raw SPIR-V instruction: 16-bit opcode + operand words (excluding word 0). -/
structure SpirvInst where
  pc       : Nat
  opcode   : Nat
  operands : Array UInt32
  deriving Repr, Inhabited

/-- Decoded SPIR-V binary header + flat instruction array. -/
structure SpirvBinary where
  versionMajor : Nat
  versionMinor : Nat
  bound        : Nat
  insts        : Array SpirvInst
  deriving Repr

private def readU32LE (bs : ByteArray) (off : Nat) : UInt32 :=
  let b0 := bs.get! off |>.toUInt32
  let b1 := bs.get! (off + 1) |>.toUInt32
  let b2 := bs.get! (off + 2) |>.toUInt32
  let b3 := bs.get! (off + 3) |>.toUInt32
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)

private def readU32BE (bs : ByteArray) (off : Nat) : UInt32 :=
  let b0 := bs.get! off |>.toUInt32
  let b1 := bs.get! (off + 1) |>.toUInt32
  let b2 := bs.get! (off + 2) |>.toUInt32
  let b3 := bs.get! (off + 3) |>.toUInt32
  (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3

/-- Decode a NUL-terminated UTF-8 literal string packed inside SPIR-V 32-bit words
    starting at operand index `startIdx`. Returns `(decodedString, nextOperandIdx)`. -/
private def decodeSpirvString (ops : Array UInt32) (startIdx : Nat) : String × Nat := Id.run do
  let mut bytes : ByteArray := ByteArray.empty
  let mut idx := startIdx
  let mut done := false
  while idx < ops.size && !done do
    let w := ops[idx]!
    for shift in [0, 8, 16, 24] do
      if !done then
        let b : UInt8 := ((w >>> shift.toUInt32) &&& 0xFF).toUInt8
        if b == 0 then done := true
        else bytes := bytes.push b
    idx := idx + 1
  return (String.fromUTF8! bytes, idx)

/-- Decode a binary `.spv` file `ByteArray` into a `SpirvBinary` (supports LE and BE). -/
def decodeSpirvBytes (bs : ByteArray) : Except String SpirvBinary := do
  if bs.size < 20 || bs.size % 4 != 0 then
    throw s!"invalid SPIR-V binary size ({bs.size} bytes; must be >= 20 and multiple of 4)"
  let mLE := readU32LE bs 0
  let isLE ←
    if mLE == 0x07230203 then pure true
    else if readU32BE bs 0 == 0x07230203 then pure false
    else throw s!"invalid SPIR-V magic 0x{toHexStr mLE.toNat} (expected 0x07230203)"
  let getW (wi : Nat) : UInt32 :=
    if isLE then readU32LE bs (wi * 4) else readU32BE bs (wi * 4)
  let totalWords := bs.size / 4
  let verWord := getW 1
  let versionMajor := ((verWord >>> 16) &&& 0xFF).toNat
  let versionMinor := ((verWord >>> 8) &&& 0xFF).toNat
  let bound := (getW 3).toNat
  let mut insts : Array SpirvInst := #[]
  let mut wi := 5
  while wi < totalWords do
    let hdr := getW wi
    let wc := (hdr >>> 16).toNat
    let op := (hdr &&& 0xFFFF).toNat
    if wc == 0 || wi + wc > totalWords then
      throw s!"truncated SPIR-V instruction at word {wi} (wordCount={wc}, totalWords={totalWords})"
    let mut ops : Array UInt32 := Array.mkEmpty (wc - 1)
    for k in [1:wc] do
      ops := ops.push (getW (wi + k))
    insts := insts.push { pc := insts.size, opcode := op, operands := ops }
    wi := wi + wc
  return { versionMajor, versionMinor, bound, insts }

/-! ### 3. SPIR-V Type, Decoration & SSA Layout Model -/

/-- Minimal SPIR-V type representation needed for byte-offset & access-width resolution. -/
inductive SpirvType where
  | void
  | bool
  | int (bits : Nat) (signed : Bool)
  | float (bits : Nat)
  | vec (elemTy : Nat) (count : Nat)
  | mat (colTy : Nat) (cols : Nat)
  | arr (elemTy : Nat) (lenId : Nat)
  | rtArr (elemTy : Nat)
  | structT (members : Array Nat)
  | ptr (storageClass : Nat) (pointeeTy : Nat)
  | coopMat (elemTy : Nat) (rowsId colsId : Nat)
  | other
  deriving Repr, Inhabited

/-- Parsed module-level metadata tables for a SPIR-V binary. -/
structure SpirvModule where
  bin            : SpirvBinary
  names          : Std.HashMap Nat String
  entryPoints    : Array (Nat × Nat × String)           -- (execModel, funcId, name)
  localSizes     : Std.HashMap Nat (Nat × Nat × Nat)    -- entryId -> (lx, ly, lz)
  types          : Std.HashMap Nat SpirvType
  consts         : Std.HashMap Nat Int
  constComps     : Std.HashMap Nat (Array Int) := {}
  builtIns       : Std.HashMap Nat Nat                  -- varId/member -> BuiltIn enum
  arrayStrides   : Std.HashMap Nat Nat                  -- typeId -> byte stride
  memberOffsets  : Std.HashMap (Nat × Nat) Nat          -- (structTyId, memberIdx) -> byte offset
  workgroupVars  : Std.HashMap Nat (Nat × String)       -- varId -> (pointeeTyId, name)
  allVars        : Std.HashMap Nat (Nat × Nat)          -- varId -> (storageClass, pointeeTyId)
  deriving Repr

/-- Exact SPIR-V opcode constants (Khronos SPIR-V 1.6 Unified Spec). -/
private abbrev SPV_OP_NAME                 : Nat := 5
private abbrev SPV_OP_ENTRY_POINT          : Nat := 15
private abbrev SPV_OP_EXECUTION_MODE       : Nat := 16
private abbrev SPV_OP_TYPE_VOID            : Nat := 19
private abbrev SPV_OP_TYPE_BOOL            : Nat := 20
private abbrev SPV_OP_TYPE_INT             : Nat := 21
private abbrev SPV_OP_TYPE_FLOAT           : Nat := 22
private abbrev SPV_OP_TYPE_VECTOR          : Nat := 23
private abbrev SPV_OP_TYPE_MATRIX          : Nat := 24
private abbrev SPV_OP_TYPE_ARRAY           : Nat := 28
private abbrev SPV_OP_TYPE_RUNTIME_ARRAY   : Nat := 29
private abbrev SPV_OP_TYPE_STRUCT          : Nat := 30
private abbrev SPV_OP_TYPE_POINTER         : Nat := 32
private abbrev SPV_OP_CONSTANT_TRUE        : Nat := 41
private abbrev SPV_OP_CONSTANT_FALSE       : Nat := 42
private abbrev SPV_OP_CONSTANT             : Nat := 43
private abbrev SPV_OP_SPEC_CONSTANT        : Nat := 50
private abbrev SPV_OP_FUNCTION             : Nat := 54
private abbrev SPV_OP_FUNCTION_END         : Nat := 56
private abbrev SPV_OP_VARIABLE             : Nat := 59
private abbrev SPV_OP_LOAD                 : Nat := 61
private abbrev SPV_OP_STORE                : Nat := 62
private abbrev SPV_OP_ACCESS_CHAIN         : Nat := 65
private abbrev SPV_OP_INBOUNDS_ACCESS_CHAIN : Nat := 66
private abbrev SPV_OP_PTR_ACCESS_CHAIN     : Nat := 67
private abbrev SPV_OP_INBOUNDS_PTR_CHAIN   : Nat := 70
private abbrev SPV_OP_DECORATE             : Nat := 71
private abbrev SPV_OP_MEMBER_DECORATE      : Nat := 72
private abbrev SPV_OP_VECTOR_EXTRACT_DYN   : Nat := 77
private abbrev SPV_OP_COMPOSITE_EXTRACT    : Nat := 81
private abbrev SPV_OP_UCONVERT             : Nat := 113
private abbrev SPV_OP_SCONVERT             : Nat := 114
private abbrev SPV_OP_BITCAST              : Nat := 124
private abbrev SPV_OP_IADD                 : Nat := 128
private abbrev SPV_OP_ISUB                 : Nat := 130
private abbrev SPV_OP_IMUL                 : Nat := 132
private abbrev SPV_OP_UDIV                 : Nat := 134
private abbrev SPV_OP_SDIV                 : Nat := 135
private abbrev SPV_OP_UMOD                 : Nat := 137
private abbrev SPV_OP_SREM                 : Nat := 138
private abbrev SPV_OP_SMOD                 : Nat := 139
private abbrev SPV_OP_SHR_LOGICAL          : Nat := 194
private abbrev SPV_OP_SHR_ARITH            : Nat := 195
private abbrev SPV_OP_SHL                  : Nat := 196
private abbrev SPV_OP_BITWISE_OR           : Nat := 197
private abbrev SPV_OP_BITWISE_XOR          : Nat := 198
private abbrev SPV_OP_BITWISE_AND          : Nat := 199
private abbrev SPV_OP_NOT                  : Nat := 200
private abbrev SPV_OP_BITFIELD_SEXTRACT    : Nat := 202
private abbrev SPV_OP_BITFIELD_UEXTRACT    : Nat := 203
private abbrev SPV_OP_CONTROL_BARRIER      : Nat := 224
private abbrev SPV_OP_PHI                  : Nat := 245
private abbrev SPV_OP_LABEL                : Nat := 248
private abbrev SPV_OP_BRANCH               : Nat := 249
private abbrev SPV_OP_BRANCH_COND          : Nat := 250
private abbrev SPV_OP_SWITCH               : Nat := 251
private abbrev SPV_OP_RETURN               : Nat := 253
private abbrev SPV_OP_RETURN_VALUE         : Nat := 254
private abbrev SPV_OP_TYPE_COOP_MAT_KHR    : Nat := 4456
private abbrev SPV_OP_COOP_MAT_LOAD_KHR    : Nat := 4457
private abbrev SPV_OP_COOP_MAT_STORE_KHR   : Nat := 4458

private abbrev SPV_STORAGE_WORKGROUP       : Nat := 4
private abbrev SPV_SCOPE_WORKGROUP         : Nat := 2
private abbrev SPV_DECOR_ARRAY_STRIDE      : Nat := 6
private abbrev SPV_DECOR_BUILTIN           : Nat := 11
private abbrev SPV_DECOR_OFFSET            : Nat := 35
private abbrev SPV_BUILTIN_LOCAL_INV_ID    : Nat := 27
private abbrev SPV_BUILTIN_LOCAL_INV_IDX   : Nat := 29
private abbrev SPV_BUILTIN_SUBGROUP_SIZE   : Nat := 36
private abbrev SPV_BUILTIN_SUBGROUP_ID     : Nat := 40
private abbrev SPV_BUILTIN_SUBGROUP_LANE   : Nat := 41

/-- Parse module-level declarations (names, entry points, types, constants, decorations, variables). -/
def parseSpirvModule (bin : SpirvBinary) : SpirvModule := Id.run do
  let mut names : Std.HashMap Nat String := {}
  let mut entryPoints : Array (Nat × Nat × String) := #[]
  let mut localSizes : Std.HashMap Nat (Nat × Nat × Nat) := {}
  let mut types : Std.HashMap Nat SpirvType := {}
  let mut consts : Std.HashMap Nat Int := {}
  let mut constComps : Std.HashMap Nat (Array Int) := {}
  let mut builtIns : Std.HashMap Nat Nat := {}
  let mut arrayStrides : Std.HashMap Nat Nat := {}
  let mut memberOffsets : Std.HashMap (Nat × Nat) Nat := {}
  let mut workgroupVars : Std.HashMap Nat (Nat × String) := {}
  let mut allVars : Std.HashMap Nat (Nat × Nat) := {}

  for ins in bin.insts do
    let ops := ins.operands
    match ins.opcode with
    | 5 => -- OpName target "name"
        if ops.size ≥ 2 then
          let (nm, _) := decodeSpirvString ops 1
          names := names.insert ops[0]!.toNat nm
    | 15 => -- OpEntryPoint execModel funcId "name" ...
        if ops.size ≥ 3 then
          let em := ops[0]!.toNat
          let fid := ops[1]!.toNat
          let (nm, _) := decodeSpirvString ops 2
          entryPoints := entryPoints.push (em, fid, nm)
    | 16 => -- OpExecutionMode entryId mode literals...
        if ops.size ≥ 5 && ops[1]!.toNat == 17 then -- LocalSize
          localSizes := localSizes.insert ops[0]!.toNat (ops[2]!.toNat, ops[3]!.toNat, ops[4]!.toNat)
    | 19 => if ops.size ≥ 1 then types := types.insert ops[0]!.toNat .void
    | 20 => if ops.size ≥ 1 then types := types.insert ops[0]!.toNat .bool
    | 21 =>
        if ops.size ≥ 3 then
          types := types.insert ops[0]!.toNat (.int ops[1]!.toNat (ops[2]!.toNat != 0))
    | 22 =>
        if ops.size ≥ 2 then
          types := types.insert ops[0]!.toNat (.float ops[1]!.toNat)
    | 23 =>
        if ops.size ≥ 3 then
          types := types.insert ops[0]!.toNat (.vec ops[1]!.toNat ops[2]!.toNat)
    | 24 =>
        if ops.size ≥ 3 then
          types := types.insert ops[0]!.toNat (.mat ops[1]!.toNat ops[2]!.toNat)
    | 28 =>
        if ops.size ≥ 3 then
          types := types.insert ops[0]!.toNat (.arr ops[1]!.toNat ops[2]!.toNat)
    | 29 =>
        if ops.size ≥ 2 then
          types := types.insert ops[0]!.toNat (.rtArr ops[1]!.toNat)
    | 30 =>
        if ops.size ≥ 1 then
          let mut ms : Array Nat := Array.mkEmpty (ops.size - 1)
          for k in [1:ops.size] do ms := ms.push ops[k]!.toNat
          types := types.insert ops[0]!.toNat (.structT ms)
    | 32 =>
        if ops.size ≥ 3 then
          types := types.insert ops[0]!.toNat (.ptr ops[1]!.toNat ops[2]!.toNat)
    | 4456 => -- OpTypeCooperativeMatrixKHR id elemTy scope rows cols use
        if ops.size ≥ 5 then
          types := types.insert ops[0]!.toNat (.coopMat ops[1]!.toNat ops[3]!.toNat ops[4]!.toNat)
    | 41 | 48 => if ops.size ≥ 2 then consts := consts.insert ops[1]!.toNat 1
    | 42 | 49 => if ops.size ≥ 2 then consts := consts.insert ops[1]!.toNat 0
    | 43 | 50 => -- OpConstant / OpSpecConstant resTy resId val...
        if ops.size ≥ 3 then
          let tyId := ops[0]!.toNat
          let resId := ops[1]!.toNat
          let w0 := ops[2]!.toNat
          let isSigned : Bool := match types[tyId]? with
            | some (.int _ sg) => sg
            | _ => false
          let v : Int :=
            if isSigned && w0 ≥ 0x80000000 then Int.ofNat w0 - (1 <<< 32)
            else Int.ofNat w0
          consts := consts.insert resId v
    | 44 | 51 => -- OpConstantComposite / OpSpecConstantComposite resTy resId constituents...
        if ops.size ≥ 3 then
          let resId := ops[1]!.toNat
          let isWgSize := builtIns[resId]? == some 25
          let mut vals : Array Int := Array.mkEmpty (ops.size - 2)
          let mut allOk := true
          for k in [2:ops.size] do
            match consts[ops[k]!.toNat]? with
            | some v =>
                -- GLSL `layout(local_size_x_id = ...)` emits placeholder default 1;
                -- materialize a realistic 4-warp (128-lane) workgroup for static analysis.
                let v' := if isWgSize && k == 2 && ins.opcode == 51 && v ≤ 1 then 128 else v
                vals := vals.push v'
            | none => allOk := false
          if allOk then
            constComps := constComps.insert resId vals
    | 52 => -- OpSpecConstantOp resTy resId subOpcode op0 [op1 [op2]]
        if ops.size ≥ 4 then
          let resId := ops[1]!.toNat
          let subOp := ops[2]!.toNat
          if subOp == 81 && ops.size ≥ 5 then -- OpCompositeExtract
            if let some arr := constComps[ops[3]!.toNat]? then
              let idx := ops[4]!.toNat
              if idx < arr.size then
                consts := consts.insert resId arr[idx]!
          else if subOp == 169 && ops.size ≥ 6 then -- OpSelect
            if let (some c, some a, some b) :=
                (consts[ops[3]!.toNat]?, consts[ops[4]!.toNat]?, consts[ops[5]!.toNat]?) then
              consts := consts.insert resId (if c != 0 then a else b)
          else if ops.size == 4 then
            if let some a := consts[ops[3]!.toNat]? then
              if subOp == 113 || subOp == 114 || subOp == 124 then
                consts := consts.insert resId a
              else if subOp == 200 then
                consts := consts.insert resId (Int.ofNat ((~~~(UInt32.ofNat a.toNat)).toNat))
              else if subOp == 168 then
                consts := consts.insert resId (if a == 0 then 1 else 0)
          else if ops.size ≥ 5 then
            if let (some a, some b) := (consts[ops[3]!.toNat]?, consts[ops[4]!.toNat]?) then
              let v? : Option Int := match subOp with
                | 128 => some (a + b)
                | 130 => some (a - b)
                | 132 => some (a * b)
                | 134 | 135 => if b == 0 then none else some (a / b)
                | 137 | 138 | 139 => if b == 0 then none else some (a % b)
                | 196 => some (Int.ofNat ((UInt32.ofNat a.toNat <<< UInt32.ofNat (b.toNat % 32)).toNat))
                | 194 => some (Int.ofNat ((UInt32.ofNat a.toNat >>> UInt32.ofNat (b.toNat % 32)).toNat))
                | 195 => some (a / (1 <<< (b.toNat % 32)))
                | 197 => some (Int.ofNat ((UInt32.ofNat a.toNat ||| UInt32.ofNat b.toNat).toNat))
                | 198 => some (Int.ofNat ((UInt32.ofNat a.toNat ^^^ UInt32.ofNat b.toNat).toNat))
                | 199 => some (Int.ofNat ((UInt32.ofNat a.toNat &&& UInt32.ofNat b.toNat).toNat))
                | 164 => some (if (a != 0) == (b != 0) then 1 else 0)
                | 165 => some (if (a != 0) != (b != 0) then 1 else 0)
                | 166 => some (if a != 0 || b != 0 then 1 else 0)
                | 167 => some (if a != 0 && b != 0 then 1 else 0)
                | 170 => some (if a == b then 1 else 0)
                | 171 => some (if a != b then 1 else 0)
                | 172 => some (if UInt32.ofNat a.toNat > UInt32.ofNat b.toNat then 1 else 0)
                | 173 => some (if a > b then 1 else 0)
                | 174 => some (if UInt32.ofNat a.toNat ≥ UInt32.ofNat b.toNat then 1 else 0)
                | 175 => some (if a ≥ b then 1 else 0)
                | 176 => some (if UInt32.ofNat a.toNat < UInt32.ofNat b.toNat then 1 else 0)
                | 177 => some (if a < b then 1 else 0)
                | 178 => some (if UInt32.ofNat a.toNat ≤ UInt32.ofNat b.toNat then 1 else 0)
                | 179 => some (if a ≤ b then 1 else 0)
                | _ => none
              if let some v := v? then consts := consts.insert resId v
    | 71 => -- OpDecorate target decor [lit]
        if ops.size ≥ 3 then
          let tgt := ops[0]!.toNat
          let dec := ops[1]!.toNat
          let lit := ops[2]!.toNat
          if dec == SPV_DECOR_BUILTIN then builtIns := builtIns.insert tgt lit
          else if dec == SPV_DECOR_ARRAY_STRIDE then arrayStrides := arrayStrides.insert tgt lit
    | 72 => -- OpMemberDecorate structTy member decor [lit]
        if ops.size ≥ 4 then
          let stTy := ops[0]!.toNat
          let mem := ops[1]!.toNat
          let dec := ops[2]!.toNat
          let lit := ops[3]!.toNat
          if dec == SPV_DECOR_OFFSET then
            memberOffsets := memberOffsets.insert (stTy, mem) lit
    | 59 => -- OpVariable resTy resId storageClass [init]
        if ops.size ≥ 3 then
          let ptrTyId := ops[0]!.toNat
          let varId := ops[1]!.toNat
          let sc := ops[2]!.toNat
          let ptTy := match types[ptrTyId]? with
            | some (.ptr _ p) => p
            | _ => 0
          allVars := allVars.insert varId (sc, ptTy)
          if sc == SPV_STORAGE_WORKGROUP then
            let nm := names[varId]?.getD s!"wg_{varId}"
            workgroupVars := workgroupVars.insert varId (ptTy, nm)
    | _ => pure ()

  return {
    bin, names, entryPoints, localSizes, types, consts, constComps,
    builtIns, arrayStrides, memberOffsets, workgroupVars, allVars
  }

private def spirvAlignUp (off align : Nat) : Nat :=
  if align ≤ 1 then off else ((off + align - 1) / align) * align

/-- Natural scalar/vector/struct byte alignment for Workgroup memory layout (when no explicit
    `Offset`/`ArrayStride` decoration is present on a Workgroup struct). -/
partial def spirvTypeAlign (m : SpirvModule) (tyId : Nat) (fuel : Nat := 16) : Nat :=
  if fuel == 0 then 4
  else match m.types[tyId]? with
  | some (.int bits _) => max 1 (bits / 8)
  | some (.float bits) => max 1 (bits / 8)
  | some .bool => 4
  | some (.vec elemTy cnt) =>
      let e := spirvTypeAlign m elemTy (fuel - 1)
      let c := if cnt == 3 then 4 else cnt
      max e (e * c)
  | some (.mat colTy _) => spirvTypeAlign m colTy (fuel - 1)
  | some (.arr elemTy _) | some (.rtArr elemTy) => spirvTypeAlign m elemTy (fuel - 1)
  | some (.structT members) =>
      members.foldl (fun acc mt => max acc (spirvTypeAlign m mt (fuel - 1))) 1
  | _ => 4

/-- Compute static byte size of a SPIR-V type (bounded recursion, with natural struct padding). -/
partial def spirvTypeBytes (m : SpirvModule) (tyId : Nat) (fuel : Nat := 16) : Nat :=
  if fuel == 0 then 4
  else match m.types[tyId]? with
  | some (.int bits _) => max 1 (bits / 8)
  | some (.float bits) => max 1 (bits / 8)
  | some .bool => 4
  | some (.vec elemTy cnt) => spirvTypeBytes m elemTy (fuel - 1) * cnt
  | some (.mat colTy cols) => spirvTypeBytes m colTy (fuel - 1) * cols
  | some (.arr elemTy lenId) =>
      let elemSz := m.arrayStrides[tyId]?.getD (spirvTypeBytes m elemTy (fuel - 1))
      let len := match m.consts[lenId]? with
        | some v => if v > 0 then v.toNat else 0
        | none => 0
      elemSz * len
  | some (.structT members) => Id.run do
      let mut off := 0
      let mut maxAlign := 1
      for idx in [0:members.size] do
        let mAl := spirvTypeAlign m members[idx]! (fuel - 1)
        let mSz := spirvTypeBytes m members[idx]! (fuel - 1)
        maxAlign := max maxAlign mAl
        let mOff := m.memberOffsets[(tyId, idx)]?.getD (spirvAlignUp off mAl)
        off := max off (mOff + mSz)
      return spirvAlignUp off maxAlign
  | _ => 4

private def spirvStructMemberOffset (m : SpirvModule) (structTyId : Nat)
    (members : Array Nat) (memberIdx : Nat) : Nat :=
  match m.memberOffsets[(structTyId, memberIdx)]? with
  | some o => o
  | none => Id.run do
      let mut off := 0
      for k in [0:min memberIdx members.size] do
        let mAl := spirvTypeAlign m members[k]!
        let mSz := spirvTypeBytes m members[k]!
        let mOff := m.memberOffsets[(structTyId, k)]?.getD (spirvAlignUp off mAl)
        off := max off (mOff + mSz)
      if memberIdx < members.size then
        spirvAlignUp off (spirvTypeAlign m members[memberIdx]!)
      else off

private def bytesToNvidiaWidth (b : Nat) : AccessWidth :=
  if b ≤ 1 then .b8
  else if b ≤ 2 then .b16
  else if b ≤ 4 then .b32
  else if b ≤ 8 then .b64
  else .b128

private def bytesToAmdWidth (b : Nat) : AmdLdsWidth :=
  if b ≤ 1 then .b8
  else if b ≤ 2 then .b16
  else if b ≤ 4 then .b32
  else if b ≤ 8 then .b64
  else if b ≤ 12 then .b96
  else .b128

/-! ### 4. Subgroup SSA Evaluator & Workgroup Access-Chain Resolver -/

/-- Evaluated per-lane SSA value across a subgroup (`sgSize` lanes: 16, 32, or 64). -/
inductive SpirvVal where
  | scalar (lanes : Array Int)
  | vec3 (x y z : Array Int)
  | wgPtr (varId : Nat) (varName : String) (pointeeTy : Nat) (byteOffs : Array Int)
  | builtInPtr (builtIn : Nat) (comp? : Option Nat)
  | unknown
  deriving Repr, Inhabited

private def mkUniformVec (n : Nat) (v : Int) : Array Int := Array.replicate n v

private def zipBinOp (a b : Array Int) (f : Int → Int → Int) : Array Int :=
  Array.ofFn fun (i : Fin a.size) =>
    f a[i.val]! (if i.val < b.size then b[i.val]! else 0)

private def evalSpirvIntBinOp (opcode : Nat) (a b : Array Int) : Option (Array Int) :=
  match opcode with
  | 128 => some (zipBinOp a b (· + ·))
  | 130 => some (zipBinOp a b (· - ·))
  | 132 => some (zipBinOp a b (· * ·))
  | 134 | 135 => some (zipBinOp a b fun x y => if y == 0 then 0 else x / y)
  | 137 | 138 | 139 => some (zipBinOp a b fun x y => if y == 0 then 0 else x % y)
  | 196 => some (zipBinOp a b fun x y =>
      let sh := (y.toNat) % 32
      Int.ofNat ((UInt32.ofNat x.toNat <<< UInt32.ofNat sh).toNat))
  | 194 => some (zipBinOp a b fun x y =>
      let sh := (y.toNat) % 32
      Int.ofNat ((UInt32.ofNat x.toNat >>> UInt32.ofNat sh).toNat))
  | 195 => some (zipBinOp a b fun x y =>
      let sh := (y.toNat) % 32
      x / (1 <<< sh))
  | 197 => some (zipBinOp a b fun x y => Int.ofNat ((UInt32.ofNat x.toNat ||| UInt32.ofNat y.toNat).toNat))
  | 198 => some (zipBinOp a b fun x y => Int.ofNat ((UInt32.ofNat x.toNat ^^^ UInt32.ofNat y.toNat).toNat))
  | 199 => some (zipBinOp a b fun x y => Int.ofNat ((UInt32.ofNat x.toNat &&& UInt32.ofNat y.toNat).toNat))
  | 164 => some (zipBinOp a b fun x y => if (x != 0) == (y != 0) then 1 else 0) -- OpLogicalEqual
  | 165 => some (zipBinOp a b fun x y => if (x != 0) != (y != 0) then 1 else 0) -- OpLogicalNotEqual
  | 166 => some (zipBinOp a b fun x y => if x != 0 || y != 0 then 1 else 0)     -- OpLogicalOr
  | 167 => some (zipBinOp a b fun x y => if x != 0 && y != 0 then 1 else 0)     -- OpLogicalAnd
  | 170 => some (zipBinOp a b fun x y => if x == y then 1 else 0)               -- OpIEqual
  | 171 => some (zipBinOp a b fun x y => if x != y then 1 else 0)               -- OpINotEqual
  | 172 => some (zipBinOp a b fun x y => if UInt32.ofNat x.toNat > UInt32.ofNat y.toNat then 1 else 0)  -- OpUGreaterThan
  | 173 => some (zipBinOp a b fun x y => if x > y then 1 else 0)                -- OpSGreaterThan
  | 174 => some (zipBinOp a b fun x y => if UInt32.ofNat x.toNat ≥ UInt32.ofNat y.toNat then 1 else 0)  -- OpUGreaterThanEqual
  | 175 => some (zipBinOp a b fun x y => if x ≥ y then 1 else 0)                -- OpSGreaterThanEqual
  | 176 => some (zipBinOp a b fun x y => if UInt32.ofNat x.toNat < UInt32.ofNat y.toNat then 1 else 0)  -- OpULessThan
  | 177 => some (zipBinOp a b fun x y => if x < y then 1 else 0)                -- OpSLessThan
  | 178 => some (zipBinOp a b fun x y => if UInt32.ofNat x.toNat ≤ UInt32.ofNat y.toNat then 1 else 0)  -- OpULessThanEqual
  | 179 => some (zipBinOp a b fun x y => if x ≤ y then 1 else 0)                -- OpSLessThanEqual
  | _ => none

/-- Step a SPIR-V SSA environment for a subgroup probe `(sgSize, warpBaseX, tidY, sgId, localSizeX)`. -/
private def evalSpirvInsts (m : SpirvModule) (insts : Array SpirvInst)
    (sgSize warpBaseX tidY sgId localSizeX : Nat) : Std.HashMap Nat SpirvVal := Id.run do
  let mut env : Std.HashMap Nat SpirvVal := {}
  for (cid, cv) in m.consts.toList do
    env := env.insert cid (.scalar (mkUniformVec sgSize cv))
  for (cid, arr) in m.constComps.toList do
    if arr.size ≥ 3 then
      env := env.insert cid (.vec3 (mkUniformVec sgSize arr[0]!) (mkUniformVec sgSize arr[1]!) (mkUniformVec sgSize arr[2]!))
  for (vid, (ptTy, nm)) in m.workgroupVars.toList do
    env := env.insert vid (.wgPtr vid nm ptTy (mkUniformVec sgSize 0))
  for (vid, bi) in m.builtIns.toList do
    if !env.contains vid then
      env := env.insert vid (.builtInPtr bi none)

  let lanesX : Array Int := Array.ofFn fun (i : Fin sgSize) => Int.ofNat (warpBaseX + i.val)
  let lanesLocal : Array Int := Array.ofFn fun (i : Fin sgSize) => Int.ofNat i.val
  let lanesY : Array Int := mkUniformVec sgSize (Int.ofNat tidY)
  let lanesZ : Array Int := mkUniformVec sgSize 0
  let lanesFlat : Array Int := Array.ofFn fun (i : Fin sgSize) =>
    Int.ofNat (tidY * localSizeX + warpBaseX + i.val)

  for ins in insts do
    let ops := ins.operands
    match ins.opcode with
    | 61 => -- OpLoad resTy resId ptr
        if ops.size ≥ 3 then
          let resId := ops[1]!.toNat
          let ptrId := ops[2]!.toNat
          match env[ptrId]? with
          | some (.builtInPtr bi comp?) =>
              if bi == SPV_BUILTIN_LOCAL_INV_ID || bi == 28 then -- LocalInvocationId / GlobalInvocationId (CTA 0)
                match comp? with
                | none => env := env.insert resId (.vec3 lanesX lanesY lanesZ)
                | some 0 => env := env.insert resId (.scalar lanesX)
                | some 1 => env := env.insert resId (.scalar lanesY)
                | some _ => env := env.insert resId (.scalar lanesZ)
              else if bi == 26 then -- WorkgroupId (CTA 0)
                match comp? with
                | none => env := env.insert resId (.vec3 (mkUniformVec sgSize 0) (mkUniformVec sgSize 0) (mkUniformVec sgSize 0))
                | some _ => env := env.insert resId (.scalar (mkUniformVec sgSize 0))
              else if bi == 24 then -- NumWorkgroups (1,1,1)
                match comp? with
                | none => env := env.insert resId (.vec3 (mkUniformVec sgSize 1) (mkUniformVec sgSize 1) (mkUniformVec sgSize 1))
                | some _ => env := env.insert resId (.scalar (mkUniformVec sgSize 1))
              else if bi == 25 then -- WorkgroupSize
                match comp? with
                | none => env := env.insert resId (.vec3 (mkUniformVec sgSize (Int.ofNat localSizeX)) (mkUniformVec sgSize 1) (mkUniformVec sgSize 1))
                | some 0 => env := env.insert resId (.scalar (mkUniformVec sgSize (Int.ofNat localSizeX)))
                | some _ => env := env.insert resId (.scalar (mkUniformVec sgSize 1))
              else if bi == SPV_BUILTIN_LOCAL_INV_IDX then
                env := env.insert resId (.scalar lanesFlat)
              else if bi == SPV_BUILTIN_SUBGROUP_LANE then
                env := env.insert resId (.scalar lanesLocal)
              else if bi == SPV_BUILTIN_SUBGROUP_ID then
                env := env.insert resId (.scalar (mkUniformVec sgSize (Int.ofNat sgId)))
              else if bi == SPV_BUILTIN_SUBGROUP_SIZE then
                env := env.insert resId (.scalar (mkUniformVec sgSize (Int.ofNat sgSize)))
          | _ => pure ()
    | 81 => -- OpCompositeExtract resTy resId composite idx0...
        if ops.size ≥ 4 then
          let resId := ops[1]!.toNat
          let compId := ops[2]!.toNat
          let cIdx := ops[3]!.toNat
          match env[compId]? with
          | some (.vec3 vx vy vz) =>
              let arr := if cIdx == 0 then vx else if cIdx == 1 then vy else vz
              env := env.insert resId (.scalar arr)
          | _ => pure ()
    | 77 => -- OpVectorExtractDynamic resTy resId vec idx
        if ops.size ≥ 4 then
          let resId := ops[1]!.toNat
          if let (some (.vec3 vx vy vz), some (.scalar idxs)) := (env[ops[2]!.toNat]?, env[ops[3]!.toNat]?) then
            let arr := Array.ofFn fun (i : Fin sgSize) =>
              let c := idxs[i.val]!
              if c == 0 then vx[i.val]! else if c == 1 then vy[i.val]! else vz[i.val]!
            env := env.insert resId (.scalar arr)
    | 83 | 113 | 114 => -- OpCopyObject / UConvert / SConvert
        if ops.size ≥ 3 then
          if let some v := env[ops[2]!.toNat]? then
            env := env.insert ops[1]!.toNat v
    | 124 => -- OpBitcast resTy resId operand (updates pointeeTy for Workgroup pointers)
        if ops.size ≥ 3 then
          let resTyId := ops[0]!.toNat
          let resId := ops[1]!.toNat
          if let some v := env[ops[2]!.toNat]? then
            let v' := match v, m.types[resTyId]? with
              | .wgPtr varId varNm _ offs, some (.ptr _ newPtTy) =>
                  .wgPtr varId varNm newPtTy offs
              | _, _ => v
            env := env.insert resId v'
    | 169 => -- OpSelect resTy resId condition object1 object2
        if ops.size ≥ 5 then
          let resId := ops[1]!.toNat
          if let some (.scalar condA) := env[ops[2]!.toNat]? then
            if condA.all (· != 0) then
              if let some v1 := env[ops[3]!.toNat]? then env := env.insert resId v1
            else if condA.all (· == 0) then
              if let some v2 := env[ops[4]!.toNat]? then env := env.insert resId v2
            else if let (some (.scalar a), some (.scalar b)) :=
                (env[ops[3]!.toNat]?, env[ops[4]!.toNat]?) then
              let arr := Array.ofFn fun (i : Fin sgSize) =>
                if condA[i.val]! != 0 then a[i.val]! else b[i.val]!
              env := env.insert resId (.scalar arr)
    | 168 => -- OpLogicalNot
        if ops.size ≥ 3 then
          if let some (.scalar a) := env[ops[2]!.toNat]? then
            env := env.insert ops[1]!.toNat (.scalar (a.map fun x => if x == 0 then 1 else 0))
    | 333 => -- OpGroupNonUniformElect resTy resId executionScope (lane 0 elected)
        if ops.size ≥ 2 then
          let arr := Array.ofFn fun (i : Fin sgSize) => if i.val == 0 then (1 : Int) else 0
          env := env.insert ops[1]!.toNat (.scalar arr)
    | 200 => -- OpNot
        if ops.size ≥ 3 then
          if let some (.scalar a) := env[ops[2]!.toNat]? then
            env := env.insert ops[1]!.toNat (.scalar (a.map fun x => Int.ofNat ((~~~(UInt32.ofNat x.toNat)).toNat)))
    | 203 | 202 => -- OpBitFieldUExtract / SExtract resTy resId base offset count
        if ops.size ≥ 5 then
          if let (some (.scalar baseA), some (.scalar offA), some (.scalar cntA)) :=
              (env[ops[2]!.toNat]?, env[ops[3]!.toNat]?, env[ops[4]!.toNat]?) then
            let arr := Array.ofFn fun (i : Fin sgSize) =>
              let b := UInt32.ofNat baseA[i.val]!.toNat
              let o := offA[i.val]!.toNat % 32
              let c := min 32 cntA[i.val]!.toNat
              let mask : UInt32 := if c ≥ 32 then 0xFFFFFFFF else UInt32.ofNat ((1 <<< c) - 1)
              Int.ofNat (((b >>> UInt32.ofNat o) &&& mask).toNat)
            env := env.insert ops[1]!.toNat (.scalar arr)
    | 65 | 66 | 67 | 70 => -- OpAccessChain / OpInBoundsAccessChain / OpPtrAccessChain
        if ops.size ≥ 3 then
          let resId := ops[1]!.toNat
          let baseId := ops[2]!.toNat
          let isPtrChain := ins.opcode == 67 || ins.opcode == 70
          match env[baseId]? with
          | some (.builtInPtr bi none) =>
              if ops.size ≥ 4 then
                if let some c := m.consts[ops[3]!.toNat]? then
                  env := env.insert resId (.builtInPtr bi (some c.toNat))
          | some (.wgPtr varId varNm curTy0 offs0) =>
              let mut curTy := curTy0
              let mut curOffs := offs0
              let mut ok := true
              let mut idxPos := 3
              if isPtrChain && idxPos < ops.size then
                match env[ops[idxPos]!.toNat]? with
                | some (.scalar elemIdx) =>
                    let stride := Int.ofNat (spirvTypeBytes m curTy)
                    curOffs := zipBinOp curOffs elemIdx (fun o ix => o + ix * stride)
                | _ => ok := false
                idxPos := idxPos + 1
              while idxPos < ops.size && ok do
                let idxId := ops[idxPos]!.toNat
                match m.types[curTy]? with
                | some (.arr elemTy _) | some (.rtArr elemTy) =>
                    match env[idxId]? with
                    | some (.scalar ixA) =>
                        let stride := Int.ofNat (m.arrayStrides[curTy]?.getD (spirvTypeBytes m elemTy))
                        curOffs := zipBinOp curOffs ixA (fun o ix => o + ix * stride)
                        curTy := elemTy
                    | _ => ok := false
                | some (.vec elemTy _) =>
                    match env[idxId]? with
                    | some (.scalar ixA) =>
                        let stride := Int.ofNat (spirvTypeBytes m elemTy)
                        curOffs := zipBinOp curOffs ixA (fun o ix => o + ix * stride)
                        curTy := elemTy
                    | _ => ok := false
                | some (.mat colTy _) =>
                    match env[idxId]? with
                    | some (.scalar ixA) =>
                        let stride := Int.ofNat (spirvTypeBytes m colTy)
                        curOffs := zipBinOp curOffs ixA (fun o ix => o + ix * stride)
                        curTy := colTy
                    | _ => ok := false
                | some (.structT members) =>
                    match m.consts[idxId]? with
                    | some mc =>
                        let mi := mc.toNat
                        if mi < members.size then
                          let mOff := spirvStructMemberOffset m curTy members mi
                          curOffs := curOffs.map (· + Int.ofNat mOff)
                          curTy := members[mi]!
                        else ok := false
                    | none => ok := false
                | _ => ok := false
                idxPos := idxPos + 1
              if ok then
                env := env.insert resId (.wgPtr varId varNm curTy curOffs)
          | _ => pure ()
    | 245 => -- OpPhi resTy resId (val0, blk0) (val1, blk1)...
        -- Evaluate iteration-0 using the first pre-defined incoming value (preheader) for
        -- bank-conflict auditing; Loop-WAR independently traces `OpPhi` in `defById` so
        -- double-buffered / loop-carried staging pointers remain cleanly excluded.
        if ops.size ≥ 4 then
          let resId := ops[1]!.toNat
          let mut k := 2
          let mut chosen? : Option SpirvVal := none
          while k + 1 < ops.size && chosen?.isNone do
            chosen? := env[ops[k]!.toNat]?
            k := k + 2
          if let some v := chosen? then
            env := env.insert resId v
    | other =>
        if ops.size ≥ 4 then
          if let (some (.scalar a), some (.scalar b)) := (env[ops[2]!.toNat]?, env[ops[3]!.toNat]?) then
            if let some res := evalSpirvIntBinOp other a b then
              env := env.insert ops[1]!.toNat (.scalar res)
  return env

/-! ### 5. SPIR-V Audit Result Types, CFG Auditor & Loop-WAR Detector -/

structure SpirvSiteResult where
  pc               : Nat
  opcode           : String
  varName          : String
  kind             : AccessKind
  accessBytes      : Nat
  inLoop           : Bool
  resolved         : Bool
  bankConflictFree : Bool
  maxWay           : Nat
  excessWavefronts : Nat
  misaligned       : Bool
  writeRace        : Bool
  activeMask       : Nat := 0
  sampleAddrs      : Array Nat
  deriving Repr

structure SpirvKernelResult where
  name             : String
  arch             : String
  target           : SpirvTarget
  execModel        : String
  localSize        : Option (Nat × Nat × Nat)
  workgroupBytes   : Nat
  totalInstrs      : Nat
  sites            : Array SpirvSiteResult
  conflictSites    : Nat
  unresolvedSites  : Nat
  errorSites       : Nat
  loopWarFindings  : Array LoopWarFinding := #[]
  barrierCertStatus : String := "none"
  errors           : Array String := #[]
  warnings         : Array String := #[]
  deriving Repr

/-- Extract per-function instruction slices `(funcId, insts)` from a SPIR-V module. -/
private def extractSpirvFunctions (m : SpirvModule) : Std.HashMap Nat (Array SpirvInst) := Id.run do
  let mut out : Std.HashMap Nat (Array SpirvInst) := {}
  let mut curFid : Option Nat := none
  let mut cur : Array SpirvInst := #[]
  for ins in m.bin.insts do
    if ins.opcode == SPV_OP_FUNCTION && ins.operands.size ≥ 2 then
      curFid := some ins.operands[1]!.toNat
      cur := #[]
    else if ins.opcode == SPV_OP_FUNCTION_END then
      if let some fid := curFid then
        out := out.insert fid cur
      curFid := none
      cur := #[]
    else if curFid.isSome then
      cur := cur.push ins
  return out

/-- Check whether SSA ID `startId` transitively depends on an `OpPhi` inside `loopBbs`. -/
private def spirvDependsOnLoopPhi (insts : Array SpirvInst)
    (defById : Std.HashMap Nat (Nat × Nat)) (loopBbs : Std.HashSet Nat) (startId : Nat) : Bool := Id.run do
  let mut work : Array Nat := #[startId]
  let mut seen : Std.HashSet Nat := ({} : Std.HashSet Nat).insert startId
  let mut steps := 0
  while !work.isEmpty && steps < 48 do
    steps := steps + 1
    let id := work[work.size - 1]!
    work := work.pop
    if let some (idx, bb) := defById[id]? then
      let ins := insts[idx]!
      if ins.opcode == SPV_OP_PHI && loopBbs.contains bb then return true
      let opStart := if ins.opcode == SPV_OP_STORE then 0 else 2
      for k in [opStart : ins.operands.size] do
        let child := ins.operands[k]!.toNat
        if !seen.contains child then
          seen := seen.insert child
          work := work.push child
  return false

private def spirvPtrSpan? (offs : Array Int) (accessBytes : Nat) : Option (Nat × Nat) := Id.run do
  if offs.isEmpty || accessBytes == 0 then return none
  let mut lo : Option Nat := none
  let mut hi : Nat := 0
  for o in offs do
    if o < 0 then return none
    let a := o.toNat
    lo := some (match lo with | none => a | some c => min c a)
    hi := max hi (a + accessBytes)
  match lo with
  | some l => if l < hi then some (l, hi) else none
  | none => none

/-- Audit a single SPIR-V entry point against `target`. -/
def auditSpirvEntry (m : SpirvModule) (target : SpirvTarget)
    (execModel funcId : Nat) (name : String) (insts : Array SpirvInst) :
    SpirvKernelResult := Id.run do
  let execModelStr := if execModel == 5 then "GLCompute" else if execModel == 6 then "Kernel" else s!"Model{execModel}"
  let rawLocalSz? := m.localSizes[funcId]?
  let hasWgSizeSpec := m.builtIns.toList.any (fun (id, bi) => bi == 25 && m.constComps.contains id)
  let localSz? : Option (Nat × Nat × Nat) :=
    match rawLocalSz? with
    | some (1, 1, 1) => if hasWgSizeSpec then some (128, 1, 1) else some (1, 1, 1)
    | other => other
  let localSizeX := match localSz? with | some (lx, _, _) => max 1 lx | none => target.subgroupSize
  let sgSize := target.subgroupSize
  let mask := target.activeMask

  -- Static Workgroup (shared memory) allocation referenced by this entry point
  -- (falls back to module total when the entry point references no Workgroup vars directly)
  let mut refWgVars : Std.HashSet Nat := {}
  for ins in insts do
    for w in ins.operands do
      let wid := w.toNat
      if m.workgroupVars.contains wid then
        refWgVars := refWgVars.insert wid
  let mut wgBytes := 0
  if refWgVars.isEmpty then
    for (_, (ptTy, _)) in m.workgroupVars.toList do
      wgBytes := wgBytes + spirvTypeBytes m ptTy
  else
    for vid in refWgVars.toList do
      if let some (ptTy, _) := m.workgroupVars[vid]? then
        wgBytes := wgBytes + spirvTypeBytes m ptTy
  let mut errors : Array String := #[]
  let mut warnings : Array String := #[]
  if wgBytes > target.maxWorkgroupBytes then
    errors := errors.push s!"Workgroup shared memory ({wgBytes}B) exceeds {target.toArchString} limit ({target.maxWorkgroupBytes}B)"

  -- Build basic blocks at OpLabel + CFG succs/preds + natural loops via `computeNaturalLoops`
  let mut blkStart : Array Nat := #[]
  let mut blkEnd : Array Nat := #[]
  let mut labelToBb : Std.HashMap Nat Nat := {}
  let mut curStart : Option Nat := none
  for i in [0:insts.size] do
    let ins := insts[i]!
    if ins.opcode == SPV_OP_LABEL && ins.operands.size ≥ 1 then
      if let some st := curStart then
        blkStart := blkStart.push st
        blkEnd := blkEnd.push i
      labelToBb := labelToBb.insert ins.operands[0]!.toNat blkStart.size
      curStart := some i
  if let some st := curStart then
    blkStart := blkStart.push st
    blkEnd := blkEnd.push insts.size

  let numBbs := blkStart.size
  let mut succs : Array (Array Nat) := Array.replicate numBbs #[]
  let mut preds : Array (Array Nat) := Array.replicate numBbs #[]
  let mut defById : Std.HashMap Nat (Nat × Nat) := {}
  for bi in [0:numBbs] do
    let st := blkStart[bi]!
    let en := blkEnd[bi]!
    let mut s : Array Nat := #[]
    for i in [st:en] do
      let ins := insts[i]!
      if ins.opcode != SPV_OP_LABEL && ins.opcode != SPV_OP_STORE &&
         ins.opcode != SPV_OP_BRANCH && ins.opcode != SPV_OP_BRANCH_COND &&
         ins.opcode != SPV_OP_SWITCH && ins.opcode != SPV_OP_RETURN &&
         ins.opcode != SPV_OP_RETURN_VALUE && ins.opcode != SPV_OP_CONTROL_BARRIER &&
         ins.opcode != SPV_OP_COOP_MAT_STORE_KHR && ins.operands.size ≥ 2 then
        defById := defById.insert ins.operands[1]!.toNat (i, bi)
      if ins.opcode == SPV_OP_BRANCH && ins.operands.size ≥ 1 then
        if let some dst := labelToBb[ins.operands[0]!.toNat]? then
          if !s.contains dst then s := s.push dst
      else if ins.opcode == SPV_OP_BRANCH_COND && ins.operands.size ≥ 3 then
        if let some d1 := labelToBb[ins.operands[1]!.toNat]? then
          if !s.contains d1 then s := s.push d1
        if let some d2 := labelToBb[ins.operands[2]!.toNat]? then
          if !s.contains d2 then s := s.push d2
      else if ins.opcode == SPV_OP_SWITCH && ins.operands.size ≥ 2 then
        if let some defBb := labelToBb[ins.operands[1]!.toNat]? then
          if !s.contains defBb then s := s.push defBb
        let mut k := 3
        while k < ins.operands.size do
          if let some dst := labelToBb[ins.operands[k]!.toNat]? then
            if !s.contains dst then s := s.push dst
          k := k + 2
    succs := succs.set! bi s
    for dst in s do
      if dst < numBbs && !(preds[dst]!.contains bi) then
        preds := preds.set! dst (preds[dst]!.push bi)

  let (_, loopHdrs, bbDepth) := computeNaturalLoops succs
  let mut idxToBb : Array Nat := Array.replicate insts.size 0
  for bi in [0:numBbs] do
    for i in [blkStart[bi]! : blkEnd[bi]!] do
      idxToBb := idxToBb.set! i bi

  -- Evaluate Subgroup 0 SSA values and propagate per-BB active-lane masks across OpBranchConditional
  let env0 := evalSpirvInsts m insts sgSize 0 0 0 localSizeX
  let bbActiveMask : Array Nat := Id.run do
    if numBbs == 0 then return #[]
    let mut bmask : Array Nat := Array.replicate numBbs 0
    bmask := bmask.set! 0 mask
    let maxPasses := min (numBbs * 2 + 2) 64
    for _ in [0:maxPasses] do
      let mut changed := false
      for bi in [0:numBbs] do
        let cm := bmask[bi]!
        if cm == 0 then continue
        let en := blkEnd[bi]!
        if en > blkStart[bi]! then
          let term := insts[en - 1]!
          if term.opcode == SPV_OP_BRANCH && term.operands.size ≥ 1 then
            if let some dst := labelToBb[term.operands[0]!.toNat]? then
              if dst < numBbs then
                let nm := bmask[dst]! ||| cm
                if nm != bmask[dst]! then bmask := bmask.set! dst nm; changed := true
          else if term.opcode == SPV_OP_BRANCH_COND && term.operands.size ≥ 3 then
            let condId := term.operands[0]!.toNat
            let (tm, fm) := match env0[condId]? with
              | some (.scalar condA) => Id.run do
                  let mut t := 0
                  let mut f := 0
                  for l in [0:sgSize] do
                    if ((cm >>> l) &&& 1) == 1 then
                      if condA.getD l 0 != 0 then t := t ||| (1 <<< l)
                      else f := f ||| (1 <<< l)
                  -- Split active lanes on genuinely lane-divergent predicates (`if (tid == 0)`,
                  -- `if (tid < 16)`) or compile-time constants (`m.consts`). Uniform runtime/loop
                  -- conditions (e.g. `i < 8` evaluated at iter 0) must keep both loop body and exit live!
                  if (t != 0 && f != 0) || m.consts.contains condId then
                    return (t, f)
                  else
                    return (cm, cm)
              | _ => (cm, cm)
            if let some d1 := labelToBb[term.operands[1]!.toNat]? then
              if d1 < numBbs && tm != 0 then
                let nm := bmask[d1]! ||| tm
                if nm != bmask[d1]! then bmask := bmask.set! d1 nm; changed := true
            if let some d2 := labelToBb[term.operands[2]!.toNat]? then
              if d2 < numBbs && fm != 0 then
                let nm := bmask[d2]! ||| fm
                if nm != bmask[d2]! then bmask := bmask.set! d2 nm; changed := true
          else if term.opcode == SPV_OP_SWITCH && term.operands.size ≥ 2 then
            if let some defBb := labelToBb[term.operands[1]!.toNat]? then
              if defBb < numBbs then
                let nm := bmask[defBb]! ||| cm
                if nm != bmask[defBb]! then bmask := bmask.set! defBb nm; changed := true
            let mut k := 3
            while k < term.operands.size do
              if let some dst := labelToBb[term.operands[k]!.toNat]? then
                if dst < numBbs then
                  let nm := bmask[dst]! ||| cm
                  if nm != bmask[dst]! then bmask := bmask.set! dst nm; changed := true
              k := k + 2
      if !changed then break
    return bmask

  let mut sites : Array SpirvSiteResult := #[]
  let mut conflictSites : Nat := 0
  let mut unresolvedSites : Nat := 0
  let mut errorSites : Nat := errors.size

  for i in [0:insts.size] do
    let ins := insts[i]!
    let memInfo? : Option (String × AccessKind × Nat × Option Nat × Bool) :=
      if ins.opcode == SPV_OP_LOAD && ins.operands.size ≥ 3 then
        some ("OpLoad", .load, ins.operands[2]!.toNat, some ins.operands[0]!.toNat, false)
      else if ins.opcode == SPV_OP_STORE && ins.operands.size ≥ 2 then
        some ("OpStore", .store, ins.operands[0]!.toNat, none, false)
      else if ins.opcode == SPV_OP_COOP_MAT_LOAD_KHR && ins.operands.size ≥ 3 then
        some ("OpCooperativeMatrixLoadKHR", .load, ins.operands[2]!.toNat, some ins.operands[0]!.toNat, true)
      else if ins.opcode == SPV_OP_COOP_MAT_STORE_KHR && ins.operands.size ≥ 2 then
        some ("OpCooperativeMatrixStoreKHR", .store, ins.operands[0]!.toNat, none, true)
      else none
    let some (opName, kind, ptrId, valTyOpt, isCoopMat) := memInfo? | continue
    let bb := idxToBb.getD i 0
    let siteMask := bbActiveMask.getD bb mask
    if siteMask == 0 then continue
    let inLoop := bbDepth.getD bb 0 > 0
    match env0[ptrId]? with
    | some (.wgPtr _ varNm ptTy offs) =>
        let accBytes := match valTyOpt with
          | some vt =>
              match m.types[vt]? with
              | some (.coopMat elemTy _ _) => max 4 (spirvTypeBytes m elemTy)
              | _ => spirvTypeBytes m vt
          | none => spirvTypeBytes m ptTy
        let validNonNeg := offs.all (· ≥ 0)
        if !validNonNeg then
          unresolvedSites := unresolvedSites + 1
          sites := sites.push {
            pc := ins.pc, opcode := opName, varName := varNm, kind,
            accessBytes := accBytes, inLoop, resolved := false,
            bankConflictFree := true, maxWay := 1, excessWavefronts := 0,
            misaligned := false, writeRace := false, activeMask := siteMask, sampleAddrs := #[]
          }
        else
          let addrsNat := offs.map Int.toNat
          let misaligned := accBytes > 1 && Id.run do
            let mut bad := false
            for l in [0:sgSize] do
              if ((siteMask >>> l) &&& 1) == 1 then
                if addrsNat.getD l 0 % accBytes != 0 then bad := true
            return bad
          let (bcf, mw, ex, wrace) : Bool × Nat × Nat × Bool :=
            if isCoopMat then
              -- CooperativeMatrix load/store is a subgroup-collective tile op where all lanes
              -- pass the shared tile base pointer; do not flag scalar write-write races.
              (true, 1, 0, false)
            else if target.isWave64 then
              let aArch : AmdGpuArch := if target == .amdCdna4 then .cdna4 else .cdna3
              let aw := bytesToAmdWidth accBytes
              let f64 : Fin 64 → Nat := fun l => addrsNat.getD l.val 0
              let (b, m, e) := fastMaskedAmdLdsStats aArch kind aw siteMask f64
              let wr := kind == .store && !checkMaskedAmdLdsWriteCollisionFree aw siteMask f64
              (b, m, e, wr)
            else
              let nw := bytesToNvidiaWidth accBytes
              let f32 : Fin 32 → Nat := fun l => addrsNat.getD l.val 0
              let (b, m, e) := fastMaskedBankStats kind nw siteMask f32
              let wr := kind == .store && !checkMaskedWarpByteWriteRaceFree nw siteMask f32
              (b, m, e, wr)
          if !bcf then conflictSites := conflictSites + 1
          if misaligned then
            errorSites := errorSites + 1
            errors := errors.push s!"pc={ins.pc} {opName} ({varNm}): misaligned {accBytes}B Workgroup access"
          if wrace then
            errorSites := errorSites + 1
            errors := errors.push s!"pc={ins.pc} {opName} ({varNm}): intra-subgroup Workgroup write-write race"
          sites := sites.push {
            pc := ins.pc, opcode := opName, varName := varNm, kind,
            accessBytes := accBytes, inLoop, resolved := true,
            bankConflictFree := bcf, maxWay := mw, excessWavefronts := ex,
            misaligned, writeRace := wrace, activeMask := siteMask, sampleAddrs := addrsNat
          }
    | _ => pure ()

  -- Loop-carried Workgroup WAR data-race detection via shared `LoopWarCommon` + `BarrierSoundness`
  let mut loopWarFindings : Array LoopWarFinding := #[]
  let canMultiSubgroup : Bool :=
    match localSz? with
    | some (lx, ly, lz) => lx * ly * lz > sgSize
    | none => true
  if canMultiSubgroup && !loopHdrs.isEmpty then
    let mut env1Opt : Option (Std.HashMap Nat SpirvVal) := none
    let mut seenHdrs : Std.HashSet Nat := {}
    let blkRange (bi : Nat) : Nat × Nat :=
      if bi < numBbs then (blkStart[bi]!, blkEnd[bi]!) else (0, 0)
    let isWorkgroupBar (idx : Nat) : Bool :=
      if idx ≥ insts.size then false
      else
        let ins := insts[idx]!
        ins.opcode == SPV_OP_CONTROL_BARRIER && ins.operands.size ≥ 1 &&
        m.consts[ins.operands[0]!.toNat]? == some (Int.ofNat SPV_SCOPE_WORKGROUP)
    let isWgWrite (idx : Nat) : Bool :=
      if idx ≥ insts.size then false
      else
        let ins := insts[idx]!
        if (ins.opcode == SPV_OP_STORE || ins.opcode == SPV_OP_COOP_MAT_STORE_KHR) && ins.operands.size ≥ 1 then
          match env0[ins.operands[0]!.toNat]? with | some (.wgPtr _ _ _ _) => true | _ => false
        else false
    let isWgRead (idx : Nat) : Bool :=
      if idx ≥ insts.size then false
      else
        let ins := insts[idx]!
        if (ins.opcode == SPV_OP_LOAD || ins.opcode == SPV_OP_COOP_MAT_LOAD_KHR) && ins.operands.size ≥ 3 then
          match env0[ins.operands[2]!.toNat]? with | some (.wgPtr _ _ _ _) => true | _ => false
        else false

    for (hdrBb, backBbs) in loopHdrs.toList.mergeSort (fun a b => a.1 < b.1) do
      if hdrBb ≥ numBbs || seenHdrs.contains hdrBb then continue
      let loopBbs := computeLoopBodyBbsCommon preds hdrBb backBbs
      let mut barBbs : Array Nat := #[]
      for bb in loopBbs.toList do
        if bb < numBbs then
          let (st, en) := blkRange bb
          let mut hasB := false
          for idx in [st:en] do
            if isWorkgroupBar idx then hasB := true
          if hasB then barBbs := barBbs.push bb
      if barBbs.isEmpty then continue

      let (afterBarBbs, beforeBarBbs) :=
        computeGuardedBarrierBbs preds succs loopBbs hdrBb barBbs
      let (preWrites, postReads) :=
        collectLoopBoundaryMemOps numBbs preds succs blkRange loopBbs hdrBb backBbs
          afterBarBbs beforeBarBbs isWorkgroupBar isWgWrite isWgRead
      if preWrites.isEmpty || postReads.isEmpty then continue

      let env1 := match env1Opt with
        | some e => e
        | none =>
            let (wx, ty, s1) :=
              match localSz? with
              | some (lx, ly, _) =>
                  if lx > sgSize then (sgSize, 0, 1)
                  else if ly > 1 then (0, 1, 1)
                  else (sgSize, 0, 1)
              | none => (sgSize, 0, 1)
            evalSpirvInsts m insts sgSize wx ty s1 localSizeX
      env1Opt := some env1

      let hdrPc := if blkStart[hdrBb]! < insts.size then insts[blkStart[hdrBb]!]!.pc else 0
      let mut foundForLoop := false
      for wi in [0 : min preWrites.size 24] do
        if foundForLoop then break
        let wIdx := preWrites[wi]!
        let wIns := insts[wIdx]!
        let wPtrId := wIns.operands[0]!.toNat
        if spirvDependsOnLoopPhi insts defById loopBbs wPtrId then continue
        let (some (.wgPtr wVarId wVarNm wPtTy wOffs0), some (.wgPtr _ _ _ wOffs1)) :=
          (env0[wPtrId]?, env1[wPtrId]?) | continue
        let wBytes := spirvTypeBytes m wPtTy
        let (some wr0, some wr1) := (spirvPtrSpan? wOffs0 wBytes, spirvPtrSpan? wOffs1 wBytes) | continue
        for ri in [0 : min postReads.size 24] do
          if foundForLoop then break
          let rIdx := postReads[ri]!
          let rIns := insts[rIdx]!
          let rPtrId := rIns.operands[2]!.toNat
          if spirvDependsOnLoopPhi insts defById loopBbs rPtrId then continue
          let (some (.wgPtr rVarId _ rPtTy rOffs0), some (.wgPtr _ _ _ rOffs1)) :=
            (env0[rPtrId]?, env1[rPtrId]?) | continue
          if rVarId != wVarId then continue
          let rBytes := spirvTypeBytes m rPtTy
          let (some rr0, some rr1) := (spirvPtrSpan? rOffs0 rBytes, spirvPtrSpan? rOffs1 rBytes) | continue
          let rOpNm := if rIns.opcode == SPV_OP_COOP_MAT_LOAD_KHR then "OpCooperativeMatrixLoadKHR" else "OpLoad"
          let wOpNm := if wIns.opcode == SPV_OP_COOP_MAT_STORE_KHR then "OpCooperativeMatrixStoreKHR" else "OpStore"
          if let some finding :=
              checkLoopWarTwoWarp? hdrPc wIns.pc rIns.pc wVarNm
                s!"pc={rIns.pc}" s!"pc={wIns.pc}" rOpNm wOpNm wr0 wr1 rr0 rr1 then
            loopWarFindings := loopWarFindings.push finding
            errors := errors.push s!"LOOP-WAR-RACE pc={rIns.pc}: `{rOpNm}` at end of loop (hdr pc={hdrPc}) races across back-edge with `{wOpNm}` at pc={wIns.pc} on Workgroup `{wVarNm}` bytes [{finding.overlapLo}, {finding.overlapHi}) without trailing `OpControlBarrier(Workgroup)` (proved by `BarrierSoundness.checkLoopWarRaceFree_false_implies_race`)"
            errorSites := errorSites + 1
            seenHdrs := seenHdrs.insert hdrBb
            foundForLoop := true

  let barrierCertStatus :=
    if loopWarFindings.isEmpty then "none" else "counterexample_proved"

  return {
    name, arch := target.toArchString, target, execModel := execModelStr,
    localSize := localSz?, workgroupBytes := wgBytes, totalInstrs := insts.size,
    sites, conflictSites, unresolvedSites, errorSites,
    loopWarFindings, barrierCertStatus, errors, warnings
  }

/-- Audit all compute/kernel entry points in a binary SPIR-V `.spv` buffer. -/
def auditSpirvBytes (bs : ByteArray) (target : SpirvTarget) :
    Except String (Array SpirvKernelResult) := do
  let bin ← decodeSpirvBytes bs
  let m := parseSpirvModule bin
  let funcs := extractSpirvFunctions m
  let mut out : Array SpirvKernelResult := #[]
  for (em, fid, nm) in m.entryPoints do
    if em == 5 || em == 6 then -- GLCompute or Kernel
      if let some fInsts := funcs[fid]? then
        out := out.push (auditSpirvEntry m target em fid nm fInsts)
  if out.isEmpty then
    -- Fallback if module has functions without OpEntryPoint (e.g. linked library module)
    for (fid, fInsts) in funcs.toList do
      let nm := m.names[fid]?.getD s!"spv_fn_{fid}"
      out := out.push (auditSpirvEntry m target 5 fid nm fInsts)
  return out

/-! ### 6. JSON Serialization & Standalone Lean 4 Certificate Emission -/

def spirvKernelToJson (k : SpirvKernelResult) : String :=
  let siteJsons := k.sites.toList.map fun s =>
    let isSt := s.kind == .store
    "{" ++ String.intercalate "," [
      s!"\"pc\":{s.pc}",
      s!"\"opcode\":{jsonStr s.opcode}",
      s!"\"var_name\":{jsonStr s.varName}",
      s!"\"kind\":\"{reprStr s.kind}\"",
      s!"\"is_store\":{isSt}",
      s!"\"access_bytes\":{s.accessBytes}",
      s!"\"in_loop\":{s.inLoop}",
      s!"\"resolved\":{s.resolved}",
      s!"\"bank_conflict_free\":{s.bankConflictFree}",
      s!"\"max_way\":{s.maxWay}",
      s!"\"excess_wavefronts\":{s.excessWavefronts}",
      s!"\"misaligned\":{s.misaligned}",
      s!"\"write_race\":{s.writeRace}"
    ] ++ "}"
  let loopWarJson := "[" ++ String.intercalate "," (k.loopWarFindings.toList.map jsonLoopWarFinding) ++ "]"
  let resolvedCnt := k.sites.size - k.unresolvedSites
  let covJson := ({
    sitesTotal := k.sites.size,
    sitesModeled := resolvedCnt,
    sitesUnresolved := k.unresolvedSites,
    unmodeledOps := 0,
    addrIrCertStatus := "none",
    barrierCertStatus := k.barrierCertStatus
  } : CertCoverage).toJson
  let boundaryJson := jsonVerificationBoundary
    ["layout_bank_conflicts", "alignment", "write_race_freedom", "workgroup_memory_limits", "loop_war_races"]
    []
  let hotConflicts := k.sites.foldl (fun acc s => if s.inLoop && !s.bankConflictFree then acc + 1 else acc) 0
  "{" ++ String.intercalate "," [
    s!"\"name\":{jsonStr k.name}",
    s!"\"arch\":{jsonStr k.arch}",
    s!"\"exec_model\":{jsonStr k.execModel}",
    s!"\"workgroup_bytes\":{k.workgroupBytes}",
    s!"\"ok\":{k.errors.isEmpty}",
    s!"\"total_instrs\":{k.totalInstrs}",
    s!"\"conflicts\":{k.conflictSites}",
    s!"\"hot_conflicts\":{hotConflicts}",
    s!"\"conflict_sites\":{k.conflictSites}",
    s!"\"unresolved_sites\":{k.unresolvedSites}",
    s!"\"error_sites\":{k.errorSites}",
    s!"\"smem_sites_total\":{k.sites.size}",
    s!"\"smem_sites_sliced\":{resolvedCnt}",
    s!"\"resolved_sites\":{resolvedCnt}",
    s!"\"smem_sites_bank_conflicts\":{k.conflictSites}",
    s!"\"verification_boundary\":{boundaryJson}",
    s!"\"cert_coverage\":{covJson}",
    s!"\"errors\":{jsonStrList k.errors.toList}",
    s!"\"sites\":[{String.intercalate "," siteJsons}]",
    s!"\"loop_war_findings\":{loopWarJson}",
    s!"\"warnings\":{jsonStrList k.warnings.toList}"
  ] ++ "}"

/-- Emit a standalone kernel-checkable Lean 4 certificate for audited SPIR-V kernels. -/
def emitSpirvLeanCert (ks : Array SpirvKernelResult) (maxCertSites : Nat := 32) : String := Id.run do
  let hasWave64 := ks.any (fun k => k.target.isWave64)
  let hasLoopWar := ks.any (fun k => !k.loopWarFindings.isEmpty)
  let mut lines : Array String := #["import TileCert.Hardware.BankModel"]
  if hasWave64 then lines := lines.push "import TileCert.Hardware.AmdLdsModel"
  if hasLoopWar then lines := lines.push "import TileCert.Isa.BarrierSoundness"
  lines := lines ++ #[
    "",
    "/-!",
    "  Auto-generated TileCert Proof-Carrying SPIR-V Audit Certificate",
    "  Independently kernel-checkable via `lake env lean <this_file.lean>`.",
    "  Zero `sorry`, zero `native_decide`.",
    "-/",
    "",
    if hasLoopWar then "open TileCert.Hardware TileCert.Isa" else "open TileCert.Hardware",
    "set_option maxRecDepth 8192",
    "",
    "namespace TileCert.Cert.Spirv",
    ""
  ]
  let mut kIdx := 0
  for k in ks do
    let kTag := sanitizeIdent k.name
    let mask := k.target.activeMask
    let mut emitted := 0
    for s in k.sites do
      if emitted ≥ maxCertSites then break
      if !s.resolved || !s.bankConflictFree then continue
      if s.opcode.startsWith "OpCooperativeMatrix" then continue
      let sMask := if s.activeMask == 0 then mask else s.activeMask
      let kindCtor := match s.kind with | .load => ".load" | .store => ".store" | .atomic => ".atomic"
      if k.target.isWave64 && s.sampleAddrs.size == 64 then
        let archCtor := if k.target == .amdCdna4 then "AmdGpuArch.cdna4" else "AmdGpuArch.cdna3"
        let wCtor := match bytesToAmdWidth s.accessBytes with
          | .b8 => ".b8" | .b16 => ".b16" | .b32 => ".b32"
          | .b64 => ".b64" | .b96 => ".b96" | .b128 => ".b128"
        let arrStr := String.intercalate ", " (s.sampleAddrs.toList.map toString)
        lines := lines.push s!"/-- Verified SPIR-V `{s.opcode}` (`{sanitizeCommentStr s.varName}`) at pc={s.pc} ({k.arch}). -/"
        lines := lines.push s!"theorem k{kIdx}_{kTag}_pc{s.pc}_bcf :"
        lines := lines.push s!"    MaskedAmdLdsConflictFree {archCtor} {kindCtor} {wCtor} {sMask} (fun l => (#[{arrStr}] : Array Nat)[l.val]!) :="
        lines := lines.push s!"  (fastMaskedAmdLdsStats_bcf_iff {archCtor} {kindCtor} {wCtor} {sMask} _).mp (by decide)"
        lines := lines.push ""
        emitted := emitted + 1
      else if !k.target.isWave64 && s.sampleAddrs.size ≥ 16 then
        let padded := Array.ofFn fun (i : Fin 32) => s.sampleAddrs.getD i.val 0
        let wCtor := match bytesToNvidiaWidth s.accessBytes with
          | .b8 => ".b8" | .b16 => ".b16" | .b32 => ".b32" | .b64 => ".b64" | _ => ".b128"
        let arrStr := String.intercalate ", " (padded.toList.map toString)
        lines := lines.push s!"/-- Verified SPIR-V `{s.opcode}` (`{sanitizeCommentStr s.varName}`) at pc={s.pc} ({k.arch}). -/"
        lines := lines.push s!"theorem k{kIdx}_{kTag}_pc{s.pc}_bcf :"
        lines := lines.push s!"    MaskedBankConflictFree {kindCtor} {wCtor} {sMask} (fun l => (#[{arrStr}] : Array Nat)[l.val]!) :="
        lines := lines.push s!"  (fastMaskedBankStats_bcf_iff {kindCtor} {wCtor} {sMask} _).mp (by decide)"
        lines := lines.push ""
        emitted := emitted + 1
    if !k.loopWarFindings.isEmpty then
      lines := lines ++ emitLoopWarCertLines kIdx kTag "SPIR-V Workgroup" k.loopWarFindings
    kIdx := kIdx + 1
  lines := lines.push "end TileCert.Cert.Spirv"
  return String.intercalate "\n" lines.toList ++ "\n"

end TileCert.Isa.Spirv
