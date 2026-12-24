/-
  TileCert/Isa/Ptx/Parse.lean — Native compiled NVPTX and DWARF lineinfo parser.
-/
import TileCert.Isa.Ptx.Semantics

namespace TileCert.Isa

open TileCert.Hardware

/-! ### 3. Native Compiled NVPTX Parser, CFG-Aware Symbolic Slicer & Auditor -/

@[inline] def trimS (s : String) : String := trimStr s
@[inline] def hasSub (s sub : String) : Bool := fastHasSub s sub
@[inline] def parseIntConst? (s : String) : Option Int := parseIntHexDec? s
@[inline] def splitFirstWsPtx (s : String) : (String × String) := fastSplitFirstWs s
@[inline] def splitPtxOperands (s : String) : List String := (splitDelimitedOps s 123 125 91 93).toList

def splitPtxStmts (line : String) : List String := Id.run do
  let n := line.utf8ByteSize
  let mut out : Array String := #[]
  let mut start := 0
  let mut depth : Nat := 0
  let mut i := 0
  while i < n do
    let b := fastByteAt line i
    if b == 123 then depth := depth + 1
    else if b == 125 then depth := depth - 1
    else if b == 59 && depth == 0 then
      let tok := fastTrimSlice line start i
      if !tok.isEmpty then out := out.push tok
      start := i + 1
    i := i + 1
  let tok := fastTrimSlice line start n
  if !tok.isEmpty then out := out.push tok
  return out.toList

/-- Strip `/* ... */` block comments and `//` line comments from PTX text using zero-`List`
    `ByteArray.copySlice` spans (handles 17 MB+ PTX files in milliseconds). -/
def stripPtxComments (ptx : String) : String := Id.run do
  let bytes := ptx.toUTF8
  let n := bytes.size
  let mut out := ByteArray.emptyWithCapacity n
  let mut spanStart := 0
  let mut i := 0
  let mut inBlock := false
  let mut inLine := false
  while i < n do
    let b := bytes.get! i
    if inBlock then
      if b == 42 && i + 1 < n && bytes.get! (i + 1) == 47 then
        inBlock := false
        i := i + 2
        spanStart := i
      else
        if b == 10 then out := out.push 10
        i := i + 1
    else if inLine then
      if b == 10 then
        inLine := false
        out := out.push 10
        i := i + 1
        spanStart := i
      else
        i := i + 1
    else
      if b == 47 && i + 1 < n && bytes.get! (i + 1) == 42 then
        if i > spanStart then
          out := ByteArray.copySlice bytes spanStart out out.size (i - spanStart) false
        inBlock := true
        i := i + 2
      else if b == 47 && i + 1 < n && bytes.get! (i + 1) == 47 then
        if i > spanStart then
          out := ByteArray.copySlice bytes spanStart out out.size (i - spanStart) false
        inLine := true
        i := i + 2
      else
        i := i + 1
  if !inBlock && !inLine && n > spanStart then
    out := ByteArray.copySlice bytes spanStart out out.size (n - spanStart) false
  return (String.fromUTF8? out).getD ""

def ptxTypeBytes (t : String) : Nat :=
  let s := if t.startsWith "." then (t.drop 1).toString else t
  match s with
  | "b8" | "u8" | "s8" | "e4m3" | "e5m2" | "pred" => 1
  | "b16" | "u16" | "s16" | "f16" | "bf16" => 2
  | "b32" | "u32" | "s32" | "f32" | "tf32" => 4
  | "b64" | "u64" | "s64" | "f64" => 8
  | "b128" | "v4" => 16
  | _ => 4

def ptxAccessBytes (op : String) : Nat :=
  if hasSub op "ldmatrix" || hasSub op "stmatrix" then 16
  else if op.startsWith "atom." || op.startsWith "red." then
    if hasSub op ".b64" || hasSub op ".u64" || hasSub op ".s64" || hasSub op ".f64" then 8
    else if hasSub op ".f16x2" || hasSub op ".bf16x2" then 4
    else if hasSub op ".b16" || hasSub op ".u16" || hasSub op ".s16" || hasSub op ".f16" || hasSub op ".bf16" then 2
    else 4
  else if hasSub op ".v8." || hasSub op ".b256" then
    if hasSub op ".u32" || hasSub op ".s32" || hasSub op ".b32" || hasSub op ".f32" || hasSub op ".b256" then 32
    else if hasSub op ".u16" || hasSub op ".s16" || hasSub op ".b16" || hasSub op ".f16" || hasSub op ".bf16" then 16
    else if hasSub op ".u8" || hasSub op ".s8" || hasSub op ".b8" then 8
    else 32
  else if hasSub op ".v4." then
    if hasSub op ".u64" || hasSub op ".s64" || hasSub op ".b64" || hasSub op ".f64" then 32
    else if hasSub op ".u32" || hasSub op ".s32" || hasSub op ".b32" || hasSub op ".f32" then 16
    else if hasSub op ".u16" || hasSub op ".s16" || hasSub op ".b16" || hasSub op ".f16" || hasSub op ".bf16" then 8
    else if hasSub op ".u8" || hasSub op ".s8" || hasSub op ".b8" then 4
    else 16
  else if hasSub op ".v2." then
    if hasSub op ".u64" || hasSub op ".s64" || hasSub op ".b64" || hasSub op ".f64" then 16
    else if hasSub op ".u32" || hasSub op ".s32" || hasSub op ".b32" || hasSub op ".f32" then 8
    else if hasSub op ".u16" || hasSub op ".s16" || hasSub op ".b16" || hasSub op ".f16" || hasSub op ".bf16" then 4
    else if hasSub op ".u8" || hasSub op ".s8" || hasSub op ".b8" then 2
    else 8
  else if hasSub op ".b128" || hasSub op ".v4.b32" then 16
  else if hasSub op ".u64" || hasSub op ".s64" || hasSub op ".b64" || hasSub op ".f64" then 8
  else if hasSub op ".f16x2" || hasSub op ".bf16x2" then 4
  else if hasSub op ".u32" || hasSub op ".s32" || hasSub op ".b32" || hasSub op ".f32" then 4
  else if hasSub op ".u16" || hasSub op ".s16" || hasSub op ".b16" || hasSub op ".f16" || hasSub op ".bf16" then 2
  else if hasSub op ".u8" || hasSub op ".s8" || hasSub op ".b8" then 1
  else 4

def accessWidthFromBytes (nb : Nat) : AccessWidth :=
  if nb ≥ 32 then .b256
  else if nb ≥ 16 then .b128
  else if nb == 8 then .b64
  else if nb == 2 then .b16
  else if nb == 1 then .b8
  else .b32

/-- Exact `AccessWidth` for NVPTX shared-memory instructions, preserving `ldmatrix`/`stmatrix`
    `.x1` (1 phase × lanes `0..7`), `.x2` (2 phases × lanes `0..15`), and `.x4` (4 phases × lanes `0..31`)
    so inactive pointer lanes in `.x1`/`.x2` never produce false-positive bank conflicts. -/
def ptxAccessWidth (op : String) : AccessWidth :=
  if hasSub op "ldmatrix" || hasSub op "stmatrix" then
    if hasSub op ".x1" then .ldmatrix_x1
    else if hasSub op ".x2" then .ldmatrix_x2
    else .ldmatrix_x4
  else
    accessWidthFromBytes (ptxAccessBytes op)

def parseAddrBracket (tok : String) : (String × Int) := Id.run do
  let t := trimS tok
  let n0 := t.utf8ByteSize
  let inner :=
    if n0 ≥ 2 && fastByteAt t 0 == 91 && fastByteAt t (n0 - 1) == 93 then
      fastTrimSlice t 1 (n0 - 1)
    else t
  let n := inner.utf8ByteSize
  let mut i := 0
  while i < n && isPtxIdentByte (fastByteAt inner i) do i := i + 1
  let reg := fastSlice inner 0 i
  let rest := fastTrimSlice inner i n
  if rest.isEmpty then return (inner, 0)
  let r0 := fastByteAt rest 0
  if r0 == 43 then
    match parseIntConst? (fastSlice rest 1 rest.utf8ByteSize) with
    | some v => return (reg, v)
    | none => return (inner, 0)
  else if r0 == 45 then
    match parseIntConst? (fastSlice rest 1 rest.utf8ByteSize) with
    | some v => return (reg, -v)
    | none => return (inner, 0)
  else return (inner, 0)

structure RawPtxInst where
  opcode     : String
  dst        : Option String
  srcs       : Array String
  pred       : Option String
  isLabel    : Bool
  label      : String
  raw        : String
  sourceFile : Option String := none
  sourceLine : Option Nat := none
  scopeId    : Nat := 0
  deriving Repr, Inhabited

structure PtxSmemDecl where
  name       : String
  elemBytes  : Nat
  count      : Nat
  totalBytes : Nat
  alignBytes : Nat
  isExtern   : Bool
  baseOffset : Nat := 0
  deriving Repr

def isSmemDeclLine (ln : String) : Bool :=
  let s := trimS ln
  s.startsWith ".shared" || s.startsWith ".extern .shared" ||
  s.startsWith ".visible .shared" || s.startsWith ".weak .shared" ||
  s.startsWith ".common .shared" || s.startsWith ".visible .extern .shared"

def parseSmemDecl? (ln : String) : Option PtxSmemDecl := Id.run do
  let mut s := trimS ln
  if s.endsWith ";" then s := trimS (s.dropEnd 1).toString
  let mut isExt := false
  let mut stripping := true
  while stripping do
    if s.startsWith ".extern" then
      isExt := true
      let (_, rest) := splitFirstWsPtx s
      s := rest
    else if s.startsWith ".visible" || s.startsWith ".weak" || s.startsWith ".common" then
      let (_, rest) := splitFirstWsPtx s
      s := rest
    else
      stripping := false
  if !s.startsWith ".shared" then return none
  let (_, rest0) := splitFirstWsPtx s
  let mut cur := rest0
  let mut alignB := 1
  let mut vecLen := 1
  let mut doneMods := false
  while !doneMods do
    let (tok, rest) := splitFirstWsPtx cur
    if tok == ".align" then
      let (alTok, r2) := splitFirstWsPtx rest
      if let some a := parseNatHexDec? alTok then alignB := a
      cur := r2
    else if tok == ".v2" then
      vecLen := 2; cur := rest
    else if tok == ".v4" then
      vecLen := 4; cur := rest
    else if tok == ".v8" then
      vecLen := 8; cur := rest
    else
      doneMods := true
  let (tyTok, r3) := splitFirstWsPtx cur
  if !tyTok.startsWith "." then return none
  let eb := vecLen * ptxTypeBytes tyTok
  let restName := trimS r3
  if restName.isEmpty then return none
  match restName.splitOn "[" with
  | [nm] =>
      let n := trimS nm
      if n.isEmpty then return none
      if isExt then return some { name := n, elemBytes := eb, count := 0, totalBytes := 0, alignBytes := alignB, isExtern := true }
      return some { name := n, elemBytes := eb, count := 1, totalBytes := eb, alignBytes := alignB, isExtern := false }
  | nm :: cntPart :: _ =>
      let n := trimS nm
      let cntStr := match cntPart.splitOn "]" with | h :: _ => trimS h | [] => ""
      if isExt || cntStr.isEmpty then
        return some { name := n, elemBytes := eb, count := 0, totalBytes := 0, alignBytes := alignB, isExtern := true }
      match parseNatHexDec? cntStr with
      | some c => return some { name := n, elemBytes := eb, count := c, totalBytes := eb * c, alignBytes := alignB, isExtern := false }
      | none => return none
  | _ => return none

def parsePtxFileDirective? (ln : String) : Option (Nat × String) :=
  let s := trimS ln
  let (kw, rest) := splitFirstWsPtx s
  if kw != ".file" then none
  else
    let (idTok, tail) := splitFirstWsPtx rest
    let idClean := if idTok.endsWith "," then trimS (idTok.dropEnd 1).toString else idTok
    match parseNatHexDec? idClean with
    | none => none
    | some fid =>
        match extractQuotedStrings tail with
        | [p] => some (fid, p)
        | dir :: fname :: _ =>
            if dir.isEmpty || fname.startsWith "/" then some (fid, fname)
            else if dir.endsWith "/" then some (fid, dir ++ fname)
            else some (fid, dir ++ "/" ++ fname)
        | [] => none

/-- Parse a PTX `.loc` directive, returning `(primaryFid, primaryLine, inlinedAtFrames)`.
    Handles `.loc <fid> <line> <col>, function_name ..., inlined_at <ufid> <uline> <ucol>`. -/
def parsePtxLocDirective? (ln : String) : Option (Nat × Nat × List (Nat × Nat)) :=
  let s := trimS ln
  let (kw, rest) := splitFirstWsPtx s
  if kw != ".loc" then none
  else
    let cleanTok (t : String) : String :=
      let t1 := if t.endsWith "," || t.endsWith ";" then (t.dropEnd 1).toString else t
      trimS t1
    let (fTok, r1) := splitFirstWsPtx rest
    let (lTok, r2) := splitFirstWsPtx r1
    match parseNatHexDec? (cleanTok fTok), parseNatHexDec? (cleanTok lTok) with
    | some fid, some lineNo =>
        let inlined : List (Nat × Nat) :=
          match r2.splitOn "inlined_at" with
          | [] | [_] => []
          | _ :: tailParts =>
              tailParts.filterMap fun part =>
                let (ufTok, ur1) := splitFirstWsPtx (trimS part)
                let (ulTok, _) := splitFirstWsPtx ur1
                match parseNatHexDec? (cleanTok ufTok), parseNatHexDec? (cleanTok ulTok) with
                | some ufid, some uline => some (ufid, uline)
                | _, _ => none
        some (fid, lineNo, inlined)
    | _, _ => none

/-- True only for genuine CTA-wide synchronizing barrier opcodes (`bar.sync`, `barrier.sync`,
    `barrier.cta.sync`). Explicitly excludes non-blocking `bar.arrive` and per-thread/warp
    `cp.async.wait_group`/`wait_all`, which do NOT synchronize other warps in the CTA. -/
def isCtaBarrierOpcode (op : String) : Bool :=
  op.startsWith "bar.sync" || op.startsWith "barrier.sync" || op.startsWith "barrier.cta.sync"

/-- True iff `ins` is an unconditional, whole-CTA barrier (`bar.sync 0` / `barrier.cta.sync 0` /
    `bar.sync.aligned 0`) with NO thread-count operand (`bar.sync a, b`), NO non-zero named
    barrier ID, and NO predicate guard (`@%p bar.sync`). Partial-CTA or predicated barriers
    must fail closed rather than receive a full-CTA initialization certificate. -/
def isFullCtaBarrierInst (ins : RawPtxInst) : Bool :=
  isCtaBarrierOpcode ins.opcode &&
  ins.pred.isNone &&
  ins.dst.isNone &&
  (ins.srcs.isEmpty || (ins.srcs.size == 1 && trimS ins.srcs[0]! == "0"))

/-- Any barrier or async-wait opcode that inhibits compiler instruction fusion across it. -/
def isBarrierOpcode (op : String) : Bool :=
  isCtaBarrierOpcode op ||
  op.startsWith "bar.arrive" || op.startsWith "barrier.arrive" ||
  op.startsWith "cp.async.wait_all" || op.startsWith "cp.async.wait_group"

def parseEntryName? (ln : String) : Option String :=
  let s0 := trimS ln
  let s :=
    if s0.startsWith ".visible" then (splitFirstWsPtx s0).2
    else if s0.startsWith ".weak" then (splitFirstWsPtx s0).2
    else s0
  if !s.startsWith ".entry" then none
  else
    let (_, rest) := splitFirstWsPtx s
    let nmPart := match rest.splitOn "(" with | h :: _ => trimS h | [] => ""
    if nmPart.isEmpty || !(rest.contains '(') then none else some nmPart

def isNoDstOpcode (op : String) : Bool :=
  let isPureBar :=
    (op.startsWith "bar." || op.startsWith "barrier.") &&
    !(op.startsWith "bar.red.") && !(op.startsWith "barrier.red.") &&
    (op.splitOn "test_wait").length == 1 && (op.splitOn "try_wait").length == 1
  let isPureMbar :=
    op.startsWith "mbarrier." &&
    (op.splitOn "test_wait").length == 1 && (op.splitOn "try_wait").length == 1 &&
    (op.splitOn "pending_count").length == 1 && !(op.startsWith "mbarrier.arrive")
  op.startsWith "st." || op.startsWith "red." || op.startsWith "cp.async" || op.startsWith "bra" ||
  op.startsWith "brx" ||
  isPureBar || op.startsWith "fence." ||
  op.startsWith "membar." || op.startsWith "griddepcontrol." || op == "ret" ||
  op.startsWith "ret." || op == "exit" || op.startsWith "exit." || op == "trap" ||
  op.startsWith "stmatrix" || op.startsWith "wgmma." || isPureMbar ||
  op.startsWith "tcgen05.st" || op.startsWith "tcgen05.alloc" ||
  op.startsWith "tcgen05.dealloc" || op.startsWith "tcgen05.relinquish" ||
  op.startsWith "tcgen05.mma" || op.startsWith "tcgen05.wait" ||
  op.startsWith "tcgen05.fence" || op.startsWith "tcgen05.commit" ||
  op.startsWith "tcgen05.cp"

/-- Check if `stmt` starts with `<label>:` (NOT `::` qualifier, NOT `.directive`). -/
def splitLeadingLabel? (stmt : String) : Option (String × String) := Id.run do
  let n := stmt.utf8ByteSize
  if n == 0 || fastByteAt stmt 0 == 46 then return none
  let mut i := 0
  while i < n && isPtxIdentByte (fastByteAt stmt i) do i := i + 1
  if i == 0 || i ≥ n || fastByteAt stmt i != 58 then return none
  if i + 1 < n && fastByteAt stmt (i + 1) == 58 then return none
  return some (fastSlice stmt 0 i, fastTrimSlice stmt (i + 1) n)

structure ParsedPtxKernel where
  name         : String
  rawLines     : Array String
  insts        : Array RawPtxInst
  labels       : Std.HashMap String Nat
  scopedLabels : Std.HashMap (Nat × String) Nat := {}
  smemDecls    : Std.HashMap String PtxSmemDecl
  staticSmem   : Nat
  minLargeAlign : Option Nat
  ntidX?            : Option Nat := none
  ntidY?            : Option Nat := none
  ntidZ?            : Option Nat := none
  maxThreadsPerCta? : Option Nat := none
  predDecls         : Array String := #[]

/-- Parse `.reqntid X[, Y[, Z]]` or `.maxntid X[, Y[, Z]]` directive into `(isReq, x, y, z)`.
    Note: per NVIDIA PTX ISA, `.reqntid` fixes exact per-dimension CTA extents `(x, y, z)`,
    whereas `.maxntid` only bounds the *total* CTA thread count `ntid.x * ntid.y * ntid.z ≤ x * y * z`. -/
def parsePtxNtidDirective? (stmt : String) : Option (Bool × Nat × Nat × Nat) := Id.run do
  let s := trimS stmt
  let (isReq, rest?) : (Bool × Option String) :=
    if s.startsWith ".reqntid" then (true, some (trimS (fastSlice s 8 s.utf8ByteSize)))
    else if s.startsWith ".maxntid" then (false, some (trimS (fastSlice s 8 s.utf8ByteSize)))
    else (false, none)
  let some rest := rest? | return none
  let parts := rest.splitOn ","
  let parseDim (raw : String) : Option Nat :=
    let t := trimS raw
    let (tok, _) := splitFirstWsPtx t
    tok.toNat?
  match parts with
  | xStr :: yStr :: zStr :: _ =>
      if let some x := parseDim xStr then
        return some (isReq, x, (parseDim yStr).getD 1, (parseDim zStr).getD 1)
      return none
  | xStr :: yStr :: [] =>
      if let some x := parseDim xStr then
        return some (isReq, x, (parseDim yStr).getD 1, 1)
      return none
  | xStr :: [] =>
      if let some x := parseDim xStr then
        return some (isReq, x, 1, 1)
      return none
  | [] => return none

def resolvePtxLabel? (k : ParsedPtxKernel) (fromPc : Nat) (lbl : String) : Option Nat :=
  let sc := if fromPc < k.insts.size then k.insts[fromPc]!.scopeId else 0
  if sc > 0 then
    match k.scopedLabels[(sc, lbl)]? with
    | some pc => some pc
    | none => k.labels[lbl]?
  else
    k.labels[lbl]?

def parsePtxKernelBody (name : String) (rawLines : Array String)
    (globalSmem : Std.HashMap String PtxSmemDecl)
    (fileTable0 : Std.HashMap Nat String := {}) : ParsedPtxKernel := Id.run do
  let mut insts : Array RawPtxInst := Array.mkEmpty (rawLines.size / 2 + 8)
  let mut labels : Std.HashMap String Nat := {}
  let mut scopedLabels : Std.HashMap (Nat × String) Nat := {}
  let mut scopeStack : Array Nat := #[0]
  let mut nextScopeId : Nat := 1
  let mut smemDecls : Std.HashMap String PtxSmemDecl := {}
  let mut nextOff : Nat := 0
  for (k, d) in globalSmem.toList do
    if !d.isExtern then
      let d' := { d with baseOffset := nextOff }
      smemDecls := smemDecls.insert k d'
      nextOff := ((nextOff + max d.totalBytes 16 + 127) / 128) * 128
    else
      smemDecls := smemDecls.insert k d

  let mut localStaticSmem : Nat := 0
  let mut minLargeAlign : Option Nat := none
  let mut ntidX? : Option Nat := none
  let mut ntidY? : Option Nat := none
  let mut ntidZ? : Option Nat := none
  let mut maxThreadsPerCta? : Option Nat := none
  let mut predDecls : Array String := #[]
  let mut fileTable := fileTable0
  let mut isLibCache : Std.HashMap Nat Bool := {}
  for (fid, fpath) in fileTable0.toList do
    isLibCache := isLibCache.insert fid (TileCert.Isa.isLibraryOrHeaderPath fpath)
  let mut curFile? : Option String := none
  let mut curLine? : Option Nat := none

  for raw in rawLines do
    let mut stripped := trimS raw
    if stripped.isEmpty then continue
    if stripped == "{" then
      scopeStack := scopeStack.push nextScopeId
      nextScopeId := nextScopeId + 1
      continue
    if stripped == "}" then
      if scopeStack.size > 1 then scopeStack := scopeStack.pop
      continue
    -- Fast skip for `.reg`/`.param`/`.local`/`.pragma`/`.align` declarations (huge in mega-PTX)
    if fastByteAt stripped 0 == 46 && !fastHasSub stripped ";" then
      let b1 := fastByteAt stripped 1
      if b1 != 108 && b1 != 102 && b1 != 115 && b1 != 101 && b1 != 118 && b1 != 119 && b1 != 99 &&
         b1 != 114 && b1 != 109 then
        continue
    if fastByteAt stripped 0 == 46 then
      if stripped.startsWith ".reg" && fastHasSub stripped ".pred" then
        let cleaned := stripped.replace ";" " " |>.replace "," " "
        for tok in cleaned.splitOn " " do
          let t := trimS tok
          if t.startsWith "%" then
            let base :=
              match t.splitOn "<" with
              | h :: _ => match h.splitOn "[" with | hb :: _ => hb | [] => h
              | [] => t
            if !base.isEmpty && !predDecls.contains base then
              predDecls := predDecls.push base
      if stripped.startsWith ".reg" || stripped.startsWith ".param" ||
         stripped.startsWith ".local" || stripped.startsWith ".pragma" then
        if !fastHasSub stripped "{" && !fastHasSub stripped "}" then
          continue
    let mut popAfter := false
    if stripped.startsWith "{" && !(trimS (fastSlice stripped 1 stripped.utf8ByteSize)).startsWith "%" then
      scopeStack := scopeStack.push nextScopeId
      nextScopeId := nextScopeId + 1
      stripped := trimS (fastSlice stripped 1 stripped.utf8ByteSize)
    if stripped.endsWith "}" then
      let before := trimS (fastSlice stripped 0 (stripped.utf8ByteSize - 1))
      if !before.endsWith "%" && !(hasSub before "{") then
        stripped := before
        popAfter := true
    let curScope := scopeStack.back?.getD 0
    if !stripped.isEmpty then
      for stmt0 in splitPtxStmts stripped do
        let mut stmt := trimS stmt0
        if stmt.isEmpty || stmt == "{" || stmt == "}" then continue
        if let some (lbl, rest) := splitLeadingLabel? stmt then
          if curScope > 0 then
            scopedLabels := scopedLabels.insert (curScope, lbl) insts.size
          else
            labels := labels.insert lbl insts.size
          insts := insts.push {
            opcode := "LABEL", dst := none, srcs := #[], pred := none,
            isLabel := true, label := lbl, raw := lbl ++ ":",
            sourceFile := curFile?, sourceLine := curLine?, scopeId := curScope
          }
          stmt := rest
          if stmt.isEmpty then continue
        if fastByteAt stmt 0 == 46 then
          if stmt.startsWith ".reqntid" || stmt.startsWith ".maxntid" then
            if let some (isReq, nx, ny, nz) := parsePtxNtidDirective? stmt then
              let total := min 1024 (max 1 (nx * max 1 ny * max 1 nz))
              maxThreadsPerCta? := some total
              if isReq then
                ntidX? := some nx
                ntidY? := some ny
                ntidZ? := some nz
            continue
          if stmt.startsWith ".file" then
            if let some (fid, fpath) := parsePtxFileDirective? stmt then
              fileTable := fileTable.insert fid fpath
              isLibCache := isLibCache.insert fid (TileCert.Isa.isLibraryOrHeaderPath fpath)
            continue
          if stmt.startsWith ".loc" then
            if let some (fid, lno, inlined) := parsePtxLocDirective? stmt then
              let pf? := fileTable[fid]?
              let primaryIsLib := isLibCache.getD fid true
              let userLoc? :=
                if primaryIsLib || pf?.isNone then
                  inlined.findSome? fun (ufid, uline) =>
                    if !(isLibCache.getD ufid true) then
                      (fileTable[ufid]?).map (fun uf => (uf, uline))
                    else none
                else none
              match userLoc? with
              | some (uf, ul) =>
                  curFile? := some uf
                  curLine? := some ul
              | none =>
                  curFile? := pf?
                  curLine? := some lno
            continue
          if isSmemDeclLine stmt then
            if let some d := parseSmemDecl? stmt then
              if !d.isExtern then
                let d' := { d with baseOffset := nextOff }
                smemDecls := smemDecls.insert d.name d'
                nextOff := ((nextOff + max d.totalBytes 16 + 127) / 128) * 128
                localStaticSmem := localStaticSmem + d.totalBytes
                if d.totalBytes ≥ 128 then
                  minLargeAlign := some (match minLargeAlign with | some m => min m d.alignBytes | none => d.alignBytes)
              else
                smemDecls := smemDecls.insert d.name d
            continue
          continue
        let mut pred? : Option String := none
        if fastByteAt stmt 0 == 64 then
          let (pTok, rest) := splitFirstWsPtx stmt
          if pTok.utf8ByteSize > 1 && !rest.isEmpty then
            pred? := some pTok
            stmt := rest
        let splitOpcodeAndTail (s : String) : String × String := Id.run do
          let n := s.utf8ByteSize
          let mut i := 0
          while i < n do
            let b := fastByteAt s i
            if isAsciiWs b || b == 123 || b == 91 then break
            i := i + 1
          return (fastSlice s 0 i, fastTrimSlice s i n)
        let (op, tail) := splitOpcodeAndTail stmt
        if op.isEmpty then continue
        let ops := (splitPtxOperands tail).toArray
        if isNoDstOpcode op then
          insts := insts.push {
            opcode := op, dst := none, srcs := ops, pred := pred?,
            isLabel := false, label := "", raw := stmt,
            sourceFile := curFile?, sourceLine := curLine?, scopeId := curScope
          }
        else
          let dst := ops[0]?
          let srcs := if ops.size > 1 then ops.extract 1 ops.size else #[]
          insts := insts.push {
            opcode := op, dst := dst, srcs := srcs, pred := pred?,
            isLabel := false, label := "", raw := stmt,
            sourceFile := curFile?, sourceLine := curLine?, scopeId := curScope
          }
    if popAfter && scopeStack.size > 1 then
      scopeStack := scopeStack.pop

  -- Include module-scope static `.shared` declarations referenced by this kernel
  for (gnm, gd) in globalSmem.toList do
    if !gd.isExtern && gd.totalBytes > 0 then
      let referenced := insts.any (fun ins =>
        !ins.isLabel && (ins.srcs.any (fun s => hasSub s gnm) || hasSub ins.raw gnm))
      if referenced then
        localStaticSmem := localStaticSmem + gd.totalBytes
        if gd.totalBytes ≥ 128 then
          minLargeAlign := some (match minLargeAlign with | some m => min m gd.alignBytes | none => gd.alignBytes)

  return {
    name := name, rawLines := rawLines, insts := insts, labels := labels,
    scopedLabels := scopedLabels,
    smemDecls := smemDecls, staticSmem := localStaticSmem, minLargeAlign := minLargeAlign,
    ntidX? := ntidX?, ntidY? := ntidY?, ntidZ? := ntidZ?, maxThreadsPerCta? := maxThreadsPerCta?,
    predDecls := predDecls
  }

/-- Fast single-pass scan extracting raw `(kernelName, bodyLines)` spans plus module-level
    `.shared` and DWARF `.file` tables without parsing kernel bodies (enabling pre-parse
    `--first-party-only` filtering and load-balanced parallel kernel parsing). -/
def scanPtxRawEntries (ptx : String) :
    Array (String × Array String) × Std.HashMap String PtxSmemDecl × Std.HashMap Nat String := Id.run do
  let clean := stripPtxComments ptx
  let lines := fastSplitLines clean
  let mut globalSmem : Std.HashMap String PtxSmemDecl := {}
  let mut fileTable : Std.HashMap Nat String := {}
  let mut out : Array (String × Array String) := #[]
  let mut i := 0
  while i < lines.size do
    let rawLn := lines[i]!
    if firstNonWsByte rawLn != 46 then
      i := i + 1
      continue
    let ln := trimS rawLn
    if ln.startsWith ".file" then
      if let some (fid, fpath) := parsePtxFileDirective? ln then
        fileTable := fileTable.insert fid fpath
      i := i + 1
      continue
    if isSmemDeclLine ln then
      if let some d := parseSmemDecl? ln then
        globalSmem := globalSmem.insert d.name d
      i := i + 1
      continue
    match parseEntryName? ln with
    | none => i := i + 1
    | some kname =>
        let mut hdrIdx := i
        while hdrIdx < lines.size && !(fastHasSub lines[hdrIdx]! "{") && !(fastHasSub lines[hdrIdx]! ";") do
          hdrIdx := hdrIdx + 1
        if hdrIdx ≥ lines.size then break
        let hLine := lines[hdrIdx]!
        if fastHasSub hLine ";" && !(fastHasSub hLine "{") then
          i := hdrIdx + 1
          continue
        let mut body : Array String := #[]
        -- Preserve `.reqntid` / `.maxntid` directives appearing in the `.entry` header before `{`
        for hi in [i : hdrIdx + 1] do
          let hl := lines[hi]!
          let hPrefix :=
            if hi == hdrIdx then
              match hl.splitOn "{" with
              | pre :: _ => pre
              | [] => hl
            else hl
          for kw in [".reqntid", ".maxntid"] do
            if fastHasSub hPrefix kw then
              match hPrefix.splitOn kw with
              | _ :: tail :: _ => body := body.push (kw ++ tail)
              | _ => pure ()
        let mut depth : Int := Int.ofNat (fastCountByte hLine 123) - Int.ofNat (fastCountByte hLine 125)
        match hLine.splitOn "{" with
        | _ :: restParts =>
            let after := String.intercalate "{" restParts
            if depth > 0 then
              if !(trimS after).isEmpty then body := body.push after
            else
              -- Single-line `.entry k() { ... }` body: extract up to matching `}`
              let trimmed :=
                let partsR := after.splitOn "}"
                if partsR.length > 1 then
                  String.intercalate "}" (partsR.take (partsR.length - 1))
                else after
              if !(trimS trimmed).isEmpty then body := body.push trimmed
        | _ => pure ()
        let mut j := hdrIdx + 1
        while j < lines.size && depth > 0 do
          let cur := lines[j]!
          depth := depth + Int.ofNat (fastCountByte cur 123) - Int.ofNat (fastCountByte cur 125)
          if depth > 0 then body := body.push cur
          j := j + 1
        out := out.push (kname, body)
        i := j
  return (out, globalSmem, fileTable)

/-- Split a PTX module into parsed `.entry` kernels. -/
def parsePtxModuleEntries (ptx : String) : Array ParsedPtxKernel :=
  let (rawEntries, globalSmem, fileTable) := scanPtxRawEntries ptx
  rawEntries.map fun (kname, body) => parsePtxKernelBody kname body globalSmem fileTable


end TileCert.Isa
