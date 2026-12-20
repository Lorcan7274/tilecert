/-
  TileCert/Cli/AuditCommon.lean
  =============================
  Shared I/O helpers, CLI option parsing (`AuditOpts`, `--assume`, `--baseline`),
  baseline finding-key diffing, strict-mode escalation, and deduplicated terminal
  summary printing shared across PTX, AMDGPU, SASS, and TTGIR audit subcommands.
-/

import Std.Data.HashMap
import Std.Data.HashSet
import TileCert.Isa.PtxIsa
import TileCert.Isa.AmdIsa
import TileCert.Isa.SassIsa

namespace TileCert.Cli

open TileCert.Hardware TileCert.Isa

def readTextFileSafe (path : String) : IO (Except String String) := do
  try
    let bytes ← IO.FS.readBinFile path
    match String.fromUTF8? bytes with
    | some s => return .ok s
    | none =>
        return .error s!"'{path}' is not valid UTF-8 text (binary file? Use cuobjdump/llvm-objdump or `tilecert audit` for .cubin/.o/.so/.hsaco)"
  catch e =>
    return .error s!"failed to read '{path}': {e}"

def readStdinSafe : IO (Except String String) := do
  try
    let stdin ← IO.getStdin
    let mut chunks : ByteArray := ByteArray.empty
    let mut done := false
    while !done do
      let chunk ← stdin.read 65536
      if chunk.isEmpty then done := true
      else chunks := chunks ++ chunk
    match String.fromUTF8? chunks with
    | some s => return .ok s
    | none => return .error "<stdin> contains non-UTF-8 binary data"
  catch e =>
    return .error s!"failed to read <stdin>: {e}"

def writeFileSafe (path : String) (content : String) : IO (Except String Unit) := do
  try
    IO.FS.writeFile path content
    return .ok ()
  catch e =>
    return .error s!"failed to write '{path}': {e}"

def parseJsonNatAfter (chunk key : String) : Option Nat :=
  match chunk.splitOn ("\"" ++ key ++ "\":") with
  | _ :: rest :: _ =>
      let trimmed := rest.trimAsciiStart.toString
      let digits := String.ofList (trimmed.toList.takeWhile Char.isDigit)
      digits.toNat?
  | _ => none

def hasJsonBoolAfter (chunk key : String) (expected : Bool) : Bool :=
  let vStr := if expected then "true" else "false"
  fastHasSub chunk ("\"" ++ key ++ "\": " ++ vStr) ||
  fastHasSub chunk ("\"" ++ key ++ "\":" ++ vStr)

def extractBaselineKeysFromJson (txt : String) : Std.HashSet String := Id.run do
  let mut keys : Std.HashSet String := {}
  let kernelChunks :=
    let p1 := txt.splitOn "\"name\":\""
    if p1.length > 1 then p1.drop 1
    else (txt.splitOn "\"name\": \"").drop 1
  for kc in kernelChunks do
    let curKernel := match kc.splitOn "\"" with | h :: _ => h | [] => ""
    let siteChunks :=
      let s1 := kc.splitOn "\"opcode\":\""
      if s1.length > 1 then s1.drop 1
      else (kc.splitOn "\"opcode\": \"").drop 1
    for sc in siteChunks do
      let op := match sc.splitOn "\"" with | h :: _ => h | [] => ""
      let siteObj := match sc.splitOn "}" with | h :: _ => h | [] => sc
      if !op.isEmpty then
        if (parseJsonNatAfter siteObj "max_way").getD 1 > 1 ||
           (parseJsonNatAfter siteObj "excess_stall_cycles").getD 0 > 0 ||
           (parseJsonNatAfter siteObj "excess_wavefronts").getD 0 > 0 then
          keys := keys.insert s!"{curKernel}|bank_conflict|{op}"
        if hasJsonBoolAfter siteObj "bounds_ok" false then
          keys := keys.insert s!"{curKernel}|bounds_violation|{op}"
        if hasJsonBoolAfter siteObj "uninit_read" true then
          keys := keys.insert s!"{curKernel}|uninit_read|{op}"
        if hasJsonBoolAfter siteObj "misaligned" true || hasJsonBoolAfter siteObj "aligned" false then
          keys := keys.insert s!"{curKernel}|alignment_trap|{op}"
        if hasJsonBoolAfter siteObj "write_race" true || hasJsonBoolAfter siteObj "write_collision" true then
          keys := keys.insert s!"{curKernel}|write_race|{op}"
        if (fastHasSub siteObj "\"verdict\":\"ALWAYS_CONFLICT\"" ||
            fastHasSub siteObj "\"verdict\": \"ALWAYS_CONFLICT\"") &&
           hasJsonBoolAfter siteObj "periodicity_proved" true &&
           !(fastHasSub siteObj "\"kind\":\"atomic\"" || fastHasSub siteObj "\"kind\": \"atomic\"") then
          keys := keys.insert s!"{curKernel}|parametric_always_conflict|{op}"
    let errRest? :=
      match kc.splitOn "\"errors\":[" with
      | _ :: r :: _ => some r
      | _ =>
          match kc.splitOn "\"errors\": [" with
          | _ :: r :: _ => some r
          | _ => none
    if let some r := errRest? then
      let inner := match r.splitOn "]" with | h :: _ => h | [] => r
      if !inner.trimAscii.toString.isEmpty then
        for part in inner.splitOn "\"," do
          let clean := part.trimAscii.toString.replace "\"" ""
          if !clean.isEmpty then
            keys := keys.insert s!"{curKernel}|error|{clean}"
  return keys

def ptxCurrentFindingKeys (kernels : Array PtxKernelResult) : List String := Id.run do
  let mut keys : List String := []
  for k in kernels do
    for s in k.sites do
      if s.maxWay > 1 || s.excessWavefronts > 0 then
        keys := keys ++ [s!"{k.name}|bank_conflict|{s.opcode}"]
      if !s.boundsOk then
        keys := keys ++ [s!"{k.name}|bounds_violation|{s.opcode}"]
      if s.uninitRead then
        keys := keys ++ [s!"{k.name}|uninit_read|{s.opcode}"]
      if s.misaligned then
        keys := keys ++ [s!"{k.name}|alignment_trap|{s.opcode}"]
      if s.writeRace then
        keys := keys ++ [s!"{k.name}|write_race|{s.opcode}"]
    for ps in k.parametricSites do
      if ps.verdict == .alwaysConflict && ps.periodicityProved && ps.kind != .atomic then
        keys := keys ++ [s!"{k.name}|parametric_always_conflict|{ps.opcode}"]
    for e in k.errors do
      keys := keys ++ [s!"{k.name}|error|{e}"]
  return keys

def amdCurrentFindingKeys (kernels : Array AmdKernelResult) : List String := Id.run do
  let mut keys : List String := []
  for k in kernels do
    for s in k.sites do
      if s.maxWay > 1 || s.excessWavefronts > 0 then
        keys := keys ++ [s!"{k.name}|bank_conflict|{s.opcode}"]
      if !s.boundsOk then
        keys := keys ++ [s!"{k.name}|bounds_violation|{s.opcode}"]
      if s.uninitRead then
        keys := keys ++ [s!"{k.name}|uninit_read|{s.opcode}"]
      if !s.aligned then
        keys := keys ++ [s!"{k.name}|alignment_trap|{s.opcode}"]
      if s.writeCollision then
        keys := keys ++ [s!"{k.name}|write_race|{s.opcode}"]
    for ps in k.parametricSites do
      if ps.verdict == .alwaysConflict && ps.periodicityProved && ps.kind != .atomic then
        keys := keys ++ [s!"{k.name}|parametric_always_conflict|{ps.opcode}"]
    for e in k.errors do
      keys := keys ++ [s!"{k.name}|error|{e}"]
  return keys

def sassCurrentFindingKeys (kernels : Array SassKernelResult) (hotOnly : Bool := false) : List String := Id.run do
  let mut keys : List String := []
  for k in kernels do
    for s in k.sites do
      if hotOnly && !s.inLoop then continue
      if s.resolved && (s.maxWay > 1 || s.excessWavefronts > 0) then
        keys := keys ++ [s!"{k.name}|bank_conflict|{s.opcode}"]
      if s.misaligned then
        keys := keys ++ [s!"{k.name}|alignment_trap|{s.opcode}"]
      if s.writeRace then
        keys := keys ++ [s!"{k.name}|write_race|{s.opcode}"]
    for ps in k.parametricSites do
      if hotOnly && !ps.inLoop then continue
      if ps.verdict == .alwaysConflict then
        keys := keys ++ [s!"{k.name}|bank_conflict|{ps.opcode}"]
    for t in k.tmaSites do
      if !t.ok then
        keys := keys ++ [s!"{k.name}|tma_error|{t.opcode}"]
    for d in k.descSites do
      if !d.ok then
        keys := keys ++ [s!"{k.name}|descriptor_error|{d.opcode}"]
    for tm in k.tmemSites do
      if !tm.ok then
        keys := keys ++ [s!"{k.name}|tmem_error|{tm.opcode}"]
    for ov in k.overflowFindings do
      if ov.proved then
        keys := keys ++ [s!"{k.name}|{ov.kind.tag}|{ov.opcode}"]
  return keys

def parseAmdArchFlag? (s : String) : Option AmdGpuArch :=
  let a := s.toLower
  if a == "cdna4" || a == "gfx950" || a == "mi350" || a == "mi350x" || a == "mi355" || a == "mi355x" then some .cdna4
  else if a == "cdna3" || a == "gfx942" || a == "gfx940" || a == "gfx941" || a == "gfx90a" || a == "mi300" || a == "mi300x" then some .cdna3
  else none

inductive CliAssume where
  | constVal (name : String) (val : Nat)
  | aligned (name : String) (modBytes : Nat)

def parseAssumeFlag? (spec : String) : Option CliAssume :=
  match spec.splitOn "=" with
  | [lhsRaw, rhsRaw] =>
      let lhs := lhsRaw.trimAscii.toString
      let rhs := rhsRaw.trimAscii.toString
      match rhs.toNat? with
      | none => none
      | some rv =>
          match lhs.splitOn "%" with
          | [nmRaw] =>
              let nm := nmRaw.trimAscii.toString
              if nm.isEmpty then none else some (.constVal nm rv)
          | [nmRaw, modRaw] =>
              let nm := nmRaw.trimAscii.toString
              let md := modRaw.trimAscii.toString
              if nm.isEmpty || rv != 0 then none
              else match md.toNat? with
                | some m => if m > 0 then some (.aligned nm m) else none
                | none => none
          | _ => none
  | _ => none

structure AuditOpts where
  filePath       : Option String := none
  archRaw        : Option String := none
  maxSites       : Nat := 256
  jsonMode       : Bool := false
  sarifMode      : Bool := false
  hotOnly        : Bool := false
  firstPartyOnly : Bool := false
  checkGlobal    : Bool := false
  checkOverflow  : Bool := true
  lint           : Bool := false
  strictMode     : Bool := false
  suggestFix     : Bool := false
  certOut        : Option String := none
  sarifOut       : Option String := none
  maxCertSites   : Nat := 32
  threads        : Nat := 0
  baselinePath   : Option String := none
  constArgs      : List (String × Nat) := []
  alignedArgs    : List (String × Nat) := []

def parseAuditOpts (args : List String) (allowPtxFlags : Bool) : Except String AuditOpts := Id.run do
  let mut o : AuditOpts := {}
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--arch" :: v :: tl => o := { o with archRaw := some v }; rest := tl
    | "--assume" :: v :: tl =>
        match parseAssumeFlag? v with
        | some (.constVal nm val) => o := { o with constArgs := o.constArgs ++ [(nm, val)] }; rest := tl
        | some (.aligned nm modB) => o := { o with alignedArgs := o.alignedArgs ++ [(nm, modB)] }; rest := tl
        | none => return .error s!"invalid --assume '{v}' (expected name=val or name%mod=0)"
    | "--json" :: tl => o := { o with jsonMode := true }; rest := tl
    | "--format" :: "sarif" :: tl => o := { o with sarifMode := true }; rest := tl
    | "--format" :: "json" :: tl => o := { o with jsonMode := true }; rest := tl
    | "--format" :: v :: _ => return .error s!"unknown --format '{v}' (expected json|sarif)"
    | "--hot-only" :: tl => o := { o with hotOnly := true }; rest := tl
    | "--first-party-only" :: tl => o := { o with firstPartyOnly := true }; rest := tl
    | "--check-global" :: tl => o := { o with checkGlobal := true }; rest := tl
    | "--check-overflow" :: tl => o := { o with checkOverflow := true }; rest := tl
    | "--no-check-overflow" :: tl => o := { o with checkOverflow := false }; rest := tl
    | "--lint" :: tl => o := { o with lint := true }; rest := tl
    | "--no-lint" :: tl => o := { o with lint := false }; rest := tl
    | "--strict" :: tl => o := { o with strictMode := true }; rest := tl
    | "--suggest-fix" :: tl => o := { o with suggestFix := true }; rest := tl
    | "--emit-cert" :: v :: tl => o := { o with certOut := some v }; rest := tl
    | "--sarif-out" :: v :: tl => o := { o with sarifOut := some v }; rest := tl
    | "--baseline" :: v :: tl => o := { o with baselinePath := some v }; rest := tl
    | "--max-cert-sites" :: v :: tl =>
        match v.toNat? with
        | some n => o := { o with maxCertSites := n }; rest := tl
        | none => return .error s!"invalid --max-cert-sites '{v}'"
    | "--threads" :: v :: tl =>
        match v.toNat? with
        | some n => o := { o with threads := n }; rest := tl
        | none => return .error s!"invalid --threads '{v}'"
    | "--max-sites" :: v :: tl =>
        if !allowPtxFlags then return .error "unknown flag '--max-sites'"
        match v.toNat? with
        | some n => o := { o with maxSites := n }; rest := tl
        | none => return .error s!"invalid --max-sites '{v}'"
    | "--align-arg" :: v :: tl =>
        if !allowPtxFlags then return .error "unknown flag '--align-arg'"
        match v.splitOn ":" with
        | [nm, alStr] =>
            match alStr.toNat? with
            | some n =>
                if n > 0 then o := { o with alignedArgs := o.alignedArgs ++ [(nm, n)] }; rest := tl
                else return .error s!"invalid --align-arg '{v}' (alignment bytes must be > 0)"
            | none => return .error s!"invalid --align-arg '{v}' (expected name:bytes)"
        | _ => return .error s!"invalid --align-arg '{v}' (expected name:bytes)"
    | [tok] =>
        if tok == "--arch" || tok == "--assume" || tok == "--format" ||
           tok == "--emit-cert" || tok == "--sarif-out" || tok == "--baseline" ||
           tok == "--max-cert-sites" || tok == "--threads" ||
           (allowPtxFlags && (tok == "--max-sites" || tok == "--align-arg")) then
          return .error s!"missing argument for '{tok}'"
        else if tok != "-" && tok.startsWith "-" then
          return .error s!"unknown flag '{tok}'"
        else
          o := { o with filePath := some tok }; rest := []
    | tok :: tl =>
        if tok != "-" && tok.startsWith "-" then return .error s!"unknown flag '{tok}'"
        else o := { o with filePath := some tok }; rest := tl
    | [] => break
  return .ok o

def readAuditInputSafe (filePath : Option String) : IO (Except String (String × String)) :=
  match filePath with
  | some "-" | none => do
      match ← readStdinSafe with
      | .ok s => return .ok ("<stdin>", s)
      | .error e => return .error e
  | some p => do
      match ← readTextFileSafe p with
      | .ok s => return .ok (p, s)
      | .error e => return .error e

def preloadBaselineSafe (o : AuditOpts) : IO (Except String (Option (Std.HashSet String))) := do
  if let some bp := o.baselinePath then
    match ← readTextFileSafe bp with
    | .ok txt => return .ok (some (extractBaselineKeysFromJson txt))
    | .error e => return .error s!"--baseline: {e}"
  else
    return .ok none

def finishAuditExit (o : AuditOpts) (baseKeys? : Option (Std.HashSet String))
    (curKeys : List String) (anyErr : Bool) : IO UInt32 := do
  if let some baseKeys := baseKeys? then
    let newKeys := curKeys.filter (fun key => !baseKeys.contains key)
    if !o.jsonMode && !o.sarifMode then
      IO.println s!"BASELINE_DIFF: new={newKeys.length} total={curKeys.length}"
    return (if newKeys.isEmpty then 0 else 1)
  return (if anyErr then 1 else 0)

def auditStatusTag (hasErrors : Bool) (shownConf sliced total unmodeled : Nat)
    (paramCount : Nat := 0) (paramAlwaysConf : Nat := 0) : String :=
  if hasErrors then "FAIL"
  else if shownConf > 0 || paramAlwaysConf > 0 then "WARN"
  else if (total > 0 || unmodeled > 0) && sliced == 0 && paramCount == 0 then "UNVERIFIED"
  else if sliced + paramCount < total then "PARTIAL"
  else if paramCount > 0 then "PARAM"
  else "PASS"

def fmtFixLoc (f? : Option String) (l? : Option Nat) : String :=
  match f?, l? with
  | some f, some l => s!"{f}:{l} "
  | some f, none => s!"{f} "
  | none, some l => s!"line {l} "
  | none, none => ""

def printGroupedFixes
    (entries : Array (Option String × Option Nat × Nat × String × String)) : IO Unit := do
  let mut order : Array (Option String × Option Nat × String) := #[]
  let mut counts : Std.HashMap (Option String × Option Nat × String) (Nat × Nat × String) := {}
  for (f?, l?, pc, op, fix) in entries do
    let key := (f?, l?, fix)
    match counts[key]? with
    | some (n, firstPc, firstOp) =>
        counts := counts.insert key (n + 1, firstPc, firstOp)
    | none =>
        order := order.push key
        counts := counts.insert key (1, pc, op)
  for key in order do
    let (f?, l?, fix) := key
    let (n, firstPc, firstOp) := counts.getD key (1, 0, "")
    let loc := fmtFixLoc f? l?
    if n == 1 then
      IO.println s!"  FIX {loc}pc={firstPc} ({firstOp}): {fix}"
    else
      IO.println s!"  FIX {loc}(x{n} sites, e.g. pc={firstPc} {firstOp}): {fix}"

def printDedupSiteSummary
    (entries : Array (String × Option String × Option Nat × String × Nat × Bool × Bool)) : IO Unit := do
  if entries.isEmpty then return
  let mut order : Array (Option String × Option Nat × String × Nat × Bool) := #[]
  let mut counts : Std.HashMap (Option String × Option Nat × String × Nat × Bool) (Nat × String × Bool) := {}
  for (kname, f?, l?, op, mw, inLp, isAtom) in entries do
    let key := (f?, l?, op, mw, isAtom)
    match counts[key]? with
    | some (n, firstK, anyHot) =>
        counts := counts.insert key (n + 1, firstK, anyHot || inLp)
    | none =>
        order := order.push key
        counts := counts.insert key (1, kname, inLp)
  if order.size < entries.size then
    IO.println s!"DEDUP_SITES: {order.size} unique conflicting site(s) across {entries.size} total occurrence(s)"
    for key in order do
      let (f?, l?, op, mw, isAtom) := key
      let (n, firstK, anyHot) := counts.getD key (1, "", false)
      let tag := if isAtom then "ATOMIC" else if anyHot then "HOT" else "CONFLICT"
      let loc := fmtFixLoc f? l?
      let extra := if n > 1 then s!" (+{n - 1} other instantiation(s))" else ""
      IO.println s!"  [{tag}] {loc}{op} {mw}-way ({firstK}){extra}"

def applyStrictAuditErrors (spaceLabel : String) (sitesTotal sitesSliced : Nat)
    (provedBcfParam condOrConfParam unprovedParam : Nat) (extraMsg? : Option String)
    (errs : Array String) : Array String := Id.run do
  let mut out := errs
  let covered := min sitesTotal (sitesSliced + provedBcfParam + condOrConfParam + unprovedParam)
  if sitesTotal > covered then
    out := out.push s!"strict mode: {sitesTotal - covered} of {sitesTotal} {spaceLabel} site(s) could not be sliced/modeled"
  if condOrConfParam > 0 then
    out := out.push s!"strict mode: {condOrConfParam} parametric {spaceLabel} site(s) have unconstrained parameter preconditions (supply --assume or fix layout)"
  if unprovedParam > 0 then
    out := out.push s!"strict mode: {unprovedParam} parametric {spaceLabel} site(s) used bounded sampling (non-periodic op on param — use --emit-cert for BitVec 32 bv_decide proof)"
  if let some msg := extraMsg? then
    out := out.push msg
  return out

end TileCert.Cli
