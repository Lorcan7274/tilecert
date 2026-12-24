/-
  TileCert/Isa/Amd/Audit.lean — Fast array-backed 64-lane AMDGPU wavefront
  executor and module auditor.
-/
import TileCert.Isa.NumericLint
import TileCert.Isa.Amd.Symbolic
import TileCert.Isa.Amd.Overflow
import TileCert.Isa.Amd.LoopWar

namespace TileCert.Isa

open TileCert.Hardware

/-- Per-kernel static metadata precomputed once across all simulated wavefronts:
    resolved `ldsBytes`, `isMultiWave`, DWARF `.loc` file/line per PC, and per-line
    feature bitflags (eliminating redundant substring scans across waves 0..maxWaves-1). -/
structure AmdKernelStaticInfo where
  ldsBytes    : Nat
  isMultiWave : Bool
  locFiles    : Array (Option String)
  locLines    : Array (Option Nat)
  lineFlags   : Array UInt8

/-- Precompute per-kernel static metadata once before wavefront simulation.
    `lineFlags` bits:
    - `1`  : contains `barrier` / `BARRIER`
    - `2`  : contains `ds_` / `DS_`
    - `4`  : contains `flat_` / `FLAT_`
    - `8`  : contains `m0`
    - `16` : contains `writelane` / `WRITELANE`
    - `32` : contains `s_cmp_` / `S_CMP_`
    - `64` : contains `s_` / `S_` -/
def precomputeAmdKernelStaticInfo (metaInfo : AmdKernelMeta) (lines : Array String)
    (fileTable : Std.HashMap Nat String := {}) : AmdKernelStaticInfo := Id.run do
  let mut isLibCache : Std.HashMap Nat Bool := {}
  let mut fileByBase : Std.HashMap String String := {}
  for (fid, fpath) in fileTable.toList do
    isLibCache := isLibCache.insert fid (TileCert.Isa.isLibraryOrHeaderPath fpath)
    let base := match fpath.splitOn "/" with
      | [] => fpath
      | parts => parts.getLast!
    if !fileByBase.contains base then
      fileByBase := fileByBase.insert base fpath

  let mut ldsBytes := metaInfo.lds
  let mut isMultiWave := false
  let n := lines.size
  let mut locFiles : Array (Option String) := Array.mkEmpty n
  let mut locLines : Array (Option Nat) := Array.mkEmpty n
  let mut lineFlags : Array UInt8 := Array.mkEmpty n
  let mut curFile : Option String := none
  let mut curLine : Option Nat := none

  for raw in lines do
    let b0 := firstNonWsByte raw
    let mut lf : UInt8 := 0
    if b0 == 0 || b0 == 59 || b0 == 47 then
      -- blank, `;` comment, or `/` comment
      pure ()
    else if b0 == 46 then
      -- `.` assembler directive (`.loc`, `.amdhsa_*`, `.cfi_*`, etc.)
      if ldsBytes == 0 && fastHasSub raw ".amdhsa_group_segment_fixed_size" then
        let ln := trimStr (stripInlineComment raw)
        if ln.startsWith ".amdhsa_group_segment_fixed_size" then
          let (_, rest) := splitFirstWs ln
          let (vTok, _) := splitFirstWs rest
          if let some v := parseNatHexOrDec? vTok then ldsBytes := v
      if fastHasSub raw ".loc" then
        if let some (fid, lnum, inlineFrames) := parseDwarfLoc? raw then
          let primaryFile? := fileTable[fid]?
          let primaryIsLib := isLibCache.getD fid false
          let userFrame? :=
            if (primaryIsLib || primaryFile?.isNone) && !inlineFrames.isEmpty then
              let resolveFramePath (fp : String) : String :=
                if fp.contains '/' then fp
                else fileByBase.getD fp fp
              inlineFrames.findSome? fun (fp, fl) =>
                let resolved := resolveFramePath fp
                if !TileCert.Isa.isLibraryOrHeaderPath resolved then some (resolved, fl)
                else none
            else none
          match userFrame? with
          | some (uf, ul) =>
              curFile := some uf
              curLine := some ul
          | none =>
              curFile := primaryFile?
              curLine := some lnum
    else if b0 == 118 then
      -- `v...` VALU instruction (cannot start with s_barrier, ds_, flat_, s_cmp_, s_)
      if fastHasSub raw "m0" then lf := lf ||| 8
      if fastHasSub raw "writelane" then lf := lf ||| 16
      if !isMultiWave then
        if fastHasSub raw "v_bfe_u32" then
          let l := stripInlineComment raw
          if fastHasSub l "v_bfe_u32" then isMultiWave := true
        else if fastHasSub raw "v_lshrrev_b32" then
          let l := stripInlineComment raw
          if fastHasSub l "v_lshrrev_b32" &&
             (fastHasSub l ", 6, v0" || fastHasSub l ", 7, v0" ||
              fastHasSub l ", 8, v0" || fastHasSub l ", 10, v0" ||
              fastHasSub l ", 20, v0") then
            isMultiWave := true
    else if b0 == 115 then
      -- `s...` SALU / control instruction
      lf := lf ||| 64
      if fastHasSub raw "barrier" then lf := lf ||| 1
      if fastHasSub raw "m0" then lf := lf ||| 8
      if fastHasSub raw "s_cmp_" then lf := lf ||| 32
      if !isMultiWave && fastHasSub raw "s_getreg_b32" then
        let l := stripInlineComment raw
        if fastHasSub l "s_getreg_b32" then isMultiWave := true
    else if b0 == 100 then
      -- `d...` (`ds_*`)
      lf := lf ||| 2
      if fastHasSub raw "m0" then lf := lf ||| 8
    else if b0 == 102 then
      -- `f...` (`flat_*`)
      lf := lf ||| 4
      if fastHasSub raw "m0" then lf := lf ||| 8
    else if b0 == 103 || b0 == 98 then
      -- `g...` (`global_*`) or `b...` (`buffer_*`)
      if fastHasSub raw "m0" then lf := lf ||| 8
    else
      -- Fallback for uppercase mnemonics or `llvm-objdump` hex-prefixed disassembly lines
      if fastHasSub raw ".loc" then
        if let some (fid, lnum, inlineFrames) := parseDwarfLoc? raw then
          let primaryFile? := fileTable[fid]?
          let primaryIsLib := isLibCache.getD fid false
          let userFrame? :=
            if (primaryIsLib || primaryFile?.isNone) && !inlineFrames.isEmpty then
              let resolveFramePath (fp : String) : String :=
                if fp.contains '/' then fp
                else fileByBase.getD fp fp
              inlineFrames.findSome? fun (fp, fl) =>
                let resolved := resolveFramePath fp
                if !TileCert.Isa.isLibraryOrHeaderPath resolved then some (resolved, fl)
                else none
            else none
          match userFrame? with
          | some (uf, ul) => curFile := some uf; curLine := some ul
          | none => curFile := primaryFile?; curLine := some lnum
      if fastHasSub raw "barrier" || fastHasSub raw "BARRIER" then lf := lf ||| 1
      if fastHasSub raw "ds_" || fastHasSub raw "DS_" then lf := lf ||| 2
      if fastHasSub raw "flat_" || fastHasSub raw "FLAT_" then lf := lf ||| 4
      if fastHasSub raw "m0" then lf := lf ||| 8
      if fastHasSub raw "writelane" || fastHasSub raw "WRITELANE" then lf := lf ||| 16
      if fastHasSub raw "s_cmp_" || fastHasSub raw "S_CMP_" then lf := lf ||| 32
      if fastHasSub raw "s_" || fastHasSub raw "S_" then lf := lf ||| 64
      if !isMultiWave &&
         (fastHasSub raw "s_getreg_b32" || fastHasSub raw "v_bfe_u32" || fastHasSub raw "v_lshrrev_b32") then
        let l := stripInlineComment raw
        if fastHasSub l "s_getreg_b32" || fastHasSub l "v_bfe_u32" ||
           (fastHasSub l "v_lshrrev_b32" &&
             (fastHasSub l ", 6, v0" || fastHasSub l ", 7, v0" ||
              fastHasSub l ", 8, v0" || fastHasSub l ", 10, v0" ||
              fastHasSub l ", 20, v0")) then
          isMultiWave := true
    locFiles := locFiles.push curFile
    locLines := locLines.push curLine
    lineFlags := lineFlags.push lf

  return { ldsBytes, isMultiWave, locFiles, locLines, lineFlags }

/-- Single-wavefront array-backed runtime audit of an AMDGPU kernel (parameterized by `waveIdx`
    so wave-specialized consumer blocks with `v0 = waveIdx * 64 + lane` are verified live). -/
def auditAmdKernelLinesWave (name : String) (arch : AmdGpuArch) (metaInfo : AmdKernelMeta)
    (lines : Array String) (instrs : Array AmdInstr) (loopInfo : LoopAnalysis)
    (staticInfo : AmdKernelStaticInfo)
    (constArgs : List (String × Nat) := [])
    (alignedArgs : List (String × Nat) := [])
    (waveIdx : Nat := 0) (tidYMode : Bool := false) : (AmdKernelResult × Bool) := Id.run do
  let ldsBytes := staticInfo.ldsBytes
  let isMultiWave := staticInfo.isMultiWave

  let mut vregs : Array (Option (Array UInt32)) := Array.replicate 256 none
  let mut sregs : Array (Option (Array UInt32)) := Array.replicate 128 none
  let mut vVer  : Array UInt64 := Array.replicate 256 0
  let mut sVer  : Array UInt64 := Array.replicate 128 0
  let mut regVer : UInt64 := 1
  let mut vAligned : Array Bool := Array.replicate 256 false
  let mut sAligned : Array Bool := Array.replicate 128 false
  let mut vIvStrides : Array (List (Nat × Nat)) := Array.replicate 256 []
  let mut sIvStrides : Array (List (Nat × Nat)) := Array.replicate 128 []
  let mut vStage : Array (Option (Nat × Nat)) := Array.replicate 256 none
  let mut sStage : Array (Option (Nat × Nat)) := Array.replicate 128 none
  let mut vSym : Array (Option (AmdSymExpr × Nat)) := Array.replicate 256 none
  let mut sSym : Array (Option (AmdSymExpr × Nat)) := Array.replicate 128 none
  let mut anyParamSym : Bool := false
  let mut parametricSites : Array AmdParamSiteResult := #[]

  let v0Arr : Array UInt32 :=
    if tidYMode then
      mapLanes64 (fun l => UInt32.ofNat ((waveIdx <<< 10) ||| l))
    else
      mapLanes64 (fun l => UInt32.ofNat (waveIdx * 64 + l))
  let zeroArr : Array UInt32 := Array.replicate 64 0
  let v1Arr : Array UInt32 :=
    if tidYMode then Array.replicate 64 (UInt32.ofNat waveIdx)
    else zeroArr
  let onesArr : Array UInt32 := Array.replicate 64 0xFFFFFFFF
  vregs := vregs.set! 0 (some v0Arr); vVer := vVer.set! 0 regVer; regVer := regVer + 1
  vregs := vregs.set! 1 (some v1Arr); vVer := vVer.set! 1 regVer; regVer := regVer + 1
  vregs := vregs.set! 2 (some zeroArr); vVer := vVer.set! 2 regVer; regVer := regVer + 1

  let reqCycle := arch.bankCycleBytes
  for (nm, val) in constArgs do
    if let some r := parseRegName? nm then
      let arr := Array.replicate 64 (UInt32.ofNat val)
      match r.kind with
      | .vgpr =>
          if r.idx < vregs.size then
            vregs := vregs.set! r.idx (some arr); vVer := vVer.set! r.idx regVer; regVer := regVer + 1
            vAligned := vAligned.set! r.idx false
      | .sgpr =>
          if r.idx < sregs.size then
            sregs := sregs.set! r.idx (some arr); sVer := sVer.set! r.idx regVer; regVer := regVer + 1
            sAligned := sAligned.set! r.idx false
  for (nm, al) in alignedArgs do
    if al > 0 && al % reqCycle == 0 then
      if let some r := parseRegName? nm then
        match r.kind with
        | .vgpr =>
            if r.idx < vregs.size then
              vregs := vregs.set! r.idx (some zeroArr); vVer := vVer.set! r.idx regVer; regVer := regVer + 1
              vAligned := vAligned.set! r.idx true
        | .sgpr =>
            if r.idx < sregs.size then
              sregs := sregs.set! r.idx (some zeroArr); sVer := sVer.set! r.idx regVer; regVer := regVer + 1
              sAligned := sAligned.set! r.idx true

  -- `m0State`: `none` = never explicitly written (0-based default);
  -- `some (some v)` = known exact `m0`; `some none` = written with unknown value.
  let mut m0State : Option (Option UInt32) := none

  let mut execMask : Nat := fullWaveMask64
  let mut savedExec : List (String × Nat) := []
  let mut sgprMasks : List (String × Nat) := []
  -- Track LLVM SGPR-to-VGPR spill slots (`v_writelane_b32 vD, sS, lane` / `v_readlane_b32 sD, vS, lane`)
  -- so spilled 64-bit wave/EXEC masks remain exact under register pressure.
  let mut laneSpills : Std.HashMap (Nat × Nat) UInt32 := {}

  let maxTrackWords := min ((ldsBytes + 3) / 4) 40960
  let mut writtenWords : Array Bool := Array.replicate maxTrackWords false
  let mut seenAnyLdsWrite := false
  let mut seenBarrierAfterWrite := false
  let mut hasUnknownLdsWrite := false

  let mut hasDynamicBranch := false
  let mut sawStaticWaveSkip := false
  let mut scc? : Option Bool := none
  let mut seenLabels : Std.HashSet String := {}
  let mut pendingJoins : Std.HashMap String (Array AmdJoinSnap) := {}
  let mut deadFallthrough : Bool := false

  let makeSnap (vrs srs : Array (Option (Array UInt32)))
      (vAl sAl : Array Bool)
      (vIvs sIvs : Array (List (Nat × Nat)))
      (vSt sSt : Array (Option (Nat × Nat)))
      (em : Nat) (sm se : List (String × Nat))
      (spills : Std.HashMap (Nat × Nat) UInt32)
      (sc : Option Bool)
      (vS sS : Array (Option (AmdSymExpr × Nat))) (hasSym : Bool)
      (vV sV : Array UInt64) : AmdJoinSnap :=
    { vregs := vrs, sregs := srs,
      vAligned := vAl, sAligned := sAl,
      vIvStrides := vIvs, sIvStrides := sIvs,
      vStage := vSt, sStage := sSt,
      execMask := em,
      sgprMasks := alistToMap sm,
      savedExec := alistToMap se,
      laneSpills := spills,
      scc? := sc,
      vSym := if hasSym then vS else #[],
      sSym := if hasSym then sS else #[],
      vVer := vV, sVer := sV }

  let mut curSourceFile : Option String := none
  let mut curSourceLine : Option Nat := none

  let evalOp (vrs srs : Array (Option (Array UInt32))) : AmdOperand → Option (Array UInt32)
    | .reg r =>
        match r.kind with
        | .vgpr => if h : r.idx < vrs.size then vrs[r.idx] else none
        | .sgpr => if h : r.idx < srs.size then srs[r.idx] else none
    | .lit v    => some (Array.replicate 64 v)
    | .execHalf => some onesArr
    | .unknown  => none

  let evalParamSymOp (vS sS : Array (Option (AmdSymExpr × Nat))) : AmdOperand → Option (AmdSymExpr × Nat)
    | .reg r =>
        match r.kind with
        | .vgpr => if h : r.idx < vS.size then vS[r.idx] else none
        | .sgpr => if h : r.idx < sS.size then sS[r.idx] else none
    | _ => none

  let evalSymOrConcrete (vrs srs : Array (Option (Array UInt32)))
      (vS sS : Array (Option (AmdSymExpr × Nat))) (op : AmdOperand) : Option (AmdSymExpr × Nat) :=
    match evalParamSymOp vS sS op with
    | some se => some se
    | none =>
        match op with
        | .lit v => some (.const v.toNat, 1)
        | .reg r =>
            match evalOp vrs srs (.reg r) with
            | some arr =>
                if isUniform64 arr && arr.size > 0 then some (.const arr[0]!.toNat, 1)
                else some (.concrete arr, 1)
            | none => none
        | _ => none

  let evalScalarTok (vrs srs : Array (Option (Array UInt32))) (m0S : Option (Option UInt32))
      (tok : String) : Option UInt32 :=
    let t := trimStr tok
    if t == "m0" then
      match m0S with
      | none => some 0
      | some v? => v?
    else match parseUInt32Lit? t with
    | some v => some v
    | none =>
        match parseRegBase? t with
        | some r =>
            match evalOp vrs srs (.reg r) with
            | some arr => if arr.size > 0 then some arr[0]! else none
            | none => none
        | none => none

  let getRegIvs (pc : Nat) (vIvs sIvs : Array (List (Nat × Nat))) (r : AmdReg) : List (Nat × Nat) := Id.run do
    let base := match r.kind with
      | .vgpr => if h : r.idx < vIvs.size then vIvs[r.idx] else []
      | .sgpr => if h : r.idx < sIvs.size then sIvs[r.idx] else []
    let mut acc := base.filter (fun (hdr, _) => hdr ≤ pc && pc ≤ loopInfo.loopTails.getD hdr 0)
    let rk := amdRegKey r
    for (hdr, tail, ivRk, st) in loopInfo.regIvs do
      if ivRk == rk && hdr ≤ pc && pc ≤ tail then
        acc := mergeIvList acc [(hdr, st)]
    return acc

  let getOpIvs (pc : Nat) (vIvs sIvs : Array (List (Nat × Nat))) : AmdOperand → List (Nat × Nat)
    | .reg r => getRegIvs pc vIvs sIvs r
    | _      => []

  let getOpStage (vSt sSt : Array (Option (Nat × Nat))) : AmdOperand → Option (Nat × Nat)
    | .reg r =>
        match r.kind with
        | .vgpr => if h : r.idx < vSt.size then vSt[r.idx] else none
        | .sgpr => if h : r.idx < sSt.size then sSt[r.idx] else none
    | _ => none

  let opIsAligned (vAl sAl : Array Bool) : AmdOperand → Bool
    | .reg r =>
        match r.kind with
        | .vgpr => if h : r.idx < vAl.size then vAl[r.idx] else false
        | .sgpr => if h : r.idx < sAl.size then sAl[r.idx] else false
    | _ => false

  let findConstReg (kind : AmdRegKind) (idx : Nat) : Option Nat :=
    (constArgs.find? fun (nm, _) =>
      match parseRegName? nm with
      | some r => r.kind == kind && r.idx == idx
      | none => false).map Prod.snd

  let hasAlignedReg (kind : AmdRegKind) (idx : Nat) : Bool :=
    alignedArgs.any fun (nm, al) =>
      al > 0 && al % reqCycle == 0 &&
      match parseRegName? nm with
      | some r => r.kind == kind && r.idx == idx
      | none => false

  let lookupMask (em : Nat) (se sm : List (String × Nat))
      (srs : Array (Option (Array UInt32))) (tok : String) : Option Nat :=
    let t := trimStr tok
    if t == "exec" then some em
    else match alistGet sm t with
    | some m => some m
    | none =>
        match alistGet se t with
        | some m => some m
        | none =>
            match parseRegRange? t with
            | some ⟨.sgpr, lo, hi⟩ =>
                if hi == lo + 1 && hi < srs.size then
                  match srs[lo]!, srs[hi]! with
                  | some vlo, some vhi =>
                      if vlo.size > 0 && vhi.size > 0 then
                        some ((vlo[0]!.toNat ||| (vhi[0]!.toNat <<< 32)) &&& fullWaveMask64)
                      else none
                  | _, _ => none
                else (parseLit64? t).map (fun m => m &&& fullWaveMask64)
            | _ => (parseLit64? t).map (fun m => m &&& fullWaveMask64)

  let mut mfmaOps := 0
  let mut dsReadOps := 0
  let mut dsWriteOps := 0
  let mut dsAtomicOps := 0
  let mut dsTransposeOps := 0
  let mut unmodeledLdsOps := 0
  let mut globalMemOps := 0
  let mut bufferLdsOps := 0
  let mut scratchOps := 0
  let mut scratchLoadOps := 0
  let mut scratchStoreOps := 0
  let mut scratchHotOps := 0
  let mut sitesTotal := 0
  let mut sitesSliced := 0
  let mut sitesBcf := 0
  let mut sitesConf := 0
  let mut sitesHotConf := 0
  let mut sitesMis := 0
  let mut maskedSites := 0
  let mut ldsBoundsViolations := 0
  let mut ldsUninitReads := 0
  let mut directLdsSitesTotal := 0
  let mut directLdsSitesSliced := 0
  let mut sites : Array AmdSiteResult := #[]
  let mut globalSites : Array AmdGlobalSiteResult := #[]
  let mut errors : Array String := #[]
  let mut warnings : Array String := #[]

  let mut certAstOps : Array String := #[]
  let mut certAstHasBcfSite := false
  let mut certAstEligible := constArgs.isEmpty && alignedArgs.isEmpty

  if ldsBytes > arch.maxLdsBytes then
    errors := errors.push s!"Static LDS {ldsBytes}B exceeds {arch.maxLdsBytes}B CU limit"
  if metaInfo.vgprSpills > 0 || metaInfo.sgprSpills > 0 then
    warnings := warnings.push s!"Register spills reported in metadata: vgpr_spills={metaInfo.vgprSpills}, sgpr_spills={metaInfo.sgprSpills}"

  for pc in [0:instrs.size] do
    let rawLine := if h : pc < lines.size then lines[pc] else ""
    let ins := instrs[pc]!
    let lpDepth := if h : pc < loopInfo.depths.size then loopInfo.depths[pc] else 0
    let inLp := lpDepth > 0
    let lf : UInt8 := if h : pc < staticInfo.lineFlags.size then staticInfo.lineFlags[pc] else 0

    curSourceFile := if h : pc < staticInfo.locFiles.size then staticInfo.locFiles[pc] else curSourceFile
    curSourceLine := if h : pc < staticInfo.locLines.size then staticInfo.locLines[pc] else curSourceLine

    if deadFallthrough then
      match ins with
      | .label _ => pure ()
      | _ => continue

    if (lf &&& 1) != 0 && isBarrierLine rawLine then
      if seenAnyLdsWrite then
        seenBarrierAfterWrite := true

    if (lf &&& 2) != 0 && isUnknownDsWriteLine rawLine ins then
      seenAnyLdsWrite := true
      hasUnknownLdsWrite := true

    if (lf &&& 6) != 0 &&
       isUnmodeledLdsOrFlatLine rawLine ins then
      unmodeledLdsOps := unmodeledLdsOps + 1

    if (lf &&& 8) != 0 then
      if let some m0Upd := parseM0Update? rawLine then
        match m0Upd with
        | .mov src =>
            m0State := some (evalScalarTok vregs sregs m0State src)
        | .readfirstlane src =>
            m0State := some (evalScalarTok vregs sregs m0State src)
        | .bin bop a b =>
            match evalScalarTok vregs sregs m0State a, evalScalarTok vregs sregs m0State b with
            | some va, some vb => m0State := some (some (evalAmdBinOp bop va vb))
            | _, _ => m0State := some none
        | .unknown =>
            m0State := some none

    let prevExecMask := execMask
    let writelaneHit? :=
      if (lf &&& 16) != 0 then
        parseWritelane? rawLine
      else none
    if let some (vIdx, srcOp, laneIdx) := writelaneHit? then
      match evalOp vregs sregs srcOp with
      | some va =>
          if va.size > 0 then
            laneSpills := laneSpills.insert (vIdx, laneIdx) va[0]!
          else
            laneSpills := laneSpills.erase (vIdx, laneIdx)
      | none =>
          laneSpills := laneSpills.erase (vIdx, laneIdx)

    if (lf &&& 32) != 0 then
      if let some (cmpOp, opA, opB) := parseScalarCmp? rawLine then
        match evalOp vregs sregs opA, evalOp vregs sregs opB with
        | some va, some vb =>
            if va.size > 0 && vb.size > 0 then
              scc? := evalScalarCmp32 cmpOp va[0]! vb[0]!
            else scc? := none
        | _, _ => scc? := none
      else if scc?.isSome && isScalarAluClobberingScc rawLine then
        scc? := none
    else if scc?.isSome && (lf &&& 64) != 0 && isScalarAluClobberingScc rawLine then
      scc? := none

    match ins with
    | .label nm =>
        seenLabels := seenLabels.insert nm
        if let some snaps := pendingJoins[nm]? then
          if !snaps.isEmpty then
            let incoming :=
              if deadFallthrough then snaps
              else snaps.push (makeSnap vregs sregs vAligned sAligned vIvStrides sIvStrides vStage sStage execMask sgprMasks savedExec laneSpills scc? vSym sSym anyParamSym vVer sVer)
            let joined := joinSnaps incoming
            vregs := joined.vregs
            sregs := joined.sregs
            vVer := if joined.vVer.isEmpty then Array.replicate 256 0 else joined.vVer
            sVer := if joined.sVer.isEmpty then Array.replicate 128 0 else joined.sVer
            vAligned := joined.vAligned
            sAligned := joined.sAligned
            vIvStrides := joined.vIvStrides
            sIvStrides := joined.sIvStrides
            vStage := joined.vStage
            sStage := joined.sStage
            execMask := joined.execMask
            sgprMasks := mapToAlist joined.sgprMasks
            savedExec := mapToAlist joined.savedExec
            laneSpills := joined.laneSpills
            scc? := joined.scc?
            if !joined.vSym.isEmpty then vSym := joined.vSym
            else if anyParamSym then vSym := Array.replicate 256 none
            if !joined.sSym.isEmpty then sSym := joined.sSym
            else if anyParamSym then sSym := Array.replicate 128 none
            certAstEligible := false
            pendingJoins := pendingJoins.erase nm
        deadFallthrough := false
    | .branch tgt =>
        -- Forward branches record a snapshot for sound diamond / if-else CFG join at `tgt`.
        -- Backward branches (loops, including `llvm-objdump` relative `simm16 < 0`) leave
        -- `pendingJoins` and `deadFallthrough` untouched.
        if !seenLabels.contains tgt && !isBackwardRelBranch tgt then
          let lowLn := rawLine.toLower
          let isCond := fastHasSub lowLn "s_cbranch"
          let cur := makeSnap vregs sregs vAligned sAligned vIvStrides sIvStrides vStage sStage execMask sgprMasks savedExec laneSpills scc? vSym sSym anyParamSym vVer sVer
          let staticTaken? : Option Bool :=
            if !isCond then some true
            else if hasSubstr lowLn "s_cbranch_scc0" then scc?.map (!·)
            else if hasSubstr lowLn "s_cbranch_scc1" then scc?
            else if hasSubstr lowLn "s_cbranch_execz" && execMask == 0 then some true
            else none
          match staticTaken? with
          | some true =>
              if isCond then sawStaticWaveSkip := true
              pendingJoins := pendingJoins.insert tgt ((pendingJoins.getD tgt #[]).push cur)
              deadFallthrough := true
          | some false =>
              sawStaticWaveSkip := true
          | none =>
              hasDynamicBranch := true
              pendingJoins := pendingJoins.insert tgt ((pendingJoins.getD tgt #[]).push cur)
    | .nop => pure ()
    | .bufferLoadLds =>
        bufferLdsOps := bufferLdsOps + 1
        directLdsSitesTotal := directLdsSitesTotal + 1
        sitesTotal := sitesTotal + 1
        seenAnyLdsWrite := true
        match parseDirectLdsInfo? rawLine with
        | none =>
            hasUnknownLdsWrite := true
        | some (opcode, w, elemBytes, immOff) =>
            let m0Known? : Option Nat := match m0State with
              | none => some 0
              | some (some v) => some v.toNat
              | some none => none
            match m0Known? with
            | none =>
                hasUnknownLdsWrite := true
            | some m0Base =>
                directLdsSitesSliced := directLdsSitesSliced + 1
                sitesSliced := sitesSliced + 1
                let activeLanes := popcount64 execMask
                if activeLanes < 64 then maskedSites := maskedSites + 1
                let mut m0IvList : List (Nat × Nat) := []
                for (hdr, tail, st) in loopInfo.m0Ivs do
                  if hdr ≤ pc && pc ≤ tail then
                    m0IvList := mergeIvList m0IvList [(hdr, st)]
                let (s1, _, stN, stStride, ivListOut, stModOut) := activeSweepParams m0IvList none
                let deltas := boundedMultiIvDeltas ivListOut stN stStride
                let baseAddrFn : Fin 64 → Nat := amdBufferLoadLdsAddr m0Base immOff elemBytes
                let sampleArr : Array Nat :=
                  mapLanes64 (fun i => (m0Base + immOff + i * elemBytes) % 0x100000000)
                let mut bcf := true
                let mut mw : Nat := 1
                let mut ex : Nat := 0
                let mut addrsBuf : Array Nat := Array.replicate 64 0
                for delta in deltas do
                  for li in [0:64] do
                    if execMask.testBit li then
                      addrsBuf := addrsBuf.set! li ((sampleArr[li]! + delta) % 0x100000000)
                  let (b1, m1, e1) := fastMaskedAmdLdsStatsArr arch .store w execMask addrsBuf
                  bcf := bcf && b1
                  if m1 > mw then mw := m1
                  if e1 > ex then ex := e1
                let align := min 4 (widthAlign w)
                let mut alOk := true
                if align > 1 then
                  for i in [0:64] do
                    if h : i < 64 then
                      if execMask.testBit i && baseAddrFn ⟨i, h⟩ % align != 0 then
                        alOk := false
                if !alOk then
                  sitesMis := sitesMis + 1
                  errors := errors.push s!"Misaligned direct-to-LDS `{opcode}` at pc={pc} (m0={m0Base}, offset={immOff}, required {align}B alignment)"
                let (bOk, bMaxEnd) :=
                  if !hasDynamicBranch && !isMultiWave && m0State.isSome then
                    checkLdsAddrsBounds ldsBytes execMask elemBytes baseAddrFn
                  else (true, none)
                if !bOk then
                  ldsBoundsViolations := ldsBoundsViolations + 1
                  errors := errors.push s!"LDS out-of-bounds direct-to-LDS `{opcode}` at pc={pc}: max end byte {bMaxEnd.getD 0} exceeds static LDS size {ldsBytes}B"
                let wCol := !(fastMaskedAmdLdsWriteCollisionStats w execMask baseAddrFn).1
                writtenWords := markWordsWritten writtenWords execMask elemBytes baseAddrFn
                if s1 > 0 && ldsBytes > 0 then
                  let k1Lim := min 64 (ldsBytes / s1 + 1)
                  for k1 in [1:k1Lim] do
                    let af : Fin 64 → Nat := fun l => (baseAddrFn l + k1 * s1) % 0x100000000
                    writtenWords := markWordsWritten writtenWords execMask elemBytes af
                if bcf then sitesBcf := sitesBcf + 1
                else
                  sitesConf := sitesConf + 1
                  if inLp then sitesHotConf := sitesHotConf + 1
                  errors := errors.push s!"LDS {mw}-way store bank conflict on {amdArchStr arch} at pc={pc} `{opcode}` ({amdWidthStr w}, direct-to-LDS)"
                sites := sites.push {
                  pc := pc, opcode := opcode, width := w, isStore := true, kind := .store,
                  accessBytes := elemBytes, offset := immOff,
                  maxWay := mw, excessWavefronts := ex,
                  bankConflictFree := bcf, aligned := alOk,
                  activeMask := execMask, activeLanes := activeLanes, inLoop := inLp,
                  sampleAddrs := sampleArr,
                  sourceFile := curSourceFile, sourceLine := curSourceLine,
                  loopDepth := lpDepth,
                  boundsOk := bOk, boundsViolationMaxEnd := bMaxEnd,
                  uninitRead := false, isDirectLds := true, isTranspose := false,
                  writeCollision := wCol, ivStrides := ivListOut, stageMod := stModOut
                }
    | .mfma => mfmaOps := mfmaOps + 1
    | .scratch isLoad dstInv? =>
        scratchOps := scratchOps + 1
        if isLoad then scratchLoadOps := scratchLoadOps + 1
        else scratchStoreOps := scratchStoreOps + 1
        if inLp then scratchHotOps := scratchHotOps + 1
        if isLoad then
          if let some rng := dstInv? then
            if certAstEligible && certAstOps.size < 40 then
              certAstOps := certAstOps.push s!".invalidate {fmtCertRange rng}"
            else if certAstOps.size ≥ 40 then certAstEligible := false
            for i in [rng.lo : min (rng.hi + 1) (match rng.kind with | .vgpr => vregs.size | .sgpr => sregs.size)] do
              match rng.kind with
              | .vgpr =>
                  if vregs[i]!.isSome then
                    vregs := vregs.set! i none; vVer := vVer.set! i regVer; regVer := regVer + 1
                  if vAligned[i]! then vAligned := vAligned.set! i false
                  if !vIvStrides[i]!.isEmpty then vIvStrides := vIvStrides.set! i []
                  if vStage[i]!.isSome then vStage := vStage.set! i none
                  if anyParamSym && vSym[i]!.isSome then vSym := vSym.set! i none
              | .sgpr =>
                  if sregs[i]!.isSome then
                    sregs := sregs.set! i none; sVer := sVer.set! i regVer; regVer := regVer + 1
                  if sAligned[i]! then sAligned := sAligned.set! i false
                  if !sIvStrides[i]!.isEmpty then sIvStrides := sIvStrides.set! i []
                  if sStage[i]!.isSome then sStage := sStage.set! i none
                  if anyParamSym && sSym[i]!.isSome then sSym := sSym.set! i none
    | .mbcntLo dst =>
        let arr := mapLanes64 (fun i => UInt32.ofNat (min i 32))
        if regInArrayBounds dst then
          if certAstEligible && certAstOps.size < 40 then
            certAstOps := certAstOps.push s!".mbcntLo {fmtCertReg dst}"
          else if certAstOps.size ≥ 40 then certAstEligible := false
        else certAstEligible := false
        match dst.kind with
        | .vgpr =>
            if dst.idx < vregs.size then
              vregs := vregs.set! dst.idx (some arr); vVer := vVer.set! dst.idx regVer; regVer := regVer + 1
              vAligned := vAligned.set! dst.idx false
              vIvStrides := vIvStrides.set! dst.idx []
              vStage := vStage.set! dst.idx none
              if anyParamSym then vSym := vSym.set! dst.idx none
        | .sgpr =>
            if dst.idx < sregs.size then
              sregs := sregs.set! dst.idx (some arr); sVer := sVer.set! dst.idx regVer; regVer := regVer + 1
              sAligned := sAligned.set! dst.idx false
              sIvStrides := sIvStrides.set! dst.idx []
              sStage := sStage.set! dst.idx none
              if anyParamSym then sSym := sSym.set! dst.idx none
    | .mbcntHi dst src2 =>
        let srcVal := evalOp vregs sregs src2
        let arr := match srcVal with
          | some v2 => mapLanes64 (fun i => v2[i]! + UInt32.ofNat (if i ≥ 32 then i - 32 else 0))
          | none => v0Arr
        if regInArrayBounds dst && srcVal.isSome then
          if certAstEligible && certAstOps.size < 40 then
            certAstOps := certAstOps.push s!".mbcntHi {fmtCertReg dst} {fmtCertOp src2}"
          else if certAstOps.size ≥ 40 then certAstEligible := false
        else certAstEligible := false
        match dst.kind with
        | .vgpr =>
            if dst.idx < vregs.size then
              vregs := vregs.set! dst.idx (some arr); vVer := vVer.set! dst.idx regVer; regVer := regVer + 1
              vAligned := vAligned.set! dst.idx false
              vIvStrides := vIvStrides.set! dst.idx []
              vStage := vStage.set! dst.idx none
              if anyParamSym then vSym := vSym.set! dst.idx none
        | .sgpr =>
            if dst.idx < sregs.size then
              sregs := sregs.set! dst.idx (some arr); sVer := sVer.set! dst.idx regVer; regVer := regVer + 1
              sAligned := sAligned.set! dst.idx false
              sIvStrides := sIvStrides.set! dst.idx []
              sStage := sStage.set! dst.idx none
              if anyParamSym then sSym := sSym.set! dst.idx none
    | .mov dst src =>
        let v := evalOp vregs sregs src
        let symV := if anyParamSym then evalParamSymOp vSym sSym src else none
        let al := v.isSome && opIsAligned vAligned sAligned src
        let ivs := getOpIvs pc vIvStrides sIvStrides src
        let stg := getOpStage vStage sStage src
        if regInArrayBounds dst then
          if certAstEligible && certAstOps.size < 40 then
            certAstOps := certAstOps.push s!".mov {fmtCertReg dst} {fmtCertOp src}"
          else if certAstOps.size ≥ 40 then certAstEligible := false
        else certAstEligible := false
        match dst.kind with
        | .vgpr =>
            if dst.idx < vregs.size then
              vregs := vregs.set! dst.idx v; vVer := vVer.set! dst.idx regVer; regVer := regVer + 1
              vAligned := vAligned.set! dst.idx al
              vIvStrides := vIvStrides.set! dst.idx ivs
              vStage := vStage.set! dst.idx stg
              if anyParamSym then vSym := vSym.set! dst.idx symV
        | .sgpr =>
            if dst.idx < sregs.size then
              sregs := sregs.set! dst.idx v; sVer := sVer.set! dst.idx regVer; regVer := regVer + 1
              sAligned := sAligned.set! dst.idx al
              sIvStrides := sIvStrides.set! dst.idx ivs
              sStage := sStage.set! dst.idx stg
              if anyParamSym then sSym := sSym.set! dst.idx symV
    | .readfirstlane dst src =>
        let v := (evalOp vregs sregs src).map (fun a => Array.replicate 64 a[0]!)
        let symV := if anyParamSym then evalParamSymOp vSym sSym src else none
        let al := v.isSome && opIsAligned vAligned sAligned src
        let ivs := getOpIvs pc vIvStrides sIvStrides src
        let stg := getOpStage vStage sStage src
        if regInArrayBounds dst then
          if certAstEligible && certAstOps.size < 40 then
            certAstOps := certAstOps.push s!".readfirstlane {fmtCertReg dst} {fmtCertOp src}"
          else if certAstOps.size ≥ 40 then certAstEligible := false
        else certAstEligible := false
        match dst.kind with
        | .vgpr =>
            if dst.idx < vregs.size then
              vregs := vregs.set! dst.idx v; vVer := vVer.set! dst.idx regVer; regVer := regVer + 1
              vAligned := vAligned.set! dst.idx al
              vIvStrides := vIvStrides.set! dst.idx ivs
              vStage := vStage.set! dst.idx stg
              if anyParamSym then vSym := vSym.set! dst.idx symV
        | .sgpr =>
            if dst.idx < sregs.size then
              sregs := sregs.set! dst.idx v; sVer := sVer.set! dst.idx regVer; regVer := regVer + 1
              sAligned := sAligned.set! dst.idx al
              sIvStrides := sIvStrides.set! dst.idx ivs
              sStage := sStage.set! dst.idx stg
              if anyParamSym then sSym := sSym.set! dst.idx symV
    | .laneShuffle op dst src idx idx2 =>
        let v := match evalOp vregs sregs src with
          | some vs => evalAmdShuffleArr op vs (evalOp vregs sregs idx) (evalOp vregs sregs idx2)
          | none =>
              match op, src with
              | .readlane (some k), .reg ⟨.vgpr, vIdx⟩ =>
                  (laneSpills[(vIdx, k)]?).map (fun u => Array.replicate 64 u)
              | _, _ => none
        let ivs := getOpIvs pc vIvStrides sIvStrides src
        let stg := getOpStage vStage sStage src
        certAstEligible := false
        match dst.kind with
        | .vgpr =>
            if dst.idx < vregs.size then
              vregs := vregs.set! dst.idx v; vVer := vVer.set! dst.idx regVer; regVer := regVer + 1
              vAligned := vAligned.set! dst.idx false
              vIvStrides := vIvStrides.set! dst.idx ivs
              vStage := vStage.set! dst.idx stg
              if anyParamSym then vSym := vSym.set! dst.idx none
              laneSpills := eraseVgprLaneSpills laneSpills dst.idx
        | .sgpr =>
            if dst.idx < sregs.size then
              sregs := sregs.set! dst.idx v; sVer := sVer.set! dst.idx regVer; regVer := regVer + 1
              sAligned := sAligned.set! dst.idx false
              sIvStrides := sIvStrides.set! dst.idx ivs
              sStage := sStage.set! dst.idx stg
              if anyParamSym then sSym := sSym.set! dst.idx none
              sgprMasks := eraseSgprPairMasks sgprMasks dst.idx
              savedExec := eraseSgprPairMasks savedExec dst.idx
    | .permlaneSwap is32 dst src =>
        let (vd', vs') :=
          match evalOp vregs sregs (.reg dst), evalOp vregs sregs (.reg src) with
          | some vd, some vs =>
              let (a, b) := evalPermlaneSwapArr is32 vd vs
              (some a, some b)
          | _, _ => (none, none)
        let ivs := mergeIvList (getOpIvs pc vIvStrides sIvStrides (.reg dst)) (getOpIvs pc vIvStrides sIvStrides (.reg src))
        certAstEligible := false
        if dst.kind == .vgpr && dst.idx < vregs.size then
          vregs := vregs.set! dst.idx vd'; vVer := vVer.set! dst.idx regVer; regVer := regVer + 1
          vAligned := vAligned.set! dst.idx false
          vIvStrides := vIvStrides.set! dst.idx ivs
          vStage := vStage.set! dst.idx none
          if anyParamSym then vSym := vSym.set! dst.idx none
          laneSpills := eraseVgprLaneSpills laneSpills dst.idx
        if src.kind == .vgpr && src.idx < vregs.size then
          vregs := vregs.set! src.idx vs'; vVer := vVer.set! src.idx regVer; regVer := regVer + 1
          vAligned := vAligned.set! src.idx false
          vIvStrides := vIvStrides.set! src.idx ivs
          vStage := vStage.set! src.idx none
          if anyParamSym then vSym := vSym.set! src.idx none
          laneSpills := eraseVgprLaneSpills laneSpills src.idx
    | .binOp op dst a b =>
        let v := match evalOp vregs sregs a, evalOp vregs sregs b with
          | some va, some vb =>
              some (mapLanes64 (fun i => evalAmdBinOp op va[i]! vb[i]!))
          | _, _ => none
        let symV : Option (AmdSymExpr × Nat) :=
          if !anyParamSym then none
          else
            let pa := evalParamSymOp vSym sSym a
            let pb := evalParamSymOp vSym sSym b
            if pa.isNone && pb.isNone then none
            else match evalSymOrConcrete vregs sregs vSym sSym a, evalSymOrConcrete vregs sregs vSym sSym b with
              | some (sa, nA), some (sb, nB) =>
                  let sz := 1 + nA + nB
                  if sz ≤ 48 then some (.bin op sa sb, sz) else none
              | _, _ => none
        let ivA := getOpIvs pc vIvStrides sIvStrides a
        let ivB := getOpIvs pc vIvStrides sIvStrides b
        let stA := getOpStage vStage sStage a
        let stB := getOpStage vStage sStage b
        let (newIvs, newStg) : List (Nat × Nat) × Option (Nat × Nat) :=
          match op with
          | .add | .sub | .subrev =>
              (mergeIvList ivA ivB, match stA with | some s => some s | none => stB)
          | .lshl =>
              match b with
              | .lit sh => let f := 1 <<< (sh.toNat &&& 31); (scaleIvList ivA f, scaleStage stA f)
              | _ => ([], none)
          | .lshlrev =>
              match a with
              | .lit sh => let f := 1 <<< (sh.toNat &&& 31); (scaleIvList ivB f, scaleStage stB f)
              | _ => ([], none)
          | .mul =>
              match a, b with
              | _, .lit c => (scaleIvList ivA c.toNat, scaleStage stA c.toNat)
              | .lit c, _ => (scaleIvList ivB c.toNat, scaleStage stB c.toNat)
              | _, _ => ([], none)
          | .band =>
              match a, b with
              | _, .lit m =>
                  if inLp && !ivA.isEmpty && isStageMask m.toNat then ([], some (m.toNat + 1, 1))
                  else ([], none)
              | .lit m, _ =>
                  if inLp && !ivB.isEmpty && isStageMask m.toNat then ([], some (m.toNat + 1, 1))
                  else ([], none)
              | _, _ => ([], none)
          | .bor | .bxor =>
              (mergeIvList ivA ivB, match stA with | some s => some s | none => stB)
          | .lshr | .lshrrev | .minU | .minS | .maxU | .maxS | .mulHiU | .mulHiS
          | .ashr | .ashrrev | .bcnt | .bfrev | .clz | .ctz | .bnot | .absS => ([], none)
        let newAl :=
          if v.isNone then false
          else match op with
          | .add | .sub | .subrev | .mul =>
              opIsAligned vAligned sAligned a || opIsAligned vAligned sAligned b
          | _ => false
        if regInArrayBounds dst then
          if certAstEligible && certAstOps.size < 40 then
            certAstOps := certAstOps.push s!".binOp {fmtCertBinOp op} {fmtCertReg dst} {fmtCertOp a} {fmtCertOp b}"
          else if certAstOps.size ≥ 40 then certAstEligible := false
        else certAstEligible := false
        match dst.kind with
        | .vgpr =>
            if dst.idx < vregs.size then
              vregs := vregs.set! dst.idx v; vVer := vVer.set! dst.idx regVer; regVer := regVer + 1
              vAligned := vAligned.set! dst.idx newAl
              vIvStrides := vIvStrides.set! dst.idx newIvs
              vStage := vStage.set! dst.idx newStg
              if anyParamSym then vSym := vSym.set! dst.idx symV
        | .sgpr =>
            if dst.idx < sregs.size then
              sregs := sregs.set! dst.idx v; sVer := sVer.set! dst.idx regVer; regVer := regVer + 1
              sAligned := sAligned.set! dst.idx newAl
              sIvStrides := sIvStrides.set! dst.idx newIvs
              sStage := sStage.set! dst.idx newStg
              if anyParamSym then sSym := sSym.set! dst.idx symV
    | .triOp op dst a b c =>
        let v := match evalOp vregs sregs a, evalOp vregs sregs b, evalOp vregs sregs c with
          | some va, some vb, some vc =>
              some (mapLanes64 (fun i => evalAmdTriOp op va[i]! vb[i]! vc[i]!))
          | _, _, _ => none
        let symV : Option (AmdSymExpr × Nat) :=
          if !anyParamSym then none
          else
            let pa := evalParamSymOp vSym sSym a
            let pb := evalParamSymOp vSym sSym b
            let pcSym := evalParamSymOp vSym sSym c
            if pa.isNone && pb.isNone && pcSym.isNone then none
            else match evalSymOrConcrete vregs sregs vSym sSym a,
                       evalSymOrConcrete vregs sregs vSym sSym b,
                       evalSymOrConcrete vregs sregs vSym sSym c with
              | some (sa, nA), some (sb, nB), some (sc, nC) =>
                  let sz := 1 + nA + nB + nC
                  if sz ≤ 48 then some (.tri op sa sb sc, sz) else none
              | _, _, _ => none
        let ivA := getOpIvs pc vIvStrides sIvStrides a
        let ivB := getOpIvs pc vIvStrides sIvStrides b
        let ivC := getOpIvs pc vIvStrides sIvStrides c
        let stA := getOpStage vStage sStage a
        let stB := getOpStage vStage sStage b
        let stC := getOpStage vStage sStage c
        let (newIvs, newStg) : List (Nat × Nat) × Option (Nat × Nat) :=
          match op with
          | .lshlAdd | .lshlOr =>
              match b with
              | .lit sh =>
                  let f := 1 <<< (sh.toNat &&& 31)
                  (mergeIvList (scaleIvList ivA f) ivC,
                   match scaleStage stA f with | some s => some s | none => stC)
              | _ => (ivC, stC)
          | .addLshl =>
              match c with
              | .lit sh =>
                  let f := 1 <<< (sh.toNat &&& 31)
                  let stAB := match stA with | some s => some s | none => stB
                  (scaleIvList (mergeIvList ivA ivB) f, scaleStage stAB f)
              | _ => ([], none)
          | .mad =>
              match a, b with
              | _, .lit k =>
                  (mergeIvList (scaleIvList ivA k.toNat) ivC,
                   match scaleStage stA k.toNat with | some s => some s | none => stC)
              | .lit k, _ =>
                  (mergeIvList (scaleIvList ivB k.toNat) ivC,
                   match scaleStage stB k.toNat with | some s => some s | none => stC)
              | _, _ => (ivC, stC)
          | .add3 | .or3 | .andOr =>
              let stAB := match stA with | some s => some s | none => stB
              (mergeIvList (mergeIvList ivA ivB) ivC, match stAB with | some s => some s | none => stC)
          | .addc =>
              match c with
              | .lit v =>
                  if v == 0 then (mergeIvList ivA ivB, match stA with | some s => some s | none => stB)
                  else ([], none)
              | _ => ([], none)
          | .bfi | .bfe | .alignbit | .perm | .med3U | .med3S => ([], none)
        let newAl :=
          if v.isNone then false
          else match op with
          | .add3 =>
              opIsAligned vAligned sAligned a || opIsAligned vAligned sAligned b || opIsAligned vAligned sAligned c
          | .lshlAdd =>
              opIsAligned vAligned sAligned a || opIsAligned vAligned sAligned c
          | .mad =>
              opIsAligned vAligned sAligned c
          | _ => false
        if regInArrayBounds dst then
          if certAstEligible && certAstOps.size < 40 then
            certAstOps := certAstOps.push s!".triOp {fmtCertTriOp op} {fmtCertReg dst} {fmtCertOp a} {fmtCertOp b} {fmtCertOp c}"
          else if certAstOps.size ≥ 40 then certAstEligible := false
        else certAstEligible := false
        match dst.kind with
        | .vgpr =>
            if dst.idx < vregs.size then
              vregs := vregs.set! dst.idx v; vVer := vVer.set! dst.idx regVer; regVer := regVer + 1
              vAligned := vAligned.set! dst.idx newAl
              vIvStrides := vIvStrides.set! dst.idx newIvs
              vStage := vStage.set! dst.idx newStg
              if anyParamSym then vSym := vSym.set! dst.idx symV
        | .sgpr =>
            if dst.idx < sregs.size then
              sregs := sregs.set! dst.idx v; sVer := sVer.set! dst.idx regVer; regVer := regVer + 1
              sAligned := sAligned.set! dst.idx newAl
              sIvStrides := sIvStrides.set! dst.idx newIvs
              sStage := sStage.set! dst.idx newStg
              if anyParamSym then sSym := sSym.set! dst.idx symV
    | .cmp isCmpx op signed dstMask a b =>
        match evalOp vregs sregs a, evalOp vregs sregs b with
        | some va, some vb =>
            let mut m : Nat := 0
            for i in [0:64] do
              if evalCmpLane op signed va[i]! vb[i]! then m := m ||| (1 <<< i)
            if isCmpx then
              execMask := execMask &&& m
              if dstMask != "exec" then
                sgprMasks := alistSet sgprMasks dstMask m
                let (sr', sv', rv') := syncSgprPairSregsVer sregs sVer regVer dstMask (some m)
                sregs := sr'; sVer := sv'; regVer := rv'
            else
              sgprMasks := alistSet sgprMasks dstMask m
              let (sr', sv', rv') := syncSgprPairSregsVer sregs sVer regVer dstMask (some m)
              sregs := sr'; sVer := sv'; regVer := rv'
        | _, _ =>
            hasDynamicBranch := true
            if dstMask != "exec" then
              sgprMasks := alistErase sgprMasks dstMask
              let (sr', sv', rv') := syncSgprPairSregsVer sregs sVer regVer dstMask none
              sregs := sr'; sVer := sv'; regVer := rv'
    | .movMask64 dst src =>
        let d := trimStr dst
        let s := trimStr src
        if s == "exec" then
          savedExec := alistSet savedExec d execMask
          sgprMasks := alistSet sgprMasks d execMask
          let (sr', sv', rv') := syncSgprPairSregsVer sregs sVer regVer d (some execMask)
          sregs := sr'; sVer := sv'; regVer := rv'
        else if d == "exec" then
          execMask := (lookupMask execMask savedExec sgprMasks sregs s).getD fullWaveMask64
        else
          match lookupMask execMask savedExec sgprMasks sregs s with
          | some m =>
              sgprMasks := alistSet sgprMasks d m
              let (sr', sv', rv') := syncSgprPairSregsVer sregs sVer regVer d (some m)
              sregs := sr'; sVer := sv'; regVer := rv'
          | none =>
              sgprMasks := alistErase sgprMasks d
              let (sr', sv', rv') := syncSgprPairSregsVer sregs sVer regVer d none
              sregs := sr'; sVer := sv'; regVer := rv'
    | .movExecHalf isHi val =>
        let lo32 := execMask &&& 0xFFFFFFFF
        let hi32 := (execMask >>> 32) &&& 0xFFFFFFFF
        execMask := if isHi then lo32 ||| (val.toNat <<< 32) else val.toNat ||| (hi32 <<< 32)
    | .saveExecAnd saveDst predSrc =>
        let sd := trimStr saveDst
        savedExec := alistSet savedExec sd execMask
        sgprMasks := alistSet sgprMasks sd execMask
        let (sr', sv', rv') := syncSgprPairSregsVer sregs sVer regVer sd (some execMask)
        sregs := sr'; sVer := sv'; regVer := rv'
        if let some pm := lookupMask execMask savedExec sgprMasks sregs predSrc then
          execMask := execMask &&& pm
    | .notMask64 dst src =>
        let d := trimStr dst
        match lookupMask execMask savedExec sgprMasks sregs src with
        | some v0 =>
            let res := fullWaveMask64 ^^^ (v0 &&& fullWaveMask64)
            if d == "exec" then execMask := res
            else
              sgprMasks := alistSet sgprMasks d res
              let (sr', sv', rv') := syncSgprPairSregsVer sregs sVer regVer d (some res)
              sregs := sr'; sVer := sv'; regVer := rv'
        | none =>
            if d != "exec" then
              sgprMasks := alistErase sgprMasks d
              let (sr', sv', rv') := syncSgprPairSregsVer sregs sVer regVer d none
              sregs := sr'; sVer := sv'; regVer := rv'
    | .maskBinOp op dst a b =>
        let d := trimStr dst
        match lookupMask execMask savedExec sgprMasks sregs a, lookupMask execMask savedExec sgprMasks sregs b with
        | some v0, some v1 =>
            let res := match op with
              | .band   => (v0 &&& v1) &&& fullWaveMask64
              | .bor    => (v0 ||| v1) &&& fullWaveMask64
              | .bxor   => (v0 ^^^ v1) &&& fullWaveMask64
              | .bandn2 => (v0 &&& (fullWaveMask64 ^^^ (v1 &&& fullWaveMask64))) &&& fullWaveMask64
            if d == "exec" then execMask := res
            else
              sgprMasks := alistSet sgprMasks d res
              let (sr', sv', rv') := syncSgprPairSregsVer sregs sVer regVer d (some res)
              sregs := sr'; sVer := sv'; regVer := rv'
        | _, _ =>
            if d == "exec" && op == .bor then
              if let some m := alistGet savedExec (trimStr a) then execMask := execMask ||| m
              if let some m := alistGet savedExec (trimStr b) then execMask := execMask ||| m
            else if d != "exec" then
              sgprMasks := alistErase sgprMasks d
              let (sr', sv', rv') := syncSgprPairSregsVer sregs sVer regVer d none
              sregs := sr'; sVer := sv'; regVer := rv'
    | .dsMem opcode w kind addrOp offs dstInv? =>
        let isTr := isDsTransposeOp opcode
        match kind with
        | .store =>
            dsWriteOps := dsWriteOps + 1
            seenAnyLdsWrite := true
        | .load => dsReadOps := dsReadOps + 1
        | .atomic =>
            dsAtomicOps := dsAtomicOps + 1
            seenAnyLdsWrite := true
        if isTr then
          dsTransposeOps := dsTransposeOps + 1
          if arch == .cdna3 then
            errors := errors.push s!"CDNA4-only transpose LDS instruction `{opcode}` at pc={pc} is unsupported on CDNA3 (gfx942)"
        match evalOp vregs sregs addrOp with
        | none =>
            sitesTotal := sitesTotal + 1
            if kind == .store || kind == .atomic then hasUnknownLdsWrite := true
            if anyParamSym && parametricSites.size < 64 then
              if let some (symE, _) := evalParamSymOp vSym sSym addrOp then
                let o0 := offs.headD 0
                let o1? : Option Nat := offs[1]?
                let isDual := o1?.isSome
                let alignReq := max 1 w.bytesPerAccess
                let modCyc := if isDual then 128 else arch.bankCycleBytes
                let needB := if modCyc ≤ 128 then 7 else 8
                let findAmdAlignStep (per : Nat) (al : Nat → Bool) : Nat := Id.run do
                  let lim := max 1 (min 128 per)
                  let mut anyAl := false
                  let mut g : Nat := 16
                  for r in [0:lim] do
                    if al (per + r) then
                      anyAl := true
                      if r > 0 then g := Nat.gcd g r
                  if !anyAl then return 1
                  for s in ([16, 8, 4, 2, 1] : List Nat) do
                    if g % s == 0 then return s
                  return 1
                match symE.paramVars? with
                | some [pname] =>
                    let bvExpr? :=
                      if isDual then none
                      else
                        match symE.toBv32Lean? [(pname, "p")] with
                        | some se => some (if o0 == 0 then se else s!"({se} + {o0 % 0x100000000}#32)")
                        | none => none
                    let fullPeriod? : Option Nat :=
                      match symE.reqParamBits 32 with
                      | some b => if b ≤ 10 then some (max modCyc (1 <<< b)) else none
                      | none => none
                    let reqBits? := symE.reqParamBits needB
                    let bankPeriod? : Option Nat :=
                      match reqBits? with
                      | some b => if b ≤ 10 then some (max modCyc (1 <<< b)) else none
                      | none => none
                    let minReqPeriod : Nat :=
                      match reqBits? with
                      | some b => if b ≤ 10 then max 1 (1 <<< b) else modCyc
                      | none => modCyc
                    let fullWordPeriodic : Bool := fullPeriod?.isSome
                    let exactPeriod? : Option Nat :=
                      match fullPeriod? with
                      | some fp => some fp
                      | none => bankPeriod?
                    let uniformAbs? : Option (SymbolicParamAnalysis × String) :=
                      if exactPeriod?.isSome then none
                      else
                        let (absE, absSubs) := symE.abstractUniformNonPeriodic needB
                        if absSubs.isEmpty then none
                        else
                          match absE.reqParamBits needB, absE.paramVars? with
                          | some bAbs, some [uVar] =>
                              let absFullPer? :=
                                match absE.reqParamBits 32 with
                                | some b32 => if b32 ≤ 10 then some (max modCyc (1 <<< b32)) else none
                                | none => none
                              let absFullWord := absFullPer?.isSome
                              let absBcastInv := absE.isLaneFree || absE.isAdditiveUniformInParam uVar
                              if bAbs ≤ 10 then
                                let uPer := absFullPer?.getD (max modCyc (1 <<< bAbs))
                                let uMinReq := max 1 (1 <<< bAbs)
                                let uAl (v : Nat) : Bool := Id.run do
                                  for li in [0:64] do
                                    if execMask.testBit li then
                                      let base := (absE.evalWithParam v li).toNat
                                      if ((base + o0) % alignReq) != 0 then return false
                                      if let some o1 := o1? then
                                        if ((base + o1) % alignReq) != 0 then return false
                                  return true
                                let uStep := findAmdAlignStep uPer uAl
                                let mulG := min uPer (absE.paramMulPow2 uVar)
                                let baseP :=
                                  if absFullWord && !absBcastInv then max uStep uPer
                                  else max uStep (max uMinReq (uPer / max 1 mulG))
                                let effP :=
                                  if absE.isAdditiveUniformInParam uVar then
                                    if mulG ≥ 4 then uStep else min baseP (max uStep 4)
                                  else baseP
                                if effP / max 1 uStep ≤ 1024 then
                                  let eval1? := o1?.map fun o1 =>
                                    fun uVal (l : Fin 64) => ((absE.evalWithParam uVal l.val).toNat + o1) % 0x100000000
                                  let a := analyzeAmdSymbolicParam pname arch kind w execMask
                                    (fun uVal l => ((absE.evalWithParam uVal l.val).toNat + o0) % 0x100000000) uStep effP eval1?
                                  let soundTransfer :=
                                    (a.verdict == .alwaysBcf && (absFullWord || absBcastInv || a.allGoodBankDistinct)) ||
                                    (a.verdict == .alwaysConflict && (absFullWord || absBcastInv))
                                  if soundTransfer then
                                    some (a, a.precondition ++ " (proved via warp-uniform abstraction)")
                                  else none
                                else none
                              else none
                          | _, _ => none
                    match uniformAbs? with
                    | some (analysis, preStr) =>
                        parametricSites := parametricSites.push {
                          pc := pc, opcode := opcode, width := w, isStore := (kind == .store), offset := o0,
                          activeMask := execMask, activeLanes := popcount64 execMask, inLoop := inLp,
                          paramName := analysis.paramName, modulus := analysis.modulus,
                          alignStep := 1, verdict := analysis.verdict,
                          precondition := preStr, goodResidues := analysis.goodResidues,
                          badResidues := analysis.badResidues, worstWay := analysis.worstWay,
                          worstWitness := analysis.worstWitness, sourceFile := curSourceFile,
                          sourceLine := curSourceLine, kind := kind, sampleGoodAddrs? := none,
                          affineColBase? := none, periodicityProved := true, param2Name := none,
                          proofMethod := "uniform_abstracted", bvCertExpr? := bvExpr?
                        }
                    | none =>
                        let basePeriod := exactPeriod?.getD modCyc
                        let broadcastInvariant : Bool := symE.isLaneFree || symE.isAdditiveUniformInParam pname
                        let evalLaneAt (pVal : Nat) (l : Fin 64) : Nat :=
                          ((symE.evalWithParam pVal l.val).toNat + o0) % 0x100000000
                        let evalLaneAt1? := o1?.map fun o1 =>
                          fun pVal (l : Fin 64) => ((symE.evalWithParam pVal l.val).toNat + o1) % 0x100000000
                        let allAlignedAt (pVal : Nat) : Bool := Id.run do
                          for li in [0:64] do
                            if execMask.testBit li then
                              let base := (symE.evalWithParam pVal li).toNat
                              if ((base + o0) % alignReq) != 0 then return false
                              if let some o1 := o1? then
                                if ((base + o1) % alignReq) != 0 then return false
                          return true
                        let paramStep := findAmdAlignStep basePeriod allAlignedAt
                        let effPeriod : Nat :=
                          match exactPeriod? with
                          | none => modCyc
                          | some bp =>
                              if fullWordPeriodic && !broadcastInvariant then max paramStep bp
                              else if bp > modCyc then max paramStep bp
                              else
                                let mulG := min modCyc (symE.paramMulPow2 pname)
                                let p0 := max paramStep (max minReqPeriod (modCyc / max 1 mulG))
                                if symE.isAdditiveUniformInParam pname then
                                  if mulG ≥ 4 then paramStep else min p0 (max paramStep 4)
                                else p0
                        let neededSamples := max 1 (effPeriod / max 1 paramStep)
                        let fullGridTested := exactPeriod?.isSome && neededSamples ≤ 1024
                        let analysis := analyzeAmdSymbolicParam pname arch kind w execMask evalLaneAt paramStep effPeriod evalLaneAt1?
                        let exactAff? : Option (Nat × Nat) :=
                          if isDual then none else symE.matchExactAffineCol? pname o0
                        let isPer :=
                          fullGridTested &&
                          (fullWordPeriodic || broadcastInvariant ||
                           (analysis.verdict != .alwaysConflict && analysis.allGoodBankDistinct) ||
                           (analysis.verdict == .alwaysConflict && exactAff?.isSome))
                        let proofMeth := if isPer then "periodic_exact" else "bounded_sample"
                        let preStr :=
                          if !isPer then
                            analysis.precondition ++ " (bounded sample: non-periodic or broadcast-dependent op on param)"
                          else if analysis.verdict == .alwaysConflict && !fullWordPeriodic && !broadcastInvariant && exactAff?.isSome then
                            "unsatisfiable in Nat without overflow (conflicts for every non-zero stride)"
                          else
                            analysis.precondition
                        let affCol? : Option (Nat × Nat) :=
                          if isPer && effPeriod ≤ modCyc then exactAff? else none
                        let goodSample? : Option (Nat × Array Nat) :=
                          match analysis.goodResidues.head? with
                          | some r0 =>
                              let p0 := r0 + analysis.modulus
                              some (p0, mapLanes64 fun li =>
                                ((symE.evalWithParam p0 li).toNat + o0) % 0x100000000)
                          | none => none
                        parametricSites := parametricSites.push {
                          pc := pc, opcode := opcode, width := w, isStore := (kind == .store), offset := o0,
                          activeMask := execMask, activeLanes := popcount64 execMask, inLoop := inLp,
                          paramName := analysis.paramName, modulus := analysis.modulus,
                          alignStep := analysis.alignStep, verdict := analysis.verdict,
                          precondition := preStr, goodResidues := analysis.goodResidues,
                          badResidues := analysis.badResidues, worstWay := analysis.worstWay,
                          worstWitness := analysis.worstWitness, sourceFile := curSourceFile,
                          sourceLine := curSourceLine, kind := kind, sampleGoodAddrs? := goodSample?,
                          affineColBase? := affCol?, periodicityProved := isPer, param2Name := none,
                          proofMethod := proofMeth, bvCertExpr? := bvExpr?
                        }
                | some [p1, p2] =>
                    let bvExpr2? :=
                      if isDual then none
                      else
                        match symE.toBv32Lean? [(p1, "p1"), (p2, "p2")] with
                        | some se => some (if o0 == 0 then se else s!"({se} + {o0 % 0x100000000}#32)")
                        | none => none
                    let fullPeriod? : Option Nat :=
                      match symE.reqParamBits 32 with
                      | some b => if b ≤ 8 then some (max modCyc (1 <<< b)) else none
                      | none => none
                    let reqBits? := symE.reqParamBits needB
                    let bankPeriod? : Option Nat :=
                      match reqBits? with
                      | some b => if b ≤ 8 then some (max modCyc (1 <<< b)) else none
                      | none => none
                    let minReqPeriod : Nat :=
                      match reqBits? with
                      | some b => if b ≤ 8 then max 1 (1 <<< b) else modCyc
                      | none => modCyc
                    let fullWordPeriodic : Bool := fullPeriod?.isSome
                    let exactPeriod? : Option Nat :=
                      match fullPeriod? with
                      | some fp => some fp
                      | none => bankPeriod?
                    let uniformAbs2? : Option (ParamVerdict × Nat × Nat × Nat × Option Nat × String) :=
                      if exactPeriod?.isSome then none
                      else
                        let (absE, absSubs) := symE.abstractUniformNonPeriodic needB
                        if absSubs.isEmpty then none
                        else
                          match absE.reqParamBits needB, absE.paramVars? with
                          | some bAbs, some [uVar] =>
                              let absFullPer? :=
                                match absE.reqParamBits 32 with
                                | some b32 => if b32 ≤ 10 then some (max modCyc (1 <<< b32)) else none
                                | none => none
                              let absFullWord := absFullPer?.isSome
                              let absBcastInv := absE.isLaneFree || absE.isAdditiveUniformInParam uVar
                              if bAbs ≤ 10 then
                                let uPer := absFullPer?.getD (max modCyc (1 <<< bAbs))
                                let uMinReq := max 1 (1 <<< bAbs)
                                let uAl (v : Nat) : Bool := Id.run do
                                  for li in [0:64] do
                                    if execMask.testBit li then
                                      let base := (absE.evalWithParam v li).toNat
                                      if ((base + o0) % alignReq) != 0 then return false
                                      if let some o1 := o1? then
                                        if ((base + o1) % alignReq) != 0 then return false
                                  return true
                                let uStep := findAmdAlignStep uPer uAl
                                let mulG := min uPer (absE.paramMulPow2 uVar)
                                let baseP :=
                                  if absFullWord && !absBcastInv then max uStep uPer
                                  else max uStep (max uMinReq (uPer / max 1 mulG))
                                let effP :=
                                  if absE.isAdditiveUniformInParam uVar then
                                    if mulG ≥ 4 then uStep else min baseP (max uStep 4)
                                  else baseP
                                if effP / max 1 uStep ≤ 1024 then
                                  let eval1? := o1?.map fun o1 =>
                                    fun uVal (l : Fin 64) => ((absE.evalWithParam uVal l.val).toNat + o1) % 0x100000000
                                  let a := analyzeAmdSymbolicParam p1 arch kind w execMask
                                    (fun uVal l => ((absE.evalWithParam uVal l.val).toNat + o0) % 0x100000000) uStep effP eval1?
                                  let soundTransfer :=
                                    (a.verdict == .alwaysBcf && (absFullWord || absBcastInv || a.allGoodBankDistinct)) ||
                                    (a.verdict == .alwaysConflict && (absFullWord || absBcastInv))
                                  if soundTransfer then
                                    let pre :=
                                      if a.verdict == .alwaysBcf then
                                        s!"∀ ({p1}, {p2}): always bank-conflict-free (proved via warp-uniform abstraction)"
                                      else
                                        "unsatisfiable (conflicts for every value; proved via warp-uniform abstraction)"
                                    some (a.verdict, a.modulus, 1, a.worstWay, a.worstWitness, pre)
                                  else none
                                else none
                              else none
                          | _, _ => none
                    match uniformAbs2? with
                    | some (verd, modV, st1, wWay, wWit, preStr) =>
                        parametricSites := parametricSites.push {
                          pc := pc, opcode := opcode, width := w, isStore := (kind == .store), offset := o0,
                          activeMask := execMask, activeLanes := popcount64 execMask, inLoop := inLp,
                          paramName := p1, modulus := modV, alignStep := st1, verdict := verd,
                          precondition := preStr, goodResidues := [], badResidues := [],
                          worstWay := wWay, worstWitness := wWit, sourceFile := curSourceFile,
                          sourceLine := curSourceLine, kind := kind, sampleGoodAddrs? := none,
                          affineColBase? := none, periodicityProved := true, param2Name := some p2,
                          proofMethod := "uniform_abstracted", bvCertExpr? := bvExpr2?
                        }
                    | none =>
                        let basePeriod := exactPeriod?.getD modCyc
                        let broadcastInvariant : Bool :=
                          symE.isLaneFree || (symE.isAdditiveUniformInParam p1 && symE.isAdditiveUniformInParam p2)
                        let eval2 (v1 v2 : Nat) (l : Fin 64) : Nat :=
                          ((symE.evalWithParam2 p1 p2 v1 v2 l.val).toNat + o0) % 0x100000000
                        let eval2_1? := o1?.map fun o1 =>
                          fun v1 v2 (l : Fin 64) => ((symE.evalWithParam2 p1 p2 v1 v2 l.val).toNat + o1) % 0x100000000
                        let al1 (v : Nat) : Bool := Id.run do
                          for li in [0:64] do
                            if execMask.testBit li then
                              let base := (symE.evalWithParam2 p1 p2 v basePeriod li).toNat
                              if ((base + o0) % alignReq) != 0 then return false
                              if let some o1 := o1? then
                                if ((base + o1) % alignReq) != 0 then return false
                          return true
                        let al2 (v : Nat) : Bool := Id.run do
                          for li in [0:64] do
                            if execMask.testBit li then
                              let base := (symE.evalWithParam2 p1 p2 basePeriod v li).toNat
                              if ((base + o0) % alignReq) != 0 then return false
                              if let some o1 := o1? then
                                if ((base + o1) % alignReq) != 0 then return false
                          return true
                        let step1 := findAmdAlignStep basePeriod al1
                        let step2 := findAmdAlignStep basePeriod al2
                        let effP1 : Nat :=
                          match exactPeriod? with
                          | none => modCyc
                          | some bp =>
                              if fullWordPeriodic && !broadcastInvariant then max step1 bp
                              else if bp > modCyc then max step1 bp
                              else
                                let g1 := min modCyc (symE.paramMulPow2 p1)
                                let p0 := max step1 (max minReqPeriod (modCyc / max 1 g1))
                                if symE.isAdditiveUniformInParam p1 then (if g1 ≥ 4 then step1 else min p0 (max step1 4))
                                else p0
                        let effP2 : Nat :=
                          match exactPeriod? with
                          | none => modCyc
                          | some bp =>
                              if fullWordPeriodic && !broadcastInvariant then max step2 bp
                              else if bp > modCyc then max step2 bp
                              else
                                let g2 := min modCyc (symE.paramMulPow2 p2)
                                let p0 := max step2 (max minReqPeriod (modCyc / max 1 g2))
                                if symE.isAdditiveUniformInParam p2 then (if g2 ≥ 4 then step2 else min p0 (max step2 4))
                                else p0
                        let n1 := max 1 (effP1 / max 1 step1)
                        let n2 := max 1 (effP2 / max 1 step2)
                        let fullGridTested := exactPeriod?.isSome && n1 ≤ 32 && n2 ≤ 32 && n1 * n2 ≤ 256
                        let maxAx := if fullGridTested then 32 else 4
                        let a2 := analyzeAmdSymbolicParam2 p1 p2 arch kind w execMask eval2 step1 step2 effP1 effP2 maxAx eval2_1?
                        let isPer :=
                          fullGridTested &&
                          (fullWordPeriodic || broadcastInvariant ||
                           (a2.verdict != .alwaysConflict && a2.allGoodBankDistinct))
                        let proofMeth := if isPer then "periodic_exact" else "bounded_sample"
                        let preStr :=
                          if isPer then a2.precondition
                          else a2.precondition ++ " (bounded sample: non-periodic or broadcast-dependent op on param)"
                        parametricSites := parametricSites.push {
                          pc := pc, opcode := opcode, width := w, isStore := (kind == .store), offset := o0,
                          activeMask := execMask, activeLanes := popcount64 execMask, inLoop := inLp,
                          paramName := p1, modulus := a2.modulus,
                          alignStep := a2.step1, verdict := a2.verdict,
                          precondition := preStr, goodResidues := [], badResidues := [],
                          worstWay := a2.worstWay, worstWitness := a2.worstWitness.map Prod.fst,
                          sourceFile := curSourceFile, sourceLine := curSourceLine,
                          kind := kind, sampleGoodAddrs? := none, affineColBase? := none,
                          periodicityProved := isPer, param2Name := some p2,
                          alignStep2 := a2.step2,
                          proofMethod := proofMeth, bvCertExpr? := bvExpr2?
                        }
                | _ => pure ()
            if kind == .load || kind == .atomic then
              if let some rng := dstInv? then
                if certAstEligible && certAstOps.size < 40 then
                  certAstOps := certAstOps.push s!".invalidate {fmtCertRange rng}"
                else if certAstOps.size ≥ 40 then certAstEligible := false
        | some va =>
            let addrAligned := opIsAligned vAligned sAligned addrOp
            let activeLanes := popcount64 execMask
            let align := widthAlign w
            let rawIvs := getOpIvs pc vIvStrides sIvStrides addrOp
            let rawStg := if inLp then getOpStage vStage sStage addrOp else none
            let (s1, _, stN, stStride, ivListOut, stModOut) := activeSweepParams rawIvs rawStg
            let deltas := boundedMultiIvDeltas ivListOut stN stStride
            let mut siteBaseBcf := true
            match offs with
            | [o0, o1] =>
                sitesTotal := sitesTotal + 1
                sitesSliced := sitesSliced + 1
                if activeLanes < 64 then maskedSites := maskedSites + 1
                let addrFn0 : Fin 64 → Nat := fun l => (va[l.val]!.toNat + o0) % 0x100000000
                let addrFn1 : Fin 64 → Nat := fun l => (va[l.val]!.toNat + o1) % 0x100000000
                let (baseBcf, _, _) := fastMaskedAmdDualLdsStats arch kind w execMask addrFn0 addrFn1
                siteBaseBcf := baseBcf
                let mut bcf := true
                let mut mw : Nat := 1
                let mut ex : Nat := 0
                for delta in deltas do
                  let af0 : Fin 64 → Nat := fun l => (va[l.val]!.toNat + o0 + delta) % 0x100000000
                  let af1 : Fin 64 → Nat := fun l => (va[l.val]!.toNat + o1 + delta) % 0x100000000
                  let (b1, m1, e1) := fastMaskedAmdDualLdsStats arch kind w execMask af0 af1
                  bcf := bcf && b1
                  if m1 > mw then mw := m1
                  if e1 > ex then ex := e1
                let mut alOk := true
                if align > 1 then
                  for i in [0:64] do
                    if execMask.testBit i &&
                        (((va[i]!.toNat + o0) % align != 0) || ((va[i]!.toNat + o1) % align != 0)) then
                      alOk := false
                if !alOk then
                  sitesMis := sitesMis + 1
                  errors := errors.push s!"Misaligned LDS `{opcode}` at pc={pc} (offset0={o0}, offset1={o1}, required {align}B alignment)"
                let mut bOk := true
                let mut bMaxEnd : Option Nat := none
                if !hasDynamicBranch && !isMultiWave then
                  for st in [0:stN] do
                    let delta := st * stStride
                    let af0 : Fin 64 → Nat := fun l => (va[l.val]!.toNat + o0 + delta) % 0x100000000
                    let af1 : Fin 64 → Nat := fun l => (va[l.val]!.toNat + o1 + delta) % 0x100000000
                    let (ok0, me0) := checkLdsAddrsBounds ldsBytes execMask w.bytesPerAccess af0
                    let (ok1, me1) := checkLdsAddrsBounds ldsBytes execMask w.bytesPerAccess af1
                    if !ok0 then
                      bOk := false
                      bMaxEnd := some (max (bMaxEnd.getD 0) (me0.getD 0))
                    if !ok1 then
                      bOk := false
                      bMaxEnd := some (max (bMaxEnd.getD 0) (me1.getD 0))
                if !bOk then
                  ldsBoundsViolations := ldsBoundsViolations + 1
                  errors := errors.push s!"LDS out-of-bounds access at pc={pc} `{opcode}` (dual offsets {o0}/{o1}): max end byte {bMaxEnd.getD 0} exceeds static LDS size {ldsBytes}B"
                let mut uninit := false
                let mut wCol := false
                if kind == .store || kind == .atomic then
                  if kind == .store then
                    let c0 := !(fastMaskedAmdLdsWriteCollisionStats w execMask addrFn0).1
                    let c1 := !(fastMaskedAmdLdsWriteCollisionStats w execMask addrFn1).1
                    wCol := c0 || c1
                  for st in [0:stN] do
                    let delta := st * stStride
                    let af0 : Fin 64 → Nat := fun l => (va[l.val]!.toNat + o0 + delta) % 0x100000000
                    let af1 : Fin 64 → Nat := fun l => (va[l.val]!.toNat + o1 + delta) % 0x100000000
                    writtenWords := markWordsWritten writtenWords execMask w.bytesPerAccess af0
                    writtenWords := markWordsWritten writtenWords execMask w.bytesPerAccess af1
                  if s1 > 0 && ldsBytes > 0 then
                    let k1Lim := min 64 (ldsBytes / s1 + 1)
                    for k1 in [1:k1Lim] do
                      let af0 : Fin 64 → Nat := fun l => (va[l.val]!.toNat + o0 + k1 * s1) % 0x100000000
                      let af1 : Fin 64 → Nat := fun l => (va[l.val]!.toNat + o1 + k1 * s1) % 0x100000000
                      writtenWords := markWordsWritten writtenWords execMask w.bytesPerAccess af0
                      writtenWords := markWordsWritten writtenWords execMask w.bytesPerAccess af1
                else if seenBarrierAfterWrite && !hasUnknownLdsWrite && !isMultiWave && !hasDynamicBranch && ldsBytes > 0 then
                  if !(checkWordsWritten writtenWords execMask w.bytesPerAccess addrFn0) ||
                     !(checkWordsWritten writtenWords execMask w.bytesPerAccess addrFn1) then
                    uninit := true
                    ldsUninitReads := ldsUninitReads + 1
                    errors := errors.push s!"Uninitialized LDS read after s_barrier at pc={pc} `{opcode}` (dual offsets {o0}/{o1}): active lane reads unwritten LDS word"
                if bcf then sitesBcf := sitesBcf + 1
                else
                  sitesConf := sitesConf + 1
                  if inLp then sitesHotConf := sitesHotConf + 1
                  let kindLbl := match kind with | .store => "store" | .load => "load" | .atomic => "atomic"
                  errors := errors.push s!"LDS {mw}-way {kindLbl} bank conflict on {amdArchStr arch} at pc={pc} `{opcode}` ({amdWidthStr w}, dual offsets {o0}/{o1})"
                let sampleArr0 : Array Nat :=
                  mapLanes64 (fun i => (va[i]!.toNat + o0) % 0x100000000)
                let sampleArr1 : Array Nat :=
                  mapLanes64 (fun i => (va[i]!.toNat + o1) % 0x100000000)
                sites := sites.push {
                  pc := pc, opcode := opcode, width := w, isStore := (kind == .store), kind := kind,
                  accessBytes := w.bytesPerAccess * 2, offset := o0, offset1 := some o1,
                  maxWay := mw, excessWavefronts := ex,
                  bankConflictFree := bcf, aligned := alOk,
                  activeMask := execMask, activeLanes := activeLanes, inLoop := inLp,
                  sampleAddrs := sampleArr0, sampleAddrs1 := sampleArr1,
                  sourceFile := curSourceFile, sourceLine := curSourceLine,
                  loopDepth := lpDepth,
                  boundsOk := bOk, boundsViolationMaxEnd := bMaxEnd,
                  uninitRead := uninit, isDirectLds := false, isTranspose := isTr,
                  writeCollision := wCol, ivStrides := ivListOut, stageMod := stModOut,
                  hasAlignedBase := addrAligned
                }
            | _ =>
                for off in offs do
                  sitesTotal := sitesTotal + 1
                  sitesSliced := sitesSliced + 1
                  if activeLanes < 64 then maskedSites := maskedSites + 1
                  let sampleArr : Array Nat :=
                    if off == 0 then mapLanes64 (fun i => va[i]!.toNat)
                    else mapLanes64 (fun i => (va[i]!.toNat + off) % 0x100000000)
                  let addrFn : Fin 64 → Nat := fun l => sampleArr[l.val]!
                  let (baseBcf, baseMw, baseEx) := fastMaskedAmdLdsStatsArr arch kind w execMask sampleArr
                  siteBaseBcf := siteBaseBcf && baseBcf
                  let mut bcf := baseBcf
                  let mut mw : Nat := baseMw
                  let mut ex : Nat := baseEx
                  if !(deltas.length == 1 && deltas.head? == some 0) then
                    bcf := true
                    mw := 1
                    ex := 0
                    let mut addrsBuf : Array Nat := Array.replicate 64 0
                    for delta in deltas do
                      let (b1, m1, e1) :=
                        if delta == 0 then (baseBcf, baseMw, baseEx)
                        else Id.run do
                          let mut buf := addrsBuf
                          for li in [0:64] do
                            if execMask.testBit li then
                              buf := buf.set! li ((sampleArr[li]! + delta) % 0x100000000)
                          return fastMaskedAmdLdsStatsArr arch kind w execMask buf
                      bcf := bcf && b1
                      if m1 > mw then mw := m1
                      if e1 > ex then ex := e1
                  let mut alOk := true
                  if align > 1 then
                    for i in [0:64] do
                      if execMask.testBit i && sampleArr[i]! % align != 0 then
                        alOk := false
                  if !alOk then
                    sitesMis := sitesMis + 1
                    errors := errors.push s!"Misaligned LDS `{opcode}` at pc={pc} (offset={off}, required {align}B alignment)"
                  let mut bOk := true
                  let mut bMaxEnd : Option Nat := none
                  if !hasDynamicBranch && !isMultiWave then
                    for st in [0:stN] do
                      let delta := st * stStride
                      let af : Fin 64 → Nat := fun l => (va[l.val]!.toNat + off + delta) % 0x100000000
                      let (ok0, me0) := checkLdsAddrsBounds ldsBytes execMask w.bytesPerAccess af
                      if !ok0 then
                        bOk := false
                        bMaxEnd := some (max (bMaxEnd.getD 0) (me0.getD 0))
                  if !bOk then
                    ldsBoundsViolations := ldsBoundsViolations + 1
                    errors := errors.push s!"LDS out-of-bounds access at pc={pc} `{opcode}` (offset={off}): max end byte {bMaxEnd.getD 0} exceeds static LDS size {ldsBytes}B"
                  let mut uninit := false
                  let mut wCol := false
                  if kind == .store || kind == .atomic then
                    if kind == .store then
                      wCol := !(fastMaskedAmdLdsWriteCollisionStats w execMask addrFn).1
                    for st in [0:stN] do
                      let delta := st * stStride
                      let af : Fin 64 → Nat := fun l => (va[l.val]!.toNat + off + delta) % 0x100000000
                      writtenWords := markWordsWritten writtenWords execMask w.bytesPerAccess af
                    if s1 > 0 && ldsBytes > 0 then
                      let k1Lim := min 64 (ldsBytes / s1 + 1)
                      for k1 in [1:k1Lim] do
                        let af : Fin 64 → Nat := fun l => (va[l.val]!.toNat + off + k1 * s1) % 0x100000000
                        writtenWords := markWordsWritten writtenWords execMask w.bytesPerAccess af
                  else if seenBarrierAfterWrite && !hasUnknownLdsWrite && !isMultiWave && !hasDynamicBranch && ldsBytes > 0 then
                    if !(checkWordsWritten writtenWords execMask w.bytesPerAccess addrFn) then
                      uninit := true
                      ldsUninitReads := ldsUninitReads + 1
                      errors := errors.push s!"Uninitialized LDS read after s_barrier at pc={pc} `{opcode}` (offset={off}): active lane reads unwritten LDS word"
                  if bcf then sitesBcf := sitesBcf + 1
                  else
                    sitesConf := sitesConf + 1
                    if inLp then sitesHotConf := sitesHotConf + 1
                    let kindLbl := match kind with | .store => "store" | .load => "load" | .atomic => "atomic"
                    errors := errors.push s!"LDS {mw}-way {kindLbl} bank conflict on {amdArchStr arch} at pc={pc} `{opcode}` ({amdWidthStr w})"
                  sites := sites.push {
                    pc := pc, opcode := opcode, width := w, isStore := (kind == .store), kind := kind,
                    accessBytes := w.bytesPerAccess, offset := off,
                    maxWay := mw, excessWavefronts := ex,
                    bankConflictFree := bcf, aligned := alOk,
                    activeMask := execMask, activeLanes := activeLanes, inLoop := inLp,
                    sampleAddrs := sampleArr,
                    sourceFile := curSourceFile, sourceLine := curSourceLine,
                    loopDepth := lpDepth,
                    boundsOk := bOk, boundsViolationMaxEnd := bMaxEnd,
                    uninitRead := uninit, isDirectLds := false, isTranspose := isTr,
                    writeCollision := wCol, ivStrides := ivListOut, stageMod := stModOut,
                    hasAlignedBase := addrAligned
                  }
            if siteBaseBcf && (offs.length == 1 || offs.length == 2) && certAstEligible && certAstOps.size < 40 then
              let kindCtor := match kind with | .store => ".store" | .load => ".load" | .atomic => ".atomic"
              certAstOps := certAstOps.push
                s!".dsMem {fmtCertWidth w} {kindCtor} {fmtCertOp addrOp} {fmtCertNatList offs} {fmtCertOptRange dstInv?}"
              certAstHasBcfSite := true
            else if kind == .load || kind == .atomic then
              if let some rng := dstInv? then
                if certAstEligible && certAstOps.size < 40 then
                  certAstOps := certAstOps.push s!".invalidate {fmtCertRange rng}"
                else if certAstOps.size ≥ 40 then certAstEligible := false
        if kind == .load || kind == .atomic then
          if let some rng := dstInv? then
            for i in [rng.lo : min (rng.hi + 1) (match rng.kind with | .vgpr => vregs.size | .sgpr => sregs.size)] do
              match rng.kind with
              | .vgpr =>
                  if vregs[i]!.isSome then
                    vregs := vregs.set! i none; vVer := vVer.set! i regVer; regVer := regVer + 1
                  if vAligned[i]! then vAligned := vAligned.set! i false
                  if !vIvStrides[i]!.isEmpty then vIvStrides := vIvStrides.set! i []
                  if vStage[i]!.isSome then vStage := vStage.set! i none
                  if anyParamSym && vSym[i]!.isSome then vSym := vSym.set! i none
              | .sgpr =>
                  if sregs[i]!.isSome then
                    sregs := sregs.set! i none; sVer := sVer.set! i regVer; regVer := regVer + 1
                  if sAligned[i]! then sAligned := sAligned.set! i false
                  if !sIvStrides[i]!.isEmpty then sIvStrides := sIvStrides.set! i []
                  if sStage[i]!.isSome then sStage := sStage.set! i none
                  if anyParamSym && sSym[i]!.isSome then sSym := sSym.set! i none
    | .globalMem opcode eb isStore addrOp off dstInv? =>
        globalMemOps := globalMemOps + 1
        if let some va := evalOp vregs sregs addrOp then
          let effU32 := va.map (fun a => a + UInt32.ofNat off)
          if !isUniform64 effU32 then
            let effNat := effU32.map (fun a => a.toNat)
            let lb := arch.cacheLineBytes
            let distinct := fastDistinctCacheLines lb effNat eb
            let ideal := max 1 ((64 * eb + lb - 1) / lb)
            let coal := distinct ≤ ideal
            if distinct > ideal * 2 then
              warnings := warnings.push s!"Uncoalesced global access at pc={pc} `{opcode}` ({eb}B/lane): {distinct} {lb}B cache lines (ideal {ideal})"
            globalSites := globalSites.push {
              pc := pc, opcode := opcode, accessBytes := eb,
              distinctCacheLines64 := distinct, idealCacheLines64 := ideal, coalesced := coal
            }
        if !isStore then
          if let some rng := dstInv? then
            if certAstEligible && certAstOps.size < 40 then
              certAstOps := certAstOps.push s!".invalidate {fmtCertRange rng}"
            else if certAstOps.size ≥ 40 then certAstEligible := false
            for i in [rng.lo : min (rng.hi + 1) (match rng.kind with | .vgpr => vregs.size | .sgpr => sregs.size)] do
              match rng.kind with
              | .vgpr =>
                  if vregs[i]!.isSome then
                    vregs := vregs.set! i none; vVer := vVer.set! i regVer; regVer := regVer + 1
                  if vAligned[i]! then vAligned := vAligned.set! i false
                  if !vIvStrides[i]!.isEmpty then vIvStrides := vIvStrides.set! i []
                  if vStage[i]!.isSome then vStage := vStage.set! i none
                  if anyParamSym && vSym[i]!.isSome then vSym := vSym.set! i none
              | .sgpr =>
                  if sregs[i]!.isSome then
                    sregs := sregs.set! i none; sVer := sVer.set! i regVer; regVer := regVer + 1
                  if sAligned[i]! then sAligned := sAligned.set! i false
                  if !sIvStrides[i]!.isEmpty then sIvStrides := sIvStrides.set! i []
                  if sStage[i]!.isSome then sStage := sStage.set! i none
                  if anyParamSym && sSym[i]!.isSome then sSym := sSym.set! i none
    | .invalidate rng =>
        if certAstEligible && certAstOps.size < 40 then
          certAstOps := certAstOps.push s!".invalidate {fmtCertRange rng}"
        else if certAstOps.size ≥ 40 then certAstEligible := false
        let kernLoad? :=
          if rng.kind == .sgpr && (lf &&& 64) != 0 then parseKernargLoad? rawLine
          else none
        let hasConsts := !constArgs.isEmpty
        let hasAligns := !alignedArgs.isEmpty
        for i in [rng.lo : min (rng.hi + 1) (match rng.kind with | .vgpr => vregs.size | .sgpr => sregs.size)] do
          let restoredConst := if hasConsts then findConstReg rng.kind i else none
          let restoredAlign := if hasAligns then hasAlignedReg rng.kind i else false
          match rng.kind with
          | .vgpr =>
              match restoredConst with
              | some val =>
                  vregs := vregs.set! i (some (Array.replicate 64 (UInt32.ofNat val)))
                  vVer := vVer.set! i regVer; regVer := regVer + 1
                  if vAligned[i]! then vAligned := vAligned.set! i false
              | none =>
                  if restoredAlign then
                    vregs := vregs.set! i (some zeroArr)
                    vVer := vVer.set! i regVer; regVer := regVer + 1
                    vAligned := vAligned.set! i true
                  else
                    if vregs[i]!.isSome then
                      vregs := vregs.set! i none; vVer := vVer.set! i regVer; regVer := regVer + 1
                    if vAligned[i]! then vAligned := vAligned.set! i false
              if anyParamSym && vSym[i]!.isSome then vSym := vSym.set! i none
              if !vIvStrides[i]!.isEmpty then vIvStrides := vIvStrides.set! i []
              if vStage[i]!.isSome then vStage := vStage.set! i none
              if writelaneHit?.isNone && !laneSpills.isEmpty then
                laneSpills := eraseVgprLaneSpills laneSpills i
          | .sgpr =>
              match restoredConst with
              | some val =>
                  sregs := sregs.set! i (some (Array.replicate 64 (UInt32.ofNat val)))
                  sVer := sVer.set! i regVer; regVer := regVer + 1
                  if sAligned[i]! then sAligned := sAligned.set! i false
                  if anyParamSym && sSym[i]!.isSome then sSym := sSym.set! i none
              | none =>
                  if restoredAlign then
                    sregs := sregs.set! i (some zeroArr)
                    sVer := sVer.set! i regVer; regVer := regVer + 1
                    sAligned := sAligned.set! i true
                    if anyParamSym && sSym[i]!.isSome then sSym := sSym.set! i none
                  else
                    if sregs[i]!.isSome then
                      sregs := sregs.set! i none; sVer := sVer.set! i regVer; regVer := regVer + 1
                    if sAligned[i]! then sAligned := sAligned.set! i false
                    match kernLoad? with
                    | some (_, kName) =>
                        anyParamSym := true
                        let nm := if i == rng.lo then kName else s!"{kName}_w{i - rng.lo}"
                        sSym := sSym.set! i (some (.param nm, 1))
                    | none =>
                        if anyParamSym && sSym[i]!.isSome then sSym := sSym.set! i none
              if !sIvStrides[i]!.isEmpty then sIvStrides := sIvStrides.set! i []
              if sStage[i]!.isSome then sStage := sStage.set! i none
              sgprMasks := eraseSgprPairMasks sgprMasks i
              savedExec := eraseSgprPairMasks savedExec i

    -- Synchronize 64-bit `EXEC` changes into the string-free `AmdCertInstr` AST
    if execMask != prevExecMask then
      let lo32 := execMask &&& 0xFFFFFFFF
      let hi32 := (execMask >>> 32) &&& 0xFFFFFFFF
      if certAstEligible && certAstOps.size + 2 ≤ 40 then
        certAstOps := certAstOps.push s!".movExecHalf false {lo32}"
        certAstOps := certAstOps.push s!".movExecHalf true {hi32}"
      else
        certAstEligible := false

  -- Compute hot-loop impact tier & priority score using full-kernel op counts
  let ldsOps := dsReadOps + dsWriteOps + dsAtomicOps + bufferLdsOps
  sites := sites.map fun s =>
    let (tier, score) :=
      if !s.boundsOk || s.uninitRead || !s.aligned || s.writeCollision then
        ("correctness", 1000)
      else if s.excessWavefronts == 0 then
        ("clean", 0)
      else if s.loopDepth == 0 then
        ("epilogue/init", 10 + s.excessWavefronts)
      else if globalMemOps ≥ 2 * ldsOps && mfmaOps == 0 then
        ("likely-hbm-bound", 25 + s.excessWavefronts)
      else
        ("hot-loop", 100 * s.loopDepth + 10 * s.excessWavefronts)
    { s with impactTier := tier, priorityScore := score }

  if scratchHotOps > 0 then
    warnings := warnings.push s!"PATTERN-09: {scratchHotOps} hot-loop scratch/spill op(s) ({scratchLoadOps} loads, {scratchStoreOps} stores, {metaInfo.scratch}B private segment)"
  else if scratchOps > 0 || metaInfo.scratch > 0 then
    warnings := warnings.push s!"Scratch/register spill activity: {scratchOps} scratch ops ({scratchLoadOps} loads, {scratchStoreOps} stores), {metaInfo.scratch}B private segment"

  let assumptions : Array String :=
    (constArgs.map (fun p => s!"{p.1}={p.2}") ++
     alignedArgs.map (fun p => s!"{p.1}%{p.2}=0")).toArray

  return ({
    name := name, arch := arch, isaLines := lines.size,
    staticLdsBytes := ldsBytes, scratchBytes := metaInfo.scratch,
    vgprCount := metaInfo.vgpr, sgprCount := metaInfo.sgpr,
    dsReadOps := dsReadOps, dsWriteOps := dsWriteOps, dsTransposeOps := dsTransposeOps,
    globalMemOps := globalMemOps, bufferLdsOps := bufferLdsOps,
    mfmaOps := mfmaOps, scratchOps := scratchOps,
    scratchLoadOps := scratchLoadOps, scratchStoreOps := scratchStoreOps,
    scratchHotOps := scratchHotOps,
    ldsSitesTotal := sitesTotal, ldsSitesSliced := sitesSliced,
    ldsSitesBcf := sitesBcf, ldsSitesConf := sitesConf,
    ldsSitesHotConf := sitesHotConf, ldsSitesMisaligned := sitesMis,
    maskedSites := maskedSites, sites := sites, globalSites := globalSites,
    errors := errors, warnings := warnings,
    ldsBoundsViolations := ldsBoundsViolations,
    ldsUninitReads := ldsUninitReads,
    directLdsSitesTotal := directLdsSitesTotal,
    directLdsSitesSliced := directLdsSitesSliced,
    certAstOps := certAstOps,
    certAstHasBcfSite := certAstHasBcfSite,
    certAstEligible := certAstEligible,
    dsAtomicOps := dsAtomicOps,
    unmodeledLdsOps := unmodeledLdsOps,
    assumptions := assumptions,
    constAssumptions := constArgs,
    alignedAssumptions := alignedArgs,
    parametricSites := parametricSites
  }, sawStaticWaveSkip)

/-- Detect same-base contiguous narrow AMDGPU global load/store bursts (`global_load/store` <= 4B,
    >= 4 adjacent offsets within one basic block without intervening base-register mutation). -/
def detectAmdGlobalDevecBursts (instrs : Array AmdInstr) (depths : Array Nat) :
    Nat × Nat × Array String := Id.run do
  let mut bursts : Nat := 0
  let mut hotBursts : Nat := 0
  let mut warns : Array String := #[]
  let mut gBursts : Std.HashMap (Bool × Nat × Nat) (Array (Int × Bool)) := {}
  let flushEntries (entries : Array (Bool × Nat × Nat × Array (Int × Bool)))
      (bc hc : Nat) (ws : Array String) : Nat × Nat × Array String := Id.run do
    let mut b := bc
    let mut h := hc
    let mut w := ws
    for (isSt, eb, rk, arr) in entries do
      for (runLen, o0, oLast, isHot) in findContiguousAccessBursts eb arr do
        b := b + 1
        if isHot then h := h + 1
        let span := runLen * eb
        let tgtW := if span ≥ 16 then "b128" else if span ≥ 8 then "b64" else "b32"
        let opNm := if isSt then "global_store" else "global_load"
        let regNm := if rk ≥ 1000 then s!"s{rk - 1000}" else s!"v{rk}"
        let hotTag := if isHot then " (hot loop)" else ""
        w := w.push s!"GLOBAL-DEVEC{hotTag}: {runLen}x contiguous {eb}B `{opNm}` on [{regNm}+{o0}..+{oLast}] ({span}B span; vectorizable to {tgtW})"
    return (b, h, w)
  let flushAll (m : Std.HashMap (Bool × Nat × Nat) (Array (Int × Bool)))
      (bc hc : Nat) (ws : Array String) : Nat × Nat × Array String :=
    if m.isEmpty then (bc, hc, ws)
    else
      let arr := m.toList.toArray.map (fun ((isSt, eb, rk), a) => (isSt, eb, rk, a))
      flushEntries arr bc hc ws
  let flushRegRange (m : Std.HashMap (Bool × Nat × Nat) (Array (Int × Bool)))
      (kind : AmdRegKind) (lo hi : Nat) (bc hc : Nat) (ws : Array String) :
      Std.HashMap (Bool × Nat × Nat) (Array (Int × Bool)) × Nat × Nat × Array String := Id.run do
    if m.isEmpty then return (m, bc, hc, ws)
    let baseOff : Nat := match kind with | .vgpr => 0 | .sgpr => 1000
    let kLo := baseOff + lo
    let kHi := baseOff + hi
    let mut toFlush : Array (Bool × Nat × Nat × Array (Int × Bool)) := #[]
    let mut nextM : Std.HashMap (Bool × Nat × Nat) (Array (Int × Bool)) := {}
    for ((isSt, eb, rk), arr) in m.toList do
      -- 64-bit AMDGPU global base pointers occupy register pair `[rk : rk+1]`
      let ov := (rk ≥ kLo && rk ≤ kHi) || (rk + 1 ≥ kLo && rk + 1 ≤ kHi)
      if ov then toFlush := toFlush.push (isSt, eb, rk, arr)
      else nextM := nextM.insert (isSt, eb, rk) arr
    if toFlush.isEmpty then return (m, bc, hc, ws)
    let (b', h', w') := flushEntries toFlush bc hc ws
    return (nextM, b', h', w')
  for pc in [0:instrs.size] do
    let inLp := (depths.getD pc 0) > 0
    match instrs[pc]! with
    | .label _ | .branch _ =>
        let (b', h', w') := flushAll gBursts bursts hotBursts warns
        bursts := b'; hotBursts := h'; warns := w'; gBursts := {}
    | .globalMem _ eb isStore addrOp off dstInv? =>
        if eb ≤ 4 then
          if let .reg r := addrOp then
            let key := (isStore, eb, amdRegKey r)
            let prev := gBursts.getD key #[]
            gBursts := gBursts.insert key (prev.push (Int.ofNat off, inLp))
        if !isStore then
          if let some rng := dstInv? then
            let (m', b', h', w') := flushRegRange gBursts rng.kind rng.lo rng.hi bursts hotBursts warns
            gBursts := m'; bursts := b'; hotBursts := h'; warns := w'
    | .mov dst _ | .mbcntLo dst | .mbcntHi dst _ | .readfirstlane dst _
    | .laneShuffle _ dst _ _ _ | .binOp _ dst _ _ | .triOp _ dst _ _ _ =>
        let (m', b', h', w') := flushRegRange gBursts dst.kind dst.idx dst.idx bursts hotBursts warns
        gBursts := m'; bursts := b'; hotBursts := h'; warns := w'
    | .permlaneSwap _ dst src =>
        let (m1, b1, h1, w1) := flushRegRange gBursts dst.kind dst.idx dst.idx bursts hotBursts warns
        let (m2, b2, h2, w2) := flushRegRange m1 src.kind src.idx src.idx b1 h1 w1
        gBursts := m2; bursts := b2; hotBursts := h2; warns := w2
    | .dsMem _ _ _ _ _ (some rng) | .scratch _ (some rng) | .invalidate rng =>
        let (m', b', h', w') := flushRegRange gBursts rng.kind rng.lo rng.hi bursts hotBursts warns
        gBursts := m'; bursts := b'; hotBursts := h'; warns := w'
    | _ => pure ()
  let (b', h', w') := flushAll gBursts bursts hotBursts warns
  return (b', h', w')

/-- Detect hot-loop AMDGPU numeric lowering guardrails (static heuristic warnings, not proofs):
    `NUMERIC-SLOWPATH` (`s_swappc_b64`/`s_call_b64`), `ACCIDENTAL-FP64` (F32->F64->DALU->F32 round-trip),
    `HOT-INT-DIV` (emulated `v_cvt_f*_i/u32` + `v_rcp_f*` + `v_cvt_i/u32_f*`), and `FP16-DEVEC`. -/
def detectAmdNumericGuardrails (name : String) (lines : Array String) (depths : Array Nat) :
    Nat × Nat × Nat × Nat × Array String := Id.run do
  let isLegitFp64Name := TileCert.Isa.isLegitFp64KernelName name
  let mut hotCalls : Nat := 0
  let mut hotF32ToF64 : Nat := 0
  let mut hotFp64Alu : Nat := 0
  let mut hotF64ToF32 : Nat := 0
  let mut hotI2F : Nat := 0
  let mut hotRcp : Nat := 0
  let mut hotF2I : Nat := 0
  let mut hotFp16Scalar : Nat := 0
  let mut hotFp16Packed : Nat := 0
  for pc in [0:lines.size] do
    if (depths.getD pc 0) == 0 then continue
    let raw := (stripInlineComment lines[pc]!).trimAscii.toString
    if raw.isEmpty || raw.startsWith "." || raw.endsWith ":" then continue
    let mn := ((raw.splitOn " ").headD "").splitOn "\t" |>.headD "" |>.toLower
    if mn == "s_swappc_b64" || mn == "s_call_b64" then
      hotCalls := hotCalls + 1
    else if mn.startsWith "v_cvt_f64_f32" then
      hotF32ToF64 := hotF32ToF64 + 1
    else if mn.startsWith "v_cvt_f32_f64" then
      hotF64ToF32 := hotF64ToF32 + 1
    else if mn.startsWith "v_add_f64" || mn.startsWith "v_sub_f64" || mn.startsWith "v_subrev_f64" ||
            mn.startsWith "v_mul_f64" || mn.startsWith "v_fma_f64" || mn.startsWith "v_fmac_f64" ||
            mn.startsWith "v_mac_f64" || mn.startsWith "v_div_scale_f64" ||
            mn.startsWith "v_rcp_f64" || mn.startsWith "v_rsq_f64" then
      hotFp64Alu := hotFp64Alu + 1
    else if mn.startsWith "v_cvt_f32_u32" || mn.startsWith "v_cvt_f32_i32" ||
            mn.startsWith "v_cvt_f64_u32" || mn.startsWith "v_cvt_f64_i32" then
      hotI2F := hotI2F + 1
    else if mn.startsWith "v_rcp_iflag_f32" then
      hotRcp := hotRcp + 1
    else if mn.startsWith "v_cvt_u32_f32" || mn.startsWith "v_cvt_i32_f32" ||
            mn.startsWith "v_cvt_u32_f64" || mn.startsWith "v_cvt_i32_f64" then
      hotF2I := hotF2I + 1
    else if mn.startsWith "v_add_f16" || mn.startsWith "v_sub_f16" || mn.startsWith "v_subrev_f16" ||
            mn.startsWith "v_mul_f16" || mn.startsWith "v_fma_f16" || mn.startsWith "v_mac_f16" ||
            mn.startsWith "v_fmac_f16" || mn.startsWith "v_fmamk_f16" || mn.startsWith "v_fmaak_f16" then
      hotFp16Scalar := hotFp16Scalar + 1
    else if mn.startsWith "v_pk_add_f16" || mn.startsWith "v_pk_sub_f16" ||
            mn.startsWith "v_pk_mul_f16" || mn.startsWith "v_pk_fma_f16" ||
            mn.startsWith "v_pk_fmac_f16" then
      hotFp16Packed := hotFp16Packed + 1
  let hotIntDivCnt :=
    if hotI2F > 0 && hotRcp > 0 && hotF2I > 0 then hotRcp else 0
  let (nlCounts, warns) := TileCert.Isa.finalizeNumericLint
    isLegitFp64Name "`s_swappc_b64`/`s_call_b64`" hotCalls hotF32ToF64 hotFp64Alu hotF64ToF32
    hotIntDivCnt s!"emulated integer div/rem sequence ({hotI2F} cvt-to-fp, {hotRcp} rcp, {hotF2I} cvt-to-int)"
    hotFp16Scalar hotFp16Packed "FP16 ALU ops (`v_*_f16`) with 0 packed `v_pk_*_f16` ops"
  return (nlCounts.hotNumericSlowpaths, nlCounts.hotAccidentalFp64, nlCounts.hotIntDivOps, nlCounts.hotFp16ScalarOps, warns)

/-- Fast array-backed runtime audit of a single AMDGPU kernel (exact parity with `stepAmdInstr`
    and `fastMaskedAmdLdsStats`), with wave-specialization live-wavefront probing (`waveIdx = 0..7`),
    static LDS bounds, cross-`s_barrier` read-before-write, direct-to-LDS DMA, CDNA4 transpose,
    multi-IV & ring-buffer periodicity, DWARF `.loc` mapping, hot-loop impact ranking, and
    string-free `AmdCertInstr` AST capture. -/
def auditAmdKernelLines (name : String) (arch : AmdGpuArch) (metaInfo : AmdKernelMeta)
    (lines : Array String) (fileTable : Std.HashMap Nat String := {})
    (constArgs : List (String × Nat) := [])
    (alignedArgs : List (String × Nat) := [])
    (checkOverflow : Bool := true)
    (checkLint : Bool := false) : AmdKernelResult := Id.run do
  let instrs := lines.map parseAmdLine
  let loopInfo := computeLoopAnalysis instrs lines
  let (gDevecB, gDevecHotB, gDevecWarns) := detectAmdGlobalDevecBursts instrs loopInfo.depths
  let (numSlow, accFp64, intDiv, fp16Devec, numWarns) :=
    if checkLint then detectAmdNumericGuardrails name lines loopInfo.depths
    else (0, 0, 0, 0, #[])
  let ovRes : OvAuditResult :=
    if checkOverflow then auditAmdAddressOverflowFull lines fileTable constArgs else {}
  let ovFindings := ovRes.findings
  let ovBounds := ovRes.verifiedBounds
  let ovAddrIr := ovRes.verifiedAddrIr
  let mut ovErrors : Array String := #[]
  let mut ovWarns : Array String := #[]
  for ov in ovFindings do
    let loc := match ov.sourceFile, ov.sourceLine with
      | some sf, some sl => s!" ({sf}:{sl})"
      | _, _ => ""
    let msg := s!"{ov.kind.tag} pc={ov.pc}{loc}: {ov.detail}"
    if ov.proved then ovErrors := ovErrors.push msg
    else ovWarns := ovWarns.push msg
  let staticInfo := precomputeAmdKernelStaticInfo metaInfo lines fileTable
  let (res0Raw, sawWaveSkip) := auditAmdKernelLinesWave name arch metaInfo lines instrs loopInfo staticInfo constArgs alignedArgs 0
  let maxWaves : Nat :=
    match metaInfo.maxFlatWorkgroupSize with
    | some wg =>
        let wf := max 1 metaInfo.wavefrontSize
        min 8 (max 1 ((wg + wf - 1) / wf))
    | none => 8
  let mut cachedW1? : Option AmdKernelResult := none
  let mut loopWarFindings : Array LoopWarFinding := #[]
  if maxWaves > 1 && hasAmdLoopWarCandidate metaInfo lines instrs loopInfo then
    let tidY := amdUsesTidY lines instrs
    let (resW1, _) := auditAmdKernelLinesWave name arch metaInfo lines instrs loopInfo staticInfo constArgs alignedArgs 1 tidY
    if !tidY then cachedW1? := some resW1
    loopWarFindings := auditAmdLoopWarRaces metaInfo lines instrs loopInfo res0Raw.sites resW1.sites
  let mut lwErrors : Array String := #[]
  for lw in loopWarFindings do
    lwErrors := lwErrors.push
      s!"LOOP-WAR-RACE ({lw.readLoc} `{lw.readOp}` vs {lw.writeLoc} `{lw.writeOp}`, loop hdr pc={lw.hdrPc}, `{lw.baseSym}` bytes [{lw.overlapLo}, {lw.overlapHi})): cross-wavefront LDS write-after-read race across loop back-edge; add `__syncthreads()` (`s_barrier`) before loop end"
  let res0 := { res0Raw with
    globalDevecBursts := gDevecB,
    globalDevecHotBursts := gDevecHotB,
    hotNumericSlowpaths := numSlow,
    hotAccidentalFp64 := accFp64,
    hotIntDivOps := intDiv,
    hotFp16ScalarOps := fp16Devec,
    overflowFindings := ovFindings,
    verifiedAddressBounds := ovBounds,
    verifiedAddrIr := ovAddrIr,
    addrIrCertStatus := ovRes.addrIrCertStatus,
    loopWarFindings := loopWarFindings,
    errors := res0Raw.errors ++ ovErrors ++ lwErrors,
    warnings := res0Raw.warnings ++ gDevecWarns ++ numWarns ++ ovWarns
  }
  let mut deadCount := 0
  for s in res0.sites do
    if s.activeLanes == 0 then deadCount := deadCount + 1
  let hasDeadSite := deadCount > 0
  -- Count static LDS sites in `instrs`: if every LDS site is already sliced and live on wave 0,
  -- wave-specialization probing cannot discover any new site or revive any dead site.
  let mut staticLdsSites := 0
  for ins in instrs do
    match ins with
    | .dsMem _ _ _ _ offs _ =>
        staticLdsSites := staticLdsSites + (if offs.length == 2 then 1 else max 1 offs.length)
    | .bufferLoadLds =>
        staticLdsSites := staticLdsSites + 1
    | _ => pure ()
  if maxWaves ≤ 1 || (!sawWaveSkip && !hasDeadSite) || (!hasDeadSite && res0.ldsSitesTotal ≥ staticLdsSites) then
    return res0
  -- Wave-specialization probing: re-simulate consumer wavefronts `waveIdx = 1..(maxWaves-1)` so blocks
  -- guarded by `v0 >= 64` / `wave_id >= 1` (`s_and_saveexec_b64` + `s_cbranch_execz` or
  -- `s_cmp_ge_u32` + `s_cbranch_scc0`) are verified on their live wavefronts instead of dead wave 0.
  let mut siteMap : Std.HashMap (Nat × Nat) AmdSiteResult := {}
  let mut siteKeys : Array (Nat × Nat) := #[]
  for s in res0.sites do
    let key := (s.pc, s.offset)
    if !siteMap.contains key then siteKeys := siteKeys.push key
    siteMap := siteMap.insert key s
  let mut extraErrors : Array String := #[]
  let mut extraTotal : Nat := 0
  let mut extraSliced : Nat := 0
  let mut extraDirectTotal : Nat := 0
  let mut extraDirectSliced : Nat := 0
  for wi in [1:maxWaves] do
    if deadCount == 0 && res0.ldsSitesTotal + extraTotal ≥ staticLdsSites then break
    let rw : AmdKernelResult :=
      if wi == 1 then
        match cachedW1? with
        | some r1 => r1
        | none => (auditAmdKernelLinesWave name arch metaInfo lines instrs loopInfo staticInfo constArgs alignedArgs wi).1
      else
        (auditAmdKernelLinesWave name arch metaInfo lines instrs loopInfo staticInfo constArgs alignedArgs wi).1
    for s in rw.sites do
      if s.activeLanes == 0 then continue
      let key := (s.pc, s.offset)
      match siteMap[key]? with
      | none =>
          siteKeys := siteKeys.push key
          siteMap := siteMap.insert key s
          extraTotal := extraTotal + 1
          extraSliced := extraSliced + 1
          if s.isDirectLds then
            extraDirectTotal := extraDirectTotal + 1
            extraDirectSliced := extraDirectSliced + 1
          if !s.bankConflictFree then
            let kindLbl := match s.kind with | .store => "store" | .load => "load" | .atomic => "atomic"
            extraErrors := extraErrors.push s!"LDS {s.maxWay}-way {kindLbl} bank conflict on {amdArchStr arch} at pc={s.pc} `{s.opcode}` ({amdWidthStr s.width}, wave={wi})"
          if !s.aligned then
            extraErrors := extraErrors.push s!"Misaligned LDS `{s.opcode}` at pc={s.pc} (offset={s.offset}, wave={wi})"
      | some prev =>
          if prev.activeLanes == 0 then
            deadCount := deadCount - 1
            siteMap := siteMap.insert key s
            if !s.bankConflictFree then
              let kindLbl := match s.kind with | .store => "store" | .load => "load" | .atomic => "atomic"
              extraErrors := extraErrors.push s!"LDS {s.maxWay}-way {kindLbl} bank conflict on {amdArchStr arch} at pc={s.pc} `{s.opcode}` ({amdWidthStr s.width}, wave={wi})"
            if !s.aligned then
              extraErrors := extraErrors.push s!"Misaligned LDS `{s.opcode}` at pc={s.pc} (offset={s.offset}, wave={wi})"
  let mergedSites : Array AmdSiteResult :=
    (siteKeys.filterMap (fun k => siteMap[k]?)).qsort (fun a b => a.pc < b.pc || (a.pc == b.pc && a.offset < b.offset))
  let mut bcf := 0
  let mut conf := 0
  let mut hotConf := 0
  let mut mis := 0
  let mut masked := 0
  for s in mergedSites do
    if s.activeLanes < 64 then masked := masked + 1
    if !s.aligned then mis := mis + 1
    if s.bankConflictFree then bcf := bcf + 1
    else
      conf := conf + 1
      if s.inLoop then hotConf := hotConf + 1
  return { res0 with
    ldsSitesTotal := res0.ldsSitesTotal + extraTotal,
    ldsSitesSliced := res0.ldsSitesSliced + extraSliced,
    ldsSitesBcf := bcf,
    ldsSitesConf := conf,
    ldsSitesHotConf := hotConf,
    ldsSitesMisaligned := mis,
    maskedSites := masked,
    sites := mergedSites,
    errors := res0.errors ++ extraErrors,
    directLdsSitesTotal := res0.directLdsSitesTotal + extraDirectTotal,
    directLdsSitesSliced := res0.directLdsSitesSliced + extraDirectSliced
  }

/-- Detect CDNA3 (`gfx942`) vs CDNA4 (`gfx950`) from `.amdgcn_target` or ISA text. -/
def detectAmdArch (text : String) : AmdGpuArch :=
  if fastHasSub text "gfx950" || fastHasSub text "GFX950" ||
     fastHasSub text "cdna4"  || fastHasSub text "CDNA4"  ||
     fastHasSub text "mi350"  || fastHasSub text "MI350"  ||
     fastHasSub text "mi355"  || fastHasSub text "MI355" then
    .cdna4
  else
    .cdna3

def leadingSpaces (s : String) : Nat := Id.run do
  let n := s.utf8ByteSize
  let mut i := 0
  while i < n && fastByteAt s i == ' '.toUInt8 do
    i := i + 1
  return i

def unquoteYaml (s : String) : String :=
  let t := trimStr s
  let t := if t.startsWith "'" || t.startsWith "\"" then (t.drop 1).toString else t
  let t := if t.endsWith "'" || t.endsWith "\"" then (t.dropEnd 1).toString else t
  trimStr t

def parseAmdYamlMeta (lines : Array String) : Std.HashMap String AmdKernelMeta := Id.run do
  let mut metaMap : Std.HashMap String AmdKernelMeta := {}
  let mut curKey : Option String := none
  let mut curMeta : AmdKernelMeta := {}
  let mut inMeta := false
  let flush (m : Std.HashMap String AmdKernelMeta) (k? : Option String) (v : AmdKernelMeta) :=
    match k? with
    | some k => if k.startsWith "__pending" then m else m.insert k v
    | none => m
  for raw in lines do
    if !inMeta then
      if !(fastHasSub raw ".amdgpu_metadata" || fastHasSub raw "amdhsa.kernels:") then
        continue
    let stripped := trimStr raw
    if hasSubstr stripped ".amdgpu_metadata" || hasSubstr stripped "amdhsa.kernels:" then
      inMeta := true
      continue
    if hasSubstr stripped ".end_amdgpu_metadata" || stripped.startsWith "amdhsa.target:" || stripped.startsWith "amdhsa.version:" then
      metaMap := flush metaMap curKey curMeta
      inMeta := false
      curKey := none
      curMeta := {}
      continue
    if !inMeta || stripped.isEmpty then continue
    if leadingSpaces raw ≥ 6 then continue
    let mut ln := stripped
    if ln.startsWith "- " then
      metaMap := flush metaMap curKey curMeta
      curKey := some "__pending"
      curMeta := {}
      ln := trimStr (ln.drop 2).toString
    if curKey.isNone then continue
    if ln.startsWith ".name:" then
      let nm := unquoteYaml (stripInlineComment (ln.drop 6).toString)
      if !nm.isEmpty then curKey := some nm
    else if ln.startsWith ".group_segment_fixed_size:" then
      let (vTok, _) := splitFirstWs (stripInlineComment (ln.drop 26).toString)
      if let some n := parseNatHexOrDec? vTok then curMeta := { curMeta with lds := n }
    else if ln.startsWith ".private_segment_fixed_size:" then
      let (vTok, _) := splitFirstWs (stripInlineComment (ln.drop 28).toString)
      if let some n := parseNatHexOrDec? vTok then curMeta := { curMeta with scratch := n }
    else if ln.startsWith ".vgpr_count:" then
      let (vTok, _) := splitFirstWs (stripInlineComment (ln.drop 12).toString)
      if let some n := parseNatHexOrDec? vTok then curMeta := { curMeta with vgpr := n }
    else if ln.startsWith ".sgpr_count:" then
      let (vTok, _) := splitFirstWs (stripInlineComment (ln.drop 12).toString)
      if let some n := parseNatHexOrDec? vTok then curMeta := { curMeta with sgpr := n }
    else if ln.startsWith ".vgpr_spill_count:" then
      let (vTok, _) := splitFirstWs (stripInlineComment (ln.drop 18).toString)
      if let some n := parseNatHexOrDec? vTok then curMeta := { curMeta with vgprSpills := n }
    else if ln.startsWith ".sgpr_spill_count:" then
      let (vTok, _) := splitFirstWs (stripInlineComment (ln.drop 18).toString)
      if let some n := parseNatHexOrDec? vTok then curMeta := { curMeta with sgprSpills := n }
    else if ln.startsWith ".max_flat_workgroup_size:" then
      let (vTok, _) := splitFirstWs (stripInlineComment (ln.drop 25).toString)
      if let some n := parseNatHexOrDec? vTok then curMeta := { curMeta with maxFlatWorkgroupSize := some n }
    else if ln.startsWith ".wavefront_size:" then
      let (vTok, _) := splitFirstWs (stripInlineComment (ln.drop 16).toString)
      if let some n := parseNatHexOrDec? vTok then curMeta := { curMeta with wavefrontSize := n }
  metaMap := flush metaMap curKey curMeta
  return metaMap

def isHexStr (s : String) : Bool :=
  !s.isEmpty && s.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F'))

def parseObjdumpHeader? (s : String) : Option String :=
  if !fastHasSub s ">:" then none
  else
  let t := trimStr s
  if !(t.endsWith ">:") then none
  else
    let (addr, rest) := splitFirstWs t
    if isHexStr addr && rest.startsWith "<" && rest.endsWith ">:" then
      some ((rest.drop 1).dropEnd 2).toString
    else none

def isInternalLabel (nm : String) : Bool :=
  nm.startsWith "label_" || nm.startsWith "LBB" || nm.startsWith ".L" || nm.startsWith "BB"

def looksLikeAmdInstr (raw : String) : Bool :=
  let c := stripCommentsAndObjdump raw
  c.startsWith "s_" || c.startsWith "v_" || c.startsWith "ds_" ||
  c.startsWith "global_" || c.startsWith "flat_" || c.startsWith "buffer_" ||
  c.startsWith "scratch_"

def splitAmdModuleLines (lineArr : Array String) : Array (String × AmdKernelMeta × Array String) := Id.run do
  let yamlMeta := parseAmdYamlMeta lineArr

  -- Check for `llvm-objdump -d` headers (`0000000000001200 <kernel_name>:`)
  let mut rawHdrs : Array (Nat × String) := #[]
  for i in [0:lineArr.size] do
    if let some nm := parseObjdumpHeader? lineArr[i]! then
      rawHdrs := rawHdrs.push (i, nm)
  if !rawHdrs.isEmpty then
    let mut objHdrs :=
      if !yamlMeta.isEmpty then rawHdrs.filter (fun p => yamlMeta.contains p.2)
      else #[]
    if objHdrs.isEmpty then
      objHdrs := rawHdrs.filter (fun p => !isInternalLabel p.2)
    let mut kernels : Array (String × AmdKernelMeta × Array String) := #[]
    for idx in [0:objHdrs.size] do
      let (start, kname) := objHdrs[idx]!
      let stop := if idx + 1 < objHdrs.size then objHdrs[idx + 1]!.1 else lineArr.size
      let mut body : Array String := #[]
      let mut hasInstr := false
      for j in [start + 1 : stop] do
        let ln := lineArr[j]!
        if looksLikeAmdInstr ln then hasInstr := true
        body := body.push ln
      if hasInstr then
        let m := yamlMeta.getD kname {}
        kernels := kernels.push (kname, m, body)
    if !kernels.isEmpty then
      return kernels

  -- Pass 1: collect `.amdhsa_kernel` / `.type X,@function` metadata
  let mut knownFuncs : Std.HashSet String := {}
  for (k, _) in yamlMeta.toList do
    knownFuncs := knownFuncs.insert k
  let mut amdhsaMeta : Std.HashMap String AmdKernelMeta := {}
  let mut curKd : Option String := none
  let mut curKdMeta : AmdKernelMeta := {}
  for raw in lineArr do
    if firstNonWsByte raw != 46 then continue
    let ln := stripInlineComment raw
    if ln.startsWith ".amdhsa_kernel" then
      if let some prev := curKd then amdhsaMeta := amdhsaMeta.insert prev curKdMeta
      let (_, rest) := splitFirstWs ln
      let (kn, _) := splitFirstWs rest
      if !kn.isEmpty then
        curKd := some kn
        curKdMeta := yamlMeta.getD kn {}
        knownFuncs := knownFuncs.insert kn
    else if ln.startsWith ".end_amdhsa_kernel" then
      if let some prev := curKd then amdhsaMeta := amdhsaMeta.insert prev curKdMeta
      curKd := none
      curKdMeta := {}
    else if curKd.isSome then
      if ln.startsWith ".amdhsa_group_segment_fixed_size" then
        let (_, rest) := splitFirstWs ln
        let (vTok, _) := splitFirstWs rest
        if let some n := parseNatHexOrDec? vTok then curKdMeta := { curKdMeta with lds := n }
      else if ln.startsWith ".amdhsa_private_segment_fixed_size" then
        let (_, rest) := splitFirstWs ln
        let (vTok, _) := splitFirstWs rest
        if let some n := parseNatHexOrDec? vTok then curKdMeta := { curKdMeta with scratch := n }
      else if ln.startsWith ".amdhsa_next_free_vgpr" then
        let (_, rest) := splitFirstWs ln
        let (vTok, _) := splitFirstWs rest
        if let some n := parseNatHexOrDec? vTok then curKdMeta := { curKdMeta with vgpr := n }
      else if ln.startsWith ".amdhsa_next_free_sgpr" then
        let (_, rest) := splitFirstWs ln
        let (vTok, _) := splitFirstWs rest
        if let some n := parseNatHexOrDec? vTok then curKdMeta := { curKdMeta with sgpr := n }
    else if ln.startsWith ".type" && hasSubstr ln "@function" then
      let (_, rest) := splitFirstWs ln
      match rest.splitOn "," with
      | kn :: _ =>
          let k := trimStr kn
          if !k.isEmpty then knownFuncs := knownFuncs.insert k
      | _ => pure ()
  if let some prev := curKd then amdhsaMeta := amdhsaMeta.insert prev curKdMeta

  let getMeta (nm : String) : AmdKernelMeta :=
    match amdhsaMeta[nm]? with
    | some m => m
    | none => yamlMeta.getD nm {}

  -- Pass 2: split kernel bodies
  let mut out : Array (String × AmdKernelMeta × Array String) := #[]
  let mut curName : Option String := none
  let mut curBody : Array String := #[]
  for raw in lineArr do
    let b0 := firstNonWsByte raw
    if b0 == 0 then
      if curName.isSome then curBody := curBody.push raw
      continue
    if b0 != 46 && fastHasSub raw ":" then
      let noCmt := stripCommentsAndObjdump (trimStr raw)
      if noCmt.endsWith ":" && !noCmt.startsWith ".L" && !(noCmt.contains ' ') then
        let lbl := trimStr (noCmt.dropEnd 1).toString
        if knownFuncs.contains lbl || (knownFuncs.isEmpty && !lbl.startsWith ".") then
          if let some nm := curName then
            out := out.push (nm, getMeta nm, curBody)
          curName := some lbl
          curBody := #[]
          continue
    if let some nm := curName then
      if b0 == 46 then
        let s := trimStr raw
        if s.startsWith ".Lfunc_end" || s.startsWith ".amdhsa_kernel" || s.startsWith ".amdgpu_metadata" || s.startsWith ".section" then
          out := out.push (nm, getMeta nm, curBody)
          curName := none
          curBody := #[]
          continue
      curBody := curBody.push raw
  if let some nm := curName then
    out := out.push (nm, getMeta nm, curBody)
  return out

/-- Split AMDGPU `.s` assembly OR `llvm-objdump -d` disassembly into `(name, meta, bodyLines)`. -/
def splitAmdModule (text : String) : Array (String × AmdKernelMeta × Array String) :=
  splitAmdModuleLines (fastSplitLines text)

/-- Audit an entire AMDGPU `.s` or `llvm-objdump` text natively in Lean 4 (parallelized across
    kernels, with optional pre-audit vendor-kernel filtering). -/
def auditAmdAsmTextFiltered (text : String) (archOpt : Option AmdGpuArch := none)
    (constArgs : List (String × Nat) := [])
    (alignedArgs : List (String × Nat) := [])
    (firstPartyOnly : Bool := false)
    (checkOverflow : Bool := true)
    (maxWorkers : Nat := 8)
    (checkLint : Bool := false) : Array AmdKernelResult × Nat :=
  let arch := archOpt.getD (detectAmdArch text)
  let lineArr := fastSplitLines text
  let fileTable := parseDwarfFileTable lineArr
  let parsed := splitAmdModuleLines lineArr
  let selected :=
    if firstPartyOnly then parsed.filter (fun (nm, _, _) => !isVendorMangledKernel nm)
    else parsed
  let omitted := parsed.size - selected.size
  let res := parallelMapBalanced selected (fun (_, _, body) => body.size + 1) (fun (nm, m, body) =>
    auditAmdKernelLines nm arch m body fileTable constArgs alignedArgs checkOverflow checkLint) maxWorkers
  (res, omitted)

/-- Audit an entire AMDGPU `.s` or `llvm-objdump` text natively in Lean 4 (zero Python). -/
def auditAmdAsmText (text : String) (archOpt : Option AmdGpuArch := none)
    (constArgs : List (String × Nat) := [])
    (alignedArgs : List (String × Nat) := [])
    (checkOverflow : Bool := true) : Array AmdKernelResult :=
  (auditAmdAsmTextFiltered text archOpt constArgs alignedArgs false checkOverflow).1


end TileCert.Isa
