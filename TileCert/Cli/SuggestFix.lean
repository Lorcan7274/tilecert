/-
  TileCert/Cli/SuggestFix.lean
  ============================
  Verified bank-conflict fix synthesis (swizzle, GF(2) XOR, and row-stride
  padding) plus Lean certificate theorem appending for PTX, SASS, and AMDGPU
  CLI audit subcommands.
-/

import TileCert.Hardware.OptimizerModel
import TileCert.Isa.PtxIsa
import TileCert.Isa.AmdIsa
import TileCert.Isa.SassIsa

namespace TileCert.Cli

open TileCert TileCert.Hardware TileCert.Isa

def accessWidthName : AccessWidth → String
  | .b8          => "b8"
  | .b16         => "b16"
  | .b32         => "b32"
  | .b64         => "b64"
  | .b128        => "b128"
  | .b256        => "b256"
  | .ldmatrix_x1 => "ldmatrix_x1"
  | .ldmatrix_x2 => "ldmatrix_x2"
  | .ldmatrix_x4 => "ldmatrix_x4"

def formatGf2XorExpr (g : AmdGf2Xor) : String :=
  let term1 := if g.mask1 == 0 then "" else s!"(row & {g.mask1})"
  let term2 := if g.mask2 == 0 then "" else
    if g.shift2 == 0 then s!"(row & {g.mask2})" else s!"((row >> {g.shift2}) & {g.mask2})"
  let core :=
    if term1.isEmpty then term2
    else if term2.isEmpty then term1
    else s!"({term1} ^ {term2})"
  let shifted := if g.outShift == 0 then core else s!"({core} << {g.outShift})"
  s!"off ^ ((({shifted}) & {g.colMask}) << {g.vecShift})  /* row = off >> {g.rowShift} */"

def detectAffineStride? {n : Nat} (hn : 2 ≤ n := by decide) (addrs : Fin n → Nat) : Option (Nat × Nat) := Id.run do
  let a0 := addrs ⟨0, by omega⟩
  let a1 := addrs ⟨1, by omega⟩
  if a1 ≤ a0 then return none
  let stride := a1 - a0
  for i in [2:n] do
    if h : i < n then
      if addrs ⟨i, h⟩ != a0 + i * stride then return none
  return some (a0, stride)

def suggestAmdPadStride? (arch : AmdGpuArch) (w : AmdLdsWidth) (addrs : Fin 64 → Nat)
    (kind : AccessKind := .load) : Option (Nat × Nat × Nat) := Id.run do
  if let some (a0, stride) := detectAffineStride? (by decide) addrs then
    for pad in [4, 8, 16] do
      let newAddr : Fin 64 → Nat := fun l => a0 + l.val * (stride + pad)
      if (fastMaskedAmdLdsStats arch kind w fullWaveMask64 newAddr).1 then
        return some (a0, stride, pad)
  return none

def suggestAmdFixStr (arch : AmdGpuArch) (w : AmdLdsWidth) (sampleAddrs : Array Nat) (bufBytes : Nat)
    (kind : AccessKind := .load) : Option String :=
  if sampleAddrs.size < 64 then none
  else
    let addrs : Fin 64 → Nat := fun l => sampleAddrs[l.val]?.getD 0
    let target : AmdOptTarget := match arch with | .cdna3 => .cdna3 | .cdna4 => .cdna4
    match optimizeAmdWave target w addrs bufBytes 0 kind with
    | some res =>
        match res.rewrite with
        | .identity => none
        | .swizzle sw => some s!"Swizzle<{sw.B},{sw.M},{sw.S}> (stalls CDNA3:{res.beforeStallsCdna3}->{res.afterStallsCdna3}, CDNA4:{res.beforeStallsCdna4}->{res.afterStallsCdna4})"
        | .gf2Xor g => some s!"GF2_XOR {formatGf2XorExpr g} (stalls CDNA3:{res.beforeStallsCdna3}->{res.afterStallsCdna3}, CDNA4:{res.beforeStallsCdna4}->{res.afterStallsCdna4})"
        | .rotating p v => some s!"ROTATING(period={p}, vecBytes={v})"
        | .pad p => some s!"PAD_BYTES(+{p}B)"
    | none =>
        match suggestAmdPadStride? arch w addrs kind with
        | some (_, stride, pad) => some s!"PAD_ROW_STRIDE(+{pad}B: stride {stride}B->{stride + pad}B, stalls->0)"
        | none => none

inductive SuggestedPtxFix where
  | swizzle (sw : Swizzle) (origMaxWay newMaxWay origExcess newExcess : Nat)
  | padRowStride (base stride pad origMaxWay : Nat)

def suggestPtxFix? (archStr : String) (w : AccessWidth) (sampleAddrs : Array Nat) : Option SuggestedPtxFix := Id.run do
  if sampleAddrs.size < 32 then return none
  let addrs : Fin 32 → Nat := fun l => sampleAddrs[l.val]?.getD 0
  let arch : GpuArch :=
    if archStr.startsWith "sm_10" || archStr.startsWith "sm_11" || archStr.startsWith "sm_12" then .sm100
    else if archStr.startsWith "sm_9" then .sm90
    else .sm80
  let rep := optimizeWarpSwizzle arch w addrs none
  if rep.verifiedBcf then
    match rep.strategy with
    | .swizzle sw _ => return some (.swizzle sw rep.origMaxWay rep.newMaxWay rep.origExcess rep.newExcess)
    | _ => pure ()
  if let some (a0, stride) := detectAffineStride? (by decide) addrs then
    let origMw := warpMaxWay w addrs
    let minAlign := max 4 w.bytesPerAccess
    for pad in [4, 8, 16] do
      if pad % minAlign == 0 then
        let newAddr : Fin 32 → Nat := fun l => a0 + l.val * (stride + pad)
        if checkBankConflictFree w newAddr then
          return some (.padRowStride a0 stride pad origMw)
  return none

def formatSuggestedPtxFix : SuggestedPtxFix → String
  | .swizzle sw om nm oe ne =>
      s!"Swizzle<{sw.B},{sw.M},{sw.S}> (maxWay {om}->{nm}, excess {oe}->{ne})"
  | .padRowStride _ stride pad om =>
      s!"PAD_ROW_STRIDE(+{pad}B: stride {stride}B->{stride + pad}B, maxWay {om}->1)"

def suggestPtxFixStr (archStr : String) (w : AccessWidth) (sampleAddrs : Array Nat) : Option String :=
  (suggestPtxFix? archStr w sampleAddrs).map formatSuggestedPtxFix

def injectJsonFixes (baseJson : String) (fixes : List (String × Nat × String × String)) : String :=
  let fixObjs := fixes.map fun (kn, pc, op, fx) =>
    s!"\{\"kernel\":\"{jsonEscape kn}\",\"pc\":{pc},\"opcode\":\"{jsonEscape op}\",\"fix\":\"{jsonEscape fx}\"}"
  let arr := "[" ++ String.intercalate "," fixObjs ++ "]"
  if baseJson.endsWith "}" then
    (baseJson.dropEnd 1).toString ++ s!",\"suggested_fixes\":{arr}}"
  else baseJson

def appendNvidiaSuggestedFixCerts (certTxt : String) (endMarker label : String)
    (items : Array (Nat × String × String × Nat × String × AccessWidth × Array Nat)) : String := Id.run do
  let mut thms : Array String := #[]
  for (kIdx, kName, arch, pc, opcode, effW, sampleAddrs) in items do
    if let some fx := suggestPtxFix? arch effW sampleAddrs then
      let wStr := accessWidthName effW
      let kDoc := sanitizeCommentStr kName
      let opDoc := sanitizeCommentStr opcode
      match fx with
      | .swizzle sw _ _ _ _ =>
          let addrList := (List.finRange 32).map (fun l => toString (sampleAddrs[l.val]?.getD 0))
          let arrStr := "#[" ++ String.intercalate ", " addrList ++ "]"
          let nm := s!"k{kIdx}_pc{pc}_suggested_swizzle"
          let kLog : Nat := min sw.M (match effW with
            | .b8 => 0 | .b16 => 1 | .b32 => 2 | .b64 => 3 | .b256 => 5 | _ => 4)
          thms := thms.push s!"/-- Verified suggested {label}fix for `{kDoc}` pc={pc} (`{opDoc}`): `Swizzle<{sw.B},{sw.M},{sw.S}>`. -/"
          thms := thms.push s!"theorem {nm}_valid : (⟨{sw.B}, {sw.M}, {sw.S}⟩ : TileCert.Swizzle).Valid := by decide"
          thms := thms.push s!"theorem {nm}_bcf :"
          thms := thms.push s!"    BankConflictFree .{wStr} (fun l : Fin 32 => (⟨{sw.B}, {sw.M}, {sw.S}⟩ : TileCert.Swizzle).applyNat ({arrStr}[l.val]!)) := by"
          thms := thms.push "  decide"
          thms := thms.push s!"/-- Certified rewrite soundness (BCF + coordinated RAW semantics + 2^{kLog}-byte alignment + window-aligned footprint). -/"
          let swLit := s!"(⟨{sw.B}, {sw.M}, {sw.S}⟩ : TileCert.Swizzle)"
          let addrFn := s!"(fun l : Fin 32 => BitVec.ofNat 32 ({arrStr}[l.val]!))"
          thms := thms.push ("theorem " ++ nm ++ "_rewrite_sound {Val : Type} :")
          thms := thms.push s!"    BankConflictFree .{wStr} (fun l : Fin 32 => ({swLit}.apply ({addrFn} l)).toNat) ∧"
          thms := thms.push s!"    (∀ (writes : List (BitVec 32 × Val)) (mem mem' : TileCert.Hardware.SmemState (BitVec 32) Val),"
          thms := thms.push s!"      (∀ a, mem' ({swLit}.apply a) = mem a) →"
          thms := thms.push s!"      ∀ b, TileCert.Hardware.writeBatch mem' (TileCert.Hardware.mapWrites {swLit}.apply writes) ({swLit}.apply b) = TileCert.Hardware.writeBatch mem writes b) ∧"
          thms := thms.push s!"    (∀ l : Fin 32, 2 ^ {kLog} ∣ ({swLit}.apply ({addrFn} l)).toNat ↔ 2 ^ {kLog} ∣ ({addrFn} l).toNat) ∧"
          thms := thms.push s!"    (∀ (m : Nat) (l : Fin 32), ({addrFn} l).toNat < m * 2 ^ {swLit}.windowBits →"
          thms := thms.push s!"      ({swLit}.apply ({addrFn} l)).toNat < m * 2 ^ {swLit}.windowBits) :="
          thms := thms.push s!"  TileCert.Hardware.certified_swizzle_rewrite_sound (w := 32) (k := {kLog}) (Val := Val)"
          thms := thms.push s!"    ⟨{sw.B}, {sw.M}, {sw.S}⟩ (by decide) (by decide) .{wStr}"
          thms := thms.push s!"    {addrFn} (by decide)"
          thms := thms.push ""
      | .padRowStride base stride pad _ =>
          let nm := s!"k{kIdx}_pc{pc}_suggested_pad"
          thms := thms.push s!"/-- Verified suggested {label}row-stride padding fix for `{kDoc}` pc={pc} (`{opDoc}`): +{pad}B. -/"
          thms := thms.push s!"theorem {nm}_bcf :"
          thms := thms.push s!"    BankConflictFree .{wStr} (fun l : Fin 32 => {base} + l.val * {stride + pad}) := by"
          thms := thms.push "  decide"
          thms := thms.push ""
  if thms.isEmpty then return certTxt
  let withImport := certTxt.replace "import TileCert.Hardware.BankModel\n" "import TileCert.Hardware.BankModel\nimport TileCert.Hardware.OptimizerModel\nimport TileCert.Hardware.RewritePreservation\n"
  let body := String.intercalate "\n" thms.toList
  withImport.replace endMarker (body ++ endMarker)

def appendPtxSuggestedFixCerts (certTxt : String) (kernels : Array PtxKernelResult) (hotOnly : Bool) : String := Id.run do
  let mut items : Array (Nat × String × String × Nat × String × AccessWidth × Array Nat) := #[]
  let mut kIdx := 0
  for k in kernels do
    for s in k.sites do
      if !s.bankConflictFree && s.kind != .atomic && s.impactTier != "likely-ptxas-fused" && (!hotOnly || s.inLoop) then
        items := items.push (kIdx, k.name, k.arch, s.pc, s.opcode, s.effectiveWidth, s.sampleAddrs)
    kIdx := kIdx + 1
  appendNvidiaSuggestedFixCerts certTxt "end TileCert.Cert.Ptx" "" items

def appendSassSuggestedFixCerts (certTxt : String) (kernels : Array SassKernelResult) : String := Id.run do
  let mut items : Array (Nat × String × String × Nat × String × AccessWidth × Array Nat) := #[]
  let mut kIdx := 0
  for k in kernels do
    for s in k.sites do
      if s.resolved && !s.bankConflictFree && s.kind != .atomic && s.sampleAddrs.size == 32 then
        items := items.push (kIdx, k.name, k.arch, s.pc, s.opcode, s.accessWidth, s.sampleAddrs)
    kIdx := kIdx + 1
  appendNvidiaSuggestedFixCerts certTxt "end TileCert.Cert.Sass" "SASS " items

def appendAmdSuggestedFixCerts (certTxt : String) (kernels : Array AmdKernelResult) (hotOnly : Bool) : String := Id.run do
  let mut thms : Array String := #[]
  let mut kIdx := 0
  for k in kernels do
    let archStr := match k.arch with | .cdna3 => ".cdna3" | .cdna4 => ".cdna4"
    let target : AmdOptTarget := match k.arch with | .cdna3 => .cdna3 | .cdna4 => .cdna4
    for s in k.sites do
      if !s.bankConflictFree && s.kind != .atomic && (!hotOnly || s.inLoop) && s.sampleAddrs.size ≥ 64 then
        let kDoc := sanitizeCommentStr k.name
        let kindCtor := match s.kind with | .store => ".store" | .atomic => ".atomic" | .load => ".load"
        let addrs : Fin 64 → Nat := fun l => s.sampleAddrs[l.val]?.getD 0
        if let some res := optimizeAmdWave target s.width addrs k.staticLdsBytes 0 s.kind then
          let wStr := match s.width with
            | .b8 => ".b8" | .b16 => ".b16" | .b32 => ".b32"
            | .b64 => ".b64" | .b96 => ".b96" | .b128 => ".b128"
          let addrList := (List.finRange 64).map (fun l => toString (addrs l))
          let arrStr := "#[" ++ String.intercalate ", " addrList ++ "]"
          let nm := s!"k{kIdx}_pc{s.pc}_suggested_fix"
          match res.rewrite with
          | .swizzle sw =>
              thms := thms.push s!"/-- Verified suggested AMD LDS fix for `{kDoc}` pc={s.pc} (`{s.opcode}`, kind={kindCtor}): `Swizzle<{sw.B},{sw.M},{sw.S}>`. -/"
              thms := thms.push s!"theorem {nm}_valid : (⟨{sw.B}, {sw.M}, {sw.S}⟩ : TileCert.Swizzle).Valid := by decide"
              thms := thms.push s!"theorem {nm}_bcf :"
              thms := thms.push s!"    MaskedAmdLdsConflictFree {archStr} {kindCtor} {wStr} fullWaveMask64 (fun l : Fin 64 => (⟨{sw.B}, {sw.M}, {sw.S}⟩ : TileCert.Swizzle).applyNat ({arrStr}[l.val]!)) :="
              thms := thms.push s!"  (fastMaskedAmdLdsStats_bcf_iff {archStr} {kindCtor} {wStr} fullWaveMask64 _).mp (by decide)"
              thms := thms.push ""
          | .gf2Xor g =>
              let gExpr := s!"(\{ rowShift := {g.rowShift}, vecShift := {g.vecShift}, mask1 := {g.mask1}, shift2 := {g.shift2}, mask2 := {g.mask2}, outShift := {g.outShift} } : AmdGf2Xor)"
              thms := thms.push s!"/-- Verified suggested AMD GF(2) XOR LDS fix for `{kDoc}` pc={s.pc} (`{s.opcode}`, kind={kindCtor}). -/"
              thms := thms.push s!"theorem {nm}_valid : {gExpr}.Valid := by decide"
              thms := thms.push s!"theorem {nm}_bcf :"
              thms := thms.push s!"    MaskedAmdLdsConflictFree {archStr} {kindCtor} {wStr} fullWaveMask64 (fun l : Fin 64 => {gExpr}.apply ({arrStr}[l.val]!)) :="
              thms := thms.push s!"  (fastMaskedAmdLdsStats_bcf_iff {archStr} {kindCtor} {wStr} fullWaveMask64 _).mp (by decide)"
              thms := thms.push ""
          | _ => pure ()
        else if let some (a0, stride, pad) := suggestAmdPadStride? k.arch s.width addrs s.kind then
          let wStr := match s.width with
            | .b8 => ".b8" | .b16 => ".b16" | .b32 => ".b32"
            | .b64 => ".b64" | .b96 => ".b96" | .b128 => ".b128"
          let nm := s!"k{kIdx}_pc{s.pc}_suggested_fix"
          thms := thms.push s!"/-- Verified suggested AMD LDS row-stride padding fix for `{kDoc}` pc={s.pc} (`{s.opcode}`, kind={kindCtor}): +{pad}B. -/"
          thms := thms.push s!"theorem {nm}_bcf :"
          thms := thms.push s!"    MaskedAmdLdsConflictFree {archStr} {kindCtor} {wStr} fullWaveMask64 (fun l : Fin 64 => {a0} + l.val * {stride + pad}) :="
          thms := thms.push s!"  (fastMaskedAmdLdsStats_bcf_iff {archStr} {kindCtor} {wStr} fullWaveMask64 _).mp (by decide)"
          thms := thms.push ""
    kIdx := kIdx + 1
  if thms.isEmpty then return certTxt
  let withImport := certTxt.replace "import TileCert.Hardware.AmdLdsModel\n" "import TileCert.Hardware.AmdLdsModel\nimport TileCert.Hardware.OptimizerModel\n"
  let body := String.intercalate "\n" thms.toList
  withImport.replace "end TileCert.Cert.AmdGpu" (body ++ "end TileCert.Cert.AmdGpu")

end TileCert.Cli
