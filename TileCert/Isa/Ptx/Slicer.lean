/-
  TileCert/Isa/Ptx/Slicer.lean — CFG-aware symbolic address slicer, generic address-space
  resolver, and active-lane predicate mask analyzer.
-/
import TileCert.Isa.Ptx.SymExpr

namespace TileCert.Isa

open TileCert.Hardware

def ptxBinOpOf? (dop : String) : Option PtxBinOp :=
  if dop.startsWith "mul.wide.s16" then some .mulWideS16
  else if dop.startsWith "mul.wide.u16" then some .mulWideU16
  else if dop.startsWith "mul.hi.s" then some .mulHiS
  else if dop.startsWith "mul.hi." then some .mulHiU
  else if dop.startsWith "mul." || dop == "mul" then some .mul
  else if dop.startsWith "shr.s16" then some .ashr16
  else if dop.startsWith "shr.u16" || dop.startsWith "shr.b16" then some .shr16
  else if dop.startsWith "shr.s32" || dop.startsWith "shr.s64" then some .ashr
  else if dop.startsWith "shl.b16" then some .shl16
  else if dop.startsWith "min.s" then some .minS
  else if dop.startsWith "min." || dop == "min" then some .minU
  else if dop.startsWith "max.s" then some .maxS
  else if dop.startsWith "max." || dop == "max" then some .maxU
  else
    let bop := fastBeforeDot dop
    match bop with
    | "add" => some .add | "sub" => some .sub
    | "div" => some .div | "rem" => some .rem | "shl" => some .shl
    | "shr" => some .shr | "and" => some .band | "or" => some .bor
    | "xor" => some .bxor
    | _ => none

def is16BitPtxOp (dop : String) : Bool :=
  dop.endsWith ".s16" || dop.endsWith ".u16" || dop.endsWith ".b16"

def is16BitCvtDst (dop : String) : Bool :=
  match (dop.splitOn ".").reverse with
  | _ :: dtype :: _ => dtype == "s16" || dtype == "u16" || dtype == "b16"
  | _ => false

def is8BitCvtDst (dop : String) : Bool :=
  match (dop.splitOn ".").reverse with
  | _ :: dtype :: _ => dtype == "s8" || dtype == "u8" || dtype == "b8"
  | _ => false

/-- Exact sign/zero-extension operator for integer PTX `cvt.<dtype>.<stype>` instructions
    (e.g. `cvt.s16.s8`, `cvt.s32.s16`, `cvt.u32.u16`, `cvt.u16.u32`). Returns `none` for
    same-width or 32↔64 integer conversions (identity in 32-bit lane arithmetic). -/
def ptxCvtUnOp? (dop : String) : Option PtxUnOp :=
  let parts := dop.splitOn "."
  match parts.reverse with
  | stype :: dtype :: _ =>
      if stype == "s8" then some .sext8
      else if stype == "s16" then some .sext16
      else if stype == "u8" || stype == "b8" then some .zext8
      else if stype == "u16" || stype == "b16" then some .zext16
      else if dtype == "s8" || dtype == "u8" || dtype == "b8" then some .zext8
      else if dtype == "s16" || dtype == "u16" || dtype == "b16" then some .zext16
      else none
  | _ => none

def findStrIdx (xs : Array String) (x : String) : Option Nat := Id.run do
  for i in [0:xs.size] do
    if xs[i]! == x then return some i
  return none

def isFloatCvt (dop : String) : Bool :=
  hasSub dop ".f16" || hasSub dop ".f32" || hasSub dop ".f64" ||
  hasSub dop ".bf16" || hasSub dop ".tf32" || hasSub dop ".e4m3" || hasSub dop ".e5m2"

def parsePtxRegTuple? (tok : String) : Option (Array String) :=
  let s := trimS tok
  if s.startsWith "{" && s.endsWith "}" then
    let inner := ((s.drop 1).dropEnd 1).toString
    let elems := (inner.splitOn ",").toArray.map trimS |>.filter (fun e => !e.isEmpty)
    if elems.isEmpty then none else some elems
  else none

def ptxUnOpOf? (dop : String) : Option PtxUnOp :=
  let bop := fastBeforeDot dop
  match bop with
  | "brev" => some .brev
  | "clz"  => some .clz
  | "popc" => some .popc
  | "not"  => if dop == "not.pred" then none else some .bnot
  | "neg"  => if hasSub dop ".f" || hasSub dop ".bf" then none else some .neg
  | "abs"  => if hasSub dop ".f" || hasSub dop ".bf" then none else some .absS
  | _      => none

def ptxShflModeOf? (dop : String) : Option PtxShflMode :=
  if dop.startsWith "shfl.sync.bfly" || dop.startsWith "shfl.bfly" then some .bfly
  else if dop.startsWith "shfl.sync.up" || dop.startsWith "shfl.up" then some .up
  else if dop.startsWith "shfl.sync.down" || dop.startsWith "shfl.down" then some .down
  else if dop.startsWith "shfl.sync.idx" || dop.startsWith "shfl.idx" then some .idx
  else none

def isDefaultPrmt (dop : String) : Bool :=
  let bop := fastBeforeDot dop
  bop == "prmt" &&
  !(hasSub dop ".f4e" || hasSub dop ".b4e" || hasSub dop ".rc8" ||
    hasSub dop ".ecl" || hasSub dop ".ecr" || hasSub dop ".rc16")

def ptxSpecialAliases (tok : String) : List String :=
  match tok with
  | "%ntid.x"   => ["%ntid.x", "ntid.x", "blockDim.x"]
  | "%ntid.y"   => ["%ntid.y", "ntid.y", "blockDim.y"]
  | "%ntid.z"   => ["%ntid.z", "ntid.z", "blockDim.z"]
  | "%nctaid.x" => ["%nctaid.x", "nctaid.x", "gridDim.x"]
  | "%nctaid.y" => ["%nctaid.y", "nctaid.y", "gridDim.y"]
  | "%nctaid.z" => ["%nctaid.z", "nctaid.z", "gridDim.z"]
  | "%ctaid.x"  => ["%ctaid.x", "ctaid.x", "blockIdx.x"]
  | "%ctaid.y"  => ["%ctaid.y", "ctaid.y", "blockIdx.y"]
  | "%ctaid.z"  => ["%ctaid.z", "ctaid.z", "blockIdx.z"]
  | "%tid.y"    => ["%tid.y", "tid.y", "threadIdx.y"]
  | "%tid.z"    => ["%tid.z", "tid.z", "threadIdx.z"]
  | "%warpid"   => ["%warpid", "warpid"]
  | _           => []

def lookupConstArg? (constArgs : List (String × Nat)) (tok0 : String) : Option Nat :=
  if constArgs.isEmpty then none
  else
    let tok := trimS tok0
    let aliases := ptxSpecialAliases tok
    let stripped := if tok.startsWith "%" then (tok.drop 1).toString else tok
    match constArgs.find? (fun (nm, _) =>
      nm == tok ||
      (tok.startsWith "%" && nm == stripped) ||
      "%" ++ nm == tok ||
      aliases.contains nm) with
    | some (_, v) => some v
    | none => none

def mapSpecialVar? (tok : String) (warpIdx : Nat := 0) : Option SymPtxExpr :=
  match tok with
  | "%tid.x" => some (if warpIdx == 0 then .var "l" else .bin .add (.var "l") (.const (warpIdx * 32)))
  | "%laneid" => some (.var "l")
  | "%warpid" => some (.const warpIdx)
  | "%tid.y" | "%tid.z" => some (.const 0)
  | _ => none

/-- Binary search for the last element in sorted `arr` strictly less than `bound`. -/
def lastLtSorted? (arr : Array Nat) (bound : Nat) : Option Nat := Id.run do
  if arr.isEmpty || arr[0]! ≥ bound then return none
  let mut lo : Nat := 0
  let mut hi : Nat := arr.size
  while lo + 1 < hi do
    let mid := (lo + hi) / 2
    if arr[mid]! < bound then lo := mid else hi := mid
  return some arr[lo]!

def reachingDefs (allDefs : Std.HashMap String (Array Nat)) (cfg : PtxCfg)
    (tok : String) (beforePc : Nat) : Array Nat := Id.run do
  let some candsAll := allDefs[tok]? | return #[]
  let some lastBefore := lastLtSorted? candsAll beforePc | return #[]
  if candsAll.size == 1 then return #[lastBefore]
  let useBb := if beforePc < cfg.pcToBb.size then cfg.pcToBb[beforePc]! else 0
  if lastBefore < cfg.pcToBb.size && cfg.pcToBb[lastBefore]! == useBb then
    return #[lastBefore]
  -- Bounded CFG predecessor BFS using O(log D) per-block PC range lookup
  let mut found : Array Nat := #[]
  let mut visited : Std.HashSet Nat := ({} : Std.HashSet Nat).insert useBb
  let mut stack : Array Nat := if useBb < cfg.blocks.size then cfg.blocks[useBb]!.preds else #[]
  while !stack.isEmpty do
    let pbb := stack[stack.size - 1]!
    stack := stack.pop
    if visited.contains pbb then continue
    visited := visited.insert pbb
    if pbb < cfg.blocks.size then
      let pBb := cfg.blocks[pbb]!
      let hiPc := min beforePc pBb.endPc
      match lastLtSorted? candsAll hiPc with
      | some pcLast =>
          if pcLast ≥ pBb.startPc then
            if !found.contains pcLast then found := found.push pcLast
          else
            for pp in pBb.preds do
              if !visited.contains pp && pp < pbb then stack := stack.push pp
      | none =>
          for pp in pBb.preds do
            if !visited.contains pp && pp < pbb then stack := stack.push pp
  if found.isEmpty then
    return #[lastBefore]
  return found.qsort (· < ·)

def symExprSizeBounded (cap : Nat) : SymPtxExpr → Nat
  | .const _ | .var _ | .k2 | .iv _ | .stage _ | .argAligned _ _ => 1
  | .unOp _ a | .shfl _ a _ _ =>
      if cap ≤ 1 then cap else min cap (1 + symExprSizeBounded (cap - 1) a)
  | .bin _ a b =>
      if cap ≤ 1 then cap
      else
        let sa := symExprSizeBounded (cap - 1) a
        if 1 + sa ≥ cap then cap
        else min cap (1 + sa + symExprSizeBounded (cap - 1 - sa) b)
  | .lop3 a b c _ | .bfe a b c | .prmt a b c =>
      if cap ≤ 1 then cap
      else
        let sa := symExprSizeBounded (cap - 1) a
        if 1 + sa ≥ cap then cap
        else
          let sb := symExprSizeBounded (cap - 1 - sa) b
          if 1 + sa + sb ≥ cap then cap
          else min cap (1 + sa + sb + symExprSizeBounded (cap - 1 - sa - sb) c)
  | .bfi f a p l =>
      if cap ≤ 1 then cap
      else
        let sf := symExprSizeBounded (cap - 1) f
        if 1 + sf ≥ cap then cap
        else
          let sa := symExprSizeBounded (cap - 1 - sf) a
          if 1 + sf + sa ≥ cap then cap
          else
            let sp := symExprSizeBounded (cap - 1 - sf - sa) p
            if 1 + sf + sa + sp ≥ cap then cap
            else min cap (1 + sf + sa + sp + symExprSizeBounded (cap - 1 - sf - sa - sp) l)

def simplifyRingMod (op : PtxBinOp) (l r : SymPtxExpr) : SymPtxExpr :=
  -- Collapse identical-operand DAG diamonds (`add x x -> shl x 1`, `xor x x -> 0`, etc.)
  -- and bound total AST tree size so downstream evaluation stays linear-time on mega-kernels.
  if l == r then
    match op with
    | .add => simplifyBin .shl l (.const 1)
    | .sub | .bxor => .const 0
    | .band | .bor => l
    | _ =>
        if symExprSizeBounded 512 l * 2 ≥ 512 then .var "opaque_dag"
        else simplifyBin op l r
  else
    let sl := symExprSizeBounded 512 l
    let sr := symExprSizeBounded 512 r
    if sl + sr ≥ 512 then .var "opaque_dag"
    else
      match op, l, r with
      | .rem, x, .const m =>
          if (!x.hasL) && (!x.onlyLK) && (!x.usesParam) && (m == 2 || m == 3 || m == 4 || m == 8) then .stage m
          else simplifyBin op l r
      | .band, x, .const m =>
          if (!x.hasL) && (!x.onlyLK) && (!x.usesParam) && (m == 1 || m == 3 || m == 7) then .stage (m + 1)
          else simplifyBin op l r
      | .band, .const m, x =>
          if (!x.hasL) && (!x.onlyLK) && (!x.usesParam) && (m == 1 || m == 3 || m == 7) then .stage (m + 1)
          else simplifyBin op l r
      | _, _, _ => simplifyBin op l r

def combinePaths (op : PtxBinOp) (lhs rhs : Array SymPtxExpr) (maxPaths : Nat) : Array SymPtxExpr := Id.run do
  let mut out : Array SymPtxExpr := #[]
  for l in lhs do
    for r in rhs do
      out := out.push (simplifyRingMod op l r)
      if out.size ≥ maxPaths then return out
  return out

def symHasPhi : SymPtxExpr → Bool
  | .var nm => nm.startsWith "phi_" || nm == "opaque_budget"
  | .const _ | .k2 | .stage _ | .iv _ | .argAligned _ _ => false
  | .bin _ a b => symHasPhi a || symHasPhi b
  | .unOp _ a => symHasPhi a
  | .bfe a p l => symHasPhi a || symHasPhi p || symHasPhi l
  | .bfi f a p l => symHasPhi f || symHasPhi a || symHasPhi p || symHasPhi l
  | .lop3 a b c _ => symHasPhi a || symHasPhi b || symHasPhi c
  | .prmt a b s => symHasPhi a || symHasPhi b || symHasPhi s
  | .shfl _ a _ _ => symHasPhi a

structure PtxSliceState where
  memo    : Std.HashMap (String × Nat) (Array SymPtxExpr) := {}
  defMemo : Std.HashMap Nat (Array SymPtxExpr) := {}
  budget  : Nat := 2048

partial def slicePtxToken (k : ParsedPtxKernel) (cfg : PtxCfg)
    (allDefs : Std.HashMap String (Array Nat))
    (loopIvs : Std.HashMap String PtxLoopIvInfo)
    (alignedArgs : List (String × Nat))
    (constArgs : List (String × Nat))
    (siteLoopOrder : Array Nat)
    (tok0 : String) (atPc depth maxPaths : Nat) (active : List String)
    (warpIdx : Nat := 0) :
    StateM PtxSliceState (Array SymPtxExpr) := do
  if depth > 96 then return #[.var "opaque_depth"]
  let tok := trimS tok0
  match lookupConstArg? constArgs tok with
  | some v => return #[.const (v % 0x100000000)]
  | none => pure ()
  match mapSpecialVar? tok warpIdx with
  | some e => return #[e]
  | none => pure ()
  match k.smemDecls[tok]? with
  | some d =>
      if d.isExtern then return #[.argAligned d.name (max d.alignBytes 128)]
      else return #[.const d.baseOffset]
  | none => pure ()
  if tok.startsWith "[" && tok.endsWith "]" then
    let (r2, o2) := parseAddrBracket tok
    let bp ← slicePtxToken k cfg allDefs loopIvs alignedArgs constArgs siteLoopOrder r2 atPc (depth + 1) maxPaths active warpIdx
    if o2 == 0 then return bp
    else
      let op := if o2 > 0 then PtxBinOp.add else PtxBinOp.sub
      return combinePaths op bp #[.const o2.natAbs] maxPaths
  match parseIntConst? tok with
  | some v =>
      let u := (v % (0x100000000 : Int)).toNat
      return #[.const u]
  | none => pure ()
  let st0 ← get
  if st0.budget == 0 then return #[.var "opaque_budget"]
  if !(active.contains tok) then
    if let some cached := st0.memo[(tok, atPc)]? then
      return if cached.size > maxPaths then cached.extract 0 maxPaths else cached
  set { st0 with budget := st0.budget - 1 }
  -- Check affine loop IV before chasing cyclic edges (inner loop -> `k`, outer loop -> `k2`)
  match loopIvs[tok]? with
  | some info =>
      if !(active.contains tok) && info.hdrStart ≤ atPc && atPc < info.maxEnd then
        let initPaths ← slicePtxDef k cfg allDefs loopIvs alignedArgs constArgs siteLoopOrder
          k.insts[info.initPc]! info.initPc depth maxPaths (tok :: active) warpIdx
        let ivExpr : SymPtxExpr :=
          match findArrayIdx siteLoopOrder info.hdrBb with
          | some idx => if idx == 0 then .var "k" else if idx == 1 then .k2 else .iv idx
          | none => .var "k"
        let stepTerm := simplifyBin .mul ivExpr (.const info.stride.natAbs)
        let op := if info.stride ≥ 0 then PtxBinOp.add else PtxBinOp.sub
        let res := initPaths.map fun ip => simplifyBin op ip stepTerm
        if res.all (fun e => !symHasPhi e) then
          modify fun s => { s with memo := s.memo.insert (tok, atPc) res }
        return res
  | none => pure ()
  let rdefs := reachingDefs allDefs cfg tok atPc
  if rdefs.isEmpty then
    match lookupConstArg? constArgs tok with
    | some v => return #[.const (v % 0x100000000)]
    | none =>
      match alignedArgs.find? (fun (nm, _) => nm == tok || (tok.startsWith "%" && nm == (tok.drop 1).toString)) with
      | some (_, al) => return #[.argAligned tok al]
      | none => return #[.var ("p_" ++ tok)]
  else if active.contains tok then
    return #[.var ("phi_" ++ tok)]
  else
    let mut res : Array SymPtxExpr := #[]
    for dPc in rdefs do
      let d := k.insts[dPc]!
      let canUseDefMemo :=
        rdefs.size == 1 &&
        !(match d.dst with | some ds => fastByteAt (trimS ds) 0 == 123 | none => false)
      let stCur ← get
      let sub ←
        if canUseDefMemo then
          match stCur.defMemo[dPc]? with
          | some cached =>
              pure (if cached.size > maxPaths then cached.extract 0 maxPaths else cached)
          | none => do
              let s ← slicePtxDef k cfg allDefs loopIvs alignedArgs constArgs siteLoopOrder
                d dPc depth maxPaths (tok :: active) warpIdx
              let stAfter ← get
              if stAfter.budget > 0 && s.all (fun e => !symHasPhi e) then
                modify fun st => { st with defMemo := st.defMemo.insert dPc s }
              pure s
        else
          slicePtxDef k cfg allDefs loopIvs alignedArgs constArgs siteLoopOrder
            d dPc depth maxPaths (tok :: active) warpIdx
      for e in sub do
        res := res.push e
        if res.size ≥ maxPaths then break
      if res.size ≥ maxPaths then break
    let stEnd ← get
    if stEnd.budget > 0 && res.all (fun e => !symHasPhi e) then
      modify fun s => { s with memo := s.memo.insert (tok, atPc) res }
    return res
where
  slicePtxDef (k : ParsedPtxKernel) (cfg : PtxCfg)
      (allDefs : Std.HashMap String (Array Nat))
      (loopIvs : Std.HashMap String PtxLoopIvInfo)
      (alignedArgs : List (String × Nat))
      (constArgs : List (String × Nat))
      (siteLoopOrder : Array Nat)
      (d : RawPtxInst) (dPc depth maxPaths : Nat) (active : List String)
      (warpIdx : Nat := 0) :
      StateM PtxSliceState (Array SymPtxExpr) := do
    let recSlice (tok : String) (mp : Nat := maxPaths) :=
      slicePtxToken k cfg allDefs loopIvs alignedArgs constArgs siteLoopOrder tok dPc (depth + 1) mp active warpIdx
    let dop := d.opcode
    let bop := fastBeforeDot dop
    let applyUn (uOp : PtxUnOp) (es : Array SymPtxExpr) : Array SymPtxExpr :=
      es.map fun ae =>
        match uOp, ae with
        | _, .const v => .const (evalPtxUnOp uOp (UInt32.ofNat v)).toNat
        | .zext16, .unOp .zext16 x => .unOp .zext16 x
        | .zext16, .unOp .zext8 x => .unOp .zext8 x
        | .zext8, .unOp .zext8 x => .unOp .zext8 x
        | _, _ => .unOp uOp ae
    if dop.startsWith "ld.param" then
      let (pname, poff) := if d.srcs.size > 0 then parseAddrBracket d.srcs[0]! else ("param", 0)
      -- Indirect register loads `ld.param [%rd351+off]` read from a dynamic pointer (e.g. a
      -- by-value struct array or per-lane ABI frame) and MUST NOT be treated as a single
      -- lane-uniform kernel parameter symbol!
      if pname.startsWith "%" then
        return #[.var ("opaque_ld_param_" ++ pname)]
      else
        let fullPname := if poff == 0 then pname else s!"{pname}+{poff}"
        match constArgs.find? (fun (nm, _) => nm == fullPname || nm == pname || hasSub pname nm) with
        | some (_, val) => return #[.const (val % 0x100000000)]
        | none =>
          match alignedArgs.find? (fun (nm, _) => nm == fullPname || nm == pname || hasSub pname nm) with
          | some (_, al) => return #[.argAligned fullPname al]
          | none => return #[.var ("param_" ++ fullPname)]
    else if bop == "mov" then
      if d.srcs.size > 0 then
        -- Handle vector unpack `mov.b32 {%rs1, %rs2}, %r0` / `mov.b64 {%r1, %r2}, %rd0`
        match d.dst.bind parsePtxRegTuple?, active.head? with
        | some dstElems, some targetReg =>
            let srcPaths ← recSlice d.srcs[0]!
            match findStrIdx dstElems targetReg with
            | some 0 =>
                return if dop.endsWith "32" && dstElems.size == 2 then applyUn .zext16 srcPaths
                else srcPaths
            | some 1 =>
                return if dop.endsWith "32" && dstElems.size == 2 then
                  combinePaths .shr srcPaths #[.const 16] maxPaths
                else #[.var "opaque_mov_hi"]
            | _ => return #[.var "opaque_mov_vec"]
        | _, _ =>
            -- Handle vector pack `mov.b32 %r0, {%rs1, %rs2}` / `mov.b64 %rd0, {%r1, %r2}`
            match parsePtxRegTuple? d.srcs[0]! with
            | some srcElems =>
                if srcElems.size == 2 && dop.endsWith "32" then
                  let lo := applyUn .zext16 (← recSlice srcElems[0]!)
                  let hi := applyUn .zext16 (← recSlice srcElems[1]!)
                  return combinePaths .bor lo (combinePaths .shl hi #[.const 16] maxPaths) maxPaths
                else if srcElems.size == 2 && dop.endsWith "64" then
                  recSlice srcElems[0]!
                else return #[.var "opaque_mov_pack"]
            | none =>
                let sp ← recSlice d.srcs[0]!
                return if is16BitPtxOp dop then applyUn .zext16 sp else sp
      else return #[.var "opaque_mov"]
    else if bop == "cvt" then
      if isFloatCvt dop then return #[.var "opaque_cvt_fp"]
      else if d.srcs.size > 0 then
        let srcPaths ← recSlice d.srcs[0]!
        let extPaths :=
          match ptxCvtUnOp? dop with
          | some uOp => applyUn uOp srcPaths
          | none => srcPaths
        -- Truncate narrowed destination width (`cvt.s16.s8` produces 16-bit sign-extended value `0x0000FFFF`, not `0xFFFFFFFF`)
        if is16BitCvtDst dop then return applyUn .zext16 extPaths
        else if is8BitCvtDst dop then return applyUn .zext8 extPaths
        else return extPaths
      else return #[.var "opaque_cvt"]
    else if bop == "cvta" then
      if d.srcs.size > 0 then
        recSlice d.srcs[0]!
      else return #[.var "opaque_mov"]
    else if bop == "shf" && d.srcs.size ≥ 3 then
      let shVal? : Option Nat ←
        match parseIntConst? d.srcs[2]! with
        | some iv => pure (some iv.toNat)
        | none => do
            let sp ← recSlice d.srcs[2]! 1
            match sp[0]? with
            | some (SymPtxExpr.const v) => pure (some v)
            | _ => pure none
      match shVal? with
      | some sv =>
          let s := if hasSub dop ".wrap" then sv % 32 else min sv 32
          if hasSub dop ".r." then
            if s == 0 then
              recSlice d.srcs[0]!
            else if s ≥ 32 then
              recSlice d.srcs[1]!
            else
              let a ← recSlice d.srcs[0]!
              let b ← recSlice d.srcs[1]!
              return combinePaths .bor (combinePaths .shr a #[.const s] maxPaths) (combinePaths .shl b #[.const (32 - s)] maxPaths) maxPaths
          else if hasSub dop ".l." then
            if s == 0 then
              recSlice d.srcs[1]!
            else if s ≥ 32 then
              recSlice d.srcs[0]!
            else
              let a ← recSlice d.srcs[0]!
              let b ← recSlice d.srcs[1]!
              return combinePaths .bor (combinePaths .shl b #[.const s] maxPaths) (combinePaths .shr a #[.const (32 - s)] maxPaths) maxPaths
          else return #[.var "opaque_shf"]
      | none => return #[.var "opaque_shf"]
    else if bop == "selp" && d.srcs.size ≥ 3 then
      let tp ← recSlice d.srcs[0]!
      let fp ← recSlice d.srcs[1]!
      let comb := tp ++ fp
      return if comb.size > maxPaths then comb.extract 0 maxPaths else comb
    else if let some bOp := ptxBinOpOf? dop then
      if d.srcs.size ≥ 2 then
        let lhs0 ← recSlice d.srcs[0]!
        let rhs0 ← recSlice d.srcs[1]!
        if is16BitPtxOp dop && bOp != .mulWideS16 && bOp != .mulWideU16 && bOp != .ashr16 && bOp != .shr16 && bOp != .shl16 then
          let (lhs, rhs) :=
            if dop.endsWith ".s16" && (bOp == .minS || bOp == .maxS) then
              (applyUn .sext16 lhs0, applyUn .sext16 rhs0)
            else if dop.endsWith ".u16" && (bOp == .minU || bOp == .maxU || bOp == .div || bOp == .rem) then
              (applyUn .zext16 lhs0, applyUn .zext16 rhs0)
            else
              (lhs0, rhs0)
          return applyUn .zext16 (combinePaths bOp lhs rhs maxPaths)
        else
          return combinePaths bOp lhs0 rhs0 maxPaths
      else return #[.var "opaque_bin"]
    else if bop == "mad" && d.srcs.size ≥ 3 then
      let a ← recSlice d.srcs[0]!
      let b ← recSlice d.srcs[1]!
      let c ← recSlice d.srcs[2]!
      let mulOp : PtxBinOp :=
        if dop.startsWith "mad.wide.s16" then .mulWideS16
        else if dop.startsWith "mad.wide.u16" then .mulWideU16
        else if dop.startsWith "mad.hi.s" then .mulHiS
        else if dop.startsWith "mad.hi." then .mulHiU
        else .mul
      let res := combinePaths .add (combinePaths mulOp a b maxPaths) c maxPaths
      return if dop.startsWith "mad.lo.s16" || dop.startsWith "mad.lo.u16" then applyUn .zext16 res else res
    else if let some uOp := ptxUnOpOf? dop then
      if d.srcs.size ≥ 1 then
        let a ← recSlice d.srcs[0]!
        if dop == "abs.s16" then
          return applyUn .zext16 (applyUn .absS (applyUn .sext16 a))
        else if dop == "neg.s16" || dop == "not.b16" then
          return applyUn .zext16 (applyUn uOp a)
        else
          return applyUn uOp a
      else return #[.var "opaque_unop"]
    else if isDefaultPrmt dop && d.srcs.size ≥ 3 then
      let a ← recSlice d.srcs[0]! 1
      let b ← recSlice d.srcs[1]! 1
      let sel ← recSlice d.srcs[2]! 1
      if a.size > 0 && b.size > 0 && sel.size > 0 then
        match a[0]!, b[0]!, sel[0]! with
        | .const va, .const vb, .const vs =>
            return #[.const (evalPtxPrmt (UInt32.ofNat va) (UInt32.ofNat vb) (UInt32.ofNat vs)).toNat]
        | ae, be, se => return #[.prmt ae be se]
      else return #[.var "opaque_prmt"]
    else if let some mode := ptxShflModeOf? dop then
      if d.srcs.size ≥ 2 then
        let srcPaths ← recSlice d.srcs[0]!
        let offVal? : Option Nat ←
          match parseIntConst? d.srcs[1]! with
          | some iv => pure (some ((iv % (0x100000000 : Int)).toNat))
          | none => do
              let opaths ← recSlice d.srcs[1]! 1
              match opaths[0]? with
              | some (SymPtxExpr.const v) => pure (some v)
              | _ => pure none
        let clampVal? : Option Nat ←
          if d.srcs.size ≥ 3 then
            match parseIntConst? d.srcs[2]! with
            | some iv => pure (some ((iv % (0x100000000 : Int)).toNat))
            | none => do
                let cpaths ← recSlice d.srcs[2]! 1
                match cpaths[0]? with
                | some (SymPtxExpr.const v) => pure (some v)
                | _ => pure none
          else pure (some 0x1f)
        match offVal?, clampVal? with
        | some ov, some cv =>
            return srcPaths.map fun se =>
              if !se.hasL then se else .shfl mode se ov cv
        | _, _ => return #[.var "opaque_shfl"]
      else return #[.var "opaque_shfl"]
    else if bop == "bfe" && d.srcs.size ≥ 3 then
      let a ← recSlice d.srcs[0]! 1
      let p ← recSlice d.srcs[1]! 1
      let l ← recSlice d.srcs[2]! 1
      return if a.size > 0 && p.size > 0 && l.size > 0 then #[.bfe a[0]! p[0]! l[0]!] else #[.var "opaque_bfe"]
    else if bop == "bfi" && d.srcs.size ≥ 4 then
      let f ← recSlice d.srcs[0]! 1
      let a ← recSlice d.srcs[1]! 1
      let p ← recSlice d.srcs[2]! 1
      let l ← recSlice d.srcs[3]! 1
      return if f.size > 0 && a.size > 0 && p.size > 0 && l.size > 0 then #[.bfi f[0]! a[0]! p[0]! l[0]!] else #[.var "opaque_bfi"]
    else if bop == "lop3" && d.srcs.size ≥ 4 then
      let a ← recSlice d.srcs[0]! 1
      let b ← recSlice d.srcs[1]! 1
      let c ← recSlice d.srcs[2]! 1
      let imm := parseIntConst? d.srcs[3]!
      match imm with
      | some iv => return if a.size > 0 && b.size > 0 && c.size > 0 then #[.lop3 a[0]! b[0]! c[0]! iv.toNat] else #[.var "opaque_lop3"]
      | none => return #[.var "opaque_lop3"]
    else return #[.var ("opaque_" ++ bop)]

def extractPtxSymPathsCached (k : ParsedPtxKernel) (cfg : PtxCfg)
    (allDefs : Std.HashMap String (Array Nat))
    (loopIvs : Std.HashMap String PtxLoopIvInfo)
    (alignedArgs : List (String × Nat))
    (constArgs : List (String × Nat))
    (siteLoopOrder : Array Nat)
    (defMemo : Std.HashMap Nat (Array SymPtxExpr))
    (instIdx : Nat) (maxPaths : Nat := 4) (budget : Nat := 2048)
    (warpIdx : Nat := 0) : Array SymPtxExpr × Std.HashMap Nat (Array SymPtxExpr) :=
  let ins := k.insts[instIdx]!
  if ins.srcs.isEmpty then (#[], defMemo)
  else
    let (reg, off) := parseAddrBracket ins.srcs[0]!
    let (bp, stOut) := (slicePtxToken k cfg allDefs loopIvs alignedArgs constArgs siteLoopOrder reg instIdx 0 maxPaths [] warpIdx).run
      { defMemo := defMemo, budget := budget }
    let out :=
      if off == 0 then bp
      else
        let op := if off > 0 then PtxBinOp.add else PtxBinOp.sub
        combinePaths op bp #[.const off.natAbs] maxPaths
    (out, stOut.defMemo)

/-- Trace the backward address slice of `instIdx` to identify a unique static `.shared` symbol
    (for per-symbol SMEM bounds checking) and detect multi-warp thread/CTA coordinate usage.
    Returns `(symDecl?, multiWarp, tidXWarp, usesUnmaskedTidX)`. -/
def findSmemSymAndMultiWarp (k : ParsedPtxKernel) (cfg : PtxCfg)
    (allDefs : Std.HashMap String (Array Nat)) (instIdx : Nat) :
    (Option PtxSmemDecl × Bool × Bool × Bool) := Id.run do
  let ins0 := k.insts[instIdx]!
  if ins0.srcs.isEmpty then return (none, false, false, false)
  let (reg0, _) := parseAddrBracket ins0.srcs[0]!
  -- Worklist entries: `(tokRaw, atPc, underShift, underMask31)`
  let mut work : Array (String × Nat × Bool × Bool) := #[(reg0, instIdx, false, false)]
  let mut visitedStates : Std.HashSet (Nat × Bool × Bool) := {}
  let mut foundSym? : Option PtxSmemDecl := none
  let mut sawExtern := false
  let mut ambiguous := false
  let mut multiWarp := false
  let mut tidXWarp := false
  let mut unmaskedTidX := false
  let mut steps := 0
  while !work.isEmpty && steps < 96 do
    steps := steps + 1
    let (tokRaw, atPc, underShift, underMask31) := work[work.size - 1]!
    work := work.pop
    let tok := trimS tokRaw
    if tok == "%warpid" || tok == "%tid.y" || tok == "%tid.z" ||
       tok == "%ntid.x" || tok == "%ntid.y" || tok.startsWith "%ctaid" then
      multiWarp := true
      continue
    if let some d := k.smemDecls[tok]? then
      if d.isExtern then sawExtern := true
      else
        match foundSym? with
        | none => foundSym? := some d
        | some prev => if prev.name != d.name then ambiguous := true
      continue
    if tok.startsWith "[" && tok.endsWith "]" then
      let (r2, _) := parseAddrBracket tok
      work := work.push (r2, atPc, underShift, underMask31)
      continue
    if tok == "%tid.x" then
      if underShift then tidXWarp := true
      if !underMask31 then unmaskedTidX := true
      continue
    if (parseIntConst? tok).isSome || tok == "%laneid" then continue
    for dPc in reachingDefs allDefs cfg tok atPc do
      if visitedStates.contains (dPc, underShift, underMask31) then continue
      visitedStates := visitedStates.insert (dPc, underShift, underMask31)
      let d := k.insts[dPc]!
      let dop := d.opcode
      let bop := fastBeforeDot dop
      if bop == "mov" || bop == "cvt" || bop == "cvta" || bop == "selp" ||
         bop == "mad" || bop == "bfe" || bop == "bfi" || bop == "lop3" || bop == "shf" ||
         isDefaultPrmt dop ||
         (ptxBinOpOf? dop).isSome || (ptxUnOpOf? dop).isSome || (ptxShflModeOf? dop).isSome then
        let lim := if bop == "selp" then min 2 d.srcs.size
                   else if bop == "lop3" then min 3 d.srcs.size
                   else if bop == "shf" then min 2 d.srcs.size
                   else if (ptxShflModeOf? dop).isSome then min 2 d.srcs.size
                   else if isDefaultPrmt dop then min 3 d.srcs.size
                   else d.srcs.size
        -- Detect warp-ID extraction from `%tid.x` (`shr.u32 %r, %tid.x, 3/4/5`, `div`, `bfe` of bits ≥ 5),
        -- resetting `underShift` and setting `underMask31` if `%tid.x` was masked to lane bits (`& 31` / `% 32`).
        let isLaneMasked : Bool :=
          if bop == "and" && d.srcs.size ≥ 2 then
            let m0 := parseIntConst? (trimS d.srcs[0]!)
            let m1 := parseIntConst? (trimS d.srcs[1]!)
            match m0, m1 with
            | some m, _ => m ≥ 0 && m ≤ 31
            | _, some m => m ≥ 0 && m ≤ 31
            | _, _ => false
          else if bop == "rem" && d.srcs.size ≥ 2 then
            match parseIntConst? (trimS d.srcs[1]!) with
            | some m => m > 0 && m ≤ 32
            | none => false
          else false
        let childMask31 : Bool := underMask31 || isLaneMasked
        let childShift : Bool :=
          if isLaneMasked then false
          else if bop == "shr" && d.srcs.size ≥ 2 then
            match parseIntConst? (trimS d.srcs[1]!) with
            | some sh => if sh ≥ 1 then true else underShift
            | none => true
          else if bop == "div" && d.srcs.size ≥ 2 then
            match parseIntConst? (trimS d.srcs[1]!) with
            | some dv => if dv ≥ 2 then true else underShift
            | none => true
          else if bop == "bfe" && d.srcs.size ≥ 3 then
            match parseIntConst? (trimS d.srcs[1]!), parseIntConst? (trimS d.srcs[2]!) with
            | some pos, some len => if pos + len > 5 then true else underShift
            | _, _ => true
          else underShift
        for si in [0:lim] do
          let sShift := if (bop == "shr" || bop == "div" || bop == "bfe") && si > 0 then underShift else childShift
          let sMask31 := if (bop == "shr" || bop == "div" || bop == "bfe" || bop == "rem") && si > 0 then underMask31 else childMask31
          work := work.push (d.srcs[si]!, dPc, sShift, sMask31)
  return (if !sawExtern && !ambiguous then foundSym? else none, multiWarp, tidXWarp, unmaskedTidX)

/-- Resolved state space for a generic-space PTX memory instruction (`ld.*`/`st.*`/`atom.*`/`red.*`). -/
inductive GenericSpace where
  | shared
  | nonShared
  | unresolved
  deriving Repr, BEq, DecidableEq

/-- Recognize per-lane `cp.async.{ca,cg}.shared*` copies (excluding bulk/commit/wait/mbarrier). -/
def isCpAsyncSmem (op : String) : Bool :=
  (op.startsWith "cp.async.ca.shared" || op.startsWith "cp.async.cg.shared") &&
  !(op.startsWith "cp.async.bulk") &&
  !(op.startsWith "cp.async.commit") &&
  !(op.startsWith "cp.async.wait") &&
  !(op.startsWith "cp.async.mbarrier")

def cpAsyncAccessInfo (op : String) (srcs : Array String) : (Nat × AccessWidth) :=
  let fallback := if op.startsWith "cp.async.cg.shared" then 16 else 4
  let sz := match srcs[2]? with
    | some tok => (parseNatHexDec? tok).getD fallback
    | none     => fallback
  if sz == 16 then (16, .b128)
  else if sz == 8 then (8, .b64)
  else (4, .b32)

/-- True for generic-space `ld.*`/`st.*`/`atom.*`/`red.*` without an explicit state-space qualifier. -/
def isGenericMemOp (op : String) : Bool :=
  (op.startsWith "ld." || op.startsWith "st." ||
   op.startsWith "atom." || op.startsWith "red.") &&
  !(hasSub op ".shared" || hasSub op ".global" || hasSub op ".param" ||
    hasSub op ".local" || hasSub op ".const" || hasSub op ".tensor" ||
    hasSub op ".ldu" || op.startsWith "ldmatrix" || op.startsWith "stmatrix" ||
    op.startsWith "st.bulk" || op.startsWith "st.async")

def isExplicitSmemLoad (op : String) : Bool :=
  op.startsWith "ld.shared" || op.startsWith "ld.volatile.shared" ||
  (op.startsWith "ld." && hasSub op ".shared") || op.startsWith "ldmatrix"

def isExplicitSmemStore (op : String) : Bool :=
  op.startsWith "st.shared" || op.startsWith "st.volatile.shared" ||
  (op.startsWith "st." && hasSub op ".shared" && !op.startsWith "st.bulk" && !op.startsWith "st.async") ||
  op.startsWith "stmatrix"

def isExplicitSmemAtomic (op : String) : Bool :=
  (op.startsWith "atom." || op.startsWith "red.") && hasSub op ".shared"

/-- Bounded backward BFS from a generic memory instruction's address operand to classify
    whether it aliases `.shared` (`cvta.shared` / `cvta.to.shared` / `.shared` symbol),
    a non-shared space (`cvta.global` / `cvta.local` / `cvta.const` / `cvta.param` / `ld.param`),
    or remains `.unresolved`. -/
def classifyGenericAddrSpace (k : ParsedPtxKernel) (cfg : PtxCfg)
    (allDefs : Std.HashMap String (Array Nat)) (instIdx : Nat) : GenericSpace := Id.run do
  if instIdx ≥ k.insts.size then return .unresolved
  let ins0 := k.insts[instIdx]!
  if ins0.srcs.isEmpty then return .unresolved
  let (reg0, _) := parseAddrBracket ins0.srcs[0]!
  let mut work : Array (String × Nat) := #[(reg0, instIdx)]
  let mut head : Nat := 0
  let mut visitedPcs : Std.HashSet Nat := {}
  let mut sawShared := false
  let mut sawNonShared := false
  let mut steps := 0
  while head < work.size && steps < 64 do
    steps := steps + 1
    let (tokRaw, atPc) := work[head]!
    head := head + 1
    let tok := trimS tokRaw
    if tok.isEmpty then continue
    let (baseTok, _) := parseAddrBracket tok
    if k.smemDecls.contains tok || k.smemDecls.contains baseTok then
      sawShared := true
      continue
    if tok.startsWith "[" && tok.endsWith "]" then
      work := work.push (baseTok, atPc)
      continue
    if (parseIntConst? tok).isSome || tok == "%tid.x" || tok == "%laneid" ||
       tok == "%warpid" || tok == "%tid.y" || tok == "%tid.z" ||
       tok == "%ntid.x" || tok == "%ntid.y" || tok == "%ntid.z" ||
       tok.startsWith "%ctaid" || tok.startsWith "%nctaid" then
      continue
    for dPc in reachingDefs allDefs cfg tok atPc do
      if visitedPcs.contains dPc then continue
      visitedPcs := visitedPcs.insert dPc
      let d := k.insts[dPc]!
      let dop := d.opcode
      if dop.startsWith "cvta.to.shared" || dop.startsWith "cvta.shared" then
        sawShared := true
        continue
      if dop.startsWith "cvta.global" || dop.startsWith "cvta.to.global" ||
         dop.startsWith "cvta.local" || dop.startsWith "cvta.to.local" ||
         dop.startsWith "cvta.const" || dop.startsWith "cvta.to.const" ||
         dop.startsWith "cvta.param" || dop.startsWith "cvta.to.param" ||
         dop.startsWith "ld.param" then
        sawNonShared := true
        continue
      let bop := fastBeforeDot dop
      if bop == "mov" || bop == "cvt" || bop == "cvta" || bop == "selp" ||
         bop == "mad" || bop == "bfe" || bop == "bfi" || bop == "lop3" || bop == "shf" ||
         isDefaultPrmt dop ||
         (ptxBinOpOf? dop).isSome || (ptxUnOpOf? dop).isSome || (ptxShflModeOf? dop).isSome then
        let lim := if bop == "selp" then min 2 d.srcs.size
                   else if bop == "lop3" then min 3 d.srcs.size
                   else if bop == "shf" then min 2 d.srcs.size
                   else if (ptxShflModeOf? dop).isSome then min 1 d.srcs.size
                   else if isDefaultPrmt dop then min 2 d.srcs.size
                   else d.srcs.size
        for si in [0:lim] do
          work := work.push (d.srcs[si]!, dPc)
  if sawShared && !sawNonShared then return .shared
  else if sawNonShared && !sawShared then return .nonShared
  else return .unresolved

def loopTripBoundForSlot? (cfg : PtxCfg) (loopIvs : Std.HashMap String PtxLoopIvInfo)
    (atPc slotIdx : Nat) : Option Nat := Id.run do
  let order := enclosingLoopHeaders cfg atPc
  if slotIdx ≥ order.size then return none
  let targetHdr := order[slotIdx]!
  let mut best? : Option Nat := none
  for (_, info) in loopIvs.toList do
    if info.hdrBb == targetHdr then
      if let some tb := info.tripBound then
        best? := some (match best? with | some b => min b tb | none => tb)
  return best?

/-! ### 5. Active-Lane Predicate Mask Analyzer (`@%p`, `elect.sync`, `setp`, skip `bra`) -/

partial def sliceLocalVal32 (k : ParsedPtxKernel) (cfg : PtxCfg)
    (allDefs : Std.HashMap String (Array Nat)) (defPc : Nat) (tok0 : String)
    (constArgs : List (String × Nat) := []) (depth : Nat := 0)
    (warpIdx : Nat := 0) : Option (Array UInt32) := Id.run do
  if depth > 24 then return none
  let t := trimS tok0
  if let some cv := lookupConstArg? constArgs t then
    return some (Array.replicate 32 (UInt32.ofNat (cv % 0x100000000)))
  if let some iv := parseIntConst? t then
    let u := UInt32.ofNat ((iv % (0x100000000 : Int)).toNat)
    return some (Array.replicate 32 u)
  if t == "%tid.x" then
    return some (mapLanes32 fun l => UInt32.ofNat (warpIdx * 32 + l))
  if t == "%laneid" then
    return some (mapLanes32 UInt32.ofNat)
  if t == "%warpid" then
    return some (Array.replicate 32 (UInt32.ofNat warpIdx))
  if t == "%tid.y" || t == "%tid.z" then
    return some (Array.replicate 32 0)
  -- Reject loop-carried registers (defined both before and at/after `defPc` inside a loop)
  let candsAll := allDefs.getD t #[]
  if defPc < cfg.loopPcs.size && cfg.loopPcs[defPc]! &&
     candsAll.any (fun pc2 => pc2 ≥ defPc && pc2 < cfg.loopPcs.size && cfg.loopPcs[pc2]!) then
    return none
  let rdefs := reachingDefs allDefs cfg t defPc
  if rdefs.size != 1 then return none
  let dPc := rdefs[0]!
  let si := k.insts[dPc]!
  if si.isLabel then return none
  let dop := si.opcode
  let bop := fastBeforeDot dop
  let ev (x : String) := sliceLocalVal32 k cfg allDefs dPc x constArgs (depth + 1) warpIdx
  if let some sd0 := si.dst then
    if sd0.contains '|' then
      let parts := sd0.splitOn "|"
      let primary := match parts with | h :: _ => trimS h | [] => ""
      if primary == t then
        if let some mode := ptxShflModeOf? dop then
          if si.srcs.size ≥ 2 then
            let clampOpt :=
              if si.srcs.size ≥ 3 then ev si.srcs[2]!
              else some (Array.replicate 32 (UInt32.ofNat 0x1f))
            match ev si.srcs[0]!, ev si.srcs[1]!, clampOpt with
            | some vsrc, some voff, some vcl =>
                return some (mapLanes32 (fun i =>
                  let srcL := evalPtxShflLane mode i voff[i]!.toNat vcl[i]!.toNat
                  vsrc[srcL % 32]!))
            | _, _, _ => return none
      return none
  if dop.startsWith "ld.param" && si.srcs.size > 0 then
    let pname := (parseAddrBracket si.srcs[0]!).1
    match constArgs.find? (fun (nm, _) => nm == pname || hasSub pname nm) with
    | some (_, cv) => return some (Array.replicate 32 (UInt32.ofNat (cv % 0x100000000)))
    | none => return none
  else if bop == "mov" && si.srcs.size > 0 then
    match si.dst.bind parsePtxRegTuple? with
    | some dstElems =>
        match findStrIdx dstElems t, ev si.srcs[0]! with
        | some 0, some va =>
            if dop.endsWith "32" && dstElems.size == 2 then
              return some (va.map (evalPtxUnOp .zext16))
            else return some va
        | some 1, some va =>
            if dop.endsWith "32" && dstElems.size == 2 then
              return some (va.map (fun x => evalPtxBinOp .shr x 16))
            else return none
        | _, _ => return none
    | none =>
        match parsePtxRegTuple? si.srcs[0]! with
        | some srcElems =>
            if srcElems.size == 2 && dop.endsWith "32" then
              match ev srcElems[0]!, ev srcElems[1]! with
              | some vlo, some vhi =>
                  return some (mapLanes32 fun i =>
                    evalPtxUnOp .zext16 vlo[i]! ||| (evalPtxUnOp .zext16 vhi[i]! <<< 16))
              | _, _ => return none
            else return none
        | none => return ev si.srcs[0]!
  else if bop == "cvt" && si.srcs.size > 0 then
    if isFloatCvt dop then return none
    match ev si.srcs[0]! with
    | some va =>
        match ptxCvtUnOp? dop with
        | some uOp => return some (va.map (evalPtxUnOp uOp))
        | none => return some va
    | none => return none
  else if let some bOp := ptxBinOpOf? dop then
    if si.srcs.size ≥ 2 then
      match ev si.srcs[0]!, ev si.srcs[1]! with
      | some va, some vb =>
          let okDiv := (bOp != .div && bOp != .rem) || vb.all (fun x => x != 0)
          if okDiv then
            return some (mapLanes32 (fun i => evalPtxBinOp bOp va[i]! vb[i]!))
          else return none
      | _, _ => return none
    else return none
  else if bop == "mad" && si.srcs.size ≥ 3 then
    match ev si.srcs[0]!, ev si.srcs[1]!, ev si.srcs[2]! with
    | some va, some vb, some vc =>
        let mulOp : PtxBinOp :=
          if dop.startsWith "mad.wide.s16" then .mulWideS16
          else if dop.startsWith "mad.wide.u16" then .mulWideU16
          else if dop.startsWith "mad.hi.s" then .mulHiS
          else if dop.startsWith "mad.hi." then .mulHiU
          else .mul
        return some (mapLanes32 (fun i => evalPtxBinOp mulOp va[i]! vb[i]! + vc[i]!))
    | _, _, _ => return none
  else if let some uOp := ptxUnOpOf? dop then
    if si.srcs.size ≥ 1 then
      match ev si.srcs[0]! with
      | some va => return some (mapLanes32 (fun i => evalPtxUnOp uOp va[i]!))
      | none => return none
    else return none
  else if isDefaultPrmt dop && si.srcs.size ≥ 3 then
    match ev si.srcs[0]!, ev si.srcs[1]!, ev si.srcs[2]! with
    | some va, some vb, some vs =>
        return some (mapLanes32 (fun i => evalPtxPrmt va[i]! vb[i]! vs[i]!))
    | _, _, _ => return none
  else if let some mode := ptxShflModeOf? dop then
    if si.srcs.size ≥ 2 then
      let clampOpt :=
        if si.srcs.size ≥ 3 then ev si.srcs[2]!
        else some (Array.replicate 32 (UInt32.ofNat 0x1f))
      match ev si.srcs[0]!, ev si.srcs[1]!, clampOpt with
      | some vsrc, some voff, some vcl =>
          return some (mapLanes32 (fun i =>
            let srcL := evalPtxShflLane mode i voff[i]!.toNat vcl[i]!.toNat
            vsrc[srcL % 32]!))
      | _, _, _ => return none
    else return none
  return none

partial def evalPtxPredMask (k : ParsedPtxKernel) (cfg : PtxCfg)
    (allDefs : Std.HashMap String (Array Nat)) (predReg : String) (beforePc : Nat)
    (depth : Nat := 0) (constArgs : List (String × Nat) := [])
    (warpIdx : Nat := 0) : Option Nat := Id.run do
  if depth > 12 then return none
  let preg := trimS predReg
  let candsAll := allDefs.getD preg #[]
  if beforePc < cfg.loopPcs.size && cfg.loopPcs[beforePc]! &&
     candsAll.any (fun pc2 => pc2 ≥ beforePc && pc2 < cfg.loopPcs.size && cfg.loopPcs[pc2]!) then
    return none
  let rdefs := reachingDefs allDefs cfg preg beforePc
  if rdefs.size != 1 then return none
  let dPc := rdefs[0]!
  let ins := k.insts[dPc]!
  let mut defNegDual := false
  if let some dRaw := ins.dst then
    let d := trimS dRaw
    if d.contains '|' then
      match d.splitOn "|" with
      | _ :: d1 :: _ =>
          if ins.opcode.startsWith "setp." && trimS d1 == preg then
            defNegDual := true
      | _ => pure ()
  let op := ins.opcode
  if op.startsWith "elect." then return some 1
  if op.startsWith "mov.pred" && ins.srcs.size > 0 then
    let s0 := trimS ins.srcs[0]!
    if s0 == "1" || s0 == "true" then return some fullWarpMask32
    if s0 == "0" || s0 == "false" then return some 0
    return evalPtxPredMask k cfg allDefs s0 dPc (depth + 1) constArgs warpIdx
  if op.startsWith "not.pred" && ins.srcs.size > 0 then
    return (evalPtxPredMask k cfg allDefs ins.srcs[0]! dPc (depth + 1) constArgs warpIdx).map (fun m => fullWarpMask32 ^^^ (m &&& fullWarpMask32))
  if (op.startsWith "and.pred" || op.startsWith "or.pred" || op.startsWith "xor.pred") && ins.srcs.size ≥ 2 then
    let m0? := evalPtxPredMask k cfg allDefs ins.srcs[0]! dPc (depth + 1) constArgs warpIdx
    let m1? := evalPtxPredMask k cfg allDefs ins.srcs[1]! dPc (depth + 1) constArgs warpIdx
    match m0?, m1? with
    | some m0, some m1 =>
        if op.startsWith "and." then return some (m0 &&& m1)
        if op.startsWith "or." then return some (m0 ||| m1)
        return some (m0 ^^^ m1)
    | some m0, none =>
        if op.startsWith "and." && popcount32 m0 ≤ 1 then return some m0
        else if op.startsWith "or." && (m0 &&& fullWarpMask32) == fullWarpMask32 then return some fullWarpMask32
        else return none
    | none, some m1 =>
        if op.startsWith "and." && popcount32 m1 ≤ 1 then return some m1
        else if op.startsWith "or." && (m1 &&& fullWarpMask32) == fullWarpMask32 then return some fullWarpMask32
        else return none
    | none, none => return none
  if op.startsWith "setp." && ins.srcs.size ≥ 2 then
    let parts := op.splitOn "."
    let cmpS := parts[1]?.getD ""
    let tyS := parts.getLast?.getD "u32"
    let signed := tyS.startsWith "s"
    let cmpOpt? : Option PtxCmpOp := match cmpS with
      | "eq" => some .eq | "ne" => some .ne
      | "lt" | "lo" => some .lt | "le" | "ls" => some .le
      | "gt" | "hi" => some .gt | "ge" | "hs" => some .ge
      | _ => none
    let some cmpOp := cmpOpt? | return none
    let some va := sliceLocalVal32 k cfg allDefs dPc ins.srcs[0]! constArgs 0 warpIdx | return none
    let some vb := sliceLocalVal32 k cfg allDefs dPc ins.srcs[1]! constArgs 0 warpIdx | return none
    let mut mask : Nat := 0
    for i in [0:32] do
      if evalPtxCmpLane cmpOp signed va[i]! vb[i]! then
        mask := mask ||| (1 <<< i)
    if defNegDual then mask := fullWarpMask32 ^^^ (mask &&& fullWarpMask32)
    return some mask
  return none

/-- Collect dominating conditional branch guards `(brPc, predStr, isTakenEdge)` along the
    immediate-dominator chain above basic block `bbStart`. -/
def dominatingCondBranches (k : ParsedPtxKernel) (cfg : PtxCfg) (bbStart : Nat) :
    Array (Nat × String × Bool) := Id.run do
  let mut out : Array (Nat × String × Bool) := #[]
  if bbStart < cfg.blocks.size && cfg.bbIdom.size == cfg.blocks.size then
    let mut c := bbStart
    let mut steps := 0
    while c != 0 && c < cfg.blocks.size && steps < 256 do
      steps := steps + 1
      let id := cfg.bbIdom[c]!
      if id < 0 then break
      let p := id.toNat
      if p == c || p ≥ cfg.blocks.size then break
      let cBb := cfg.blocks[c]!
      let uniqueExternalFromP :=
        !cBb.preds.isEmpty &&
        cBb.preds.all (fun q => q == p || bbDominates cfg.bbIdom c q)
      if uniqueExternalFromP then
        let pBb := cfg.blocks[p]!
        if pBb.startPc < pBb.endPc then
          let brPc := pBb.endPc - 1
          let bi := k.insts[brPc]!
          if bi.opcode.startsWith "bra" && bi.pred.isSome && bi.srcs.size > 0 then
            if let some tgtPc := resolvePtxLabel? k brPc (trimS bi.srcs[0]!) then
              if tgtPc < cfg.pcToBb.size then
                let tgtBb := cfg.pcToBb[tgtPc]!
                let fallBb := p + 1
                if tgtBb != fallBb && (c == fallBb || c == tgtBb) then
                  out := out.push (brPc, trimS bi.pred.get!, c == tgtBb)
      c := p
  return out

def computePtxBbMask (k : ParsedPtxKernel) (cfg : PtxCfg)
    (allDefs : Std.HashMap String (Array Nat)) (bbStart : Nat)
    (constArgs : List (String × Nat) := []) (warpIdx : Nat := 0) : Nat := Id.run do
  let mut mask := fullWarpMask32
  for (brPc, pr, isTaken) in dominatingCondBranches k cfg bbStart do
    let neg := pr.startsWith "@!"
    let preg := if neg then fastSlice pr 2 pr.utf8ByteSize else fastSlice pr 1 pr.utf8ByteSize
    if let some pm := evalPtxPredMask k cfg allDefs preg brPc 0 constArgs warpIdx then
      let taken := if neg then fullWarpMask32 ^^^ (pm &&& fullWarpMask32) else pm
      let edgeMask := if isTaken then taken else fullWarpMask32 ^^^ (taken &&& fullWarpMask32)
      mask := mask &&& edgeMask
      if mask == 0 then return 0
  return mask

def computePtxActiveMaskCached (k : ParsedPtxKernel) (cfg : PtxCfg)
    (allDefs : Std.HashMap String (Array Nat))
    (bbCache : Std.HashMap (Nat × Nat) Nat) (pcI : Nat)
    (constArgs : List (String × Nat) := []) (warpIdx : Nat := 0) :
    Nat × Std.HashMap (Nat × Nat) Nat := Id.run do
  let mut cache := bbCache
  let bb := if pcI < cfg.pcToBb.size then cfg.pcToBb[pcI]! else 0
  let bbMask ← match cache[(bb, warpIdx)]? with
    | some m => pure m
    | none =>
        let m := computePtxBbMask k cfg allDefs bb constArgs warpIdx
        cache := cache.insert (bb, warpIdx) m
        pure m
  let mut mask := bbMask
  if mask != 0 then
    let ins := k.insts[pcI]!
    if let some p0 := ins.pred then
      let p := trimS p0
      let neg := p.startsWith "@!"
      let preg := if neg then fastSlice p 2 p.utf8ByteSize else fastSlice p 1 p.utf8ByteSize
      if let some pm := evalPtxPredMask k cfg allDefs preg pcI 0 constArgs warpIdx then
        mask := mask &&& (if neg then fullWarpMask32 ^^^ (pm &&& fullWarpMask32) else pm)
  return (mask, cache)

/-- True when `pcI` is guarded by an `@p` instruction predicate or a dominating conditional
    branch `@p bra` whose lane mask could not be statically narrowed below `fullWarpMask32`. -/
def hasUnresolvedPtxGuard (k : ParsedPtxKernel) (cfg : PtxCfg)
    (pcI : Nat) (activeMask : Nat) : Bool :=
  if activeMask != fullWarpMask32 then false
  else if k.insts[pcI]!.pred.isSome then true
  else if pcI < cfg.pcToBb.size then !(dominatingCondBranches k cfg cfg.pcToBb[pcI]!).isEmpty
  else false

/-- True when a PTX register/operand slice is provably CTA/warp-uniform (independent of `%tid.*`,
    `%laneid`, and non-uniform loads), so a guard built from it is all-or-nothing (`0xFFFFFFFF`
    or `0`) and can never create a sparse `allQuadsLe2` active-lane mask. -/
private partial def ptxOperandIsWarpUniform (k : ParsedPtxKernel) (cfg : PtxCfg)
    (allDefs : Std.HashMap String (Array Nat)) (tok : String) (usePc depth : Nat) : Bool :=
  if depth > 12 then false
  else
    let t := trimS tok
    if t == "%tid.x" || t == "%tid.y" || t == "%tid.z" || t == "%laneid" then false
    else if t == "%ctaid.x" || t == "%ctaid.y" || t == "%ctaid.z" ||
            t == "%ntid.x" || t == "%ntid.y" || t == "%ntid.z" ||
            t == "%nctaid.x" || t == "%nctaid.y" || t == "%nctaid.z" then true
    else if (parseIntConst? t).isSome then true
    else if !t.startsWith "%" then true
    else
      let rdefs := reachingDefs allDefs cfg t usePc
      if rdefs.isEmpty then false
      else rdefs.all fun dPc =>
        if dPc ≥ k.insts.size then false
        else if dPc == usePc then true
        else
          let ins := k.insts[dPc]!
          let op := ins.opcode
          if op.startsWith "ld.param" then true
          else if op.startsWith "ld.const" then
            ins.srcs.all fun s =>
              let (baseTok, _) := parseAddrBracket s
              if trimS baseTok == t then true
              else ptxOperandIsWarpUniform k cfg allDefs baseTok dPc (depth + 1)
          else if op.startsWith "mov." || op.startsWith "cvt." || op.startsWith "add." ||
                  op.startsWith "sub." || op.startsWith "mul." || op.startsWith "mad." ||
                  op.startsWith "shl." || op.startsWith "shr." || op.startsWith "and." ||
                  op.startsWith "or." || op.startsWith "xor." || op.startsWith "setp." ||
                  op.startsWith "not." || op.startsWith "selp." then
            ins.srcs.all fun s =>
              if trimS s == t then true
              else ptxOperandIsWarpUniform k cfg allDefs s dPc (depth + 1)
          else false

/-- True whenever the instruction-level predicate guard `@p`/`@!p` at `pcI` failed static
    predicate resolution (`evalPtxPredMask = none`) and is not provably warp-uniform,
    meaning the active mask at `pcI` is a conservative superset of an unknown dynamic subset
    mask that can trigger Hopper `allQuadsLe2` sparse-mask phase compaction. -/
def hasAnyUnresolvedPtxGuard (k : ParsedPtxKernel) (cfg : PtxCfg)
    (allDefs : Std.HashMap String (Array Nat)) (pcI : Nat)
    (constArgs : List (String × Nat) := []) (warpIdx : Nat := 0) : Bool := Id.run do
  if pcI < k.insts.size then
    if let some p0 := k.insts[pcI]!.pred then
      let p := trimS p0
      let neg := p.startsWith "@!"
      let preg := if neg then fastSlice p 2 p.utf8ByteSize else fastSlice p 1 p.utf8ByteSize
      if (evalPtxPredMask k cfg allDefs preg pcI 0 constArgs warpIdx).isNone then
        if !ptxOperandIsWarpUniform k cfg allDefs preg pcI 0 then
          return true
  return false


end TileCert.Isa
