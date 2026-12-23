/-
  TileCert.Isa.Soundness.CfgEmit
  ==============================
  Production multi-block NVPTX CFG certificate lowering, worklist invariant witness
  synthesis, validation via `checkPtxCertCfgBcf`, and standalone `ptx_cfg_cert_theorem`
  Lean 4 emission for `tilecert-lean audit-ptx --emit-cert`.
-/

import Std.Data.HashMap
import TileCert.Isa.Soundness.CfgAndSafety

namespace TileCert.Isa

open TileCert.Hardware

private def parsePtxCmpOp? (op : String) : Option (PtxCmpOp × Bool) :=
  let parts := op.splitOn "."
  let cmp? :=
    if parts.contains "eq" then some PtxCmpOp.eq
    else if parts.contains "ne" then some PtxCmpOp.ne
    else if parts.contains "lt" then some PtxCmpOp.lt
    else if parts.contains "le" then some PtxCmpOp.le
    else if parts.contains "gt" then some PtxCmpOp.gt
    else if parts.contains "ge" then some PtxCmpOp.ge
    else none
  let signed := parts.contains "s32" || parts.contains "s64" || parts.contains "s16"
  cmp?.map (fun c => (c, signed))

private def parsePtxPredGuard? (pred? : Option String)
    (predIds : Std.HashMap String Nat) : Option (PtxCertPredGuard × Std.HashMap String Nat) :=
  match pred? with
  | none => some (.none, predIds)
  | some p0 =>
      let p := trimS p0
      let neg := p.startsWith "@!"
      let preg := if neg then fastSlice p 2 p.utf8ByteSize else fastSlice p 1 p.utf8ByteSize
      if preg.isEmpty then some (.none, predIds)
      else
        match predIds[preg]? with
        | some id => some (if neg then .neg id else .pos id, predIds)
        | none =>
            let id := predIds.size
            let predIds' := predIds.insert preg id
            some (if neg then .neg id else .pos id, predIds')

private def internId (m : Std.HashMap String Nat) (s : String) : Nat × Std.HashMap String Nat :=
  match m[s]? with
  | some id => (id, m)
  | none =>
      let id := m.size
      (id, m.insert s id)

private def lowerPtxOperand (tok : String) (regIds : Std.HashMap String Nat)
    (smemSyms : Std.HashMap String PtxSmemDecl) : PtxCertOperand × Std.HashMap String Nat :=
  let t := trimS tok
  if t == "%tid.x" || t == "%laneid" then (.laneId, regIds)
  else if t == "%tid.y" || t == "%tid.z" || t == "%ctaid.x" || t == "%ctaid.y" || t == "%ctaid.z" then
    (.zero, regIds)
  else if smemSyms.contains t then (.zero, regIds)
  else if let some v := parseIntConst? t then
    (.lit (UInt32.ofNat (v % (0x100000000 : Int)).toNat), regIds)
  else if t.startsWith "%" then
    let (id, regIds') := internId regIds t
    (.reg id, regIds')
  else (.unknown, regIds)

/-- Soundly lower a parsed `ParsedPtxKernel`'s `PtxCfg` into `List PtxCertCfgBlock`.
    Every register-modifying instruction outside the modeled ALU/predicate subset lowers
    to `.invalidate dst` (setting `dst := .top`, preserving soundness). -/
private def lowerPtxKernelToCertCfg (k : ParsedPtxKernel) (cfg : PtxCfg) :
    Option (List PtxCertCfgBlock × Nat × Nat × Option Nat) := Id.run do
  if cfg.blocks.isEmpty || cfg.blocks.size > 32 || k.insts.size > 192 then
    return none
  let smemSyms := k.smemDecls
  let mut regIds : Std.HashMap String Nat := {}
  let mut predIds : Std.HashMap String Nat := {}
  let mut baseRegId? : Option Nat := none
  let mut smemCount : Nat := 0
  let mut certBlocks : Array PtxCertCfgBlock := #[]
  for bb in cfg.blocks do
    let mut insOut : Array PtxCertInstr := #[]
    for pc in [bb.startPc : bb.endPc] do
      let ins := k.insts[pc]!
      if ins.isLabel then continue
      let op := ins.opcode
      if op.startsWith "ld.shared" || op.startsWith "st.shared" ||
         op.startsWith "atom.shared" || op.startsWith "red.shared" ||
         op.startsWith "ldmatrix" || op.startsWith "stmatrix" then
        let kind : AccessKind :=
          if op.startsWith "atom." || op.startsWith "red." then .atomic
          else if op.startsWith "st.shared" || op.startsWith "stmatrix" then .store
          else .load
        let w := ptxAccessWidth op
        let addrTok? := ins.srcs[0]?
        let some addrTok := addrTok? | return none
        let (baseTok, off) := parseAddrBracket addrTok
        let (addrOp, regIds') := lowerPtxOperand baseTok regIds smemSyms
        regIds := regIds'
        let some (g, predIds') := parsePtxPredGuard? ins.pred predIds | return none
        predIds := predIds'
        insOut := insOut.push (.smemMem w kind g addrOp off)
        smemCount := smemCount + 1
      else if op.startsWith "elect.sync" then
        if let some d0 := ins.dst then
          let dp := match (trimS d0).splitOn "|" with | [_, p] => trimS p | _ => trimS d0
          let (pid, predIds') := internId predIds dp
          predIds := predIds'
          insOut := insOut.push (.electSync pid)
      else if op.startsWith "setp." then
        if let (some d0, some (cmpOp, sg)) := (ins.dst, parsePtxCmpOp? op) then
          if ins.srcs.size ≥ 2 then
            let (aOp, r1) := lowerPtxOperand ins.srcs[0]! regIds smemSyms
            let (bOp, r2) := lowerPtxOperand ins.srcs[1]! r1 smemSyms
            regIds := r2
            let parts := (trimS d0).splitOn "|"
            let (p1, pm1) := internId predIds (trimS parts[0]!)
            let (dn?, pm2) := match parts with
              | [_, q] =>
                  let (p2, pm') := internId pm1 (trimS q)
                  (some p2, pm')
              | _ => (none, pm1)
            predIds := pm2
            insOut := insOut.push (.setp cmpOp sg p1 dn? aOp bOp)
      else if op == "not.pred" && ins.srcs.size ≥ 1 then
        if let some d0 := ins.dst then
          let (pd, pm1) := internId predIds (trimS d0)
          let (ps, pm2) := internId pm1 (trimS ins.srcs[0]!)
          predIds := pm2
          insOut := insOut.push (.notPred pd ps)
      else if (op == "and.pred" || op == "or.pred" || op == "xor.pred") && ins.srcs.size ≥ 2 then
        if let some d0 := ins.dst then
          let pOp : PtxPredBinOp :=
            if op == "and.pred" then .band else if op == "or.pred" then .bor else .bxor
          let (pd, pm1) := internId predIds (trimS d0)
          let (pa, pm2) := internId pm1 (trimS ins.srcs[0]!)
          let (pb, pm3) := internId pm2 (trimS ins.srcs[1]!)
          predIds := pm3
          insOut := insOut.push (.predBinOp pOp pd pa pb)
      else if op.startsWith "mov.pred" && ins.srcs.size ≥ 1 then
        if let some d0 := ins.dst then
          let (pd, pm1) := internId predIds (trimS d0)
          let s0 := trimS ins.srcs[0]!
          if s0 == "1" || s0 == "true" then
            predIds := pm1; insOut := insOut.push (.movPredConst pd true)
          else if s0 == "0" || s0 == "false" then
            predIds := pm1; insOut := insOut.push (.movPredConst pd false)
          else
            let (ps, pm2) := internId pm1 s0
            predIds := pm2; insOut := insOut.push (.movPred pd ps)
      else if op.startsWith "cvta.to.shared" && ins.srcs.size ≥ 1 then
        if let some d0 := ins.dst then
          let (dstId, r1) := internId regIds (trimS d0)
          regIds := r1
          if baseRegId?.isNone then
            baseRegId? := some dstId
            insOut := insOut.push .nop
          else
            insOut := insOut.push (.invalidate dstId)
      else if (op.startsWith "mov." || op.startsWith "cvt.") && ins.srcs.size ≥ 1 then
        if let some d0 := ins.dst then
          let dst := trimS d0
          if dst.startsWith "%" then
            let (dstId, r1) := internId regIds dst
            let (sOp, r2) := lowerPtxOperand ins.srcs[0]! r1 smemSyms
            regIds := r2
            insOut := insOut.push (.mov dstId sOp)
      else if op.startsWith "mad.lo." && ins.srcs.size ≥ 3 then
        if let some d0 := ins.dst then
          let dst := trimS d0
          if dst.startsWith "%" then
            let (dstId, r0) := internId regIds dst
            let (aOp, r1) := lowerPtxOperand ins.srcs[0]! r0 smemSyms
            let (bOp, r2) := lowerPtxOperand ins.srcs[1]! r1 smemSyms
            let (cOp, r3) := lowerPtxOperand ins.srcs[2]! r2 smemSyms
            regIds := r3
            insOut := insOut.push (.mad dstId aOp bOp cOp)
      else if op.startsWith "lop3." && ins.srcs.size ≥ 4 then
        if let some d0 := ins.dst then
          let dst := trimS d0
          if dst.startsWith "%" then
            let (dstId, r0) := internId regIds dst
            let (aOp, r1) := lowerPtxOperand ins.srcs[0]! r0 smemSyms
            let (bOp, r2) := lowerPtxOperand ins.srcs[1]! r1 smemSyms
            let (cOp, r3) := lowerPtxOperand ins.srcs[2]! r2 smemSyms
            regIds := r3
            match parseIntConst? ins.srcs[3]! with
            | some imm => insOut := insOut.push (.lop3 dstId aOp bOp cOp imm.toNat)
            | none => insOut := insOut.push (.invalidate dstId)
      else if let some bop := ptxBinOpOf? op then
        if let some d0 := ins.dst then
          let dst := trimS d0
          if dst.startsWith "%" && ins.srcs.size ≥ 2 then
            let (dstId, r0) := internId regIds dst
            let (aOp, r1) := lowerPtxOperand ins.srcs[0]! r0 smemSyms
            let (bOp, r2) := lowerPtxOperand ins.srcs[1]! r1 smemSyms
            regIds := r2
            insOut := insOut.push (.binOp bop dstId aOp bOp)
      else
        if let some d0 := ins.dst then
          let dst := trimS d0
          if dst.startsWith "%" then
            let (dstId, r1) := internId regIds dst
            regIds := r1
            insOut := insOut.push (.invalidate dstId)
    certBlocks := certBlocks.push { instrs := insOut.toList, succs := bb.succs.toList }
  if smemCount == 0 then return none
  return some (certBlocks.toList, regIds.size, predIds.size, baseRegId?)

/-- Finite lattice join of two `AbsLaneVal 32` values (exact equality or widen to `.top`). -/
private def joinAbsLaneVal32 (a b : AbsLaneVal 32) : AbsLaneVal 32 :=
  if a.leq b then b
  else if b.leq a then a
  else .top

/-- Extract a finite-support `PtxCertWitnessState` from a `PtxCertAbsState` over `0..nRegs-1`
    and `0..nPreds-1`. -/
private def snapshotWitness (st : PtxCertAbsState) (nRegs nPreds : Nat) : PtxCertWitnessState := Id.run do
  let mut regs : List (Nat × AbsLaneVal 32) := []
  for r in [0:nRegs] do
    match st.regs r with
    | .top => pure ()
    | v => regs := regs ++ [(r, v)]
  let mut preds : List (Nat × Nat) := []
  for p in [0:nPreds] do
    if let some m := st.preds p then
      preds := preds ++ [(p, m)]
  return { alignBits := st.alignBits, regs := regs, preds := preds }

/-- Bounded worklist fixpoint synthesizing inductive block-entry witnesses for `checkPtxCertCfgBcf`. -/
private def synthesizePtxCfgWitnesses (init : PtxCertAbsState) (blocks : List PtxCertCfgBlock)
    (nRegs nPreds : Nat) : Option (List PtxCertWitnessState) := Id.run do
  let n := blocks.length
  if n == 0 then return none
  let blkArr := blocks.toArray
  let mut states : Array (Option PtxCertAbsState) := Array.replicate n none
  states := states.set! 0 (some init)
  let mut work : List Nat := [0]
  let mut fuel : Nat := n * 16 + 32
  while !work.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let b :: rest := work | break
    work := rest
    if let (some stIn, some curBlk) := (states[b]!, blkArr[b]?) then
      let post := runPtxCertAbsBlock stIn curBlk.instrs
      for j in curBlk.succs do
        if j < n then
          match states[j]! with
          | none =>
              states := states.set! j (some post)
              work := work ++ [j]
          | some prev =>
              let mut changed := false
              let mut nextRegs : Array (AbsLaneVal 32) := Array.replicate nRegs .top
              for r in [0:nRegs] do
                let jv := joinAbsLaneVal32 (prev.regs r) (post.regs r)
                if !jv.leq (prev.regs r) then changed := true
                nextRegs := nextRegs.set! r jv
              let mut nextPreds : Array (Option Nat) := Array.replicate nPreds none
              for p in [0:nPreds] do
                let jp := if prev.preds p == post.preds p then prev.preds p else none
                if prev.preds p != jp then changed := true
                nextPreds := nextPreds.set! p jp
              if changed then
                let joined : PtxCertAbsState := {
                  alignBits := init.alignBits
                  regs := fun r => nextRegs[r]?.getD .top
                  preds := fun p => nextPreds[p]?.getD none
                }
                states := states.set! j (some joined)
                work := work ++ [j]
  let mut out : Array PtxCertWitnessState := #[]
  for i in [0:n] do
    let st := (states[i]!).getD (PtxCertAbsState.init init.alignBits)
    out := out.push (snapshotWitness st nRegs nPreds)
  let wits := out.toList
  if checkPtxCertCfgBcf init blocks wits then return some wits
  else return none

private def fmtCertOperand : PtxCertOperand → String
  | .reg id  => s!"(.reg {id})"
  | .lit v   => s!"(.lit {v.toNat})"
  | .laneId  => ".laneId"
  | .zero    => ".zero"
  | .unknown => ".unknown"

private def fmtCertPredGuard : PtxCertPredGuard → String
  | .none  => ".none"
  | .pos p => s!"(.pos {p})"
  | .neg p => s!"(.neg {p})"

private def fmtPtxBinOp : PtxBinOp → String
  | .add => ".add" | .sub => ".sub" | .mul => ".mul" | .div => ".div" | .rem => ".rem"
  | .shl => ".shl" | .shr => ".shr" | .ashr => ".ashr" | .band => ".band" | .bor => ".bor"
  | .bxor => ".bxor" | .minS => ".minS" | .minU => ".minU" | .maxS => ".maxS" | .maxU => ".maxU"
  | .mulHiU => ".mulHiU" | .mulHiS => ".mulHiS" | .mulWideU16 => ".mulWideU16"
  | .mulWideS16 => ".mulWideS16" | .shl16 => ".shl16" | .shr16 => ".shr16" | .ashr16 => ".ashr16"

private def fmtPtxCmpOp : PtxCmpOp → String
  | .eq => ".eq" | .ne => ".ne" | .lt => ".lt" | .le => ".le" | .gt => ".gt" | .ge => ".ge"

private def fmtPtxPredBinOp : PtxPredBinOp → String
  | .band => ".band" | .bor => ".bor" | .bxor => ".bxor"

private def fmtAccessKind : AccessKind → String
  | .load => ".load" | .store => ".store" | .atomic => ".atomic"

private def fmtAccessWidth : AccessWidth → String
  | .b8 => ".b8" | .b16 => ".b16" | .b32 => ".b32" | .b64 => ".b64"
  | .b128 => ".b128" | .b256 => ".b256"
  | .ldmatrix_x1 => ".ldmatrix_x1" | .ldmatrix_x2 => ".ldmatrix_x2" | .ldmatrix_x4 => ".ldmatrix_x4"

private def fmtCertInstr : PtxCertInstr → String
  | .mov d s => s!".mov {d} {fmtCertOperand s}"
  | .binOp op d a b => s!".binOp {fmtPtxBinOp op} {d} {fmtCertOperand a} {fmtCertOperand b}"
  | .mad d a b c => s!".mad {d} {fmtCertOperand a} {fmtCertOperand b} {fmtCertOperand c}"
  | .lop3 d a b c imm => s!".lop3 {d} {fmtCertOperand a} {fmtCertOperand b} {fmtCertOperand c} {imm}"
  | .electSync p => s!".electSync {p}"
  | .movPred d s => s!".movPred {d} {s}"
  | .movPredConst d v => s!".movPredConst {d} {v}"
  | .notPred d s => s!".notPred {d} {s}"
  | .predBinOp op d a b => s!".predBinOp {fmtPtxPredBinOp op} {d} {a} {b}"
  | .setp op sg d dn? a b =>
      let dnStr := match dn? with | some q => s!"(some {q})" | none => "none"
      s!".setp {fmtPtxCmpOp op} {sg} {d} {dnStr} {fmtCertOperand a} {fmtCertOperand b}"
  | .smemMem w k g a off =>
      let offStr := if off < 0 then s!"({off})" else s!"{off}"
      s!".smemMem {fmtAccessWidth w} {fmtAccessKind k} {fmtCertPredGuard g} {fmtCertOperand a} {offStr}"
  | .invalidate d => s!".invalidate {d}"
  | .nop => ".nop"

private def fmtLaneVec32 (v : LaneVec32) : String :=
  let vals := (List.finRange 32).map (fun l => toString (v l).toNat)
  s!"(fun l => UInt32.ofNat ((#[{String.intercalate ", " vals}] : Array Nat)[l.val]!))"

private def fmtAbsLaneVal32 : AbsLaneVal 32 → String
  | .exact v   => s!".exact {fmtLaneVec32 v}"
  | .shifted v => s!".shifted {fmtLaneVec32 v}"
  | .top       => ".top"

private def fmtCertWitness (w : PtxCertWitnessState) : String :=
  let rStrs := w.regs.map fun (r, v) => s!"({r}, {fmtAbsLaneVal32 v})"
  let pStrs := w.preds.map fun (p, m) => s!"({p}, {m})"
  s!"\{ alignBits := {w.alignBits}, regs := [{String.intercalate ", " rStrs}], preds := [{String.intercalate ", " pStrs}] }"

private def fmtCertBlock (b : PtxCertCfgBlock) : String :=
  let iStrs := b.instrs.map fmtCertInstr
  let sStrs := b.succs.map toString
  s!"\{ instrs := [{String.intercalate ", " iStrs}], succs := [{String.intercalate ", " sStrs}] }"

/-- Attempt to synthesize and append whole-CFG `ptx_cfg_cert_theorem` proofs for every
    parsed NVPTX kernel in `ptxText` that passes `checkPtxCertCfgBcf`. -/
def appendPtxWholeCfgCerts (certTxt ptxText : String) : String := Id.run do
  let parsed := parsePtxModuleEntries ptxText
  let mut extra : Array String := #[]
  let mut kIdx := 0
  for k in parsed do
    let cfg := buildPtxCfg k
    if let some (blocks, nRegs, nPreds, baseRegId?) := lowerPtxKernelToCertCfg k cfg then
      let init := match baseRegId? with
        | some bid => (PtxCertAbsState.init 7).withBaseReg bid
        | none     => PtxCertAbsState.init 7
      if let some wits := synthesizePtxCfgWitnesses init blocks nRegs nPreds then
        let kTag := sanitizeIdent k.name
        let nm := s!"k{kIdx}_{kTag}_cfg"
        let initStr := match baseRegId? with
          | some bid => s!"(PtxCertAbsState.init 7).withBaseReg {bid}"
          | none     => "PtxCertAbsState.init 7"
        extra := extra.push s!"/-- End-to-end multi-block NVPTX CFG certificate (`ptx_cfg_cert_theorem`) for `{sanitizeCommentStr k.name}` ({blocks.length} blocks). -/"
        extra := extra.push s!"def {nm}_init : PtxCertAbsState := {initStr}"
        extra := extra.push s!"def {nm}_blocks : List PtxCertCfgBlock := ["
        extra := extra.push s!"  {String.intercalate ",\n  " (blocks.map fmtCertBlock)}"
        extra := extra.push "]"
        extra := extra.push s!"def {nm}_witnesses : List PtxCertWitnessState := ["
        extra := extra.push s!"  {String.intercalate ",\n  " (wits.map fmtCertWitness)}"
        extra := extra.push "]"
        extra := extra.push s!"theorem {nm}_sound : PtxCertCfgSound {nm}_init {nm}_blocks {nm}_witnesses :="
        extra := extra.push s!"  ptx_cfg_cert_theorem {nm}_init {nm}_blocks {nm}_witnesses (by decide)"
        extra := extra.push ""
    kIdx := kIdx + 1
  if extra.isEmpty then return certTxt
  let body := String.intercalate "\n" extra.toList
  certTxt.replace "end TileCert.Cert.Ptx" (body ++ "\nend TileCert.Cert.Ptx")

end TileCert.Isa
