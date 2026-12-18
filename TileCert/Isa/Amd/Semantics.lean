/-
  TileCert/Isa/Amd/Semantics.lean — Typed AMDGPU ISA AST, exact 64-lane
  wavefront operational semantics, and mechanized soundness theorems.
-/
import Std.Data.HashMap
import TileCert.Hardware.AmdLdsModel
import TileCert.Isa.Common

namespace TileCert.Isa

open TileCert.Hardware

/-! ### 1. Typed AMDGPU ISA AST -/

inductive AmdRegKind where
  | vgpr
  | sgpr
  deriving Repr, BEq, DecidableEq

structure AmdReg where
  kind : AmdRegKind
  idx  : Nat
  deriving Repr, BEq, DecidableEq

inductive AmdOperand where
  | reg (r : AmdReg)
  | lit (v : UInt32)
  | execHalf  -- `exec_lo` / `exec_hi` (0xFFFFFFFF for full exec)
  | unknown
  deriving Repr, BEq, DecidableEq

inductive AmdBinOp where
  | lshl | lshlrev | lshr | lshrrev
  | band | bor | bxor
  | add | sub | subrev | mul
  | minU | minS | maxU | maxS | mulHiU | mulHiS
  | ashr | ashrrev | bcnt | bfrev | clz | ctz | bnot | absS
  deriving Repr, BEq, DecidableEq

inductive AmdTriOp where
  | lshlAdd | addLshl | lshlOr | andOr | or3 | add3 | mad | bfi | bfe
  | alignbit | perm | med3U | med3S | addc
  deriving Repr, BEq, DecidableEq

inductive AmdShuffleOp where
  | dsSwizzle (imm : Nat)            -- ds_swizzle_b32 vdst, vsrc offset:imm
  | dsBpermute (off : Nat)           -- ds_bpermute_b32 vdst, vaddr, vsrc [offset:off]
  | readlane (laneIdx? : Option Nat) -- v_readlane_b32 sdst, vsrc, laneIdx
  | permlane16 (x16 : Bool)          -- v_permlane16_b32 / v_permlanex16_b32
  deriving Repr, BEq, DecidableEq

inductive AmdCmpOp where
  | eq | ne | lt | le | gt | ge
  deriving Repr, BEq, DecidableEq

inductive AmdMaskBinOp where
  | band | bor | bxor | bandn2
  deriving Repr, BEq, DecidableEq

structure AmdRegRange where
  kind : AmdRegKind
  lo   : Nat
  hi   : Nat
  deriving Repr, BEq, DecidableEq

inductive AmdInstr where
  | label (name : String)
  | branch (target : String)
  | mfma
  | scratch (isLoad : Bool) (dstInv? : Option AmdRegRange)
  | bufferLoadLds
  | mbcntLo (dst : AmdReg)
  | mbcntHi (dst : AmdReg) (src2 : AmdOperand)
  | mov (dst : AmdReg) (src : AmdOperand)
  | readfirstlane (dst : AmdReg) (src : AmdOperand)
  | laneShuffle (op : AmdShuffleOp) (dst : AmdReg) (src : AmdOperand)
                (idx : AmdOperand) (idx2 : AmdOperand := .unknown)
  | permlaneSwap (is32 : Bool) (dst src : AmdReg)
  | binOp (op : AmdBinOp) (dst : AmdReg) (a b : AmdOperand)
  | triOp (op : AmdTriOp) (dst : AmdReg) (a b c : AmdOperand)
  | cmp (isCmpx : Bool) (op : AmdCmpOp) (signed : Bool) (dstMask : String) (a b : AmdOperand)
  | movMask64 (dst src : String)
  | movExecHalf (isHi : Bool) (val : UInt32)
  | saveExecAnd (saveDst predSrc : String)
  | notMask64 (dst src : String)
  | maskBinOp (op : AmdMaskBinOp) (dst a b : String)
  | dsMem (opcode : String) (width : AmdLdsWidth) (kind : AccessKind)
          (addr : AmdOperand) (offsets : List Nat) (dstInv? : Option AmdRegRange)
  | globalMem (opcode : String) (bytes : Nat) (isStore : Bool)
              (addr : AmdOperand) (offset : Nat) (dstInv? : Option AmdRegRange)
  | invalidate (rng : AmdRegRange)
  | nop
  deriving Repr, BEq, Inhabited

/-! ### 2. Exact 64-Lane Wavefront Operational Semantics -/

abbrev LaneVec64 := Fin 64 → UInt32

def laneVecConst (v : UInt32) : LaneVec64 := fun _ => v
def laneVecId : LaneVec64 := fun l => UInt32.ofNat l.val

structure AmdWaveState where
  vregs     : Nat → Option LaneVec64
  sregs     : Nat → Option LaneVec64
  execMask  : Nat
  savedExec : List (String × Nat)
  sgprMasks : List (String × Nat)

def AmdWaveState.init : AmdWaveState := {
  vregs := fun i =>
    if i == 0 then some laneVecId
    else if i == 1 || i == 2 then some (laneVecConst 0)
    else none
  sregs := fun _ => none
  execMask := fullWaveMask64
  savedExec := []
  sgprMasks := []
}

@[inline] def AmdWaveState.getReg (st : AmdWaveState) (r : AmdReg) : Option LaneVec64 :=
  match r.kind with
  | .vgpr => st.vregs r.idx
  | .sgpr => st.sregs r.idx

@[inline] def AmdWaveState.setReg (st : AmdWaveState) (r : AmdReg) (v : Option LaneVec64) : AmdWaveState :=
  match r.kind with
  | .vgpr => { st with vregs := fun i => if i == r.idx then v else st.vregs i }
  | .sgpr => { st with sregs := fun i => if i == r.idx then v else st.sregs i }

@[inline] def AmdWaveState.invRange (st : AmdWaveState) (rng : AmdRegRange) : AmdWaveState :=
  match rng.kind with
  | .vgpr => { st with vregs := fun i => if rng.lo ≤ i && i ≤ rng.hi then none else st.vregs i }
  | .sgpr => { st with sregs := fun i => if rng.lo ≤ i && i ≤ rng.hi then none else st.sregs i }

@[inline] def AmdWaveState.evalOperand (st : AmdWaveState) : AmdOperand → Option LaneVec64
  | .reg r    => st.getReg r
  | .lit v    => some (laneVecConst v)
  | .execHalf => some (laneVecConst 0xFFFFFFFF)
  | .unknown  => none

def alistGet (xs : List (String × Nat)) (k : String) : Option Nat :=
  match xs with
  | [] => none
  | (k', v) :: rest => if k == k' then some v else alistGet rest k

def alistSet (xs : List (String × Nat)) (k : String) (v : Nat) : List (String × Nat) :=
  (k, v) :: xs.filter (fun p => p.1 != k)

def alistErase (xs : List (String × Nat)) (k : String) : List (String × Nat) :=
  xs.filter (fun p => p.1 != k)

@[inline] def hasSubstr (s sub : String) : Bool := fastHasSub s sub
@[inline] def parseNatHexOrDec? (s : String) : Option Nat := parseNatHexDec? s

def parseLit64? (s : String) : Option Nat :=
  let t := trimStr s
  if t == "-1" then some fullWaveMask64
  else parseNatHexOrDec? t

def AmdWaveState.lookupMask64 (st : AmdWaveState) (tok : String) : Option Nat :=
  let t := trimStr tok
  if t == "exec" then some st.execMask
  else match alistGet st.sgprMasks t with
  | some m => some m
  | none =>
      match alistGet st.savedExec t with
      | some m => some m
      | none => (parseLit64? t).map (fun m => m &&& fullWaveMask64)

@[inline] def u32ToI32 (x : UInt32) : Int := toSigned32 x

@[inline] def mulHiS32 (a b : UInt32) : UInt32 :=
  let prod : Int := u32ToI32 a * u32ToI32 b
  let u64 : Nat :=
    if prod < 0 then (prod + (0x100000000 : Int) * (0x100000000 : Int)).toNat
    else prod.toNat
  UInt32.ofNat (u64 >>> 32)

@[inline] def ashr32 (a sh : UInt32) : UInt32 :=
  let s := (sh &&& 31).toNat
  let lo := a.toNat >>> s
  if a.toNat ≥ 0x80000000 ∧ s > 0 then
    let signMask := (0xFFFFFFFF <<< (32 - s)) &&& 0xFFFFFFFF
    UInt32.ofNat (lo ||| signMask)
  else
    UInt32.ofNat lo

@[inline] def bfrev32 (a : UInt32) : UInt32 :=
  let an := a.toNat
  let res := (List.range 32).foldl (fun acc i =>
    if an.testBit i then acc ||| (1 <<< (31 - i)) else acc) 0
  UInt32.ofNat res

def clz32Aux (n : Nat) : Nat → UInt32
  | 0     => 0xFFFFFFFF
  | k + 1 => if n.testBit k then UInt32.ofNat (31 - k) else clz32Aux n k

@[inline] def clz32 (a : UInt32) : UInt32 :=
  clz32Aux a.toNat 32

def ctz32Aux (n : Nat) : Nat → UInt32
  | 0     => 0xFFFFFFFF
  | k + 1 =>
      let bit := 31 - k
      if n.testBit bit then UInt32.ofNat bit else ctz32Aux n k

@[inline] def ctz32 (a : UInt32) : UInt32 :=
  ctz32Aux a.toNat 32

@[inline] def permByte (a b : Nat) (sel : Nat) : Nat :=
  if sel < 4 then (b >>> (8 * sel)) &&& 0xFF
  else if sel < 8 then (a >>> (8 * (sel - 4))) &&& 0xFF
  else if sel == 8 then 0x00
  else if sel == 9 then if b.testBit 15 then 0xFF else 0x00
  else if sel == 10 then if b.testBit 31 then 0xFF else 0x00
  else if sel == 11 then if a.testBit 15 then 0xFF else 0x00
  else if sel == 12 then if a.testBit 31 then 0xFF else 0x00
  else 0xFF

@[inline] def evalPermB32 (a b c : UInt32) : UInt32 :=
  let an := a.toNat
  let bn := b.toNat
  let cn := c.toNat
  let r0 := permByte an bn (cn &&& 0xFF)
  let r1 := permByte an bn ((cn >>> 8) &&& 0xFF)
  let r2 := permByte an bn ((cn >>> 16) &&& 0xFF)
  let r3 := permByte an bn ((cn >>> 24) &&& 0xFF)
  UInt32.ofNat (r0 ||| (r1 <<< 8) ||| (r2 <<< 16) ||| (r3 <<< 24))

@[inline] def evalAmdBinOp (op : AmdBinOp) (a b : UInt32) : UInt32 :=
  match op with
  | .lshl    => a <<< (b &&& 31)
  | .lshlrev => b <<< (a &&& 31)
  | .lshr    => a >>> (b &&& 31)
  | .lshrrev => b >>> (a &&& 31)
  | .band    => a &&& b
  | .bor     => a ||| b
  | .bxor    => a ^^^ b
  | .add     => a + b
  | .sub     => a - b
  | .subrev  => b - a
  | .mul     => a * b
  | .minU    => if a ≤ b then a else b
  | .minS    => if u32ToI32 a ≤ u32ToI32 b then a else b
  | .maxU    => if a ≥ b then a else b
  | .maxS    => if u32ToI32 a ≥ u32ToI32 b then a else b
  | .mulHiU  => UInt32.ofNat ((a.toNat * b.toNat) >>> 32)
  | .mulHiS  => mulHiS32 a b
  | .ashr    => ashr32 a b
  | .ashrrev => ashr32 b a
  | .bcnt    => UInt32.ofNat (popcount32 a.toNat) + b
  | .bfrev   => bfrev32 a
  | .clz     => clz32 a
  | .ctz     => ctz32 a
  | .bnot    => a ^^^ 0xFFFFFFFF
  | .absS    => if a.toNat ≥ 0x80000000 then (0 : UInt32) - a else a

@[inline] def evalAmdTriOp (op : AmdTriOp) (a b c : UInt32) : UInt32 :=
  match op with
  | .lshlAdd => (a <<< (b &&& 31)) + c
  | .addLshl => (a + b) <<< (c &&& 31)
  | .lshlOr  => (a <<< (b &&& 31)) ||| c
  | .andOr   => (a &&& b) ||| c
  | .or3     => a ||| b ||| c
  | .add3    => a + b + c
  | .mad     => a * b + c
  | .bfi     => (a &&& b) ||| ((~~~a) &&& c)
  | .bfe     =>
      let sh := (b &&& 31).toNat
      let wd := (c &&& 31).toNat
      let mask : Nat := (1 <<< wd) - 1
      UInt32.ofNat ((a.toNat >>> sh) &&& mask)
  | .alignbit =>
      UInt32.ofNat ((((a.toNat <<< 32) ||| b.toNat) >>> (c.toNat &&& 31)) &&& 0xFFFFFFFF)
  | .perm => evalPermB32 a b c
  | .med3U =>
      let mn := if a ≤ b then a else b
      let mx := if a ≥ b then a else b
      let m2 := if mx ≤ c then mx else c
      if mn ≥ m2 then mn else m2
  | .med3S =>
      let mn := if u32ToI32 a ≤ u32ToI32 b then a else b
      let mx := if u32ToI32 a ≥ u32ToI32 b then a else b
      let m2 := if u32ToI32 mx ≤ u32ToI32 c then mx else c
      if u32ToI32 mn ≥ u32ToI32 m2 then mn else m2
  | .addc => a + b + (c &&& 1)

/-- Exact 64-lane wave-level shuffle semantics (`ds_swizzle_b32`, `ds_bpermute_b32`,
    `v_readlane_b32`, `v_permlane16_b32`, `v_permlanex16_b32`). -/
def evalAmdShuffle (op : AmdShuffleOp) (vsrc : LaneVec64)
    (vidx? : Option LaneVec64) (vidx2? : Option LaneVec64 := none) : Option LaneVec64 :=
  match op with
  | .dsSwizzle imm =>
      some fun l =>
        let ln := l.val
        let srcLane :=
          if (imm &&& 0x8000) != 0 then
            (ln &&& 60) ||| ((imm >>> (2 * (ln % 4))) &&& 3)
          else
            let andM := imm &&& 0x1F
            let orM  := (imm >>> 5) &&& 0x1F
            let xorM := (imm >>> 10) &&& 0x1F
            (ln &&& 32) ||| ((((ln % 32) &&& andM) ||| orM) ^^^ xorM)
        vsrc ⟨srcLane % 64, Nat.mod_lt srcLane (by decide)⟩
  | .dsBpermute off =>
      match vidx? with
      | none => none
      | some vi =>
          some fun l =>
            let srcLane := ((vi l).toNat + off) / 4
            vsrc ⟨srcLane % 64, Nat.mod_lt srcLane (by decide)⟩
  | .readlane laneIdx? =>
      match laneIdx? with
      | some k =>
          some (laneVecConst (vsrc ⟨k % 64, Nat.mod_lt k (by decide)⟩))
      | none =>
          match vidx? with
          | none => none
          | some vi =>
              let k := (vi ⟨0, by decide⟩).toNat
              some (laneVecConst (vsrc ⟨k % 64, Nat.mod_lt k (by decide)⟩))
  | .permlane16 x16 =>
      match vidx?, vidx2? with
      | some vs0, some vs1 =>
          let s0 := (vs0 ⟨0, by decide⟩).toNat
          let s1 := (vs1 ⟨0, by decide⟩).toNat
          some fun l =>
            let ln := l.val
            let row := ln % 16
            let nibble :=
              if row < 8 then (s0 >>> (4 * row)) &&& 0xF
              else (s1 >>> (4 * (row - 8))) &&& 0xF
            let halfBase := (ln &&& 48) ^^^ (if x16 then 16 else 0)
            let srcLane := halfBase + nibble
            vsrc ⟨srcLane % 64, Nat.mod_lt srcLane (by decide)⟩
      | _, _ => none

/-- Array-backed 64-lane wave-level shuffle semantics (exact parity with `evalAmdShuffle`). -/
def evalAmdShuffleArr (op : AmdShuffleOp) (vsrc : Array UInt32)
    (vidx? : Option (Array UInt32)) (vidx2? : Option (Array UInt32) := none) : Option (Array UInt32) :=
  if vsrc.size < 64 then none
  else match op with
  | .dsSwizzle imm =>
      some ((Array.range 64).map fun ln =>
        let srcLane :=
          if (imm &&& 0x8000) != 0 then
            (ln &&& 60) ||| ((imm >>> (2 * (ln % 4))) &&& 3)
          else
            let andM := imm &&& 0x1F
            let orM  := (imm >>> 5) &&& 0x1F
            let xorM := (imm >>> 10) &&& 0x1F
            (ln &&& 32) ||| ((((ln % 32) &&& andM) ||| orM) ^^^ xorM)
        vsrc[srcLane % 64]!)
  | .dsBpermute off =>
      match vidx? with
      | none => none
      | some vi =>
          if vi.size < 64 then none
          else some ((Array.range 64).map fun ln =>
            let srcLane := (vi[ln]!.toNat + off) / 4 % 64
            vsrc[srcLane]!)
  | .readlane laneIdx? =>
      match laneIdx? with
      | some k => some (Array.replicate 64 vsrc[k % 64]!)
      | none =>
          match vidx? with
          | none => none
          | some vi =>
              if vi.size == 0 then none
              else some (Array.replicate 64 vsrc[vi[0]!.toNat % 64]!)
  | .permlane16 x16 =>
      match vidx?, vidx2? with
      | some vs0, some vs1 =>
          if vs0.size == 0 || vs1.size == 0 then none
          else
            let s0 := vs0[0]!.toNat
            let s1 := vs1[0]!.toNat
            some ((Array.range 64).map fun ln =>
              let row := ln % 16
              let nibble :=
                if row < 8 then (s0 >>> (4 * row)) &&& 0xF
                else (s1 >>> (4 * (row - 8))) &&& 0xF
              let halfBase := (ln &&& 48) ^^^ (if x16 then 16 else 0)
              vsrc[(halfBase + nibble) % 64]!)
      | _, _ => none

@[inline] def evalCmpLane (op : AmdCmpOp) (signed : Bool) (a b : UInt32) : Bool :=
  if signed then
    let sa : Int := if a.toNat ≥ 0x80000000 then Int.ofNat a.toNat - 0x100000000 else Int.ofNat a.toNat
    let sb : Int := if b.toNat ≥ 0x80000000 then Int.ofNat b.toNat - 0x100000000 else Int.ofNat b.toNat
    match op with
    | .eq => sa == sb | .ne => sa != sb | .lt => sa < sb
    | .le => sa ≤ sb  | .gt => sa > sb  | .ge => sa ≥ sb
  else
    match op with
    | .eq => a == b | .ne => a != b | .lt => a < b
    | .le => a ≤ b  | .gt => a > b  | .ge => a ≥ b

def evalCmpMask64 (op : AmdCmpOp) (signed : Bool) (a b : LaneVec64) : Nat :=
  (List.finRange 64).foldl (fun acc l =>
    if evalCmpLane op signed (a l) (b l) then acc ||| (1 <<< l.val) else acc) 0

/-- Exact CDNA4 (`gfx950` / MI350X / MI355X) `v_permlane16_swap_b32` / `v_permlane32_swap_b32`
    bidirectional lane-swap semantics between `vdst` and `vsrc0`. -/
def evalPermlaneSwap (is32 : Bool) (vd vs : LaneVec64) : LaneVec64 × LaneVec64 :=
  if is32 then
    (fun l => if h : l.val ≥ 32 then vs ⟨l.val - 32, by omega⟩ else vd l,
     fun l => if h : l.val < 32 then vd ⟨l.val + 32, by omega⟩ else vs l)
  else
    (fun l => if h : (l.val / 16) % 2 = 1 then vs ⟨l.val - 16, by omega⟩ else vd l,
     fun l => if h : (l.val / 16) % 2 = 0 then vd ⟨l.val + 16, by omega⟩ else vs l)

def evalPermlaneSwapArr (is32 : Bool) (vd vs : Array UInt32) : Array UInt32 × Array UInt32 :=
  if is32 then
    ((Array.range 64).map (fun i => if i ≥ 32 then vs[i - 32]! else vd[i]!),
     (Array.range 64).map (fun i => if i < 32 then vd[i + 32]! else vs[i]!))
  else
    ((Array.range 64).map (fun i => if (i / 16) % 2 == 1 then vs[i - 16]! else vd[i]!),
     (Array.range 64).map (fun i => if (i / 16) % 2 == 0 then vd[i + 16]! else vs[i]!))

/-- Single-step 64-lane operational semantics for one AMDGPU instruction. -/

def stepAmdInstr (st : AmdWaveState) (ins : AmdInstr) : AmdWaveState :=
  match ins with
  | .label _ | .branch _ | .mfma | .bufferLoadLds | .nop => st
  | .scratch isLoad dstInv? =>
      if isLoad then match dstInv? with | some rng => st.invRange rng | none => st
      else st
  | .mbcntLo dst =>
      st.setReg dst (some fun l => UInt32.ofNat (min l.val 32))
  | .mbcntHi dst src2 =>
      match st.evalOperand src2 with
      | some v2 => st.setReg dst (some fun l => v2 l + UInt32.ofNat (l.val - 32))
      | none    => st.setReg dst (some laneVecId)
  | .mov dst src =>
      st.setReg dst (st.evalOperand src)
  | .readfirstlane dst src =>
      match st.evalOperand src with
      | some v => st.setReg dst (some (laneVecConst (v ⟨0, by decide⟩)))
      | none   => st.setReg dst none
  | .laneShuffle op dst src idx idx2 =>
      match st.evalOperand src with
      | some vs =>
          st.setReg dst (evalAmdShuffle op vs (st.evalOperand idx) (st.evalOperand idx2))
      | none => st.setReg dst none
  | .permlaneSwap is32 dst src =>
      match st.evalOperand (.reg dst), st.evalOperand (.reg src) with
      | some vd, some vs =>
          let (vd', vs') := evalPermlaneSwap is32 vd vs
          (st.setReg dst (some vd')).setReg src (some vs')
      | _, _ => (st.setReg dst none).setReg src none
  | .binOp op dst a b =>
      match st.evalOperand a, st.evalOperand b with
      | some va, some vb => st.setReg dst (some fun l => evalAmdBinOp op (va l) (vb l))
      | _, _             => st.setReg dst none
  | .triOp op dst a b c =>
      match st.evalOperand a, st.evalOperand b, st.evalOperand c with
      | some va, some vb, some vc =>
          st.setReg dst (some fun l => evalAmdTriOp op (va l) (vb l) (vc l))
      | _, _, _ => st.setReg dst none
  | .cmp isCmpx op signed dstMask a b =>
      match st.evalOperand a, st.evalOperand b with
      | some va, some vb =>
          let m := evalCmpMask64 op signed va vb
          if isCmpx then
            let st1 := { st with execMask := st.execMask &&& m }
            if dstMask != "exec" then { st1 with sgprMasks := alistSet st1.sgprMasks dstMask m } else st1
          else
            { st with sgprMasks := alistSet st.sgprMasks dstMask m }
      | _, _ =>
          if dstMask != "exec" then { st with sgprMasks := alistErase st.sgprMasks dstMask } else st
  | .movMask64 dst src =>
      let d := dst.trimAscii.toString
      let s := src.trimAscii.toString
      if s == "exec" then
        { st with
          savedExec := alistSet st.savedExec d st.execMask
          sgprMasks := alistSet st.sgprMasks d st.execMask }
      else if d == "exec" then
        let newE := (st.lookupMask64 s).getD fullWaveMask64
        { st with execMask := newE }
      else
        match st.lookupMask64 s with
        | some m => { st with sgprMasks := alistSet st.sgprMasks d m }
        | none   => { st with sgprMasks := alistErase st.sgprMasks d }
  | .movExecHalf isHi val =>
      let lo32 := st.execMask &&& 0xFFFFFFFF
      let hi32 := (st.execMask >>> 32) &&& 0xFFFFFFFF
      let newE := if isHi then lo32 ||| (val.toNat <<< 32) else val.toNat ||| (hi32 <<< 32)
      { st with execMask := newE }
  | .saveExecAnd saveDst predSrc =>
      let sd := saveDst.trimAscii.toString
      let st1 := { st with
        savedExec := alistSet st.savedExec sd st.execMask
        sgprMasks := alistSet st.sgprMasks sd st.execMask }
      match st1.lookupMask64 predSrc with
      | some pm => { st1 with execMask := st1.execMask &&& pm }
      | none    => st1
  | .notMask64 dst src =>
      let d := dst.trimAscii.toString
      match st.lookupMask64 src with
      | some v0 =>
          let res := (fullWaveMask64 ^^^ (v0 &&& fullWaveMask64))
          if d == "exec" then { st with execMask := res }
          else { st with sgprMasks := alistSet st.sgprMasks d res }
      | none =>
          if d != "exec" then { st with sgprMasks := alistErase st.sgprMasks d } else st
  | .maskBinOp op dst a b =>
      let d := dst.trimAscii.toString
      match st.lookupMask64 a, st.lookupMask64 b with
      | some v0, some v1 =>
          let res := match op with
            | .band   => (v0 &&& v1) &&& fullWaveMask64
            | .bor    => (v0 ||| v1) &&& fullWaveMask64
            | .bxor   => (v0 ^^^ v1) &&& fullWaveMask64
            | .bandn2 => (v0 &&& (fullWaveMask64 ^^^ (v1 &&& fullWaveMask64))) &&& fullWaveMask64
          if d == "exec" then { st with execMask := res }
          else { st with sgprMasks := alistSet st.sgprMasks d res }
      | _, _ =>
          if d == "exec" && op == .bor then
            let e1 := match alistGet st.savedExec a.trimAscii.toString with | some m => st.execMask ||| m | none => st.execMask
            let e2 := match alistGet st.savedExec b.trimAscii.toString with | some m => e1 ||| m | none => e1
            { st with execMask := e2 }
          else if d != "exec" then
            { st with sgprMasks := alistErase st.sgprMasks d }
          else st
  | .dsMem _ _ kind _ _ dstInv? =>
      match kind, dstInv? with
      | .load, some rng | .atomic, some rng => st.invRange rng
      | _, _ => st
  | .globalMem _ _ isStore _ _ dstInv? =>
      if !isStore then match dstInv? with | some rng => st.invRange rng | none => st
      else st
  | .invalidate rng => st.invRange rng

/-! ### 3. Mechanized Soundness Theorems (Verified Operational Semantics → `MaskedAmdLdsConflictFree`) -/

/-- Exact byte address function for an LDS instruction site with immediate offset `off`. -/
@[inline] def amdSiteAddrFn (va : LaneVec64) (off : Nat) : Fin 64 → Nat :=
  fun l => ((va l).toNat + off) % (2 ^ 32)

/-- Verified site-level bank-conflict check directly backed by `checkMaskedAmdLdsConflictFree`. -/
def checkAmdSiteBcf (arch : AmdGpuArch) (kind : AccessKind) (w : AmdLdsWidth)
    (st : AmdWaveState) (va : LaneVec64) (off : Nat) : Bool :=
  checkMaskedAmdLdsConflictFree arch kind w st.execMask (amdSiteAddrFn va off)

/-- **Soundness & Completeness of `checkAmdSiteBcf`:**
    A `true` verdict from the ISA site auditor holds iff the 64-lane address vector under the
    machine's current `EXEC` mask satisfies the formal `MaskedAmdLdsConflictFree` specification. -/
theorem checkAmdSiteBcf_eq_true_iff (arch : AmdGpuArch) (kind : AccessKind) (w : AmdLdsWidth)
    (st : AmdWaveState) (va : LaneVec64) (off : Nat) :
    checkAmdSiteBcf arch kind w st va off = true ↔
      MaskedAmdLdsConflictFree arch kind w st.execMask (amdSiteAddrFn va off) :=
  checkMaskedAmdLdsConflictFree_eq_true_iff arch kind w st.execMask (amdSiteAddrFn va off)

/-- **Fast-Checker Equivalence for AMDGPU Sites:**
    The `O(lanes × words)` runtime `fastMaskedAmdLdsStats` used by `auditAmdKernelLines` agrees
    bit-for-bit with `checkAmdSiteBcf` (and thus with `MaskedAmdLdsConflictFree`). -/
theorem checkAmdSiteBcf_eq_fastStats (arch : AmdGpuArch) (kind : AccessKind) (w : AmdLdsWidth)
    (st : AmdWaveState) (va : LaneVec64) (off : Nat) :
    checkAmdSiteBcf arch kind w st va off =
      (fastMaskedAmdLdsStats arch kind w st.execMask (amdSiteAddrFn va off)).1 := by
  apply Bool.eq_iff_iff.mpr
  rw [checkAmdSiteBcf_eq_true_iff, fastMaskedAmdLdsStats_bcf_iff]

/-- **Monotonicity of `s_and_saveexec_b64`:**
    Executing `s_and_saveexec_b64` never activates a previously inactive lane. -/
theorem saveExecAnd_exec_subset (st : AmdWaveState) (saveDst predSrc : String) (l : Fin 64) :
    laneActive64 (stepAmdInstr st (.saveExecAnd saveDst predSrc)).execMask l = true →
    laneActive64 st.execMask l = true := by
  intro h
  unfold stepAmdInstr at h
  dsimp only at h
  cases hlk : (AmdWaveState.lookupMask64
      { vregs := st.vregs, sregs := st.sregs, execMask := st.execMask,
        savedExec := alistSet st.savedExec saveDst.trimAscii.toString st.execMask,
        sgprMasks := alistSet st.sgprMasks saveDst.trimAscii.toString st.execMask } predSrc) with
  | none =>
      rw [hlk] at h
      exact h
  | some pm =>
      rw [hlk] at h
      unfold laneActive64 at h ⊢
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      exact h.1

/-- **Branch Preservation Theorem:**
    Any LDS access that is conflict-free under `st.execMask` remains provably conflict-free
    after narrowing `EXEC` via `s_and_saveexec_b64`. -/
theorem saveExecAnd_preserves_bcf (arch : AmdGpuArch) (kind : AccessKind) (w : AmdLdsWidth)
    (st : AmdWaveState) (saveDst predSrc : String) (addr : Fin 64 → Nat)
    (hbcf : MaskedAmdLdsConflictFree arch kind w st.execMask addr) :
    MaskedAmdLdsConflictFree arch kind w (stepAmdInstr st (.saveExecAnd saveDst predSrc)).execMask addr :=
  maskedAmdLdsConflictFree_mono arch kind w _ st.execMask addr
    (fun l hl => saveExecAnd_exec_subset st saveDst predSrc l hl) hbcf

/-- **Single-Lane Guard Theorem (`if (lane == c)`):**
    Whenever `EXEC` has been restricted to a single lane `1 <<< c` (e.g., via `v_cmp_eq_u32`
    + `s_and_saveexec_b64`), any subsequent `ds_read` or `ds_write` is provably
    bank-conflict-free under `checkAmdSiteBcf`. -/
theorem singleLane_exec_site_bcf (arch : AmdGpuArch) (kind : AccessKind) (w : AmdLdsWidth)
    (st : AmdWaveState) (c : Fin 64) (va : LaneVec64) (off : Nat)
    (hexec : st.execMask = 1 <<< c.val) :
    checkAmdSiteBcf arch kind w st va off = true := by
  rw [checkAmdSiteBcf_eq_true_iff, hexec]
  exact maskedAmdLdsConflictFree_single_lane arch kind w c (amdSiteAddrFn va off)

/-- Verified site-level bank-conflict check for dual-offset `ds_read2*`/`ds_write2*`. -/
def checkAmdDualSiteBcf (arch : AmdGpuArch) (kind : AccessKind) (w : AmdLdsWidth)
    (st : AmdWaveState) (va : LaneVec64) (off0 off1 : Nat) : Bool :=
  (fastMaskedAmdDualLdsStats arch kind w st.execMask (amdSiteAddrFn va off0) (amdSiteAddrFn va off1)).1

theorem checkAmdDualSiteBcf_eq_true_iff (arch : AmdGpuArch) (kind : AccessKind) (w : AmdLdsWidth)
    (st : AmdWaveState) (va : LaneVec64) (off0 off1 : Nat) :
    checkAmdDualSiteBcf arch kind w st va off0 off1 = true ↔
      MaskedAmdDualLdsConflictFree arch kind w st.execMask (amdSiteAddrFn va off0) (amdSiteAddrFn va off1) :=
  fastMaskedAmdDualLdsStats_bcf_iff arch kind w st.execMask (amdSiteAddrFn va off0) (amdSiteAddrFn va off1)

/-- **Whole-Program Soundness Spec (`AllSlicedSitesBcf`):**
    Inductively asserts that every sliced `dsMem` instruction reached during symbolic/concrete
    execution of `prog` from state `st` satisfies `MaskedAmdLdsConflictFree` (for single-offset
    `ds_read`/`ds_write`) or `MaskedAmdDualLdsConflictFree` (for dual-offset `ds_read2`/`ds_write2`). -/
def AllSlicedSitesBcf (arch : AmdGpuArch) : AmdWaveState → List AmdInstr → Prop
  | _, [] => True
  | st, ins :: rest =>
      (match ins with
       | .dsMem _ w kind addrOp offs _ =>
           match st.evalOperand addrOp with
           | some va =>
               match offs with
               | [o0, o1] => MaskedAmdDualLdsConflictFree arch kind w st.execMask
                               (amdSiteAddrFn va o0) (amdSiteAddrFn va o1)
               | _ => ∀ off ∈ offs, MaskedAmdLdsConflictFree arch kind w st.execMask (amdSiteAddrFn va off)
           | none => True
       | _ => True) ∧
      AllSlicedSitesBcf arch (stepAmdInstr st ins) rest

/-- Executable whole-program checker corresponding directly to `AllSlicedSitesBcf`. -/
def checkAllSlicedSitesBcf (arch : AmdGpuArch) : AmdWaveState → List AmdInstr → Bool
  | _, [] => true
  | st, ins :: rest =>
      let okHere :=
        match ins with
        | .dsMem _ w kind addrOp offs _ =>
            match st.evalOperand addrOp with
            | some va =>
                match offs with
                | [o0, o1] => checkAmdDualSiteBcf arch kind w st va o0 o1
                | _ => offs.all fun off => checkAmdSiteBcf arch kind w st va off
            | none => true
        | _ => true
      okHere && checkAllSlicedSitesBcf arch (stepAmdInstr st ins) rest

/-- **End-to-End Whole-Program Soundness & Completeness Theorem:**
    `checkAllSlicedSitesBcf arch st prog = true` iff EVERY sliced LDS load/store site in `prog`
    provably satisfies `MaskedAmdLdsConflictFree` (or `MaskedAmdDualLdsConflictFree` for dual-offset
    `ds_read2*`/`ds_write2*`) under the exact 64-lane AMDGPU semantics. -/
theorem checkAllSlicedSitesBcf_eq_true_iff (arch : AmdGpuArch) (st : AmdWaveState)
    (prog : List AmdInstr) :
    checkAllSlicedSitesBcf arch st prog = true ↔ AllSlicedSitesBcf arch st prog := by
  induction prog generalizing st with
  | nil => simp [checkAllSlicedSitesBcf, AllSlicedSitesBcf]
  | cons ins rest ih =>
      simp only [checkAllSlicedSitesBcf, AllSlicedSitesBcf, Bool.and_eq_true]
      rw [ih (stepAmdInstr st ins)]
      apply and_congr_left
      intro _
      cases ins with
      | dsMem op w kind addrOp offs dstInv? =>
          cases h : st.evalOperand addrOp with
          | none => simp [h]
          | some va =>
              simp only [h]
              match offs with
              | [o0, o1] =>
                  exact checkAmdDualSiteBcf_eq_true_iff arch kind w st va o0 o1
              | [] =>
                  simp
              | [o0] =>
                  simp only [List.all_cons, List.all_nil, Bool.and_true, List.mem_singleton, forall_eq]
                  exact checkAmdSiteBcf_eq_true_iff arch kind w st va o0
              | o0 :: o1 :: o2 :: tail =>
                  simp only [List.all_eq_true]
                  constructor
                  · intro hall off hoff
                    exact (checkAmdSiteBcf_eq_true_iff arch kind w st va off).mp (hall off hoff)
                  · intro hall off hoff
                    exact (checkAmdSiteBcf_eq_true_iff arch kind w st va off).mpr (hall off hoff)
      | _ => simp


end TileCert.Isa
