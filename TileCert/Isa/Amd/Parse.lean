/-
  TileCert/Isa/Amd/Parse.lean — Native AMDGPU assembly and llvm-objdump parser.
-/
import TileCert.Isa.Amd.Semantics

namespace TileCert.Isa

open TileCert.Hardware

/-! ### 4. Native Compiled AMDGPU Assembly / Disassembly Parser & Fast Auditor -/

@[inline] def isHexByte (b : UInt8) : Bool :=
  ('0'.toUInt8 ≤ b && b ≤ '9'.toUInt8) ||
  ('a'.toUInt8 ≤ b && b ≤ 'f'.toUInt8) ||
  ('A'.toUInt8 ≤ b && b ≤ 'F'.toUInt8)

def stripCommentsAndObjdump (line : String) : String := Id.run do
  let n := line.utf8ByteSize
  let mut hi := n
  let mut i := 0
  while i < n do
    let b := fastByteAt line i
    if b == ';'.toUInt8 then
      hi := i
      break
    if b == '/'.toUInt8 && i + 1 < n && fastByteAt line (i + 1) == '/'.toUInt8 then
      hi := i
      break
    i := i + 1
  -- Trim [0, hi)
  let mut lo := 0
  while lo < hi && isAsciiWs (fastByteAt line lo) do
    lo := lo + 1
  while hi > lo && isAsciiWs (fastByteAt line (hi - 1)) do
    hi := hi - 1
  if lo ≥ hi then return ""
  -- Strip `llvm-objdump` hex address prefix like `00001234: ...`
  let mut j := lo
  let mut allHex := true
  while j < hi do
    let b := fastByteAt line j
    if b == ':'.toUInt8 then
      if j > lo && allHex && j + 1 < hi && isAsciiWs (fastByteAt line (j + 1)) then
        return fastTrimSlice line (j + 1) hi
      break
    if !isHexByte b then
      allHex := false
      break
    j := j + 1
  return fastSlice line lo hi

@[inline] def splitOperands (s : String) : List String :=
  (splitDelimitedOps s 91 93 40 41).toList

def stripEncSuffix (op : String) : String :=
  if op.endsWith "_e32" then (op.dropEnd 4).toString
  else if op.endsWith "_e64" then (op.dropEnd 4).toString
  else if op.endsWith "_sdwa" then (op.dropEnd 5).toString
  else if op.endsWith "_dpp" then (op.dropEnd 4).toString
  else op

def parseUInt32Lit? (s : String) : Option UInt32 :=
  let t := trimStr s
  if t.isEmpty then none
  else if t.startsWith "-" then
    (parseNatHexOrDec? (t.drop 1).toString).map (fun n => UInt32.ofNat ((0x100000000 - (n % 0x100000000)) % 0x100000000))
  else if t.startsWith "+" then
    (parseNatHexOrDec? (t.drop 1).toString).map UInt32.ofNat
  else
    (parseNatHexOrDec? t).map UInt32.ofNat

def parseRegRange? (tok : String) : Option AmdRegRange :=
  let t := trimStr tok
  if t.startsWith "v[" && t.endsWith "]" then
    let inner := ((t.drop 2).dropEnd 1).toString
    match inner.splitOn ":" with
    | [loS, hiS] =>
        match loS.toNat?, hiS.toNat? with
        | some lo, some hi => some { kind := .vgpr, lo := lo, hi := hi }
        | _, _ => none
    | _ => none
  else if t.startsWith "s[" && t.endsWith "]" then
    let inner := ((t.drop 2).dropEnd 1).toString
    match inner.splitOn ":" with
    | [loS, hiS] =>
        match loS.toNat?, hiS.toNat? with
        | some lo, some hi => some { kind := .sgpr, lo := lo, hi := hi }
        | _, _ => none
    | _ => none
  else if t.startsWith "v" then
    match (t.drop 1).toString.toNat? with
    | some n => some { kind := .vgpr, lo := n, hi := n }
    | none => none
  else if t.startsWith "s" then
    match (t.drop 1).toString.toNat? with
    | some n => some { kind := .sgpr, lo := n, hi := n }
    | none => none
  else none

def parseRegBase? (tok : String) : Option AmdReg :=
  (parseRegRange? tok).map (fun r => { kind := r.kind, idx := r.lo })

def parseOperand (tok : String) : AmdOperand :=
  let t := trimStr tok
  if t == "exec_lo" || t == "exec_hi" then .execHalf
  else match parseUInt32Lit? t with
  | some v => .lit v
  | none =>
      match parseRegBase? t with
      | some r => .reg r
      | none => .unknown

def isDsTransposeOp (op : String) : Bool :=
  let s := op.toLower
  hasSubstr s "read_tr" || hasSubstr s "load_tr" || hasSubstr s "_tr_b" || hasSubstr s "_tr_"

def isDsAtomicOp (op : String) : Bool :=
  let s := op.toLower
  s.startsWith "ds_add_" || s.startsWith "ds_sub_" || s.startsWith "ds_rsub_" ||
  s.startsWith "ds_inc_" || s.startsWith "ds_dec_" || s.startsWith "ds_min_" ||
  s.startsWith "ds_max_" || s.startsWith "ds_and_" || s.startsWith "ds_or_" ||
  s.startsWith "ds_xor_" || s.startsWith "ds_mskor_" || s.startsWith "ds_cmpswap_" ||
  s.startsWith "ds_wrxchg_" || s.startsWith "ds_condxchg" || s.startsWith "ds_pk_add_" ||
  s.startsWith "ds_add_f" || s.startsWith "ds_add_rtn" || s.startsWith "ds_sub_rtn" ||
  s.startsWith "ds_min_rtn" || s.startsWith "ds_max_rtn" || s.startsWith "ds_and_rtn" ||
  s.startsWith "ds_or_rtn" || s.startsWith "ds_xor_rtn" || s.startsWith "ds_cmpswap_rtn" ||
  s.startsWith "ds_wrxchg_rtn" || s.startsWith "ds_inc_rtn" || s.startsWith "ds_dec_rtn"

def dsAtomicWidthOf (op : String) : AmdLdsWidth :=
  let s := op.toLower
  if hasSubstr s "b64" || hasSubstr s "u64" || hasSubstr s "i64" || hasSubstr s "f64" then
    .b64
  else if hasSubstr s "pk_" || hasSubstr s "x2" then
    .b32
  else if hasSubstr s "b16" || hasSubstr s "u16" || hasSubstr s "i16" ||
          hasSubstr s "f16" || hasSubstr s "bf16" then
    .b16
  else
    .b32

def dsWidthOf? (op : String) : Option AmdLdsWidth :=
  let s := op.toLower
  if hasSubstr s "tr16_b64" || hasSubstr s "tr8_b64" || hasSubstr s "tr4_b64" ||
     hasSubstr s "b64_tr_b16" || hasSubstr s "b64_tr_b8" || hasSubstr s "b64_tr_b4" then
    some .b64
  else if hasSubstr s "tr6_b96" || hasSubstr s "b96_tr_b6" then
    some .b96
  else if s.endsWith "_b128" || hasSubstr s "_b128_" then some .b128
  else if s.endsWith "_b96" || hasSubstr s "_b96_" then some .b96
  else if s.endsWith "_b64" || hasSubstr s "_b64_" then some .b64
  else if s.endsWith "_b32" || hasSubstr s "_b32_" then some .b32
  else if s.endsWith "_b16" || s.endsWith "_u16" || s.endsWith "_i16" ||
          hasSubstr s "_b16_" || hasSubstr s "_u16_" || hasSubstr s "_i16_" then some .b16
  else if s.endsWith "_b8" || s.endsWith "_u8" || s.endsWith "_i8" ||
          hasSubstr s "_b8_" || hasSubstr s "_u8_" || hasSubstr s "_i8_" then some .b8
  else none

def globalAccessBytes (op : String) : Nat :=
  let s := op.toLower
  if hasSubstr s "dwordx4" || hasSubstr s "b128" then 16
  else if hasSubstr s "dwordx3" || hasSubstr s "b96" then 12
  else if hasSubstr s "dwordx2" || hasSubstr s "b64" then 8
  else if hasSubstr s "dword" || hasSubstr s "b32" then 4
  else if hasSubstr s "short" || hasSubstr s "u16" || hasSubstr s "s16" || hasSubstr s "b16" then 2
  else if hasSubstr s "byte" || hasSubstr s "u8" || hasSubstr s "s8" || hasSubstr s "b8" then 1
  else 4

def stripTrailComma (s : String) : String :=
  let t := trimStr s
  if t.endsWith "," then trimStr (t.dropEnd 1).toString else t

def extractModifiersAndClean (tail : String) : (Nat × Option Nat × Option Nat × String) :=
  let toks := tail.splitOn " "
  let rec go (ts : List String) (off : Nat) (o0 o1 : Option Nat) (kept : List String) :
      (Nat × Option Nat × Option Nat × String) :=
    match ts with
    | [] => (off, o0, o1, String.intercalate " " kept.reverse)
    | tok :: rest =>
        let t := stripTrailComma tok
        if t.startsWith "offset:" then
          let v := (parseNatHexOrDec? (t.drop 7).toString).getD off
          go rest v o0 o1 kept
        else if t.startsWith "offset0:" then
          go rest off (parseNatHexOrDec? (t.drop 8).toString) o1 kept
        else if t.startsWith "offset1:" then
          go rest off o0 (parseNatHexOrDec? (t.drop 8).toString) kept
        else if t == "gds" || t == "glc" || t == "slc" || t == "dlc" || t == "nt" || t == "sc0" || t == "sc1" then
          go rest off o0 o1 kept
        else
          go rest off o0 o1 (tok :: kept)
  go toks 0 none none []

def parseCmpHeader? (op : String) : Option (Bool × AmdCmpOp × Bool) :=
  if !(op.startsWith "v_cmp_" || op.startsWith "v_cmpx_") then none
  else
    let isCmpx := op.startsWith "v_cmpx_"
    let rest := if isCmpx then (op.drop 7).toString else (op.drop 6).toString
    match rest.splitOn "_" with
    | [cmpS, tyS] =>
        let cmpOpt : Option AmdCmpOp := match cmpS with
          | "eq" => some .eq | "ne" | "lg" | "neq" => some .ne
          | "lt" => some .lt | "le" => some .le | "gt" => some .gt | "ge" => some .ge
          | _ => none
        let signedOpt : Option Bool := match tyS with
          | "u32" | "u16" => some false
          | "i32" | "i16" => some true
          | _ => none
        match cmpOpt, signedOpt with
        | some c, some sg => some (isCmpx, c, sg)
        | _, _ => none
    | _ => none

@[inline] def splitFirstWs (s : String) : (String × String) :=
  fastSplitFirstWs s

def parseSwizzleMacro? (s : String) : Option Nat :=
  let t := trimStr s
  let low := t.toLower
  if !(low.startsWith "swizzle(") then none
  else
    let afterOpen := (t.drop 8).toString
    match afterOpen.splitOn ")" with
    | inner :: _ =>
        let parts := (inner.splitOn ",").map trimStr
        match parts with
        | mode :: args =>
            let m := mode.toLower
            if m == "quad_perm" || m == "qdmode" then
              match args with
              | [p0s, p1s, p2s, p3s] =>
                  match parseNatHexOrDec? p0s, parseNatHexOrDec? p1s,
                        parseNatHexOrDec? p2s, parseNatHexOrDec? p3s with
                  | some p0, some p1, some p2, some p3 =>
                      some (0x8000 ||| (p0 &&& 3) ||| ((p1 &&& 3) <<< 2) |||
                            ((p2 &&& 3) <<< 4) ||| ((p3 &&& 3) <<< 6))
                  | _, _, _, _ => none
              | _ => none
            else if m == "bitmode" then
              match args with
              | [aS, oS, xS] =>
                  match parseNatHexOrDec? aS, parseNatHexOrDec? oS, parseNatHexOrDec? xS with
                  | some am, some om, some xm =>
                      some ((am &&& 0x1F) ||| ((om &&& 0x1F) <<< 5) ||| ((xm &&& 0x1F) <<< 10))
                  | _, _, _ => none
              | _ => none
            else if m == "broadcast" then
              match args with
              | [gS, iS] =>
                  match parseNatHexOrDec? gS, parseNatHexOrDec? iS with
                  | some grp, some idx =>
                      if grp == 2 || grp == 4 || grp == 8 || grp == 16 || grp == 32 then
                        let am := 32 - grp
                        some ((am &&& 0x1F) ||| ((idx &&& 0x1F) <<< 5))
                      else none
                  | _, _ => none
              | _ => none
            else if m == "swap" then
              match args with
              | [gS] =>
                  match parseNatHexOrDec? gS with
                  | some grp =>
                      if grp == 1 || grp == 2 || grp == 4 || grp == 8 || grp == 16 then
                        some (0x1F ||| ((grp &&& 0x1F) <<< 10))
                      else none
                  | none => none
              | _ => none
            else if m == "reverse" then
              match args with
              | [gS] =>
                  match parseNatHexOrDec? gS with
                  | some grp =>
                      if grp == 2 || grp == 4 || grp == 8 || grp == 16 || grp == 32 then
                        some (0x1F ||| (((grp - 1) &&& 0x1F) <<< 10))
                      else none
                  | none => none
              | _ => none
            else none
        | [] => none
    | [] => none

def parseDsSwizzleOffset? (tail : String) : Option (Nat × String) :=
  match tail.splitOn "offset:" with
  | [regPart] => some (0, regPart)
  | regPart :: rest :: _ =>
      let offRaw := trimStr rest
      if offRaw.toLower.startsWith "swizzle(" then
        (parseSwizzleMacro? offRaw).map (fun imm => (imm, regPart))
      else
        let (tok, _) := splitFirstWs offRaw
        (parseNatHexOrDec? (stripTrailComma tok)).map (fun imm => (imm, regPart))
  | [] => some (0, tail)

/-- Decode one raw AMDGPU assembly line into a typed `AmdInstr`. -/
def parseAmdLine (raw : String) : AmdInstr :=
  let b0 := firstNonWsByte raw
  if b0 == 0 || b0 == 59 || (b0 == 46 && !fastHasSub raw ":") then .nop
  else
  let clean := stripCommentsAndObjdump raw
  if clean.isEmpty then .nop
  else if clean.endsWith ":" then
    .label (fastTrimSlice clean 0 (clean.utf8ByteSize - 1))
  else if fastByteAt clean 0 == 46 then .nop
  else
    let (opRaw, opsTail) := splitFirstWs clean
    let op := stripEncSuffix opRaw.toLower
    if op.startsWith "s_branch" || op.startsWith "s_cbranch" then
      let (tgt, _) := splitFirstWs opsTail
      .branch tgt
    else if op.startsWith "v_mfma_" then .mfma
    else if op.startsWith "scratch_load_" || op.startsWith "scratch_store_" then
      let isLd := op.startsWith "scratch_load_"
      let ops := splitOperands opsTail
      let inv? := if isLd then ops.head?.bind parseRegRange? else none
      .scratch isLd inv?
    else if op.startsWith "buffer_load_" then
      let toks := opsTail.splitOn " "
      if toks.any (fun t => let tt := stripTrailComma t; tt == "lds" || tt.endsWith ",lds") then
        .bufferLoadLds
      else if fastHasSub raw "Folded Reload" then
        let ops := splitOperands opsTail
        .scratch true (ops.head?.bind parseRegRange?)
      else
        let ops := splitOperands opsTail
        match ops.head?.bind parseRegRange? with
        | some rng => .invalidate rng
        | none => .nop
    else if op.startsWith "buffer_store_" && fastHasSub raw "Folded Spill" then
      .scratch false none
    else if op.startsWith "global_load_lds_" then
      .bufferLoadLds
    else if op.startsWith "ds_read" || op.startsWith "ds_write" ||
            op.startsWith "ds_load" || op.startsWith "ds_store" then
      let isStore := op.startsWith "ds_write" || op.startsWith "ds_store"
      let kind : AccessKind := if isStore then .store else .load
      match dsWidthOf? op with
      | none => .nop
      | some w =>
          let (off, o0?, o1?, regPart) := extractModifiersAndClean opsTail
          let ops := splitOperands regPart
          let addrTok? := if isStore then ops.head? else ops[1]?
          let addrOp := match addrTok? with | some t => parseOperand t | none => .unknown
          let dstInv? := if !isStore then ops.head?.bind parseRegRange? else none
          let offs : List Nat :=
            if hasSubstr op "read2" || hasSubstr op "write2" || hasSubstr op "2addr" then
              let scale := w.bytesPerAccess * (if hasSubstr op "st64" then 64 else 1)
              [(o0?.getD 0) * scale, (o1?.getD 0) * scale]
            else [off]
          .dsMem op w kind addrOp offs dstInv?
    else if isDsAtomicOp op then
      let isRtn := hasSubstr op "_rtn" || op.endsWith "_rtn"
      let (off, _, _, regPart) := extractModifiersAndClean opsTail
      let ops := splitOperands regPart
      let dstInv? := if isRtn then ops.head?.bind parseRegRange? else none
      let addrTok? := if isRtn then ops[1]? else ops.head?
      let addrOp := match addrTok? with | some t => parseOperand t | none => .unknown
      .dsMem op (dsAtomicWidthOf op) .atomic addrOp [off] dstInv?
    else if op == "ds_swizzle_b32" then
      match parseDsSwizzleOffset? opsTail with
      | some (imm, regPart) =>
          let ops := splitOperands regPart
          match ops.head?.bind parseRegBase?, ops[1]? with
          | some dst, some srcTok =>
              .laneShuffle (.dsSwizzle imm) dst (parseOperand srcTok) (.lit 0)
          | some dst, none => .invalidate ⟨dst.kind, dst.idx, dst.idx⟩
          | none, _ => .nop
      | none =>
          let ops := splitOperands opsTail
          match ops.head?.bind parseRegBase? with
          | some dst => .invalidate ⟨dst.kind, dst.idx, dst.idx⟩
          | none => .nop
    else if op == "ds_bpermute_b32" then
      let (off, _, _, regPart) := extractModifiersAndClean opsTail
      let ops := splitOperands regPart
      match ops.head?.bind parseRegBase?, ops[1]?, ops[2]? with
      | some dst, some addrTok, some srcTok =>
          .laneShuffle (.dsBpermute off) dst (parseOperand srcTok) (parseOperand addrTok)
      | some dst, _, _ => .invalidate ⟨dst.kind, dst.idx, dst.idx⟩
      | none, _, _ => .nop
    else if op.startsWith "global_load_" || op.startsWith "global_store_" then
      let isStore := op.startsWith "global_store_"
      let eb := globalAccessBytes op
      let (off, _, _, regPart) := extractModifiersAndClean opsTail
      let ops := splitOperands regPart
      let addrTok? := if isStore then ops.head? else ops[1]?
      let addrOp := match addrTok? with | some t => parseOperand t | none => .unknown
      let dstInv? := if !isStore then ops.head?.bind parseRegRange? else none
      .globalMem op eb isStore addrOp off dstInv?
    else match parseCmpHeader? op with
    | some (isCmpx, cmpOp, signed) =>
        let ops := splitOperands opsTail
        match ops with
        | d :: a :: b :: _ => .cmp isCmpx cmpOp signed (trimStr d) (parseOperand a) (parseOperand b)
        | [a, b] =>
            let d := if isCmpx then "exec" else "vcc"
            .cmp isCmpx cmpOp signed d (parseOperand a) (parseOperand b)
        | _ => .nop
    | none =>
      if op == "s_mov_b64" then
        match splitOperands opsTail with
        | d :: s :: _ => .movMask64 d s
        | _ => .nop
      else if op == "s_mov_b32" then
        match splitOperands opsTail with
        | d :: s :: _ =>
            let dt := trimStr d
            if dt == "exec_lo" || dt == "exec_hi" then
              match parseUInt32Lit? s with
              | some v => .movExecHalf (dt == "exec_hi") v
              | none => .nop
            else match parseRegBase? d with
            | some r => .mov r (parseOperand s)
            | none => .nop
        | _ => .nop
      else if op == "s_and_saveexec_b64" then
        match splitOperands opsTail with
        | sd :: pr :: _ => .saveExecAnd sd pr
        | _ => .nop
      else if op == "s_not_b64" then
        match splitOperands opsTail with
        | d :: s :: _ => .notMask64 d s
        | _ => .nop
      else if op == "s_and_b64" || op == "s_or_b64" || op == "s_xor_b64" || op == "s_andn2_b64" then
        let mop : AmdMaskBinOp := match op with
          | "s_and_b64" => .band | "s_or_b64" => .bor | "s_xor_b64" => .bxor | _ => .bandn2
        match splitOperands opsTail with
        | d :: a :: b :: _ => .maskBinOp mop d a b
        | _ => .nop
      else
        let ops := splitOperands opsTail
        if op.startsWith "s_load_" || op.startsWith "s_buffer_load_" then
          match ops.head?.bind parseRegRange? with
          | some rng => .invalidate rng
          | none => .nop
        else match ops.head?.bind parseRegBase? with
        | none => .nop
        | some dst =>
          if op == "v_mbcnt_lo_u32_b32" then .mbcntLo dst
          else if op == "v_mbcnt_hi_u32_b32" then
            .mbcntHi dst (match ops[2]? with | some t => parseOperand t | none => .lit 0)
          else if op == "v_mov_b32" || op == "s_movk_i32" then
            match ops[1]? with | some s => .mov dst (parseOperand s) | none => .invalidate ⟨dst.kind, dst.idx, dst.idx⟩
          else if op == "v_readfirstlane_b32" then
            match ops[1]? with | some s => .readfirstlane dst (parseOperand s) | none => .invalidate ⟨dst.kind, dst.idx, dst.idx⟩
          else if op == "v_readlane_b32" then
            match ops[1]?, ops[2]? with
            | some srcTok, some laneTok =>
                let lt := (splitFirstWs (trimStr laneTok)).1
                match parseUInt32Lit? lt with
                | some k => .laneShuffle (.readlane (some k.toNat)) dst (parseOperand srcTok) (.lit k)
                | none   => .laneShuffle (.readlane none) dst (parseOperand srcTok) (parseOperand lt)
            | _, _ => .invalidate ⟨dst.kind, dst.idx, dst.idx⟩
          else if op == "v_permlane16_swap_b32" || op == "v_permlane32_swap_b32" then
            let is32 := op == "v_permlane32_swap_b32"
            match ops[1]? with
            | some srcTok =>
                match parseRegBase? (splitFirstWs (trimStr srcTok)).1 with
                | some srcReg => .permlaneSwap is32 dst srcReg
                | none => .invalidate ⟨dst.kind, dst.idx, dst.idx⟩
            | none => .invalidate ⟨dst.kind, dst.idx, dst.idx⟩
          else if op == "v_permlane16_b32" || op == "v_permlanex16_b32" then
            let x16 := op == "v_permlanex16_b32"
            match ops[1]?, ops[2]?, ops[3]? with
            | some srcTok, some sel0Tok, some sel1Tok =>
                let s0 := (splitFirstWs (trimStr sel0Tok)).1
                let s1 := (splitFirstWs (trimStr sel1Tok)).1
                .laneShuffle (.permlane16 x16) dst (parseOperand srcTok) (parseOperand s0) (parseOperand s1)
            | _, _, _ => .invalidate ⟨dst.kind, dst.idx, dst.idx⟩
          else if op == "v_addc_co_u32" || op == "v_addc_u32" then
            if ops.length ≥ 5 then
              match ops[2]?, ops[3]?, ops[4]? with
              | some a, some b, some carryTok =>
                  let ct := (splitFirstWs (trimStr carryTok)).1
                  match parseUInt32Lit? ct with
                  | some c => .triOp .addc dst (parseOperand a) (parseOperand b) (.lit (c &&& 1))
                  | none   => .invalidate ⟨dst.kind, dst.idx, dst.idx⟩
              | _, _, _ => .invalidate ⟨dst.kind, dst.idx, dst.idx⟩
            else
              .invalidate ⟨dst.kind, dst.idx, dst.idx⟩
          else
            -- 2-operand ALU (including 4-op carry-out forms)
            let binOpt? : Option AmdBinOp := match op with
              | "v_lshlrev_b32" => some .lshlrev | "s_lshl_b32" => some .lshl
              | "v_lshrrev_b32" => some .lshrrev | "s_lshr_b32" => some .lshr
              | "v_ashrrev_i32" => some .ashrrev | "s_ashr_i32" | "v_ashr_i32" => some .ashr
              | "v_and_b32" | "s_and_b32" => some .band
              | "v_or_b32"  | "s_or_b32"  => some .bor
              | "v_xor_b32" | "s_xor_b32" => some .bxor
              | "v_add_u32" | "v_add_nc_u32" | "v_add_co_u32" | "s_add_u32" | "s_add_i32" => some .add
              | "v_sub_u32" | "v_sub_nc_u32" | "v_sub_co_u32" | "s_sub_u32" | "s_sub_i32" => some .sub
              | "v_subrev_u32" | "v_subrev_nc_u32" | "v_subrev_co_u32" => some .subrev
              | "v_mul_lo_u32" | "v_mul_u32_u24" | "v_mul_i32_i24" | "s_mul_i32" => some .mul
              | "v_min_u32" | "s_min_u32" => some .minU
              | "v_min_i32" | "s_min_i32" => some .minS
              | "v_max_u32" | "s_max_u32" => some .maxU
              | "v_max_i32" | "s_max_i32" => some .maxS
              | "v_mul_hi_u32" | "v_mul_hi_u32_u24" | "s_mul_hi_u32" => some .mulHiU
              | "v_mul_hi_i32" | "v_mul_hi_i32_i24" | "s_mul_hi_i32" => some .mulHiS
              | "v_bcnt_u32_b32" => some .bcnt
              | _ => none
            match binOpt? with
            | some bop =>
                let isCarry4 := (op == "v_add_co_u32" || op == "v_sub_co_u32" || op == "v_subrev_co_u32") && ops.length ≥ 4
                let aTok? := if isCarry4 then ops[2]? else ops[1]?
                let bTok? := if isCarry4 then ops[3]? else ops[2]?
                match aTok?, bTok? with
                | some a, some b => .binOp bop dst (parseOperand a) (parseOperand b)
                | _, _ => .invalidate ⟨dst.kind, dst.idx, dst.idx⟩
            | none =>
                let unOpt? : Option AmdBinOp := match op with
                  | "v_bfrev_b32" | "s_brev_b32"      => some .bfrev
                  | "v_ffbh_u32"  | "s_flbit_i32_b32" => some .clz
                  | "v_ffbl_b32"  | "s_ff1_i32_b32"   => some .ctz
                  | "v_not_b32"   | "s_not_b32"       => some .bnot
                  | "s_abs_i32"                       => some .absS
                  | "s_bcnt1_i32_b32"                 => some .bcnt
                  | _ => none
                match unOpt? with
                | some uop =>
                    match ops[1]? with
                    | some s => .binOp uop dst (parseOperand s) (.lit 0)
                    | none   => .invalidate ⟨dst.kind, dst.idx, dst.idx⟩
                | none =>
                    let triOpt? : Option AmdTriOp := match op with
                      | "v_lshl_add_u32" => some .lshlAdd | "v_add_lshl_u32" => some .addLshl
                      | "v_lshl_or_b32"  => some .lshlOr  | "v_and_or_b32"   => some .andOr
                      | "v_or3_b32"      => some .or3     | "v_add3_u32"     => some .add3
                      | "v_mad_u32_u24" | "v_mad_i32_i24" => some .mad
                      | "v_bfi_b32"      => some .bfi     | "v_bfe_u32"      => some .bfe
                      | "v_alignbit_b32" => some .alignbit
                      | "v_perm_b32"     => some .perm
                      | "v_med3_u32"     => some .med3U   | "v_med3_i32"     => some .med3S
                      | _ => none
                    match triOpt? with
                    | some top =>
                        match ops[1]?, ops[2]?, ops[3]? with
                        | some a, some b, some c => .triOp top dst (parseOperand a) (parseOperand b) (parseOperand c)
                        | _, _, _ => .invalidate ⟨dst.kind, dst.idx, dst.idx⟩
                    | none =>
                        if (op.startsWith "v_" || op.startsWith "s_") &&
                           !(op.startsWith "s_cmp" || op.startsWith "v_cmp" || op.startsWith "s_waitcnt" ||
                             op.startsWith "s_barrier" || op.startsWith "s_endpgm" || op.startsWith "s_nop") then
                          .invalidate ⟨dst.kind, dst.idx, dst.idx⟩
                        else .nop


end TileCert.Isa
