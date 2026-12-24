import Std.Data.HashMap
import Std.Data.HashSet

/-!
  Shared string, parsing, bitwise, JSON, DWARF-quote, and certificate-identifier helpers across
  `PtxIsa`, `SassIsa`, `AmdIsa`, `Ttgir`, and `TileCertCLI`.
-/

namespace TileCert.Isa

@[inline] def trimStr (s : String) : String := s.trimAscii.toString

@[inline] def isAsciiWs (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 10 || b == 13 || b == 11 || b == 12

@[inline] def fastByteAt (s : String) (i : Nat) : UInt8 :=
  if h : (⟨i⟩ : String.Pos.Raw) < s.rawEndPos then s.getUTF8Byte ⟨i⟩ h else 0

@[inline] def fastSlice (s : String) (b e : Nat) : String :=
  if b ≥ e then "" else String.Pos.Raw.extract s ⟨b⟩ ⟨e⟩

/-- Trim ASCII whitespace within byte range `[b, e)` of `s` and extract once (zero `List Char`). -/
def fastTrimSlice (s : String) (b0 e0 : Nat) : String := Id.run do
  let n := s.utf8ByteSize
  let mut b := min b0 n
  let mut e := min e0 n
  while b < e && isAsciiWs (fastByteAt s b) do b := b + 1
  while e > b && isAsciiWs (fastByteAt s (e - 1)) do e := e - 1
  return fastSlice s b e

/-- Zero-allocation exact UTF-8 byte substring check (replaces `(s.splitOn sub).length > 1`). -/
def fastHasSub (s sub : String) : Bool := Id.run do
  let m := sub.utf8ByteSize
  if m == 0 then return true
  let n := s.utf8ByteSize
  if m > n then return false
  let b0 := fastByteAt sub 0
  let lim := n - m
  let mut i := 0
  while i ≤ lim do
    if fastByteAt s i == b0 then
      let mut j := 1
      while j < m && fastByteAt s (i + j) == fastByteAt sub j do
        j := j + 1
      if j == m then return true
    i := i + 1
  return false

/-- Fast ASCII single-byte count (zero `List Char` allocation). -/
def fastCountByte (s : String) (target : UInt8) : Nat := Id.run do
  let n := s.utf8ByteSize
  let mut c := 0
  let mut i := 0
  while i < n do
    if fastByteAt s i == target then c := c + 1
    i := i + 1
  return c

/-- Zero-`List Char` split at first ASCII whitespace run. -/
def fastSplitFirstWs (s : String) : String × String := Id.run do
  let n := s.utf8ByteSize
  let mut i := 0
  while i < n && !isAsciiWs (fastByteAt s i) do i := i + 1
  let head := fastSlice s 0 i
  let mut j := i
  while j < n && isAsciiWs (fastByteAt s j) do j := j + 1
  return (head, fastSlice s j n)

/-- Fast byte-index line splitter (replaces `(s.splitOn "\n").toArray` without intermediate `List`). -/
def fastSplitLines (s : String) : Array String := Id.run do
  let n := s.utf8ByteSize
  let mut out : Array String := Array.mkEmpty (n / 36 + 8)
  let mut start := 0
  let mut i := 0
  while i < n do
    if fastByteAt s i == 10 then
      out := out.push (fastSlice s start i)
      start := i + 1
    i := i + 1
  out := out.push (fastSlice s start n)
  return out

/-- First non-ASCII-whitespace byte in `s`, or `0` if blank (zero allocation). -/
def firstNonWsByte (s : String) : UInt8 := Id.run do
  let n := s.utf8ByteSize
  let mut i := 0
  while i < n do
    let b := fastByteAt s i
    if !isAsciiWs b then return b
    i := i + 1
  return 0

/-- Prefix of `s` strictly before the first `.` byte (zero `List String` allocation). -/
def fastBeforeDot (s : String) : String := Id.run do
  let n := s.utf8ByteSize
  let mut i := 0
  while i < n do
    if fastByteAt s i == 46 then return fastSlice s 0 i
    i := i + 1
  return s

/-- Fast ASCII whitespace-delimited identifier check (`[A-Za-z0-9_.$%]`). -/
@[inline] def isPtxIdentByte (b : UInt8) : Bool :=
  (48 ≤ b && b ≤ 57) || (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) ||
  b == 95 || b == 46 || b == 36 || b == 37

@[inline] def hexDigitVal? (b : UInt8) : Option Nat :=
  if 48 ≤ b && b ≤ 57 then some (b - 48).toNat
  else if 97 ≤ b && b ≤ 102 then some (b - 87).toNat
  else if 65 ≤ b && b ≤ 70 then some (b - 55).toNat
  else none

/-- Parse an unsigned decimal or `0x`/`0X`-prefixed hexadecimal `Nat` (trimming ASCII whitespace). -/
def parseNatHexDec? (s : String) : Option Nat := Id.run do
  let n := s.utf8ByteSize
  let mut b := 0
  let mut e := n
  while b < e && isAsciiWs (fastByteAt s b) do b := b + 1
  while e > b && isAsciiWs (fastByteAt s (e - 1)) do e := e - 1
  if b ≥ e then return none
  if b + 2 ≤ e && fastByteAt s b == 48 &&
     (fastByteAt s (b + 1) == 120 || fastByteAt s (b + 1) == 88) then
    let mut i := b + 2
    if i ≥ e then return none
    let mut acc : Nat := 0
    while i < e do
      let some d := hexDigitVal? (fastByteAt s i) | return none
      acc := acc * 16 + d
      i := i + 1
    return some acc
  else
    let mut i := b
    let mut acc : Nat := 0
    while i < e do
      let ch := fastByteAt s i
      if 48 ≤ ch && ch ≤ 57 then
        acc := acc * 10 + (ch - 48).toNat
        i := i + 1
      else return none
    return some acc

/-- Parse a signed decimal or `0x`/`0X`-prefixed hexadecimal `Int` (optional leading `+`/`-`). -/
def parseIntHexDec? (s : String) : Option Int :=
  let t := trimStr s
  if t.isEmpty then none
  else if fastByteAt t 0 == 45 then
    (parseNatHexDec? (fastSlice t 1 t.utf8ByteSize)).map (fun n => -(Int.ofNat n))
  else if fastByteAt t 0 == 43 then
    (parseNatHexDec? (fastSlice t 1 t.utf8ByteSize)).map Int.ofNat
  else
    (parseNatHexDec? t).map Int.ofNat

/-- Split comma-separated operands while tracking up to two balanced bracket pairs `(open, close)`. -/
def splitDelimitedOps (s : String) (open1 close1 : UInt8)
    (open2 close2 : UInt8 := 0) : Array String := Id.run do
  let n := s.utf8ByteSize
  let mut out : Array String := #[]
  let mut start := 0
  let mut depth : Nat := 0
  let mut i := 0
  while i < n do
    let b := fastByteAt s i
    if b == open1 || (open2 != 0 && b == open2) then depth := depth + 1
    else if (b == close1 || (close2 != 0 && b == close2)) && depth > 0 then depth := depth - 1
    else if b == 44 && depth == 0 then
      let tok := fastTrimSlice s start i
      if !tok.isEmpty then out := out.push tok
      start := i + 1
    i := i + 1
  let tail := fastTrimSlice s start n
  if !tail.isEmpty then out := out.push tail
  return out

@[inline] def popcountBits (bits n : Nat) : Nat := Id.run do
  let mut c := 0
  for i in [0:bits] do
    if n.testBit i then c := c + 1
  return c

@[inline] def popcount32 (n : Nat) : Nat := popcountBits 32 n
@[inline] def popcount64 (n : Nat) : Nat := popcountBits 64 n

def trailingZeros32 (n : Nat) : Nat :=
  if n == 0 then 32
  else Id.run do
    let mut k := 0
    let mut v := n
    while k < 32 && (v &&& 1) == 0 do
      k := k + 1
      v := v >>> 1
    return k

def bitWidth32 (n : Nat) : Nat :=
  if n == 0 then 0
  else Id.run do
    let mut k := 0
    let mut v := n
    while v > 0 && k < 32 do
      k := k + 1
      v := v >>> 1
    return k

def pow2Factor256 (n : Nat) : Nat := Id.run do
  if n == 0 then return 256
  let mut g := 1
  let mut v := n
  while g < 256 && v % 2 == 0 do
    g := g * 2
    v := v / 2
  return g

@[inline] def toSigned32 (x : UInt32) : Int :=
  if x.toNat ≥ 0x80000000 then Int.ofNat x.toNat - 0x100000000 else Int.ofNat x.toNat

@[inline] def toHexStr (n : Nat) : String :=
  String.ofList (Nat.toDigits 16 n)

private def hexDigitChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('a'.toNat + (n - 10))

def jsonEscape (s : String) : String :=
  s.foldl (fun acc c =>
    match c with
    | '"'  => acc ++ "\\\""
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | _    =>
        let code := c.toNat
        if code < 0x20 then
          let hi := hexDigitChar ((code >>> 4) &&& 0xF)
          let lo := hexDigitChar (code &&& 0xF)
          acc ++ "\\u00" ++ String.ofList [hi, lo]
        else
          acc.push c) ""

@[inline] def jsonStr (s : String) : String := "\"" ++ jsonEscape s ++ "\""

@[inline] def jsonOptStr : Option String → String
  | some s => jsonStr s
  | none   => "null"

@[inline] def jsonOptNat : Option Nat → String
  | some n => toString n
  | none   => "null"

@[inline] def jsonOptBool : Option Bool → String
  | some true  => "true"
  | some false => "false"
  | none       => "null"

def jsonNatList (xs : List Nat) : String :=
  "[" ++ String.intercalate "," (xs.map toString) ++ "]"

def jsonStrList (xs : List String) : String :=
  "[" ++ String.intercalate "," (xs.map jsonStr) ++ "]"

/-- Explicit proved-vs-static verification boundary emitted in all 4 ISA JSON frontends. -/
def jsonVerificationBoundary (proved staticGuardrails : List String) : String :=
  "{\"proved\":" ++ jsonStrList proved ++
  ",\"static_guardrails\":" ++ jsonStrList staticGuardrails ++ "}"

/-- Shared JSON serializer for parametric SMEM/LDS site reports across PTX, SASS, and AMDGPU. -/
def jsonParamSite (pc : Nat) (opcode kindStr : String) (extraFields : List String)
    (activeMask activeLanes : Nat) (inLoop : Bool) (paramName : String)
    (param2Name : Option String) (modulus alignStep : Nat) (periodicityProved : Bool)
    (proofMethod verdictStr precondition : String) (goodResidues badResidues : List Nat)
    (worstWay : Nat) (worstWitness : Option Nat)
    (sourceFile : Option String) (sourceLine : Option Nat) : String :=
  "{" ++ String.intercalate "," (
    [ s!"\"pc\":{pc}", s!"\"opcode\":{jsonStr opcode}", s!"\"kind\":{jsonStr kindStr}" ] ++
    extraFields ++
    [ s!"\"active_mask\":{activeMask}",
      s!"\"active_lanes\":{activeLanes}",
      s!"\"in_loop\":{inLoop}",
      s!"\"param_name\":{jsonStr paramName}",
      s!"\"param2_name\":{jsonOptStr param2Name}",
      s!"\"modulus\":{modulus}",
      s!"\"align_step\":{alignStep}",
      s!"\"periodicity_proved\":{periodicityProved}",
      s!"\"proof_method\":{jsonStr proofMethod}",
      s!"\"verdict\":{jsonStr verdictStr}",
      s!"\"precondition\":{jsonStr precondition}",
      s!"\"good_residues\":{jsonNatList goodResidues}",
      s!"\"bad_residues\":{jsonNatList badResidues}",
      s!"\"worst_way\":{worstWay}",
      s!"\"worst_witness\":{jsonOptNat worstWitness}",
      s!"\"source_file\":{jsonOptStr sourceFile}",
      s!"\"source_line\":{jsonOptNat sourceLine}",
      "\"evaluator\":\"tilecert_lean_native\"",
      "\"cert_replayed\":false" ]
  ) ++ "}"

/-- Detect maximal contiguous same-base narrow memory-access runs from `(offset, inLoop)` entries
    for an element stride `elemBytes` (`1`, `2`, or `4`). Returns `(runLen, startOff, endOff, anyInLoop)`
    for every run with `runLen ≥ 4` that is either inside a loop (`anyInLoop`) or spans `≥ 8` bytes. -/
def findContiguousAccessBursts (elemBytes : Nat) (entries : Array (Int × Bool)) :
    Array (Nat × Int × Int × Bool) := Id.run do
  if elemBytes == 0 || entries.size < 4 then return #[]
  let sorted := entries.qsort (fun a b => a.1 < b.1)
  let mut uniq : Array (Int × Bool) := Array.mkEmpty sorted.size
  for (off, inLp) in sorted do
    if !uniq.isEmpty && uniq[uniq.size - 1]!.1 == off then
      let prev := uniq[uniq.size - 1]!
      uniq := uniq.set! (uniq.size - 1) (off, prev.2 || inLp)
    else
      uniq := uniq.push (off, inLp)
  if uniq.size < 4 then return #[]
  let step : Int := Int.ofNat elemBytes
  let mut out : Array (Nat × Int × Int × Bool) := #[]
  let mut runStart := uniq[0]!.1
  let mut runPrev := uniq[0]!.1
  let mut runLen : Nat := 1
  let mut runHot : Bool := uniq[0]!.2
  for i in [1:uniq.size] do
    let (o, h) := uniq[i]!
    if o == runPrev + step then
      runPrev := o
      runLen := runLen + 1
      runHot := runHot || h
    else
      if runLen ≥ 4 && (runHot || runLen * elemBytes ≥ 8) then
        out := out.push (runLen, runStart, runPrev, runHot)
      runStart := o
      runPrev := o
      runLen := 1
      runHot := h
  if runLen ≥ 4 && (runHot || runLen * elemBytes ≥ 8) then
    out := out.push (runLen, runStart, runPrev, runHot)
  return out

/-- Neutralize Lean block-comment delimiters (`/-`, `-/`) inside generated doc comments. -/
def sanitizeCommentStr (s : String) : String :=
  ((s.replace "-/" "- /").replace "/-" "/ -").replace "\r" " " |>.replace "\n" " "

def extractQuotedStrings (s : String) : List String := Id.run do
  let n := s.utf8ByteSize
  let mut out : Array String := #[]
  let mut i := 0
  while i < n do
    if fastByteAt s i == 34 then
      i := i + 1
      let start := i
      let mut hasEsc := false
      while i < n && fastByteAt s i != 34 do
        if fastByteAt s i == 92 && i + 1 < n then
          hasEsc := true
          i := i + 2
        else
          i := i + 1
      if !hasEsc then
        out := out.push (fastSlice s start i)
      else
        let mut buf : ByteArray := ByteArray.emptyWithCapacity (i - start)
        let mut j := start
        while j < i do
          if fastByteAt s j == 92 && j + 1 < i then
            buf := buf.push (fastByteAt s (j + 1))
            j := j + 2
          else
            buf := buf.push (fastByteAt s j)
            j := j + 1
        out := out.push ((String.fromUTF8? buf).getD "")
      if i < n && fastByteAt s i == 34 then
        i := i + 1
    else
      i := i + 1
  return out.toList

def sanitizeIdent (s : String) (fallback : String := "kernel") (maxLen : Nat := 48) : String :=
  let cs := s.toList.map (fun c => if c.isAlphanum || c == '_' then c else '_')
  let base := String.ofList (cs.take maxLen)
  if base.isEmpty then fallback
  else
    let b0 := fastByteAt base 0
    if 48 ≤ b0 && b0 ≤ 57 then "n_" ++ base else base

def freshAssumeId (u : Std.HashSet String) (raw : String) : String × Std.HashSet String := Id.run do
  let cs := (raw.toList.map fun c => if c.isAlphanum || c == '_' then c else '_').dropWhile (· == '_')
  let base := let b := String.ofList (cs.take 40); if b.isEmpty then "arg" else b
  if !u.contains base then return (base, u.insert base)
  let mut k := 2
  while u.contains s!"{base}_{k}" do k := k + 1
  let nm := s!"{base}_{k}"
  return (nm, u.insert nm)

def fmtUserAssumeBinders (constAssumes alignedAssumes : List (String × Nat)) : String := Id.run do
  let mut used : Std.HashSet String := {}
  let mut out := ""
  for (nm, v) in constAssumes do
    let (id, u') := freshAssumeId used nm; used := u'
    out := out ++ s!" (assume_{id} : Nat) (_h_assume_{id} : assume_{id} = {v})"
  for (nm, al) in alignedAssumes do
    let (id, u') := freshAssumeId used nm; used := u'
    out := out ++ s!" (assume_{id} : Nat) (_h_assume_{id} : assume_{id} % {al} = 0)"
  return out

/-- Heuristic identifying framework/compiler/system library source paths so DWARF inline
    chains can surface the innermost user callsite rather than internal library helpers
    (e.g., `triton/language/standard.py` or `/usr/local/cuda/include/...`). -/
def isLibraryOrHeaderPath (path : String) : Bool :=
  fastHasSub path "/triton/language/" ||
  fastHasSub path "/triton/experimental/gluon/language/" ||
  fastHasSub path "/triton/runtime/" ||
  fastHasSub path "/cuda/include/" ||
  fastHasSub path "/targets/x86_64-linux/include/" ||
  fastHasSub path "/targets/sbsa-linux/include/" ||
  fastHasSub path "/cutlass/include/" ||
  fastHasSub path "/include/hip/" ||
  fastHasSub path "/include/rocprim/" ||
  fastHasSub path "/include/cub/" ||
  fastHasSub path "/include/thrust/" ||
  fastHasSub path "/include/c++/" ||
  fastHasSub path "device_atomic_functions.hpp" ||
  fastHasSub path "sm_32_atomic_functions.hpp" ||
  path.startsWith "/usr/include/" ||
  path.startsWith "/usr/local/cuda/include/" ||
  path.startsWith "/opt/rocm/include/" ||
  path.startsWith "triton/language/" ||
  path.startsWith "triton/experimental/gluon/language/"

/-- True for vendor-library mangled kernel symbols (CUB, Thrust, libcu++, hipCUB, rocPRIM)
    that can be excluded with `--first-party-only`. -/
def isVendorMangledKernel (name : String) : Bool :=
  fastHasSub name "_ZN3cub" || fastHasSub name "_ZN6thrust" || fastHasSub name "_ZN4cuda" ||
  fastHasSub name "_ZN6hipcub" || fastHasSub name "_ZN7rocprim" || fastHasSub name "_ZN14at_cuda_detail3cub"

/-- Direct 32-lane array builder without allocating an intermediate `Array.range 32`. -/
@[inline] def mapLanes32 {α : Type} (f : Nat → α) : Array α := Id.run do
  let mut out : Array α := Array.mkEmpty 32
  for i in [0:32] do
    out := out.push (f i)
  return out

/-- Direct 64-lane array builder without allocating an intermediate `Array.range 64`. -/
@[inline] def mapLanes64 {α : Type} (f : Nat → α) : Array α := Id.run do
  let mut out : Array α := Array.mkEmpty 64
  for i in [0:64] do
    out := out.push (f i)
  return out

/-- Deterministic load-balanced parallel map using greedy LPT (Longest Processing Time first)
    bin packing by `weight`, avoiding straggler chunks when a few kernels dominate runtime.
    Reassembles output in exact original index order. -/
def parallelMapBalanced {α β : Type} (xs : Array α) (weight : α → Nat)
    (f : α → β) (maxWorkers : Nat := 8) : Array β :=
  if xs.size < 2 || maxWorkers ≤ 1 then
    xs.map f
  else Id.run do
    let n := xs.size
    let nw := min maxWorkers n
    let order : Array (Nat × Nat × α) := xs.mapIdx fun i x => (weight x, i, x)
    let sorted := order.qsort (fun a b => a.1 > b.1)
    let mut buckets : Array (Array (Nat × α)) := Array.replicate nw #[]
    let mut loads : Array Nat := Array.replicate nw 0
    for (w, idx, item) in sorted do
      let mut best := 0
      let mut bestLoad := loads[0]!
      for b in [1:nw] do
        if loads[b]! < bestLoad then
          best := b
          bestLoad := loads[b]!
      buckets := buckets.set! best (buckets[best]!.push (idx, item))
      loads := loads.set! best (bestLoad + max 1 w)
    -- Spawn `nw - 1` background workers and execute bucket 0 on the calling thread
    -- to avoid an extra OS thread spawn and idle wait on the main thread.
    let mut tasks : Array (Task (Array (Nat × β))) := Array.mkEmpty (nw - 1)
    for b in [1:nw] do
      let items := buckets[b]!
      if !items.isEmpty then
        tasks := tasks.push (Task.spawn (prio := .dedicated) fun _ =>
          items.map fun (idx, item) => (idx, f item))
    let mainRes : Array (Nat × β) := buckets[0]!.map fun (idx, item) => (idx, f item)
    let mut slots : Array (Option β) := Array.replicate n none
    for (idx, val) in mainRes do
      slots := slots.set! idx (some val)
    for t in tasks do
      for (idx, val) in t.get do
        slots := slots.set! idx (some val)
    let mut out : Array β := Array.mkEmpty n
    for opt in slots do
      if let some v := opt then out := out.push v
    return out

/-- Return `true` iff basic block `a` dominates reachable basic block `b` under immediate
    dominator array `bbIdom` (`-1` = unreachable, `0` = entry). -/
def bbDominates (bbIdom : Array Int) (a b : Nat) : Bool := Id.run do
  let n := bbIdom.size
  if a ≥ n || b ≥ n then return false
  if bbIdom[b]! < 0 then return false
  let mut cur := b
  let mut guard := 0
  while cur != a && guard < n + 2 do
    guard := guard + 1
    let p := bbIdom[cur]!
    if p < 0 || p.toNat == cur then return false
    cur := p.toNat
  return cur == a

/-- Exact Cooper-Harvey-Kennedy dominator tree and CFG natural-loop detection over a basic-block
    successor graph rooted at entry block `0`.
    Returns `(bbIdom, loopHeaders, bbLoopDepth)` where:
    - `bbIdom[b]` is the immediate dominator of `b` (`-1` if unreachable from entry `0`);
    - `loopHeaders[h]` lists all back-edge latch blocks `u` with edge `u → h` where `h` dominates `u`;
    - `bbLoopDepth[b]` is the number of natural loops containing `b` (0 for straight-line / preheader /
      cold merge blocks even if a cold upward jump skips over them in linear PC order). -/
def computeNaturalLoops (succs : Array (Array Nat)) :
    Array Int × Std.HashMap Nat (Array Nat) × Array Nat := Id.run do
  let numBbs := succs.size
  if numBbs == 0 then return (#[], {}, #[])
  let mut preds : Array (Array Nat) := Array.replicate numBbs #[]
  for u in [0:numBbs] do
    for v in succs[u]! do
      if v < numBbs && !(preds[v]!.contains u) then
        preds := preds.set! v (preds[v]!.push u)
  -- Reverse-postorder DFS from entry block 0
  let mut visitedRpo := Array.replicate numBbs false
  let mut postorder : Array Nat := Array.mkEmpty numBbs
  let mut dfsStack : Array (Nat × Nat) := #[(0, 0)]
  visitedRpo := visitedRpo.set! 0 true
  while !dfsStack.isEmpty do
    let (u, sIdx) := dfsStack[dfsStack.size - 1]!
    let uSuccs := succs[u]!
    if sIdx < uSuccs.size then
      dfsStack := dfsStack.set! (dfsStack.size - 1) (u, sIdx + 1)
      let v := uSuccs[sIdx]!
      if v < numBbs && !visitedRpo[v]! then
        visitedRpo := visitedRpo.set! v true
        dfsStack := dfsStack.push (v, 0)
    else
      dfsStack := dfsStack.pop
      postorder := postorder.push u
  let rpo := postorder.reverse
  let mut rpoRank := Array.replicate numBbs numBbs
  for idx in [0:rpo.size] do
    rpoRank := rpoRank.set! rpo[idx]! idx
  let mut bbIdom : Array Int := Array.replicate numBbs (-1)
  bbIdom := bbIdom.set! 0 0
  let intersect (idom : Array Int) (b1 b2 : Nat) : Nat := Id.run do
    let mut f1 := b1
    let mut f2 := b2
    let mut guard := 0
    while f1 != f2 && guard < numBbs + 2 do
      guard := guard + 1
      while rpoRank[f1]! > rpoRank[f2]! && guard < numBbs + 2 do
        guard := guard + 1
        let d1 := idom[f1]!
        if d1 < 0 then break
        f1 := d1.toNat
      while rpoRank[f2]! > rpoRank[f1]! && guard < numBbs + 2 do
        guard := guard + 1
        let d2 := idom[f2]!
        if d2 < 0 then break
        f2 := d2.toNat
    return f1
  let mut changed := true
  let mut domIter := 0
  while changed && domIter < 64 do
    changed := false
    domIter := domIter + 1
    for idx in [1:rpo.size] do
      let b := rpo[idx]!
      let mut newIdom : Int := -1
      for p in preds[b]! do
        if p < numBbs && bbIdom[p]! ≥ 0 then
          if newIdom < 0 then
            newIdom := Int.ofNat p
          else
            newIdom := Int.ofNat (intersect bbIdom p newIdom.toNat)
      if newIdom ≥ 0 && bbIdom[b]! != newIdom then
        bbIdom := bbIdom.set! b newIdom
        changed := true
  -- Identify true dominator back-edges `u → h` (where `h` dominates reachable `u`)
  let mut loopHdrs : Std.HashMap Nat (Array Nat) := {}
  for u in [0:numBbs] do
    if bbIdom[u]! < 0 then continue
    for h in succs[u]! do
      if h < numBbs && bbDominates bbIdom h u then
        let cur := loopHdrs.getD h #[]
        if !cur.contains u then
          loopHdrs := loopHdrs.insert h (cur.push u)
  -- Exact natural loop body for each header via reverse BFS from latches stopping at header
  let mut bbLoopDepth : Array Nat := Array.replicate numBbs 0
  for (hdrBb, backBbs) in loopHdrs.toList do
    let mut inLoop : Std.HashSet Nat := ({} : Std.HashSet Nat).insert hdrBb
    let mut bodyBbs : Array Nat := #[hdrBb]
    let mut work : Array Nat := #[]
    for b in backBbs do
      if !inLoop.contains b then
        inLoop := inLoop.insert b
        bodyBbs := bodyBbs.push b
        work := work.push b
    while !work.isEmpty do
      let cur := work[work.size - 1]!
      work := work.pop
      if cur < numBbs then
        for p in preds[cur]! do
          if p < numBbs && bbIdom[p]! ≥ 0 && !inLoop.contains p then
            inLoop := inLoop.insert p
            bodyBbs := bodyBbs.push p
            work := work.push p
    for b in bodyBbs do
      bbLoopDepth := bbLoopDepth.set! b (bbLoopDepth[b]! + 1)
  return (bbIdom, loopHdrs, bbLoopDepth)

/-! ### Shared Address-Sink Integer Overflow / Shift-UB / Div-by-Zero Types & Cert Helpers -/

/-- Category of address-sink integer safety finding (shared across PTX, SASS, and AMDGPU). -/
inductive OverflowFindingKind where
  | int32OffsetOverflow
  | shiftUb
  | divByZero
  deriving Repr, BEq, DecidableEq

def OverflowFindingKind.tag : OverflowFindingKind → String
  | .int32OffsetOverflow => "INT32-OFFSET-OVERFLOW"
  | .shiftUb             => "SHIFT-UB"
  | .divByZero           => "DIV-BY-ZERO"

def OverflowFindingKind.sarifRuleId : OverflowFindingKind → String
  | .int32OffsetOverflow => "tilecert/int32-offset-overflow"
  | .shiftUb             => "tilecert/shift-ub"
  | .divByZero           => "tilecert/div-by-zero"

/-- Single address-sink integer overflow / shift-UB / div-by-zero finding (PTX, SASS, AMDGPU). -/
structure IsaOverflowFinding where
  pc         : Nat
  opcode     : String
  kind       : OverflowFindingKind
  proved     : Bool
  detail     : String
  sourceFile : Option String := none
  sourceLine : Option Nat := none
  deriving Repr, BEq

/-- Shared JSON serializer for address-sink overflow / shift-UB / div-by-zero findings. -/
def jsonOverflowFinding (ov : IsaOverflowFinding) : String :=
  "{" ++ String.intercalate "," [
    s!"\"pc\":{ov.pc}",
    s!"\"opcode\":{jsonStr ov.opcode}",
    s!"\"kind\":{jsonStr ov.kind.tag}",
    s!"\"rule_id\":{jsonStr ov.kind.sarifRuleId}",
    s!"\"proved\":{ov.proved}",
    s!"\"detail\":{jsonStr ov.detail}",
    s!"\"source_file\":{jsonOptStr ov.sourceFile}",
    s!"\"source_line\":{jsonOptNat ov.sourceLine}"
  ] ++ "}"

/-- Kind of proved safe address-sink integer bound eligible for `--emit-cert`. -/
inductive VerifiedBoundKind where
  | fitsS32
  | fitsU32
  | shiftSafe (width : Nat)
  | nonZero
  deriving Repr, BEq, DecidableEq

/-- A verified safe address-sink bound proved by `TileCert.Hardware.IntRangeModel`. -/
structure VerifiedAddressBound where
  pc     : Nat
  opcode : String
  kind   : VerifiedBoundKind
  lo     : Int
  hi     : Int
  deriving Repr, BEq

private def fmtIntLean (v : Int) : String :=
  if v < 0 then s!"({v})" else s!"{v}"

/-- Emit kernel-checkable Lean 4 theorems (backed by `TileCert.Hardware.IntRangeModel`)
    certifying verified safe address-sink bounds (zero `sorry`, zero `native_decide`,
    standard Lean axioms only). -/
def emitVerifiedBoundsCertLines (kIdx : Nat) (kTag isaLabel : String)
    (bounds : Array VerifiedAddressBound) (maxSites : Nat := 16) : Array String := Id.run do
  let mut lines : Array String := #[]
  let mut emitted := 0
  let mut bIdx := 0
  for b in bounds do
    if emitted ≥ maxSites then break
    let opDoc := sanitizeCommentStr b.opcode
    let loS := fmtIntLean b.lo
    let hiS := fmtIntLean b.hi
    match b.kind with
    | .fitsS32 =>
        if (-2147483648 : Int) ≤ b.lo && b.hi ≤ 2147483647 then
          let nm := s!"k{kIdx}_{kTag}_pc{b.pc}_b{bIdx}_s32_bound"
          lines := lines.push s!"/-- Verified {isaLabel} address-sink signed 32-bit overflow-freedom for `{opDoc}` at pc={b.pc} (range [{b.lo}, {b.hi}]). -/"
          lines := lines.push s!"theorem {nm} (x : Nat) (hx : (⟨{loS}, {hiS}⟩ : IntRange).Mem (x : Int)) :"
          lines := lines.push "    NoOverflowI32 x :="
          lines := lines.push s!"  IntRange.fitsS32_sound ⟨{loS}, {hiS}⟩ x (by decide) hx"
          lines := lines.push ""
          emitted := emitted + 1
          bIdx := bIdx + 1
    | .fitsU32 =>
        if 0 ≤ b.lo && b.hi ≤ 4294967295 then
          let nm := s!"k{kIdx}_{kTag}_pc{b.pc}_b{bIdx}_u32_bound"
          lines := lines.push s!"/-- Verified {isaLabel} address-sink unsigned 32-bit overflow-freedom for `{opDoc}` at pc={b.pc} (range [{b.lo}, {b.hi}]). -/"
          lines := lines.push s!"theorem {nm} (x : Nat) (hx : (⟨{loS}, {hiS}⟩ : IntRange).Mem (x : Int)) :"
          lines := lines.push "    NoOverflowU32 x :="
          lines := lines.push s!"  IntRange.fitsU32_sound ⟨{loS}, {hiS}⟩ x (by decide) hx"
          lines := lines.push ""
          emitted := emitted + 1
          bIdx := bIdx + 1
    | .shiftSafe w =>
        if 0 ≤ b.lo && b.hi < (w : Int) then
          let nm := s!"k{kIdx}_{kTag}_pc{b.pc}_b{bIdx}_shift_safe"
          lines := lines.push s!"/-- Verified {isaLabel} address-sink {w}-bit shift safety for `{opDoc}` at pc={b.pc} (shift in [{b.lo}, {b.hi}]). -/"
          lines := lines.push s!"theorem {nm} (s : Int) (hs : (⟨{loS}, {hiS}⟩ : IntRange).Mem s) :"
          lines := lines.push s!"    0 ≤ s ∧ s < ({w} : Int) :="
          lines := lines.push s!"  IntRange.shiftSafe_sound {w} ⟨{loS}, {hiS}⟩ s (by decide) hs"
          lines := lines.push ""
          emitted := emitted + 1
          bIdx := bIdx + 1
    | .nonZero =>
        if !(b.lo ≤ 0 && 0 ≤ b.hi) then
          let nm := s!"k{kIdx}_{kTag}_pc{b.pc}_b{bIdx}_nonzero"
          lines := lines.push s!"/-- Verified {isaLabel} address-sink non-zero divisor for `{opDoc}` at pc={b.pc} (divisor in [{b.lo}, {b.hi}]). -/"
          lines := lines.push s!"theorem {nm} (d : Int) (hd : (⟨{loS}, {hiS}⟩ : IntRange).Mem d) :"
          lines := lines.push "    d ≠ 0 :="
          lines := lines.push s!"  IntRange.not_mayBeZero_sound ⟨{loS}, {hiS}⟩ d (by decide) hd"
          lines := lines.push ""
          emitted := emitted + 1
          bIdx := bIdx + 1
  return lines

/-- Explicit per-kernel extraction and certificate coverage summary emitted in JSON reports. -/
structure CertCoverage where
  sitesTotal        : Nat := 0
  sitesModeled      : Nat := 0
  sitesUnresolved   : Nat := 0
  unmodeledOps      : Nat := 0
  addrIrCertStatus  : String := "none"  -- "certified" | "refused_truncated_or_cfg" | "refused_check_failed" | "none"
  barrierCertStatus : String := "none"  -- "certified" | "refused_truncated_or_cfg" | "none"
  deriving Repr, BEq

def CertCoverage.toJson (c : CertCoverage) : String :=
  "{" ++ String.intercalate "," [
    s!"\"sites_total\":{c.sitesTotal}",
    s!"\"sites_modeled\":{c.sitesModeled}",
    s!"\"sites_unresolved\":{c.sitesUnresolved}",
    s!"\"unmodeled_ops\":{c.unmodeledOps}",
    s!"\"addr_ir_cert\":\"{jsonEscape c.addrIrCertStatus}\"",
    s!"\"barrier_cert\":\"{jsonEscape c.barrierCertStatus}\""
  ] ++ "}"

/-- Typed classification for kernel-level errors (drives SARIF rule IDs without
    misclassifying ISA-legality, strict-coverage, or duplicate per-site errors). -/
inductive KernelErrorKind where
  | overflow          -- already emitted with exact location via `overflowFindings`
  | siteDuplicate     -- already emitted with exact location via per-site reports
  | loopWarRace
  | uninitRead
  | alignmentTrap
  | tmemError
  | descriptorError
  | isaLegality
  | strictCoverage
  | boundsViolation
  deriving Repr, BEq, DecidableEq

def KernelErrorKind.sarifRuleId? : KernelErrorKind → Option String
  | .overflow        => none
  | .siteDuplicate   => none
  | .loopWarRace     => some "tilecert/loop-war-race"
  | .uninitRead      => some "tilecert/uninit-read"
  | .alignmentTrap   => some "tilecert/alignment-trap"
  | .tmemError       => some "tilecert/tmem-error"
  | .descriptorError => some "tilecert/descriptor-error"
  | .isaLegality     => some "tilecert/isa-legality"
  | .strictCoverage  => some "tilecert/strict-coverage"
  | .boundsViolation => some "tilecert/bounds-violation"

def classifyKernelError (e : String) (hasSiteReports : Bool := true) : KernelErrorKind :=
  if e.startsWith "INT32-OFFSET-OVERFLOW" || e.startsWith "SHIFT-UB" || e.startsWith "DIV-BY-ZERO" then
    .overflow
  else if e.startsWith "LOOP-WAR-RACE" then
    .loopWarRace
  else if e.startsWith "strict mode:" then
    .strictCoverage
  else if hasSiteReports &&
      (e.startsWith "SMEM out-of-bounds" ||
       e.startsWith "Uninitialized SMEM read" ||
       e.startsWith "LDS out-of-bounds access" ||
       e.startsWith "Uninitialized LDS read" ||
       e.startsWith "Misaligned LDS " ||
       (e.startsWith "LDS " && fastHasSub e "bank conflict")) then
    .siteDuplicate
  else if e.startsWith "Uninitialized SMEM" || e.startsWith "Uninitialized LDS" then
    .uninitRead
  else if e.startsWith "Misaligned " || fastHasSub e "align=" then
    .alignmentTrap
  else if fastHasSub e "TMEM" || fastHasSub e "tmem" || fastHasSub e "cta_group" || fastHasSub e "tcgen05" then
    .tmemError
  else if fastHasSub e "wgmma" || fastHasSub e "descriptor" then
    .descriptorError
  else if fastHasSub e "unsupported on" || fastHasSub e "exceeds " then
    .isaLegality
  else
    .boundsViolation

end TileCert.Isa
