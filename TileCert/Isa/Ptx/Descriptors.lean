/-
  TileCert/Isa/Ptx/Descriptors.lean — Formal Hopper `wgmma.mma_async` and Blackwell
  `tcgen05.mma` (`UMMA::SmemDescriptor`) 64-bit descriptor models, `KnownBits64`,
  and universal known-bits descriptor certification theorems.
-/
import TileCert.Hardware.DescriptorModel
import TileCert.Isa.Ptx.Slicer

namespace TileCert.Isa

open TileCert.Hardware

/-! ### 6. Blackwell SM100 `tcgen05` TMEM Auditor & Whole-Module PTX Auditor -/

def parseTmemShape? (op : String) : Option TmemShape :=
  if hasSub op ".16x128b." then some .dp16x128b
  else if hasSub op ".16x256b." then some .dp16x256b
  else if hasSub op ".32x32b." then some .dp32x32b
  else if hasSub op ".16x64b." then some .dp16x64b
  else if hasSub op ".16x32bx2." then some .dp16x32bx2
  else none

def parseTmemMult? (op : String) : Option Nat := Id.run do
  for tok in op.splitOn "." do
    if tok.startsWith "x" then
      if let some n := (tok.drop 1).toString.toNat? then
        return some n
  return none

def parseTmemCpCols? (op : String) : Option Nat :=
  if hasSub op ".128x256b" || hasSub op ".4x256b" then some 8
  else if hasSub op ".128x128b" || hasSub op ".32x128b" || hasSub op ".64x128b" then some 4
  else none

structure PtxSiteResult where
  pc                    : Nat
  opcode                : String
  accessBytes           : Nat
  isStore               : Bool
  maxWay                : Nat
  bankConflictFree      : Bool
  activeMask            : Nat
  activeLanes           : Nat
  inLoop                : Bool
  hasLoopIv             : Bool
  affineKStride?        : Option Nat := none
  sampleAddrs           : Array Nat := #[]
  accessWidth           : AccessWidth := .b32
  affineK2Stride?       : Option Nat := none
  affineStageStride?    : Option (Nat × Nat) := none
  ivStrides             : List Nat := []
  stageMod              : Option Nat := none
  boundsOk              : Bool := true
  boundsViolationMaxEnd : Option Nat := none
  allocBytes            : Option Nat := none
  uninitRead            : Bool := false
  misaligned            : Bool := false
  writeRace             : Bool := false
  sourceFile            : Option String := none
  sourceLine            : Option Nat := none
  loopDepth             : Nat := 0
  excessWavefronts      : Nat := 0
  impactTier            : String := "clean"
  priorityScore         : Nat := 0
  hasAlignedBase        : Bool := false
  certExpr?             : Option SymPtxExpr := none
  kind                  : AccessKind := .load
  ptxasFusedWidth?      : Option AccessWidth := none
  ptxasFusedMaxWay?     : Option Nat := none
  hasUnresolvedGuard    : Bool := false
  compactionTriggered   : Bool := false
  deriving Repr

instance : Inhabited PtxSiteResult where
  default := {
    pc := 0, opcode := "", accessBytes := 4, isStore := false,
    maxWay := 1, bankConflictFree := true, activeMask := 0,
    activeLanes := 0, inLoop := false, hasLoopIv := false
  }

/-- Total shared-memory wavefronts for one warp execution of this site (`active base phases + excess conflict wavefronts`),
    accounting for both sparse-mask empty-phase skipping and Hopper/Ada/Blackwell quad compaction. -/
def PtxSiteResult.totalWavefronts (s : PtxSiteResult) : Nat :=
  let compacts := s.accessWidth.loadCompacts s.kind s.activeMask
  let nPh := s.accessWidth.phaseCount compacts
  let lpp := s.accessWidth.phaseLanes compacts
  let basePh := (List.range nPh).foldl (fun acc p =>
    let hasActive := (List.range lpp).any (fun k => s.activeMask.testBit (p * lpp + k))
    if hasActive then acc + 1 else acc) 0
  basePh + s.excessWavefronts

/-- Effective vector width after accounting for `ptxas` contiguous scalar fusion (`LDS.64`/`STS.128`). -/
def PtxSiteResult.effectiveWidth (s : PtxSiteResult) : AccessWidth :=
  s.ptxasFusedWidth?.getD s.accessWidth

private theorem foldl_max_ge_init {α : Type} (f : α → Nat) (xs : List α) :
    ∀ (m ex : Nat),
      m ≤ (xs.foldl (fun acc x => (max acc.1 (f x), acc.2 + (f x - 1))) (m, ex)).1 := by
  induction xs with
  | nil => intro m _; exact Nat.le_refl m
  | cons x xs ih =>
      intro m ex
      simp only [List.foldl]
      exact Nat.le_trans (Nat.le_max_left m (f x)) (ih (max m (f x)) (ex + (f x - 1)))

private theorem foldl_max_one_implies_excess_zero {α : Type} (f : α → Nat) (xs : List α) :
    ∀ (m ex : Nat), m ≥ 1 →
      (xs.foldl (fun acc x => (max acc.1 (f x), acc.2 + (f x - 1))) (m, ex)).1 = 1 →
      ex = 0 →
      (xs.foldl (fun acc x => (max acc.1 (f x), acc.2 + (f x - 1))) (m, ex)).2 = 0 := by
  induction xs with
  | nil => intro _ _ _ _ hex; exact hex
  | cons x xs ih =>
      intro m ex hm h1 hex
      simp only [List.foldl] at h1 ⊢
      have hge := foldl_max_ge_init f xs (max m (f x)) (ex + (f x - 1))
      have hmax_le : max m (f x) ≤ 1 := by omega
      have hfx : f x - 1 = 0 := by omega
      exact ih (max m (f x)) (ex + (f x - 1)) (by omega) h1 (by omega)

/-- **Optimal Wavefront Theorem (`fastMaskedBankStats_bcf_excess_zero`):**
    Whenever a site is verified bank-conflict-free (`(fastMaskedBankStats kind w mask addr).1 = true`),
    its excess conflict wavefronts are zero and total wavefronts equal the hardware minimum. -/
theorem fastMaskedBankStats_bcf_excess_zero (kind : AccessKind) (w : AccessWidth)
    (mask : Nat) (addr : Fin 32 → Nat)
    (h : (fastMaskedBankStats kind w mask addr).1 = true) :
    (fastMaskedBankStats kind w mask addr).2.2 = 0 := by
  unfold fastMaskedBankStats fastMaskedBankStatsC at h ⊢
  dsimp only at h ⊢
  have h1 : (List.foldl (fun acc (p : Fin (w.phaseCount (w.loadCompacts kind mask))) =>
      let pmw := match kind with
        | .load | .store => phaseLoadMaxWay 32 (warpPhaseEntriesC w (w.loadCompacts kind mask) mask addr p)
        | .atomic        => phaseStoreMaxWay 32 ((warpPhaseEntriesC w (w.loadCompacts kind mask) mask addr p).map Prod.fst)
      (max acc.1 pmw, acc.2 + (pmw - 1))) (1, 0) (List.finRange (w.phaseCount (w.loadCompacts kind mask)))).1 = 1 :=
    beq_iff_eq.mp h
  exact foldl_max_one_implies_excess_zero
    (fun (p : Fin (w.phaseCount (w.loadCompacts kind mask))) =>
      match kind with
      | .load | .store => phaseLoadMaxWay 32 (warpPhaseEntriesC w (w.loadCompacts kind mask) mask addr p)
      | .atomic        => phaseStoreMaxWay 32 ((warpPhaseEntriesC w (w.loadCompacts kind mask) mask addr p).map Prod.fst))
    (List.finRange (w.phaseCount (w.loadCompacts kind mask))) 1 0 (Nat.le_refl 1) h1 rfl

structure PtxGlobalSiteResult where
  pc                 : Nat
  opcode             : String
  accessBytes        : Nat
  isStore            : Bool
  distinctSectors32  : Nat
  idealSectors32     : Nat
  coalesced          : Bool
  inLoop             : Bool := false
  sourceFile         : Option String := none
  sourceLine         : Option Nat := none
  deriving Repr

/-! ### Formal Hopper `wgmma.mma_async` 64-Bit Matrix Descriptor Model & Known-Bits Slicer -/

/-- Reserved bits mask in NVIDIA Hopper `GmmaDescriptor` (`mma_sm90_desc.hpp:108-126`):
    bits `[15:14]`, `[31:30]`, `[48:46]`, and `[61:52]` MUST be zero. -/
def wgmmaReservedMask64 : UInt64 := 0x3FF1C000C000C000

/-- Exact Hopper `SM90::GMMA::LayoutType` decoding (`bits [63:62]`):
    `0 = INTERLEAVE`, `1 = B128`, `2 = B64`, `3 = B32`. -/
def decodeWgmmaLayoutType (lt : Nat) : TmaSwizzleMode :=
  match lt with
  | 0 => .disable
  | 1 => .b128_16B
  | 2 => .b64
  | 3 => .b32
  | _ => .disable

def wgmmaSwizzleModeName : TmaSwizzleMode → String
  | .disable  => "INTERLEAVE"
  | .b32      => "SWIZZLE_32B"
  | .b64      => "SWIZZLE_64B"
  | .b128_16B => "SWIZZLE_128B"
  | .b128_32B => "SWIZZLE_128B_32B"
  | .b128_64B => "SWIZZLE_128B_64B"

/-- Decoded fields of a 64-bit Hopper `wgmma` shared-memory matrix descriptor. -/
structure DecodedWgmmaDesc where
  raw64            : UInt64
  startAddrBytes   : Nat
  lboBytes         : Nat
  sboBytes         : Nat
  baseOffset       : Nat
  layoutTypeRaw    : Nat
  swizzleMode      : TmaSwizzleMode
  reservedBitsZero : Bool
  deriving Repr, BEq, DecidableEq

/-- Decode a 64-bit Hopper `GmmaDescriptor` word per `cute/arch/mma_sm90_desc.hpp`. -/
def decodeWgmmaDesc64 (raw : UInt64) : DecodedWgmmaDesc :=
  let startAddr := ((raw &&& 0x3FFF).toNat) <<< 4
  let lbo       := (((raw >>> 16) &&& 0x3FFF).toNat) <<< 4
  let sbo       := (((raw >>> 32) &&& 0x3FFF).toNat) <<< 4
  let baseOff   := ((raw >>> 49) &&& 0x7).toNat
  let ltRaw     := ((raw >>> 62) &&& 0x3).toNat
  {
    raw64            := raw
    startAddrBytes   := startAddr
    lboBytes         := lbo
    sboBytes         := sbo
    baseOffset       := baseOff
    layoutTypeRaw    := ltRaw
    swizzleMode      := decodeWgmmaLayoutType ltRaw
    reservedBitsZero := (raw &&& wgmmaReservedMask64) == 0
  }

/-- Hopper PTX ISA §9.7.14.5.15 `base_offset` bound per swizzle mode:
    `INTERLEAVE` / `B32` require `base_offset = 0`; `B64` requires `< 4`; `B128` requires `< 8`. -/
def validWgmmaBaseOffset (mode : TmaSwizzleMode) (bo : Nat) : Prop :=
  match mode with
  | .disable  => bo = 0
  | .b32      => bo = 0
  | .b64      => bo < 4
  | .b128_16B => bo < 8
  | _         => False

instance instDecidableValidWgmmaBaseOffset (mode : TmaSwizzleMode) (bo : Nat) :
    Decidable (validWgmmaBaseOffset mode bo) := by
  cases mode <;> unfold validWgmmaBaseOffset <;> infer_instance

/-- Formal Hopper `wgmma` matrix descriptor legality predicate linking PTX 64-bit descriptor
    fields directly to `TileCert.Hardware.DescriptorModel`. -/
def ValidWgmmaDesc (arch : GpuArch) (d : DecodedWgmmaDesc) : Prop :=
  arch.supportsWgmma = true ∧
  (tmaSwizzleOfMode d.swizzleMode).Valid ∧
  ValidTmaModeForArch arch d.swizzleMode ∧
  d.reservedBitsZero = true ∧
  0 < d.sboBytes ∧
  d.startAddrBytes % 16 = 0 ∧
  d.lboBytes % 16 = 0 ∧
  d.sboBytes % 16 = 0 ∧
  validWgmmaBaseOffset d.swizzleMode d.baseOffset

/-- Executable Hopper `wgmma` 64-bit matrix descriptor checker. -/
def checkWgmmaDesc64 (arch : GpuArch) (raw : UInt64) : Except String DecodedWgmmaDesc :=
  let d := decodeWgmmaDesc64 raw
  if !arch.supportsWgmma then
    .error s!"wgmma descriptor unsupported on {repr arch} (requires Hopper sm_90a)"
  else if !d.reservedBitsZero then
    .error s!"wgmma descriptor has non-zero reserved bits (raw={raw.toNat}, mask={wgmmaReservedMask64.toNat})"
  else if d.sboBytes == 0 then
    .error "wgmma descriptor has stride_byte_offset (SBO) = 0 (must be > 0)"
  else if !decide (validWgmmaBaseOffset d.swizzleMode d.baseOffset) then
    .error s!"wgmma descriptor base_offset={d.baseOffset} invalid for {wgmmaSwizzleModeName d.swizzleMode}"
  else if !decide (ValidTmaModeForArch arch d.swizzleMode) then
    .error s!"wgmma descriptor swizzle mode {wgmmaSwizzleModeName d.swizzleMode} unsupported on {repr arch}"
  else
    .ok d

private theorem decodeWgmmaLayoutType_valid (lt : Nat) :
    (tmaSwizzleOfMode (decodeWgmmaLayoutType lt)).Valid := by
  unfold decodeWgmmaLayoutType
  split <;> exact tmaSwizzleOfMode_valid _

private theorem shiftLeft4_mod16 (n : Nat) : (n <<< 4) % 16 = 0 := by
  rw [Nat.shiftLeft_eq]
  change (n * 16) % 16 = 0
  exact Nat.mul_mod_left n 16

/-- **Soundness Theorem (`checkWgmmaDesc64_sound`):**
    If `checkWgmmaDesc64 arch raw = .ok d`, then every Hopper hardware descriptor invariant
    (`arch.supportsWgmma`, valid involutive byte-space `Swizzle`, `ValidTmaModeForArch`,
    zero reserved bits, positive 16B-aligned `SBO`, 16B-aligned `start_addr`/`LBO`, and valid
    `base_offset`) holds formally. -/
theorem checkWgmmaDesc64_sound (arch : GpuArch) (raw : UInt64) (d : DecodedWgmmaDesc)
    (h : checkWgmmaDesc64 arch raw = .ok d) :
    ValidWgmmaDesc arch d := by
  unfold checkWgmmaDesc64 at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hArch hRes hSbo hBo hMode
  cases h
  have hArchT : arch.supportsWgmma = true := by
    cases hb : arch.supportsWgmma
    · simp [hb] at hArch
    · rfl
  have hResT : (decodeWgmmaDesc64 raw).reservedBitsZero = true := by
    cases hb : (decodeWgmmaDesc64 raw).reservedBitsZero
    · simp [hb] at hRes
    · rfl
  have hSboPos : 0 < (decodeWgmmaDesc64 raw).sboBytes := by
    have hNe : (decodeWgmmaDesc64 raw).sboBytes ≠ 0 := by
      intro hz
      simp [hz] at hSbo
    omega
  have hBoV : validWgmmaBaseOffset (decodeWgmmaDesc64 raw).swizzleMode (decodeWgmmaDesc64 raw).baseOffset := by
    cases hd : decide (validWgmmaBaseOffset (decodeWgmmaDesc64 raw).swizzleMode (decodeWgmmaDesc64 raw).baseOffset)
    · simp [hd] at hBo
    · exact of_decide_eq_true hd
  have hModeV : ValidTmaModeForArch arch (decodeWgmmaDesc64 raw).swizzleMode := by
    cases hd : decide (ValidTmaModeForArch arch (decodeWgmmaDesc64 raw).swizzleMode)
    · simp [hd] at hMode
    · exact of_decide_eq_true hd
  refine ⟨hArchT, decodeWgmmaLayoutType_valid _, hModeV, hResT, hSboPos,
          shiftLeft4_mod16 _, shiftLeft4_mod16 _, shiftLeft4_mod16 _, hBoV⟩

/-- 64-bit known-bits abstract domain for slicing `wgmma` descriptors even when the dynamic
    SMEM `start_address_` (`bits [13:0]`) is symbolic.
    Invariant: `(val &&& mask) = val`, and for every concrete word `x` matching `kb`,
    `(x &&& kb.mask) = (kb.val &&& kb.mask)`. -/
structure KnownBits64 where
  mask : UInt64
  val  : UInt64
  deriving Repr, BEq, DecidableEq, Inhabited

def KnownBits64.Matches (kb : KnownBits64) (x : UInt64) : Prop :=
  (x &&& kb.mask) = (kb.val &&& kb.mask)

def KnownBits64.top : KnownBits64 := ⟨0, 0⟩
def KnownBits64.const (c : UInt64) : KnownBits64 := ⟨0xFFFFFFFFFFFFFFFF, c⟩

def kbAnd (a b : KnownBits64) : KnownBits64 :=
  let aZero := a.mask &&& (~~~a.val)
  let bZero := b.mask &&& (~~~b.val)
  let bothKnown := a.mask &&& b.mask
  let m := aZero ||| bZero ||| bothKnown
  let v := (a.val &&& b.val) &&& m
  ⟨m, v⟩

def kbOr (a b : KnownBits64) : KnownBits64 :=
  let aOne := a.mask &&& a.val
  let bOne := b.mask &&& b.val
  let bothKnown := a.mask &&& b.mask
  let m := aOne ||| bOne ||| bothKnown
  let v := (aOne ||| bOne ||| (a.val ||| b.val)) &&& m
  ⟨m, v⟩

def kbXor (a b : KnownBits64) : KnownBits64 :=
  let m := a.mask &&& b.mask
  ⟨m, (a.val ^^^ b.val) &&& m⟩

def kbShl (a : KnownBits64) (sh : Nat) : KnownBits64 :=
  if sh ≥ 64 then ⟨0xFFFFFFFFFFFFFFFF, 0⟩
  else if sh == 0 then a
  else
    let s := UInt64.ofNat sh
    let lowOnes : UInt64 := (1 <<< s) - 1
    let m := (a.mask <<< s) ||| lowOnes
    let v := (a.val <<< s) &&& m
    ⟨m, v⟩

def kbShr (a : KnownBits64) (sh : Nat) : KnownBits64 :=
  if sh ≥ 64 then ⟨0xFFFFFFFFFFFFFFFF, 0⟩
  else if sh == 0 then a
  else
    let s := UInt64.ofNat sh
    let hiOnes : UInt64 := ~~~((1 <<< UInt64.ofNat (64 - sh)) - 1)
    let m := (a.mask >>> s) ||| hiOnes
    let v := (a.val >>> s) &&& m
    ⟨m, v⟩

/-- **Soundness of `kbAnd`:** every concrete `x &&& y` satisfies `kbAnd a b` whenever
    `x` matches `a` and `y` matches `b`. -/
theorem kbAnd_sound (a b : KnownBits64) (x y : UInt64)
    (hx : a.Matches x) (hy : b.Matches y) :
    (kbAnd a b).Matches (x &&& y) := by
  unfold KnownBits64.Matches kbAnd at *
  have hx' : x.toBitVec &&& a.mask.toBitVec = a.val.toBitVec &&& a.mask.toBitVec :=
    congrArg UInt64.toBitVec hx
  have hy' : y.toBitVec &&& b.mask.toBitVec = b.val.toBitVec &&& b.mask.toBitVec :=
    congrArg UInt64.toBitVec hy
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hxi := congrArg (fun bv : BitVec 64 => bv.getLsbD i) hx'
  have hyi := congrArg (fun bv : BitVec 64 => bv.getLsbD i) hy'
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_not,
    BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true, Bool.true_and] at hxi hyi ⊢
  cases hx0 : x.toBitVec.getLsbD i <;> cases hy0 : y.toBitVec.getLsbD i <;>
  cases ham : a.mask.toBitVec.getLsbD i <;> cases hbm : b.mask.toBitVec.getLsbD i <;>
  cases hav : a.val.toBitVec.getLsbD i <;> cases hbv : b.val.toBitVec.getLsbD i <;>
  simp_all

/-- **Soundness of `kbOr`:** every concrete `x ||| y` satisfies `kbOr a b` whenever
    `x` matches `a` and `y` matches `b`. -/
theorem kbOr_sound (a b : KnownBits64) (x y : UInt64)
    (hx : a.Matches x) (hy : b.Matches y) :
    (kbOr a b).Matches (x ||| y) := by
  unfold KnownBits64.Matches kbOr at *
  have hx' : x.toBitVec &&& a.mask.toBitVec = a.val.toBitVec &&& a.mask.toBitVec :=
    congrArg UInt64.toBitVec hx
  have hy' : y.toBitVec &&& b.mask.toBitVec = b.val.toBitVec &&& b.mask.toBitVec :=
    congrArg UInt64.toBitVec hy
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hxi := congrArg (fun bv : BitVec 64 => bv.getLsbD i) hx'
  have hyi := congrArg (fun bv : BitVec 64 => bv.getLsbD i) hy'
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or,
    BitVec.getLsbD_and, BitVec.getLsbD_or] at hxi hyi ⊢
  cases hx0 : x.toBitVec.getLsbD i <;> cases hy0 : y.toBitVec.getLsbD i <;>
  cases ham : a.mask.toBitVec.getLsbD i <;> cases hbm : b.mask.toBitVec.getLsbD i <;>
  cases hav : a.val.toBitVec.getLsbD i <;> cases hbv : b.val.toBitVec.getLsbD i <;>
  simp_all

/-- Per-site PTX `wgmma.mma_async` descriptor audit report. -/
structure PtxWgmmaDescResult where
  pc             : Nat
  opcode         : String
  operand        : String      -- "A" or "B"
  swizzleMode    : String
  lboBytes       : Option Nat := none
  sboBytes       : Option Nat := none
  baseOffset     : Option Nat := none
  startAddrBytes : Option Nat := none
  kbMask         : UInt64 := 0
  kbVal          : UInt64 := 0
  ok             : Bool := true
  errors         : Array String := #[]
  sourceFile     : Option String := none
  sourceLine     : Option Nat := none
  deriving Repr

/-! ### Formal Blackwell `tcgen05.mma` (`UMMA::SmemDescriptor`) 64-Bit Matrix Descriptor Model -/

/-- Reserved bits mask in NVIDIA Blackwell `UMMA::SmemDescriptor` (`mma_sm100_desc.hpp:101-135`):
    bits `[15:14]`, `[31:30]`, `[48]`, and `[60:53]` MUST be zero
    (bits `[47:46]` are `version_` = 1; bit `[52]` is `lbo_mode_`; bits `[63:61]` are 3-bit `layout_type_`). -/
def ummaReservedMask64 : UInt64 := 0x1FE10000C000C000

/-- Exact Blackwell `UMMA::LayoutType` 3-bit decoding (`bits [63:61]`):
    `0 = SWIZZLE_NONE`, `1 = SWIZZLE_128B_BASE32B`, `2 = SWIZZLE_128B`,
    `4 = SWIZZLE_64B`, `6 = SWIZZLE_32B`; `{3, 5, 7}` are illegal (`none`). -/
def decodeUmmaLayoutType? (lt : Nat) : Option TmaSwizzleMode :=
  match lt with
  | 0 => some .disable
  | 1 => some .b128_32B
  | 2 => some .b128_16B
  | 4 => some .b64
  | 6 => some .b32
  | _ => none

/-- Decoded fields of a 64-bit Blackwell `tcgen05` `UMMA::SmemDescriptor` word. -/
structure DecodedUmmaDesc where
  raw64            : UInt64
  startAddrBytes   : Nat
  lboBytes         : Nat
  sboBytes         : Nat
  version          : Nat
  baseOffset       : Nat
  lboMode          : Nat
  layoutTypeRaw    : Nat
  swizzleMode?     : Option TmaSwizzleMode
  reservedBitsZero : Bool
  deriving Repr, BEq, DecidableEq

/-- Decode a 64-bit Blackwell `UMMA::SmemDescriptor` per `cute/arch/mma_sm100_desc.hpp`. -/
def decodeUmmaDesc64 (raw : UInt64) : DecodedUmmaDesc :=
  let startAddr := ((raw &&& 0x3FFF).toNat) <<< 4
  let lbo       := (((raw >>> 16) &&& 0x3FFF).toNat) <<< 4
  let sbo       := (((raw >>> 32) &&& 0x3FFF).toNat) <<< 4
  let ver       := ((raw >>> 46) &&& 0x3).toNat
  let baseOff   := ((raw >>> 49) &&& 0x7).toNat
  let lboM      := ((raw >>> 52) &&& 0x1).toNat
  let ltRaw     := ((raw >>> 61) &&& 0x7).toNat
  {
    raw64            := raw
    startAddrBytes   := startAddr
    lboBytes         := lbo
    sboBytes         := sbo
    version          := ver
    baseOffset       := baseOff
    lboMode          := lboM
    layoutTypeRaw    := ltRaw
    swizzleMode?     := decodeUmmaLayoutType? ltRaw
    reservedBitsZero := (raw &&& ummaReservedMask64) == 0
  }

/-- Blackwell PTX ISA `base_offset` bound per UMMA swizzle mode. -/
def validUmmaBaseOffset (mode : TmaSwizzleMode) (bo : Nat) : Prop :=
  match mode with
  | .disable  => bo = 0
  | .b32      => bo = 0
  | .b64      => bo < 4
  | .b128_16B => bo < 8
  | .b128_32B => bo < 8
  | _         => False

instance instDecidableValidUmmaBaseOffset (mode : TmaSwizzleMode) (bo : Nat) :
    Decidable (validUmmaBaseOffset mode bo) := by
  cases mode <;> unfold validUmmaBaseOffset <;> infer_instance

/-- Formal Blackwell `tcgen05` `UMMA::SmemDescriptor` legality predicate linking PTX 64-bit
    descriptor fields directly to `TileCert.Hardware.DescriptorModel`. -/
def ValidUmmaDesc (arch : GpuArch) (d : DecodedUmmaDesc) (mode : TmaSwizzleMode) : Prop :=
  arch.supportsTcgen05 = true ∧
  d.swizzleMode? = some mode ∧
  (tmaSwizzleOfMode mode).Valid ∧
  ValidTmaModeForArch arch mode ∧
  d.version = 1 ∧
  d.reservedBitsZero = true ∧
  0 < d.sboBytes ∧
  d.startAddrBytes % 16 = 0 ∧
  d.lboBytes % 16 = 0 ∧
  d.sboBytes % 16 = 0 ∧
  validUmmaBaseOffset mode d.baseOffset

/-- Executable Blackwell `tcgen05` 64-bit SMEM descriptor checker. -/
def checkUmmaDesc64 (arch : GpuArch) (raw : UInt64) : Except String (DecodedUmmaDesc × TmaSwizzleMode) :=
  let d := decodeUmmaDesc64 raw
  if !arch.supportsTcgen05 then
    .error s!"tcgen05 UMMA descriptor unsupported on {repr arch} (requires Blackwell sm_100a/sm_103a/sm_110a)"
  else if !d.reservedBitsZero then
    .error s!"tcgen05 UMMA descriptor has non-zero reserved bits (raw={raw.toNat})"
  else if d.version != 1 then
    .error s!"tcgen05 UMMA descriptor version={d.version} != 1 (Blackwell requires bits [47:46] = 1)"
  else if d.sboBytes == 0 then
    .error "tcgen05 UMMA descriptor has stride_byte_offset (SBO) = 0 (must be > 0)"
  else
    match d.swizzleMode? with
    | none =>
        .error s!"tcgen05 UMMA descriptor has illegal layout_type={d.layoutTypeRaw} (valid: 0,1,2,4,6)"
    | some mode =>
        if !decide (validUmmaBaseOffset mode d.baseOffset) then
          .error s!"tcgen05 UMMA descriptor base_offset={d.baseOffset} invalid for {wgmmaSwizzleModeName mode}"
        else if !decide (ValidTmaModeForArch arch mode) then
          .error s!"tcgen05 UMMA descriptor swizzle mode {wgmmaSwizzleModeName mode} unsupported on {repr arch}"
        else
          .ok (d, mode)

private theorem decodeUmmaLayoutType_valid (lt : Nat) (m : TmaSwizzleMode)
    (h : decodeUmmaLayoutType? lt = some m) : (tmaSwizzleOfMode m).Valid := by
  unfold decodeUmmaLayoutType? at h
  split at h <;> cases h <;> exact tmaSwizzleOfMode_valid _

/-- **Soundness Theorem (`checkUmmaDesc64_sound`):**
    If `checkUmmaDesc64 arch raw = .ok (d, mode)`, then every Blackwell `UMMA::SmemDescriptor`
    hardware invariant (`arch.supportsTcgen05`, valid 3-bit `layout_type`, `version = 1`, zero
    reserved bits, positive 16B-aligned `SBO`, 16B-aligned `start_addr`/`LBO`, and valid
    `base_offset`) holds formally. -/
theorem checkUmmaDesc64_sound (arch : GpuArch) (raw : UInt64) (d : DecodedUmmaDesc)
    (mode : TmaSwizzleMode) (h : checkUmmaDesc64 arch raw = .ok (d, mode)) :
    ValidUmmaDesc arch d mode := by
  unfold checkUmmaDesc64 at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hArch hRes hVer hSbo
  cases hm : (decodeUmmaDesc64 raw).swizzleMode? with
  | none =>
      simp [hm] at h
  | some m =>
      simp only [hm] at h
      split at h
      · cases h
      split at h
      · cases h
      rename_i hBo hMode
      cases h
      have hArchT : arch.supportsTcgen05 = true := by
        cases hb : arch.supportsTcgen05
        · simp [hb] at hArch
        · rfl
      have hResT : (decodeUmmaDesc64 raw).reservedBitsZero = true := by
        cases hb : (decodeUmmaDesc64 raw).reservedBitsZero
        · simp [hb] at hRes
        · rfl
      have hVer1 : (decodeUmmaDesc64 raw).version = 1 := by
        by_cases hv : (decodeUmmaDesc64 raw).version = 1
        · exact hv
        · exfalso; apply hVer; simp [hv]
      have hSboPos : 0 < (decodeUmmaDesc64 raw).sboBytes := by
        have hNe : (decodeUmmaDesc64 raw).sboBytes ≠ 0 := by
          intro hz; simp [hz] at hSbo
        omega
      have hBoV : validUmmaBaseOffset mode (decodeUmmaDesc64 raw).baseOffset := by
        cases hd : decide (validUmmaBaseOffset mode (decodeUmmaDesc64 raw).baseOffset)
        · simp [hd] at hBo
        · exact of_decide_eq_true hd
      have hModeV : ValidTmaModeForArch arch mode := by
        cases hd : decide (ValidTmaModeForArch arch mode)
        · simp [hd] at hMode
        · exact of_decide_eq_true hd
      refine ⟨hArchT, hm, decodeUmmaLayoutType_valid _ mode hm, hModeV, hVer1, hResT, hSboPos,
              shiftLeft4_mod16 _, shiftLeft4_mod16 _, shiftLeft4_mod16 _, hBoV⟩

/-! ### Universal Known-Bits Descriptor Certification Theorems (for `--emit-cert`) -/

/-- Required known-bits mask to universally certify a Hopper `wgmma` descriptor over all
    dynamic `start_address_` (`bits [13:0]`): covers `[63:32]` + reserved `[31:30]` and `[15:14]`. -/
def wgmmaCertMask64 : UInt64 := 0xFFFFFFFFC000C000

/-- Required known-bits mask to universally certify a Blackwell `tcgen05` `umma` descriptor over
    all dynamic `start_address_` (`bits [13:0]`): covers `[63:32]` + reserved `[31:30]` and `[15:14]`. -/
def ummaCertMask64 : UInt64 := 0xFFFFFFFFC000C000

/-- Executable universal certificate check for a known-bits Hopper `wgmma` descriptor. -/
def checkWgmmaDescKbBool (arch : GpuArch) (kb : KnownBits64) : Bool :=
  ((kb.mask &&& wgmmaCertMask64) == wgmmaCertMask64) &&
  (match checkWgmmaDesc64 arch (kb.val &&& kb.mask) with
   | .ok _ => true
   | .error _ => false)

/-- Executable universal certificate check for a known-bits Blackwell `tcgen05` `umma` descriptor. -/
def checkUmmaDescKbBool (arch : GpuArch) (kb : KnownBits64) : Bool :=
  ((kb.mask &&& ummaCertMask64) == ummaCertMask64) &&
  (match checkUmmaDesc64 arch (kb.val &&& kb.mask) with
   | .ok _ => true
   | .error _ => false)

private theorem u64_and_eq_of_submask (x y m sub : UInt64)
    (hm : (m &&& sub) = sub) (hxy : (x &&& m) = (y &&& m)) :
    (x &&& sub) = (y &&& sub) := by
  have h1 : (x &&& m) &&& sub = (y &&& m) &&& sub := congrArg (· &&& sub) hxy
  rw [UInt64.and_assoc, UInt64.and_assoc, hm] at h1
  exact h1

private theorem u64_shr_and_eq_of_mask (x y : UInt64) (sh mask fieldMask : UInt64)
    (h : (x &&& fieldMask) = (y &&& fieldMask))
    (hspec : ∀ a : UInt64, ((a &&& fieldMask) >>> sh) &&& mask = (a >>> sh) &&& mask) :
    ((x >>> sh) &&& mask) = ((y >>> sh) &&& mask) := by
  rw [← hspec x, ← hspec y, h]

private theorem u64_field_eq_of_matches (raw v m sub : UInt64)
    (hm : (m &&& sub) = sub) (hmatch : (raw &&& m) = (v &&& m)) :
    (raw &&& sub) = ((v &&& m) &&& sub) := by
  have h1 := u64_and_eq_of_submask raw v m sub hm hmatch
  have h2 : (v &&& m) &&& sub = v &&& sub := by rw [UInt64.and_assoc, hm]
  rw [h2]
  exact h1

private theorem u64_submask_of_cert (m cert sub : UInt64)
    (hcm : (m &&& cert) = cert) (hsub : (cert &&& sub) = sub) :
    (m &&& sub) = sub := by
  have h1 : (m &&& cert) &&& sub = cert &&& sub := congrArg (· &&& sub) hcm
  rw [UInt64.and_assoc, hsub] at h1
  exact h1

private theorem wgmma_res_submask : (wgmmaCertMask64 &&& wgmmaReservedMask64) = wgmmaReservedMask64 := by
  decide

private theorem wgmma_sbo_submask : (wgmmaCertMask64 &&& 0x00003FFF00000000) = 0x00003FFF00000000 := by
  decide

private theorem wgmma_bo_submask : (wgmmaCertMask64 &&& 0x000E000000000000) = 0x000E000000000000 := by
  decide

private theorem wgmma_lt_submask : (wgmmaCertMask64 &&& 0xC000000000000000) = 0xC000000000000000 := by
  decide

private theorem umma_res_submask : (ummaCertMask64 &&& ummaReservedMask64) = ummaReservedMask64 := by
  decide

private theorem umma_sbo_submask : (ummaCertMask64 &&& 0x00003FFF00000000) = 0x00003FFF00000000 := by
  decide

private theorem umma_ver_submask : (ummaCertMask64 &&& 0x0000C00000000000) = 0x0000C00000000000 := by
  decide

private theorem umma_bo_submask : (ummaCertMask64 &&& 0x000E000000000000) = 0x000E000000000000 := by
  decide

private theorem umma_lt_submask : (ummaCertMask64 &&& 0xE000000000000000) = 0xE000000000000000 := by
  decide

private theorem u64_extract_eq_of_and (x y sh mask fmask : UInt64)
    (hsh : sh.toNat < 64)
    (hfm : ∀ i : Nat, i < 64 → (mask.toBitVec.getLsbD i = true) →
      (fmask.toBitVec.getLsbD (sh.toNat + i) = true))
    (h : (x &&& fmask) = (y &&& fmask)) :
    ((x >>> sh) &&& mask) = ((y >>> sh) &&& mask) := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have heq := congrArg (fun u : UInt64 => u.toBitVec.getLsbD (sh.toNat + i)) h
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_shiftRight, BitVec.getLsbD_and] at heq ⊢
  cases hm : mask.toBitVec.getLsbD i
  · simp
  · have hfb := hfm i hi hm
    simp [hfb] at heq
    simp [Nat.mod_eq_of_lt hsh]
    exact heq

/-- **Universal Known-Bits Hopper `wgmma` Certification Theorem (`checkWgmmaDescKbBool_sound`):**
    Whenever `checkWgmmaDescKbBool arch kb = true`, **every** concrete 64-bit descriptor `raw`
    matching `kb` (across all possible dynamic SMEM `start_address_` values) satisfies `ValidWgmmaDesc`. -/
theorem checkWgmmaDescKbBool_sound (arch : GpuArch) (kb : KnownBits64)
    (h : checkWgmmaDescKbBool arch kb = true) :
    ∀ raw : UInt64, kb.Matches raw → ValidWgmmaDesc arch (decodeWgmmaDesc64 raw) := by
  unfold checkWgmmaDescKbBool at h
  have hAnd := Bool.and_eq_true_iff.mp h
  have hMask : (kb.mask &&& wgmmaCertMask64) = wgmmaCertMask64 := by
    exact beq_iff_eq.mp hAnd.1
  cases hc : checkWgmmaDesc64 arch (kb.val &&& kb.mask) with
  | error _ => simp [hc] at hAnd
  | ok rep =>
      have hRep : ValidWgmmaDesc arch rep := checkWgmmaDesc64_sound arch (kb.val &&& kb.mask) rep hc
      have hRepEq : rep = decodeWgmmaDesc64 (kb.val &&& kb.mask) := by
        unfold checkWgmmaDesc64 at hc
        dsimp only at hc
        repeat (split at hc; · cases hc)
        cases hc; rfl
      subst hRepEq
      intro raw hMatch
      have hMatch' : (raw &&& kb.mask) = (kb.val &&& kb.mask) := hMatch
      let c := kb.val &&& kb.mask
      have hResEq : (raw &&& wgmmaReservedMask64) = (c &&& wgmmaReservedMask64) :=
        u64_field_eq_of_matches raw kb.val kb.mask wgmmaReservedMask64
          (u64_submask_of_cert kb.mask wgmmaCertMask64 wgmmaReservedMask64 hMask wgmma_res_submask) hMatch'
      have hSboEq : ((raw >>> (32 : UInt64)) &&& (0x3FFF : UInt64)) = ((c >>> (32 : UInt64)) &&& (0x3FFF : UInt64)) :=
        u64_extract_eq_of_and raw c 32 0x3FFF 0x00003FFF00000000 (by decide)
          (by intro i hi; revert i; decide)
          (u64_field_eq_of_matches raw kb.val kb.mask 0x00003FFF00000000
            (u64_submask_of_cert kb.mask wgmmaCertMask64 0x00003FFF00000000 hMask wgmma_sbo_submask) hMatch')
      have hBoEq : ((raw >>> (49 : UInt64)) &&& (0x7 : UInt64)) = ((c >>> (49 : UInt64)) &&& (0x7 : UInt64)) :=
        u64_extract_eq_of_and raw c 49 0x7 0x000E000000000000 (by decide)
          (by intro i hi; revert i; decide)
          (u64_field_eq_of_matches raw kb.val kb.mask 0x000E000000000000
            (u64_submask_of_cert kb.mask wgmmaCertMask64 0x000E000000000000 hMask wgmma_bo_submask) hMatch')
      have hLtEq : ((raw >>> (62 : UInt64)) &&& (0x3 : UInt64)) = ((c >>> (62 : UInt64)) &&& (0x3 : UInt64)) :=
        u64_extract_eq_of_and raw c 62 0x3 0xC000000000000000 (by decide)
          (by intro i hi; revert i; decide)
          (u64_field_eq_of_matches raw kb.val kb.mask 0xC000000000000000
            (u64_submask_of_cert kb.mask wgmmaCertMask64 0xC000000000000000 hMask wgmma_lt_submask) hMatch')
      obtain ⟨hA, hSw, hTm, hRes, hSbo, _, _, _, hBo⟩ := hRep
      unfold decodeWgmmaDesc64 at hSw hTm hRes hSbo hBo
      dsimp only at hSw hTm hRes hSbo hBo
      unfold ValidWgmmaDesc decodeWgmmaDesc64
      dsimp only
      rw [hLtEq, hResEq, hSboEq, hBoEq]
      exact ⟨hA, hSw, hTm, hRes, hSbo, shiftLeft4_mod16 _, shiftLeft4_mod16 _, shiftLeft4_mod16 _, hBo⟩

/-- **Universal Known-Bits Blackwell `tcgen05` `umma` Certification Theorem (`checkUmmaDescKbBool_sound`):**
    Whenever `checkUmmaDescKbBool arch kb = true`, **every** concrete 64-bit descriptor `raw`
    matching `kb` (across all dynamic SMEM `start_address_` values) satisfies `ValidUmmaDesc`. -/
theorem checkUmmaDescKbBool_sound (arch : GpuArch) (kb : KnownBits64)
    (h : checkUmmaDescKbBool arch kb = true) :
    ∀ raw : UInt64, kb.Matches raw → ∃ mode, ValidUmmaDesc arch (decodeUmmaDesc64 raw) mode := by
  unfold checkUmmaDescKbBool at h
  have hAnd := Bool.and_eq_true_iff.mp h
  have hMask : (kb.mask &&& ummaCertMask64) = ummaCertMask64 := beq_iff_eq.mp hAnd.1
  cases hc : checkUmmaDesc64 arch (kb.val &&& kb.mask) with
  | error _ => simp [hc] at hAnd
  | ok pair =>
      rcases pair with ⟨rep, mode⟩
      have hRep : ValidUmmaDesc arch rep mode := checkUmmaDesc64_sound arch (kb.val &&& kb.mask) rep mode hc
      have hRepEq : rep = decodeUmmaDesc64 (kb.val &&& kb.mask) := by
        unfold checkUmmaDesc64 at hc
        dsimp only at hc
        split at hc; · cases hc
        split at hc; · cases hc
        split at hc; · cases hc
        split at hc; · cases hc
        cases hm : (decodeUmmaDesc64 (kb.val &&& kb.mask)).swizzleMode? with
        | none => simp [hm] at hc
        | some m =>
            simp only [hm] at hc
            split at hc; · cases hc
            split at hc; · cases hc
            cases hc; rfl
      subst hRepEq
      intro raw hMatch
      have hMatch' : (raw &&& kb.mask) = (kb.val &&& kb.mask) := hMatch
      let c := kb.val &&& kb.mask
      have hResEq : (raw &&& ummaReservedMask64) = (c &&& ummaReservedMask64) :=
        u64_field_eq_of_matches raw kb.val kb.mask ummaReservedMask64
          (u64_submask_of_cert kb.mask ummaCertMask64 ummaReservedMask64 hMask umma_res_submask) hMatch'
      have hSboEq : ((raw >>> (32 : UInt64)) &&& (0x3FFF : UInt64)) = ((c >>> (32 : UInt64)) &&& (0x3FFF : UInt64)) :=
        u64_extract_eq_of_and raw c 32 0x3FFF 0x00003FFF00000000 (by decide)
          (by intro i hi; revert i; decide)
          (u64_field_eq_of_matches raw kb.val kb.mask 0x00003FFF00000000
            (u64_submask_of_cert kb.mask ummaCertMask64 0x00003FFF00000000 hMask umma_sbo_submask) hMatch')
      have hVerEq : ((raw >>> (46 : UInt64)) &&& (0x3 : UInt64)) = ((c >>> (46 : UInt64)) &&& (0x3 : UInt64)) :=
        u64_extract_eq_of_and raw c 46 0x3 0x0000C00000000000 (by decide)
          (by intro i hi; revert i; decide)
          (u64_field_eq_of_matches raw kb.val kb.mask 0x0000C00000000000
            (u64_submask_of_cert kb.mask ummaCertMask64 0x0000C00000000000 hMask umma_ver_submask) hMatch')
      have hBoEq : ((raw >>> (49 : UInt64)) &&& (0x7 : UInt64)) = ((c >>> (49 : UInt64)) &&& (0x7 : UInt64)) :=
        u64_extract_eq_of_and raw c 49 0x7 0x000E000000000000 (by decide)
          (by intro i hi; revert i; decide)
          (u64_field_eq_of_matches raw kb.val kb.mask 0x000E000000000000
            (u64_submask_of_cert kb.mask ummaCertMask64 0x000E000000000000 hMask umma_bo_submask) hMatch')
      have hLtEq : ((raw >>> (61 : UInt64)) &&& (0x7 : UInt64)) = ((c >>> (61 : UInt64)) &&& (0x7 : UInt64)) :=
        u64_extract_eq_of_and raw c 61 0x7 0xE000000000000000 (by decide)
          (by intro i hi; revert i; decide)
          (u64_field_eq_of_matches raw kb.val kb.mask 0xE000000000000000
            (u64_submask_of_cert kb.mask ummaCertMask64 0xE000000000000000 hMask umma_lt_submask) hMatch')
      obtain ⟨hA, hSwM, hSw, hTm, hVer, hRes, hSbo, _, _, _, hBo⟩ := hRep
      unfold decodeUmmaDesc64 at hSwM hVer hRes hSbo hBo
      dsimp only at hSwM hVer hRes hSbo hBo
      refine ⟨mode, ?_⟩
      unfold ValidUmmaDesc decodeUmmaDesc64
      dsimp only
      rw [hLtEq, hVerEq, hResEq, hSboEq, hBoEq]
      exact ⟨hA, hSwM, hSw, hTm, hVer, hRes, hSbo, shiftLeft4_mod16 _, shiftLeft4_mod16 _, shiftLeft4_mod16 _, hBo⟩

/-- Upper-32-bit known mask for descriptors constructed as `{dynamic_lo32, const_hi32}`
    (e.g. Blackwell `tcgen05` `mov.b64 b0d, {b0lo, 0x40004040}` or Hopper `mov.b64 %rd, {%rlo, 0x40000040}`). -/
def descUpperCertMask64 : UInt64 := 0xFFFFFFFF00000000

/-- Low-32-bit reserved bit-pairs (`bits [31:30]` and `[15:14]`) in both Hopper `GmmaDescriptor`
    and Blackwell `UMMA::SmemDescriptor`. -/
def descLowResMask64 : UInt64 := 0x00000000C000C000

/-- Combine a known-bits state with the explicit hypothesis that low reserved bits `[31:30]`/`[15:14]` are zero. -/
def kbAssumeLowResZero (kb : KnownBits64) : KnownBits64 :=
  ⟨kb.mask ||| descLowResMask64, (kb.val &&& kb.mask) &&& (~~~descLowResMask64)⟩

def checkWgmmaDescHiKbBool (arch : GpuArch) (kb : KnownBits64) : Bool :=
  ((kb.mask &&& descUpperCertMask64) == descUpperCertMask64) &&
  checkWgmmaDescKbBool arch (kbAssumeLowResZero kb)

def checkUmmaDescHiKbBool (arch : GpuArch) (kb : KnownBits64) : Bool :=
  ((kb.mask &&& descUpperCertMask64) == descUpperCertMask64) &&
  checkUmmaDescKbBool arch (kbAssumeLowResZero kb)

private theorem kbAssumeLowResZero_matches (kb : KnownBits64) (raw : UInt64)
    (hMatch : kb.Matches raw) (hLow : (raw &&& descLowResMask64) = 0) :
    (kbAssumeLowResZero kb).Matches raw := by
  unfold KnownBits64.Matches kbAssumeLowResZero at *
  have h1 : (raw &&& kb.mask) = (kb.val &&& kb.mask) := hMatch
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi1 := congrArg (fun u : UInt64 => u.toBitVec.getLsbD i) h1
  have hi2 := congrArg (fun u : UInt64 => u.toBitVec.getLsbD i) hLow
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_not,
    BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, decide_true, Bool.true_and] at hi1 hi2 ⊢
  cases hr : raw.toBitVec.getLsbD i <;>
  cases hm : kb.mask.toBitVec.getLsbD i <;>
  cases hv : kb.val.toBitVec.getLsbD i <;>
  cases hl : descLowResMask64.toBitVec.getLsbD i <;>
  simp_all

/-- **Upper-Half Hopper `wgmma` Certification Theorem (`checkWgmmaDescHiKbBool_sound`):**
    When bits `[63:32]` are statically known and valid, every concrete descriptor `raw` matching `kb`
    whose dynamic low 32-bit half keeps reserved bits `[31:30]`/`[15:14]` zero satisfies `ValidWgmmaDesc`. -/
theorem checkWgmmaDescHiKbBool_sound (arch : GpuArch) (kb : KnownBits64)
    (h : checkWgmmaDescHiKbBool arch kb = true) :
    ∀ raw : UInt64, kb.Matches raw → (raw &&& descLowResMask64) = 0 →
      ValidWgmmaDesc arch (decodeWgmmaDesc64 raw) := by
  unfold checkWgmmaDescHiKbBool at h
  have hAnd := Bool.and_eq_true_iff.mp h
  intro raw hMatch hLow
  exact checkWgmmaDescKbBool_sound arch (kbAssumeLowResZero kb) hAnd.2 raw
    (kbAssumeLowResZero_matches kb raw hMatch hLow)

/-- **Upper-Half Blackwell `tcgen05` `umma` Certification Theorem (`checkUmmaDescHiKbBool_sound`):**
    When bits `[63:32]` are statically known and valid (e.g. `mov.b64 b0d, {b0lo, 0x40004040}`),
    every concrete descriptor `raw` matching `kb` whose dynamic low 32-bit half keeps reserved bits
    `[31:30]`/`[15:14]` zero satisfies `ValidUmmaDesc`. -/
theorem checkUmmaDescHiKbBool_sound (arch : GpuArch) (kb : KnownBits64)
    (h : checkUmmaDescHiKbBool arch kb = true) :
    ∀ raw : UInt64, kb.Matches raw → (raw &&& descLowResMask64) = 0 →
      ∃ mode, ValidUmmaDesc arch (decodeUmmaDesc64 raw) mode := by
  unfold checkUmmaDescHiKbBool at h
  have hAnd := Bool.and_eq_true_iff.mp h
  intro raw hMatch hLow
  exact checkUmmaDescKbBool_sound arch (kbAssumeLowResZero kb) hAnd.2 raw
    (kbAssumeLowResZero_matches kb raw hMatch hLow)

/-- Per-site PTX `tcgen05.mma` (`UMMA::SmemDescriptor`) audit report. -/
structure PtxUmmaDescResult where
  pc             : Nat
  opcode         : String
  operand        : String      -- "A" or "B"
  swizzleMode    : String
  version        : Option Nat := none
  lboBytes       : Option Nat := none
  sboBytes       : Option Nat := none
  baseOffset     : Option Nat := none
  startAddrBytes : Option Nat := none
  kbMask         : UInt64 := 0
  kbVal          : UInt64 := 0
  ok             : Bool := true
  errors         : Array String := #[]
  sourceFile     : Option String := none
  sourceLine     : Option Nat := none
  deriving Repr

def parseU64Const? (tok0 : String) : Option UInt64 :=
  let t0 := trimS tok0
  let t :=
    if t0.endsWith "ULL" || t0.endsWith "ull" then (t0.dropEnd 3).toString
    else if t0.endsWith "UL" || t0.endsWith "ul" || t0.endsWith "LL" || t0.endsWith "ll" then (t0.dropEnd 2).toString
    else if t0.endsWith "U" || t0.endsWith "u" || t0.endsWith "L" || t0.endsWith "l" then (t0.dropEnd 1).toString
    else t0
  match parseIntConst? t with
  | some v =>
      if v ≥ 0 then some (UInt64.ofNat v.toNat)
      else
        let mod64 : Int := (1 : Int) <<< 64
        let u := ((v % mod64) + mod64) % mod64
        some (UInt64.ofNat u.toNat)
  | none => none

def gpuArchFromPtxStr (arch : String) : GpuArch :=
  let a := arch.toLower
  if a.startsWith "sm_80" then .sm80
  else if a.startsWith "sm_86" || a.startsWith "sm_87" then .sm86
  else if a.startsWith "sm_89" then .sm89
  else if a.startsWith "sm_90" then .sm90
  else if a.startsWith "sm_103" then .sm103
  else if a.startsWith "sm_107" then .sm107
  else if a.startsWith "sm_101" || a.startsWith "sm_110" then .sm110
  else if a.startsWith "sm_100" then .sm100
  else if a.startsWith "sm_120" || a.startsWith "sm_121" then .sm120
  else .sm90

partial def slicePtxKnownBits64M (k : ParsedPtxKernel) (cfg : PtxCfg)
    (allDefs : Std.HashMap String (Array Nat)) (tok0 : String) (atPc depth : Nat)
    (active : List String) : StateM (Std.HashMap Nat KnownBits64) (KnownBits64 × Bool) := do
  if depth > 48 then return (KnownBits64.top, false)
  let tok := trimS tok0
  match parseU64Const? tok with
  | some c => return (KnownBits64.const c, true)
  | none =>
    if active.contains tok then return (KnownBits64.top, false)
    let rdefs := reachingDefs allDefs cfg tok atPc
    match rdefs.toList with
    | [dPc] =>
        let memo ← get
        if let some cached := memo[dPc]? then
          return (cached, true)
        let d := k.insts[dPc]!
        let dop := d.opcode
        let bop := fastBeforeDot dop
        let recTok (t : String) :=
          slicePtxKnownBits64M k cfg allDefs t dPc (depth + 1) (tok :: active)
        let (res, cacheable) ←
          if bop == "mov" && d.srcs.size > 0 then
            match parsePtxRegTuple? d.srcs[0]! with
            | some elems =>
                if elems.size == 2 && dop.endsWith "64" then
                  let (lo0, c0) ← recTok elems[0]!
                  let (hi0, c1) ← recTok elems[1]!
                  let lo := kbAnd lo0 (KnownBits64.const 0xFFFFFFFF)
                  let hi := kbShl hi0 32
                  pure (kbOr lo hi, c0 && c1)
                else pure (KnownBits64.top, true)
            | none => recTok d.srcs[0]!
          else if bop == "cvt" && d.srcs.size > 0 then
            let (sv, c0) ← recTok d.srcs[0]!
            if dop.startsWith "cvt.u64.u32" || dop.startsWith "cvt.u64.b32" then
              pure (kbAnd sv (KnownBits64.const 0xFFFFFFFF), c0)
            else if dop.startsWith "cvt.u64.u16" then
              pure (kbAnd sv (KnownBits64.const 0xFFFF), c0)
            else if dop.startsWith "cvt.u32." || dop.startsWith "cvt.s32." || dop.startsWith "cvt.b32." then
              pure (kbAnd sv (KnownBits64.const 0xFFFFFFFF), c0)
            else pure (sv, c0)
          else if bop == "cvta" && d.srcs.size > 0 then
            if hasSub dop ".shared" then
              let (sv, c0) ← recTok d.srcs[0]!
              pure (kbAnd sv (KnownBits64.const 0xFFFFFFFF), c0)
            else pure (KnownBits64.top, true)
          else if bop == "or" && d.srcs.size ≥ 2 then
            let (a, c0) ← recTok d.srcs[0]!
            let (b, c1) ← recTok d.srcs[1]!
            pure (kbOr a b, c0 && c1)
          else if bop == "and" && d.srcs.size ≥ 2 then
            let (a, c0) ← recTok d.srcs[0]!
            let (b, c1) ← recTok d.srcs[1]!
            pure (kbAnd a b, c0 && c1)
          else if bop == "xor" && d.srcs.size ≥ 2 then
            let (a, c0) ← recTok d.srcs[0]!
            let (b, c1) ← recTok d.srcs[1]!
            pure (kbXor a b, c0 && c1)
          else if bop == "shl" && d.srcs.size ≥ 2 then
            let (a, c0) ← recTok d.srcs[0]!
            let (b, c1) ← recTok d.srcs[1]!
            if b.mask == 0xFFFFFFFFFFFFFFFF then
              let r := kbShl a b.val.toNat
              pure (if dop.endsWith "32" then kbAnd r (KnownBits64.const 0xFFFFFFFF) else r, c0 && c1)
            else pure (KnownBits64.top, c0 && c1)
          else if bop == "shr" && d.srcs.size ≥ 2 && (hasSub dop ".u" || hasSub dop ".b") then
            let (a, c0) ← recTok d.srcs[0]!
            let (b, c1) ← recTok d.srcs[1]!
            if b.mask == 0xFFFFFFFFFFFFFFFF then
              let a' := if dop.endsWith "32" then kbAnd a (KnownBits64.const 0xFFFFFFFF) else a
              pure (kbShr a' b.val.toNat, c0 && c1)
            else pure (KnownBits64.top, c0 && c1)
          else if bop == "add" && d.srcs.size ≥ 2 then
            let (a, c0) ← recTok d.srcs[0]!
            let (b, c1) ← recTok d.srcs[1]!
            let okC := c0 && c1
            if a.mask == 0xFFFFFFFFFFFFFFFF && b.mask == 0xFFFFFFFFFFFFFFFF then
              pure (KnownBits64.const (a.val + b.val), okC)
            else
              let (baseKb, offKb) := if b.mask == 0xFFFFFFFFFFFFFFFF then (a, b) else (b, a)
              if offKb.mask == 0xFFFFFFFFFFFFFFFF then
                let c := offKb.val
                let hi50 : UInt64 := 0xFFFFFFFFFFFFC000
                if ((baseKb.mask &&& hi50) == hi50) && ((baseKb.val &&& hi50) == 0) &&
                   ((c &&& 0xC000) == 0) then
                  let cLo := c &&& 0x3FFF
                  let unknownLo := (~~~baseKb.mask) &&& 0x3FFF
                  let lowBound := unknownLo &&& (0 - unknownLo)
                  let lowMask := lowBound - 1
                  let baseLow := baseKb.val &&& lowMask
                  if cLo == 0 then
                    pure (kbOr baseKb offKb, okC)
                  else if unknownLo != 0 && cLo < lowBound && baseLow + cLo < lowBound then
                    let m := baseKb.mask ||| hi50
                    let v := ((baseKb.val &&& (~~~lowMask)) ||| (baseLow + cLo) ||| (c &&& hi50)) &&& m
                    pure (⟨m, v⟩, okC)
                  else
                    pure (⟨0xFFFFFFFFFFFF0000, c &&& 0xFFFFFFFFFFFF0000⟩, okC)
                else if c < 0x4000 &&
                   ((baseKb.mask &&& 0xC000) == 0xC000) && ((baseKb.val &&& 0xC000) == 0) then
                  let unknownLo := (~~~baseKb.mask) &&& 0x3FFF
                  let lowBound := unknownLo &&& (0 - unknownLo)
                  let lowMask := lowBound - 1
                  let baseLow := baseKb.val &&& lowMask
                  if c == 0 then
                    pure (baseKb, okC)
                  else if unknownLo != 0 && c < lowBound && baseLow + c < lowBound then
                    let v := ((baseKb.val &&& (~~~lowMask)) ||| (baseLow + c)) &&& baseKb.mask
                    pure (⟨baseKb.mask, v⟩, okC)
                  else
                    pure (⟨baseKb.mask &&& 0xFFFFFFFFFFFF0000, baseKb.val &&& 0xFFFFFFFFFFFF0000⟩, okC)
                else pure (KnownBits64.top, okC)
              else pure (KnownBits64.top, okC)
          else if (ptxShflModeOf? dop).isSome && d.srcs.size > 0 then
            recTok d.srcs[0]!
          else if bop == "bfi" && d.srcs.size ≥ 4 then
            let (f, c0) ← recTok d.srcs[0]!
            let (a, c1) ← recTok d.srcs[1]!
            let (p, c2) ← recTok d.srcs[2]!
            let (l, c3) ← recTok d.srcs[3]!
            let okC := c0 && c1 && c2 && c3
            if p.mask == 0xFFFFFFFFFFFFFFFF && l.mask == 0xFFFFFFFFFFFFFFFF then
              let pos := p.val.toNat
              let len := l.val.toNat
              if pos < 64 && len > 0 && pos + len ≤ 64 then
                let fieldMask : UInt64 := if len == 64 then 0xFFFFFFFFFFFFFFFF else (1 <<< UInt64.ofNat len) - 1
                let placedMask : UInt64 := fieldMask <<< UInt64.ofNat pos
                let keepA := kbAnd a (KnownBits64.const (~~~placedMask))
                let insF := kbShl (kbAnd f (KnownBits64.const fieldMask)) pos
                pure (kbOr keepA insF, okC)
              else pure (KnownBits64.top, okC)
            else pure (KnownBits64.top, okC)
          else pure (KnownBits64.top, true)
        if cacheable then
          modify fun m => m.insert dPc res
        return (res, cacheable)
    | _ => return (KnownBits64.top, true)

/-- Validate all known fields of a sliced 64-bit Hopper `wgmma` matrix descriptor. -/
def evaluateWgmmaDescKb (arch : GpuArch) (pc : Nat) (opcode operand : String)
    (kb : KnownBits64) (srcFile : Option String) (srcLine : Option Nat) :
    Option PtxWgmmaDescResult :=
  let ltMask : UInt64 := 0xC000000000000000
  let sboMask : UInt64 := 0x00003FFF00000000
  let lboMask : UInt64 := 0x000000003FFF0000
  let boMask  : UInt64 := 0x000E000000000000
  let saMask  : UInt64 := 0x0000000000003FFF
  let ltKnown  := (kb.mask &&& ltMask) == ltMask
  let sboKnown := (kb.mask &&& sboMask) == sboMask
  let lboKnown := (kb.mask &&& lboMask) == lboMask
  let boKnown  := (kb.mask &&& boMask) == boMask
  let saKnown  := (kb.mask &&& saMask) == saMask
  let resNonZero := ((kb.mask &&& kb.val) &&& wgmmaReservedMask64) != 0
  if !(ltKnown || sboKnown || lboKnown || resNonZero) then none
  else Id.run do
    let mut errs : Array String := #[]
    if !arch.supportsWgmma then
      errs := errs.push s!"wgmma.mma_async ({operand} desc) unsupported on {repr arch} (requires Hopper sm_90a)"
    if resNonZero then
      errs := errs.push s!"wgmma {operand} descriptor has non-zero reserved bit(s) (bits [15:14]/[31:30]/[48:46]/[61:52])"
    let modeOpt : Option TmaSwizzleMode :=
      if ltKnown then some (decodeWgmmaLayoutType (((kb.val >>> 62) &&& 0x3).toNat))
      else none
    let sboOpt : Option Nat :=
      if sboKnown then some ((((kb.val >>> 32) &&& 0x3FFF).toNat) <<< 4)
      else none
    let lboOpt : Option Nat :=
      if lboKnown then some ((((kb.val >>> 16) &&& 0x3FFF).toNat) <<< 4)
      else none
    let boOpt : Option Nat :=
      if boKnown then some (((kb.val >>> 49) &&& 0x7).toNat)
      else none
    let saOpt : Option Nat :=
      if saKnown then some (((kb.val &&& 0x3FFF).toNat) <<< 4)
      else none
    if let some sbo := sboOpt then
      if sbo == 0 then
        errs := errs.push s!"wgmma {operand} descriptor has SBO = 0 (stride_byte_offset must be > 0)"
    match modeOpt, boOpt with
    | some mode, some bo =>
        if !decide (validWgmmaBaseOffset mode bo) then
          errs := errs.push s!"wgmma {operand} descriptor base_offset={bo} invalid for {wgmmaSwizzleModeName mode}"
    | _, _ => pure ()
    let modeName := match modeOpt with
      | some m => wgmmaSwizzleModeName m
      | none => "UNKNOWN"
    return some {
      pc := pc, opcode := opcode, operand := operand, swizzleMode := modeName,
      lboBytes := lboOpt, sboBytes := sboOpt, baseOffset := boOpt, startAddrBytes := saOpt,
      kbMask := kb.mask, kbVal := kb.val,
      ok := errs.isEmpty, errors := errs, sourceFile := srcFile, sourceLine := srcLine
    }

/-- Validate all known fields of a sliced 64-bit Blackwell `tcgen05` `UMMA::SmemDescriptor`. -/
def evaluateUmmaDescKb (arch : GpuArch) (pc : Nat) (opcode operand : String)
    (kb : KnownBits64) (srcFile : Option String) (srcLine : Option Nat) :
    Option PtxUmmaDescResult :=
  let ltMask  : UInt64 := 0xE000000000000000
  let sboMask : UInt64 := 0x00003FFF00000000
  let verMask : UInt64 := 0x0000C00000000000
  let lboMask : UInt64 := 0x000000003FFF0000
  let boMask  : UInt64 := 0x000E000000000000
  let saMask  : UInt64 := 0x0000000000003FFF
  let ltKnown  := (kb.mask &&& ltMask) == ltMask
  let sboKnown := (kb.mask &&& sboMask) == sboMask
  let verKnown := (kb.mask &&& verMask) == verMask
  let lboKnown := (kb.mask &&& lboMask) == lboMask
  let boKnown  := (kb.mask &&& boMask) == boMask
  let saKnown  := (kb.mask &&& saMask) == saMask
  let resNonZero := ((kb.mask &&& kb.val) &&& ummaReservedMask64) != 0
  if !(ltKnown || sboKnown || verKnown || lboKnown || resNonZero) then none
  else Id.run do
    let mut errs : Array String := #[]
    if !arch.supportsTcgen05 then
      errs := errs.push s!"tcgen05.mma ({operand} desc) unsupported on {repr arch} (requires Blackwell sm_100a/sm_103a/sm_110a)"
    if resNonZero then
      errs := errs.push s!"tcgen05 UMMA {operand} descriptor has non-zero reserved bit(s)"
    let verOpt : Option Nat :=
      if verKnown then some (((kb.val >>> 46) &&& 0x3).toNat) else none
    if let some v := verOpt then
      if v != 1 then
        errs := errs.push s!"tcgen05 UMMA {operand} descriptor version={v} != 1 (Blackwell requires bits [47:46] = 1)"
    let ltRawOpt : Option Nat :=
      if ltKnown then some (((kb.val >>> 61) &&& 0x7).toNat) else none
    let modeOpt : Option TmaSwizzleMode := ltRawOpt.bind decodeUmmaLayoutType?
    if let some ltRaw := ltRawOpt then
      if modeOpt.isNone then
        errs := errs.push s!"tcgen05 UMMA {operand} descriptor illegal layout_type={ltRaw} (valid: 0,1,2,4,6)"
    let sboOpt : Option Nat :=
      if sboKnown then some ((((kb.val >>> 32) &&& 0x3FFF).toNat) <<< 4) else none
    let lboOpt : Option Nat :=
      if lboKnown then some ((((kb.val >>> 16) &&& 0x3FFF).toNat) <<< 4) else none
    let boOpt : Option Nat :=
      if boKnown then some (((kb.val >>> 49) &&& 0x7).toNat) else none
    let saOpt : Option Nat :=
      if saKnown then some (((kb.val &&& 0x3FFF).toNat) <<< 4) else none
    if let some sbo := sboOpt then
      if sbo == 0 then
        errs := errs.push s!"tcgen05 UMMA {operand} descriptor has SBO = 0 (stride_byte_offset must be > 0)"
    match modeOpt, boOpt with
    | some mode, some bo =>
        if !decide (validUmmaBaseOffset mode bo) then
          errs := errs.push s!"tcgen05 UMMA {operand} descriptor base_offset={bo} invalid for {wgmmaSwizzleModeName mode}"
    | _, _ => pure ()
    let modeName := match modeOpt with
      | some m => wgmmaSwizzleModeName m
      | none =>
          match ltRawOpt with
          | some r => s!"ILLEGAL({r})"
          | none => "UNKNOWN"
    return some {
      pc := pc, opcode := opcode, operand := operand, swizzleMode := modeName,
      version := verOpt, lboBytes := lboOpt, sboBytes := sboOpt, baseOffset := boOpt,
      startAddrBytes := saOpt, kbMask := kb.mask, kbVal := kb.val,
      ok := errs.isEmpty, errors := errs, sourceFile := srcFile, sourceLine := srcLine
    }


end TileCert.Isa
