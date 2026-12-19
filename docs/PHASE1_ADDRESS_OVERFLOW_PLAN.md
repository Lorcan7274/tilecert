# Phase 1 Plan: Address-Sink 32-Bit Integer Overflow & Shift UB

> **Status:** Implemented & hardened across PTX, SASS, and AMDGPU (enabled by default at `WARN` level; disable with `--no-check-overflow`; validated at 0 false `PROVED` errors / `<0.8%` warn rate across 11,947 live production kernels).
> **Scope Decision:** Narrowed strictly to **memory-address and index sinks** (completing [BoundsModel.lean](../TileCert/Hardware/BoundsModel.lean)) so TileCert stays focused on GPU memory-access structure and safety. General data-path arithmetic overflow, FP accuracy, and microscaling format / bit-hack verification (Phases 3–5 of [NUMERIC_VERIFICATION_PROPOSAL.md](NUMERIC_VERIFICATION_PROPOSAL.md)) live in the standalone `floatcert` repo (`/home/dan/Documents/code/floatcert`).

---

## 1. Real Bugs Targeted

Every rule in this slice maps directly to silent memory-corruption bugs observed in production GPU kernels:

| Bug Class | Concrete Precedent | ISA Pattern |
|---|---|---|
| **32-bit pointer-offset wrap** | `sgl-project/sglang#55542` (32-bit index offset in `merge_attn_states` / quant v2) | `mul.lo.s32` / `mad.lo.s32` / `shl.b32` over runtime `ld.param` / `c[0x0]` / `s_load_dword` dimensions feeding a widening `cvt.s64.s32` / `mul.wide` into a `ld`/`st` global/shared pointer |
| **Shift-amount UB** | `NVIDIA/cuvs#3180` (shift by `>= 32` in `compress_to_bits_kernel`) | `shl`/`shr` on 32-bit (or 64-bit) address/mask expressions where shift distance is provably `>= 32` (or `>= 64`) or `< 0` |
| **Unguarded address div-by-zero** | `vllm-project/vllm#72044` (div-by-zero in SM100 MLA index calculation) | `div`/`rem` feeding an address/tile-index sink where divisor range contains `0` and has no dominating `setp.eq`/`ne` zero-guard |

**Explicit Non-Goals (Anti-Noise Policy):**
- **Ignore non-address sinks:** Never flag wrapping 32-bit arithmetic in hashes, PRNGs, checksums, CRC, swizzle XOR mixing, or scalar payload math that never reaches a memory/TMA/TMEM address.
- **No unconstrained noise:** Never warn on bare `ld.param` without an overflow-prone narrowing op (`mul.lo.s32`/`mad.lo.s32`/`shl.b32` widened to 64-bit) or a concrete counterexample/precondition.

---

## 2. Architecture & Vertical Slices

### Slice 1 — Verified `IntRange` Abstract Domain (`TileCert/Hardware/IntRangeModel.lean`, ~250 LOC)
- **Types:**
  ```lean
  structure IntRange where
    lo      : Int
    hi      : Int
    s32Wrap : Bool := false
    u32Wrap : Bool := false
    shiftUb : Bool := false
    divZero : Bool := false
  ```
- **Concretization & Soundness:**
  - `IntRange.mem (x : Int) (r : IntRange) : Prop := r.lo ≤ x ∧ x ≤ r.hi`
  - Sound transfer functions for `add`, `sub`, `mul`, `mad`, `shl`, `shr`, `ashr`, `div`, `rem`, `sext32`, `zext32`, `join`, and **reduced product** with existing `KnownBits32` ([Sass/Types.lean](../TileCert/Isa/Sass/Types.lean)) and `KnownBits64` ([Ptx/SymExpr.lean](../TileCert/Isa/Ptx/SymExpr.lean)) (`refineWithKnownBits` tightens `[lo, hi]` using known sign/zero high bits, eliminating false positives on masked `tid.x` / `ctaid.x` expressions!).
  - Mechanized Lean 4 soundness theorems (`irAdd_sound`, `irMul_sound`, `irShl_sound`, `irSext32_sound`, `irRefineKb_sound`) using **only standard Lean axioms** (`Init` + `Std`, zero `sorry`, zero `native_decide`).

### Slice 2 — Strict Backward Address-Sink Slicing (PTX First)
- **Files:** `TileCert/Isa/Ptx/Slicer.lean`, `TileCert/Isa/Ptx/Audit.lean`, `TileCert/Isa/Ptx/Emit.lean`.
- **Sink set:**
  1. Global/shared/local `ld.*`, `st.*`, `atom.*`, `red.*` address operands
  2. Hopper/Blackwell `cp.async.bulk.tensor` (TMA) coordinate operands
  3. Blackwell `tcgen05` TMEM address operands
- **Algorithm:**
  1. Backward-slice only registers transitively feeding a sink in the set above (reusing existing `Ptx/Slicer.lean` def-use chains).
  2. Propagate `IntRange` + `KnownBits64` forward over the slice, seeding:
     - `%tid.{x,y,z}` from `.reqntid`/`.maxntid` or `--assume ntid.*=...` (default `[0, 1023]`)
     - `%ctaid.{x,y,z}` from `--assume nctaid.*=...` (else symbolic `gridDim`)
     - `ld.param` scalars from `--assume <name>=...` or symbolic parameter symbols
  3. Flag:
     - **`INT32-OFFSET-OVERFLOW`**: `mul.lo.s32`/`mad.lo.s32`/`shl.b32` over ≥ 1 runtime param (or unbounded `%ctaid`) whose result feeds `cvt.s64.s32` / `cvt.u64.u32` → `add.s64` base pointer. Synthesize an exact symbolic precondition (e.g., `wraps s32 when param_a * param_b >= 2^31`) — or, when `--assume` bounds are given, **prove overflow-freedom** (`hi < 2^31 ∧ lo ≥ -2^31`) or exhibit a concrete witness!
     - **`SHIFT-UB`**: shift distance `r.hi ≥ width ∨ r.lo < 0` on a sink-reaching shift.
     - **`DIV-BY-ZERO`**: divisor `0 ∈ [r.lo, r.hi]` on a sink-reaching `div`/`rem` with no dominating `setp.eq`/`ne` zero-guard.

### Slice 3 — SASS & AMDGPU Parity
- **SASS (`TileCert/Isa/Sass/{Eval,Audit}.lean`):** Track `IMAD` / `IMAD.WIDE` / `SHF` / `LEA` feeding `LDG`/`STG`/`LDS`/`STS`/`UTMA*` sinks; distinguish `IMAD.WIDE` (safe 64-bit widening) from 32-bit `IMAD` followed by `IADD3` + `IADD3.X` sign/zero extension.
- **AMDGPU (`TileCert/Isa/Amd/{Symbolic,Audit}.lean`):** Track `v_mul_lo_u32` / `v_mad_u32_u24` / `v_lshlrev_b32` over `s_load_dword` kernargs feeding `global_load`/`global_store`/`ds_read`/`ds_write` 64-bit `v[a:b]` pointers.

### Slice 4 — CLI, SARIF, Certificates & Trust Boundary
- **Verification boundary (non-negotiable):**
  - **Proved (`verification_boundary.proved` + `--emit-cert`):** Concrete shift UB (`shift ≥ 32`), concrete bounded overflow-freedom under `--assume` (`IntRange` soundness theorem in `Soundness.lean`), and `bv_decide` exact BitVec-32/64 non-wrapping certificates.
  - **Warning (`verification_boundary.static_guardrails`):** Unconstrained parametric `mul.lo.s32 → cvt.s64.s32` missing-widening hazards where no `--assume` bounds were supplied (with synthesized trigger condition `param_a * param_b >= 2^31`).
- **SARIF Rule IDs:**
  - `tilecert/int32-offset-overflow`
  - `tilecert/shift-ub`
  - `tilecert/div-by-zero`
- **Flag gating during rollout:** Introduce behind `--check-overflow` (or enabled at `WARN` level once wild-corpus false-positive rate is verified `< 1%` across FusedRL, FlashInfer, CUTLASS, and `aiter`).

---

## 3. Acceptance & False-Positive Gates

1. `LEAN_NUM_THREADS=2 lake build` with 0 warnings; `scripts/check_lean_hygiene.py --axioms` confirms standard Lean axioms only (0 `sorry`, 0 `admit`, 0 `native_decide`).
2. **Positive regression fixtures:** Minimal PTX/SASS/AMDGPU repros of `sglang#55542` (32-bit offset wrap), `cuvs#3180` (shift `>= 32`), and `vllm#72044` (unguarded `div` in address calc).
3. **Negative (anti-FP) fixtures:**
   - 64-bit `mul.wide.s32` / `static_cast<int64_t>(...)` → 0 findings
   - Masked 32-bit offsets (`& 0x3ff`) bounded well below `2^31` → 0 findings
   - Non-address 32-bit hash / PRNG / XOR-swizzle wrap → 0 findings
   - Guarded `if (d != 0) x / d` → 0 findings
4. **Wild-corpus sweep:** 0 false errors across all 6 FusedRL CUDA files, all 8 FlashInfer Blackwell KDA PTX files, CUTLASS examples, and `aiter` HIP kernels before enabling by default.
