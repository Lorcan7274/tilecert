# Trust Boundary

```text
compiled PTX / SASS / AMDGPU / TTGIR / SPIR-V
  --(unproved parser / slicer / extractor)-->  extracted model / trace
  --(Lean 4 kernel, standard axioms only)--->  .lean certificate
```

Every `--json` report includes a `verification_boundary` object separating Lean-checked results from static lints.

## What Lean 4 checks

Core theorems use standard Lean axioms (`{propext, Classical.choice, Quot.sound}`) only, with zero `sorry`, `admit`, or `native_decide`. Emitted `.lean` certificates typecheck independently via `lake env lean` (32-bit parametric certificates additionally use `bv_decide` / LRAT).

| Property | Scope | Source |
|---|---|---|
| Layout algebra & swizzles | CuTe shapes/strides, swizzle bijectivity (`\|S\| >= B`), partial composition, GF(2) `LinearLayout` | [TileCert.lean](../TileCert.lean) |
| Bank conflicts & access safety | NVIDIA (`sm_80`–`sm_121a`) and AMD (`gfx942`/`gfx950`) bank conflicts, alignment, write races, idempotent broadcasts on resolved traces | [BankModel.lean](../TileCert/Hardware/BankModel.lean), [AmdLdsModel.lean](../TileCert/Hardware/AmdLdsModel.lean) |
| Parametric preconditions | Modular stride periodicity and `BitVec 32` parameter-sweep certificates | [Parametric.lean](../TileCert/Hardware/Parametric.lean) |
| Descriptors & TMEM | TMA, 64-bit `wgmma`/`tcgen05` descriptors, Blackwell TMEM bounds, block-scaled layouts | [DescriptorModel.lean](../TileCert/Hardware/DescriptorModel.lean), [TmemModel.lean](../TileCert/Hardware/TmemModel.lean) |
| Extracted address slices (`--emit-cert`) | `IntRange` 32-bit widening, shift-range, and non-zero divisor safety on the extracted `AddrIr` program | [OverflowSoundness.lean](../TileCert/Isa/OverflowSoundness.lean) |
| Extracted barrier traces (`--emit-cert`) | Multi-warp SMEM initialization and loop-carried SMEM/LDS/Workgroup WAR races across full-CTA/Workgroup barriers on extracted `BarrierOp` traces | [BarrierSoundness.lean](../TileCert/Isa/BarrierSoundness.lean) |
| Triton `.ttgir` layouts | Shared/TMEM encoding validity and canonical col-0 `b128` bank-conflict freedom | [Ttgir.lean](../TileCert/Isa/Ttgir.lean) |
| Binary SPIR-V (`.spv`) | Workgroup bank conflicts, alignment, write-race freedom, and `OpControlBarrier` loop-WAR across NVIDIA, AMD, and Intel Xe targets | [Spirv.lean](../TileCert/Isa/Spirv.lean) |

## Static ISA lints (not Lean proofs)

These are fast compiler-output checks and CI regression guardrails:

- Parametric 32-bit address-offset overflow, shift-UB, and div-by-zero checks across PTX, SASS, AMDGPU, and TTGIR (disable with `--no-check-overflow`)
- Hot-loop register spills (`LDL`/`STL`, `scratch_*`)
- Contiguous narrow global loads/stores (`GLOBAL-DEVEC`) and `LDS.64` split loads
- Opt-in hot-loop ISA perf lints (`NUMERIC-SLOWPATH`, `ACCIDENTAL-FP64`, `HOT-INT-DIV`, `FP16-DEVEC`; off by default in `audit`, enable with `--lint`, on in `diff`)
- `ptxas` fusion heuristics and `tilecert diff` vectorization diffs

## Unproved TCB & fail-closed behavior

- **Unproved TCB:** text parsers, slicers, IR/trace extractors, the C++20 exporter, the Python wrapper, and (for PTX audits) `ptxas` lowering to SASS.
- **Fail-closed certificates:** `AddrIr` and barrier certificates are omitted whenever the extractor encounters truncation, indirect/unresolved control flow (`brx.idx`, `BRX`/`CALL`, `s_setpc`), counted/predicated/skippable barriers, or `cp.async`. Pass `--strict` to also fail on unresolved or bounded-sample sites.
- **Out of scope:** functional correctness, divergent barrier deadlock, Volta+ missing `__syncwarp` intra-warp races, and `mbarrier` protocols. See [SCOPE_AND_LANDSCAPE.md](SCOPE_AND_LANDSCAPE.md).
