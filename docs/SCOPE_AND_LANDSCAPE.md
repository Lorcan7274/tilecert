# Scope & Related Tools

TileCert is a zero-spec static verifier for **GPU memory layouts, hardware descriptors (TMA/TMEM), parametric swizzle/stride rules, and silicon-calibrated bank conflicts and coalescing** across NVIDIA PTX & compiled SASS (`sm_80`–`sm_121a`), AMD CDNA3/CDNA4 assembly & prebuilt ROCm HIP fatbins (`gfx942`/`gfx950`), and Triton `.ttgir`. It also synthesizes conflict-free swizzles, padding, and `∀`-quantified rules with kernel-checked Lean 4 proofs (no `sorry` or `native_decide`).

It does not try to be a full functional-correctness prover or a CTA weak-memory concurrency checker.

## Proved Properties vs. Static ISA Guardrails

Every JSON audit report (`audit-ptx`, `audit-sass`, `audit-amdgpu`, `audit-ttgir`) includes an explicit `verification_boundary` object separating what is backed by Lean 4 proofs from what is a lightweight static ISA lowering check:

| Category | What TileCert checks | Basis |
|---|---|---|
| **Kernel-checked Lean 4 proofs** | CuTe layout algebra, swizzle bijectivity/involution (`\|S\| >= B`), bank-conflict freedom on resolved warp/wavefront traces (NVIDIA 32-bank & AMD CDNA3/CDNA4 32/64-bank), alignment, intra-warp write-race freedom & post-`SHFL.BFLY`/`LDS` idempotent broadcast safety, 3-valued `KnownBits32` predicate pruning, SM90/SM100 TMA & WGMMA/UMMA 64-bit descriptors, Blackwell TMEM `128x512` bounds, Triton `.ttgir` shared/TMEM encodings, and exact mod-128B/256B parametric periodicity. | Mechanized theorems in Lean 4 ([Soundness.lean](../TileCert/Isa/Soundness.lean), standard axioms only, zero `sorry` / `native_decide`) + standalone `--emit-cert` `.lean` certificates. |
| **Static ISA lowering guardrails** | Hot-loop register spills (`LDL`/`STL` on NVIDIA SASS, `scratch_load`/`scratch_store` & folded MUBUF spills on AMDGPU, `PATTERN-09`), contiguous narrow global load/store de-vectorization bursts (`GLOBAL-DEVEC`), `ptxas` `LDS.64` → `2× LDS.32` split loads, hot-loop numeric lowering traps (`NUMERIC-SLOWPATH` libcalls, `ACCIDENTAL-FP64` fp32→fp64→fp32 roundtrips, `HOT-INT-DIV` non-constant integer division, scalar `FP16-DEVEC`), `ptxas` fusion heuristics, unresolved generic-space warnings, and opcode histograms (`tilecert diff` vectorization regressions). | Static ISA / CFG checks in `tilecert-lean` — explicitly surfaced as warnings / guardrail metrics, never labeled as formal proofs. |

## Related Tools & Overlap

| Project | Where it overlaps | How it differs |
|---|---|---|
| [Pico (POPL 2026)](https://doi.org/10.1145/3776693) | Formally verified (Rocq) warp-level bank-conflict and coalescing analysis. | Derives symbolic cost formulas for parametric loops and divergent control flow; TileCert targets production NVIDIA PTX & compiled SASS, AMD CDNA3/CDNA4 `.s`, Triton `.ttgir`, TMA/TMEM descriptors, and conflict-free rewrite synthesis. |
| [Meta `lean_kernel_verify`](https://github.com/facebookresearch/lean_kernel_verify) | CPU-only Lean 4 PTX slicing for bounds/wrapping and Blackwell `tcgen05` TMEM/TMA hazards. | Checks inter-warp hangs, `mbarrier` protocols, exact-once writes, and cross-role barrier ordering on concrete per-input traces; does not check bank conflicts, coalescing, AMD, or synthesize layouts. |
| [TensorLean](https://arxiv.org/abs/2612.05654) & [Koska et al.](https://arxiv.org/abs/2611.04447v1) | Lean 4 PTX formalization catching OOB accesses, uninitialized reads, and TMEM wait hazards. | Prove full functional correctness, FP accuracy, and CTA weak-memory concurrency from per-kernel specs; do not do zero-spec linting, bank conflicts, AMD ISA, or layout synthesis. |
| [Cecka / `NVlabs/CuTe`](https://arxiv.org/abs/2603.02298) | CuTe layout representation and algebra (`coalesce`, `compose`, inverses, `F2` swizzles). | Mathematical specification and Python reference (`pycute`); TileCert mechanizes the algebra in Lean 4 and cross-checks against `pycute`. |
| [`florianmattana/sass-king`](https://github.com/florianmattana/sass-king) | NVIDIA SASS (`sm_89`/`sm_120`) instruction anti-pattern taxonomy (register spills, de-vectorized SMEM loads/stores, scoreboard/throughput hazards). | Catalogs empirical SASS microarchitecture patterns and benchmarks; TileCert draws on its pattern specs (`PATTERN-09` spills, `LDS.64` splits) and adds abstract warp/CFG/parametric bank-conflict verification with Lean 4 proof certificates. |
| [Tacit Research](https://tacitresearch.com/blog/proved-faster-machine-code/) | Verified low-level performance rewrites backed by Lean 4 proofs. | Targets Arm64 CPU machine code equivalence rather than GPUs. |

## Out of Scope

- **Functional correctness & FP accuracy:** TileCert verifies memory-access properties, not that a GEMM or attention kernel computes the right values.
- **CTA concurrency & synchronization protocols:** TileCert checks intra-warp/wavefront write collisions and basic TMEM wait hazards, not arbitrary multi-warp `mbarrier`, proxy-fence, or deadlock freedom.
- **Wall-clock speed & register/ALU trade-offs:** `audit-sass` audits final compiled `sm_80`–`sm_121a` machine code (SMEM conflicts, `LDS.64` splits, and `LDL`/`STL` register spills), and `tilecert diff` checks before/after PTX or SASS for de-vectorization; still confirm wall-clock speedups with `ncu` or `rocprofv3` since a rewrite can add ALU or register pressure.
