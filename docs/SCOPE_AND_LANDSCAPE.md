# Scope & Related Tools

TileCert is a zero-spec static verifier for **GPU memory layouts, hardware descriptors (TMA/TMEM), parametric swizzle/stride rules, and silicon-calibrated bank conflicts and coalescing** across NVIDIA PTX & compiled SASS (`sm_80`–`sm_121a`), AMD CDNA3/CDNA4 assembly & prebuilt ROCm HIP fatbins (`gfx942`/`gfx950`), Triton `.ttgir`, and binary SPIR-V (`.spv`). It also synthesizes conflict-free swizzles, padding, and `∀`-quantified rules with kernel-checked Lean 4 proofs (no `sorry` or `native_decide`).

It does not try to be a full functional-correctness prover or a CTA weak-memory concurrency checker.

## Proved Properties vs. Static ISA Guardrails

Every JSON audit report (`audit-ptx`, `audit-sass`, `audit-amdgpu`, `audit-ttgir`, `audit-spirv`) includes an explicit `verification_boundary` object separating what is backed by Lean 4 proofs from what is a lightweight static ISA lowering check:

| Category | What TileCert checks | Basis |
|---|---|---|
| **Proved layout, conflict & descriptor core** (default on) | CuTe layout algebra, swizzle bijectivity (`\|S\| >= B`), bank-conflict freedom on resolved warp/wavefront traces (NVIDIA 32-bank & AMD CDNA3/CDNA4 32/64-bank), alignment, intra-warp write-race freedom & post-`SHFL.BFLY`/`LDS` idempotent broadcast safety, 3-valued `KnownBits32` predicate pruning, SM90/SM100 TMA & WGMMA/UMMA 64-bit descriptors, Blackwell TMEM `128x512` bounds, Triton `.ttgir` shared/TMEM encodings, and exact mod-128B/256B parametric periodicity. | Mechanized theorems in Lean 4 ([Soundness.lean](../TileCert/Isa/Soundness.lean), standard axioms only, zero `sorry` / `native_decide`) + standalone `--emit-cert` `.lean` certificates. |
| **Proved address & SMEM barrier safety** (default on) | Memory-address-sink 32-bit overflow, shift UB, and div-by-zero (`IntRange`), post-`bar.sync` uninitialized SMEM/LDS reads, and loop-carried SMEM/LDS/Workgroup write-after-read races across missing `bar.sync`/`BAR.SYNC`/`s_barrier`/`OpControlBarrier`. | Mechanized soundness theorems ([OverflowSoundness.lean](../TileCert/Isa/OverflowSoundness.lean), [BarrierSoundness.lean](../TileCert/Isa/BarrierSoundness.lean)) + `--emit-cert` `.lean` witnesses. |
| **Static memory guardrails & opt-in perf lints** | Default-on memory guardrails: hot-loop register spills (`LDL`/`STL`, `scratch_*`), `LDS.64` split loads, `ptxas` fusion heuristics, unresolved generic-space warnings, and `tilecert diff` histograms (plus opt-in `--check-global` / `GLOBAL-DEVEC`). Opt-in `--lint` (off by default in `audit`, on in `diff`): `NUMERIC-SLOWPATH`, `ACCIDENTAL-FP64`, `HOT-INT-DIV`, `FP16-DEVEC`. | Static ISA / CFG heuristics in `tilecert-lean`, explicitly surfaced as warnings/metrics and never labeled as formal proofs. |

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
- **General CTA concurrency & async synchronization protocols:** TileCert checks intra-warp/wavefront write collisions, simple CTA-wide `bar.sync`/`s_barrier` SMEM RAW/WAR hazards (including loop-carried WAR races), and basic TMEM wait hazards. It does not check arbitrary multi-warp `mbarrier` protocols, `cp.async`/proxy-fence ordering, weak-memory visibility, or barrier deadlock freedom.
- **Wall-clock speed & register/ALU trade-offs:** `audit-sass` audits final compiled `sm_80`–`sm_121a` machine code (SMEM conflicts, `LDS.64` splits, and `LDL`/`STL` register spills), and `tilecert diff` checks before/after PTX or SASS for de-vectorization; still confirm wall-clock speedups with `ncu` or `rocprofv3` since a rewrite can add ALU or register pressure.
