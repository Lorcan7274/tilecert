# TileCert

Static analyzer and Lean 4 verifier for GPU memory layouts, swizzles, bank conflicts, and hardware descriptors.

`tilecert-lean` is a standalone native binary built on Lean 4 (`v4.36.0`, `Init` + `Std` only — no Mathlib, `sorry`, or `native_decide`). It audits compiled NVIDIA PTX, NVIDIA SASS, AMDGPU assembly/ROCm fatbins, and Triton `.ttgir`, synthesizes conflict-free layout rewrites, and emits independently checkable `.lean` proof certificates.

Read the write-up: [Hunting GPU Memory Layout Bugs with Lean 4](https://djsaunde.github.io/tilecert.html).

## Quick Start

Install the self-contained Linux `x86_64` wheel (bundles `tilecert` and `tilecert-lean`, no Lean toolchain required) or download the standalone binary tarball from [Releases](https://github.com/djsaunde/tilecert/releases):

```bash
pip install https://github.com/djsaunde/tilecert/releases/download/v0.3.0/tilecert-0.3.0-py3-none-manylinux_2_17_x86_64.whl

tilecert audit kernel.ptx --suggest-fix --emit-cert Cert.lean
tilecert audit --sass kernel.sass --suggest-fix
tilecert audit kernel.s --arch gfx950 --suggest-fix
tilecert audit kernel.ttgir --suggest-fix
```

Or use the standalone binary directly:

```bash
curl -fsSLO https://github.com/djsaunde/tilecert/releases/download/v0.3.0/tilecert-lean-linux-x86_64.tar.gz
tar -xzf tilecert-lean-linux-x86_64.tar.gz
./tilecert-lean audit-ptx kernel.ptx --arch sm_90a --suggest-fix --emit-cert Cert.lean
```

Example output:

```text
[WARN] kernel.ptx :: tile_load (sm_90a) sites=2/2 param=1 conflicts=1 errors=0
  CONFLICT pc=14 ld.shared.v4.b32 (kernel.cu:42) maxWay=8 -> FIX: Swizzle<3, 4, 3> (0 conflicts, proved)
  PARAM pc=28 ld.shared.b32 param=stride verdict=CONDITIONAL_BCF precondition: stride % 32 != 0 (worst=32-way @ stride=0)
```

### Frontends

| Frontend | Inputs | Best for |
|---|---|---|
| `audit-ptx` | `.ptx`, `.cu`, `.cubin`/`.so` with PTX | Day-to-day NVIDIA kernel dev: source locations, parametric stride preconditions, TMA/WGMMA/TMEM checks. |
| `audit-sass` | `.sass`, `.cu` (`--sass`), stripped `.cubin`/`.so` | Post-`ptxas` verification on `sm_80`–`sm_121a`: final bank conflicts, `LDS.64` splits, hot-loop spills, global de-vectorization. |
| `audit-amdgpu` | `.s`, `.hip`, `.hsaco`/`.co`, ROCm `.so` fatbins (`CCOB`) | AMD CDNA3/CDNA4 (`gfx942`/`gfx950`) machine ISA auditing on CPU with zero GPU. |
| `audit-ttgir` | `.ttgir` | Triton/Gluon shared-memory and TMEM encodings before LLVM lowering. |

### GitHub Action

Run TileCert as a CPU CI gate across PTX, SASS, AMDGPU, TTGIR, CUDA/HIP sources, or GPU binaries:

```yaml
- uses: djsaunde/tilecert@v0
  with:
    files: 'build/**/*.ptx build/**/*.sass build/**/*.s build/**/*.ttgir'
```

`arch` defaults to `auto`, skips vendor library kernels, and posts inline PR annotations. Pass `sass: 'true'` to force compiled SASS, `baseline` / `save-baseline` to fail only on new findings, and `upload-sarif: 'true'` for GitHub Code Scanning.

<details>
<summary><strong>Build from source &amp; advanced CLI</strong> (<code>compare</code>, standalone layout checks, parametric synthesis)</summary>

```bash
LEAN_NUM_THREADS=2 lake build  # keeps peak RAM bounded on 16 GiB machines
python3 -m venv .venv && .venv/bin/pip install --no-deps -e .
```

```bash
# Audit sources or binaries with SARIF output and Lean proof certificates
tilecert audit kernels/*.cu kernels/*.hip --sarif report.sarif --emit-cert certs/
tilecert audit --sass kernels/*.cu libfoo.so --sarif sass.sarif
tilecert audit-triton -- python my_triton_kernel.py

# Compare before/after PTX, SASS, AMDGPU, or TTGIR for regressions
tilecert compare before.ptx after.ptx --arch sm_90a

# Independently typecheck emitted proof certificates
lake env lean Cert.lean

# Standalone layout checks and rewrite synthesis
tilecert check --layout "ComposedLayout(Swizzle<3,4,3>, 0, Layout<(8,128),(128,1)>)" --arch sm90 --width b128
tilecert optimize --layout "Layout<(8,128),(128,1)>" --arch sm90 --width b128 --out-hpp opt.hpp

# Parametric swizzle grids, symbolic strides, and universal rewrite synthesis
tilecert check-parametric --grid-file .tilecert-grid.json --emit-cert GridCert.lean
tilecert check-parametric --stride-param stride --arch sm90 --width b128
tilecert optimize-parametric --kind pad --arch sm90 --width b128 --elem-bytes 4 --emit-cert PadCert.lean --out-hpp pad.hpp
tilecert optimize-parametric --kind swizzle --arch sm90 --width b128 --min-log-row 7 --max-log-row 10 --out-hpp sw.hpp
tilecert optimize-parametric --kind gf2 --arch cdna3And4 --width b128 --min-log-row 8 --max-log-row 10 --out-hpp gf2.hpp
```

Runtime-parameterized sites (`ld.param` in PTX, `c[0x0]` in SASS, `s_load_dword*` in AMDGPU) are analyzed automatically; pass `--assume name=val` or `--assume name%mod=0` to supply runtime constraints. Any `.tilecert-grid.json` (or `tilecert-grid.json`) in an audited directory is also verified automatically.

</details>

## Architecture

| Area | What it models | Source |
|---|---|---|
| Layout algebra | CuTe shapes/strides, swizzle bijectivity (`\|S\| >= B`), partial composition, OOB/overflow, GF(2) `LinearLayout` | [TileCert.lean](TileCert.lean), [LinearLayout.lean](TileCert/Hardware/LinearLayout.lean) |
| Bank conflicts | NVIDIA `sm_80`–`sm_121a` (`b8`–`b256`, `ldmatrix`/`stmatrix`) and AMD CDNA3/CDNA4 (`gfx942`/`gfx950`, 32/64-bank crossbar, dual-offset & transpose loads) | [BankModel.lean](TileCert/Hardware/BankModel.lean), [AmdLdsModel.lean](TileCert/Hardware/AmdLdsModel.lean) |
| Descriptors & TMEM | TMA, 64-bit `wgmma`/`tcgen05` descriptors, SMEM/LDS limits, Blackwell TMEM (`128x512`), MXFP8/MXFP4/NVFP4 scales | [DescriptorModel.lean](TileCert/Hardware/DescriptorModel.lean), [TmemModel.lean](TileCert/Hardware/TmemModel.lean), [BlockScaledModel.lean](TileCert/Hardware/BlockScaledModel.lean) |
| ISA frontends | NVPTX, compiled NVIDIA SASS, AMDGPU assembly, and Triton/Gluon `.ttgir` | [PtxIsa.lean](TileCert/Isa/PtxIsa.lean), [SassIsa.lean](TileCert/Isa/SassIsa.lean), [AmdIsa.lean](TileCert/Isa/AmdIsa.lean), [Ttgir.lean](TileCert/Isa/Ttgir.lean) |
| Synthesis & parametric | Conflict-free swizzles, padding, dual-arch GF(2) XOR rules, C++20 export, modular periodicity, `BitVec 32` certificates | [OptimizerModel.lean](TileCert/Hardware/OptimizerModel.lean), [Parametric.lean](TileCert/Hardware/Parametric.lean), [CppExporter.lean](TileCert/Bridge/CppExporter.lean) |

## Trust Boundary

Every `--json` report includes a `verification_boundary` object separating kernel-checked proofs from static guardrails:

- **Proved in Lean 4** (standard axioms `{propext, Classical.choice, Quot.sound}` only; zero `sorry`, `admit`, or `native_decide`): layout algebra, swizzle validity, NVIDIA/AMD bank-conflict freedom on resolved traces, alignment, write-race / idempotent broadcast safety, 3-valued `KnownBits32` predicate pruning, TMA/WGMMA/UMMA descriptors, Blackwell TMEM bounds, Triton `.ttgir` encodings, and parametric periodicity ([Soundness.lean](TileCert/Isa/Soundness.lean)). Emitted `.lean` certificates typecheck independently via `lake env lean` (32-bit parametric certificates additionally use `bv_decide`, trusting Lean's LRAT checker).
- **Static ISA guardrails** (warnings and regression gates, not proofs): hot-loop register spills (`LDL`/`STL`, `scratch_*`), contiguous narrow global de-vectorization bursts (`GLOBAL-DEVEC`), `LDS.64` split loads, `ptxas` fusion heuristics, and `tilecert compare` vectorization diffs.

The unproved TCB comprises the text parsers/slicers, C++ exporter, Python wrapper, and (for PTX audits) `ptxas` lowering to SASS. Pass `--strict` to fail closed on unresolved or bounded-sample sites. TileCert does not prove functional correctness, multi-warp memory-model races, or `mbarrier` protocols — see [docs/SCOPE_AND_LANDSCAPE.md](docs/SCOPE_AND_LANDSCAPE.md).

## Validation

Hardware models match **170 / 170** measured `ncu` and `rocprofv3` counter values across 11 physical GPUs — A100, A10G, L40S, H100, B200, B300, RTX PRO 6000, RTX 5090, GB10, MI300X, and MI350X ([docs/HARDWARE_MODELS.md](docs/HARDWARE_MODELS.md)) — and are differential-tested against PyCuTe, host C++20 CUTLASS, and Triton C++. Upstream bug reports and PRs are tracked in [docs/UPSTREAM_CONTRIBUTIONS.md](docs/UPSTREAM_CONTRIBUTIONS.md).

## Build and Test

```bash
make check  # build, lint, pytest, differential oracles, and axiom audit
```

## References

- Cris Cecka (NVIDIA), [*CuTe Layout Representation and Algebra* (`arXiv:2603.02298`)](https://arxiv.org/abs/2603.02298)
- Luk Koska, Tom Koska, and Ben Koska, [*Formalizing PTX in Lean to Prove GPU Kernel Correctness* (`arXiv:2611.04447`)](https://arxiv.org/abs/2611.04447)
- Tacit Research, [*Optimizing beyond the compiler with kernel-checked equivalence proofs*](https://tacitresearch.com/blog/proved-faster-machine-code/)
- Gregory Blike et al., [*A Modular Static Cost Analysis for GPU Warp-Level Parallelism* (Pico, POPL 2026)](https://doi.org/10.1145/3776693)
- Wei Qiang, Ganxiang Yang, Yi Rong, and Ronghui Gu, [*TensorLean: Formal Verification of Production GPU Kernels* (`arXiv:2612.05654`)](https://arxiv.org/abs/2612.05654) ([GitHub](https://github.com/TensorLean/TensorLean))
- Meta / Facebook Research, [*Lean Kernel Verify (`lean_kernel_verify`)*](https://github.com/facebookresearch/lean_kernel_verify)
- MLC Community, [*What Must We Trust? How TxVerify Uses a Core/Assumption Split to Formally Verify Production GPU Kernels at the PTX Level*](https://blog.mlc.ai/2026/11/24/what-must-we-trust-verifying-production-gpu-kernels-with-a-core-assumption-split)
- MLC Community, [*Automated Checking of GPU Megakernels with Task Decomposition*](https://blog.mlc.ai/2026/12/14/automated-checking-of-gpu-megakernels-with-task-decomposition)

## Acknowledgments

Special thanks to [Modal](https://modal.com) for generously supporting NVIDIA GPU hardware-model validation and upstream kernel benchmarks with compute credits!

## Citation

```bibtex
@software{saunders2026tilecert,
  author  = {Saunders, Dan},
  title   = {{TileCert}: Static Analyzer and Lean 4 Verifier for GPU Memory Layouts},
  year    = {2026},
  version = {0.3.0},
  url     = {https://github.com/djsaunde/tilecert}
}
```
