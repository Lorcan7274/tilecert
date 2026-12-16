# TileCert

Static analyzer and Lean 4 verifier for GPU shared-memory layouts, swizzles, bank conflicts, and hardware descriptors.

A native Lean 4 binary (`tilecert-lean`, built on Lean `v4.36.0` using `Init` and `Std` only, with no Mathlib, `sorry`, or `native_decide`) audits compiled NVIDIA PTX (`.ptx`), NVIDIA SASS (`.sass` from `cuobjdump --dump-sass` / `nvdisasm`), AMDGPU assembly (`.s`), and Triton/Gluon `.ttgir`. It can synthesize conflict-free rewrites and emit standalone `.lean` proof certificates.

Blog: [Hunting GPU Memory Layout Bugs with Lean 4](https://djsaunde.github.io/tilecert.html).

## Quick Start

### Prebuilt CLI (Linux x86_64)

Install the self-contained Linux x86_64 wheel (bundles `tilecert` and `tilecert-lean`; no Lean install required) or download the standalone tarball from [Releases](https://github.com/djsaunde/tilecert/releases):

```bash
# Option A: Python wheel (from GitHub Releases or PyPI once enabled)
pip install https://github.com/djsaunde/tilecert/releases/download/v0.3.0/tilecert-0.3.0-py3-none-manylinux_2_17_x86_64.whl
tilecert audit kernel.ptx --suggest-fix --emit-cert Cert.lean
tilecert audit --sass kernel.sass --suggest-fix

# Option B: Standalone native binary tarball
curl -fsSLO https://github.com/djsaunde/tilecert/releases/download/v0.3.0/tilecert-lean-linux-x86_64.tar.gz
tar -xzf tilecert-lean-linux-x86_64.tar.gz
./tilecert-lean audit-ptx kernel.ptx --arch sm_90a --suggest-fix --emit-cert Cert.lean
./tilecert-lean audit-sass kernel.sass --suggest-fix --emit-cert Cert.lean
./tilecert-lean audit-amdgpu kernel.s --arch gfx942 --suggest-fix
./tilecert-lean audit-ttgir kernel.ttgir --suggest-fix
```

**Which frontend to use:**
- `audit-ptx`: Default for NVIDIA kernel development — gives `file:line` locations, parametric `ld.param` stride preconditions, and TMA/WGMMA/TMEM descriptor checks.
- `audit-sass` (or `tilecert audit --sass`): For post-`ptxas` verification and stripped `.cubin`/`.so` binaries — audits final `sm_80`–`sm_121a` machine code (`-lineinfo` locations, parametric `c[0x0]` strides, `LDS.64` splits, hot-loop `LDL`/`STL` spills, and bank conflicts).
- `audit-amdgpu`: For AMD CDNA3/CDNA4 (`.s`, `.hsaco`, `.co`, or prebuilt ROCm `.so` HIP fatbins / `CCOB` bundles unpacked via `llvm-objdump` with zero GPU), which is already final machine ISA.
- `audit-ttgir`: For Triton/Gluon shared-memory and TMEM layout encodings before LLVM lowering.

Example output:

```text
[WARN] kernel.ptx :: tile_load (sm_90a) sites=2/2 param=1 conflicts=1 errors=0
  CONFLICT pc=14 ld.shared.v4.b32 (kernel.cu:42) maxWay=8 -> FIX: Swizzle<3, 4, 3> (0 conflicts, proved)
  PARAM pc=28 ld.shared.b32 param=stride verdict=CONDITIONAL_BCF precondition: stride % 32 != 0 (worst=32-way @ stride=0)
```

### GitHub Action (CPU CI gate)

Audit `.ptx`, `.sass`, AMDGPU `.s`, `.ttgir`, `.cu`/`.hip`, or compiled GPU binaries (`.so`, `.cubin`, `.fatbin`, `.hsaco`) on plain Linux CPU runners (set `sass: 'true'` to force compiled SASS; stripped NVIDIA binaries without embedded PTX fall back to `audit-sass` automatically):

```yaml
- uses: djsaunde/tilecert@v0
  with:
    files: 'build/**/*.ptx build/**/*.sass build/**/*.s build/**/*.ttgir'
```

`arch` defaults to `auto` (detects `.target` in PTX, defaults to `gfx950` for `.s`), skips vendor library kernels, and posts inline PR annotations. On existing repos, use `save-baseline: tilecert-baseline.json` (with `fail-on-findings: 'false'`) and then `baseline: tilecert-baseline.json` to fail only on new findings. Set `upload-sarif: 'true'` if your workflow grants `security-events: write`.

<details>
<summary><strong>Build from source &amp; advanced CLI</strong> (Python wrapper, <code>compare</code>, standalone layout checks, parametric sweeps)</summary>

Build `tilecert-lean` (requires Lean 4 via `elan`) and install the optional Python CLI wrapper:

```bash
LEAN_NUM_THREADS=2 lake build  # caps peak RAM on 16 GiB machines
python3 -m venv .venv && .venv/bin/pip install --no-deps -e .
```

```bash
# Audit CUDA/HIP sources, PTX, SASS, AMDGPU asm, TTGIR, or fatbins (SARIF + certificates)
.venv/bin/tilecert audit kernels/*.cu kernels/*.hip --sarif report.sarif --emit-cert certs/
.venv/bin/tilecert audit --sass kernels/*.cu libfoo.so --sarif sass.sarif
.venv/bin/tilecert audit-triton -- python my_triton_kernel.py

# Compare before/after PTX, SASS, AMDGPU .s, or .ttgir for conflicts, de-vectorization, or spills
.venv/bin/tilecert compare before.ptx after.ptx --arch sm_90a

# Independently typecheck emitted Lean proof certificates
lake env lean Cert.lean

# Standalone layout checks and conflict-free rewrite synthesis
.venv/bin/tilecert check --layout "ComposedLayout(Swizzle<3,4,3>, 0, Layout<(8,128),(128,1)>)" --arch sm90 --width b128
.venv/bin/tilecert optimize --layout "Layout<(8,128),(128,1)>" --arch sm90 --width b128 --out-hpp opt.hpp

# Parametric swizzle grids, symbolic stride preconditions, and universal rewrite synthesis
.venv/bin/tilecert check-parametric --grid-file .tilecert-grid.json --emit-cert GridCert.lean
.venv/bin/tilecert check-parametric --stride-param stride --arch sm90 --width b128
.venv/bin/tilecert optimize-parametric --kind pad --arch sm90 --width b128 --elem-bytes 4 --emit-cert PadCert.lean --out-hpp pad.hpp
.venv/bin/tilecert optimize-parametric --kind swizzle --arch sm90 --width b128 --min-log-row 7 --max-log-row 10 --out-hpp sw.hpp
.venv/bin/tilecert optimize-parametric --kind gf2 --arch cdna3And4 --width b128 --min-log-row 8 --max-log-row 10 --out-hpp gf2.hpp
```

During `tilecert audit`, runtime-parameterized sites (`ld.param` in PTX, `s_load_dword*` kernargs in AMDGPU) are analyzed automatically (`--assume name=val` or `--assume name%mod=0` supplies known runtime constraints). Any `.tilecert-grid.json` (or `tilecert-grid.json`) in the audited directory is also checked automatically:

```json
{
  "arch": "sm90",
  "width": "b128",
  "points": [
    { "param_n": 128, "B": 3, "M": 4, "S": 3, "row_bytes": 128 },
    { "param_n": 256, "B": 3, "M": 4, "S": 4, "row_bytes": 256 }
  ]
}
```

</details>

## Modules

| Area | Coverage | Source |
|---|---|---|
| Layouts and swizzles | Bijectivity, `\|S\| >= B`, partial composition, OOB and 32-bit overflow, GF(2) `LinearLayout` | [TileCert.lean](TileCert.lean), [LinearLayout.lean](TileCert/Hardware/LinearLayout.lean) |
| Bank conflicts | Conflict counts and wavefronts on NVIDIA `sm_80`..`sm_121a` (`b8`..`b256`, `ldmatrix`/`stmatrix`, `ptxas` fusion heuristic) and AMD CDNA3/CDNA4 (`gfx942`/`gfx950`, 32/64-bank crossbar, `ds_read2`/`ds_write2`, transposed reads) | [BankModel.lean](TileCert/Hardware/BankModel.lean), [AmdLdsModel.lean](TileCert/Hardware/AmdLdsModel.lean) |
| Descriptors and TMEM | TMA descriptors, 64-bit `wgmma` and `tcgen05` descriptors, SMEM/LDS limits, Blackwell TMEM (`128x512`, `cta_group::{1,2}`), MXFP8/MXFP4/NVFP4 scale layouts | [DescriptorModel.lean](TileCert/Hardware/DescriptorModel.lean), [TmemModel.lean](TileCert/Hardware/TmemModel.lean), [BlockScaledModel.lean](TileCert/Hardware/BlockScaledModel.lean) |
| Alignment, races, global | Alignment faults, intra-warp write-write races, 32B NVIDIA and 64B AMD global coalescing, post-`ptxas` SASS bank conflicts / `LDS.64` splits / `LDL`/`STL` spills | [PtxIsa.lean](TileCert/Isa/PtxIsa.lean), [SassIsa.lean](TileCert/Isa/SassIsa.lean), [AmdIsa.lean](TileCert/Isa/AmdIsa.lean), [CoalesceModel.lean](TileCert/Hardware/CoalesceModel.lean) |
| Triton / Gluon `.ttgir` | `#ttg.{swizzled,amd_rotating,nvmma,padded,shared_linear}` and `#ttng.tensor_memory_encoding` | [Ttgir.lean](TileCert/Isa/Ttgir.lean) |
| Rewrite synthesis | Conflict-free swizzles (preserving vector alignment `MBase`), row padding, and dual-arch CDNA3+CDNA4 GF(2) XOR rules, with C++20 export | [OptimizerModel.lean](TileCert/Hardware/OptimizerModel.lean), [Parametric.lean](TileCert/Hardware/Parametric.lean), [CppExporter.lean](TileCert/Bridge/CppExporter.lean) |
| Parametric verification | Universal `∀ base stride` NVIDIA/AMD lifting, unbounded `∀ logRowB` swizzle proofs, runtime-param precondition synthesis (1–2 params via exact bit-window periodicity and warp-uniform abstraction), `BitVec 32` `bv_decide` certificates (`--emit-cert`), and JSON parameter grid checks | [Parametric.lean](TileCert/Hardware/Parametric.lean), [PtxIsa.lean](TileCert/Isa/PtxIsa.lean), [SassIsa.lean](TileCert/Isa/SassIsa.lean), [AmdIsa.lean](TileCert/Isa/AmdIsa.lean) |

## Trust boundary

TileCert explicitly separates **kernel-checked Lean 4 proofs** from **static ISA lowering guardrails** (both in docs and in the `verification_boundary` field of every `--json` report across `audit-ptx`, `audit-sass`, `audit-amdgpu`, and `audit-ttgir`):

- **Proved in Lean 4** (standard axioms `{propext, Classical.choice, Quot.sound}` only; zero `sorry`, `admit`, or `native_decide`): layout algebra, swizzle validity, NVIDIA/AMD bank-conflict freedom on resolved warp/wavefront traces, alignment, write-race / idempotent broadcast safety, 3-valued `KnownBits32` predicate pruning, TMA/WGMMA/UMMA descriptors, Blackwell TMEM bounds, Triton `.ttgir` layout encodings, and parametric periodicity ([Soundness.lean](TileCert/Isa/Soundness.lean)). Emitted `.lean` certificates typecheck independently via `lake env lean` (32-bit parametric certificates use `bv_decide`, which also trusts Lean's compiled LRAT checker).
- **Static ISA guardrails** (warnings / regression gates, not formal proofs): hot-loop register spills (`LDL`/`STL` in SASS, `scratch_*` in AMDGPU, `PATTERN-09`), `ptxas` `LDS.64` split-load detection, `ptxas` fusion heuristics, and `tilecert compare` vectorization regression checks.

The unproved TCB consists of the text parsers and abstract evaluators (`PtxIsa`, `SassIsa`, `AmdIsa`, `Ttgir`), C++ printer, optional Python wrappers, and (for PTX audits) `ptxas` lowering to SASS. AMDGPU `.s` is already final machine ISA; on NVIDIA, run `audit-sass` (or `tilecert audit --sass`) to verify compiled `sm_80`–`sm_121a` machine code directly and confirm wall-clock speedups with `ncu`. Pass `--strict` to fail closed on unsliced/unresolved ops, unconstrained parametric preconditions, or bounded-sample sites (use `--assume` to supply runtime constraints or `--emit-cert` for full `BitVec 32` `bv_decide` proofs). TileCert does not verify full functional equivalence, cross-warp memory-model races, or `mbarrier` protocols; see [docs/SCOPE_AND_LANDSCAPE.md](docs/SCOPE_AND_LANDSCAPE.md).

## Validation

Hardware models are checked against `ncu` and `rocprofv3` counter captures across 170/170 measured values on A100, A10G, L40S, H100, B200, B300, RTX PRO 6000 (`sm_120a`), RTX 5090 (`sm_120`), GB10 (`sm_121a`), MI300X, and MI350X ([docs/HARDWARE_MODELS.md](docs/HARDWARE_MODELS.md)), and differential-tested against PyCuTe, host C++20 CUTLASS, and Triton C++. Upstream bug reports and fixes are listed in [docs/UPSTREAM_CONTRIBUTIONS.md](docs/UPSTREAM_CONTRIBUTIONS.md).

## Build and test

```bash
make build && make test && make oracles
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

If you use TileCert or its silicon hardware models in research, please cite:

```bibtex
@software{saunders2026tilecert,
  author  = {Saunders, Dan},
  title   = {{TileCert}: Static Analyzer and Lean 4 Verifier for GPU Memory Layouts},
  year    = {2026},
  version = {0.3.0},
  url     = {https://github.com/djsaunde/tilecert}
}
```
