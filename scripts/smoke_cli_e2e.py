#!/usr/bin/env python3
"""
End-to-end cross-platform CLI torture smoke suite for installed `tilecert` wheels.

Validates real-world developer workflows across Linux x86_64, Linux aarch64, and
macOS Apple Silicon (both Apple-Clang-only and Homebrew-LLVM paths):
  1. Direct ISA auditing (PTX, AMDGPU, SASS, TTGIR) + JSON/SARIF/compare outputs.
  2. Standalone `.cu` compilation with <cmath>/<cstdlib>/<vector>/<cuda_runtime.h>,
     typed `cudaMalloc(&p, n)`, `dim3`, `cudaStream_t`, `uchar2`/`uchar3`, plus
     real 32-way bank conflict detection and verified fix synthesis.
  3. Standalone `.hip` compilation with <algorithm>/<vector>/<hip/hip_runtime.h>,
     typed `hipMalloc(&p, n)`, `hipDeviceProp_t::maxThreadsPerMultiProcessor`,
     `hipLaunchKernelGGL`, plus real CDNA3 LDS bank conflict detection.
  4. Mixed directory audit: skips non-CUDA `.a` archives cleanly, emits actionable
     `-I` / `--compile-commands` hints for missing external headers, and audits all
     valid GPU files in one pass.
  5. `--mode apple-clang`: verifies Apple Clang (no NVPTX/AMDGPU backends) emits
     clean `brew install llvm` hints with zero `__host__` overload collisions.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path


def _parse_summary(stdout: str) -> dict[str, int]:
    for line in reversed(stdout.splitlines()):
        if line.startswith("SUMMARY:"):
            return {k: int(v) for k, v in re.findall(r"([a-z_]+)=(\d+)", line)}
    raise AssertionError(f"Missing SUMMARY line in stdout:\n{stdout}")


CU_CONFLICT_SRC = r"""
#include <cmath>
#include <cstdlib>
#include <vector>
#include <cuda_runtime.h>

__constant__ float c_scale[4];

__global__ void conflict_cu_k(const float* in, float* out, int n) {
  __shared__ float smem[32][32];
  int tid = threadIdx.x;
  for (int r = 0; r < 32; ++r) {
    smem[r][tid] = in[r * 32 + tid];
  }
  __syncthreads();
  float acc = 0.0f;
  for (int k = 0; k < 4; ++k) {
    acc += smem[tid][k];
  }
  if (tid < n) {
    uchar2 p{0, (unsigned char)(tid & 255)};
    float v = fminf(fmaxf(fabsf(acc + (float)p.y), 0.0f), 255.0f);
    out[tid] = v + (float)abs(tid & 1);
  }
}

int get_cudart_ver() { return CUDART_VERSION; }

void launch_cu(int n, cudaStream_t stream) {
  cudaDeviceProp prop{};
  cudaGetDeviceProperties(&prop, 0);
  (void)prop.maxThreadsPerMultiProcessor;
  std::vector<float> host(n, 1.0f);
  float *d_in = nullptr, *d_out = nullptr;
  cudaMalloc(&d_in, host.size() * sizeof(float));
  cudaMalloc(&d_out, host.size() * sizeof(float));
  cudaMemcpyToSymbolAsync(c_scale, host.data(), sizeof(c_scale), 0, cudaMemcpyHostToDevice, stream);
  dim3 blk(32, 1, 1);
  dim3 grd(1, 1, 1);
  conflict_cu_k<<<grd, blk, 0, stream>>>(d_in, d_out, n);
  cudaDeviceSynchronize();
  cudaFree(d_in);
  cudaFree(d_out);
}
"""

CU_CLEAN_SRC = r"""
#include <cuda_runtime.h>

__global__ void clean_cu_k(const float* in, float* out, int n) {
  __shared__ float smem[32][33];
  int tid = threadIdx.x;
  for (int r = 0; r < 32; ++r) {
    smem[r][tid] = in[r * 32 + tid];
  }
  __syncthreads();
  float acc = 0.0f;
  for (int k = 0; k < 4; ++k) {
    acc += smem[tid][k];
  }
  if (tid < n) out[tid] = acc;
}
"""

HIP_CONFLICT_SRC = r"""
#include <hip/hip_runtime.h>
#include <algorithm>
#include <vector>

__global__ void conflict_hip_k(const float* in, float* out, int n) {
  __shared__ float smem[64][32];
  int tid = threadIdx.x;
  for (int r = 0; r < 64; ++r) {
    if (tid < 32) smem[r][tid] = in[r * 32 + tid];
  }
  __syncthreads();
  float acc = 0.0f;
  for (int k = 0; k < 4; ++k) {
    acc += smem[tid][k];
  }
  if (tid < n) out[tid] = acc;
}

void launch_hip(size_t n) {
  hipDeviceProp_t p{};
  hipGetDeviceProperties(&p, 0);
  int cap = p.maxThreadsPerMultiProcessor / (p.warpSize ? p.warpSize : 64);
  (void)cap;
  std::vector<float> host(n, 1.0f);
  std::sort(host.begin(), host.end());
  float *src = nullptr, *dst = nullptr;
  hipMalloc(&src, n * sizeof(float));
  hipMalloc(&dst, n * sizeof(float));
  hipLaunchKernelGGL(conflict_hip_k, dim3(1), dim3(64), 0, 0, src, dst, (int)n);
  hipDeviceSynchronize();
  hipFree(src);
  hipFree(dst);
}
"""

MISSING_HDR_CU = r"""
#include "nonexistent_external_sdk.cuh"
__global__ void stub_k() {}
"""

CLEAN_PTX = r"""
.version 8.7
.target sm_90a
.address_size 64
.visible .entry clean_ptx_k() {
  .shared .align 16 .b8 smem[256];
  .reg .u32 %r<4>;
  mov.u32 %r0, %tid.x;
  shl.b32 %r1, %r0, 2;
  mov.u32 %r2, smem;
  add.u32 %r2, %r2, %r1;
  ld.shared.b32 %r3, [%r2];
  ret;
}
"""

CLEAN_AMD = r"""
  .amdgcn_target "amdgcn-amd-amdhsa--gfx950"
  .globl clean_amd_k
clean_amd_k:
  v_lshlrev_b32_e32 v3, 2, v0
  ds_read_b32 v4, v3
  s_endpgm
.Lfunc_end0:
"""

CLEAN_SASS = r"""
code for sm_90a
Function : clean_sass_k
  /*0000*/ S2R R0, SR_TID.X ;
  /*0010*/ LEA R1, R0, RZ, 0x2 ;
  /*0020*/ LDS R4, [R1] ;
  /*0030*/ EXIT ;
"""

CLEAN_TTGIR = r"""
#shared = #ttg.nvmma_shared<{swizzlingByteWidth = 128, transposed = false, elementBitWidth = 16}>
#smem = #ttg.shared_memory
module attributes {"ttg.num-warps" = 4 : i32, "ttg.target" = "cuda:100"} {
  tt.func public @clean_ttgir_k(%a: !tt.ptr<bf16>) {
    %smem_a = ttg.local_alloc : () -> !ttg.memdesc<64x64xbf16, #shared, #smem, mutable>
    tt.return
  }
}
"""


def _run(cmd: list[str], env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
    return subprocess.run(cmd, text=True, capture_output=True, env=env)


def _check_direct_isas(tilecert: str, td: Path, env: dict[str, str]) -> None:
    p_ptx = td / "clean.ptx"
    p_amd = td / "clean.s"
    p_sass = td / "clean.sass"
    p_ttgir = td / "clean.ttgir"
    p_ptx.write_text(CLEAN_PTX)
    p_amd.write_text(CLEAN_AMD)
    p_sass.write_text(CLEAN_SASS)
    p_ttgir.write_text(CLEAN_TTGIR)

    out_json = td / "direct.json"
    out_sarif = td / "direct.sarif"
    r = _run(
        [
            tilecert, "audit",
            str(p_ptx), str(p_amd), str(p_sass), str(p_ttgir),
            "--json", str(out_json), "--sarif", str(out_sarif), "--user-only",
        ],
        env=env,
    )
    assert r.returncode == 0, f"direct ISA audit failed:\n{r.stdout}\n{r.stderr}"
    summary = _parse_summary(r.stdout)
    data = json.loads(out_json.read_text())
    assert len(data["files"]) == 4, data
    assert summary["compile_errors"] == 0, summary
    assert summary["conflicts"] == 0, summary
    sarif = json.loads(out_sarif.read_text())
    assert sarif.get("version") == "2.1.0", sarif
    print("[OK] Direct ISA audit (PTX + AMDGPU + SASS + TTGIR + JSON + SARIF + --user-only)")


def _check_non_cuda_archive_skip_and_missing_hdr(tilecert: str, td: Path, env: dict[str, str]) -> None:
    mix_dir = td / "mixed_repo"
    mix_dir.mkdir()
    (mix_dir / "clean.ptx").write_text(CLEAN_PTX)
    # Non-CUDA static archive (Rust/C style ar header without NV/AMD sections)
    (mix_dir / "libfoo_rust.a").write_bytes(b"!<arch>\n" + b"0" * 128)
    (mix_dir / "needs_sdk.cu").write_text(MISSING_HDR_CU)

    out_json = td / "mixed.json"
    r = _run([tilecert, "audit", str(mix_dir), "--json", str(out_json)], env=env)
    combined = r.stdout + "\n" + r.stderr
    assert "libfoo_rust.a" not in combined, f"non-CUDA .a archive should be skipped:\n{combined}"
    assert "nonexistent_external_sdk.cuh" in combined, f"missing header should be reported:\n{combined}"
    assert "--compile-commands" in combined or "brew install llvm" in combined, (
        f"expected actionable hint:\n{combined}"
    )
    data = json.loads(out_json.read_text())
    paths = [f.get("file", f.get("path", "")) for f in data["files"]]
    assert not any(p.endswith("libfoo_rust.a") for p in paths), paths
    print("[OK] Mixed directory audit (non-CUDA .a skipped, missing-header hint emitted)")


def _check_apple_clang_mode(tilecert: str, td: Path, env: dict[str, str]) -> None:
    cu = td / "conflict.cu"
    hip = td / "conflict.hip"
    cu.write_text(CU_CONFLICT_SRC)
    hip.write_text(HIP_CONFLICT_SRC)

    r_cu = _run([tilecert, "audit", str(cu), "--compiler", "clang"], env=env)
    out_cu = r_cu.stdout + "\n" + r_cu.stderr
    assert "cannot overload" not in out_cu, f"macOS __host__ overload regression:\n{out_cu}"
    assert "NVPTX backend" in out_cu and "brew install llvm" in out_cu, (
        f"expected clean Apple-Clang NVPTX hint:\n{out_cu}"
    )

    r_hip = _run([tilecert, "audit", str(hip), "--compiler", "clang"], env=env)
    out_hip = r_hip.stdout + "\n" + r_hip.stderr
    assert "AMDGPU backend" in out_hip and "brew install llvm" in out_hip, (
        f"expected clean Apple-Clang AMDGPU hint:\n{out_hip}"
    )
    print("[OK] Apple-Clang-only mode (clean brew install llvm hints, zero __host__ overload errors)")


def _check_full_cu_and_hip_compile(tilecert: str, td: Path, env: dict[str, str]) -> None:
    cu_bad = td / "conflict.cu"
    cu_good = td / "clean.cu"
    hip_bad = td / "conflict.hip"
    cu_bad.write_text(CU_CONFLICT_SRC)
    cu_good.write_text(CU_CLEAN_SRC)
    hip_bad.write_text(HIP_CONFLICT_SRC)

    # 1. Standalone .cu compile + bank conflict detection + verified fix synthesis
    cu_json = td / "cu.json"
    r_cu = _run(
        [tilecert, "audit", str(cu_bad), "--arch", "sm_90a", "--suggest-fix", "--json", str(cu_json)],
        env=env,
    )
    assert r_cu.returncode == 0, f"standalone .cu audit failed:\n{r_cu.stdout}\n{r_cu.stderr}"
    s_cu = _parse_summary(r_cu.stdout)
    assert s_cu["compile_errors"] == 0, (s_cu, r_cu.stdout, r_cu.stderr)
    assert s_cu["conflicts"] >= 1, f"expected >=1 bank conflict in conflict.cu:\n{r_cu.stdout}"
    assert s_cu["verified_fixes"] >= 1, f"expected >=1 verified fix in conflict.cu:\n{r_cu.stdout}"
    print(
        f"[OK] Standalone .cu audit (conflicts={s_cu['conflicts']}, "
        f"verified_fixes={s_cu['verified_fixes']})"
    )

    # 2. `tilecert compare` before vs after padding fix
    r_cmp = _run([tilecert, "compare", str(cu_bad), str(cu_good), "--arch", "sm_90a"], env=env)
    assert r_cmp.returncode == 0, f"compare failed:\n{r_cmp.stdout}\n{r_cmp.stderr}"
    print("[OK] tilecert compare (conflict.cu vs clean.cu)")

    # 3. Standalone .hip compile + CDNA3 LDS bank conflict detection + verified fix synthesis
    hip_json = td / "hip.json"
    r_hip = _run(
        [tilecert, "audit", str(hip_bad), "--arch", "gfx942", "--suggest-fix", "--json", str(hip_json)],
        env=env,
    )
    assert r_hip.returncode in (0, 1), f"standalone .hip audit crashed:\n{r_hip.stdout}\n{r_hip.stderr}"
    s_hip = _parse_summary(r_hip.stdout)
    assert s_hip["compile_errors"] == 0, (s_hip, r_hip.stdout, r_hip.stderr)
    assert s_hip["conflicts"] >= 1, f"expected >=1 LDS bank conflict in conflict.hip:\n{r_hip.stdout}"
    assert s_hip["verified_fixes"] >= 1, f"expected >=1 verified fix in conflict.hip:\n{r_hip.stdout}"
    print(
        f"[OK] Standalone .hip audit (conflicts={s_hip['conflicts']}, "
        f"verified_fixes={s_hip['verified_fixes']})"
    )


def main() -> int:
    ap = argparse.ArgumentParser(description="End-to-end cross-platform TileCert CLI smoke test")
    ap.add_argument("--tilecert", default="tilecert", help="Path to tilecert CLI binary")
    ap.add_argument(
        "--mode",
        choices=("full", "apple-clang"),
        default="full",
        help="'full' requires GPU-capable clang++ (Linux clang or macOS Homebrew LLVM); "
             "'apple-clang' tests Apple Clang fallback diagnostics + direct ISA auditing.",
    )
    args = ap.parse_args()

    env = dict(os.environ)
    if args.mode == "apple-clang":
        env["TILECERT_CLANG"] = "/usr/bin/clang++"
    else:
        env.pop("TILECERT_CLANG", None)

    r_ver = _run([args.tilecert, "--version"], env=env)
    assert r_ver.returncode == 0 and r_ver.stdout.startswith("tilecert "), (
        f"--version failed: rc={r_ver.returncode} out={r_ver.stdout!r} err={r_ver.stderr!r}"
    )
    print(f"[OK] Version: {r_ver.stdout.strip()} (platform={sys.platform}, mode={args.mode})")

    with tempfile.TemporaryDirectory(prefix="tilecert_e2e_") as td_str:
        td = Path(td_str)
        _check_direct_isas(args.tilecert, td, env)
        _check_non_cuda_archive_skip_and_missing_hdr(args.tilecert, td, env)
        if args.mode == "apple-clang":
            _check_apple_clang_mode(args.tilecert, td, env)
        else:
            _check_full_cu_and_hip_compile(args.tilecert, td, env)

    print(f"ALL CLI E2E SMOKE CHECKS PASSED (mode={args.mode})!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
