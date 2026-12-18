#!/usr/bin/env python3
"""Unified thin `tilecert` CLI backed 100% by native `tilecert-lean` (zero Python in the verification TCB).

Python handles only outer-loop developer ergonomics:
  - `.cu` / `.hip` compilation with DWARF `-lineinfo` (`nvcc`/`hipcc`/`clang++`)
  - Binary unpacking (`cuobjdump --dump-ptx`, `llvm-objdump -d`) for `.cubin`/`.so`/`.o`/`.hsaco`
  - Triton `.ttgir` capture (`TRITON_DUMP_DIR` / `TRITON_CACHE_DIR`)
  - Drop-in `nvcc` / `hipcc` build wrapper (`tilecert wrap <nvcc|hipcc>`)
  - Multi-file SARIF 2.1.0 merging & diff-only baseline gating (`tilecert.baseline`)
"""

from __future__ import annotations

import argparse
import ast
import glob
import hashlib
import importlib.util
import io
import json
import mmap
import os
import platform
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import zlib
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

from tilecert import __version__


def _resolve_repo_root() -> str:
    here = Path(__file__).resolve().parent
    for cand in (here.parent, here.parent.parent, here.parent.parent.parent):
        if (cand / "lakefile.toml").is_file() or (cand / ".lake").is_dir():
            return str(cand)
    return str(here.parent.parent)


REPO_ROOT = _resolve_repo_root()
BUNDLED_LEAN_CLI = os.path.join(os.path.dirname(os.path.abspath(__file__)), "bin", "tilecert-lean")
LEAN_CLI = os.path.join(REPO_ROOT, ".lake", "build", "bin", "tilecert-lean")

AUDIT_EXTS = (".cu", ".hip", ".ptx", ".sass", ".s", ".amdgcn", ".ttgir")
NVIDIA_BIN_EXTS = (".cubin", ".fatbin", ".o", ".so", ".a")
AMD_BIN_EXTS = (".hsaco", ".co")

_COMMON_VEC_SHIM = r"""
struct alignas(2) char2 { signed char x, y; };
struct char3 { signed char x, y, z; };
struct alignas(4) char4 { signed char x, y, z, w; };
struct alignas(2) uchar2 { unsigned char x, y; };
struct uchar3 { unsigned char x, y, z; };
struct alignas(4) uchar4 { unsigned char x, y, z, w; };
struct alignas(4) short2 { short x, y; };
struct short3 { short x, y, z; };
struct alignas(8) short4 { short x, y, z, w; };
struct alignas(4) ushort2 { unsigned short x, y; };
struct ushort3 { unsigned short x, y, z; };
struct alignas(8) ushort4 { unsigned short x, y, z, w; };
struct alignas(8) int2 { int x, y; };
struct int3 { int x, y, z; };
struct alignas(16) int4 { int x, y, z, w; };
struct alignas(8) uint2 { unsigned int x, y; };
struct uint3 { unsigned int x, y, z; };
struct alignas(16) uint4 { unsigned int x, y, z, w; };
struct alignas(16) longlong2 { long long x, y; };
struct alignas(16) ulonglong2 { unsigned long long x, y; };
struct alignas(8) float2 { float x, y; };
struct float3 { float x, y, z; };
struct alignas(16) float4 { float x, y, z, w; };
struct alignas(16) double2 { double x, y; };
struct double3 { double x, y, z; };
struct alignas(16) double4 { double x, y, z, w; };
struct alignas(2) __half { unsigned short __x; __device__ __host__ __half() = default; __device__ __host__ __half(float f) : __x(static_cast<unsigned short>(f)) {} __device__ __host__ operator float() const { return static_cast<float>(__x); } };
typedef __half half;
struct alignas(4) __half2 { __half x, y; };
typedef __half2 half2;
struct alignas(2) __nv_bfloat16 { unsigned short __x; __device__ __host__ __nv_bfloat16() = default; __device__ __host__ __nv_bfloat16(float f) : __x(static_cast<unsigned short>(f)) {} __device__ __host__ operator float() const { return static_cast<float>(__x); } };
struct alignas(4) __nv_bfloat162 { __nv_bfloat16 x, y; };
__device__ __host__ __forceinline__ uchar2 make_uchar2(unsigned char x, unsigned char y) { return {x, y}; }
__device__ __host__ __forceinline__ uchar3 make_uchar3(unsigned char x, unsigned char y, unsigned char z) { return {x, y, z}; }
__device__ __host__ __forceinline__ uchar4 make_uchar4(unsigned char x, unsigned char y, unsigned char z, unsigned char w) { return {x, y, z, w}; }
__device__ __host__ __forceinline__ float2 make_float2(float x, float y) { return {x, y}; }
__device__ __host__ __forceinline__ float3 make_float3(float x, float y, float z) { return {x, y, z}; }
__device__ __host__ __forceinline__ float4 make_float4(float x, float y, float z, float w) { return {x, y, z, w}; }
__device__ __host__ __forceinline__ int2 make_int2(int x, int y) { return {x, y}; }
__device__ __host__ __forceinline__ int3 make_int3(int x, int y, int z) { return {x, y, z}; }
__device__ __host__ __forceinline__ int4 make_int4(int x, int y, int z, int w) { return {x, y, z, w}; }
__device__ __host__ __forceinline__ uint2 make_uint2(unsigned int x, unsigned int y) { return {x, y}; }
__device__ __host__ __forceinline__ uint3 make_uint3(unsigned int x, unsigned int y, unsigned int z) { return {x, y, z}; }
__device__ __host__ __forceinline__ uint4 make_uint4(unsigned int x, unsigned int y, unsigned int z, unsigned int w) { return {x, y, z, w}; }
template <typename T> __device__ __forceinline__ T __ldg(const T* p) { return *p; }
"""

_AARCH64_LINUX_SVE_SHIM = r"""
#if defined(__clang_major__) && __clang_major__ < 20
typedef float __SVFloat32_t;
typedef double __SVFloat64_t;
typedef bool __SVBool_t;
#endif
"""


def _device_arch_compat_preamble(guard_macro: str) -> str:
    sve = _AARCH64_LINUX_SVE_SHIM if (sys.platform == "linux" and platform.machine() in ("aarch64", "arm64")) else ""
    return (
        f"#pragma once\n"
        f"#if defined({guard_macro})\n"
        f"#undef __FLOAT128__\n"
        f"#undef __SIZEOF_FLOAT128__\n"
        f"{sve}"
        f"#endif\n"
    )


_MINIMAL_CUDA_SHIM = (
    r"""
#include <cstddef>
#include <cstdint>
#define CUDART_VERSION 12060
#define __global__ __attribute__((global))
#define __device__ __attribute__((device))
#define __host__ __attribute__((host))
#define __shared__ __attribute__((shared))
#define __constant__ __attribute__((constant))
#define __forceinline__ __attribute__((always_inline)) inline
struct dim3 {
  unsigned int x, y, z;
  __host__ __device__ constexpr dim3(unsigned int vx = 1, unsigned int vy = 1, unsigned int vz = 1) : x(vx), y(vy), z(vz) {}
};
struct __tc_dim3 { unsigned int x, y, z; };
typedef struct CUstream_st* CUstream;
typedef CUstream cudaStream_t;
typedef unsigned long long cudaTextureObject_t;
typedef unsigned long long cudaSurfaceObject_t;
enum cudaError_t { cudaSuccess = 0 };
enum cudaMemcpyKind {
  cudaMemcpyHostToHost = 0,
  cudaMemcpyHostToDevice = 1,
  cudaMemcpyDeviceToHost = 2,
  cudaMemcpyDeviceToDevice = 3,
  cudaMemcpyDefault = 4
};
struct cudaResourceDesc { int resType; };
struct cudaTextureDesc { int addressMode[3]; int filterMode; int readMode; int normalizedCoords; };
struct cudaDeviceProp {
  char name[256];
  size_t totalGlobalMem;
  size_t sharedMemPerBlock;
  size_t sharedMemPerMultiprocessor;
  int warpSize;
  int maxThreadsPerBlock;
  int multiProcessorCount;
  int maxThreadsPerMultiProcessor;
  int clockRate;
  int memoryClockRate;
  int memoryBusWidth;
  int major;
  int minor;
};
extern "C" {
  unsigned __cudaPushCallConfiguration(dim3 gridDim, dim3 blockDim, size_t sharedMem = 0, cudaStream_t stream = nullptr);
  int cudaConfigureCall(dim3 gridDim, dim3 blockDim, size_t sharedMem = 0, cudaStream_t stream = nullptr);
  cudaError_t cudaMalloc(void**, size_t);
  cudaError_t cudaFree(void*);
  cudaError_t cudaMemcpy(void*, const void*, size_t, cudaMemcpyKind);
  cudaError_t cudaMemcpyAsync(void*, const void*, size_t, cudaMemcpyKind, cudaStream_t = nullptr);
  cudaError_t cudaMemset(void*, int, size_t);
  cudaError_t cudaDeviceSynchronize(void);
  cudaError_t cudaGetLastError(void);
  const char* cudaGetErrorString(cudaError_t);
  cudaError_t cudaGetDeviceProperties(cudaDeviceProp*, int);
  cudaError_t cudaSetDevice(int);
  cudaError_t cudaCreateTextureObject(cudaTextureObject_t*, const cudaResourceDesc*, const cudaTextureDesc*, const void* = nullptr);
  cudaError_t cudaDestroyTextureObject(cudaTextureObject_t);
}
template <typename T>
__host__ inline cudaError_t cudaMalloc(T** devPtr, size_t size) { return cudaMalloc(reinterpret_cast<void**>(devPtr), size); }
template <typename T>
__host__ inline cudaError_t cudaMemcpyToSymbol(const T&, const void*, size_t, size_t = 0, cudaMemcpyKind = cudaMemcpyHostToDevice) { return cudaSuccess; }
template <typename T>
__host__ inline cudaError_t cudaMemcpyToSymbolAsync(const T&, const void*, size_t, size_t = 0, cudaMemcpyKind = cudaMemcpyHostToDevice, cudaStream_t = nullptr) { return cudaSuccess; }
__device__ __forceinline__ float fminf(float a, float b) { return a < b ? a : b; }
__device__ __forceinline__ float fmaxf(float a, float b) { return a > b ? a : b; }
__device__ __forceinline__ float fabsf(float a) { return a < 0.0f ? -a : a; }
__device__ __forceinline__ int abs(int a) { return a < 0 ? -a : a; }
__device__ __forceinline__ unsigned int __tc_tidx() { unsigned int r; asm("mov.u32 %0, %%tid.x;" : "=r"(r)); return r; }
__device__ __forceinline__ unsigned int __tc_tidy() { unsigned int r; asm("mov.u32 %0, %%tid.y;" : "=r"(r)); return r; }
__device__ __forceinline__ unsigned int __tc_tidz() { unsigned int r; asm("mov.u32 %0, %%tid.z;" : "=r"(r)); return r; }
__device__ __forceinline__ unsigned int __tc_bidx() { unsigned int r; asm("mov.u32 %0, %%ctaid.x;" : "=r"(r)); return r; }
__device__ __forceinline__ unsigned int __tc_bidy() { unsigned int r; asm("mov.u32 %0, %%ctaid.y;" : "=r"(r)); return r; }
__device__ __forceinline__ unsigned int __tc_bidz() { unsigned int r; asm("mov.u32 %0, %%ctaid.z;" : "=r"(r)); return r; }
__device__ __forceinline__ unsigned int __tc_bdx() { unsigned int r; asm("mov.u32 %0, %%ntid.x;" : "=r"(r)); return r; }
__device__ __forceinline__ unsigned int __tc_bdy() { unsigned int r; asm("mov.u32 %0, %%ntid.y;" : "=r"(r)); return r; }
__device__ __forceinline__ unsigned int __tc_bdz() { unsigned int r; asm("mov.u32 %0, %%ntid.z;" : "=r"(r)); return r; }
__device__ __forceinline__ unsigned int __tc_gdx() { unsigned int r; asm("mov.u32 %0, %%nctaid.x;" : "=r"(r)); return r; }
__device__ __forceinline__ unsigned int __tc_gdy() { unsigned int r; asm("mov.u32 %0, %%nctaid.y;" : "=r"(r)); return r; }
__device__ __forceinline__ unsigned int __tc_gdz() { unsigned int r; asm("mov.u32 %0, %%nctaid.z;" : "=r"(r)); return r; }
#define threadIdx (__tc_dim3{__tc_tidx(), __tc_tidy(), __tc_tidz()})
#define blockIdx (__tc_dim3{__tc_bidx(), __tc_bidy(), __tc_bidz()})
#define blockDim (__tc_dim3{__tc_bdx(), __tc_bdy(), __tc_bdz()})
#define gridDim (__tc_dim3{__tc_gdx(), __tc_gdy(), __tc_gdz()})
static constexpr int warpSize = 32;
__device__ __forceinline__ void __syncwarp(unsigned int mask = 0xffffffffu) { asm volatile("bar.warp.sync %0;" :: "r"(mask) : "memory"); }
"""
    + _COMMON_VEC_SHIM
)

_MINIMAL_HIP_SHIM = (
    r"""
#include <cstddef>
#include <cstdint>
#define __global__ __attribute__((global))
#define __device__ __attribute__((device))
#define __host__ __attribute__((host))
#define __shared__ __attribute__((shared))
#define __constant__ __attribute__((constant))
#define __forceinline__ __attribute__((always_inline)) inline
struct dim3 {
  unsigned int x, y, z;
  __host__ __device__ constexpr dim3(unsigned int vx = 1, unsigned int vy = 1, unsigned int vz = 1) : x(vx), y(vy), z(vz) {}
};
struct __tc_dim3 { unsigned int x, y, z; };
typedef struct ihipStream_t* hipStream_t;
typedef struct ihipEvent_t* hipEvent_t;
enum hipError_t { hipSuccess = 0 };
enum hipMemcpyKind {
  hipMemcpyHostToHost = 0,
  hipMemcpyHostToDevice = 1,
  hipMemcpyDeviceToHost = 2,
  hipMemcpyDeviceToDevice = 3,
  hipMemcpyDefault = 4
};
struct hipDeviceProp_t {
  char name[256];
  char gcnArchName[256];
  size_t totalGlobalMem;
  size_t sharedMemPerBlock;
  size_t sharedMemPerMultiprocessor;
  int warpSize;
  int maxThreadsPerBlock;
  int multiProcessorCount;
  int maxThreadsPerMultiProcessor;
  int clockRate;
  int memoryClockRate;
  int memoryBusWidth;
  int major;
  int minor;
};
extern "C" {
  unsigned __hipPushCallConfiguration(dim3 gridDim, dim3 blockDim, size_t sharedMem = 0, hipStream_t stream = nullptr);
  int hipConfigureCall(dim3 gridDim, dim3 blockDim, size_t sharedMem = 0, hipStream_t stream = nullptr);
  hipError_t hipMalloc(void**, size_t);
  hipError_t hipFree(void*);
  hipError_t hipMemcpy(void*, const void*, size_t, hipMemcpyKind);
  hipError_t hipMemcpyAsync(void*, const void*, size_t, hipMemcpyKind, hipStream_t = nullptr);
  hipError_t hipMemset(void*, int, size_t);
  hipError_t hipDeviceSynchronize(void);
  hipError_t hipGetLastError(void);
  const char* hipGetErrorString(hipError_t);
  hipError_t hipEventCreate(hipEvent_t*);
  hipError_t hipEventDestroy(hipEvent_t);
  hipError_t hipEventRecord(hipEvent_t, hipStream_t = nullptr);
  hipError_t hipEventSynchronize(hipEvent_t);
  hipError_t hipEventElapsedTime(float*, hipEvent_t, hipEvent_t);
  hipError_t hipGetDeviceProperties(hipDeviceProp_t*, int);
  hipError_t hipSetDevice(int);
}
template <typename T>
__host__ inline hipError_t hipMalloc(T** devPtr, size_t size) { return hipMalloc(reinterpret_cast<void**>(devPtr), size); }
#define hipLaunchKernelGGL(kernelName, numblocks, numthreads, memperblock, streamId, ...) \
  kernelName<<<numblocks, numthreads, memperblock, streamId>>>(__VA_ARGS__)
__device__ __forceinline__ unsigned int __tc_hip_bdx() { return __builtin_amdgcn_dispatch_ptr() ? *((const unsigned short*)((const char*)__builtin_amdgcn_dispatch_ptr() + 4)) : 64u; }
__device__ __forceinline__ unsigned int __tc_hip_bdy() { return __builtin_amdgcn_dispatch_ptr() ? *((const unsigned short*)((const char*)__builtin_amdgcn_dispatch_ptr() + 6)) : 1u; }
__device__ __forceinline__ unsigned int __tc_hip_bdz() { return __builtin_amdgcn_dispatch_ptr() ? *((const unsigned short*)((const char*)__builtin_amdgcn_dispatch_ptr() + 8)) : 1u; }
__device__ __forceinline__ unsigned int __tc_hip_gdx() { return __builtin_amdgcn_dispatch_ptr() ? *((const unsigned int*)((const char*)__builtin_amdgcn_dispatch_ptr() + 12)) / __tc_hip_bdx() : 1u; }
__device__ __forceinline__ unsigned int __tc_hip_gdy() { return __builtin_amdgcn_dispatch_ptr() ? *((const unsigned int*)((const char*)__builtin_amdgcn_dispatch_ptr() + 16)) / __tc_hip_bdy() : 1u; }
__device__ __forceinline__ unsigned int __tc_hip_gdz() { return __builtin_amdgcn_dispatch_ptr() ? *((const unsigned int*)((const char*)__builtin_amdgcn_dispatch_ptr() + 20)) / __tc_hip_bdz() : 1u; }
#define threadIdx (__tc_dim3{__builtin_amdgcn_workitem_id_x(), __builtin_amdgcn_workitem_id_y(), __builtin_amdgcn_workitem_id_z()})
#define blockIdx (__tc_dim3{__builtin_amdgcn_workgroup_id_x(), __builtin_amdgcn_workgroup_id_y(), __builtin_amdgcn_workgroup_id_z()})
#define blockDim (__tc_dim3{__tc_hip_bdx(), __tc_hip_bdy(), __tc_hip_bdz()})
#define gridDim (__tc_dim3{__tc_hip_gdx(), __tc_hip_gdy(), __tc_hip_gdz()})
static constexpr int warpSize = 64;
__device__ __forceinline__ void __syncthreads() { __builtin_amdgcn_s_barrier(); }
"""
    + _COMMON_VEC_SHIM
)

_HIP_STUB_HEADERS = (
    "hip/hip_runtime.h",
    "hip/hip_runtime_api.h",
    "hip/hip_fp16.h",
    "hip/hip_bf16.h",
    "hip/hip_bfloat16.h",
)

_CUDA_STUB_HEADERS = (
    "cuda.h",
    "cuda_runtime.h",
    "cuda_runtime_api.h",
    "cuda_fp16.h",
    "cuda_bf16.h",
    "device_launch_parameters.h",
)


def _is_executable_file(path: Optional[str]) -> bool:
    return bool(path and os.path.isfile(path) and os.access(path, os.X_OK))


def _lean_cli_missing_msg() -> str:
    return (
        f"ERROR: `tilecert-lean` executable not found (checked TILECERT_LEAN_CLI, {BUNDLED_LEAN_CLI}, {LEAN_CLI}, and PATH). "
        "Install a prebuilt wheel (`pip install tilecert`), download a release tarball from "
        "https://github.com/djsaunde/tilecert/releases, or build from source with `LEAN_NUM_THREADS=2 lake build`."
    )


def _find_lean_cli() -> Optional[str]:
    env_cli = os.environ.get("TILECERT_LEAN_CLI")
    if _is_executable_file(env_cli):
        return env_cli
    if _is_executable_file(BUNDLED_LEAN_CLI):
        return BUNDLED_LEAN_CLI
    if _is_executable_file(LEAN_CLI):
        return LEAN_CLI
    found = shutil.which("tilecert-lean")
    if _is_executable_file(found):
        try:
            if sys.argv and os.path.realpath(found) == os.path.realpath(sys.argv[0]):
                return None
        except OSError:
            pass
        return found
    return None


def main_lean_proxy(argv: Optional[List[str]] = None) -> int:
    """Console-script proxy so `pip install tilecert` also exposes `tilecert-lean` directly."""
    cli = _find_lean_cli()
    if not cli:
        print(_lean_cli_missing_msg(), file=sys.stderr)
        return 2
    args = sys.argv[1:] if argv is None else list(argv)
    if argv is None:
        os.execv(cli, [cli, *args])
    proc = subprocess.run([cli, *args], check=False)
    return proc.returncode


def _split_eq_flags(args: List[str]) -> List[str]:
    out: List[str] = []
    for a in args:
        if a.startswith("--") and "=" in a:
            k, v = a.split("=", 1)
            out.extend([k, v])
        else:
            out.append(a)
    return out


def _delegate_lean(subcmd: str, rest: List[str]) -> int:
    cli = _find_lean_cli()
    if not cli:
        print(_lean_cli_missing_msg(), file=sys.stderr)
        return 2
    return subprocess.run([cli, subcmd] + _split_eq_flags(rest)).returncode


def _which_excluding(name: str, exclude_real: Optional[str]) -> Optional[str]:
    w = shutil.which(name)
    if w and (not exclude_real or os.path.realpath(w) != exclude_real):
        return w
    if not exclude_real:
        return None
    for d in os.environ.get("PATH", "").split(os.pathsep):
        if not d:
            continue
        cand = os.path.join(d, name)
        if _is_executable_file(cand) and os.path.realpath(cand) != exclude_real:
            return cand
    return None


def _find_tool(env_var: str, candidates: Tuple[str, ...]) -> Optional[str]:
    self_wrap = os.environ.get("TILECERT_WRAPPER_SELF")
    exclude_real = os.path.realpath(self_wrap) if self_wrap else None
    ev = os.environ.get(env_var)
    if _is_executable_file(ev):
        if not exclude_real or os.path.realpath(ev) != exclude_real:
            return ev
    for c in candidates:
        p = c if os.path.isabs(c) else _which_excluding(c, exclude_real)
        if _is_executable_file(p):
            if exclude_real and os.path.realpath(p) == exclude_real:
                continue
            return p
    return None


def _cuda_tool_candidates(tool: str, pip_pkg: str) -> Tuple[str, ...]:
    cands: List[str] = [tool]
    for env_key in ("CUDA_HOME", "CUDA_PATH"):
        base = os.environ.get(env_key)
        if base:
            cands.append(os.path.join(base, "bin", tool))
    cands.extend([
        os.path.expanduser(f"~/.local/cuda/bin/{tool}"),
        f"/usr/local/cuda/bin/{tool}",
    ])
    cands.extend(sorted(glob.glob(os.path.join(sys.prefix, f"lib/python*/site-packages/nvidia/{pip_pkg}/bin/{tool}"))))
    cands.extend(sorted(glob.glob(os.path.join(REPO_ROOT, f".venv/lib/python*/site-packages/nvidia/{pip_pkg}/bin/{tool}"))))
    return tuple(cands)


def _nvcc_candidates() -> Tuple[str, ...]:
    return _cuda_tool_candidates("nvcc", "cuda_nvcc")


def _ptxas_candidates() -> Tuple[str, ...]:
    return _cuda_tool_candidates("ptxas", "cuda_nvcc")


def _cuobjdump_candidates() -> Tuple[str, ...]:
    return _cuda_tool_candidates("cuobjdump", "cuda_cuobjdump")


def _nvdisasm_candidates() -> Tuple[str, ...]:
    return _cuda_tool_candidates("nvdisasm", "cuda_nvdisasm")


def _hipcc_candidates() -> Tuple[str, ...]:
    cands: List[str] = ["hipcc"]
    for env_key in ("ROCM_PATH", "HIP_PATH"):
        base = os.environ.get(env_key)
        if base:
            cands.append(os.path.join(base, "bin", "hipcc"))
    cands.extend([
        os.path.expanduser("~/.local/rocm/bin/hipcc"),
        "/opt/rocm/bin/hipcc",
    ])
    return tuple(cands)


def _detect_ptx_arch(ptx_text: str, default: str = "sm_100a") -> str:
    m = re.search(r"^\s*\.target\s+(sm_[0-9a-zA-Z_]+)", ptx_text, flags=re.M)
    return m.group(1) if m else default


def parse_sass_smem_ops(sass_text: str) -> Dict[str, Dict[str, int]]:
    """Parse `cuobjdump --dump-sass` or `nvdisasm` output into per-kernel SMEM op histograms.
    Distinguishes scalar (`LDS.32`/`STS.32`) vs vectorized (`LDS.64`/`LDS.128`/`STS.64`/`STS.128`)
    and matrix (`LDSM`/`STSM`) instructions to catch `ptxas` vectorization/fusion regressions."""
    kernels: Dict[str, Dict[str, int]] = {}
    cur_kernel: Optional[str] = None

    def ensure_kernel(name: str) -> Dict[str, int]:
        if name not in kernels:
            kernels[name] = {
                "lds_8": 0, "lds_16": 0, "lds_32": 0, "lds_64": 0, "lds_128": 0,
                "sts_8": 0, "sts_16": 0, "sts_32": 0, "sts_64": 0, "sts_128": 0,
                "ldsm": 0, "stsm": 0, "total": 0,
            }
        return kernels[name]

    fn_re = re.compile(r"^\s*Function\s*:\s*(\S+)")
    glob_re = re.compile(r"^\s*\.global\s+(\S+)")
    lbl_re = re.compile(r"^([A-Za-z_][A-Za-z0-9_.$]*):\s*$")
    inst_re = re.compile(r"^\s*(?:/\*[0-9a-fA-F]+\*/\s*)?(?:@!?[A-Za-z0-9_]+\s+)?([A-Z][A-Z0-9_.]+)\b")

    for ln in sass_text.splitlines():
        m = fn_re.match(ln)
        if m:
            cur_kernel = m.group(1)
            ensure_kernel(cur_kernel)
            continue
        m = glob_re.match(ln)
        if m:
            cur_kernel = m.group(1)
            ensure_kernel(cur_kernel)
            continue
        m = lbl_re.match(ln)
        if m and not m.group(1).startswith((".L", "BB")):
            cur_kernel = m.group(1)
            ensure_kernel(cur_kernel)
            continue
        m = inst_re.match(ln)
        if not m:
            continue
        op = m.group(1)
        parts = op.split(".")
        base = parts[0]
        mods = set(parts[1:])
        key: Optional[str] = None
        if base == "LDSM":
            key = "ldsm"
        elif base == "STSM":
            key = "stsm"
        elif base == "LDS":
            if "128" in mods or "U128" in mods:
                key = "lds_128"
            elif "64" in mods or "U64" in mods:
                key = "lds_64"
            elif "16" in mods or "U16" in mods or "S16" in mods:
                key = "lds_16"
            elif "8" in mods or "U8" in mods or "S8" in mods:
                key = "lds_8"
            else:
                key = "lds_32"
        elif base == "STS":
            if "128" in mods or "U128" in mods:
                key = "sts_128"
            elif "64" in mods or "U64" in mods:
                key = "sts_64"
            elif "16" in mods or "U16" in mods or "S16" in mods:
                key = "sts_16"
            elif "8" in mods or "U8" in mods or "S8" in mods:
                key = "sts_8"
            else:
                key = "sts_32"
        if key is not None:
            kn = cur_kernel or "<sass>"
            d = ensure_kernel(kn)
            d[key] += 1
            d["total"] += 1
    return kernels


def _disassemble_binary_to_sass(fpath: str, out_sass: str) -> Tuple[bool, str]:
    """Disassemble an NVIDIA binary (`.cubin`/`.fatbin`/`.so`/`.o`/`.a`) to SASS text.
    Prefers `nvdisasm -g` on `.cubin` to preserve `-lineinfo` (`//## File "...", line N`),
    falling back to `cuobjdump --dump-sass`."""
    nvdisasm = _find_tool("TILECERT_NVDISASM", _nvdisasm_candidates())
    cuobjdump = _find_tool("TILECERT_CUOBJDUMP", _cuobjdump_candidates())
    last_err = ""
    if nvdisasm and fpath.lower().endswith(".cubin"):
        for extra in (["-g"], []):
            r = subprocess.run([nvdisasm] + extra + [fpath], text=True, capture_output=True)
            if r.returncode == 0 and r.stdout.strip():
                Path(out_sass).write_text(r.stdout, encoding="utf-8")
                return True, ""
            last_err = (r.stderr or r.stdout).strip()
    if cuobjdump:
        r = subprocess.run([cuobjdump, "--dump-sass", fpath], text=True, capture_output=True)
        if r.returncode == 0 and ("Function :" in r.stdout or "/*" in r.stdout):
            Path(out_sass).write_text(r.stdout, encoding="utf-8")
            return True, ""
        last_err = (r.stderr or r.stdout).strip()
    if not nvdisasm and not cuobjdump:
        return False, "neither cuobjdump nor nvdisasm found to disassemble NVIDIA binary to SASS"
    return False, last_err or f"no SASS sections found in {fpath}"


def _extract_sass_smem_ops(fpath: str) -> Optional[Dict[str, Dict[str, int]]]:
    """Disassemble an NVIDIA binary (`.cubin`/`.o`/`.so`) via `cuobjdump --dump-sass` or `nvdisasm`."""
    cuobjdump = _find_tool("TILECERT_CUOBJDUMP", _cuobjdump_candidates())
    if cuobjdump:
        r = subprocess.run([cuobjdump, "--dump-sass", fpath], text=True, capture_output=True)
        if r.returncode == 0 and r.stdout.strip():
            parsed = parse_sass_smem_ops(r.stdout)
            if parsed:
                return parsed
    nvdisasm = _find_tool("TILECERT_NVDISASM", _nvdisasm_candidates())
    if nvdisasm and fpath.lower().endswith(".cubin"):
        r = subprocess.run([nvdisasm, fpath], text=True, capture_output=True)
        if r.returncode == 0 and r.stdout.strip():
            parsed = parse_sass_smem_ops(r.stdout)
            if parsed:
                return parsed
    return None


def _split_cuobjdump_ptx(dump_text: str) -> List[Tuple[str, str]]:
    sections: List[Tuple[str, str]] = []
    cur: List[str] = []
    in_ptx = False
    for ln in dump_text.splitlines():
        if re.match(r"^\s*\.version\s+\d+\.\d+", ln):
            if in_ptx and cur:
                txt = "\n".join(cur)
                sections.append((_detect_ptx_arch(txt), txt))
            cur = [ln]
            in_ptx = True
        elif in_ptx:
            if ln.startswith(("Fatbin ", "=====")):
                txt = "\n".join(cur)
                sections.append((_detect_ptx_arch(txt), txt))
                cur = []
                in_ptx = False
            else:
                cur.append(ln)
    if in_ptx and cur:
        txt = "\n".join(cur)
        sections.append((_detect_ptx_arch(txt), txt))
    return sections


def _normalize_uri(uri: str, base_dir: str, fallback_source: str) -> str:
    if not uri or uri in ("<stdin>", "<unknown>"):
        uri = fallback_source
    if ("tilecert_audit_" in uri or "tilecert_action_" in uri) and fallback_source:
        uri = fallback_source
    try:
        rel = os.path.relpath(os.path.abspath(uri), os.path.abspath(base_dir))
        if not rel.startswith(".."):
            return rel.replace(os.sep, "/")
    except Exception:
        pass
    return uri.replace(os.sep, "/")


def merge_sarif_docs(docs: List[Tuple[Dict[str, Any], str]], base_dir: str) -> Dict[str, Any]:
    from tilecert.baseline import _RULES

    known_rules: Dict[str, Dict[str, Any]] = {
        rid: {"id": rid, "shortDescription": {"text": desc}, "defaultConfiguration": {"level": level}}
        for rid, level, desc in _RULES.values()
    }
    rules_by_id: Dict[str, Dict[str, Any]] = {}
    all_results: List[Dict[str, Any]] = []
    for doc, fallback_src in docs:
        for run in doc.get("runs", []):
            driver = (run.get("tool") or {}).get("driver") or {}
            for rule in driver.get("rules") or []:
                rid = rule.get("id")
                if rid and rid not in rules_by_id:
                    rules_by_id[rid] = rule
            for res in run.get("results") or []:
                rc = json.loads(json.dumps(res))
                rid = rc.get("ruleId")
                if rid and rid not in rules_by_id:
                    rules_by_id[rid] = known_rules.get(
                        rid,
                        {"id": rid, "shortDescription": {"text": rid}},
                    )
                for loc in rc.get("locations") or []:
                    al = (loc.get("physicalLocation") or {}).get("artifactLocation")
                    if isinstance(al, dict) and "uri" in al:
                        al["uri"] = _normalize_uri(str(al["uri"]), base_dir, fallback_src)
                all_results.append(rc)
    return {
        "version": "2.1.0",
        "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "runs": [{
            "tool": {
                "driver": {
                    "name": "TileCert",
                    "version": __version__,
                    "informationUri": "https://github.com/djsaunde/tilecert",
                    "rules": list(rules_by_id.values()),
                }
            },
            "results": all_results,
        }],
    }


def _clang_candidates() -> Tuple[str, ...]:
    if sys.platform == "darwin":
        return (
            "/opt/homebrew/opt/llvm/bin/clang++",
            "/usr/local/opt/llvm/bin/clang++",
            "clang++",
            "clang++-19",
            "clang++-18",
            "clang++-17",
        )
    return (
        "clang++-20",
        "clang++-19",
        "clang++-18",
        "clang++-17",
        "clang++-16",
        "clang++",
        "/opt/rocm/llvm/bin/clang++",
    )


_DARWIN_SDK_FLAGS_CACHE: Optional[List[str]] = None


def _darwin_sdk_flags() -> List[str]:
    """Return ['-isysroot', sdk_path] on macOS so Homebrew LLVM finds C SDK headers during HIP/CUDA device compiles."""
    global _DARWIN_SDK_FLAGS_CACHE
    if _DARWIN_SDK_FLAGS_CACHE is not None:
        return list(_DARWIN_SDK_FLAGS_CACHE)
    if sys.platform != "darwin":
        _DARWIN_SDK_FLAGS_CACHE = []
        return []
    sdk = os.environ.get("SDKROOT", "").strip()
    if not sdk or not os.path.isdir(sdk):
        try:
            r = subprocess.run(["xcrun", "--show-sdk-path"], capture_output=True, text=True, timeout=5)
            if r.returncode == 0 and os.path.isdir(r.stdout.strip()):
                sdk = r.stdout.strip()
        except Exception:
            sdk = ""
    flags: List[str] = []
    if sdk:
        flags.extend(["-isysroot", sdk])
        usr_inc = os.path.join(sdk, "usr", "include")
        if os.path.isdir(usr_inc):
            flags.extend(["-idirafter", usr_inc])
    _DARWIN_SDK_FLAGS_CACHE = flags
    return list(_DARWIN_SDK_FLAGS_CACHE)


_AUTO_TORCH_INC_CACHE: Optional[List[str]] = None


def _auto_torch_include_dirs() -> List[str]:
    """Locate PyTorch C++ include dirs without importing heavy `torch`."""
    global _AUTO_TORCH_INC_CACHE
    if _AUTO_TORCH_INC_CACHE is not None:
        return list(_AUTO_TORCH_INC_CACHE)
    import importlib.util
    found: List[str] = []
    try:
        spec = importlib.util.find_spec("torch")
        locs = list(spec.submodule_search_locations or []) if spec else []
        for root in locs:
            for rel in ("include", os.path.join("include", "torch", "csrc", "api", "include")):
                p = os.path.join(root, rel)
                if os.path.isdir(p) and p not in found:
                    found.append(p)
    except Exception:
        pass
    _AUTO_TORCH_INC_CACHE = found
    return list(found)


def _format_compile_error(err: str, target_kind: str) -> str:
    """Turn opaque Apple-Clang / missing-header diagnostics into concise actionable guidance."""
    if target_kind == "hip" and (
        "-amdgpu-internalize-symbols" in err
        or re.search(
            r"(?:No available targets are compatible with triple|unknown target triple)\s+['\"]amdgcn",
            err,
        )
    ):
        return (
            "clang++ does not include the AMDGPU backend (Apple Clang omits GPU targets); "
            "install Homebrew LLVM (`brew install llvm`) or ROCm `hipcc` to compile .hip files."
        )
    if target_kind == "cuda" and re.search(
        r"(?:No available targets are compatible with triple|unknown target triple)\s+['\"]nvptx",
        err,
    ):
        return (
            "clang++ does not include the NVPTX backend (Apple Clang omits GPU targets); "
            "install Homebrew LLVM (`brew install llvm`) or NVIDIA `nvcc` to compile .cu files."
        )
    m = re.search(r"fatal error:\s*'([^']+)'\s*file not found", err)
    if m:
        hdr = m.group(1)
        return (
            f"{err}\n"
            f"Hint: external header '{hdr}' not found; pass -I <dir>, "
            "--compile-commands compile_commands.json, or audit the compiled .so/.cubin/.ptx directly."
        )
    return err


def _is_parametric_always_conflict(ps: Dict[str, Any]) -> bool:
    return (
        ps.get("verdict") == "ALWAYS_CONFLICT"
        and bool(ps.get("periodicity_proved", True))
        and ps.get("kind") != "atomic"
    )


def compile_cu_to_ptx(
    cu_path: str,
    out_ptx: str,
    arch: str = "sm_90a",
    compiler: str = "auto",
    std: str = "c++20",
    includes: Optional[List[str]] = None,
    defines: Optional[List[str]] = None,
    extra_flags: Optional[List[str]] = None,
) -> Tuple[bool, str, str]:
    all_incs = list(includes or []) + [d for d in _auto_torch_include_dirs() if d not in (includes or [])]
    inc_flags = [f"-I{d}" for d in all_incs]
    def_flags = [f"-D{d}" for d in (defines or [])]
    x_flags = list(extra_flags or [])
    eff_arch = "sm_90a" if arch == "auto" else arch
    if compiler == "hipcc":
        return False, eff_arch, "compiler 'hipcc' cannot compile CUDA .cu files; use nvcc, clang, or auto"

    nvcc_bin = _find_tool("TILECERT_REAL_NVCC", _nvcc_candidates())
    clang_bin = _find_tool("TILECERT_CLANG", _clang_candidates())

    nvcc_err = ""
    if compiler == "nvcc" or (compiler == "auto" and nvcc_bin):
        if not nvcc_bin:
            return False, eff_arch, "nvcc not found"
        cmd = [nvcc_bin, "-ptx", "-O2", "-lineinfo", f"-std={std}", f"-arch={eff_arch}"] + inc_flags + def_flags + x_flags + [cu_path, "-o", out_ptx]
        res = subprocess.run(cmd, text=True, capture_output=True)
        if res.returncode == 0 and os.path.isfile(out_ptx):
            return True, eff_arch, ""
        nvcc_err = (res.stderr or res.stdout).strip()
        if compiler == "nvcc" or not clang_bin:
            return False, eff_arch, nvcc_err

    if not clang_bin:
        return False, eff_arch, "neither nvcc nor clang++ found to compile .cu to PTX"

    clang_arch = eff_arch if eff_arch.startswith("sm_") else "sm_90"
    shim_dir = tempfile.mkdtemp(prefix="tilecert_cuda_shim_")
    shim_path = os.path.join(shim_dir, "__tc_cuda_shim.h")
    Path(shim_path).write_text(_device_arch_compat_preamble("__CUDA_ARCH__") + _MINIMAL_CUDA_SHIM)
    for hdr in _CUDA_STUB_HEADERS:
        Path(os.path.join(shim_dir, hdr)).write_text("#pragma once\n")
    arch_cands = [clang_arch] + ([clang_arch[:-1]] if clang_arch.endswith("a") else [])
    if clang_arch not in ("sm_80", "sm_75", "sm_70"):
        arch_cands.append("sm_80")
    clang_x_flags = [f for f in x_flags if not f.startswith("--expt-")]
    sdk_flags = [] if "-isysroot" in clang_x_flags else _darwin_sdk_flags()
    last_err = ""
    try:
        for ca in arch_cands:
            base_cmd = [
                clang_bin, "-x", "cuda", "--cuda-device-only", "-S", "-O2",
                "-gline-tables-only", f"-std={std}", f"--cuda-gpu-arch={ca}",
            ] + sdk_flags + inc_flags + def_flags + clang_x_flags
            unsupported_arch = False
            for extra in ([], ["-nocudalib", "-nocudainc", "-I", shim_dir, "-include", shim_path]):
                res = subprocess.run(base_cmd + extra + [cu_path, "-o", out_ptx], text=True, capture_output=True)
                if res.returncode == 0 and os.path.isfile(out_ptx):
                    return True, eff_arch, ""
                last_err = (res.stderr or res.stdout).strip()
                if ("unsupported" in last_err and "gpu architecture" in last_err) or "invalid target ID" in last_err:
                    unsupported_arch = True
                    break
            if not unsupported_arch:
                break
    finally:
        shutil.rmtree(shim_dir, ignore_errors=True)
    if nvcc_err:
        return False, eff_arch, _format_compile_error(f"nvcc failed:\n{nvcc_err}\nclang++ fallback failed:\n{last_err}", "cuda")
    return False, eff_arch, _format_compile_error(last_err, "cuda")


def compile_ptx_to_sass(
    ptx_path: str,
    out_sass: str,
    arch: str = "auto",
) -> Tuple[bool, str, str]:
    """Assemble `.ptx` to `.cubin` with `ptxas` (CPU-only) and disassemble to SASS."""
    eff_arch = _detect_ptx_arch(Path(ptx_path).read_text(errors="replace")) if arch == "auto" else arch
    ptxas_bin = _find_tool("TILECERT_PTXAS", _ptxas_candidates())
    if not ptxas_bin:
        return False, eff_arch, "ptxas not found to assemble .ptx to SASS"
    with tempfile.NamedTemporaryFile(suffix=".cubin", delete=False) as tf:
        tmp_cubin = tf.name
    try:
        arch_cands = [eff_arch] + ([eff_arch[:-1]] if eff_arch.endswith("a") else [])
        last_err = ""
        compiled = False
        for ca in arch_cands:
            for extra in (["-lineinfo"], []):
                r = subprocess.run(
                    [ptxas_bin, "-O2", f"-arch={ca}"] + extra + [ptx_path, "-o", tmp_cubin],
                    text=True, capture_output=True,
                )
                if r.returncode == 0 and os.path.isfile(tmp_cubin) and os.path.getsize(tmp_cubin) > 0:
                    eff_arch = ca
                    compiled = True
                    break
                last_err = (r.stderr or r.stdout).strip()
            if compiled:
                break
        if not compiled:
            return False, eff_arch, f"ptxas failed:\n{last_err}"
        ok, derr = _disassemble_binary_to_sass(tmp_cubin, out_sass)
        if not ok:
            return False, eff_arch, derr
        return True, eff_arch, ""
    finally:
        if os.path.exists(tmp_cubin):
            os.unlink(tmp_cubin)


def compile_cu_to_sass(
    cu_path: str,
    out_sass: str,
    arch: str = "sm_90a",
    compiler: str = "auto",
    std: str = "c++20",
    includes: Optional[List[str]] = None,
    defines: Optional[List[str]] = None,
    extra_flags: Optional[List[str]] = None,
) -> Tuple[bool, str, str]:
    """Compile `.cu` to `.cubin` with `-lineinfo` (CPU-only) and disassemble to SASS.
    Uses `nvcc -cubin` when available, or falls back to `clang++ -> PTX -> ptxas -> SASS`."""
    all_incs = list(includes or []) + [d for d in _auto_torch_include_dirs() if d not in (includes or [])]
    inc_flags = [f"-I{d}" for d in all_incs]
    def_flags = [f"-D{d}" for d in (defines or [])]
    x_flags = list(extra_flags or [])
    eff_arch = "sm_90a" if arch == "auto" else arch
    if compiler == "hipcc":
        return False, eff_arch, "compiler 'hipcc' cannot compile CUDA .cu files; use nvcc, clang, or auto"

    nvcc_bin = _find_tool("TILECERT_REAL_NVCC", _nvcc_candidates())
    nvcc_err = ""
    if compiler == "nvcc" or (compiler == "auto" and nvcc_bin):
        if not nvcc_bin:
            return False, eff_arch, "nvcc not found"
        with tempfile.NamedTemporaryFile(suffix=".cubin", delete=False) as tf:
            tmp_cubin = tf.name
        try:
            cmd = [nvcc_bin, "-cubin", "-O2", "-lineinfo", f"-std={std}", f"-arch={eff_arch}"] + inc_flags + def_flags + x_flags + [cu_path, "-o", tmp_cubin]
            res = subprocess.run(cmd, text=True, capture_output=True)
            if res.returncode == 0 and os.path.isfile(tmp_cubin):
                ok, derr = _disassemble_binary_to_sass(tmp_cubin, out_sass)
                if ok:
                    return True, eff_arch, ""
                return False, eff_arch, derr
            nvcc_err = (res.stderr or res.stdout).strip()
            if compiler == "nvcc":
                return False, eff_arch, nvcc_err
        finally:
            if os.path.exists(tmp_cubin):
                os.unlink(tmp_cubin)

    with tempfile.NamedTemporaryFile(suffix=".ptx", delete=False) as tf:
        tmp_ptx = tf.name
    try:
        ok, ea, err = compile_cu_to_ptx(
            cu_path, tmp_ptx, eff_arch, compiler, std, includes, defines, extra_flags,
        )
        if not ok:
            return False, ea, (f"nvcc failed:\n{nvcc_err}\n{err}" if nvcc_err else err)
        return compile_ptx_to_sass(tmp_ptx, out_sass, ea)
    finally:
        if os.path.exists(tmp_ptx):
            os.unlink(tmp_ptx)


def compile_hip_to_asm(
    hip_path: str,
    out_s: str,
    arch: str = "gfx942",
    compiler: str = "auto",
    std: str = "c++20",
    includes: Optional[List[str]] = None,
    defines: Optional[List[str]] = None,
    extra_flags: Optional[List[str]] = None,
) -> Tuple[bool, str, str]:
    all_incs = list(includes or []) + [d for d in _auto_torch_include_dirs() if d not in (includes or [])]
    inc_flags = [f"-I{d}" for d in all_incs]
    def_flags = [f"-D{d}" for d in (defines or [])]
    x_flags = list(extra_flags or [])
    eff_arch = "gfx942" if arch == "auto" else _normalize_rocm_arch(arch)
    if compiler == "nvcc":
        return False, eff_arch, "compiler 'nvcc' cannot compile HIP .hip files; use hipcc, clang, or auto"

    hipcc_bin = _find_tool("TILECERT_REAL_HIPCC", _hipcc_candidates())
    clang_bin = _find_tool("TILECERT_CLANG", _clang_candidates())

    hipcc_err = ""
    if compiler == "hipcc" or (compiler == "auto" and hipcc_bin):
        if not hipcc_bin:
            return False, eff_arch, "hipcc not found"
        cmd = [
            hipcc_bin, "-x", "hip", "--cuda-device-only", "-S", "-O2",
            "-gline-tables-only", f"-std={std}", f"--offload-arch={eff_arch}",
        ] + inc_flags + def_flags + x_flags + [hip_path, "-o", out_s]
        res = subprocess.run(cmd, text=True, capture_output=True)
        if res.returncode == 0 and os.path.isfile(out_s):
            return True, eff_arch, ""
        hipcc_err = (res.stderr or res.stdout).strip()
        if compiler == "hipcc" or not clang_bin:
            return False, eff_arch, hipcc_err

    if not clang_bin:
        return False, eff_arch, "neither hipcc nor clang++ found to compile .hip to AMDGPU assembly"

    shim_dir = tempfile.mkdtemp(prefix="tilecert_hip_shim_")
    shim_path = os.path.join(shim_dir, "__tc_hip_shim.h")
    Path(shim_path).write_text(_device_arch_compat_preamble("__HIP_DEVICE_COMPILE__") + _MINIMAL_HIP_SHIM)
    for hdr in _HIP_STUB_HEADERS:
        hdr_path = Path(os.path.join(shim_dir, hdr))
        hdr_path.parent.mkdir(parents=True, exist_ok=True)
        hdr_path.write_text("#pragma once\n")
    sdk_flags = [] if "-isysroot" in x_flags else _darwin_sdk_flags()
    hip_arch_cands = [eff_arch] + (["gfx90a"] if eff_arch not in ("gfx90a", "gfx908") else [])
    last_err = ""
    try:
        for ha in hip_arch_cands:
            base_cmd = [
                clang_bin, "-x", "hip", "--cuda-device-only", "-S", "-O2",
                "-gline-tables-only", f"-std={std}", f"--offload-arch={ha}",
            ] + sdk_flags + inc_flags + def_flags + x_flags
            unsupported_arch = False
            for extra in ([], ["-nogpulib", "-nogpuinc"], ["-nogpulib", "-nogpuinc", "-I", shim_dir, "-include", shim_path]):
                res = subprocess.run(base_cmd + extra + [hip_path, "-o", out_s], text=True, capture_output=True)
                if res.returncode == 0 and os.path.isfile(out_s):
                    return True, eff_arch, ""
                last_err = (res.stderr or res.stdout).strip()
                if ("unsupported" in last_err and "gpu architecture" in last_err) or "invalid target ID" in last_err:
                    unsupported_arch = True
                    break
            if not unsupported_arch:
                break
    finally:
        shutil.rmtree(shim_dir, ignore_errors=True)
    if hipcc_err:
        return False, eff_arch, _format_compile_error(f"hipcc failed:\n{hipcc_err}\nclang++ fallback failed:\n{last_err}", "hip")
    return False, eff_arch, _format_compile_error(last_err, "hip")


def _load_compile_commands_flags(
    cc_path: Optional[str], target_file: str
) -> Tuple[List[str], List[str], Optional[str]]:
    """Extract (-I includes, -D defines, std) for `target_file` from a CMake compile_commands.json."""
    if not cc_path or not os.path.isfile(cc_path):
        return [], [], None
    import shlex
    try:
        entries = json.loads(Path(cc_path).read_text(encoding="utf-8"))
    except Exception:
        return [], [], None
    if not isinstance(entries, list):
        return [], [], None
    target_abs = os.path.realpath(target_file)
    target_base = os.path.basename(target_file)
    matched: Optional[Dict[str, Any]] = None
    for ent in entries:
        if not isinstance(ent, dict):
            continue
        ef = str(ent.get("file", ""))
        edir = str(ent.get("directory", ""))
        cand = os.path.realpath(ef if os.path.isabs(ef) else os.path.join(edir, ef))
        if cand == target_abs:
            matched = ent
            break
    if matched is None:
        for ent in entries:
            if isinstance(ent, dict) and os.path.basename(str(ent.get("file", ""))) == target_base:
                matched = ent
                break
    if matched is None:
        return [], [], None
    edir = str(matched.get("directory", ""))
    toks = matched.get("arguments")
    if not isinstance(toks, list):
        try:
            toks = shlex.split(str(matched.get("command", "")))
        except ValueError:
            return [], [], None
    incs: List[str] = []
    defs: List[str] = []
    std_out: Optional[str] = None
    i = 0
    while i < len(toks):
        t = str(toks[i])
        if t in ("-I", "-isystem") and i + 1 < len(toks):
            inc = str(toks[i + 1])
            incs.append(inc if os.path.isabs(inc) or not edir else os.path.normpath(os.path.join(edir, inc)))
            i += 2
            continue
        if t.startswith("-I") and len(t) > 2:
            inc = t[2:]
            incs.append(inc if os.path.isabs(inc) or not edir else os.path.normpath(os.path.join(edir, inc)))
        elif t == "-D" and i + 1 < len(toks):
            defs.append(str(toks[i + 1]))
            i += 2
            continue
        elif t.startswith("-D") and len(t) > 2:
            defs.append(t[2:])
        elif t.startswith("-std="):
            std_out = t.split("=", 1)[1]
        i += 1
    return incs, defs, std_out


def _run_lean_audit(
    lean_cli: str,
    subcmd: str,
    artifact_path: str,
    arch: Optional[str],
    suggest_fix: bool,
    hot_only: bool,
    strict: bool,
    assumes: List[str],
    cert_path: Optional[str],
    want_sarif: bool,
    first_party_only: bool = False,
    check_global: bool = False,
) -> Tuple[int, Optional[Dict[str, Any]], Optional[Dict[str, Any]], str]:
    def build_flags(with_cert: bool) -> List[str]:
        fl: List[str] = [artifact_path]
        if arch and arch != "auto":
            fl += ["--arch", arch]
        if suggest_fix:
            fl.append("--suggest-fix")
        if hot_only and subcmd in ("audit-ptx", "audit-amdgpu", "audit-sass"):
            fl.append("--hot-only")
        if first_party_only and subcmd in ("audit-ptx", "audit-amdgpu", "audit-sass"):
            fl.append("--first-party-only")
        if check_global and subcmd in ("audit-ptx", "audit-amdgpu", "audit-sass"):
            fl.append("--check-global")
        if strict and subcmd in ("audit-ptx", "audit-amdgpu", "audit-sass"):
            fl.append("--strict")
        if subcmd in ("audit-ptx", "audit-amdgpu"):
            for a in assumes:
                fl += ["--assume", a]
        if with_cert and cert_path:
            fl += ["--emit-cert", cert_path]
        return fl

    r_json = subprocess.run([lean_cli, subcmd] + build_flags(True) + ["--json"], text=True, capture_output=True)
    j_obj: Optional[Dict[str, Any]] = None
    if r_json.stdout.strip().startswith("{"):
        try:
            j_obj = json.loads(r_json.stdout)
        except json.JSONDecodeError:
            j_obj = None

    s_obj: Optional[Dict[str, Any]] = None
    if want_sarif and j_obj is not None:
        r_sarif = subprocess.run([lean_cli, subcmd] + build_flags(False) + ["--format", "sarif"], text=True, capture_output=True)
        if r_sarif.stdout.strip().startswith("{"):
            try:
                s_obj = json.loads(r_sarif.stdout)
            except json.JSONDecodeError:
                s_obj = None
    return r_json.returncode, j_obj, s_obj, r_json.stderr.strip()


_TRITON_REDUCE_TOKENS = ("tl.sum(", "tl.max(", "tl.min(", "tl.reduce(", "tl.cumsum(", "tl.associative_scan(")
_TRITON_LAYOUT_TOKENS = ("tl.trans(", "tl.dot(", "tl.reshape(", "tl.view(", "tl.permute(")
_TRITON_KERNEL_PREFIXES = (
    "triton_poi_",
    "triton_red_",
    "triton_per_",
    "triton_tem_",
    "triton_unk_",
    "_triton_",
    "__triton_",
)
_CDNA4_NARROW_LDS_RE = re.compile(
    r"^ds_(?:read|write)(?:2(?:st64)?)?_(?:b32|u16|i16|b16|u8|i8|b8)(?:_d16(?:_hi)?)?$"
)
_TRITON_DWARF_PY_RE = re.compile(r'\.file\s+\d+[^\n"]*?"[^"\n]+\.py"')
_TRITON_META_RE = re.compile(r"(?:triton_(?:poi|red|per|tem|unk)_|triton/language/|triton_version)", re.I)


def _read_py_source_cached(path: str, cache: Dict[str, Optional[List[str]]]) -> Optional[List[str]]:
    if path in cache:
        return cache[path]
    try:
        if os.path.isfile(path):
            lines = Path(path).read_text(encoding="utf-8", errors="replace").splitlines()
            cache[path] = lines
            return lines
    except OSError:
        pass
    cache[path] = None
    return None


def _detect_triton_artifact_provenance(
    source_path: str,
    artifact_path: str,
    prog: str = "tilecert audit",
) -> Optional[str]:
    """Detect whether an audited compiled artifact (.cubin/.hsaco/.ptx/.s/.amdgcn) originated
    from Triton / TorchInductor lowering, even when DWARF line info is stripped.
    """
    low_src = source_path.lower()
    if low_src.endswith((".cu", ".cuh", ".hip", ".cpp", ".cc", ".cxx", ".h", ".hpp")):
        return None
    if prog == "tilecert triton":
        return "triton-binary-lowering"
    try:
        sp = Path(source_path)
        parent = sp.parent
        stem = sp.stem
        # Sibling Triton cache/dump artifacts (.ttgir/.ttir or Triton metadata JSON)
        if any((parent / f"{stem}{ext}").is_file() for ext in (".ttgir", ".ttir")):
            return "triton-binary-lowering"
        meta_json = parent / f"{stem}.json"
        if meta_json.is_file():
            try:
                meta = json.loads(meta_json.read_text(encoding="utf-8", errors="replace")[:8192])
                if isinstance(meta, dict) and (
                    "triton_version" in meta
                    or ("num_warps" in meta and "num_stages" in meta and "hash" in meta)
                ):
                    return "triton-binary-lowering"
            except (OSError, json.JSONDecodeError):
                pass
    except OSError:
        pass
    try:
        if artifact_path and os.path.isfile(artifact_path):
            head = Path(artifact_path).read_text(encoding="utf-8", errors="replace")[:65536]
            if _TRITON_DWARF_PY_RE.search(head) or _TRITON_META_RE.search(head):
                return "triton-binary-lowering"
    except OSError:
        pass
    return None


def _is_cdna4_narrow_2way_conflict(arch: str, site: Dict[str, Any]) -> bool:
    """True when a site matches the CDNA4 (gfx950) 64-vs-32-bank <=32-bit LDS lowering bug."""
    arch_l = (arch or "").lower()
    if arch_l not in ("cdna4", "gfx950"):
        return False
    op = str(site.get("opcode") or "").lower()
    mw = site.get("max_way")
    return mw == 2 and bool(_CDNA4_NARROW_LDS_RE.match(op))


def _classify_site_ownership(
    subcmd: str,
    site: Dict[str, Any],
    py_cache: Dict[str, Optional[List[str]]],
    *,
    kernel_name: str = "",
    arch: str = "",
    artifact_provenance: Optional[str] = None,
) -> Tuple[str, Optional[str]]:
    """Classify a bank-conflict site as `user-layout` vs `compiler-lowered`.

    CUDA/HIP/C++ shared-memory layouts are owned by the kernel author (`user-layout`).
    Conflicts attributed to `.ttgir` shared allocs, `.py` DWARF debug info, TorchInductor
    kernel prefixes, or Triton binary/cache artifacts come from compiler-synthesized
    shared/LDS layouts where the user cannot directly pad or swizzle the scratch buffer
    (`compiler-lowered`). On CDNA4 (`gfx950`), 2-way `<=32-bit` Triton LDS conflicts are
    further tagged `cdna4-32bank` to flag Triton's 64-vs-32 effective bank lowering mismatch.
    """
    if subcmd == "audit-ttgir":
        return ("compiler-lowered", "triton-ttgir-alloc")

    own: str = "user-layout"
    reason: Optional[str] = None

    sf = site.get("source_file")
    k_low = (kernel_name or "").lower()
    if isinstance(sf, str) and sf.lower().endswith(".py"):
        own = "compiler-lowered"
        reason = "triton-dsl-lowering"
        lines = _read_py_source_cached(sf, py_cache)
        sl = site.get("source_line")
        if lines is not None:
            if isinstance(sl, int) and 1 <= sl <= len(lines):
                src_line = lines[sl - 1]
                if any(tok in src_line for tok in _TRITON_REDUCE_TOKENS):
                    reason = "triton-reduce-lowering"
                elif any(tok in src_line for tok in _TRITON_LAYOUT_TOKENS):
                    reason = "triton-layout-lowering"
            if any("@triton.autotune" in ln or "triton.autotune(" in ln for ln in lines):
                reason = f"{reason}+autotuned"
    elif any(k_low.startswith(pfx) for pfx in _TRITON_KERNEL_PREFIXES):
        own = "compiler-lowered"
        reason = "torchinductor-triton-lowering"
    elif artifact_provenance:
        own = "compiler-lowered"
        reason = artifact_provenance

    if own == "compiler-lowered" and _is_cdna4_narrow_2way_conflict(arch, site):
        reason = "triton-cdna4-32bank-lowering" if reason in (None, "triton-binary-lowering") else f"{reason}+cdna4-32bank"

    return (own, reason)


def _annotate_ownership(
    subcmd: str,
    json_obj: Dict[str, Any],
    *,
    artifact_provenance: Optional[str] = None,
    sarif_obj: Optional[Dict[str, Any]] = None,
) -> None:
    """Stamp `ownership` (`user-layout` | `compiler-lowered`) onto conflicting sites and counts."""
    py_cache: Dict[str, Optional[List[str]]] = {}
    if subcmd == "audit-ttgir":
        sites = json_obj.get("shared_allocs") or json_obj.get("sites") or []
        u_cnt = c_cnt = 0
        for s in sites:
            if isinstance(s, dict) and not s.get("bank_conflict_free", s.get("bcf", True)):
                own, reason = _classify_site_ownership(subcmd, s, py_cache)
                s["ownership"] = own
                if reason:
                    s["ownership_reason"] = reason
                if own == "compiler-lowered":
                    c_cnt += 1
                else:
                    u_cnt += 1
        json_obj["user_layout_conflicts"] = u_cnt
        json_obj["compiler_lowered_conflicts"] = c_cnt
        return

    site_own_by_kpc: Dict[Tuple[str, int], Tuple[str, Optional[str]]] = {}
    for k in json_obj.get("kernels") or []:
        if not isinstance(k, dict):
            continue
        kname = str(k.get("name") or "")
        karch = str(k.get("arch") or "")
        sites = (
            k.get("smem_site_reports") or k.get("sites") or []
            if subcmd in ("audit-ptx", "audit-sass")
            else k.get("lds_site_reports") or []
        )
        u_cnt = c_cnt = 0
        for s in sites:
            if isinstance(s, dict) and not s.get("bank_conflict_free", True) and s.get("impact_tier") != "likely-ptxas-fused":
                own, reason = _classify_site_ownership(
                    subcmd,
                    s,
                    py_cache,
                    kernel_name=kname,
                    arch=karch,
                    artifact_provenance=artifact_provenance,
                )
                s["ownership"] = own
                if reason:
                    s["ownership_reason"] = reason
                pc = s.get("pc")
                if isinstance(pc, int):
                    site_own_by_kpc[(kname, pc)] = (own, reason)
                if own == "compiler-lowered":
                    c_cnt += 1
                else:
                    u_cnt += 1
        k["user_layout_conflicts"] = u_cnt
        k["compiler_lowered_conflicts"] = c_cnt

    if isinstance(sarif_obj, dict) and site_own_by_kpc:
        for run in sarif_obj.get("runs") or []:
            if not isinstance(run, dict):
                continue
            for res in run.get("results") or []:
                if not isinstance(res, dict):
                    continue
                props = res.setdefault("properties", {})
                kname = str(props.get("kernel") or "")
                pc = props.get("pc")
                if isinstance(pc, int) and (kname, pc) in site_own_by_kpc:
                    own, reason = site_own_by_kpc[(kname, pc)]
                    props["ownership"] = own
                    if reason:
                        props["ownership_reason"] = reason


def _print_lean_summary(
    source: str,
    subcmd: str,
    json_obj: Dict[str, Any],
    stream: Any = None,
    check_global: bool = False,
    user_only: bool = False,
) -> Tuple[int, int, int]:
    if stream is None:
        stream = sys.stdout
    n_err = 0
    n_conf = 0
    fixes = json_obj.get("suggested_fixes") or []
    fix_by_kpc: Dict[Tuple[str, int], str] = {
        (f.get("kernel", ""), int(f.get("pc", -1))): str(f.get("fix", ""))
        for f in fixes
    }
    if subcmd == "audit-ttgir":
        sites = json_obj.get("shared_allocs") or json_obj.get("sites") or []
        errs = json_obj.get("errors") or []
        n_err += len(errs)
        u_conf = c_conf = 0
        for s in sites:
            if not s.get("bank_conflict_free", s.get("bcf", True)):
                if s.get("ownership") == "compiler-lowered":
                    c_conf += 1
                else:
                    u_conf += 1
        n_conf += u_conf if user_only else (u_conf + c_conf)
        tag = "FAIL" if n_err > 0 else ("WARN" if n_conf > 0 else "PASS")
        arch = json_obj.get("arch", "ttgir")
        own_sfx = f" (user={u_conf}, compiler_lowered={c_conf})" if c_conf > 0 else ""
        print(f"[{tag}] {source} (ttgir/{arch}): shared_allocs={len(sites)} conflicts={n_conf}{own_sfx} errors={n_err}", file=stream)
        grouped_ttg: Dict[Tuple[str, str, Optional[str], Optional[str]], Dict[str, Any]] = {}
        n_fix = 0
        for s in sites:
            if not s.get("bank_conflict_free", s.get("bcf", True)):
                if user_only and s.get("ownership") == "compiler-lowered":
                    continue
                kn = str(s.get("kernel", ""))
                ln = int(s.get("line", -1))
                enc = str(s.get("encoding_name", s.get("name", "site")))
                fx = s.get("suggested_fix") or fix_by_kpc.get((kn, ln))
                own_lbl = (
                    f"compiler-lowered: {s['ownership_reason']}"
                    if s.get("ownership") == "compiler-lowered" and s.get("ownership_reason")
                    else ("compiler-lowered" if s.get("ownership") == "compiler-lowered" else None)
                )
                if fx:
                    n_fix += 1
                gkey = (kn, enc, fx, own_lbl)
                entry = grouped_ttg.get(gkey)
                stall = s.get("stall_metric", s.get("max_way", "?"))
                if entry is None:
                    grouped_ttg[gkey] = {"count": 1, "line": ln, "stall": stall, "shape": s.get("shape_per_cta")}
                else:
                    entry["count"] += 1
        for (kn, enc, fx, own_lbl), info in grouped_ttg.items():
            cnt = info["count"]
            cnt_s = f" (x{cnt} allocs)" if cnt > 1 else ""
            loc_s = f" line {info['line']}" if info["line"] >= 0 else ""
            own_s = f" [{own_lbl}]" if own_lbl else ""
            print(
                f"  CONFLICT {kn}{loc_s} {enc}{cnt_s} stall={info['stall']}{own_s}"
                + (f" -> FIX: {fx}" if fx else ""),
                file=stream,
            )
        for e in errs:
            print(f"  ERROR: {e}", file=stream)
        return n_err, n_conf, n_fix

    for k in json_obj.get("kernels") or []:
        kname = k.get("name", "<kernel>")
        arch = k.get("arch", "")
        k_errs = k.get("errors") or []
        unmodeled = 0
        if subcmd in ("audit-ptx", "audit-sass"):
            sites = k.get("smem_site_reports") or k.get("sites") or []
            kc = int(k.get("smem_sites_bank_conflicts", k.get("conflict_sites", 0)))
            tot_s = int(k.get("smem_sites_sliced", len(sites)))
            tot_all = int(k.get("smem_sites_total", tot_s))
        else:
            sites = k.get("lds_site_reports") or []
            kc = int(k.get("lds_sites_bank_conflicts", 0))
            tot_s = int(k.get("lds_sites_sliced", len(sites)))
            tot_all = int(k.get("lds_sites_total", tot_s))
            unmodeled = int(k.get("unmodeled_lds_ops", 0))
        psites = k.get("parametric_sites") or []
        param_always_conf = sum(1 for ps in psites if _is_parametric_always_conflict(ps))
        c_conf = int(k.get("compiler_lowered_conflicts", 0))
        u_conf = int(k.get("user_layout_conflicts", max(0, kc - c_conf)))
        if user_only and c_conf > 0:
            kc = max(0, kc - c_conf)
        kc += param_always_conf
        n_err += len(k_errs)
        n_conf += kc
        if k_errs:
            tag = "FAIL"
        elif kc > 0:
            tag = "WARN"
        elif (tot_all > 0 or unmodeled > 0) and tot_s == 0 and not psites:
            tag = "UNVERIFIED"
        elif tot_s + len(psites) < tot_all:
            tag = "PARTIAL"
        elif psites:
            tag = "PARAM"
        else:
            tag = "PASS"
        param_sfx = f" param={len(psites)}" if psites else ""
        own_sfx = f" (user={u_conf + param_always_conf}, compiler_lowered={c_conf})" if c_conf > 0 else ""
        print(f"[{tag}] {source} :: {kname} ({arch}) sites={tot_s}/{tot_all}{param_sfx} conflicts={kc}{own_sfx} errors={len(k_errs)}", file=stream)
        sass = k.get("sass_smem_ops")
        if isinstance(sass, dict) and sass.get("total", 0) > 0:
            extra_m = ""
            if sass.get("ldsm", 0) or sass.get("stsm", 0):
                extra_m = f" LDSM={sass.get('ldsm', 0)} STSM={sass.get('stsm', 0)}"
            print(
                f"  SASS SMEM: LDS.32={sass.get('lds_32', 0)} LDS.64={sass.get('lds_64', 0)} LDS.128={sass.get('lds_128', 0)} "
                f"STS.32={sass.get('sts_32', 0)} STS.64={sass.get('sts_64', 0)} STS.128={sass.get('sts_128', 0)}{extra_m}",
                file=stream,
            )
        # Group repeated conflict/fix lines by (source_file, source_line, fix, op, ownership)
        grouped: Dict[Tuple[Optional[str], Optional[int], Optional[str], Optional[str], Optional[str]], Dict[str, Any]] = {}
        for s in sites:
            if not s.get("bank_conflict_free", True) and s.get("impact_tier") != "likely-ptxas-fused":
                if user_only and s.get("ownership") == "compiler-lowered":
                    continue
                pc = int(s.get("pc", -1))
                op = str(s.get("opcode", "mem"))
                mw = s.get("max_way", "?")
                sf, sl = s.get("source_file"), s.get("source_line")
                fx = fix_by_kpc.get((kname, pc))
                own_lbl = (
                    f"compiler-lowered: {s['ownership_reason']}"
                    if s.get("ownership") == "compiler-lowered" and s.get("ownership_reason")
                    else ("compiler-lowered" if s.get("ownership") == "compiler-lowered" else None)
                )
                gkey = (sf, sl, fx, None if fx else op, own_lbl)
                entry = grouped.get(gkey)
                if entry is None:
                    grouped[gkey] = {"count": 1, "first_pc": pc, "first_op": op, "max_way": mw}
                else:
                    entry["count"] += 1
                    if isinstance(mw, int) and isinstance(entry["max_way"], int):
                        entry["max_way"] = max(entry["max_way"], mw)
        for (sf, sl, fx, _, own_lbl), info in grouped.items():
            loc = f" ({os.path.basename(sf)}:{sl})" if sf and sl else (f" (line {sl})" if sl else "")
            own_s = f" [{own_lbl}]" if own_lbl else ""
            cnt = info["count"]
            if cnt == 1:
                print(
                    f"  CONFLICT [PROVED] pc={info['first_pc']} {info['first_op']}{loc} maxWay={info['max_way']}{own_s}"
                    + (f" -> FIX: {fx}" if fx else ""),
                    file=stream,
                )
            else:
                print(
                    f"  CONFLICT [PROVED]{loc} (x{cnt} sites, e.g. pc={info['first_pc']} {info['first_op']}, maxWay={info['max_way']}){own_s}"
                    + (f" -> FIX: {fx}" if fx else ""),
                    file=stream,
                )
        for ps in k.get("parametric_sites") or []:
            p_lbl = ps.get("param_name", "param")
            if ps.get("param2_name"):
                p_lbl = f"{p_lbl},{ps['param2_name']}"
            wit = ps.get("worst_witness")
            wit_s = f" (worst={ps.get('worst_way', 1)}-way @ {ps.get('param_name', 'p')}={wit})" if wit is not None else ""
            pm = ps.get("proof_method")
            pm_s = f" [proof={pm}]" if pm else ""
            print(
                f"  PARAM pc={ps.get('pc')} {ps.get('opcode')} param={p_lbl} "
                f"verdict={ps.get('verdict')}{pm_s} precondition: {ps.get('precondition')}{wit_s}",
                file=stream,
            )
        if check_global:
            for g in k.get("global_site_reports") or k.get("global_sites") or []:
                if not g.get("coalesced", True):
                    if "distinct_sectors_32b" in g or "distinct_sectors" in g:
                        ds = g.get("distinct_sectors_32b", g.get("distinct_sectors"))
                        ids = g.get("ideal_sectors_32b", g.get("ideal_sectors"))
                        print(
                            f"  [GLOBAL] pc={g.get('pc')} {g.get('opcode')}: "
                            f"{ds} 32B sectors (ideal {ids})",
                            file=stream,
                        )
                    else:
                        print(
                            f"  [GLOBAL] pc={g.get('pc')} {g.get('opcode')}: "
                            f"{g.get('distinct_cache_lines_64b')} cache lines (ideal {g.get('ideal_cache_lines_64b')})",
                            file=stream,
                        )
        for w in k.get("warnings") or []:
            if isinstance(w, str) and w.startswith((
                "PATTERN-09", "GLOBAL-DEVEC", "NUMERIC-SLOWPATH",
                "ACCIDENTAL-FP64", "HOT-INT-DIV", "FP16-DEVEC",
            )):
                print(f"  WARN [LINT]: {w}", file=stream)
        for e in k_errs:
            print(f"  ERROR [PROVED]: {e}", file=stream)
    return n_err, n_conf, len(fixes)


GRID_FILENAMES = (".tilecert-grid.json", "tilecert-grid.json")
_SKIP_GRID_DIRS = {
    ".git", ".venv", "venv", "node_modules", ".lake", "__pycache__",
    "build", "dist", "third_party", "target", "cmake-build-debug", "cmake-build-release",
}
_HOST_CONTAINER_EXTS = (".a", ".so", ".o")
_GPU_DEVICE_MARKERS = (
    b".nv_fatbin",
    b"__nv_relfatbin",
    b".nv.info",
    b"__CLANG_OFFLOAD_BUNDLE__",
    b".hip_fatbin",
)


def _has_gpu_device_code(path: str) -> bool:
    """Fast pure-Python check for embedded CUDA/ROCm device code in `.a`/`.so`/`.o` archives."""
    try:
        with open(path, "rb") as fh:
            head = fh.read(64)
            if len(head) >= 20 and head[:4] == b"\x7fELF":
                e_machine = int.from_bytes(head[18:20], "little")
                if e_machine in (0xBE, 0xE0):  # EM_CUDA / EM_AMDGPU
                    return True
            if head.startswith(b"CCOB") or any(m in head for m in _GPU_DEVICE_MARKERS):
                return True
            tail = head[-32:]
            while True:
                chunk = fh.read(1 << 20)
                if not chunk:
                    return False
                buf = tail + chunk
                if any(m in buf for m in _GPU_DEVICE_MARKERS):
                    return True
                tail = chunk[-32:]
    except OSError:
        return False


def _discover_grid_files(raw_targets: List[str]) -> List[str]:
    found: List[str] = []
    seen = set()
    for t in raw_targets:
        matched = glob.glob(t, recursive=True) if any(ch in t for ch in "*?[") else [t]
        for p in matched:
            if os.path.isdir(p):
                for root, dnames, fnames in os.walk(p):
                    dnames[:] = sorted(d for d in dnames if d not in _SKIP_GRID_DIRS)
                    for fn in sorted(fnames):
                        if fn in GRID_FILENAMES:
                            fp = os.path.join(root, fn)
                            rp = os.path.realpath(fp)
                            if rp not in seen:
                                seen.add(rp)
                                found.append(fp)
            elif os.path.isfile(p) and os.path.basename(p) in GRID_FILENAMES:
                rp = os.path.realpath(p)
                if rp not in seen:
                    seen.add(rp)
                    found.append(p)
    return found


def _is_auditable_filename(fn: str, include_bins: bool = True) -> bool:
    low = fn.lower()
    exts = AUDIT_EXTS + (NVIDIA_BIN_EXTS + AMD_BIN_EXTS if include_bins else ())
    return low.endswith(exts) or (include_bins and ".so." in low)


def _expand_targets(raw_targets: List[str], include_bins: bool = True) -> List[str]:
    files: List[str] = []
    seen = set()
    for t in raw_targets:
        matched = glob.glob(t, recursive=True) if any(ch in t for ch in "*?[") else [t]
        for p in matched:
            if os.path.isdir(p):
                for root, dnames, fnames in os.walk(p):
                    dnames[:] = sorted(d for d in dnames if d not in _SKIP_GRID_DIRS)
                    for fn in sorted(fnames):
                        if _is_auditable_filename(fn, include_bins=include_bins):
                            fp = os.path.join(root, fn)
                            low_fn = fn.lower()
                            if (low_fn.endswith(_HOST_CONTAINER_EXTS) or ".so." in low_fn) and not _has_gpu_device_code(fp):
                                continue
                            rp = os.path.realpath(fp)
                            if rp not in seen:
                                seen.add(rp)
                                files.append(fp)
            elif os.path.isfile(p):
                rp = os.path.realpath(p)
                if rp not in seen:
                    seen.add(rp)
                    files.append(p)
    return files


_AMDGPU_EF_MACH_TO_GFX: Dict[int, str] = {
    0x28: "gfx900",
    0x2C: "gfx906",
    0x3C: "gfx908",
    0x3F: "gfx90a",
    0x4C: "gfx940",
    0x4D: "gfx941",
    0x4E: "gfx942",
    0x4F: "gfx950",
    0x36: "gfx1030",
    0x46: "gfx1100",
    0x47: "gfx1101",
    0x48: "gfx1102",
    0x4A: "gfx1103",
    0x44: "gfx1200",
    0x45: "gfx1201",
}

_CLANG_OFFLOAD_MAGIC = b"__CLANG_OFFLOAD_BUNDLE__"
_CCOB_MAGIC = b"CCOB"


def _llvm_objdump_candidates() -> Tuple[str, ...]:
    base = (
        "llvm-objdump",
        "/opt/rocm/llvm/bin/llvm-objdump",
        "llvm-objdump-20",
        "llvm-objdump-19",
        "llvm-objdump-18",
        "llvm-objdump-17",
        "llvm-objdump-16",
    )
    if sys.platform == "darwin":
        return ("/opt/homebrew/opt/llvm/bin/llvm-objdump", "/usr/local/opt/llvm/bin/llvm-objdump") + base
    return base


def _normalize_rocm_arch(arch: str) -> str:
    lo = arch.strip().lower()
    if lo in ("cdna3", "mi300", "mi300x"):
        return "gfx942"
    if lo in ("cdna4", "mi350", "mi350x", "mi355", "mi355x"):
        return "gfx950"
    return lo


def _detect_amdgpu_elf_arch(data: bytes | memoryview) -> Optional[str]:
    """Return canonical `gfx*` arch if `data` is an AMDGPU ELF (`EM_AMDGPU == 224`), else `None`."""
    if len(data) < 52 or bytes(data[:4]) != b"\x7fELF":
        return None
    ei_class = data[4]
    e_machine = struct.unpack_from("<H", data, 18)[0]
    if e_machine != 224:  # EM_AMDGPU
        return None
    e_flags_off = 48 if ei_class == 2 else 36
    if len(data) >= e_flags_off + 4:
        e_flags = struct.unpack_from("<I", data, e_flags_off)[0]
        return _AMDGPU_EF_MACH_TO_GFX.get(e_flags & 0xFF, "gfx942")
    return "gfx942"


def _extract_gfx_from_triple(triple: str) -> Optional[str]:
    m = re.search(r"(gfx[0-9a-z]+)", triple.lower())
    return m.group(1) if m else None


def _parse_clang_offload_bundle(buf: bytes | memoryview) -> List[Tuple[str, bytes]]:
    """Parse an uncompressed `__CLANG_OFFLOAD_BUNDLE__` buffer into `[(gfx_arch, hsaco_bytes), ...]`."""
    n = len(buf)
    if n < 32 or bytes(buf[:24]) != _CLANG_OFFLOAD_MAGIC:
        return []
    num_bundles = struct.unpack_from("<Q", buf, 24)[0]
    if num_bundles == 0 or num_bundles > 1024:
        return []
    cur = 32
    entries: List[Tuple[str, int, int]] = []
    for _ in range(num_bundles):
        if cur + 24 > n:
            return []
        off, sz, tlen = struct.unpack_from("<QQQ", buf, cur)
        cur += 24
        if tlen > 4096 or cur + tlen > n:
            return []
        triple = bytes(buf[cur : cur + tlen]).decode("ascii", errors="ignore")
        cur += tlen
        entries.append((triple, off, sz))
    out: List[Tuple[str, bytes]] = []
    for triple, off, sz in entries:
        if sz < 64 or off + sz > n:
            continue
        if "amdgcn" not in triple.lower() and "hip" not in triple.lower():
            continue
        payload = bytes(buf[off : off + sz])
        elf_arch = _detect_amdgpu_elf_arch(payload)
        if elf_arch is None:
            continue
        gfx = _extract_gfx_from_triple(triple) or elf_arch
        out.append((gfx, payload))
    return out


def _decompress_zstd(payload: bytes, max_output_size: int = 0) -> Optional[bytes]:
    try:
        import zstandard  # type: ignore

        dctx = zstandard.ZstdDecompressor()
        try:
            if max_output_size > 0:
                return dctx.decompress(payload, max_output_size=max_output_size)
            return dctx.decompress(payload)
        except Exception:
            with dctx.stream_reader(io.BytesIO(payload)) as reader:
                return reader.read()
    except ImportError:
        pass
    zstd_bin = shutil.which("zstd")
    if zstd_bin:
        r = subprocess.run([zstd_bin, "-dc"], input=payload, capture_output=True)
        if r.returncode == 0 and r.stdout:
            return r.stdout
    return None


def _decompress_ccob_at(mm: bytes | mmap.mmap, pos: int) -> Tuple[Optional[bytes], int]:
    """Decompress a single LLVM `CCOB` (v1/v2/v3) compressed offload bundle starting at `pos`.
    Returns `(uncompressed_bundle_bytes_or_None, next_scan_offset)`."""
    n = len(mm)
    if pos + 20 > n or mm[pos : pos + 4] != _CCOB_MAGIC:
        return None, pos + 4
    ver, method = struct.unpack_from("<HH", mm, pos + 4)
    if ver not in (1, 2, 3) or method not in (0, 1):
        return None, pos + 4
    if ver == 1:
        hdr_sz = 20
        uncomp_sz = struct.unpack_from("<I", mm, pos + 8)[0]
        total_sz = min(n - pos, max(uncomp_sz + 64, 4096))
    elif ver == 2:
        if pos + 24 > n:
            return None, pos + 4
        hdr_sz = 24
        total_sz, uncomp_sz = struct.unpack_from("<II", mm, pos + 8)
    else:  # ver == 3
        if pos + 32 > n:
            return None, pos + 4
        hdr_sz = 32
        total_sz, uncomp_sz = struct.unpack_from("<QQ", mm, pos + 8)
    if total_sz <= hdr_sz or pos + total_sz > n or uncomp_sz == 0 or uncomp_sz > 512 * 1024 * 1024:
        return None, pos + 4
    comp = bytes(mm[pos + hdr_sz : pos + total_sz])
    raw: Optional[bytes] = None
    if method == 0:
        try:
            raw = zlib.decompress(comp)
        except Exception:
            raw = None
    elif method == 1:
        raw = _decompress_zstd(comp, max_output_size=uncomp_sz)
    if raw and raw.startswith(_CLANG_OFFLOAD_MAGIC):
        return raw, pos + total_sz
    return None, pos + 4


def _is_rocm_binary(fpath: str) -> bool:
    """Fast mmap-backed detection of AMDGPU `.hsaco`/`.co` ELFs or HIP fatbin `.so`/`.o`/`.a` binaries."""
    low = fpath.lower()
    if low.endswith(AMD_BIN_EXTS):
        return True
    try:
        st_size = os.path.getsize(fpath)
        if st_size < 52:
            return False
        with open(fpath, "rb") as f:
            hdr = f.read(64)
            if _detect_amdgpu_elf_arch(hdr) is not None:
                return True
            with mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as mm:
                if mm.find(b".hip_fatbin") != -1 or mm.find(_CLANG_OFFLOAD_MAGIC) != -1:
                    return True
                # Verify a real CCOB header (not accidental ASCII "CCOB")
                pos = 0
                while True:
                    idx = mm.find(_CCOB_MAGIC, pos)
                    if idx == -1 or idx + 24 > st_size:
                        return False
                    ver, method = struct.unpack_from("<HH", mm, idx + 4)
                    if ver in (1, 2, 3) and method in (0, 1):
                        if ver == 2 and idx + 28 <= st_size:
                            tot, uncomp = struct.unpack_from("<II", mm, idx + 8)
                            if 24 < tot <= st_size - idx and 0 < uncomp <= 512 * 1024 * 1024:
                                return True
                        elif ver == 3 and idx + 36 <= st_size:
                            tot, uncomp = struct.unpack_from("<QQ", mm, idx + 8)
                            if 32 < tot <= st_size - idx and 0 < uncomp <= 512 * 1024 * 1024:
                                return True
                        elif ver == 1:
                            return True
                    pos = idx + 4
    except OSError:
        return False


def _select_rocm_code_objects(
    objs: List[Tuple[str, bytes]], arch: str
) -> List[Tuple[str, bytes]]:
    """Filter extracted `(gfx_arch, hsaco_bytes)` pairs by requested `arch` (or CDNA3/CDNA4 priority for `auto`)."""
    if not objs:
        return []
    if arch != "auto":
        want = _normalize_rocm_arch(arch)
        matched = [(g, b) for g, b in objs if g == want]
        return matched if matched else [(want, b) for _, b in objs]
    # Auto-arch priority: prefer CDNA3 (`gfx942`) / CDNA4 (`gfx950`), then CDNA2 (`gfx90a`), then any `gfx9*`
    for pref in ("gfx942", "gfx950", "gfx90a", "gfx908"):
        matched = [(g, b) for g, b in objs if g == pref]
        if matched:
            return matched
    gfx9 = [(g, b) for g, b in objs if g.startswith("gfx9")]
    return gfx9 if gfx9 else objs


def _extract_hip_code_objects(
    fpath: str, tmpdir: str, idx: int, arch: str = "auto"
) -> Tuple[List[Tuple[str, str]], Optional[str]]:
    """Extract AMDGPU `.hsaco` ELF code objects from a `.hsaco`, `.co`, `.so`, `.o`, or `.a` binary.
    Handles direct `EM_AMDGPU` ELFs, uncompressed `__CLANG_OFFLOAD_BUNDLE__`, and `CCOB` (zlib/zstd) bundles.
    Returns `([(hsaco_path, eff_gfx_arch), ...], error_msg)`."""
    try:
        st_size = os.path.getsize(fpath)
    except OSError as e:
        return [], f"cannot read {fpath}: {e}"
    is_direct_ext = fpath.lower().endswith(AMD_BIN_EXTS)
    if st_size < 52:
        if is_direct_ext:
            eff = "gfx942" if arch == "auto" else _normalize_rocm_arch(arch)
            return [(fpath, eff)], None
        return [], f"{fpath} is too small to contain an AMDGPU code object"

    with open(fpath, "rb") as f:
        hdr = f.read(64)
        direct_arch = _detect_amdgpu_elf_arch(hdr)
        if direct_arch is not None:
            eff = direct_arch if arch == "auto" else _normalize_rocm_arch(arch)
            return [(fpath, eff)], None
        if is_direct_ext:
            eff = "gfx942" if arch == "auto" else _normalize_rocm_arch(arch)
            return [(fpath, eff)], None

        found: List[Tuple[str, bytes]] = []
        seen_hashes: set[bytes] = set()
        ccob_seen = 0
        ccob_ok = 0

        with mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as mm:
            # 1. Scan uncompressed `__CLANG_OFFLOAD_BUNDLE__` entries
            pos = 0
            while True:
                p0 = mm.find(_CLANG_OFFLOAD_MAGIC, pos)
                if p0 == -1:
                    break
                # Bound slice to next bundle or end of file (capped at 256 MiB for safety)
                next_p = mm.find(_CLANG_OFFLOAD_MAGIC, p0 + 24)
                end = min(st_size, next_p if next_p != -1 else st_size, p0 + 256 * 1024 * 1024)
                for g, payload in _parse_clang_offload_bundle(memoryview(mm)[p0:end]):
                    h = hashlib.sha256(payload).digest()
                    if h not in seen_hashes:
                        seen_hashes.add(h)
                        found.append((g, payload))
                pos = p0 + 24

            # 2. Scan compressed `CCOB` (v1/v2/v3, zlib/zstd) offload bundles
            pos = 0
            while True:
                p0 = mm.find(_CCOB_MAGIC, pos)
                if p0 == -1:
                    break
                raw_bundle, next_pos = _decompress_ccob_at(mm, p0)
                if raw_bundle is not None:
                    ccob_seen += 1
                    ccob_ok += 1
                    for g, payload in _parse_clang_offload_bundle(raw_bundle):
                        h = hashlib.sha256(payload).digest()
                        if h not in seen_hashes:
                            seen_hashes.add(h)
                            found.append((g, payload))
                else:
                    # Track if this looked like a valid zstd CCOB we lacked a decoder for
                    if p0 + 8 <= st_size:
                        ver, method = struct.unpack_from("<HH", mm, p0 + 4)
                        if ver in (1, 2, 3) and method == 1:
                            ccob_seen += 1
                pos = max(next_pos, p0 + 4)

    if not found:
        if ccob_seen > 0 and ccob_ok == 0:
            return [], f"found {ccob_seen} zstd-compressed CCOB HIP fatbin bundle(s) in {fpath}, but neither Python `zstandard` nor `zstd` CLI is installed"
        return [], f"no AMDGPU code objects found in {fpath}"

    selected = _select_rocm_code_objects(found, arch)
    out: List[Tuple[str, str]] = []
    stem = Path(fpath).stem
    for ci, (g, payload) in enumerate(selected):
        co_path = os.path.join(tmpdir, f"{idx}_{ci}_{stem}_{g}.hsaco")
        Path(co_path).write_bytes(payload)
        out.append((co_path, g))
    return out, None


def _unpack_binary(
    fpath: str, tmpdir: str, idx: int, arch: str, prefer_sass: bool = False
) -> Tuple[List[Tuple[str, str, str]], Optional[str]]:
    """Unpack `.cubin`/`.so`/`.o` via `cuobjdump`/`nvdisasm` or ROCm `.hsaco`/`.co`/`.so`/`.o` via `llvm-objdump`.
    Returns `(list of (subcmd, artifact_path, eff_arch), error_msg)`."""
    low = fpath.lower()
    want_rocm = (
        low.endswith(AMD_BIN_EXTS)
        or arch.strip().lower().startswith(("gfx", "cdna"))
        or (not prefer_sass and _is_rocm_binary(fpath))
    )
    if want_rocm:
        objdump = _find_tool("TILECERT_LLVM_OBJDUMP", _llvm_objdump_candidates())
        if not objdump:
            return [], f"llvm-objdump not found to disassemble {fpath}"
        code_objs, err = _extract_hip_code_objects(fpath, tmpdir, idx, arch=arch)
        if err or not code_objs:
            return [], err or f"no AMDGPU code objects extracted from {fpath}"
        out_rocm: List[Tuple[str, str, str]] = []
        stem = Path(fpath).stem
        for ci, (co_path, eff_gfx) in enumerate(code_objs):
            r = subprocess.run([objdump, "-d", co_path], text=True, capture_output=True)
            if r.returncode != 0 or not r.stdout.strip():
                continue
            out_s = os.path.join(tmpdir, f"{idx}_{ci}_{stem}_{eff_gfx}.s")
            Path(out_s).write_text(r.stdout)
            out_rocm.append(("audit-amdgpu", out_s, eff_gfx))
        if not out_rocm:
            return [], f"llvm-objdump produced no AMDGPU disassembly for {fpath}"
        return out_rocm, None

    if prefer_sass:
        out_sass = os.path.join(tmpdir, f"{idx}_{Path(fpath).stem}.sass")
        ok, err = _disassemble_binary_to_sass(fpath, out_sass)
        if not ok:
            return [], f"SASS disassembly failed on {fpath}: {err}"
        return [("audit-sass", out_sass, arch)], None

    cuobjdump = _find_tool("TILECERT_CUOBJDUMP", _cuobjdump_candidates())
    if not cuobjdump:
        return [], f"cuobjdump not found to unpack {fpath}"
    r = subprocess.run([cuobjdump, "--dump-ptx", fpath], text=True, capture_output=True)
    if r.returncode != 0:
        return [], f"cuobjdump failed on {fpath}: {r.stderr.strip()}"
    sections = _split_cuobjdump_ptx(r.stdout)
    out: List[Tuple[str, str, str]] = []
    for si, (sec_arch, sec_txt) in enumerate(sections):
        p = os.path.join(tmpdir, f"{idx}_{si}_{Path(fpath).stem}.ptx")
        Path(p).write_text(sec_txt)
        out.append(("audit-ptx", p, sec_arch if arch == "auto" else arch))
    # Fallback for stripped NVIDIA `.cubin`/`.so`/`.o` binaries with no embedded PTX:
    # disassemble directly to SASS and audit via `tilecert-lean audit-sass`.
    if not out:
        out_sass = os.path.join(tmpdir, f"{idx}_{Path(fpath).stem}.sass")
        ok, _ = _disassemble_binary_to_sass(fpath, out_sass)
        if ok:
            out.append(("audit-sass", out_sass, arch))
    return out, None


def cmd_audit(argv: List[str], prog: str = "tilecert audit") -> int:
    p = argparse.ArgumentParser(
        prog=prog,
        description="Audit GPU kernels, binaries, and headers (.cu, .hip, .ptx, .sass, .s, .amdgcn, .ttgir, .cubin, .so, .hsaco, .cuh, or dirs).",
    )
    p.add_argument("targets", nargs="+", help="Files, globs, or directories")

    g_comp = p.add_argument_group("Compilation")
    g_comp.add_argument("--arch", default="auto", help="Target arch (auto, sm_80, sm_90a, sm_100a, sm_120, gfx942, gfx950)")
    g_comp.add_argument("--compiler", default="auto", choices=["auto", "nvcc", "clang", "hipcc"])
    g_comp.add_argument("--std", default="c++20")
    g_comp.add_argument("-I", "--include", action="append", default=[])
    g_comp.add_argument("-D", "--define", action="append", default=[])
    g_comp.add_argument("--compile-commands", default=None, help="Path to CMake compile_commands.json for per-file -I/-D flags")
    g_comp.add_argument("--sass", action="store_true", help="Audit compiled NVIDIA SASS (compile .cu/.ptx via nvcc/ptxas or force SASS on .cubin/.so)")

    g_filt = p.add_argument_group("Filtering")
    g_filt.add_argument("--hot-only", action="store_true", help="Report only loop-hot bank conflicts")
    g_filt.add_argument("--first-party-only", action="store_true", help="Omit vendor CUB/Thrust/rocPRIM template kernels")
    g_filt.add_argument("--user-only", action="store_true", help="Omit compiler-lowered Triton/Inductor conflicts from counts and reports")

    g_ana = p.add_argument_group("Analysis")
    g_ana.add_argument("--suggest-fix", dest="suggest_fix", action="store_true", default=True, help="Synthesize verified swizzle/padding fixes (default: on)")
    g_ana.add_argument("--no-suggest-fix", dest="suggest_fix", action="store_false", help="Disable fix synthesis")
    g_ana.add_argument("--check-global", action="store_true", help="Report uncoalesced global memory accesses")
    g_ana.add_argument("--strict", action="store_true", help="Fail on unverified/opaque memory sites")
    g_ana.add_argument("--assume", action="append", default=[], help="Symbolic assumption: name=val or name%%mod=0")

    g_out = p.add_argument_group("Output & CI")
    g_out.add_argument("--emit-cert", default=None, help="Output .lean certificate file or directory")
    g_out.add_argument("--json", default=None, help="Write JSON audit report to path")
    g_out.add_argument("--sarif", default=None, help="Write SARIF 2.1.0 report to path")
    g_out.add_argument("--baseline", default=None, help="Diff-only baseline JSON (exit 1 only on new findings)")
    g_out.add_argument("--quiet", "-q", action="store_true", help="Suppress per-kernel stdout summaries")
    g_out.add_argument("--fail-on-conflict", action="store_true", help="Exit 1 on bank conflicts in addition to hard errors")
    args = p.parse_args(argv)

    lean_cli = _find_lean_cli()
    if not lean_cli:
        print(_lean_cli_missing_msg(), file=sys.stderr)
        return 2

    baseline_doc: Any = None
    if args.baseline:
        from tilecert.baseline import load_baseline
        try:
            baseline_doc = load_baseline(args.baseline)
        except (OSError, json.JSONDecodeError, ValueError) as exc:
            print(f"ERROR: failed to load --baseline '{args.baseline}': {exc}", file=sys.stderr)
            return 2

    for t in args.targets:
        if not any(ch in t for ch in "*?[") and not os.path.exists(t):
            print(f"ERROR: target not found: {t}", file=sys.stderr)
            return 2

    grid_files = _discover_grid_files(args.targets)
    grid_set = {os.path.realpath(gf) for gf in grid_files}
    expanded = [f for f in _expand_targets(args.targets) if os.path.realpath(f) not in grid_set]
    header_files = [f for f in expanded if f.lower().endswith((".cuh", ".hpp", ".h", ".py"))]
    header_set = {os.path.realpath(hf) for hf in header_files}
    files = [f for f in expanded if os.path.realpath(f) not in header_set]
    bad_explicit = [f for f in files if not _is_auditable_filename(os.path.basename(f), include_bins=True)]
    if bad_explicit:
        print(f"ERROR: unsupported file type(s): {', '.join(bad_explicit)}", file=sys.stderr)
        return 2
    if not files and not grid_files and not header_files:
        print(f"ERROR: no auditable targets matched: {args.targets}", file=sys.stderr)
        return 2

    base_dir = os.getcwd()
    all_json: List[Dict[str, Any]] = []
    sarif_docs: List[Tuple[Dict[str, Any], str]] = []
    total_err = total_conf = total_fixes = compile_errors = 0

    with tempfile.TemporaryDirectory(prefix="tilecert_audit_") as tmpdir:
        for idx, fpath in enumerate(files):
            low = fpath.lower()
            jobs: List[Tuple[str, str, str]] = []
            sass_ops: Optional[Dict[str, Dict[str, int]]] = None
            if low.endswith(".cu"):
                cc_inc, cc_def, cc_std = _load_compile_commands_flags(args.compile_commands, fpath)
                if args.sass:
                    out_sass = os.path.join(tmpdir, f"{idx}_{Path(fpath).stem}.sass")
                    ok, ea, err = compile_cu_to_sass(
                        fpath, out_sass, args.arch, args.compiler,
                        cc_std or args.std, cc_inc + args.include, cc_def + args.define,
                    )
                    if not ok:
                        print(f"[FAIL] {fpath}: CUDA->SASS compilation failed:\n{err}", file=sys.stderr)
                        compile_errors += 1
                        continue
                    jobs = [("audit-sass", out_sass, ea)]
                else:
                    out_ptx = os.path.join(tmpdir, f"{idx}_{Path(fpath).stem}.ptx")
                    ok, ea, err = compile_cu_to_ptx(
                        fpath, out_ptx, args.arch, args.compiler,
                        cc_std or args.std, cc_inc + args.include, cc_def + args.define,
                    )
                    if not ok:
                        print(f"[FAIL] {fpath}: CUDA->PTX compilation failed:\n{err}", file=sys.stderr)
                        compile_errors += 1
                        continue
                    jobs = [("audit-ptx", out_ptx, ea)]
            elif low.endswith(".hip"):
                out_s = os.path.join(tmpdir, f"{idx}_{Path(fpath).stem}.s")
                cc_inc, cc_def, cc_std = _load_compile_commands_flags(args.compile_commands, fpath)
                ok, ea, err = compile_hip_to_asm(
                    fpath, out_s, args.arch, args.compiler,
                    cc_std or args.std, cc_inc + args.include, cc_def + args.define,
                )
                if not ok:
                    print(f"[FAIL] {fpath}: HIP->AMDGPU compilation failed:\n{err}", file=sys.stderr)
                    compile_errors += 1
                    continue
                jobs = [("audit-amdgpu", out_s, ea)]
            elif low.endswith(".ptx"):
                if args.sass:
                    out_sass = os.path.join(tmpdir, f"{idx}_{Path(fpath).stem}.sass")
                    ok, ea, err = compile_ptx_to_sass(fpath, out_sass, args.arch)
                    if not ok:
                        print(f"[FAIL] {fpath}: PTX->SASS assembly failed:\n{err}", file=sys.stderr)
                        compile_errors += 1
                        continue
                    jobs = [("audit-sass", out_sass, ea)]
                else:
                    ea = _detect_ptx_arch(Path(fpath).read_text(errors="replace")) if args.arch == "auto" else args.arch
                    jobs = [("audit-ptx", fpath, ea)]
            elif low.endswith(".sass"):
                jobs = [("audit-sass", fpath, args.arch)]
            elif low.endswith((".s", ".amdgcn")):
                jobs = [("audit-amdgpu", fpath, args.arch)]
            elif low.endswith(".ttgir"):
                jobs = [("audit-ttgir", fpath, args.arch)]
            elif low.endswith(NVIDIA_BIN_EXTS + AMD_BIN_EXTS) or ".so." in low:
                jobs, err = _unpack_binary(fpath, tmpdir, idx, args.arch, prefer_sass=args.sass)
                if (low.endswith(NVIDIA_BIN_EXTS) or ".so." in low) and not any(sub == "audit-sass" for sub, _, _ in jobs):
                    sass_ops = _extract_sass_smem_ops(fpath)
                if err:
                    print(f"[FAIL] {fpath}: {err}", file=sys.stderr)
                    compile_errors += 1
                    continue
                if not jobs and sass_ops:
                    rec = {"source_file": fpath, "kernels": [], "sass_smem_ops": sass_ops}
                    all_json.append(rec)
                    if not args.quiet:
                        for sk, sd in sass_ops.items():
                            if sd.get("total", 0) > 0:
                                print(
                                    f"[SASS] {fpath} :: {sk} LDS.32={sd['lds_32']} LDS.64={sd['lds_64']} LDS.128={sd['lds_128']} "
                                    f"STS.32={sd['sts_32']} STS.64={sd['sts_64']} STS.128={sd['sts_128']}"
                                )
                    continue

            for ji, (subcmd, artifact_path, eff_arch) in enumerate(jobs):
                cert_out: Optional[str] = None
                if args.emit_cert:
                    if len(files) == 1 and len(jobs) == 1 and args.emit_cert.endswith(".lean"):
                        Path(args.emit_cert).parent.mkdir(parents=True, exist_ok=True)
                        cert_out = args.emit_cert
                    else:
                        os.makedirs(args.emit_cert, exist_ok=True)
                        safe_stem = re.sub(r"[^A-Za-z0-9_]+", "_", Path(fpath).stem)
                        cert_out = os.path.join(args.emit_cert, f"{idx}_{safe_stem}_{ji}_cert.lean")
                rc, j_obj, s_obj, stderr_txt = _run_lean_audit(
                    lean_cli, subcmd, artifact_path,
                    arch=None if eff_arch == "auto" else eff_arch,
                    suggest_fix=args.suggest_fix, hot_only=args.hot_only,
                    strict=args.strict, assumes=args.assume,
                    cert_path=cert_out, want_sarif=bool(args.sarif and not args.baseline),
                    first_party_only=args.first_party_only,
                    check_global=args.check_global,
                )
                if j_obj is None:
                    print(f"[FAIL] {fpath}: tilecert-lean exited {rc}: {stderr_txt}", file=sys.stderr)
                    compile_errors += 1
                    continue
                j_obj["source_file"] = fpath
                if sass_ops:
                    j_obj["sass_smem_ops"] = sass_ops
                    for k in j_obj.get("kernels") or []:
                        if isinstance(k, dict) and k.get("name") in sass_ops:
                            k["sass_smem_ops"] = sass_ops[k["name"]]
                art_prov = _detect_triton_artifact_provenance(fpath, artifact_path, prog=prog)
                _annotate_ownership(subcmd, j_obj, artifact_provenance=art_prov, sarif_obj=s_obj)
                all_json.append(j_obj)
                if s_obj is not None:
                    sarif_docs.append((s_obj, fpath))
                if not args.quiet:
                    ec, cc, fc = _print_lean_summary(
                        fpath, subcmd, j_obj, check_global=args.check_global, user_only=args.user_only
                    )
                else:
                    ec = sum(len(k.get("errors") or []) for k in (j_obj.get("kernels") or []) if isinstance(k, dict)) + len(j_obj.get("errors") or [])
                    if subcmd == "audit-ttgir":
                        if args.user_only:
                            cc = int(j_obj.get("user_layout_conflicts", 0))
                        else:
                            ttg_sites = j_obj.get("shared_allocs") or j_obj.get("sites") or []
                            cc = sum(1 for s in ttg_sites if isinstance(s, dict) and not s.get("bank_conflict_free", s.get("bcf", True)))
                    else:
                        cc = 0
                        for k in (j_obj.get("kernels") or []):
                            if isinstance(k, dict):
                                kc_q = int(k.get("smem_sites_bank_conflicts", k.get("conflict_sites", k.get("lds_sites_bank_conflicts", 0))))
                                if args.user_only:
                                    kc_q = max(0, kc_q - int(k.get("compiler_lowered_conflicts", 0)))
                                cc += kc_q + sum(1 for ps in (k.get("parametric_sites") or []) if _is_parametric_always_conflict(ps))
                    fc = len(j_obj.get("suggested_fixes") or [])
                total_err += ec
                total_conf += cc
                total_fixes += fc
                if not args.quiet and cert_out and os.path.isfile(cert_out):
                    print(f"  EMITTED_CERT={cert_out}")

    # Explicit CuTe / C++ / Python headers passed directly to `tilecert audit`
    for hf in header_files:
        scan_cmd = [lean_cli, "scan", hf]
        if args.arch != "auto":
            scan_cmd += ["--arch", args.arch]
        rs = subprocess.run(scan_cmd, text=True, capture_output=True)
        if not args.quiet:
            if rs.stdout.strip():
                print(rs.stdout.strip())
            if rs.stderr.strip():
                print(rs.stderr.strip(), file=sys.stderr)
        all_json.append({"source": hf, "kind": "header-scan", "ok": rs.returncode == 0})
        if args.sarif:
            rs_s = subprocess.run(scan_cmd + ["--format", "sarif"], text=True, capture_output=True)
            try:
                if rs_s.stdout.strip():
                    sarif_docs.append((json.loads(rs_s.stdout), hf))
            except json.JSONDecodeError:
                pass
        if rs.returncode != 0:
            total_err += 1

    # Auto-discovered parametric swizzle grids (.tilecert-grid.json / tilecert-grid.json)
    for gf in grid_files:
        rg = subprocess.run([lean_cli, "check-parametric", "--grid-file", gf, "--json"], text=True, capture_output=True)
        try:
            gdoc = json.loads(rg.stdout) if rg.stdout.strip() else {"verified": False, "error": rg.stderr.strip()}
        except json.JSONDecodeError:
            gdoc = {"verified": False, "error": rg.stderr.strip() or rg.stdout.strip()}
        gdoc["source"] = gf
        all_json.append(gdoc)
        if gdoc.get("verified"):
            if not args.quiet:
                print(
                    f"[PASS] {gf} (parametric grid: {gdoc.get('points_checked', 0)} points verified, "
                    f"arch={gdoc.get('arch', '')}, width={gdoc.get('width', '')})"
                )
        else:
            total_err += 1
            ce = gdoc.get("counterexample")
            if isinstance(ce, dict):
                msg = (
                    f"parametric grid counterexample at param_n={ce.get('param_n')} "
                    f"{ce.get('swizzle')} (row={ce.get('row_bytes')}B): {ce.get('reason')}"
                )
            else:
                msg = str(gdoc.get("error", "parametric grid check failed"))
            if not args.quiet:
                print(f"[FAIL] {gf}: {msg}")
            sarif_docs.append((
                {
                    "runs": [{
                        "results": [{
                            "ruleId": "tilecert/parametric-grid-failure",
                            "level": "error",
                            "message": {"text": msg},
                            "locations": [{
                                "physicalLocation": {
                                    "artifactLocation": {"uri": gf},
                                    "region": {"startLine": 1},
                                }
                            }],
                        }]
                    }]
                },
                gf,
            ))

    if args.json:
        try:
            Path(args.json).parent.mkdir(parents=True, exist_ok=True)
            Path(args.json).write_text(json.dumps({"files": all_json}, indent=2), encoding="utf-8")
        except OSError as exc:
            print(f"ERROR: failed to write --json '{args.json}': {exc}", file=sys.stderr)
            return 2

    if args.baseline:
        from tilecert.baseline import diff_against_baseline, findings_to_sarif
        diff = diff_against_baseline(all_json, baseline_doc, hot_only=args.hot_only)
        if args.sarif:
            norm_new = []
            for f in diff["new_findings"]:
                fc = dict(f)
                if fc.get("source_file"):
                    fc["source_file"] = _normalize_uri(str(fc["source_file"]), base_dir, "")
                norm_new.append(fc)
            try:
                Path(args.sarif).parent.mkdir(parents=True, exist_ok=True)
                Path(args.sarif).write_text(
                    json.dumps(findings_to_sarif(norm_new, tool_version=__version__), indent=2),
                    encoding="utf-8",
                )
            except OSError as exc:
                print(f"ERROR: failed to write --sarif '{args.sarif}': {exc}", file=sys.stderr)
                return 2
        if not args.quiet:
            print(
                f"BASELINE_DIFF: new={len(diff['new_findings'])} resolved={len(diff['resolved_findings'])} "
                f"unchanged={diff['unchanged_count']} compile_errors={compile_errors}"
            )
        return 0 if (diff["passed"] and compile_errors == 0) else 1

    if args.sarif:
        merged = merge_sarif_docs(sarif_docs, base_dir)
        try:
            Path(args.sarif).parent.mkdir(parents=True, exist_ok=True)
            Path(args.sarif).write_text(json.dumps(merged, indent=2), encoding="utf-8")
        except OSError as exc:
            print(f"ERROR: failed to write --sarif '{args.sarif}': {exc}", file=sys.stderr)
            return 2

    if not args.quiet:
        p_bcf = p_cond = p_conf = 0
        total_compiler_conf = 0
        for doc in all_json:
            total_compiler_conf += int(doc.get("compiler_lowered_conflicts", 0))
            for k in doc.get("kernels") or []:
                if isinstance(k, dict):
                    total_compiler_conf += int(k.get("compiler_lowered_conflicts", 0))
                    for ps in k.get("parametric_sites") or []:
                        v = ps.get("verdict")
                        if v == "ALWAYS_BCF":
                            p_bcf += 1
                        elif v == "CONDITIONAL_BCF":
                            p_cond += 1
                        elif v == "ALWAYS_CONFLICT":
                            p_conf += 1
        param_sfx = f" param_bcf={p_bcf} param_cond={p_cond} param_conf={p_conf}" if (p_bcf + p_cond + p_conf) > 0 else ""
        comp_sfx = f" compiler_lowered={total_compiler_conf}" if total_compiler_conf > 0 else ""
        print(
            f"SUMMARY: files={len(files)} compile_errors={compile_errors} "
            f"errors={total_err} conflicts={total_conf}{comp_sfx} verified_fixes={total_fixes}{param_sfx}"
        )
    if compile_errors > 0 or total_err > 0:
        return 1
    if args.fail_on_conflict and total_conf > 0:
        return 1
    return 0


def _collect_triton_artifacts(scan_dir: str, include_lowered: bool = True) -> List[str]:
    """Collect `.ttgir` and (by default) lowered `.amdgcn`/`.s`/`.ptx` files from a Triton
    cache/dump directory, deduplicating identical artifacts emitted in both `cache/` and `dump/`."""
    exts = (".ttgir", ".amdgcn", ".s", ".ptx") if include_lowered else (".ttgir",)
    found: List[str] = []
    seen_hashes: set[Tuple[str, str]] = set()
    for root, _, fnames in sorted(os.walk(scan_dir)):
        for fn in sorted(fnames):
            low = fn.lower()
            if not low.endswith(exts):
                continue
            fp = os.path.join(root, fn)
            try:
                digest = hashlib.sha256(Path(fp).read_bytes()).hexdigest()
            except OSError:
                continue
            ext = Path(low).suffix
            key = (ext, digest)
            if key in seen_hashes:
                continue
            seen_hashes.add(key)
            found.append(fp)
    # Order `.ttgir` before lowered assembly for predictable reports
    order = {".ttgir": 0, ".ptx": 1, ".amdgcn": 2, ".s": 3}
    found.sort(key=lambda p: (order.get(Path(p.lower()).suffix, 9), p))
    return found


def _parse_triton_kv(items: List[str], *, parse_literals: bool = False) -> Dict[str, Any]:
    """Parse repeatable `k=v` or comma-separated `k1=v1,k2=v2` CLI options."""
    out: Dict[str, Any] = {}
    for raw in items:
        for part in raw.split(","):
            tok = part.strip()
            if not tok:
                continue
            if "=" not in tok:
                raise ValueError(f"expected key=value pair, got '{tok}'")
            k, v = tok.split("=", 1)
            k, v = k.strip(), v.strip()
            if parse_literals:
                try:
                    out[k] = ast.literal_eval(v)
                except (ValueError, SyntaxError):
                    out[k] = v
            else:
                out[k] = v
    return out


def _resolve_triton_target_spec(arch: str, warp_size: Optional[int] = None) -> Tuple[str, Any, int]:
    """Map a TileCert `--arch` string to Triton `GPUTarget(backend, arch, warp_size)` arguments."""
    a = (arch or "sm_90a").strip().lower()
    if a in ("auto", "sm_90a", "sm_90", "sm90", "hopper", "h100"):
        return ("cuda", 90, warp_size or 32)
    if a in ("sm_100a", "sm_100", "sm100", "blackwell", "b200"):
        return ("cuda", 100, warp_size or 32)
    if a in ("sm_120", "sm120", "sm_120a"):
        return ("cuda", 120, warp_size or 32)
    if a in ("sm_80", "sm80", "ampere", "a100"):
        return ("cuda", 80, warp_size or 32)
    if a in ("sm_89", "sm89", "ada"):
        return ("cuda", 89, warp_size or 32)
    norm_amd = _normalize_rocm_arch(a)
    if norm_amd.startswith("gfx"):
        return ("hip", norm_amd, warp_size or 64)
    m = re.match(r"^sm_?(\d+)", a)
    if m:
        return ("cuda", int(m.group(1)), warp_size or 32)
    raise ValueError(f"unsupported Triton offline target arch '{arch}'")


def _default_divisible_indices(
    arg_names: List[str],
    signature: Dict[str, str],
    explicit: Optional[List[str]] = None,
) -> Tuple[int, ...]:
    """Compute parameter indices that should receive `tt.divisibility=16` during offline
    Triton compilation (matching Triton JIT hints so AMD buffer ops avoid
    `unrealized_conversion_cast` failures)."""
    if explicit is not None:
        wanted = {x.strip() for x in explicit if x.strip()}
        return tuple(i for i, nm in enumerate(arg_names) if nm in wanted)
    idxs: List[int] = []
    for i, nm in enumerate(arg_names):
        ty = signature.get(nm, "")
        if not ty:
            continue
        low = nm.lower()
        if ty.startswith("*") or "stride" in low or low.startswith("ld"):
            idxs.append(i)
    return tuple(idxs)


def _compile_triton_offline(
    *,
    py_file: str,
    kernel_name: str,
    signature: Dict[str, str],
    constexprs: Dict[str, Any],
    arch: str,
    out_dir: str,
    num_warps: int = 4,
    num_stages: int = 2,
    warp_size: Optional[int] = None,
    divisibility_hints: bool = True,
    divisible_args: Optional[List[str]] = None,
) -> List[str]:
    """Compile a `@triton.jit` / `@gluon.jit` kernel offline (no GPU required) via
    `triton.compile(ASTSource(...), target=GPUTarget(...))` and dump `.ttgir` + lowered
    `.ptx`/`.amdgcn` into `out_dir`."""
    try:
        import triton
        from triton.backends.compiler import GPUTarget
        from triton.compiler import ASTSource
    except ImportError as exc:
        raise RuntimeError(
            f"offline Triton compilation requires `triton` to be installed in this Python environment ({exc})"
        ) from exc

    mod_path = Path(py_file).resolve()
    if not mod_path.is_file():
        raise FileNotFoundError(f"Triton kernel source file not found: {py_file}")
    backend, arch_val, ws = _resolve_triton_target_spec(arch, warp_size=warp_size)

    # Install lightweight GPU-less torch.cuda mocks when running on a CPU-only machine so
    # kernel modules that query device properties at import time load cleanly.
    torch_orig: Dict[str, Any] = {}
    try:
        import torch  # type: ignore[import-not-found]
        if not torch.cuda.is_available():
            is_hip = backend == "hip"
            cap = (9, 0) if not is_hip else (9, 5 if "950" in str(arch_val) else 4)
            if not is_hip and isinstance(arch_val, int):
                cap = (arch_val // 10, arch_val % 10)

            class _OfflineDevProps:
                major, minor = cap
                multi_processor_count = 132
                total_memory = 80 * 1024**3
                warp_size = 64 if is_hip else 32
                name = "AMD Instinct MI350X" if is_hip else "NVIDIA H100 80GB HBM3"
                gcnArchName = str(arch_val) if is_hip else ""

            for attr, fn_mock in (
                ("is_available", lambda: True),
                ("device_count", lambda: 1),
                ("current_device", lambda: 0),
                ("get_device_capability", lambda device=None: cap),
                ("get_device_properties", lambda device=None: _OfflineDevProps()),
            ):
                if hasattr(torch.cuda, attr):
                    torch_orig[attr] = getattr(torch.cuda, attr)
                    setattr(torch.cuda, attr, fn_mock)
    except Exception:
        pass

    parent_dir = str(mod_path.parent)
    added_path = parent_dir not in sys.path
    if added_path:
        sys.path.insert(0, parent_dir)
    try:
        spec = importlib.util.spec_from_file_location(f"_tilecert_triton_{mod_path.stem}", str(mod_path))
        if spec is None or spec.loader is None:
            raise RuntimeError(f"could not load Python module from {py_file}")
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
    finally:
        if added_path and parent_dir in sys.path:
            sys.path.remove(parent_dir)
        if torch_orig:
            try:
                import torch  # type: ignore[import-not-found]
                for attr, orig in torch_orig.items():
                    setattr(torch.cuda, attr, orig)
            except Exception:
                pass

    fn = getattr(mod, kernel_name, None)
    if fn is None:
        raise AttributeError(f"kernel '{kernel_name}' not found in {py_file}")

    arg_names: List[str] = list(getattr(fn, "arg_names", list(signature.keys())))
    target = GPUTarget(backend, arch_val, ws)

    attrs: Any = None
    if divisibility_hints:
        div16 = _default_divisible_indices(arg_names, signature, explicit=divisible_args)
        if div16:
            try:
                from triton.backends.compiler import AttrsDescriptor

                attrs = AttrsDescriptor(divisible_by_16=div16)
            except Exception:
                attrs = {(i,): [["tt.divisibility", 16]] for i in div16}

    src_kwargs: Dict[str, Any] = {"fn": fn, "signature": signature, "constexprs": constexprs}
    if attrs is not None:
        src_kwargs["attrs"] = attrs
    try:
        src = ASTSource(**src_kwargs)
    except TypeError:
        # Older Triton versions use `constants` instead of `constexprs`
        src_kwargs.pop("constexprs", None)
        src_kwargs["constants"] = constexprs
        src = ASTSource(**src_kwargs)

    options = {"num_warps": num_warps, "num_stages": num_stages}
    compiled = triton.compile(src, target=target, options=options)

    emitted: List[str] = []
    asm_map = getattr(compiled, "asm", {}) or {}
    safe_name = re.sub(r"[^A-Za-z0-9_]+", "_", kernel_name)
    for key, ext in (("ttgir", ".ttgir"), ("ptx", ".ptx"), ("amdgcn", ".amdgcn")):
        content = asm_map.get(key)
        if content:
            out_path = os.path.join(out_dir, f"{safe_name}{ext}")
            if isinstance(content, bytes):
                Path(out_path).write_bytes(content)
            else:
                Path(out_path).write_text(str(content), encoding="utf-8")
            emitted.append(out_path)
    return emitted


def cmd_audit_triton(argv: List[str]) -> int:
    cmd_args: List[str] = []
    if "--" in argv:
        sep = argv.index("--")
        opt_argv, cmd_args = argv[:sep], argv[sep + 1 :]
    else:
        opt_argv = argv

    p = argparse.ArgumentParser(
        prog="tilecert triton",
        description="Trace, offline-compile, or audit Triton kernels (.ttgir + lowered PTX/AMDGPU).",
        epilog="Example: tilecert triton -- python my_triton_kernel.py",
    )
    g_src = p.add_argument_group("Input / Compilation")
    g_src.add_argument("--dir", default=None, help="Directory of pre-dumped Triton .ttgir/.amdgcn/.ptx artifacts")
    g_src.add_argument("--offline", action="store_true", help="Compile a Triton/Gluon kernel offline without a GPU")
    g_src.add_argument("--file", default=None, help="Python file containing the @triton.jit/@gluon.jit kernel (--offline)")
    g_src.add_argument("--kernel", default=None, help="Kernel function name (or file.py:kernel_name) (--offline)")
    g_src.add_argument("--sig", action="append", default=[], help="Signature pairs k=ty (e.g. x_ptr=*bf16,stride=i32)")
    g_src.add_argument("--constexpr", action="append", default=[], help="Constexpr pairs k=val (e.g. BLOCK_M=64)")
    g_src.add_argument("--num-warps", type=int, default=4, help="Triton num_warps for --offline (default: 4)")
    g_src.add_argument("--num-stages", type=int, default=2, help="Triton num_stages for --offline (default: 2)")
    g_src.add_argument("--warp-size", type=int, default=None, help="Override Triton GPUTarget warp_size")
    g_src.add_argument("--divisible-by-16", default=None, help="Comma-separated arg names for tt.divisibility=16 hints")
    g_src.add_argument("--no-divisibility-hints", action="store_true", help="Disable automatic tt.divisibility=16 hints")
    g_src.add_argument("--dump-dir", default=None, help="Optional directory to keep compiled offline artifacts")
    g_src.add_argument("--ttgir-only", action="store_true", help="Audit only .ttgir (skip lowered .amdgcn/.ptx)")

    g_ana = p.add_argument_group("Analysis & Output")
    g_ana.add_argument("--arch", default="auto", help="Target arch (auto, sm_90a, sm_100a, gfx942, gfx950)")
    g_ana.add_argument("--suggest-fix", dest="suggest_fix", action="store_true", default=True, help="Synthesize verified fixes (default: on)")
    g_ana.add_argument("--no-suggest-fix", dest="suggest_fix", action="store_false", help="Disable fix synthesis")
    g_ana.add_argument("--strict", action="store_true", help="Fail on unverified/opaque memory sites")
    g_ana.add_argument("--hot-only", action="store_true", help="Report only loop-hot bank conflicts")
    g_ana.add_argument("--user-only", action="store_true", help="Omit compiler-lowered conflicts from counts and reports")
    g_ana.add_argument("--emit-cert", default=None, help="Output .lean certificate file or directory")
    g_ana.add_argument("--json", default=None, help="Write JSON audit report to path")
    g_ana.add_argument("--sarif", default=None, help="Write SARIF 2.1.0 report to path")
    g_ana.add_argument("--fail-on-conflict", action="store_true", help="Exit 1 on bank conflicts in addition to hard errors")
    args = p.parse_args(opt_argv)

    if not args.offline and not args.dir and not cmd_args:
        print("ERROR: provide `--dir <triton_dir>`, `--offline --file F --kernel K --sig ...`, or `-- <command...>`", file=sys.stderr)
        return 2

    with tempfile.TemporaryDirectory(prefix="tilecert_triton_") as tmpdir:
        artifacts: List[str] = []
        if args.offline:
            py_file = args.file
            kname = args.kernel
            if not py_file and kname and ":" in kname:
                py_file, kname = kname.rsplit(":", 1)
            if not py_file or not kname:
                print("ERROR: `--offline` requires `--file <kernel.py> --kernel <fn_name>` (or `--kernel file.py:fn`)", file=sys.stderr)
                return 2
            try:
                sig = _parse_triton_kv(args.sig, parse_literals=False)
                cexpr = _parse_triton_kv(args.constexpr, parse_literals=True)
                div_list = [x.strip() for x in args.divisible_by_16.split(",") if x.strip()] if args.divisible_by_16 else None
                out_dir = args.dump_dir or tmpdir
                os.makedirs(out_dir, exist_ok=True)
                eff_arch = "sm_90a" if args.arch == "auto" else args.arch
                artifacts = _compile_triton_offline(
                    py_file=py_file,
                    kernel_name=kname,
                    signature=sig,
                    constexprs=cexpr,
                    arch=eff_arch,
                    out_dir=out_dir,
                    num_warps=args.num_warps,
                    num_stages=args.num_stages,
                    warp_size=args.warp_size,
                    divisibility_hints=not args.no_divisibility_hints,
                    divisible_args=div_list,
                )
            except Exception as exc:
                print(f"ERROR: offline Triton compilation failed: {exc}", file=sys.stderr)
                return 2
            if args.ttgir_only:
                artifacts = [a for a in artifacts if a.lower().endswith(".ttgir")]
        else:
            scan_dir = args.dir
            if scan_dir:
                if not os.path.isdir(scan_dir):
                    print(f"ERROR: Triton artifact directory not found: {scan_dir}", file=sys.stderr)
                    return 2
            else:
                cache_dir, dump_dir = os.path.join(tmpdir, "cache"), os.path.join(tmpdir, "dump")
                os.makedirs(cache_dir, exist_ok=True)
                os.makedirs(dump_dir, exist_ok=True)
                env = dict(os.environ, TRITON_CACHE_DIR=cache_dir, TRITON_ALWAYS_COMPILE="1", TRITON_KERNEL_DUMP="1", TRITON_DUMP_DIR=dump_dir)
                print(f"[TileCert triton] running: {' '.join(cmd_args)}", file=sys.stderr)
                try:
                    res = subprocess.run(cmd_args, env=env)
                except OSError as exc:
                    print(f"ERROR: failed to execute command '{cmd_args[0]}': {exc}", file=sys.stderr)
                    return 2
                if res.returncode != 0:
                    return res.returncode
                scan_dir = tmpdir
            artifacts = _collect_triton_artifacts(scan_dir, include_lowered=not args.ttgir_only)

        if not artifacts:
            print("[TileCert triton] WARNING: no .ttgir/.amdgcn/.ptx artifacts found", file=sys.stderr)
            return 0
        fwd = list(artifacts)
        if args.arch != "auto":
            fwd += ["--arch", args.arch]
        if not args.suggest_fix:
            fwd.append("--no-suggest-fix")
        if args.strict:
            fwd.append("--strict")
        if args.hot_only:
            fwd.append("--hot-only")
        if args.user_only:
            fwd.append("--user-only")
        if args.emit_cert:
            fwd += ["--emit-cert", args.emit_cert]
        if args.json:
            fwd += ["--json", args.json]
        if args.sarif:
            fwd += ["--sarif", args.sarif]
        if args.fail_on_conflict:
            fwd.append("--fail-on-conflict")
        return cmd_audit(fwd, prog="tilecert triton")


def _cmd_wrap(argv: List[str]) -> int:
    if not argv or argv[0] in ("-h", "--help"):
        print("Usage: tilecert wrap <nvcc|hipcc> [options] -- <compiler args...>")
        print("  Drop-in build interceptor for CMake/Ninja/Make.")
        print("\nOptions:")
        print("  --report-dir DIR        Directory for JSON reports (default: .tilecert_reports)")
        print("  --sass                  Audit compiled NVIDIA SASS (nvcc only)")
        print("  --strict                Exit 1 on errors or unverified sites")
        print("  --real-nvcc / --real-hipcc PATH  Explicit path to underlying compiler")
        return 0
    kind = argv[0]
    if kind not in ("nvcc", "hipcc"):
        print(f"ERROR: `tilecert wrap` expects `nvcc` or `hipcc`, got '{kind}'", file=sys.stderr)
        return 2
    return _cmd_wrap_compiler(argv[1:], kind)


def _cmd_wrap_compiler(argv: List[str], kind: str) -> int:
    is_hip = kind == "hipcc"
    env_key = "TILECERT_REAL_HIPCC" if is_hip else "TILECERT_REAL_NVCC"
    real_bin = os.environ.get(env_key)
    report_dir = os.environ.get("TILECERT_REPORT_DIR", ".tilecert_reports")
    strict = os.environ.get("TILECERT_STRICT", "0") == "1"
    use_sass = (not is_hip) and os.environ.get("TILECERT_SASS", "0") == "1"

    comp_args: List[str] = []
    i = 0
    while i < len(argv):
        a = argv[i]
        if a == "--":
            comp_args.extend(argv[i + 1 :])
            break
        if a in ("--real-nvcc", "--real-hipcc") and i + 1 < len(argv):
            real_bin = argv[i + 1]
            i += 2
            continue
        if a == "--report-dir" and i + 1 < len(argv):
            report_dir = argv[i + 1]
            i += 2
            continue
        if a == "--strict":
            strict = True
            i += 1
            continue
        if a == "--sass" and not is_hip:
            use_sass = True
            i += 1
            continue
        comp_args.append(a)
        i += 1

    cands = _hipcc_candidates() if is_hip else _nvcc_candidates()
    if real_bin:
        tool = real_bin if os.path.isabs(real_bin) else shutil.which(real_bin)
        if not _is_executable_file(tool):
            print(f"ERROR: TileCert wrap-{kind}: real compiler '{real_bin}' not found or not executable", file=sys.stderr)
            return 2
    else:
        tool = _find_tool(env_key, cands)
    if not tool:
        print(f"ERROR: TileCert wrap-{kind} could not locate real `{kind}`", file=sys.stderr)
        return 2

    rc = subprocess.run([tool] + comp_args).returncode
    if rc != 0 or any(f in comp_args for f in ("--version", "-V", "--help", "-h", "-E", "-M", "-MM")):
        return rc

    inputs = [a for a in comp_args if a.endswith((".hip", ".cu", ".cuh"))]
    if not inputs:
        return 0
    lean_cli = _find_lean_cli()
    if not lean_cli:
        print(f"[TileCert wrap-{kind}] WARNING: tilecert-lean not found; skipping audit", file=sys.stderr)
        return 1 if strict else 0

    sidecar: List[str] = []
    skip_next = False
    for a in comp_args:
        if skip_next:
            skip_next = False
            continue
        if a in ("-o", "--output-file", "-MF", "-MT", "-MQ"):
            skip_next = True
            continue
        if a in ("-c", "-S", "-ptx", "--ptx", "-cubin", "--cubin", "-fatbin", "--genco", "-fgpu-rdc", "-dc", "-rdc=true", "-MD", "-MMD", "-MP"):
            continue
        if a.startswith("--output-file="):
            continue
        if a.startswith("-o") and len(a) > 2 and not a.startswith(("-offload", "-opt", "-obj", "-openmp")):
            continue
        sidecar.append(a)

    suf = ".s" if is_hip else (".cubin" if use_sass else ".ptx")
    with tempfile.NamedTemporaryFile(suffix=suf, delete=False) as tf:
        tmp_out = tf.name
    tmp_sass: Optional[str] = None
    try:
        if is_hip:
            scmd = [tool, "--cuda-device-only", "-S", "-gline-tables-only"] + sidecar + ["-o", tmp_out]
        elif use_sass:
            scmd = [tool, "-cubin", "-lineinfo"] + sidecar + ["-o", tmp_out]
        else:
            scmd = [tool, "-ptx", "-lineinfo"] + sidecar + ["-o", tmp_out]
        sres = subprocess.run(scmd, text=True, capture_output=True)
        if sres.returncode != 0 or not os.path.isfile(tmp_out):
            if strict:
                print(f"[TileCert wrap-{kind}] WARNING: sidecar IR emission failed for {inputs[0]}: {(sres.stderr or sres.stdout).strip()[:200]}", file=sys.stderr)
            return 0
        src_label = inputs[0]
        audit_target = tmp_out
        if is_hip:
            subcmd = "audit-amdgpu"
        elif use_sass:
            subcmd = "audit-sass"
            with tempfile.NamedTemporaryFile(suffix=".sass", delete=False) as stf:
                tmp_sass = stf.name
            ok_s, err_s = _disassemble_binary_to_sass(tmp_out, tmp_sass)
            if not ok_s:
                if strict:
                    print(f"[TileCert wrap-{kind}] WARNING: SASS disassembly failed for {src_label}: {err_s[:200]}", file=sys.stderr)
                return 0
            audit_target = tmp_sass
        else:
            subcmd = "audit-ptx"
        arch: Optional[str] = None
        if is_hip:
            for a in comp_args:
                if a.startswith("--offload-arch="):
                    arch = a.split("=", 1)[1].split(":")[0]
                    break
        elif not use_sass:
            arch = _detect_ptx_arch(Path(tmp_out).read_text(errors="replace"))
        lrc, j_obj, _, _ = _run_lean_audit(lean_cli, subcmd, audit_target, arch, True, False, strict, [], None, False)
        if j_obj is None:
            return 0
        os.makedirs(report_dir, exist_ok=True)
        digest = hashlib.sha1((src_label + ":" + " ".join(comp_args)).encode()).hexdigest()[:10]
        safe_base = re.sub(r"[^A-Za-z0-9_.-]+", "_", os.path.basename(src_label))
        rep_path = os.path.join(report_dir, f"{safe_base}.{digest}.json")
        with tempfile.NamedTemporaryFile("w", dir=report_dir, prefix=".tmp_", suffix=".json", delete=False, encoding="utf-8") as rtf:
            rtf.write(json.dumps(j_obj, indent=2))
            tmp_rep = rtf.name
        os.replace(tmp_rep, rep_path)
        n_err, n_conf, n_fix = _print_lean_summary(src_label, subcmd, j_obj, stream=sys.stderr)
        print(f"[TileCert wrap-{kind}] {src_label}: errors={n_err} conflicts={n_conf} fixes={n_fix} -> {rep_path}", file=sys.stderr)
        return 1 if (strict and (lrc != 0 or n_err > 0)) else 0
    finally:
        if os.path.exists(tmp_out):
            os.unlink(tmp_out)
        if tmp_sass and os.path.exists(tmp_sass):
            os.unlink(tmp_sass)


def _first_positional(argv: List[str]) -> Optional[str]:
    val_flags = {
        "--arch", "--width", "--elem-bytes", "--access-mode", "--tma", "--eval-idx", "--2d", "--kind",
        "--rows", "--cols", "--limit", "--vec", "--per-phase", "--max-phase", "--swizzle", "--mode",
        "--base", "--ptx-expr", "--expr", "--read-expr", "--iv-bound", "--layout", "--compiler", "--std",
        "-I", "--include", "-D", "--define", "--json", "--sarif", "--sf", "--fmt", "--mn", "--k",
        "--batches", "--stride-sfk", "--buf-bytes", "--baseline", "--assume", "--emit-cert",
        "--compile-commands",
    }
    i = 0
    while i < len(argv):
        a = argv[i]
        if a == "--":
            return argv[i + 1] if i + 1 < len(argv) else None
        if a in val_flags:
            i += 2
            continue
        if a.startswith("-"):
            i += 1
            continue
        return a
    return None


def _has_flag(argv: List[str], flag: str) -> bool:
    pfx = flag + "="
    return any(a == flag or a.startswith(pfx) for a in argv)


def _replace_flag(argv: List[str], old: str, new: str) -> List[str]:
    pfx = old + "="
    out: List[str] = []
    for a in argv:
        if a == old:
            out.append(new)
        elif a.startswith(pfx):
            out.append(new + "=" + a[len(pfx):])
        else:
            out.append(a)
    return out


def _cmd_layout(argv: List[str]) -> int:
    if not argv or argv[0] in ("-h", "--help"):
        print("Usage: tilecert layout <flags>")
        print("  tilecert layout --layout \"<expr>\" [--arch sm90|sm100] [--width b32|b64|b128|b256|ldmatrix_x4]")
        print("  tilecert layout --tma <DISABLE|SW32|SW64|SW128|SW128_32B|SW128_64B> --base <bytes> [--arch sm90|sm100|sm120]")
        print("  tilecert layout --2d <fi128|tl-cdna|swizzle> --rows R --cols C [--limit L]")
        print("  tilecert layout --sf <nvfp4|mxfp4|mxfp8> --mn M --k K [--batches L] [--stride-sfk N] [--buf-bytes B]")
        print("  tilecert layout --ptx-expr \"<sexpr>\" [--width <w>] [--iv-bound N]")
        print("  tilecert layout --parametric (--grid-file F.json | --stride-param NAME | --swizzle-grid ... | --preset P) [--emit-cert F]")
        return 0
    if "--parametric" in argv or any(
        _has_flag(argv, f) for f in ("--grid-file", "--stride-param", "--swizzle-grid", "--preset")
    ):
        return _delegate_lean("check-parametric", [a for a in argv if a != "--parametric"])
    if _has_flag(argv, "--layout"):
        return _delegate_lean("check", argv)
    if _has_flag(argv, "--tma"):
        return _delegate_lean("check-tma", _replace_flag(argv, "--tma", "--mode"))
    if _has_flag(argv, "--2d"):
        return _delegate_lean("check-2d", _replace_flag(argv, "--2d", "--kind"))
    if _has_flag(argv, "--sf"):
        return _delegate_lean("check-sf", _replace_flag(argv, "--sf", "--fmt"))
    if _has_flag(argv, "--ptx-expr"):
        return _delegate_lean("check-ptx-expr", _replace_flag(argv, "--ptx-expr", "--expr"))
    target = _first_positional(argv)
    if target is not None:
        print(f"ERROR: to audit GPU kernels, binaries, or headers, use `tilecert audit {target}`", file=sys.stderr)
        return 2
    print("ERROR: `tilecert layout` requires --layout / --tma / --2d / --sf / --ptx-expr / --parametric", file=sys.stderr)
    return 2


def _is_store_opcode(op: str) -> bool:
    o = (op or "").lower()
    return (
        o.startswith("st.")
        or o == "sts"
        or o.startswith("sts.")
        or o.startswith("stsm")
        or o.startswith("ldgsts")
        or o.startswith("atoms")
        or o.startswith("reds")
        or o.startswith("ds_write")
        or o.startswith("ds_store")
        or o.startswith("atom.")
        or o.startswith("red.")
        or "stmatrix" in o
    )


def _first_present_int(d: Dict[str, Any], keys: Tuple[str, ...], default: int) -> int:
    for k in keys:
        v = d.get(k)
        if v is not None and not isinstance(v, bool):
            return int(v)
    return default


def _extract_rw_metrics(k: Dict[str, Any]) -> Dict[str, int]:
    reports = k.get("smem_site_reports") or k.get("lds_site_reports") or k.get("sites") or []
    rd_sites = wr_sites = 0
    rd_conf = wr_conf = 0
    rd_hot = wr_hot = 0
    rd_max = wr_max = 1
    rd_excess = wr_excess = 0
    total_wf = 0
    for s in reports:
        if not isinstance(s, dict):
            continue
        op = str(s.get("opcode") or "")
        if "is_store" in s:
            is_st = bool(s["is_store"])
        elif "kind" in s:
            is_st = str(s.get("kind") or "").lower() in ("store", "atomic")
        else:
            is_st = _is_store_opcode(op)
        if is_st:
            wr_sites += 1
        else:
            rd_sites += 1
        if s.get("impact_tier") == "likely-ptxas-fused":
            total_wf += _first_present_int(s, ("total_wavefronts",), 1)
            continue
        way = int(s.get("max_way", 1) or 1)
        hot = bool(s.get("in_loop", False))
        ex = _first_present_int(
            s,
            ("excess_wavefronts", "extra_wavefronts", "stall_cycles", "excess_stall_cycles"),
            max(0, way - 1),
        )
        total_wf += _first_present_int(s, ("total_wavefronts",), 1 + ex)
        if way > 1 or ex > 0:
            if is_st:
                wr_conf += 1
                wr_max = max(wr_max, way)
                wr_excess += ex
                if hot:
                    wr_hot += 1
            else:
                rd_conf += 1
                rd_max = max(rd_max, way)
                rd_excess += ex
                if hot:
                    rd_hot += 1
    return {
        "rd_sites": rd_sites,
        "wr_sites": wr_sites,
        "rd_conflicts": rd_conf,
        "wr_conflicts": wr_conf,
        "rd_hot": rd_hot,
        "wr_hot": wr_hot,
        "rd_max_way": rd_max,
        "wr_max_way": wr_max,
        "rd_excess": rd_excess,
        "wr_excess": wr_excess,
        "total_sites": int(k.get("smem_sites_total") or k.get("lds_sites_total") or len(reports)),
        "computed_wf": total_wf,
    }


def _compare_ttgir_reports(before_doc: Dict[str, Any], after_doc: Dict[str, Any]) -> Dict[str, Any]:
    def _summarize(doc: Dict[str, Any]) -> Dict[str, Any]:
        allocs = [a for a in (doc.get("shared_allocs") or []) if isinstance(a, dict)]
        confs = sum(
            1 for a in allocs
            if a.get("bank_conflict_free") is False or a.get("valid") is False or int(a.get("max_way", 1) or 1) > 1
        )
        stalls = sum(int(a.get("stall_metric", 0) or 0) for a in allocs)
        tmem_bad = sum(1 for t in (doc.get("tmem_allocs") or []) if isinstance(t, dict) and t.get("valid") is False)
        errs = [str(e) for e in (doc.get("errors") or [])]
        return {"allocs": len(allocs), "conflicts": confs, "stalls": stalls, "tmem_bad": tmem_bad, "errors": errs}

    b = _summarize(before_doc)
    a = _summarize(after_doc)
    regressions: List[str] = []
    if a["conflicts"] > b["conflicts"] or a["stalls"] > b["stalls"]:
        regressions.append(
            f"[TTGIR CONFLICT REGRESSION] conflicts {b['conflicts']}->{a['conflicts']}, stalls {b['stalls']}->{a['stalls']}"
        )
    if a["tmem_bad"] > b["tmem_bad"]:
        regressions.append(f"[TMEM REGRESSION] invalid TMEM allocs {b['tmem_bad']}->{a['tmem_bad']}")
    new_errs = [e for e in a["errors"] if e not in b["errors"]]
    for e in new_errs:
        regressions.append(f"[NEW ERROR] <ttgir>: {e}")

    if regressions:
        status = "CONFLICT_REGRESSION" if (a["conflicts"] > b["conflicts"] or a["stalls"] > b["stalls"]) else "ERROR_REGRESSION"
    elif a["conflicts"] < b["conflicts"] or a["stalls"] < b["stalls"] or a["tmem_bad"] < b["tmem_bad"] or len(a["errors"]) < len(b["errors"]):
        status = "IMPROVED"
    else:
        status = "UNCHANGED"

    return {
        "passed": len(regressions) == 0,
        "isa": "ttgir",
        "dropped_kernels": [],
        "regressions": regressions,
        "kernels": [{
            "kernel": "<ttgir>",
            "status": status,
            "before_conflicts": b["conflicts"],
            "after_conflicts": a["conflicts"],
            "before_wavefronts": b["stalls"],
            "after_wavefronts": a["stalls"],
            "wavefront_delta": a["stalls"] - b["stalls"],
            "before_ops": {"b32": 0, "b64": 0, "b128": 0},
            "after_ops": {"b32": 0, "b64": 0, "b128": 0},
            "vectorization_regression": False,
            "wavefront_regression": a["stalls"] > b["stalls"],
            "load_regression": False,
            "store_regression": False,
            "spill_regression": False,
            "new_errors": new_errs,
        }],
    }


def _is_ttgir_doc(doc: Dict[str, Any]) -> bool:
    return doc.get("isa") == "ttgir" or ("shared_allocs" in doc and "kernels" not in doc)


_NUMERIC_GUARDRAIL_KEYS = (
    ("hot_numeric_slowpaths", "slowpath"),
    ("hot_accidental_fp64", "fp64"),
    ("hot_int_div", "int_div"),
    ("hot_fp16_scalar_ops", "fp16_devec"),
)


def _extract_numeric_guardrails(k: Dict[str, Any]) -> Dict[str, int]:
    """Extract hot-loop numeric lowering guardrail counters across PTX, SASS, and AMDGPU JSON."""
    st = k.get("stats") if isinstance(k.get("stats"), dict) else {}
    out: Dict[str, int] = {}
    for key, _label in _NUMERIC_GUARDRAIL_KEYS:
        val = k.get(key)
        if val is None:
            val = st.get(key, 0)
        out[key] = int(val or 0)
    return out


def _fmt_numeric_delta(b_num: Dict[str, int], a_num: Dict[str, int]) -> str:
    parts = []
    for key, label in _NUMERIC_GUARDRAIL_KEYS:
        bv, av = b_num.get(key, 0), a_num.get(key, 0)
        if bv or av:
            parts.append(f"{label} {bv}->{av}")
    return ", ".join(parts)


def compare_ptx_reports(before_doc: Dict[str, Any], after_doc: Dict[str, Any]) -> Dict[str, Any]:
    """Compare two TileCert JSON reports (PTX, AMDGPU, or TTGIR) before vs after a kernel patch
    for separate load/store bank-conflict regressions, vectorization splits, register spills,
    new safety/descriptor errors, and dropped kernels."""
    b_ttgir = _is_ttgir_doc(before_doc)
    a_ttgir = _is_ttgir_doc(after_doc)
    if b_ttgir != a_ttgir:
        return {
            "passed": False,
            "dropped_kernels": [],
            "regressions": [
                "[ISA MISMATCH] cannot compare a TTGIR report against a PTX/AMDGPU kernel report"
            ],
            "kernels": [],
        }
    if b_ttgir and a_ttgir:
        return _compare_ttgir_reports(before_doc, after_doc)

    b_kernels = [k for k in (before_doc.get("kernels") or []) if isinstance(k, dict)]
    a_kernels = [k for k in (after_doc.get("kernels") or []) if isinstance(k, dict)]
    a_by_name = {str(k.get("name", "")): k for k in a_kernels}
    b_names = {str(k.get("name", "")) for k in b_kernels}

    pairs: List[Tuple[str, Dict[str, Any], Dict[str, Any]]] = []
    dropped_kernels: List[str] = []
    matched_after: set[str] = set()
    for bk in b_kernels:
        nm = str(bk.get("name", "<kernel>"))
        if nm in a_by_name:
            pairs.append((nm, bk, a_by_name[nm]))
            matched_after.add(nm)
        else:
            dropped_kernels.append(nm)
    # Single-kernel fallback when before/after use different symbol names
    if not pairs and len(b_kernels) == 1 and len(a_kernels) == 1:
        nm = f"{b_kernels[0].get('name', '<before>')} -> {a_kernels[0].get('name', '<after>')}"
        pairs.append((nm, b_kernels[0], a_kernels[0]))
        matched_after.add(str(a_kernels[0].get("name", "")))
        dropped_kernels = []

    results: List[Dict[str, Any]] = []
    regressions: List[str] = []
    for dk in dropped_kernels:
        regressions.append(f"[DROPPED KERNEL] {dk} disappeared after patch")

    any_regression = bool(dropped_kernels)
    for ak in a_kernels:
        anm = str(ak.get("name", "<kernel>"))
        if anm in matched_after or anm in b_names:
            continue
        am_new = _extract_rw_metrics(ak)
        new_k_errs = [str(e) for e in (ak.get("errors") or [])]
        new_k_conf = int(ak.get("smem_sites_bank_conflicts", ak.get("lds_sites_bank_conflicts", am_new["rd_conflicts"] + am_new["wr_conflicts"])))
        if new_k_errs:
            any_regression = True
            for e in new_k_errs:
                regressions.append(f"[ADDED KERNEL ERROR] {anm}: {e}")
        if new_k_conf > 0:
            any_regression = True
            regressions.append(f"[ADDED KERNEL CONFLICT] {anm}: new kernel has {new_k_conf} bank conflict(s)")
    for nm, bk, ak in pairs:
        bm = _extract_rw_metrics(bk)
        am = _extract_rw_metrics(ak)

        b_conf = int(bk.get("smem_sites_bank_conflicts", bk.get("lds_sites_bank_conflicts", bm["rd_conflicts"] + bm["wr_conflicts"])))
        a_conf = int(ak.get("smem_sites_bank_conflicts", ak.get("lds_sites_bank_conflicts", am["rd_conflicts"] + am["wr_conflicts"])))
        b_wf = int(bk.get("total_smem_wavefronts", bk.get("total_lds_wavefronts", bm["computed_wf"])))
        a_wf = int(ak.get("total_smem_wavefronts", ak.get("total_lds_wavefronts", am["computed_wf"])))
        b_b32 = int(bk.get("smem_ops_b32", 0))
        a_b32 = int(ak.get("smem_ops_b32", 0))
        b_b64 = int(bk.get("smem_ops_b64", 0))
        a_b64 = int(ak.get("smem_ops_b64", 0))
        b_b128 = int(bk.get("smem_ops_b128", 0))
        a_b128 = int(ak.get("smem_ops_b128", 0))
        b_vec = b_b64 + b_b128
        a_vec = a_b64 + a_b128
        b_spills = int(bk.get("local_spill_ops") or bk.get("scratch_ops") or 0)
        a_spills = int(ak.get("local_spill_ops") or ak.get("scratch_ops") or 0)
        b_num = _extract_numeric_guardrails(bk)
        a_num = _extract_numeric_guardrails(ak)
        num_reg_fields = [
            (label, b_num[key], a_num[key])
            for key, label in _NUMERIC_GUARDRAIL_KEYS
            if a_num[key] > b_num[key]
        ]
        num_reg = bool(num_reg_fields)
        num_improved = any(a_num[key] < b_num[key] for key, _ in _NUMERIC_GUARDRAIL_KEYS)

        # Also check SASS histograms when available on both reports
        b_sass = bk.get("sass_smem_ops") or bk.get("stats")
        a_sass = ak.get("sass_smem_ops") or ak.get("stats")
        b_sass = b_sass if isinstance(b_sass, dict) else None
        a_sass = a_sass if isinstance(a_sass, dict) else None
        sass_vec_regressed = False
        sass_global_vec_regressed = False
        if b_sass and a_sass:
            b_sv = int(b_sass.get("lds_64", 0)) + int(b_sass.get("lds_128", 0)) + int(b_sass.get("sts_64", 0)) + int(b_sass.get("sts_128", 0))
            a_sv = int(a_sass.get("lds_64", 0)) + int(a_sass.get("lds_128", 0)) + int(a_sass.get("sts_64", 0)) + int(a_sass.get("sts_128", 0))
            b_s32 = int(b_sass.get("lds_32", 0)) + int(b_sass.get("sts_32", 0))
            a_s32 = int(a_sass.get("lds_32", 0)) + int(a_sass.get("sts_32", 0))
            sass_vec_regressed = (a_sv < b_sv) and (a_s32 > b_s32)
            b_gv = int(b_sass.get("ldg_64", 0)) + int(b_sass.get("ldg_128", 0)) + int(b_sass.get("stg_64", 0)) + int(b_sass.get("stg_128", 0))
            a_gv = int(a_sass.get("ldg_64", 0)) + int(a_sass.get("ldg_128", 0)) + int(a_sass.get("stg_64", 0)) + int(a_sass.get("stg_128", 0))
            b_gn = int(b_sass.get("ldg_narrow", 0)) + int(b_sass.get("stg_narrow", 0)) + int(b_sass.get("ldg_32", 0)) + int(b_sass.get("stg_32", 0))
            a_gn = int(a_sass.get("ldg_narrow", 0)) + int(a_sass.get("stg_narrow", 0)) + int(a_sass.get("ldg_32", 0)) + int(a_sass.get("stg_32", 0))
            sass_global_vec_regressed = (a_gv < b_gv) and (a_gn > b_gn)

        b_gdevec = int(bk.get("global_devec_bursts", 0))
        a_gdevec = int(ak.get("global_devec_bursts", 0))
        global_devec_reg = (a_gdevec > b_gdevec) or sass_global_vec_regressed

        vec_regressed = sass_vec_regressed or (
            (a_vec < b_vec) and (a_b32 > b_b32) and (a_wf >= b_wf)
        ) or (
            b_b128 > 0 and a_b128 < b_b128 and am["total_sites"] > bm["total_sites"]
            and (a_b32 > b_b32 or a_wf >= b_wf)
        ) or (
            b_b64 > 0 and a_b64 < b_b64 and a_b128 <= b_b128 and am["total_sites"] > bm["total_sites"]
            and (a_b32 > b_b32 or a_wf >= b_wf)
        )

        rd_improved = (am["rd_excess"] < bm["rd_excess"]) or (am["rd_max_way"] < bm["rd_max_way"])
        wr_improved = (am["wr_excess"] < bm["wr_excess"]) or (am["wr_max_way"] < bm["wr_max_way"])
        rd_reg = (
            am["rd_max_way"] > bm["rd_max_way"]
            or am["rd_excess"] > bm["rd_excess"]
            or am["rd_hot"] > bm["rd_hot"]
        )
        wr_reg = (
            am["wr_max_way"] > bm["wr_max_way"]
            or am["wr_excess"] > bm["wr_excess"]
            or am["wr_hot"] > bm["wr_hot"]
        )
        spill_reg = a_spills > b_spills
        wf_regressed = a_wf > b_wf
        conf_regressed = a_conf > b_conf

        b_errs = [str(e) for e in (bk.get("errors") or [])]
        a_errs = [str(e) for e in (ak.get("errors") or [])]
        new_errs = [e for e in a_errs if e not in b_errs]

        b_psites = bk.get("parametric_sites") or []
        a_psites = ak.get("parametric_sites") or []
        b_param_always_conf = sum(1 for p in b_psites if _is_parametric_always_conflict(p))
        a_param_always_conf = sum(1 for p in a_psites if _is_parametric_always_conflict(p))
        b_param_worst_way = max((int(p.get("worst_way", 1)) for p in b_psites), default=1)
        a_param_worst_way = max((int(p.get("worst_way", 1)) for p in a_psites), default=1)
        param_reg = (a_param_always_conf > b_param_always_conf) or (
            bool(b_psites) and a_param_worst_way > b_param_worst_way
        )
        param_improved = bool(b_psites) and (
            a_param_always_conf < b_param_always_conf or a_param_worst_way < b_param_worst_way
        )

        if vec_regressed:
            regressions.append(
                f"[VECTORIZATION REGRESSION] {nm}: ops(b32/b64/b128) {b_b32}/{b_b64}/{b_b128} -> {a_b32}/{a_b64}/{a_b128}"
            )
        if global_devec_reg:
            regressions.append(
                f"[GLOBAL DE-VECTORIZATION REGRESSION] {nm}: global devec bursts {b_gdevec}->{a_gdevec}"
            )
        if wr_reg:
            trap = " (2-sided buffer trap: loads improved while stores regressed)" if rd_improved else ""
            regressions.append(
                f"[STORE REGRESSION] {nm}: WR max {bm['wr_max_way']}w->{am['wr_max_way']}w, "
                f"hot {bm['wr_hot']}->{am['wr_hot']}, excess {bm['wr_excess']}->{am['wr_excess']}{trap}"
            )
        if rd_reg:
            trap = " (stores improved while loads regressed)" if wr_improved else ""
            regressions.append(
                f"[LOAD REGRESSION] {nm}: RD max {bm['rd_max_way']}w->{am['rd_max_way']}w, "
                f"hot {bm['rd_hot']}->{am['rd_hot']}, excess {bm['rd_excess']}->{am['rd_excess']}{trap}"
            )
        if spill_reg:
            regressions.append(f"[SPILL REGRESSION] {nm}: local spill ops {b_spills}->{a_spills}")
        for label, bv, av in num_reg_fields:
            regressions.append(f"[NUMERIC REGRESSION] {nm}: {label} {bv}->{av}")
        for e in new_errs:
            regressions.append(f"[NEW ERROR] {nm}: {e}")
        if wf_regressed and not (vec_regressed or rd_reg or wr_reg):
            regressions.append(f"[WAVEFRONT REGRESSION] {nm}: wavefronts {b_wf}->{a_wf}")
        if conf_regressed and not (rd_reg or wr_reg):
            regressions.append(f"[CONFLICT REGRESSION] {nm}: conflicts {b_conf}->{a_conf}")
        if param_reg:
            regressions.append(
                f"[PARAMETRIC REGRESSION] {nm}: parametric always_conflict {b_param_always_conf}->{a_param_always_conf}, "
                f"worst_way {b_param_worst_way}w->{a_param_worst_way}w"
            )

        if vec_regressed:
            status = "VECTORIZATION_REGRESSION"
            any_regression = True
        elif global_devec_reg:
            status = "GLOBAL_DEVEC_REGRESSION"
            any_regression = True
        elif wr_reg:
            status = "STORE_REGRESSION"
            any_regression = True
        elif rd_reg:
            status = "LOAD_REGRESSION"
            any_regression = True
        elif spill_reg:
            status = "SPILL_REGRESSION"
            any_regression = True
        elif num_reg:
            status = "NUMERIC_REGRESSION"
            any_regression = True
        elif new_errs:
            status = "ERROR_REGRESSION"
            any_regression = True
        elif param_reg:
            status = "PARAMETRIC_REGRESSION"
            any_regression = True
        elif wf_regressed:
            status = "WAVEFRONT_REGRESSION"
            any_regression = True
        elif conf_regressed:
            status = "CONFLICT_REGRESSION"
            any_regression = True
        elif a_wf < b_wf or a_conf < b_conf or rd_improved or wr_improved or param_improved or num_improved:
            status = "IMPROVED"
        else:
            status = "UNCHANGED"

        results.append({
            "kernel": nm,
            "status": status,
            "before_parametric_sites": len(b_psites),
            "after_parametric_sites": len(a_psites),
            "before_conflicts": b_conf,
            "after_conflicts": a_conf,
            "before_wavefronts": b_wf,
            "after_wavefronts": a_wf,
            "wavefront_delta": a_wf - b_wf,
            "before_ops": {"b32": b_b32, "b64": b_b64, "b128": b_b128},
            "after_ops": {"b32": a_b32, "b64": a_b64, "b128": a_b128},
            "before_rd": {"max_way": bm["rd_max_way"], "excess": bm["rd_excess"], "hot": bm["rd_hot"], "conflicts": bm["rd_conflicts"]},
            "after_rd": {"max_way": am["rd_max_way"], "excess": am["rd_excess"], "hot": am["rd_hot"], "conflicts": am["rd_conflicts"]},
            "before_wr": {"max_way": bm["wr_max_way"], "excess": bm["wr_excess"], "hot": bm["wr_hot"], "conflicts": bm["wr_conflicts"]},
            "after_wr": {"max_way": am["wr_max_way"], "excess": am["wr_excess"], "hot": am["wr_hot"], "conflicts": am["wr_conflicts"]},
            "before_spills": b_spills,
            "after_spills": a_spills,
            "before_numeric": b_num,
            "after_numeric": a_num,
            "new_errors": new_errs,
            "vectorization_regression": vec_regressed,
            "global_devectorization_regression": global_devec_reg,
            "wavefront_regression": wf_regressed,
            "load_regression": rd_reg,
            "store_regression": wr_reg,
            "spill_regression": spill_reg,
            "numeric_regression": num_reg,
            "parametric_regression": param_reg,
        })

    return {
        "passed": not any_regression,
        "dropped_kernels": dropped_kernels,
        "regressions": regressions,
        "kernels": results,
    }


compare_audit_reports = compare_ptx_reports


def _audit_single_for_compare(
    fpath: str,
    arch: str,
    lean_cli: str,
    tmpdir: str,
    tag: str,
    *,
    first_party_only: bool = False,
    includes: Optional[List[str]] = None,
    defines: Optional[List[str]] = None,
) -> Tuple[Optional[Dict[str, Any]], Optional[str]]:
    if not os.path.isfile(fpath):
        return None, f"file not found: {fpath}"
    low = fpath.lower()
    if low.endswith(".json"):
        try:
            doc = json.loads(Path(fpath).read_text(encoding="utf-8"))
            if isinstance(doc, dict) and ("kernels" in doc or "shared_allocs" in doc):
                return doc, None
            if isinstance(doc, dict) and isinstance(doc.get("files"), list) and doc["files"]:
                return doc["files"][0], None
            return None, f"unrecognized JSON audit report: {fpath}"
        except Exception as exc:
            return None, f"failed to read JSON {fpath}: {exc}"

    subcmd = "audit-ptx"
    artifact = fpath
    eff_arch = arch
    sass_ops: Optional[Dict[str, Dict[str, int]]] = None
    if low.endswith(".cu"):
        artifact = os.path.join(tmpdir, f"{tag}_{Path(fpath).stem}.ptx")
        ok, eff_arch, err = compile_cu_to_ptx(
            fpath, artifact, arch=arch, includes=includes or [], defines=defines or []
        )
        if not ok:
            return None, f"CUDA->PTX failed for {fpath}: {err}"
    elif low.endswith(".hip"):
        subcmd = "audit-amdgpu"
        artifact = os.path.join(tmpdir, f"{tag}_{Path(fpath).stem}.s")
        ok, eff_arch, err = compile_hip_to_asm(
            fpath, artifact, arch=arch, includes=includes or [], defines=defines or []
        )
        if not ok:
            return None, f"HIP->AMDGPU failed for {fpath}: {err}"
    elif low.endswith(".sass"):
        subcmd = "audit-sass"
    elif low.endswith((".s", ".amdgcn")):
        subcmd = "audit-amdgpu"
    elif low.endswith(".ttgir"):
        subcmd = "audit-ttgir"
    elif low.endswith(NVIDIA_BIN_EXTS) or ".so." in low or low.endswith(AMD_BIN_EXTS):
        jobs, err = _unpack_binary(fpath, tmpdir, 0 if tag == "before" else 1, arch)
        if not low.endswith(AMD_BIN_EXTS):
            sass_ops = _extract_sass_smem_ops(fpath)
        if err or not jobs:
            return None, err or f"no device IR found in binary {fpath}"
        subcmd, artifact, eff_arch = jobs[0]
    elif low.endswith(".ptx"):
        if eff_arch == "auto":
            eff_arch = _detect_ptx_arch(Path(fpath).read_text(errors="replace"))
    else:
        return None, f"unsupported file type for diff: {fpath}"

    rc, j_obj, _, stderr_txt = _run_lean_audit(
        lean_cli, subcmd, artifact,
        arch=None if eff_arch == "auto" else eff_arch,
        suggest_fix=False, hot_only=False, strict=False,
        assumes=[], cert_path=None, want_sarif=False,
        first_party_only=first_party_only,
    )
    if j_obj is None:
        return None, f"tilecert-lean exited {rc}: {stderr_txt}"
    if sass_ops:
        j_obj["sass_smem_ops"] = sass_ops
        for k in j_obj.get("kernels") or []:
            if isinstance(k, dict) and k.get("name") in sass_ops:
                k["sass_smem_ops"] = sass_ops[k["name"]]
    return j_obj, None


def cmd_diff(argv: List[str]) -> int:
    p = argparse.ArgumentParser(
        prog="tilecert diff",
        description="Compare before/after PTX, AMDGPU .s, TTGIR, .cu/.hip, binaries, or audit JSON for load/store bank conflicts, vectorization splits, spills, and safety regressions.",
    )
    p.add_argument("before", help="Baseline .ptx, .s, .ttgir, .cu, .hip, .cubin, .hsaco, or audit JSON")
    p.add_argument("after", help="Patched .ptx, .s, .ttgir, .cu, .hip, .cubin, .hsaco, or audit JSON")
    p.add_argument("--arch", default="auto", help="Target arch (auto, sm_80, sm_90a, sm_100a, sm_120, gfx942, gfx950)")
    p.add_argument("-I", "--include", action="append", default=[], help="Include directory for .cu/.hip compilation")
    p.add_argument("-D", "--define", action="append", default=[], help="Preprocessor macro for .cu/.hip compilation")
    p.add_argument("--first-party-only", action="store_true", help="Skip third-party library headers (CUB/Thrust/rocPRIM) during audit")
    g_fmt = p.add_mutually_exclusive_group()
    g_fmt.add_argument("--json", dest="json_out", action="store_true", help="Print comparison report as JSON")
    g_fmt.add_argument("--markdown", action="store_true", help="Print comparison report as a Markdown table")
    args = p.parse_args(argv)

    lean_cli = _find_lean_cli()
    if not lean_cli and not (args.before.lower().endswith(".json") and args.after.lower().endswith(".json")):
        print(_lean_cli_missing_msg(), file=sys.stderr)
        return 2

    with tempfile.TemporaryDirectory(prefix="tilecert_cmp_") as tmpdir:
        b_doc, b_err = _audit_single_for_compare(
            args.before, args.arch, lean_cli or "", tmpdir, "before",
            first_party_only=args.first_party_only, includes=args.include, defines=args.define,
        )
        if b_doc is None:
            print(f"ERROR: {b_err}", file=sys.stderr)
            return 2
        a_doc, a_err = _audit_single_for_compare(
            args.after, args.arch, lean_cli or "", tmpdir, "after",
            first_party_only=args.first_party_only, includes=args.include, defines=args.define,
        )
        if a_doc is None:
            print(f"ERROR: {a_err}", file=sys.stderr)
            return 2

    report = compare_ptx_reports(b_doc, a_doc)
    if args.json_out:
        print(json.dumps(report, indent=2))
    elif args.markdown:
        has_numeric = any(
            any((k.get("before_numeric") or {}).values()) or any((k.get("after_numeric") or {}).values())
            for k in report["kernels"]
        )
        if has_numeric:
            print("| Kernel | Status | Wavefronts | RD Conflicts | WR Conflicts | Spills | Numeric | Ops (`b32/b64/b128`) |")
            print("|---|---|---:|---:|---:|---:|---|---|")
        else:
            print("| Kernel | Status | Wavefronts | RD Conflicts | WR Conflicts | Spills | Ops (`b32/b64/b128`) |")
            print("|---|---|---:|---:|---:|---:|---|")
        for k in report["kernels"]:
            bo, ao = k["before_ops"], k["after_ops"]
            rd = f"{k['before_rd']['max_way']}w→{k['after_rd']['max_way']}w" if "before_rd" in k else "—"
            wr = f"{k['before_wr']['max_way']}w→{k['after_wr']['max_way']}w" if "before_wr" in k else "—"
            sp = f"{k.get('before_spills', 0)}→{k.get('after_spills', 0)}"
            ops = f"`{bo['b32']}/{bo['b64']}/{bo['b128']}` → `{ao['b32']}/{ao['b64']}/{ao['b128']}`"
            if has_numeric:
                num_col = _fmt_numeric_delta(k.get("before_numeric") or {}, k.get("after_numeric") or {}) or "—"
                print(
                    f"| `{k['kernel']}` | {k['status']} | {k['before_wavefronts']}→{k['after_wavefronts']} ({k['wavefront_delta']:+d}) "
                    f"| {rd} | {wr} | {sp} | {num_col} | {ops} |"
                )
            else:
                print(
                    f"| `{k['kernel']}` | {k['status']} | {k['before_wavefronts']}→{k['after_wavefronts']} ({k['wavefront_delta']:+d}) "
                    f"| {rd} | {wr} | {sp} | {ops} |"
                )
        for reg in report.get("regressions") or []:
            print(f"\n- {reg}")
    else:
        for k in report["kernels"]:
            bo = k["before_ops"]
            ao = k["after_ops"]
            rw_sfx = ""
            if "before_rd" in k and "before_wr" in k:
                brd, ard = k["before_rd"], k["after_rd"]
                bwr, awr = k["before_wr"], k["after_wr"]
                rw_sfx = (
                    f" RD {brd['max_way']}w({brd['excess']})->{ard['max_way']}w({ard['excess']})"
                    f" WR {bwr['max_way']}w({bwr['excess']})->{awr['max_way']}w({awr['excess']})"
                )
            spill_sfx = ""
            if k.get("before_spills") or k.get("after_spills"):
                spill_sfx = f" spills {k['before_spills']}->{k['after_spills']}"
            num_delta = _fmt_numeric_delta(k.get("before_numeric") or {}, k.get("after_numeric") or {})
            num_sfx = f" numeric({num_delta})" if num_delta else ""
            print(
                f"[{k['status']}] {k['kernel']}: "
                f"wavefronts {k['before_wavefronts']}->{k['after_wavefronts']} ({k['wavefront_delta']:+d}) "
                f"conflicts {k['before_conflicts']}->{k['after_conflicts']}{rw_sfx}{spill_sfx}{num_sfx} "
                f"ops(b32/b64/b128) {bo['b32']}/{bo['b64']}/{bo['b128']} -> {ao['b32']}/{ao['b64']}/{ao['b128']}"
            )
        for reg in report.get("regressions") or []:
            print(f"  {reg}")
    return 0 if report["passed"] else 1


def _cmd_optimize(argv: List[str]) -> int:
    if not argv or argv[0] in ("-h", "--help"):
        print("Usage: tilecert optimize <flags>")
        print("  tilecert optimize --layout \"<expr>\" [--arch sm90|sm100] [--width <w>] [--out-hpp F] [--out-lean F]")
        print("  tilecert optimize --rows R --cols C --elem-bytes E [--arch sm80|sm90|sm100|cdna3|cdna4|cdna34|gfx942|gfx950] [--width <w>]")
        print("  tilecert optimize --ptx-expr \"<sexpr>\" [--arch sm90|sm100] [--width <w>] [--out-lean F]")
        print("  tilecert optimize --parametric --kind <pad|swizzle|gf2> [--arch sm90|cdna3|cdna4|cdna3And4] [--width b128] [--emit-cert F] [--out-hpp F]")
        return 0
    if "--parametric" in argv or _has_flag(argv, "--kind"):
        return _delegate_lean("optimize-parametric", [a for a in argv if a != "--parametric"])
    if any(_has_flag(argv, f) for f in ("--layout", "--ptx-expr", "--expr", "--rows", "--cols")):
        return _delegate_lean("optimize", _replace_flag(argv, "--ptx-expr", "--expr"))
    print("ERROR: `tilecert optimize` requires --layout, --rows/--cols, --ptx-expr, or --parametric --kind <pad|swizzle|gf2>", file=sys.stderr)
    return 2


def main(argv: Optional[List[str]] = None) -> int:
    argv = list(sys.argv[1:] if argv is None else argv)

    if argv and argv[0] in ("-V", "--version"):
        print(f"tilecert {__version__}")
        return 0
    if not argv or argv[0] in ("-h", "--help"):
        print(f"TileCert v{__version__} — Lean 4 GPU memory-layout, bank-conflict, spill & numeric verifier")
        print("\nUsage: tilecert <command> [options]")
        print("\nCore:")
        print("  audit     <files|dirs...>   Audit kernels, binaries & headers (.cu, .hip, .ptx, .sass, .s, .ttgir, .cubin, .so, .hsaco, .cuh)")
        print("  diff      <before> <after>  Compare two kernels or binaries for bank-conflict, spill, vectorization & numeric regressions")
        print("  layout    <flags>           Verify CuTe layouts, TMA/SF descriptors & parametric swizzles")
        print("  optimize  <flags>           Synthesize & prove bank-conflict-free swizzle/padding layouts + C++20 headers")
        print("\nIntegrations:")
        print("  triton    [opts] -- <cmd>   Trace, offline-compile, or audit Triton kernels (.ttgir + lowered PTX/AMDGPU)")
        print("  wrap      <nvcc|hipcc> --   Drop-in compiler interceptor for CMake/Ninja/Make builds")
        print("\nRun `tilecert <command> --help` for options, or `tilecert --version`.")
        return 0

    cmd, rest = argv[0], argv[1:]
    if cmd == "audit":
        return cmd_audit(rest)
    if cmd == "diff":
        return cmd_diff(rest)
    if cmd == "layout":
        return _cmd_layout(rest)
    if cmd == "optimize":
        return _cmd_optimize(rest)
    if cmd == "triton":
        return cmd_audit_triton(rest)
    if cmd == "wrap":
        return _cmd_wrap(rest)

    print(f"ERROR: unknown command '{cmd}' (run `tilecert --help`)", file=sys.stderr)
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
