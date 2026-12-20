"""Host compiler discovery, header shims, and CUDA/HIP compilation helpers."""

from __future__ import annotations

import glob
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

from tilecert.lean_runner import REPO_ROOT, _is_executable_file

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
    cands.extend(sorted(glob.glob(os.path.join(sys.prefix, f"lib/python*/site-packages/triton/backends/nvidia/bin/{tool}"))))
    cands.extend(sorted(glob.glob(os.path.join(REPO_ROOT, f".venv/lib/python*/site-packages/triton/backends/nvidia/bin/{tool}"))))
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


def _normalize_rocm_arch(arch: str) -> str:
    lo = arch.strip().lower()
    if lo in ("cdna3", "mi300", "mi300x", "mi325x"):
        return "gfx942"
    if lo in ("cdna4", "mi350", "mi350x", "mi355", "mi355x"):
        return "gfx950"
    return lo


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


def _read_head(path: str, max_bytes: int = 8192) -> str:
    """Read at most `max_bytes` from the start of a text file (avoids loading multi-MB PTX/SASS/ASM)."""
    try:
        with open(path, "rb") as fh:
            return fh.read(max_bytes).decode("utf-8", errors="replace")
    except OSError:
        return ""


def compile_ptx_to_sass(
    ptx_path: str,
    out_sass: str,
    arch: str = "auto",
) -> Tuple[bool, str, str]:
    """Assemble `.ptx` to `.cubin` with `ptxas` (CPU-only) and disassemble to SASS."""
    eff_arch = _detect_ptx_arch(_read_head(ptx_path, 8192)) if arch == "auto" else arch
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
        # If nvcc already failed above, fall back straight to clang++ instead of invoking nvcc twice.
        fb_compiler = "clang" if (nvcc_err and compiler == "auto") else compiler
        ok, ea, err = compile_cu_to_ptx(
            cu_path, tmp_ptx, eff_arch, fb_compiler, std, includes, defines, extra_flags,
        )
        if not ok:
            if nvcc_err:
                return False, ea, _format_compile_error(f"nvcc failed:\n{nvcc_err}\nclang++ fallback failed:\n{err}", "cuda")
            return False, ea, err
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


_CC_INDEX_CACHE: Dict[Tuple[str, int], Tuple[Dict[str, Dict[str, Any]], Dict[str, Dict[str, Any]]]] = {}


def _get_compile_commands_index(
    cc_path: str,
) -> Optional[Tuple[Dict[str, Dict[str, Any]], Dict[str, Dict[str, Any]]]]:
    try:
        cc_real = os.path.realpath(cc_path)
        mtime_ns = os.stat(cc_real).st_mtime_ns
    except OSError:
        return None
    key = (cc_real, mtime_ns)
    cached = _CC_INDEX_CACHE.get(key)
    if cached is not None:
        return cached
    try:
        entries = json.loads(Path(cc_real).read_text(encoding="utf-8"))
    except Exception:
        return None
    if not isinstance(entries, list):
        return None
    by_real: Dict[str, Dict[str, Any]] = {}
    by_base: Dict[str, Dict[str, Any]] = {}
    for ent in entries:
        if not isinstance(ent, dict):
            continue
        ef = str(ent.get("file", ""))
        edir = str(ent.get("directory", ""))
        cand = os.path.realpath(ef if os.path.isabs(ef) else os.path.join(edir, ef))
        if cand not in by_real:
            by_real[cand] = ent
        base = os.path.basename(ef)
        if base and base not in by_base:
            by_base[base] = ent
    res = (by_real, by_base)
    if len(_CC_INDEX_CACHE) > 16:
        _CC_INDEX_CACHE.clear()
    _CC_INDEX_CACHE[key] = res
    return res


def _load_compile_commands_flags(
    cc_path: Optional[str], target_file: str
) -> Tuple[List[str], List[str], Optional[str]]:
    """Extract (-I includes, -D defines, std) for `target_file` from a CMake compile_commands.json."""
    if not cc_path or not os.path.isfile(cc_path):
        return [], [], None
    import shlex
    idx = _get_compile_commands_index(cc_path)
    if idx is None:
        return [], [], None
    by_real, by_base = idx
    target_abs = os.path.realpath(target_file)
    matched = by_real.get(target_abs) or by_base.get(os.path.basename(target_file))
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
