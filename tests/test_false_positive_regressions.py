"""False-positive regression suite modeled on real-world clean CUDA/ROCm kernels.

Covers the three FusedRL audit bugs fixed after v0.5.0:
  1. Multi-warp SMEM write-tracking across `bar.sync` (`__syncthreads()`) for unmasked `%tid.x`.
  2. Exact CFG natural-loop detection (Cooper-Harvey-Kennedy dominator back-edges) instead of
     linear-PC backward-branch intervals across PTX, SASS, and AMDGPU.
  3. SASS abstract-interpreter soundness: per-lane definedness `defMask` in `setRegMasked`
     (no fabricated 0s on undefined lanes), `R2UR` scalar projection into `UR*`, and
     indeterminate-predicate handling in `SEL`/`USEL`.
"""

from __future__ import annotations

import json
import subprocess
from pathlib import Path

import pytest
from tilecert.toolchain import _find_tool, _nvcc_candidates

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_CLI = REPO_ROOT / ".lake" / "build" / "bin" / "tilecert-lean"


def _run_lean(args: list[str], stdin_text: str) -> subprocess.CompletedProcess:
    return subprocess.run(
        [str(LEAN_CLI), *args],
        input=stdin_text,
        text=True,
        capture_output=True,
        check=False,
    )


# ---------------------------------------------------------------------------
# Bug 1: Multi-warp SMEM write-tracking across bar.sync (__syncthreads())
# ---------------------------------------------------------------------------


def test_bug1_ptx_multiwarp_cta_reduction_no_false_uninit() -> None:
    """256-thread CTA reduction (`rmsnorm_gated_bwd_128_k` pattern): every thread writes
    `sh_dw[tid.x]`, calls `bar.sync 0`, then `tid.x < 16` reads `sh_dw[h * 16 + tid.x]`
    for `h = 0..15`. Must report 0 uninitialized SMEM reads with `.maxntid`, with
    `--assume ntid.x=256`, and even with no explicit `ntid.x` annotation."""
    base_ptx = """.version 8.5
.target sm_90a
.address_size 64
.visible .entry rmsnorm_reduce_256()
{HDR_DIRECTIVE}
{
    .shared .align 16 .b8 sh_pad[256];
    .shared .align 16 .b8 sh_dw[1024];
    .reg .pred %p<2>;
    .reg .u32 %tid, %off, %base, %addr, %raddr, %val;
    mov.u32 %tid, %tid.x;
    mov.u32 %base, sh_dw;
    shl.b32 %off, %tid, 2;
    add.u32 %addr, %base, %off;
    st.shared.u32 [%addr], %val;
    bar.sync 0;
    setp.ge.u32 %p1, %tid, 16;
    @%p1 bra DONE;
    // Read rows h=0 (offset +0), h=2 (+128, warp 1), h=15 (+960, warp 7)
    ld.shared.u32 %val, [%addr];
    add.u32 %raddr, %addr, 128;
    ld.shared.u32 %val, [%raddr];
    add.u32 %raddr, %addr, 960;
    ld.shared.u32 %val, [%raddr];
DONE:
    ret;
}
"""
    # 1. With `.maxntid 256, 1, 1`
    r_max = _run_lean(
        ["audit-ptx", "-", "--arch", "sm_90a", "--json"],
        base_ptx.replace("{HDR_DIRECTIVE}", ".maxntid 256, 1, 1"),
    )
    assert r_max.returncode == 0, r_max.stdout + r_max.stderr
    k_max = json.loads(r_max.stdout)["kernels"][0]
    assert k_max["smem_uninit_reads"] == 0, k_max
    assert k_max["errors"] == [], k_max

    # 2. With `--assume ntid.x=256` (no PTX directive)
    r_ass = _run_lean(
        ["audit-ptx", "-", "--arch", "sm_90a", "--assume", "ntid.x=256", "--json"],
        base_ptx.replace("{HDR_DIRECTIVE}", ""),
    )
    assert r_ass.returncode == 0, r_ass.stdout + r_ass.stderr
    k_ass = json.loads(r_ass.stdout)["kernels"][0]
    assert k_ass["smem_uninit_reads"] == 0, k_ass

    # 3. Even with NO `.maxntid` and NO `--assume`
    r_bare = _run_lean(
        ["audit-ptx", "-", "--arch", "sm_90a", "--json"],
        base_ptx.replace("{HDR_DIRECTIVE}", ""),
    )
    assert r_bare.returncode == 0, r_bare.stdout + r_bare.stderr
    k_bare = json.loads(r_bare.stdout)["kernels"][0]
    assert k_bare["smem_uninit_reads"] == 0, k_bare


def test_bug1_ptx_predicated_2warp_init_clean_and_still_catches_real_bug() -> None:
    """`chunk_prep_bf16_k` pattern: `if (ty == 0 && d < 64) sh_g[d] = gv; bar.sync 0;`
    followed by thread 0 reading `sh_g[0..63]`. Clean at `< 64`, still catches real bug at `< 48`."""
    def make_ptx(write_limit: int) -> str:
        return f""".version 8.5
.target sm_90a
.address_size 64
.visible .entry chunk_prep_2warp()
.maxntid 128, 4, 1
{{
    .shared .align 16 .b8 sh_g[256];
    .reg .pred %p<4>;
    .reg .u32 %tx, %ty, %off, %base, %addr, %val;
    mov.u32 %tx, %tid.x;
    mov.u32 %ty, %tid.y;
    setp.ne.u32 %p1, %ty, 0;
    setp.ge.u32 %p2, %tx, {write_limit};
    or.pred %p3, %p1, %p2;
    @%p3 bra AFTER_STORE;
    mov.u32 %base, sh_g;
    shl.b32 %off, %tx, 2;
    add.u32 %addr, %base, %off;
    st.shared.u32 [%addr], %val;
AFTER_STORE:
    bar.sync 0;
    setp.ne.u32 %p1, %tx, 0;
    @%p1 bra DONE;
    mov.u32 %base, sh_g;
    // Read sh_g[0] (offset 0) and sh_g[56] (offset 224, written by warp 1 when limit=64)
    ld.shared.u32 %val, [%base];
    add.u32 %addr, %base, 224;
    ld.shared.u32 %val, [%addr];
DONE:
    ret;
}}
"""

    # Clean: warps 0..1 write sh_g[0..63]
    r_ok = _run_lean(["audit-ptx", "-", "--arch", "sm_90a", "--json"], make_ptx(64))
    assert r_ok.returncode == 0, r_ok.stdout + r_ok.stderr
    k_ok = json.loads(r_ok.stdout)["kernels"][0]
    assert k_ok["smem_uninit_reads"] == 0, k_ok

    # Real bug: only threads 0..47 write, leaving sh_g[48..63] (including offset 224) uninitialized!
    r_bad = _run_lean(["audit-ptx", "-", "--arch", "sm_90a", "--json"], make_ptx(48))
    assert r_bad.returncode == 1, r_bad.stdout + r_bad.stderr
    k_bad = json.loads(r_bad.stdout)["kernels"][0]
    assert k_bad["smem_uninit_reads"] >= 1, k_bad


def test_bug1_ptx_2warp_loop_2d_tile_no_false_uninit() -> None:
    """`chunk_mask_and_invert_bf16_k` pattern: 64-thread block fills `sh_A[i * 64 + tid.x]`
    in a 64-step loop, calls `bar.sync 0`, then reads column `m = 40` (written by warp 1)."""
    ptx = """.version 8.5
.target sm_90a
.address_size 64
.visible .entry tile_64x64_2warp()
{
    .shared .align 16 .b8 sh_A[16384];
    .reg .pred %p<2>;
    .reg .u32 %tx, %i, %row, %idx, %off, %base, %addr, %val;
    mov.u32 %tx, %tid.x;
    mov.u32 %base, sh_A;
    mov.u32 %i, 0;
LOOP:
    shl.b32 %row, %i, 6;
    add.u32 %idx, %row, %tx;
    shl.b32 %off, %idx, 2;
    add.u32 %addr, %base, %off;
    st.shared.u32 [%addr], %val;
    add.u32 %i, %i, 1;
    setp.lt.u32 %p1, %i, 64;
    @%p1 bra LOOP;
    bar.sync 0;
    // Read sh_A[1 * 64 + 40] = offset 416 (column 40 was written by warp 1)
    add.u32 %addr, %base, 416;
    ld.shared.u32 %val, [%addr];
    ret;
}
"""
    r = _run_lean(["audit-ptx", "-", "--arch", "sm_90a", "--json"], ptx)
    assert r.returncode == 0, r.stdout + r.stderr
    k = json.loads(r.stdout)["kernels"][0]
    assert k["smem_uninit_reads"] == 0, k


# ---------------------------------------------------------------------------
# Bug 2: Exact CFG natural-loop detection across PTX, SASS, and AMDGPU
# ---------------------------------------------------------------------------


def test_bug2_ptx_cold_upward_jump_over_preheader_not_hot_int_div() -> None:
    """`chunked_rl_loss_bwd_k` CFG shape: a cold branch jumps upward unconditionally to an
    earlier shared merge block (`MERGE < PREHEADER < LOOP < COLD`). A `div.u32` in the loop
    preheader must NOT be flagged as `HOT-INT-DIV`, while one inside the real loop MUST be."""
    ptx_clean = """.version 8.5
.target sm_90a
.address_size 64
.visible .entry preheader_div_kernel(.param .u32 p_n, .param .u32 p_flag) {
    .reg .pred %p<3>;
    .reg .u32 %r<10>;
    ld.param.u32 %r1, [p_n];
    ld.param.u32 %r2, [p_flag];
    setp.eq.u32 %p1, %r2, 0;
    @%p1 bra COLD_PATH;
    bra.uni PREHEADER;
MERGE_EXIT:
    ret;
PREHEADER:
    // One-time nvcc unroll trip-count division in loop preheader (NOT in any CFG cycle!)
    div.u32 %r3, %r1, %ntid.x;
    mov.u32 %r4, 0;
REAL_LOOP:
    add.u32 %r4, %r4, 1;
    setp.lt.u32 %p2, %r4, %r3;
    @%p2 bra REAL_LOOP;
    bra.uni MERGE_EXIT;
COLD_PATH:
    // Unconditional upward jump to MERGE_EXIT spans PREHEADER in linear PC order
    add.u32 %r5, %r1, 1;
    bra.uni MERGE_EXIT;
}
"""
    r_ok = _run_lean(["audit-ptx", "-", "--arch", "sm_90a", "--lint", "--json"], ptx_clean)
    assert r_ok.returncode == 0, r_ok.stdout + r_ok.stderr
    k_ok = json.loads(r_ok.stdout)["kernels"][0]
    assert k_ok["hot_int_div"] == 0, k_ok
    assert not any("HOT-INT-DIV" in w for w in k_ok["warnings"]), k_ok

    # Moving the div.u32 inside REAL_LOOP MUST still be flagged
    ptx_hot = ptx_clean.replace("REAL_LOOP:\n", "REAL_LOOP:\n    div.u32 %r6, %r4, 7;\n")
    r_hot = _run_lean(["audit-ptx", "-", "--arch", "sm_90a", "--lint", "--json"], ptx_hot)
    assert r_hot.returncode == 0, r_hot.stdout + r_hot.stderr
    k_hot = json.loads(r_hot.stdout)["kernels"][0]
    assert k_hot["hot_int_div"] == 1, k_hot
    assert any("HOT-INT-DIV" in w for w in k_hot["warnings"]), k_hot


def test_bug2_sass_cold_upward_jump_over_preheader_not_hot_int_div() -> None:
    """SASS equivalent of `chunked_rl_loss_bwd_k`: emulated int div (`I2F` + `MUFU.RCP` + `F2I`)
    in a preheader skipped over by a cold upward `BRA` to a merge block is NOT hot."""
    sass_clean = """arch = sm_120
		Function : sass_preheader_div
        /*0000*/  ISETP.EQ.AND P0, PT, R2, RZ, PT ;
        /*0010*/  @P0 BRA 0x00c0 ;
        /*0020*/  BRA 0x0040 ;
        /*0030*/  EXIT ;
        /*0040*/  I2F.RP R4, R3 ;
        /*0050*/  MUFU.RCP R5, R4 ;
        /*0060*/  F2I.TRUNC R6, R5 ;
        /*0070*/  MOV R7, RZ ;
        /*0080*/  IADD3 R7, R7, 0x1, RZ ;
        /*0090*/  ISETP.LT.AND P1, PT, R7, R6, PT ;
        /*00a0*/  @P1 BRA 0x0080 ;
        /*00b0*/  BRA 0x0030 ;
        /*00c0*/  IADD3 R8, R2, 0x1, RZ ;
        /*00d0*/  BRA 0x0030 ;
"""
    r_ok = _run_lean(["audit-sass", "-", "--arch", "sm_120", "--lint", "--json"], sass_clean)
    assert r_ok.returncode == 0, r_ok.stdout + r_ok.stderr
    k_ok = json.loads(r_ok.stdout)["kernels"][0]
    assert k_ok["hot_int_div"] == 0, k_ok
    assert not any("HOT-INT-DIV" in w for w in k_ok["warnings"]), k_ok

    # Putting emulated int div inside the actual loop (0x0080..0x00a0) MUST still be flagged
    sass_hot = sass_clean.replace(
        "/*0080*/  IADD3 R7, R7, 0x1, RZ ;",
        "/*0080*/  I2F.RP R9, R7 ;\n        /*0084*/  MUFU.RCP R10, R9 ;\n        /*0088*/  F2I.TRUNC R11, R10 ;\n        /*008c*/  IADD3 R7, R7, 0x1, RZ ;",
    )
    r_hot = _run_lean(["audit-sass", "-", "--arch", "sm_120", "--lint", "--json"], sass_hot)
    assert r_hot.returncode == 0, r_hot.stdout + r_hot.stderr
    k_hot = json.loads(r_hot.stdout)["kernels"][0]
    assert k_hot["hot_int_div"] >= 1, k_hot


def test_bug2_amdgpu_cold_upward_jump_over_preheader_not_hot_int_div() -> None:
    """AMDGPU equivalent: emulated int div in a preheader skipped over by a cold upward
    unconditional `s_branch` to a merge block is NOT hot."""
    asm_clean = """.amdgcn_target "amdgcn-amd-amdhsa--gfx942"
.text
.globl amd_preheader_div
amd_preheader_div:
    s_cmp_eq_u32 s0, 0
    s_cbranch_scc1 .Lcold
    s_branch .Lpreheader
.Lmerge:
    s_endpgm
.Lpreheader:
    v_cvt_f32_u32_e32 v2, v1
    v_rcp_f32_e32 v3, v2
    v_cvt_u32_f32_e32 v4, v3
.Lloop:
    s_add_u32 s1, s1, 1
    s_cmp_lt_u32 s1, 16
    s_cbranch_scc1 .Lloop
    s_branch .Lmerge
.Lcold:
    s_add_u32 s2, s2, 1
    s_branch .Lmerge
.amdhsa_kernel amd_preheader_div
    .amdhsa_group_segment_fixed_size 0
.end_amdhsa_kernel
"""
    r_ok = _run_lean(["audit-amdgpu", "-", "--arch", "gfx942", "--lint", "--json"], asm_clean)
    assert r_ok.returncode == 0, r_ok.stdout + r_ok.stderr
    k_ok = json.loads(r_ok.stdout)["kernels"][0]
    assert k_ok["hot_int_div"] == 0, k_ok
    assert not any("HOT-INT-DIV" in w for w in k_ok["warnings"]), k_ok


# ---------------------------------------------------------------------------
# Bug 3: SASS abstract interpreter soundness (no phantom-zero maxWay=2)
# ---------------------------------------------------------------------------


def test_bug3_sass_no_phantom_zero_or_vec_in_ur_or_unknown_sel() -> None:
    """Verify the three SASS evaluator soundness fixes:
    1. `@P0 MOV R4, 0x400` on uninitialized `R4` followed by unpredicated `LDS [R4]` must NOT
       fabricate `0x0` on inactive lanes and report a false `maxWay=2` conflict.
    2. `R2UR UR4, R0` projects `R0` to a uniform scalar so `LDS [UR4 + 0x100]` is 1-way broadcast.
    3. `SEL R6, R7, R8, P3` with unknown `P3` drops to unresolved instead of forcing `P3=true`."""
    sass = """arch = sm_120
		Function : sass_scalar_bcast_soundness
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  ISETP.EQ.U32.AND P0, PT, R0, RZ, PT ;
        /*0020*/  @P0 MOV R4, 0x400 ;
        /*0030*/  LDS R5, [R4] ;
        /*0040*/  R2UR UR4, R0 ;
        /*0050*/  LDS R6, [UR4+0x100] ;
        /*0060*/  MOV R7, 0x100 ;
        /*0070*/  SHF.L.U32 R8, R0, 0x7, RZ ;
        /*0080*/  FSETP.GT.AND P3, PT, R10, R11, PT ;
        /*0090*/  SEL R9, R8, R7, P3 ;
        /*00a0*/  LDS R12, [R9] ;
        /*00b0*/  EXIT ;
"""
    r = _run_lean(["audit-sass", "-", "--arch", "sm_120", "--json"], sass)
    assert r.returncode == 0, r.stdout + r.stderr
    k = json.loads(r.stdout)["kernels"][0]
    assert k["conflict_sites"] == 0, k
    # PC 0x0050 (`LDS R6, [UR4+0x100]`) must resolve as 1-way broadcast
    site_50 = [s for s in k["sites"] if s["pc"] == 0x50]
    assert len(site_50) == 1 and site_50[0]["resolved"] is True and site_50[0]["max_way"] == 1, site_50
    # PC 0x0030 and 0x00a0 must honestly be unresolved (not false conflicts)
    site_30 = [s for s in k["sites"] if s["pc"] == 0x30]
    site_a0 = [s for s in k["sites"] if s["pc"] == 0xA0]
    assert len(site_30) == 1 and site_30[0]["resolved"] is False, site_30
    assert len(site_a0) == 1 and site_a0[0]["resolved"] is False, site_a0


# ---------------------------------------------------------------------------
# End-to-end real-nvcc clean-kernel false-positive gate
# ---------------------------------------------------------------------------


def test_real_nvcc_clean_multiwarp_kernels_zero_false_positives(tmp_path: Path) -> None:
    """Compile real CUDA C++ multi-warp kernels (CTA reduction + predicated 2-warp init +
    scalar __shared__ broadcast) with `nvcc` and assert 0 errors and 0 conflicts."""
    nvcc = _find_tool("TILECERT_REAL_NVCC", _nvcc_candidates())
    if not nvcc:
        pytest.skip("nvcc not installed")

    cu = tmp_path / "clean_multiwarp.cu"
    cu.write_text(
        """\
#include <cuda_runtime.h>

__global__ __launch_bounds__(256)
void clean_rmsnorm_bwd_256(const float* __restrict__ in, float* __restrict__ out) {
    __shared__ float sh_dw[256];
    int tid = threadIdx.x;
    sh_dw[tid] = in[blockIdx.x * 256 + tid];
    __syncthreads();
    if (tid < 16) {
        float acc = 0.0f;
        #pragma unroll
        for (int h = 0; h < 16; ++h) {
            acc += sh_dw[h * 16 + tid];
        }
        out[blockIdx.x * 16 + tid] = acc;
    }
}

__global__
void clean_chunk_prep_2warp(const float* __restrict__ in, float* __restrict__ out) {
    __shared__ float sh_g[64];
    int d = threadIdx.x;
    int ty = threadIdx.y;
    if (ty == 0 && d < 64) {
        sh_g[d] = in[blockIdx.x * 64 + d];
    }
    __syncthreads();
    if (ty == 0 && d == 0) {
        float acc = 0.0f;
        for (int i = 0; i < 64; ++i) {
            acc += sh_g[i];
        }
        out[blockIdx.x] = acc;
    }
}

__global__
void clean_rmsnorm_bwd_256_no_lb(const float* __restrict__ in, float* __restrict__ out) {
    __shared__ float sh_dw[256];
    int tid = threadIdx.x;
    sh_dw[tid] = in[blockIdx.x * 256 + tid];
    __syncthreads();
    if (tid < 16) {
        float acc = 0.0f;
        #pragma unroll
        for (int h = 0; h < 16; ++h) {
            acc += sh_dw[h * 16 + tid];
        }
        out[blockIdx.x * 16 + tid] = acc;
    }
}

__global__
void clean_tile_64x64_2warp(const float* __restrict__ in, float* __restrict__ out) {
    __shared__ float sh_A[64 * 64];
    int j = threadIdx.x;
    for (int i = 0; i < 64; ++i) {
        sh_A[i * 64 + j] = in[i * 64 + j];
    }
    __syncthreads();
    float acc = 0.0f;
    for (int m = 0; m < 64; ++m) {
        // Broadcast read across row 1 (matching chunk_mask_and_invert_bf16_k sh_A[i * 64 + m])
        acc += sh_A[64 + m] + sh_A[m * 64 + j];
    }
    out[j] = acc;
}

__global__
void clean_chunk_mask_and_invert_64(
    const float* __restrict__ A, float* __restrict__ out, int batch) {
    constexpr int C = 64;
    int b = blockIdx.x;
    int j = threadIdx.x;
    if (b >= batch || j >= C) return;
    __shared__ float sh_A[C * C];
    __shared__ float sh_T[C * C];
    for (int i = 0; i < C; ++i) {
        sh_A[i * C + j] = A[i * C + j];
        sh_T[i * C + j] = (j == i) ? 1.0f : 0.0f;
    }
    __syncthreads();
    for (int i = 1; i < C; ++i) {
        if (j < i) {
            float acc = 0.0f;
            for (int m = j; m < i; ++m) acc += sh_A[i * C + m] * sh_T[m * C + j];
            sh_T[i * C + j] = -acc;
        }
        __syncthreads();
    }
    out[j] = sh_T[63 * C + j];
}

__global__
void clean_scalar_bcast(const float* __restrict__ in, float* __restrict__ out, int n) {
    __shared__ float s_bcast;
    int tid = threadIdx.x;
    float acc = 0.0f;
    for (int i = 0; i < n; ++i) {
        if (tid == 0) s_bcast = in[i];
        __syncthreads();
        float s_ij = s_bcast;
        acc = fmaxf(acc, s_ij + (float)tid);
        __syncthreads();
    }
    out[tid] = acc;
}
""",
        encoding="utf-8",
    )
    from tilecert.cli import main as cli_main

    out_json = tmp_path / "report.json"
    rc = cli_main(["audit", str(cu), "--arch", "sm_90a", "--compiler", "nvcc", "--json", str(out_json)])
    assert rc == 0, f"expected clean pass on real nvcc multi-warp kernels (rc={rc})"
    doc = json.loads(out_json.read_text(encoding="utf-8"))
    kernels = [k for fdoc in doc.get("files", []) for k in fdoc.get("kernels", [])]
    assert len(kernels) == 6, f"expected 6 compiled kernels, got {len(kernels)}"
    for k in kernels:
        assert k.get("errors", []) == [], f"false error in {k['name']}: {k['errors']}"
        assert k.get("smem_uninit_reads", 0) == 0, f"false uninit in {k['name']}: {k}"
        assert k.get("smem_sites_conflicting", 0) == 0, f"false conflict in {k['name']}: {k}"
        assert k.get("hot_int_div", 0) == 0, f"false hot_int_div in {k['name']}: {k}"


def test_sass_nvdisasm_metadata_sections_no_phantom_sass_kernel(tmp_path: Path):
    """nvdisasm `.section .nv.info.*` / `.nv.constant0.*` metadata lines with `/*0000*/ .byte`
    must NOT create phantom `sass_kernel` entries."""
    sass = """\
\t.headerflags\t@"EF_CUDA_TEXMODE_UNIFIED EF_CUDA_64BIT_ADDRESS EF_CUDA_SM90"
\t.section\t.nv.info.real_k,"",@SHT_CUDA_INFO
\t/*0000*/ .byte 0x04, 0x01, 0x00, 0x00 ;
\t.section\t.nv.constant0.real_k,"a",@progbits
\t/*0000*/ .word 0x00000000 ;
\t.section\t.text.real_k,"ax",@progbits
\t/*0000*/ S2R R0, SR_TID.X ;
\t/*0010*/ LEA R1, R0, RZ, 0x2 ;
\t/*0020*/ LDS R2, [R1] ;
\t/*0030*/ EXIT ;
\t.section\t.nv.info,"",@SHT_CUDA_INFO
\t/*0000*/ .byte 0x01, 0x02 ;
"""
    p = tmp_path / "nvdisasm_meta.sass"
    p.write_text(sass, encoding="utf-8")
    r = subprocess.run(
        [str(LEAN_CLI), "audit-sass", str(p), "--arch", "sm_90a", "--json"],
        capture_output=True,
        text=True,
        check=True,
    )
    doc = json.loads(r.stdout)
    kernels = doc.get("kernels", [])
    assert [k["name"] for k in kernels] == ["real_k"], f"phantom kernels emitted: {[k['name'] for k in kernels]}"
    assert kernels[0]["conflicts"] == 0
    assert kernels[0]["errors"] == []


def test_audit_json_records_compile_errors_and_no_double_nvcc_error(tmp_path: Path):
    """`tilecert audit --json` must preserve compile errors in JSON output, and `--sass`
    must not invoke `nvcc` twice and duplicate `nvcc failed:` when a user header is missing."""
    cu = tmp_path / "missing_hdr.cu"
    cu.write_text('#include "nonexistent_project_header_xyz.hpp"\n__global__ void k() {}\n', encoding="utf-8")
    from tilecert.cli import main as cli_main

    out_json = tmp_path / "compile_err.json"
    rc = cli_main(["audit", str(cu), "--arch", "sm_90a", "--sass", "--json", str(out_json)])
    assert rc == 1
    doc = json.loads(out_json.read_text(encoding="utf-8"))
    assert doc["compile_errors"] == 1
    assert len(doc["files"]) == 1
    f0 = doc["files"][0]
    assert f0["ok"] is False
    assert f0["kernels"] == []
    ce = f0["compile_error"]
    assert "nonexistent_project_header_xyz.hpp" in ce
    assert ce.count("nvcc failed:") <= 1, f"duplicate nvcc error:\n{ce}"
