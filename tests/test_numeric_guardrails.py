"""Phase 2 tests: Static ISA numeric lowering guardrails across SASS, AMDGPU, and PTX.

Verifies positive detection, negative anti-false-positive controls (legitimate FP64 kernels,
cold-code ops, intentional FP32-accumulate loops, packed FP16x2), SARIF rule IDs,
explicit `verification_boundary.static_guardrails` classification, and real clang CUDA compilation.
"""

from __future__ import annotations

import json
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[1]
LEAN_BIN = REPO_ROOT / ".lake" / "build" / "bin" / "tilecert-lean"
TILECERT_CLI = [sys.executable, "-m", "tilecert.cli"]


def _run_lean(args: list[str]) -> subprocess.CompletedProcess:
    return subprocess.run(
        [str(LEAN_BIN), *args],
        cwd=REPO_ROOT,
        text=True,
        capture_output=True,
        check=False,
    )


def test_sass_numeric_guardrails_and_negative_controls(tmp_path: Path) -> None:
    sass_file = tmp_path / "numeric_sass.sass"
    sass_file.write_text(
        """code for sm_90a
Function : bad_numeric_kernel
  /*0000*/ MOV R0, RZ ;
  /*0010*/ F2F.F64.F32 R4, R2 ;
  /*0020*/ DFMA R4, R4, R6, R4 ;
  /*0030*/ F2F.F32.F64 R2, R4 ;
  /*0040*/ CALL.REL.NOINC 0x200 ;
  /*0050*/ I2F.F32.U32.RP R8, R9 ;
  /*0060*/ MUFU.RCP R8, R8 ;
  /*0070*/ F2I.FTZ.U32.F32.TRUNC R9, R8 ;
  /*0080*/ HFMA R10, R10, R11, R12 ;
  /*0090*/ HFMA R10, R10, R11, R12 ;
  /*00a0*/ HFMA R10, R10, R11, R12 ;
  /*00b0*/ HFMA R10, R10, R11, R12 ;
  /*00c0*/ IADD3 R0, R0, 0x1, RZ ;
  /*00d0*/ ISETP.LT.AND P0, PT, R0, 0x10, PT ;
  /*00e0*/ @P0 BRA 0x10 ;
  /*00f0*/ EXIT ;

Function : legit_double_fp64_kernel
  /*0000*/ MOV R0, RZ ;
  /*0010*/ F2F.F64.F32 R4, R2 ;
  /*0020*/ DFMA R4, R4, R6, R4 ;
  /*0030*/ F2F.F32.F64 R2, R4 ;
  /*0040*/ HFMA2 R10, R10, R11, R12 ;
  /*0050*/ HFMA R10, R10, R11, R12 ;
  /*0060*/ HFMA R10, R10, R11, R12 ;
  /*0070*/ HFMA R10, R10, R11, R12 ;
  /*0080*/ HFMA R10, R10, R11, R12 ;
  /*0090*/ IADD3 R0, R0, 0x1, RZ ;
  /*00a0*/ ISETP.LT.AND P0, PT, R0, 0x10, PT ;
  /*00b0*/ @P0 BRA 0x10 ;
  /*00c0*/ EXIT ;

Function : fp32_accum_of_fp16_and_cold_call
  /*0000*/ CALL.REL.NOINC 0x200 ;
  /*0010*/ F2F.F32.F16 R2, R3 ;
  /*0020*/ FFMA R4, R2, R5, R4 ;
  /*0030*/ F2F.F16.F32 R3, R4 ;
  /*0040*/ I2F.F32.S32 R6, R7 ;
  /*0050*/ MUFU.RCP R8, R6 ;
  /*0060*/ F2I.S32.F32 R7, R8 ;
  /*0070*/ IADD3 R0, R0, 0x1, RZ ;
  /*0080*/ ISETP.LT.AND P0, PT, R0, 0x10, PT ;
  /*0090*/ @P0 BRA 0x10 ;
  /*00a0*/ EXIT ;
"""
    )

    r_json = _run_lean(["audit-sass", str(sass_file), "--json"])
    assert r_json.returncode == 0, r_json.stderr
    doc = json.loads(r_json.stdout)
    ks = {k["name"]: k for k in doc["kernels"]}

    bad = ks["bad_numeric_kernel"]
    st = bad["stats"]
    assert st["hot_numeric_slowpaths"] == 1
    assert st["hot_accidental_fp64"] == 1
    assert st["hot_int_div"] == 1
    assert st["hot_fp16_scalar_ops"] == 4
    warns = bad["warnings"]
    assert any(w.startswith("NUMERIC-SLOWPATH") for w in warns)
    assert any(w.startswith("ACCIDENTAL-FP64") for w in warns)
    assert any(w.startswith("HOT-INT-DIV") for w in warns)
    assert any(w.startswith("FP16-DEVEC") for w in warns)
    # Explicitly labeled under static_guardrails, never lean_proved
    vb = bad["verification_boundary"]
    for g in ("numeric_slowpath", "accidental_fp64", "hot_int_div", "fp16_devectorization"):
        assert g in vb["static_guardrails"]
        assert g not in vb["proved"]

    # Negative control 1: legitimate FP64 kernel name & packed HFMA2 suppress warnings
    legit = ks["legit_double_fp64_kernel"]
    assert legit["stats"]["hot_accidental_fp64"] == 0
    assert legit["stats"]["hot_fp16_scalar_ops"] == 0
    assert not any(w.startswith(("ACCIDENTAL-FP64", "FP16-DEVEC")) for w in legit["warnings"])

    # Negative control 2: intentional FP32 accumulation of FP16, dequant+rcp+requant, + cold CALL
    clean = ks["fp32_accum_of_fp16_and_cold_call"]
    assert clean["stats"]["hot_numeric_slowpaths"] == 0
    assert clean["stats"]["hot_int_div"] == 0
    assert clean["stats"]["hot_fp16_scalar_ops"] == 0
    assert clean["warnings"] == []

    # SARIF rule IDs
    r_sarif = _run_lean(["audit-sass", str(sass_file), "--format", "sarif"])
    assert r_sarif.returncode == 0, r_sarif.stderr
    rules = {res["ruleId"] for res in json.loads(r_sarif.stdout)["runs"][0]["results"]}
    assert {
        "tilecert/numeric-slowpath",
        "tilecert/accidental-fp64",
        "tilecert/hot-int-div",
        "tilecert/fp16-devectorization",
    }.issubset(rules)


def test_amdgpu_numeric_guardrails_and_negative_controls(tmp_path: Path) -> None:
    asm_file = tmp_path / "numeric_amd.s"
    asm_file.write_text(
        """.amdgcn_target "amdgcn-amd-amdhsa--gfx950"
.text
.globl bad_amd_numeric
bad_amd_numeric:
    s_mov_b32 s4, 0
.LBB0_LOOP:
    s_swappc_b64 s[30:31], s[10:11]
    v_cvt_f64_f32_e32 v[4:5], v2
    v_mul_f64 v[4:5], v[4:5], v[6:7]
    v_cvt_f32_f64_e32 v2, v[4:5]
    v_cvt_f32_u32_e32 v8, v9
    v_rcp_iflag_f32_e32 v8, v8
    v_cvt_u32_f32_e32 v9, v8
    v_fma_f16 v10, v10, v11, v12
    v_fma_f16 v10, v10, v11, v12
    v_fma_f16 v10, v10, v11, v12
    v_fma_f16 v10, v10, v11, v12
    s_add_u32 s4, s4, 1
    s_cmp_lt_u32 s4, 16
    s_cbranch_scc1 .LBB0_LOOP
    s_endpgm
.Lfunc_end0:
    .size bad_amd_numeric, .Lfunc_end0-bad_amd_numeric

.globl clean_amd_packed_and_double_f64
clean_amd_packed_and_double_f64:
    s_mov_b32 s4, 0
.LBB1_LOOP:
    v_cvt_f64_f32_e32 v[4:5], v2
    v_mul_f64 v[4:5], v[4:5], v[6:7]
    v_cvt_f32_f64_e32 v2, v[4:5]
    v_pk_fma_f16 v10, v10, v11, v12
    v_cvt_f32_i32_e32 v8, v9
    v_rcp_f32_e32 v8, v8
    v_cvt_i32_f32_e32 v9, v8
    v_fma_f16 v10, v10, v11, v12
    v_fma_f16 v10, v10, v11, v12
    v_fma_f16 v10, v10, v11, v12
    v_fma_f16 v10, v10, v11, v12
    s_add_u32 s4, s4, 1
    s_cmp_lt_u32 s4, 16
    s_cbranch_scc1 .LBB1_LOOP
    s_endpgm
.Lfunc_end1:
    .size clean_amd_packed_and_double_f64, .Lfunc_end1-clean_amd_packed_and_double_f64
"""
    )

    r_json = _run_lean(["audit-amdgpu", str(asm_file), "--arch", "gfx950", "--json"])
    assert r_json.returncode == 0, r_json.stderr
    ks = {k["name"]: k for k in json.loads(r_json.stdout)["kernels"]}

    bad = ks["bad_amd_numeric"]
    assert bad["hot_numeric_slowpaths"] == 1
    assert bad["hot_accidental_fp64"] == 1
    assert bad["hot_int_div"] == 1
    assert bad["hot_fp16_scalar_ops"] == 4
    for pfx in ("NUMERIC-SLOWPATH", "ACCIDENTAL-FP64", "HOT-INT-DIV", "FP16-DEVEC"):
        assert any(w.startswith(pfx) for w in bad["warnings"]), bad["warnings"]
    vb = bad["verification_boundary"]
    for g in ("numeric_slowpath", "accidental_fp64", "hot_int_div", "fp16_devectorization"):
        assert g in vb["static_guardrails"]
        assert g not in vb["proved"]

    clean = ks["clean_amd_packed_and_double_f64"]
    assert clean["hot_accidental_fp64"] == 0
    assert clean["hot_int_div"] == 0
    assert clean["hot_fp16_scalar_ops"] == 0
    assert clean["hot_numeric_slowpaths"] == 0

    r_sarif = _run_lean(["audit-amdgpu", str(asm_file), "--arch", "gfx950", "--format", "sarif"])
    assert r_sarif.returncode == 0, r_sarif.stderr
    rules = {res["ruleId"] for res in json.loads(r_sarif.stdout)["runs"][0]["results"]}
    assert {
        "tilecert/numeric-slowpath",
        "tilecert/accidental-fp64",
        "tilecert/hot-int-div",
        "tilecert/fp16-devectorization",
    }.issubset(rules)


def test_ptx_numeric_guardrails_and_real_clang_cu_double_literal(tmp_path: Path) -> None:
    ptx_file = tmp_path / "numeric_ptx.ptx"
    ptx_file.write_text(
        """.version 8.5
.target sm_90a
.address_size 64

.visible .entry bad_ptx_numeric(.param .u32 n, .param .u32 d) {
    .reg .pred %p<2>;
    .reg .u32 %r<6>;
    .reg .f32 %f<4>;
    .reg .f64 %fd<4>;
    mov.u32 %r0, 0;
    ld.param.u32 %r1, [n];
    ld.param.u32 %r2, [d];
    mov.f32 %f0, 0f3f800000;
LOOP:
    cvt.f64.f32 %fd0, %f0;
    mul.f64 %fd1, %fd0, 0d3fe0000000000000;
    cvt.rn.f32.f64 %f0, %fd1;
    div.u32 %r3, %r0, %r2;
    add.u32 %r0, %r0, 1;
    setp.lt.u32 %p0, %r0, %r1;
    @%p0 bra LOOP;
    ret;
}

.visible .entry legit_ptx_fp64(.param .u64 ptr, .param .u32 n) {
    .reg .pred %p<2>;
    .reg .u32 %r<4>;
    .reg .u64 %rd<2>;
    .reg .f32 %f<2>;
    .reg .f64 %fd<4>;
    ld.param.u64 %rd0, [ptr];
    ld.global.f64 %fd2, [%rd0];
    mov.u32 %r0, 0;
    ld.param.u32 %r1, [n];
    div.u32 %r2, %r1, 3;
LOOP2:
    cvt.f64.f32 %fd0, %f0;
    mul.f64 %fd1, %fd0, %fd2;
    cvt.rn.f32.f64 %f0, %fd1;
    add.u32 %r0, %r0, 1;
    setp.lt.u32 %p0, %r0, %r1;
    @%p0 bra LOOP2;
    ret;
}
"""
    )

    r_json = _run_lean(["audit-ptx", str(ptx_file), "--arch", "sm_90a", "--json"])
    assert r_json.returncode == 0, r_json.stderr
    ks = {k["name"]: k for k in json.loads(r_json.stdout)["kernels"]}

    bad = ks["bad_ptx_numeric"]
    assert any(w.startswith("ACCIDENTAL-FP64") for w in bad["warnings"])
    assert any(w.startswith("HOT-INT-DIV") for w in bad["warnings"])
    vb = bad["verification_boundary"]
    assert "accidental_fp64" in vb["static_guardrails"]
    assert "hot_int_div" in vb["static_guardrails"]

    # Legitimate FP64 global load + cold div outside loop -> 0 warnings
    legit = ks["legit_ptx_fp64"]
    assert not any(w.startswith(("ACCIDENTAL-FP64", "HOT-INT-DIV")) for w in legit["warnings"])

    r_sarif = _run_lean(["audit-ptx", str(ptx_file), "--arch", "sm_90a", "--format", "sarif"])
    assert r_sarif.returncode == 0, r_sarif.stderr
    rules = {res["ruleId"] for res in json.loads(r_sarif.stdout)["runs"][0]["results"]}
    assert {"tilecert/accidental-fp64", "tilecert/hot-int-div"}.issubset(rules)

    # Real end-to-end clang++ CUDA test: untyped `0.5` double literal vs `0.5f`
    if shutil.which("clang++") is None:
        pytest.skip("clang++ not available")
    cu_file = tmp_path / "fp32_promo.cu"
    cu_file.write_text(
        """
__global__ void bad_fp32_promo(float* out, const float* in, int n, int d) {
    int tid = threadIdx.x;
    float acc = in[tid];
    for (int i = 0; i < n; ++i) {
        acc = (float)(acc * 0.1 + 0.3);
        acc += in[(tid + i) % d];
    }
    out[tid] = acc;
}

__global__ void clean_float_lit(float* out, const float* in, int n) {
    int tid = threadIdx.x;
    float acc = in[tid];
    for (int i = 0; i < n; ++i) {
        acc = acc * 0.1f + 0.3f;
    }
    out[tid] = acc;
}
"""
    )
    sarif_out = tmp_path / "double_lit.sarif"
    r_cli = subprocess.run(
        [*TILECERT_CLI, "audit", str(cu_file), "--arch", "sm_90a", "--compiler", "clang", "--sarif", str(sarif_out)],
        cwd=REPO_ROOT,
        text=True,
        capture_output=True,
        check=False,
    )
    assert r_cli.returncode == 0, r_cli.stdout + r_cli.stderr
    assert "WARN: ACCIDENTAL-FP64" in r_cli.stdout
    assert "WARN: HOT-INT-DIV" in r_cli.stdout
    sdoc = json.loads(sarif_out.read_text())
    srules = {res["ruleId"] for res in sdoc["runs"][0]["results"]}
    assert {"tilecert/accidental-fp64", "tilecert/hot-int-div"}.issubset(srules)
