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

    # Default off in audit (no numeric lint warnings or counts without --lint)
    r_def = _run_lean(["audit-sass", str(sass_file), "--json"])
    assert r_def.returncode == 0, r_def.stderr
    def_bad = {k["name"]: k for k in json.loads(r_def.stdout)["kernels"]}["bad_numeric_kernel"]
    assert def_bad["stats"]["hot_numeric_slowpaths"] == 0
    assert def_bad["stats"]["hot_accidental_fp64"] == 0
    assert def_bad["stats"]["hot_int_div"] == 0
    assert def_bad["stats"]["hot_fp16_scalar_ops"] == 0
    assert not any(w.startswith(("NUMERIC-SLOWPATH", "ACCIDENTAL-FP64", "HOT-INT-DIV", "FP16-DEVEC")) for w in def_bad["warnings"])

    r_json = _run_lean(["audit-sass", str(sass_file), "--lint", "--json"])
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
    r_sarif = _run_lean(["audit-sass", str(sass_file), "--lint", "--format", "sarif"])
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

    # Default off without --lint
    r_def = _run_lean(["audit-amdgpu", str(asm_file), "--arch", "gfx950", "--json"])
    assert r_def.returncode == 0, r_def.stderr
    def_bad = {k["name"]: k for k in json.loads(r_def.stdout)["kernels"]}["bad_amd_numeric"]
    assert def_bad["hot_numeric_slowpaths"] == 0
    assert def_bad["hot_accidental_fp64"] == 0
    assert def_bad["hot_int_div"] == 0
    assert def_bad["hot_fp16_scalar_ops"] == 0
    assert not any(w.startswith(("NUMERIC-SLOWPATH", "ACCIDENTAL-FP64", "HOT-INT-DIV", "FP16-DEVEC")) for w in def_bad["warnings"])

    r_json = _run_lean(["audit-amdgpu", str(asm_file), "--arch", "gfx950", "--lint", "--json"])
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

    r_sarif = _run_lean(["audit-amdgpu", str(asm_file), "--arch", "gfx950", "--lint", "--format", "sarif"])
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

    # Default off without --lint
    r_def = _run_lean(["audit-ptx", str(ptx_file), "--arch", "sm_90a", "--json"])
    assert r_def.returncode == 0, r_def.stderr
    def_bad = {k["name"]: k for k in json.loads(r_def.stdout)["kernels"]}["bad_ptx_numeric"]
    assert not any(w.startswith(("ACCIDENTAL-FP64", "HOT-INT-DIV")) for w in def_bad["warnings"])

    r_json = _run_lean(["audit-ptx", str(ptx_file), "--arch", "sm_90a", "--lint", "--json"])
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

    r_sarif = _run_lean(["audit-ptx", str(ptx_file), "--arch", "sm_90a", "--lint", "--format", "sarif"])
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
        [*TILECERT_CLI, "audit", str(cu_file), "--arch", "sm_90a", "--compiler", "clang", "--lint", "--sarif", str(sarif_out)],
        cwd=REPO_ROOT,
        text=True,
        capture_output=True,
        check=False,
    )
    assert r_cli.returncode == 0, r_cli.stdout + r_cli.stderr
    assert "WARN [LINT]: ACCIDENTAL-FP64" in r_cli.stdout
    assert "WARN [LINT]: HOT-INT-DIV" in r_cli.stdout
    sdoc = json.loads(sarif_out.read_text())
    srules = {res["ruleId"] for res in sdoc["runs"][0]["results"]}
    assert {"tilecert/accidental-fp64", "tilecert/hot-int-div"}.issubset(srules)


def test_sass_sm90_half2_broadcast_fp16_devec(tmp_path: Path) -> None:
    """SM70+ SASS encodes scalar FP16/BF16 as HFMA2/HADD2/HMUL2 with `.H0_H0`/`.H1_H1` on every R<n> src,
    while packed half2 (even with a broadcast scalar operand) leaves at least one R<n> src unpacked."""
    sass_file = tmp_path / "sm90_fp16.sass"
    sass_file.write_text(
        """
Function : scalar_sm90_bf16
.headerflags @"EF_CUDA_TEXMODE_UNIFIED"
    /*0000*/                   HFMA2.MMA R13, -RZ, RZ, 0, 0 ;
    /*0010*/                   HFMA2.BF16_V2 R19, R18.H0_H0, R15.H0_H0, R19.H0_H0 ;
    /*0020*/                   HFMA2.BF16_V2 R18, R15.H0_H0, 0.98828125, 0.98828125, R18.H0_H0 ;
    /*0030*/                   HFMA2.BF16_V2 R19, R19.H0_H0, 1.0078125, 1.0078125, R18.H0_H0 ;
    /*0040*/                   HFMA2.BF16_V2 R18, R19.H0_H0, 0.5, 0.5, R18.H0_H0 ;
    /*0050*/                   IADD3 R0, R0, 0x1, RZ ;
    /*0060*/                   ISETP.LT.AND P0, PT, R0, R1, PT ;
    /*0070*/              @P0  BRA 0x10 ;
    /*0080*/                   EXIT ;

Function : packed_sm90_fp16_with_broadcast
.headerflags @"EF_CUDA_TEXMODE_UNIFIED"
    /*0000*/                   HFMA2.MMA R9, -RZ, RZ, 0, 0 ;
    /*0010*/                   HFMA2 R9, R13, R8.H0_H0, R9 ;
    /*0020*/                   HFMA2 R8, R8, 0.990234375, 0.990234375, R13 ;
    /*0030*/                   HFMA2 R9, R9, 1.009765625, 1.009765625, R8 ;
    /*0040*/                   HFMA2 R8, R9, 0.5, 0.5, R8 ;
    /*0050*/                   IADD3 R0, R0, 0x1, RZ ;
    /*0060*/                   ISETP.LT.AND P0, PT, R0, R1, PT ;
    /*0070*/              @P0  BRA 0x10 ;
    /*0080*/                   EXIT ;
"""
    )
    r = _run_lean(["audit-sass", str(sass_file), "--arch", "sm_90a", "--lint", "--json"])
    assert r.returncode == 0, r.stderr
    ks = {k["name"]: k for k in json.loads(r.stdout)["kernels"]}

    sc = ks["scalar_sm90_bf16"]
    assert sc["hot_fp16_scalar_ops"] == 4
    assert sc["stats"]["hot_fp16_scalar_ops"] == 4
    assert any(w.startswith("FP16-DEVEC") for w in sc["warnings"])

    pk = ks["packed_sm90_fp16_with_broadcast"]
    assert pk["hot_fp16_scalar_ops"] == 0
    assert not any(w.startswith("FP16-DEVEC") for w in pk["warnings"])


def test_amdgpu_real_clang_v_fmac_f64_and_fp16_devec(tmp_path: Path) -> None:
    """Real clang++ --offload-arch=gfx942 validation: v_fmac_f64_e32 accidental FP64,
    scalar _Float16 devec, and zero false positives on legit v_rcp_f32 / packed f16x2 / templated <double>."""
    if shutil.which("clang++") is None:
        pytest.skip("clang++ not available")
    hip_file = tmp_path / "gfx942_numeric.hip"
    asm_file = tmp_path / "gfx942_numeric.s"
    hip_file.write_text(
        """
using f16 = _Float16;
using f16x2 = _Float16 __attribute__((ext_vector_type(2)));
extern "C" {
__attribute__((global)) void bad_untyped_literal(const float* __restrict__ x, float* __restrict__ y, int n) {
    int i = __builtin_amdgcn_workitem_id_x();
    float acc = 0.0f;
    for (int k = 0; k < n; ++k) {
        acc = (float)((double)x[i + k] * 1.123456789 + 0.3333333333 * (double)acc);
    }
    y[i] = acc;
}
__attribute__((global)) void bad_scalar_half(const f16* __restrict__ x, f16* __restrict__ y, int n) {
    int i = __builtin_amdgcn_workitem_id_x();
    f16 a = (f16)0.0f, b = (f16)1.0f;
    for (int k = 0; k < n; ++k) {
        f16 v = x[i + k];
        a = a + v * b;
        b = b * (f16)0.99f + v;
        a = a * (f16)1.01f + b;
        b = b + a * (f16)0.5f;
    }
    y[i] = a + b;
}
__attribute__((global)) void clean_packed_half(const f16x2* __restrict__ x, f16x2* __restrict__ y, int n) {
    int i = __builtin_amdgcn_workitem_id_x();
    f16x2 a = {0.0f, 0.0f}, b = {1.0f, 1.0f};
    for (int k = 0; k < n; ++k) {
        f16x2 v = x[i + k];
        a = a + v * b;
        b = b * (f16x2){0.99f, 0.99f} + v;
    }
    y[i] = a + b;
}
}
template <typename T>
__attribute__((global)) void legit_templated_kernel(const T* __restrict__ x, const float* __restrict__ s, float* __restrict__ y, int n) {
    int i = __builtin_amdgcn_workitem_id_x();
    T acc = 0;
    for (int k = 0; k < n; ++k) {
        acc = acc + x[i + k] * (T)s[k];
    }
    y[i] = (float)acc;
}
template __attribute__((global)) void legit_templated_kernel<double>(const double*, const float*, float*, int);
"""
    )
    c = subprocess.run(
        [
            "clang++", "-x", "hip", "--offload-arch=gfx942", "--cuda-device-only",
            "-nogpulib", "-nogpuinc", "-O3", "-S", str(hip_file), "-o", str(asm_file),
        ],
        text=True, capture_output=True, check=False,
    )
    if c.returncode != 0:
        pytest.skip(f"clang++ AMDGPU target unavailable: {c.stderr}")
    r = _run_lean(["audit-amdgpu", str(asm_file), "--arch", "cdna3", "--lint", "--json"])
    assert r.returncode == 0, r.stderr
    ks = {k["name"]: k for k in json.loads(r.stdout)["kernels"]}

    assert ks["bad_untyped_literal"]["hot_accidental_fp64"] >= 2
    assert any(w.startswith("ACCIDENTAL-FP64") for w in ks["bad_untyped_literal"]["warnings"])

    assert ks["bad_scalar_half"]["hot_fp16_scalar_ops"] >= 4
    assert any(w.startswith("FP16-DEVEC") for w in ks["bad_scalar_half"]["warnings"])

    assert ks["clean_packed_half"]["hot_fp16_scalar_ops"] == 0
    tmpl = [k for nm, k in ks.items() if "legit_templated_kernel" in nm][0]
    assert tmpl["hot_accidental_fp64"] == 0


def test_ptx_fp16_devec_json_parity_and_diff_regression(tmp_path: Path) -> None:
    """PTX emits structured top-level numeric counters + FP16-DEVEC, and `tilecert diff`
    surfaces both improvements and NUMERIC_REGRESSION failures."""
    before_ptx = tmp_path / "before.ptx"
    after_ptx = tmp_path / "after.ptx"
    before_ptx.write_text(
        """
.version 8.5
.target sm_90a
.address_size 64
.visible .entry kernel_fp16_div(.param .u64 p, .param .u32 n, .param .u32 d) {
    .reg .u32 %r<8>;
    .reg .b16 %h<6>;
    .reg .pred %p0;
    mov.u32 %r0, 0;
    mov.u32 %r1, 16;
    mov.u32 %r2, 7;
L0:
    div.u32 %r3, %r0, %r2;
    fma.rn.f16 %h0, %h1, %h2, %h0;
    fma.rn.f16 %h1, %h0, %h2, %h1;
    add.f16 %h0, %h0, %h1;
    mul.f16 %h1, %h1, %h0;
    add.u32 %r0, %r0, 1;
    setp.lt.u32 %p0, %r0, %r1;
    @%p0 bra L0;
    ret;
}
"""
    )
    after_ptx.write_text(
        """
.version 8.5
.target sm_90a
.address_size 64
.visible .entry kernel_fp16_div(.param .u64 p, .param .u32 n, .param .u32 d) {
    .reg .u32 %r<8>;
    .reg .b32 %hh<4>;
    .reg .pred %p0;
    mov.u32 %r0, 0;
    mov.u32 %r1, 16;
L0:
    fma.rn.f16x2 %hh0, %hh1, %hh2, %hh0;
    add.f16x2 %hh0, %hh0, %hh1;
    add.u32 %r0, %r0, 1;
    setp.lt.u32 %p0, %r0, %r1;
    @%p0 bra L0;
    ret;
}
"""
    )
    r_b = _run_lean(["audit-ptx", str(before_ptx), "--arch", "sm_90a", "--lint", "--json"])
    assert r_b.returncode == 0, r_b.stderr
    bk = json.loads(r_b.stdout)["kernels"][0]
    assert bk["hot_int_div"] == 1
    assert bk["hot_fp16_scalar_ops"] == 4
    assert bk["hot_accidental_fp64"] == 0
    assert bk["hot_numeric_slowpaths"] == 0
    assert any(w.startswith("FP16-DEVEC") for w in bk["warnings"])

    r_sarif = _run_lean(["audit-ptx", str(before_ptx), "--arch", "sm_90a", "--lint", "--format", "sarif"])
    assert r_sarif.returncode == 0
    rules = {res["ruleId"] for res in json.loads(r_sarif.stdout)["runs"][0]["results"]}
    assert {"tilecert/hot-int-div", "tilecert/fp16-devectorization"}.issubset(rules)

    # Improving before -> after should pass with IMPROVED and show numeric delta
    r_imp = subprocess.run(
        [*TILECERT_CLI, "diff", str(before_ptx), str(after_ptx), "--arch", "sm_90a", "--markdown"],
        cwd=REPO_ROOT, text=True, capture_output=True, check=False,
    )
    assert r_imp.returncode == 0, r_imp.stdout + r_imp.stderr
    assert "IMPROVED" in r_imp.stdout
    assert "int_div 1->0" in r_imp.stdout
    assert "fp16_devec 4->0" in r_imp.stdout

    # Regressing after -> before must fail (exit 1) with NUMERIC_REGRESSION
    r_reg = subprocess.run(
        [*TILECERT_CLI, "diff", str(after_ptx), str(before_ptx), "--arch", "sm_90a", "--json"],
        cwd=REPO_ROOT, text=True, capture_output=True, check=False,
    )
    assert r_reg.returncode == 1, r_reg.stdout + r_reg.stderr
    rep = json.loads(r_reg.stdout)
    assert rep["passed"] is False
    assert rep["kernels"][0]["status"] == "NUMERIC_REGRESSION"
    assert rep["kernels"][0]["numeric_regression"] is True
    assert any("[NUMERIC REGRESSION]" in msg for msg in rep["regressions"])
