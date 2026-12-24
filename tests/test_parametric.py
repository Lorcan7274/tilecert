"""Tests for Layers 1-3 of Symbolic / Parametric GPU Shared-Memory Verification."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

REPO_ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
LEAN_CLI = os.path.join(REPO_ROOT, ".lake", "build", "bin", "tilecert-lean")


def _run_lean(args: list[str]) -> subprocess.CompletedProcess:
    return subprocess.run([LEAN_CLI] + args, cwd=REPO_ROOT, text=True, capture_output=True)


def _run_py_cli(args: list[str]) -> subprocess.CompletedProcess:
    env = os.environ.copy()
    env["PYTHONPATH"] = os.path.join(REPO_ROOT, "python") + os.pathsep + env.get("PYTHONPATH", "")
    return subprocess.run(
        [sys.executable, "-m", "tilecert.cli"] + args,
        cwd=REPO_ROOT,
        text=True,
        capture_output=True,
        env=env,
    )


# ---------------------------------------------------------------------------
# Layer 1: Parametric Swizzle Grid Verification & Symbolic Stride Preconditions
# ---------------------------------------------------------------------------


def test_layer1_quack_uncapped_vs_capped_grid(tmp_path: Path, verify_lean_cert):
    # Uncapped quack Hadamard swizzle must fail at N=16384 (Swizzle<6,4,5>, |S| < B)
    r_bad = _run_lean(["check-parametric", "--preset", "quack-uncapped", "--json"])
    assert r_bad.returncode == 1
    doc_bad = json.loads(r_bad.stdout)
    assert doc_bad["verified"] is False
    ce = doc_bad["counterexample"]
    assert ce is not None
    assert ce["param_n"] == 16384
    assert ce["swizzle"] == "Swizzle<4,4,3>"
    assert ce["reason"] == "non_bijective_swizzle"

    # Capped quack swizzle (bit_shift <= 5) passes all 9 grid points N=256..65536 and emits a Lean cert
    cert = tmp_path / "quack_capped_cert.lean"
    r_ok = _run_lean(["check-parametric", "--preset", "quack-capped", "--json", "--emit-cert", str(cert), "--name", "quack_ok"])
    assert r_ok.returncode == 0, r_ok.stderr
    doc_ok = json.loads(r_ok.stdout)
    assert doc_ok["verified"] is True
    assert doc_ok["points_checked"] == 9
    assert doc_ok["counterexample"] is None
    verify_lean_cert(cert)


def test_layer1_stride_param_preconditions_nvidia_and_amd():
    # NVIDIA b32 byte stride -> stride % 8 == 4
    r32 = _run_lean(["check-parametric", "--stride-param", "stride", "--arch", "sm90", "--width", "b32", "--json"])
    assert r32.returncode == 0
    d32 = json.loads(r32.stdout)
    assert d32["verdict"] == "CONDITIONAL_BCF"
    assert d32["precondition"] == "stride % 8 == 4"

    # NVIDIA b64 byte stride -> stride % 16 == 8
    r64 = _run_lean(["check-parametric", "--stride-param", "stride", "--arch", "sm90", "--width", "b64", "--json"])
    assert r64.returncode == 0
    d64 = json.loads(r64.stdout)
    assert d64["verdict"] == "CONDITIONAL_BCF"
    assert d64["precondition"] == "stride % 16 == 8"

    # NVIDIA b128 byte stride -> stride % 32 == 16
    r128 = _run_lean(["check-parametric", "--stride-param", "stride", "--arch", "sm90", "--width", "b128", "--json"])
    assert r128.returncode == 0
    d128 = json.loads(r128.stdout)
    assert d128["verdict"] == "CONDITIONAL_BCF"
    assert d128["precondition"] == "stride % 32 == 16"

    # Float-element stride (elemBytes=4) under b128 (llama.cpp#34262 nbatch_K): nbatch % 8 == 4
    r_llama = _run_lean([
        "check-parametric", "--stride-param", "nbatch", "--arch", "sm90",
        "--width", "b128", "--elem-bytes", "4", "--json",
    ])
    assert r_llama.returncode == 0
    d_llama = json.loads(r_llama.stdout)
    assert d_llama["verdict"] == "CONDITIONAL_BCF"
    assert d_llama["precondition"] == "nbatch % 8 == 4"

    # AMD CDNA4 b128 byte stride (64 banks, modulus 256)
    r_amd = _run_lean(["check-parametric", "--stride-param", "stride", "--arch", "cdna4", "--width", "b128", "--json"])
    assert r_amd.returncode == 0
    d_amd = json.loads(r_amd.stdout)
    assert d_amd["modulus"] == 256
    assert d_amd["verdict"] == "CONDITIONAL_BCF"
    assert d_amd["precondition"] == "stride % 32 == 16"


# ---------------------------------------------------------------------------
# Layer 2: Automatic Symbolic Runtime Parameter Discovery in NVPTX & AMDGPU
# ---------------------------------------------------------------------------


def test_layer2_ptx_runtime_param_discovery_and_forall_cert(tmp_path: Path, verify_lean_cert):
    ptx = """.version 8.7
.target sm_90a
.address_size 64
.visible .entry param_stride_kernel(
    .param .u32 param_stride
) {
    .shared .align 16 .b8 smem[16384];
    .reg .b32 %r<8>;
    .reg .v4 .b32 %v<2>;
    mov.u32 %r1, %tid.x;
    ld.param.u32 %r2, [param_stride];
    mul.lo.u32 %r3, %r1, %r2;
    ld.shared.u32 %r4, [%r3];
    ld.shared.v4.u32 {%r5, %r6, %r7, %r0}, [%r3];
    ret;
}
"""
    ptx_file = tmp_path / "param_stride.ptx"
    cert_file = tmp_path / "param_stride_cert.lean"
    ptx_file.write_text(ptx)

    r = _run_lean(["audit-ptx", str(ptx_file), "--arch", "sm_90a", "--json", "--emit-cert", str(cert_file)])
    assert r.returncode == 0, r.stderr
    doc = json.loads(r.stdout)
    assert len(doc["kernels"]) == 1
    k = doc["kernels"][0]
    psites = k["parametric_sites"]
    assert len(psites) == 2

    by_op = {s["opcode"]: s for s in psites}
    s32 = by_op["ld.shared.u32"]
    assert s32["param_name"] == "param_stride"
    assert s32["verdict"] == "CONDITIONAL_BCF"
    assert s32["precondition"] == "param_stride % 8 == 4"
    assert s32["worst_way"] == 32

    s128 = by_op["ld.shared.v4.u32"]
    assert s128["param_name"] == "param_stride"
    assert s128["verdict"] == "CONDITIONAL_BCF"
    assert s128["precondition"] == "param_stride % 32 == 16"
    assert s128["worst_way"] == 8

    # The emitted certificate must contain universal `∀` theorems and typecheck cleanly in Lean 4
    cert_txt = cert_file.read_text()
    assert "nvidia_col_stride_b32_bcf_iff" in cert_txt
    assert "nvidia_col_stride_b128_bcf" in cert_txt
    verify_lean_cert(cert_file)


def test_layer2_ptx_element_stride_discovery(tmp_path: Path):
    # Runtime element stride (`float*` shifted by 2 = *4B) accessed via ld.shared.v4.u32 (b128)
    ptx = """.version 8.7
.target sm_90a
.address_size 64
.visible .entry elem_stride_kernel(
    .param .u32 param_nbatch
) {
    .shared .align 16 .b8 smem[16384];
    .reg .b32 %r<8>;
    mov.u32 %r1, %tid.x;
    ld.param.u32 %r2, [param_nbatch];
    mul.lo.u32 %r3, %r1, %r2;
    shl.b32 %r4, %r3, 2;
    ld.shared.v4.u32 {%r5, %r6, %r7, %r0}, [%r4];
    ret;
}
"""
    ptx_file = tmp_path / "elem_stride.ptx"
    ptx_file.write_text(ptx)

    r = _run_lean(["audit-ptx", str(ptx_file), "--arch", "sm_90a", "--json"])
    assert r.returncode == 0, r.stderr
    psites = json.loads(r.stdout)["kernels"][0]["parametric_sites"]
    assert len(psites) == 1
    assert psites[0]["verdict"] == "CONDITIONAL_BCF"
    assert psites[0]["precondition"] == "param_nbatch % 8 == 4"


def test_layer2_amdgpu_kernarg_param_discovery_and_cert(tmp_path: Path, verify_lean_cert):
    asm = """\t.amdgcn_target "amdgcn-amd-amdhsa--gfx950"
\t.globl\tamd_param_stride
\t.type\tamd_param_stride,@function
amd_param_stride:
\ts_load_dword s2, s[0:1], 0x10
\ts_waitcnt lgkmcnt(0)
\tv_mul_lo_u32 v1, v0, s2
\tds_read_b128 v[4:7], v1
\ts_endpgm
"""
    asm_file = tmp_path / "amd_param.s"
    cert_file = tmp_path / "amd_param_cert.lean"
    asm_file.write_text(asm)

    r = _run_lean(["audit-amdgpu", str(asm_file), "--arch", "gfx950", "--json", "--emit-cert", str(cert_file)])
    assert r.returncode == 0, r.stderr
    doc = json.loads(r.stdout)
    assert len(doc["kernels"]) == 1
    psites = doc["kernels"][0]["parametric_sites"]
    assert len(psites) == 1
    ps = psites[0]
    assert ps["param_name"] == "kernarg_0x10"
    assert ps["modulus"] == 256
    assert ps["verdict"] == "CONDITIONAL_BCF"
    assert ps["precondition"] == "kernarg_0x10 % 32 == 16"
    verify_lean_cert(cert_file)


# ---------------------------------------------------------------------------
# Layer 3: Verified Parametric Rewrite Synthesis (Lean Certs + C++20 Headers)
# ---------------------------------------------------------------------------


def test_layer3_optimize_parametric_pad_and_swizzle_certs_and_cpp20(tmp_path: Path, verify_lean_cert):
    pad_cert = tmp_path / "pad_sm90_b128.lean"
    pad_hpp = tmp_path / "pad_sm90_b128.hpp"
    r_pad = _run_py_cli([
        "optimize",
        "--parametric",
        "--kind", "pad",
        "--arch", "sm90",
        "--width", "b128",
        "--elem-bytes", "4",
        "--name", "sm90_f32_b128",
        "--emit-cert", str(pad_cert),
        "--out-hpp", str(pad_hpp),
        "--json",
    ])
    assert r_pad.returncode == 0, r_pad.stderr
    d_pad = json.loads(r_pad.stdout)
    assert d_pad["synthesized"] is True
    assert d_pad["pad_elems"] == 4
    assert d_pad["pad_bytes"] == 16
    assert d_pad["all_clean"] is True
    verify_lean_cert(pad_cert)

    sw_cert = tmp_path / "swizzle_sm90_b128.lean"
    sw_hpp = tmp_path / "swizzle_sm90_b128.hpp"
    r_sw = _run_py_cli([
        "optimize", "--parametric",
        "--kind", "swizzle",
        "--arch", "sm90",
        "--width", "b128",
        "--min-log-row", "7",
        "--max-log-row", "10",
        "--name", "sm90_sw",
        "--emit-cert", str(sw_cert),
        "--out-hpp", str(sw_hpp),
        "--json",
    ])
    assert r_sw.returncode == 0, r_sw.stderr
    d_sw = json.loads(r_sw.stdout)
    assert d_sw["synthesized"] is True
    assert d_sw["b_cap"] == 3
    assert d_sw["m_base"] == 4
    assert d_sw["s_min"] == 3
    assert d_sw["verified_points"] == 4
    verify_lean_cert(sw_cert)

    # Compile and execute BOTH exported C++20 headers with g++ -std=c++20 -Wall -Werror
    gpp = shutil.which("g++")
    if gpp is None:
        pytest.skip("g++ not available")
    driver = tmp_path / "test_param_headers.cpp"
    driver.write_text(f"""
#include "{pad_hpp.name}"
#include "{sw_hpp.name}"
#include <cassert>

static_assert(sm90_f32_b128_pad_elems<28>() == 0, "nbatch=28 (DKQ=112) must NOT be padded");
static_assert(sm90_f32_b128_padded_cols<28>() == 28);
static_assert(sm90_f32_b128_pad_elems<32>() == 4, "nbatch=32 (128B) must be padded by +4 floats");
static_assert(sm90_f32_b128_padded_cols<32>() == 36);

static_assert(sm90_sw_swizzle_params<7>::B == 3 && sm90_sw_swizzle_params<7>::M == 4 && sm90_sw_swizzle_params<7>::S == 3);
static_assert(sm90_sw_swizzle_params<8>::S == 4);
static_assert(sm90_sw_swizzle_params<10>::S == 6);
static_assert(sm90_sw_swizzle_bytes<7>(sm90_sw_swizzle_bytes<7>(0x150u)) == 0x150u, "Swizzle must be an involution");

int main() {{
  for (uint32_t x = 0; x < 4096; x += 16) {{
    assert(sm90_sw_swizzle_bytes<7>(sm90_sw_swizzle_bytes<7>(x)) == x);
    assert(sm90_sw_swizzle_bytes<9>(sm90_sw_swizzle_bytes<9>(x)) == x);
  }}
  return 0;
}}
""")
    bin_path = tmp_path / "test_param_headers"
    rc = subprocess.run(
        [gpp, "-std=c++20", "-Wall", "-Werror", "-I", str(tmp_path), str(driver), "-o", str(bin_path)],
        text=True,
        capture_output=True,
    )
    assert rc.returncode == 0, f"g++ failed:\n{rc.stderr}"
    rx = subprocess.run([str(bin_path)], text=True, capture_output=True)
    assert rx.returncode == 0, rx.stderr


# ---------------------------------------------------------------------------
# Gap-Closing Tests: Grid File, Periodicity Guard, 2-Param, Loop-IV, AMD CFG/∀,
# SARIF + L2->L3 Fixes, Compare Regression, Unbounded ∀ Swizzles, Dual-Arch GF(2)
# ---------------------------------------------------------------------------


def test_layer1_custom_grid_file_verified_and_counterexample(tmp_path: Path, verify_lean_cert):
    good_grid = tmp_path / "good_grid.json"
    good_grid.write_text(json.dumps({
        "arch": "sm90",
        "width": "b128",
        "points": [
            {"param_n": 128, "param_sub": 7, "B": 3, "M": 4, "S": 3, "row_bytes": 128},
            {"param_n": 256, "param_sub": 8, "B": 3, "M": 4, "S": 4, "row_bytes": 256},
            {"param_n": 512, "param_sub": 9, "B": 3, "M": 4, "S": 5, "row_bytes": 512},
        ],
    }))
    cert = tmp_path / "custom_grid_cert.lean"
    r_ok = _run_lean(["check-parametric", "--grid-file", str(good_grid), "--json", "--emit-cert", str(cert), "--name", "custom_ok"])
    assert r_ok.returncode == 0, r_ok.stderr
    d_ok = json.loads(r_ok.stdout)
    assert d_ok["verified"] is True
    assert d_ok["points_checked"] == 3
    verify_lean_cert(cert)

    bad_grid = tmp_path / "bad_grid.json"
    bad_grid.write_text(json.dumps({
        "arch": "sm90",
        "width": "b128",
        "points": [
            {"param_n": 128, "B": 3, "M": 4, "S": 3, "row_bytes": 128},
            {"param_n": 16384, "B": 4, "M": 4, "S": 3, "row_bytes": 16384},
        ],
    }))
    r_bad = _run_lean(["check-parametric", "--grid-file", str(bad_grid), "--json"])
    assert r_bad.returncode == 1
    d_bad = json.loads(r_bad.stdout)
    assert d_bad["verified"] is False
    assert d_bad["counterexample"]["param_n"] == 16384
    assert d_bad["counterexample"]["reason"] == "non_bijective_swizzle"


def test_layer2_ptx_periodicity_guard_2param_and_sarif_fix(tmp_path: Path):
    # 1. Truly non-periodic op (div.u32 by non-pow2 3) on param -> periodicity_proved must be False and NO ∀ theorem emitted
    nonper_ptx = """.version 8.7
.target sm_90a
.address_size 64
.visible .entry nonper_k(.param .u32 p_n) {
    .shared .align 16 .b8 smem[16384];
    .reg .b32 %r<8>;
    mov.u32 %r1, %tid.x;
    ld.param.u32 %r2, [p_n];
    div.u32 %r3, %r2, 3;
    mul.lo.u32 %r4, %r1, %r3;
    shl.b32 %r5, %r4, 2;
    ld.shared.u32 %r6, [%r5];
    ret;
}
"""
    f_np = tmp_path / "nonper.ptx"
    c_np = tmp_path / "nonper_cert.lean"
    f_np.write_text(nonper_ptx)
    r_np = _run_lean(["audit-ptx", str(f_np), "--arch", "sm_90a", "--json", "--emit-cert", str(c_np)])
    assert r_np.returncode == 0, r_np.stderr
    ps_np = json.loads(r_np.stdout)["kernels"][0]["parametric_sites"]
    assert len(ps_np) == 1
    assert ps_np[0]["periodicity_proved"] is False
    assert ps_np[0]["proof_method"] == "bounded_sample"
    assert "bounded sample" in ps_np[0]["precondition"]
    assert "nvidia_col_stride" not in c_np.read_text()

    # 2. Two runtime parameters (stride + uniform base offset) -> independent of base offset!
    two_ptx = """.version 8.7
.target sm_90a
.address_size 64
.visible .entry two_param_k(.param .u32 p_stride, .param .u32 p_off) {
    .shared .align 16 .b8 smem[16384];
    .reg .b32 %r<10>;
    mov.u32 %r1, %tid.x;
    ld.param.u32 %r2, [p_stride];
    ld.param.u32 %r3, [p_off];
    mul.lo.u32 %r4, %r1, %r2;
    add.u32 %r5, %r4, %r3;
    ld.shared.u32 %r6, [%r5];
    ret;
}
"""
    f_2p = tmp_path / "two_param.ptx"
    f_2p.write_text(two_ptx)
    r_2p = _run_lean(["audit-ptx", str(f_2p), "--arch", "sm_90a", "--json"])
    assert r_2p.returncode == 0, r_2p.stderr
    ps_2p = json.loads(r_2p.stdout)["kernels"][0]["parametric_sites"]
    assert len(ps_2p) == 1
    assert ps_2p[0]["param_name"] == "p_stride"
    assert ps_2p[0]["param2_name"] == "p_off"
    assert ps_2p[0]["periodicity_proved"] is True
    assert "p_stride % 8 == 4" in ps_2p[0]["precondition"]
    assert "independent of p_off" in ps_2p[0]["precondition"]

    # 3. SARIF + --suggest-fix (Layer 2 -> Layer 3 bridge)
    r_sarif = _run_lean(["audit-ptx", str(f_2p), "--arch", "sm_90a", "--format", "sarif", "--suggest-fix"])
    assert r_sarif.returncode == 0, r_sarif.stderr
    sarif = json.loads(r_sarif.stdout)
    results = sarif["runs"][0]["results"]
    assert any(res["ruleId"] == "tilecert/parametric-bank-conflict" and "parametric fix:" in res["message"]["text"] for res in results)


def test_layer2_amdgpu_dwordx4_cfg_join_and_universal_forall_cert(tmp_path: Path, verify_lean_cert):
    asm = """\t.amdgcn_target "amdgcn-amd-amdhsa--gfx950"
\t.globl\tamd_dwordx4_join
\t.type\tamd_dwordx4_join,@function
amd_dwordx4_join:
\ts_load_dwordx4 s[4:7], s[0:1], 0x20
\ts_waitcnt lgkmcnt(0)
\tv_mul_lo_u32 v2, v0, s4
\ts_cbranch_scc0 .Ljoin
\ts_nop 0
.Ljoin:
\tds_read_b128 v[4:7], v2
\ts_endpgm
"""
    asm_file = tmp_path / "amd_dwordx4.s"
    cert_file = tmp_path / "amd_dwordx4_cert.lean"
    asm_file.write_text(asm)

    r = _run_lean(["audit-amdgpu", str(asm_file), "--arch", "gfx950", "--json", "--emit-cert", str(cert_file)])
    assert r.returncode == 0, r.stderr
    ps = json.loads(r.stdout)["kernels"][0]["parametric_sites"]
    assert len(ps) == 1
    assert ps[0]["param_name"] == "kernarg_0x20"
    assert ps[0]["periodicity_proved"] is True
    assert ps[0]["precondition"] == "kernarg_0x20 % 32 == 16"

    # Must emit universal ∀ theorem using amd_cdna4_col_stride_b128_bcf (not just concrete witness!)
    cert_txt = cert_file.read_text()
    assert "amd_cdna4_col_stride_b128_bcf" in cert_txt
    verify_lean_cert(cert_file)


def test_layer3_amd_forall_pad_unbounded_swizzle_and_dual_arch_gf2(tmp_path: Path, verify_lean_cert):
    # 1. AMD dual-arch CDNA3+CDNA4 universal ∀ cols padding cert
    amd_pad_cert = tmp_path / "amd_pad_cdna34.lean"
    r_ap = _run_lean([
        "optimize-parametric", "--kind", "pad", "--arch", "cdna3And4",
        "--width", "b128", "--elem-bytes", "4", "--name", "cdna34_pad",
        "--emit-cert", str(amd_pad_cert), "--json",
    ])
    assert r_ap.returncode == 0, r_ap.stderr
    assert "amd_cdna3_col_stride_b128_bcf" in amd_pad_cert.read_text()
    assert "amd_cdna4_col_stride_b128_bcf" in amd_pad_cert.read_text()
    verify_lean_cert(amd_pad_cert)

    # 2. Unbounded ∀ logRowB swizzle cert on NVIDIA SM90 AND ldmatrix access pattern
    unb_cert = tmp_path / "sw_unbounded.lean"
    r_sw = _run_lean([
        "optimize-parametric", "--kind", "swizzle", "--arch", "sm90",
        "--width", "b128", "--min-log-row", "7", "--max-log-row", "9",
        "--name", "sm90_unb", "--emit-cert", str(unb_cert), "--json",
    ])
    assert r_sw.returncode == 0, r_sw.stderr
    assert "nvidia_swizzle_b128_forall_logRowB" in unb_cert.read_text()
    verify_lean_cert(unb_cert)

    r_ldm = _run_lean([
        "optimize-parametric", "--kind", "swizzle", "--arch", "sm90",
        "--width", "b128", "--access-pattern", "ldmatrix",
        "--min-log-row", "7", "--max-log-row", "9", "--json",
    ])
    assert r_ldm.returncode == 0, r_ldm.stderr
    d_ldm = json.loads(r_ldm.stdout)
    assert d_ldm["synthesized"] is True
    assert d_ldm["access_pattern"] == "ldmatrix"

    # 3. Dual-arch CDNA3+CDNA4 GF(2) XOR parametric synthesis + Lean cert + C++20 header
    gf2_cert = tmp_path / "cdna34_gf2.lean"
    gf2_hpp = tmp_path / "cdna34_gf2.hpp"
    r_gf2 = _run_lean([
        "optimize-parametric", "--kind", "gf2", "--arch", "cdna3And4",
        "--width", "b128", "--min-log-row", "8", "--max-log-row", "10",
        "--name", "cdna34_xor", "--emit-cert", str(gf2_cert), "--out-hpp", str(gf2_hpp), "--json",
    ])
    assert r_gf2.returncode == 0, r_gf2.stderr
    d_gf2 = json.loads(r_gf2.stdout)
    assert d_gf2["synthesized"] is True
    assert d_gf2["verified_points"] == 3
    verify_lean_cert(gf2_cert)

    gpp = shutil.which("g++")
    if gpp is not None:
        drv = tmp_path / "test_gf2.cpp"
        drv.write_text(f"""
#include "{gf2_hpp.name}"
#include <cassert>
static_assert(cdna34_xor_gf2_swizzle_bytes<8>(cdna34_xor_gf2_swizzle_bytes<8>(0x350u)) == 0x350u);
int main() {{
  for (uint32_t x = 0; x < 4096; x += 16)
    assert(cdna34_xor_gf2_swizzle_bytes<9>(cdna34_xor_gf2_swizzle_bytes<9>(x)) == x);
  return 0;
}}
""")
        out_bin = tmp_path / "test_gf2"
        rc = subprocess.run([gpp, "-std=c++20", "-Wall", "-Werror", "-I", str(tmp_path), str(drv), "-o", str(out_bin)], text=True, capture_output=True)
        assert rc.returncode == 0, rc.stderr
        assert subprocess.run([str(out_bin)], text=True, capture_output=True).returncode == 0


def test_compare_flags_parametric_regression(tmp_path: Path):
    good = tmp_path / "before.ptx"
    bad = tmp_path / "after.ptx"
    good.write_text(""".version 8.7
.target sm_90a
.address_size 64
.visible .entry k_param(.param .u32 p_s) {
    .shared .align 16 .b8 smem[16384];
    .reg .b32 %r<8>;
    mov.u32 %r1, %tid.x;
    ld.param.u32 %r2, [p_s];
    mul.lo.u32 %r3, %r1, %r2;
    ld.shared.u32 %r4, [%r3];
    ret;
}
""")
    # Introducing `* 8` makes stride always a multiple of 8B -> ALWAYS_CONFLICT for every p_s
    bad.write_text(""".version 8.7
.target sm_90a
.address_size 64
.visible .entry k_param(.param .u32 p_s) {
    .shared .align 16 .b8 smem[16384];
    .reg .b32 %r<8>;
    mov.u32 %r1, %tid.x;
    ld.param.u32 %r2, [p_s];
    shl.b32 %r5, %r2, 3;
    mul.lo.u32 %r3, %r1, %r5;
    ld.shared.u32 %r4, [%r3];
    ret;
}
""")
    r = _run_py_cli(["diff", str(good), str(bad), "--arch", "sm_90a", "--json"])
    assert r.returncode == 1
    rep = json.loads(r.stdout)
    assert rep["passed"] is False
    assert any("PARAMETRIC REGRESSION" in msg for msg in rep["regressions"])
    r_md = _run_py_cli(["diff", str(good), str(bad), "--arch", "sm_90a", "--markdown"])
    assert r_md.returncode == 1
    assert "| Kernel | Status | Wavefronts |" in r_md.stdout
    assert "| `k_param` |" in r_md.stdout
    assert "- [PARAMETRIC REGRESSION]" in r_md.stdout


def test_real_clang_compiled_cuda_and_hip_dynamic_kernels(tmp_path: Path):
    if shutil.which("clang++") is None:
        pytest.skip("clang++ not available")

    cu = tmp_path / "dyn_kernel.cu"
    cu.write_text("""
extern __shared__ float smem[];

__global__ void dyn_col_load_f32(float* out, int stride) {
    int tid = threadIdx.x;
    out[tid] = smem[tid * stride];
}

__global__ void dyn_col_load_f4(float4* out, int stride_f4) {
    int tid = threadIdx.x;
    float4* s4 = reinterpret_cast<float4*>(smem);
    out[tid] = s4[tid * stride_f4];
}

__global__ void dyn_two_param(float* out, int stride, int base_off) {
    int tid = threadIdx.x;
    out[tid] = smem[base_off + tid * stride];
}
""")
    cu_json = tmp_path / "cu_audit.json"
    rc = _run_py_cli(["audit", str(cu), "--arch", "sm_90a", "--json", str(cu_json)])
    assert rc.returncode == 0, rc.stderr
    cu_doc = json.loads(cu_json.read_text())
    cu_kernels = {k["name"]: k for f in cu_doc.get("files", [cu_doc]) for k in f.get("kernels", [])}
    assert len(cu_kernels) == 3
    for kname, k in cu_kernels.items():
        psites = k.get("parametric_sites") or []
        assert len(psites) >= 1, f"expected >= 1 parametric site in {kname}, got {psites}"
        assert all(ps["periodicity_proved"] is True for ps in psites)
        if "load_f32" in kname:
            assert len(psites) == 1
            assert psites[0]["verdict"] == "CONDITIONAL_BCF"
            assert "% 2 == 1" in psites[0]["precondition"]
        elif "two_param" in kname:
            assert len(psites) == 1
            assert psites[0]["verdict"] == "CONDITIONAL_BCF"
            assert psites[0]["param2_name"] is not None
            assert "independent of" in psites[0]["precondition"]
        else:
            # Depending on clang++ version, float4 load emits 1x ld.shared.v4 (CONDITIONAL_BCF)
            # or 2x ld.shared.u64 (ALWAYS_CONFLICT on 16B stride).
            assert psites[0]["verdict"] in ("CONDITIONAL_BCF", "ALWAYS_CONFLICT")

    hip = tmp_path / "dyn_kernel.hip"
    hip.write_text("""
__shared__ float lds[4096];

__global__ void hip_dyn_col_f32(float* out, int stride) {
    int tid = threadIdx.x;
    out[tid] = lds[tid * stride];
}

__global__ void hip_dyn_col_f4(float4* out, int stride_f4) {
    int tid = threadIdx.x;
    float4* l4 = reinterpret_cast<float4*>(lds);
    out[tid] = l4[tid * stride_f4];
}
""")
    hip_json = tmp_path / "hip_audit.json"
    rh = _run_py_cli(["audit", str(hip), "--arch", "gfx942", "--json", str(hip_json)])
    assert rh.returncode == 0, rh.stderr
    hip_doc = json.loads(hip_json.read_text())
    hip_kernels = {k["name"]: k for f in hip_doc.get("files", [hip_doc]) for k in f.get("kernels", [])}
    assert len(hip_kernels) == 2
    for kname, k in hip_kernels.items():
        psites = k.get("parametric_sites") or []
        assert len(psites) >= 1, f"expected >= 1 parametric site in {kname}, got {psites}"
        assert all(ps["periodicity_proved"] is True for ps in psites)
        if "f32" in kname:
            assert psites[0]["verdict"] == "CONDITIONAL_BCF"
            assert "% 2 == 1" in psites[0]["precondition"]
        else:
            assert psites[0]["verdict"] in ("CONDITIONAL_BCF", "ALWAYS_CONFLICT")


def test_audit_defaults_param_tag_always_conflict_and_grid_autodiscovery(tmp_path: Path):
    # 1. CONDITIONAL_BCF -> [PARAM] (not [UNVERIFIED]), exit 0 even with --fail-on-conflict
    cond_ptx = tmp_path / "cond.ptx"
    cond_ptx.write_text(""".version 8.7
.target sm_90a
.address_size 64
.visible .entry cond_k(.param .u32 p_s) {
    .shared .align 16 .b8 smem[16384];
    .reg .b32 %r<8>;
    mov.u32 %r1, %tid.x;
    ld.param.u32 %r2, [p_s];
    mul.lo.u32 %r3, %r1, %r2;
    ld.shared.u32 %r4, [%r3];
    ret;
}
""")
    r_cond = _run_py_cli(["audit", str(cond_ptx), "--arch", "sm_90a", "--fail-on-conflict"])
    assert r_cond.returncode == 0, r_cond.stdout + r_cond.stderr
    assert "[PARAM]" in r_cond.stdout
    assert "[UNVERIFIED]" not in r_cond.stdout

    # 2. ALWAYS_CONFLICT (periodicity_proved=True) -> [WARN] and fails --fail-on-conflict
    bad_ptx = tmp_path / "always_bad.ptx"
    bad_ptx.write_text(""".version 8.7
.target sm_90a
.address_size 64
.visible .entry always_bad_k(.param .u32 p_s) {
    .shared .align 16 .b8 smem[16384];
    .reg .b32 %r<8>;
    mov.u32 %r1, %tid.x;
    ld.param.u32 %r2, [p_s];
    shl.b32 %r5, %r2, 3;
    mul.lo.u32 %r3, %r1, %r5;
    ld.shared.u32 %r4, [%r3];
    ret;
}
""")
    r_bad = _run_py_cli(["audit", str(bad_ptx), "--arch", "sm_90a", "--fail-on-conflict"])
    assert r_bad.returncode == 1, r_bad.stdout + r_bad.stderr
    assert "[WARN]" in r_bad.stdout
    assert "conflicts=1" in r_bad.stdout

    # 3. Auto-discovered .tilecert-grid.json in target directory
    good_dir = tmp_path / "repo_good"
    good_dir.mkdir()
    (good_dir / ".tilecert-grid.json").write_text(json.dumps({
        "arch": "sm90",
        "width": "b128",
        "points": [
            {"param_n": 128, "B": 3, "M": 4, "S": 3, "row_bytes": 128},
            {"param_n": 256, "B": 3, "M": 4, "S": 4, "row_bytes": 256},
        ],
    }))
    r_gok = _run_py_cli(["audit", str(good_dir)])
    assert r_gok.returncode == 0, r_gok.stdout + r_gok.stderr
    assert "[PASS]" in r_gok.stdout and "2 points verified" in r_gok.stdout

    bad_dir = tmp_path / "repo_bad"
    bad_dir.mkdir()
    (bad_dir / ".tilecert-grid.json").write_text(json.dumps({
        "arch": "sm90",
        "width": "b128",
        "points": [
            {"param_n": 16384, "B": 4, "M": 4, "S": 3, "row_bytes": 16384},
        ],
    }))
    sarif_out = tmp_path / "grid.sarif"
    r_gbad = _run_py_cli(["audit", str(bad_dir), "--sarif", str(sarif_out)])
    assert r_gbad.returncode == 1
    assert "[FAIL]" in r_gbad.stdout and "non_bijective_swizzle" in r_gbad.stdout
    sarif = json.loads(sarif_out.read_text())
    assert any(res["ruleId"] == "tilecert/parametric-grid-failure" for res in sarif["runs"][0]["results"])


def test_layer2_realworld_fp_and_soundness_guards(tmp_path: Path):
    """Regression tests for real-world corpus bugs caught against FlashAttention-3 / TensorRT-LLM / AMD."""
    # 1. Indirect register `ld.param [%rd1+16]` must NOT be treated as a uniform kernel param
    indirect_ptx = tmp_path / "indirect_param.ptx"
    indirect_ptx.write_text(""".version 8.7
.target sm_90a
.address_size 64
.visible .entry indirect_k(.param .u64 p_buf) {
    .shared .align 16 .b8 smem[16384];
    .reg .b32 %r<8>;
    .reg .b64 %rd<4>;
    mov.u32 %r1, %tid.x;
    ld.param.u64 %rd1, [p_buf];
    ld.param.u32 %r2, [%rd1+16];
    mul.lo.u32 %r3, %r1, %r2;
    shl.b32 %r4, %r3, 2;
    ld.shared.u32 %r5, [%r4];
    ret;
}
""")
    r_ind = _run_lean(["audit-ptx", str(indirect_ptx), "--arch", "sm_90a", "--json"])
    assert r_ind.returncode == 0, r_ind.stderr
    assert json.loads(r_ind.stdout)["kernels"][0]["parametric_sites"] == []

    # 2. Distinct struct field offsets `[p_struct+0]` vs `[p_struct+8]` must NOT alias
    struct_ptx = tmp_path / "struct_param.ptx"
    struct_ptx.write_text(""".version 8.7
.target sm_90a
.address_size 64
.visible .entry struct_k(.param .align 8 .b8 p_struct[16]) {
    .shared .align 16 .b8 smem[16384];
    .reg .b32 %r<8>;
    mov.u32 %r1, %tid.x;
    ld.param.u32 %r2, [p_struct+0];
    ld.param.u32 %r3, [p_struct+8];
    mul.lo.u32 %r4, %r1, %r2;
    add.u32 %r5, %r4, %r3;
    ld.shared.u32 %r6, [%r5];
    ret;
}
""")
    r_st = _run_lean(["audit-ptx", str(struct_ptx), "--arch", "sm_90a", "--json"])
    assert r_st.returncode == 0, r_st.stderr
    ps_st = json.loads(r_st.stdout)["kernels"][0]["parametric_sites"]
    assert len(ps_st) == 1
    assert ps_st[0]["param_name"] == "p_struct"
    assert ps_st[0]["param2_name"] == "p_struct+8"

    # 3. Parametric `atom.shared` contention must NOT fail `--fail-on-conflict`
    atom_ptx = tmp_path / "param_atom.ptx"
    atom_ptx.write_text(""".version 8.7
.target sm_90a
.address_size 64
.visible .entry param_atom_k(.param .u32 p_off) {
    .shared .align 16 .b8 smem[16384];
    .reg .b32 %r<8>;
    ld.param.u32 %r2, [p_off];
    shl.b32 %r3, %r2, 2;
    atom.shared.add.u32 %r4, [%r3], 1;
    ret;
}
""")
    r_at = _run_py_cli(["audit", str(atom_ptx), "--arch", "sm_90a", "--fail-on-conflict"])
    assert r_at.returncode == 0, r_at.stdout + r_at.stderr
    assert "[WARN]" not in r_at.stdout
    r_at_j = _run_lean(["audit-ptx", str(atom_ptx), "--arch", "sm_90a", "--json"])
    ps_at = json.loads(r_at_j.stdout)["kernels"][0]["parametric_sites"]
    assert len(ps_at) == 1 and ps_at[0]["kind"] == "atomic"

    # 4. AMD stale-register overwrite (`ds_read` overwriting a kernarg-derived reg) must clear vSym
    amd_stale = tmp_path / "amd_stale.s"
    amd_stale.write_text("""\t.amdgcn_target "amdgcn-amd-amdhsa--gfx950"
\t.globl\tamd_stale_reg
\t.type\tamd_stale_reg,@function
amd_stale_reg:
\ts_load_dword s4, s[0:1], 0x10
\ts_waitcnt lgkmcnt(0)
\tv_mul_lo_u32 v2, v0, s4
\tds_read_b32 v2, v2
\ts_waitcnt lgkmcnt(0)
\tds_read_b32 v5, v2
\ts_endpgm
""")
    r_amd = _run_lean(["audit-amdgpu", str(amd_stale), "--arch", "gfx950", "--json"])
    assert r_amd.returncode == 0, r_amd.stderr
    ps_amd = json.loads(r_amd.stdout)["kernels"][0]["parametric_sites"]
    # First ds_read is parametric (`v0 * kernarg_0x10`); second ds_read uses data loaded into v2 and MUST NOT inherit stale vSym!
    assert len(ps_amd) == 1
    assert ps_amd[0]["kind"] == "load"


def test_periodicity_gap_closed_uniform_shift_bv_decide_and_strict(tmp_path: Path, verify_lean_cert):
    """Verify all three closures of the bounded-sample periodicity gap:
    1) Warp-uniform abstraction proves non-periodic uniform base offsets (min/div/shr) universally.
    2) Exact wider power-of-2 bit-window periodicity proves constant shr/bfe/pow2-div/rem exactly.
    3) Exact BitVec 32 `bv_decide` certificates typecheck in Lean 4 over all 2^32 values, and
       `--strict` passes proved parametric sites while failing unproved bounded-sample sites."""
    # 1. Warp-uniform non-periodic base offset: (min(p, 16) << 2) + (tid.x << 2)
    unif_ptx = tmp_path / "uniform_min.ptx"
    unif_cert = tmp_path / "uniform_min_cert.lean"
    unif_ptx.write_text(""".version 8.7
.target sm_90a
.address_size 64
.visible .entry unif_min_k(.param .u32 p_n) {
    .shared .align 16 .b8 smem[16384];
    .reg .b32 %r<8>;
    mov.u32 %r1, %tid.x;
    ld.param.u32 %r2, [p_n];
    min.u32 %r3, %r2, 16;
    shl.b32 %r4, %r3, 2;
    shl.b32 %r5, %r1, 2;
    add.u32 %r6, %r4, %r5;
    ld.shared.u32 %r7, [%r6];
    ret;
}
""")
    r_u = _run_lean(["audit-ptx", str(unif_ptx), "--arch", "sm_90a", "--strict", "--json", "--emit-cert", str(unif_cert)])
    assert r_u.returncode == 0, r_u.stderr + r_u.stdout
    du = json.loads(r_u.stdout)["kernels"][0]
    assert du["errors"] == []
    assert len(du["parametric_sites"]) == 1
    ps_u = du["parametric_sites"][0]
    assert ps_u["verdict"] == "ALWAYS_BCF"
    assert ps_u["periodicity_proved"] is True
    assert ps_u["proof_method"] == "uniform_abstracted"
    cert_txt = unif_cert.read_text()
    assert "import Std.Tactic.BVDecide" in cert_txt
    assert "maskedBankConflictFree_of_bv32_w1" in cert_txt
    assert "bv_decide" in cert_txt
    verify_lean_cert(unif_cert, allow_bv_decide=True)

    # 2. Exact wider power-of-2 bit-window periodicity: ((p >> 4) * tid.x) << 2 (period 512)
    shr_ptx = tmp_path / "shr_exact.ptx"
    shr_ptx.write_text(""".version 8.7
.target sm_90a
.address_size 64
.visible .entry shr_exact_k(.param .u32 p_n) {
    .shared .align 16 .b8 smem[16384];
    .reg .b32 %r<8>;
    mov.u32 %r1, %tid.x;
    ld.param.u32 %r2, [p_n];
    shr.u32 %r3, %r2, 4;
    mul.lo.u32 %r4, %r1, %r3;
    shl.b32 %r5, %r4, 2;
    ld.shared.u32 %r6, [%r5];
    ret;
}
""")
    r_s = _run_lean(["audit-ptx", str(shr_ptx), "--arch", "sm_90a", "--json"])
    assert r_s.returncode == 0, r_s.stderr + r_s.stdout
    ps_s = json.loads(r_s.stdout)["kernels"][0]["parametric_sites"][0]
    assert ps_s["periodicity_proved"] is True
    assert ps_s["proof_method"] == "periodic_exact"
    assert ps_s["verdict"] == "CONDITIONAL_BCF"
    assert ps_s["modulus"] == 512

    # 2b. Shifted XOR swizzle `((p >> 4) ^ tid.x) << 2`: ALWAYS_BCF with exact period 512 -> passes --strict!
    shr_bcf_ptx = tmp_path / "shr_xor_bcf.ptx"
    shr_bcf_ptx.write_text(""".version 8.7
.target sm_90a
.address_size 64
.visible .entry shr_xor_bcf_k(.param .u32 p_n) {
    .shared .align 16 .b8 smem[16384];
    .reg .b32 %r<8>;
    mov.u32 %r1, %tid.x;
    ld.param.u32 %r2, [p_n];
    shr.u32 %r3, %r2, 4;
    xor.b32 %r4, %r1, %r3;
    shl.b32 %r5, %r4, 2;
    ld.shared.u32 %r6, [%r5];
    ret;
}
""")
    r_sb = _run_lean(["audit-ptx", str(shr_bcf_ptx), "--arch", "sm_90a", "--strict", "--json"])
    assert r_sb.returncode == 0, r_sb.stderr + r_sb.stdout
    ps_sb = json.loads(r_sb.stdout)["kernels"][0]["parametric_sites"][0]
    assert ps_sb["periodicity_proved"] is True
    assert ps_sb["proof_method"] == "periodic_exact"
    assert ps_sb["verdict"] == "ALWAYS_BCF"
    assert ps_sb["modulus"] == 512

    # 3. Truly non-periodic op (`div.u32 %r2, 3`) -> bounded_sample MUST fail `--strict`!
    div_ptx = tmp_path / "div_strict.ptx"
    div_ptx.write_text(""".version 8.7
.target sm_90a
.address_size 64
.visible .entry div_strict_k(.param .u32 p_n) {
    .shared .align 16 .b8 smem[16384];
    .reg .b32 %r<8>;
    mov.u32 %r1, %tid.x;
    ld.param.u32 %r2, [p_n];
    div.u32 %r3, %r2, 3;
    mul.lo.u32 %r4, %r1, %r3;
    shl.b32 %r5, %r4, 2;
    ld.shared.u32 %r6, [%r5];
    ret;
}
""")
    r_strict = _run_lean(["audit-ptx", str(div_ptx), "--arch", "sm_90a", "--strict", "--json"])
    assert r_strict.returncode == 1
    kd = json.loads(r_strict.stdout)["kernels"][0]
    assert any("bounded sampling" in e for e in kd["errors"]), kd["errors"]

    # 4. AMDGPU CDNA4 warp-uniform non-periodic offset + `bv_decide` certificate check
    amd_unif = tmp_path / "amd_unif_min.s"
    amd_cert = tmp_path / "amd_unif_min_cert.lean"
    amd_unif.write_text("""\t.amdgcn_target "amdgcn-amd-amdhsa--gfx950"
\t.globl\tamd_unif_min
\t.type\tamd_unif_min,@function
amd_unif_min:
\ts_load_dword s4, s[0:1], 0x10
\ts_waitcnt lgkmcnt(0)
\tv_min_u32 v3, 16, s4
\tv_lshlrev_b32_e32 v3, 2, v3
\tv_lshl_add_u32 v4, v0, 2, v3
\tds_read_b32 v5, v4
\ts_endpgm
""")
    r_au = _run_lean(["audit-amdgpu", str(amd_unif), "--arch", "gfx950", "--strict", "--json", "--emit-cert", str(amd_cert)])
    assert r_au.returncode == 0, r_au.stderr + r_au.stdout
    dau = json.loads(r_au.stdout)["kernels"][0]
    assert dau["errors"] == []
    assert len(dau["parametric_sites"]) == 1
    assert dau["parametric_sites"][0]["periodicity_proved"] is True
    assert dau["parametric_sites"][0]["proof_method"] == "uniform_abstracted"
    amd_cert_txt = amd_cert.read_text()
    assert "maskedAmdLdsConflictFree_of_bv32_cdna4_w1" in amd_cert_txt
    assert "bv_decide" in amd_cert_txt
    verify_lean_cert(amd_cert, allow_bv_decide=True)

    # 5. Text summary visibility: Lean CLI + Python CLI surface param_bcf/param_cond/param_conf and [proof=...]
    r_txt_ptx = _run_lean(["audit-ptx", str(unif_ptx), "--arch", "sm_90a"])
    assert r_txt_ptx.returncode == 0
    assert "[proof=uniform_abstracted]" in r_txt_ptx.stdout
    assert "param_bcf=1 param_cond=0 param_conf=0" in r_txt_ptx.stdout

    r_txt_amd = _run_lean(["audit-amdgpu", str(amd_unif), "--arch", "gfx950"])
    assert r_txt_amd.returncode == 0
    assert "[proof=uniform_abstracted]" in r_txt_amd.stdout
    assert "param_bcf=1 param_cond=0 param_conf=0" in r_txt_amd.stdout

    r_py_txt = _run_py_cli(["audit", str(shr_ptx), "--arch", "sm_90a"])
    assert r_py_txt.returncode == 0
    assert "[proof=periodic_exact]" in r_py_txt.stdout
    assert "param_bcf=0 param_cond=1 param_conf=0" in r_py_txt.stdout


def test_bv_decide_certs_multi_width_aligned_and_2param(tmp_path: Path, verify_lean_cert):
    """Verify emitted BitVec 32 `bv_decide` certificates typecheck in Lean 4 across
    PTX b64 (aligned byte-pointer `halign_p`), PTX b128 2-param (`halign_p2`), and
    AMDGPU CDNA4 b64 (`halign_p`)."""
    # 1. PTX b64 with 8B-aligned byte offset `p_base`: p_base + (tid.x << 3)
    ptx_b64 = tmp_path / "ptx_b64_aligned.ptx"
    cert_b64 = tmp_path / "ptx_b64_cert.lean"
    ptx_b64.write_text(""".version 8.7
.target sm_90a
.address_size 64
.visible .entry b64_aligned_k(.param .u32 p_base) {
    .shared .align 16 .b8 smem[16384];
    .reg .b32 %r<8>;
    mov.u32 %r1, %tid.x;
    ld.param.u32 %r2, [p_base];
    shl.b32 %r3, %r1, 3;
    add.u32 %r4, %r2, %r3;
    ld.shared.v2.u32 {%r5, %r6}, [%r4];
    ret;
}
""")
    r1 = _run_lean(["audit-ptx", str(ptx_b64), "--arch", "sm_90a", "--strict", "--json", "--emit-cert", str(cert_b64)])
    assert r1.returncode == 0, r1.stderr + r1.stdout
    c1 = cert_b64.read_text()
    assert "maskedBankConflictFree_of_bv32_b64" in c1, c1
    assert "(halign_p : (p &&& 7#32) = 0#32)" in c1, c1
    verify_lean_cert(cert_b64, allow_bv_decide=True)

    # 2. PTX b128 2-param: ((p1 >> 4) << 4) + p2_base + (tid.x << 4) where p2_base is 16B-aligned
    ptx_b128 = tmp_path / "ptx_b128_2p.ptx"
    cert_b128 = tmp_path / "ptx_b128_cert.lean"
    ptx_b128.write_text(""".version 8.7
.target sm_90a
.address_size 64
.visible .entry b128_2p_k(.param .u32 p_idx, .param .u32 p_base) {
    .shared .align 16 .b8 smem[16384];
    .reg .b32 %r<12>;
    mov.u32 %r1, %tid.x;
    ld.param.u32 %r2, [p_idx];
    ld.param.u32 %r3, [p_base];
    shr.u32 %r4, %r2, 4;
    shl.b32 %r5, %r4, 4;
    shl.b32 %r6, %r1, 4;
    add.u32 %r7, %r5, %r3;
    add.u32 %r8, %r7, %r6;
    ld.shared.v4.u32 {%r8, %r9, %r10, %r11}, [%r8];
    ret;
}
""")
    r2 = _run_lean(["audit-ptx", str(ptx_b128), "--arch", "sm_90a", "--strict", "--json", "--emit-cert", str(cert_b128)])
    assert r2.returncode == 0, r2.stderr + r2.stdout
    c2 = cert_b128.read_text()
    assert "maskedBankConflictFree_of_bv32_b128" in c2, c2
    assert "(p1 p2 : BitVec 32)" in c2, c2
    assert "(halign_p2 : (p2 &&& 15#32) = 0#32)" in c2, c2
    verify_lean_cert(cert_b128, allow_bv_decide=True)

    # 3. AMDGPU CDNA4 b64 (`ds_read_b64`) with 8B-aligned kernarg byte offset
    amd_b64 = tmp_path / "amd_b64_aligned.s"
    cert_amd_b64 = tmp_path / "amd_b64_cert.lean"
    amd_b64.write_text("""\t.amdgcn_target "amdgcn-amd-amdhsa--gfx950"
\t.globl\tamd_b64_aligned
\t.type\tamd_b64_aligned,@function
amd_b64_aligned:
\ts_load_dword s4, s[0:1], 0x10
\ts_waitcnt lgkmcnt(0)
\tv_lshl_add_u32 v4, v0, 3, s4
\tds_read_b64 v[6:7], v4
\ts_endpgm
""")
    r3 = _run_lean(["audit-amdgpu", str(amd_b64), "--arch", "gfx950", "--strict", "--json", "--emit-cert", str(cert_amd_b64)])
    assert r3.returncode == 0, r3.stderr + r3.stdout
    c3 = cert_amd_b64.read_text()
    assert "maskedAmdLdsConflictFree_of_bv32_cdna4_b64" in c3, c3
    assert "(halign_p : (p &&& 7#32) = 0#32)" in c3, c3
    verify_lean_cert(cert_amd_b64, allow_bv_decide=True)


def test_parametric_soundness_counterexamples_rejected(tmp_path: Path):
    """Permanent negative regressions for broadcast-dependent periodicity, sampled affine
    recognition, custom-grid access-width/alignment/bounds checks, malformed grid JSON,
    and truthful native JSON provenance (no hardcoded `lean_verified: true`)."""
    # 1a. Broadcast-dependent low-7-bit counterexample: a(l, p) = l * (p & 256)
    # Low 7 bits are always 0, so naive mod-128 checks p in [128..255] (broadcast, 0 conflicts)
    # and misses p = 256 (32-way conflict!). Full-32-bit periodicity (period 512) MUST catch it!
    p1a = tmp_path / "bcast_p256.ptx"
    p1a.write_text(""".version 8.7
.target sm_90a
.address_size 64
.visible .entry bcast_p256_k(.param .u32 p_n) {
    .shared .align 16 .b8 smem[16384];
    .reg .b32 %r<8>;
    mov.u32 %r1, %tid.x;
    ld.param.u32 %r2, [p_n];
    and.b32 %r3, %r2, 256;
    mul.lo.u32 %r4, %r1, %r3;
    ld.shared.u32 %r5, [%r4];
    ret;
}
""")
    r1a = _run_lean(["audit-ptx", str(p1a), "--arch", "sm_90a", "--strict", "--json"])
    assert r1a.returncode == 1, r1a.stdout + r1a.stderr
    ps1a = json.loads(r1a.stdout)["kernels"][0]["parametric_sites"][0]
    assert ps1a["verdict"] == "CONDITIONAL_BCF", ps1a
    assert ps1a["worst_way"] == 32, ps1a
    assert ps1a["modulus"] == 512, ps1a

    # 1b. High-bit broadcast counterexample above 2^10 window: a(l, p) = l * (p & 65536)
    # Must NOT mark periodicity_proved=True or pass --strict!
    p1b = tmp_path / "bcast_p65536.ptx"
    p1b.write_text(""".version 8.7
.target sm_90a
.address_size 64
.visible .entry bcast_p65536_k(.param .u32 p_n) {
    .shared .align 16 .b8 smem[16384];
    .reg .b32 %r<8>;
    mov.u32 %r1, %tid.x;
    ld.param.u32 %r2, [p_n];
    and.b32 %r3, %r2, 65536;
    mul.lo.u32 %r4, %r1, %r3;
    ld.shared.u32 %r5, [%r4];
    ret;
}
""")
    r1b = _run_lean(["audit-ptx", str(p1b), "--arch", "sm_90a", "--strict", "--json"])
    assert r1b.returncode == 1, r1b.stdout + r1b.stderr
    ps1b = json.loads(r1b.stdout)["kernels"][0]["parametric_sites"][0]
    assert ps1b["periodicity_proved"] is False, ps1b
    assert ps1b["proof_method"] == "bounded_sample", ps1b

    # 1c. Full-word periodic with high mulG: a(l, p) = l * ((p & 127) * 128)
    # paramMulPow2 must NOT shrink full-word period 128 down to 1 and miss p=129 (32-way conflict)!
    p1c = tmp_path / "bcast_mul128.ptx"
    p1c.write_text(""".version 8.7
.target sm_90a
.address_size 64
.visible .entry bcast_mul128_k(.param .u32 p_n) {
    .shared .align 16 .b8 smem[32768];
    .reg .b32 %r<8>;
    mov.u32 %r1, %tid.x;
    ld.param.u32 %r2, [p_n];
    and.b32 %r3, %r2, 127;
    shl.b32 %r4, %r3, 7;
    mul.lo.u32 %r5, %r1, %r4;
    ld.shared.u32 %r6, [%r5];
    ret;
}
""")
    r1c = _run_lean(["audit-ptx", str(p1c), "--arch", "sm_90a", "--strict", "--json"])
    assert r1c.returncode == 1, r1c.stdout + r1c.stderr
    ps1c = json.loads(r1c.stdout)["kernels"][0]["parametric_sites"][0]
    assert ps1c["verdict"] == "CONDITIONAL_BCF", ps1c
    assert ps1c["worst_way"] == 32, ps1c

    # 2. Sampled affine recognition counterexample: a(l, p) = 4 * l * (p + ((p & 2) >> 1))
    # Matches 4*l*p at p in {128, 129, 132, 136}, but at p = 3 actual stride is 16 (4-way conflict!).
    # Structural matcher MUST refuse to emit an affine theorem for 4*l*p!
    p2 = tmp_path / "affine_trap.ptx"
    cert2 = tmp_path / "affine_trap_cert.lean"
    p2.write_text(""".version 8.7
.target sm_90a
.address_size 64
.visible .entry affine_trap_k(.param .u32 p_n) {
    .shared .align 16 .b8 smem[16384];
    .reg .b32 %r<10>;
    mov.u32 %r1, %tid.x;
    ld.param.u32 %r2, [p_n];
    and.b32 %r3, %r2, 2;
    shr.u32 %r4, %r3, 1;
    add.u32 %r5, %r2, %r4;
    mul.lo.u32 %r6, %r1, %r5;
    shl.b32 %r7, %r6, 2;
    ld.shared.u32 %r8, [%r7];
    ret;
}
""")
    r2 = _run_lean(["audit-ptx", str(p2), "--arch", "sm_90a", "--json", "--emit-cert", str(cert2)])
    assert r2.returncode == 0, r2.stdout + r2.stderr
    ps2 = json.loads(r2.stdout)["kernels"][0]["parametric_sites"][0]
    assert 3 not in ps2["good_residues"], ps2
    assert 3 in ps2["bad_residues"], ps2
    c2_txt = cert2.read_text()
    assert "nvidia_col_stride_b32_bcf_iff" not in c2_txt, c2_txt

    # 3a. Custom grid counterexample: w=b128 (16B) with vec_bytes=4, buf_bytes=500 -> MUST FAIL!
    g_mismatch = tmp_path / "grid_vec_mismatch.json"
    g_mismatch.write_text(json.dumps({
        "arch": "sm90",
        "width": "b128",
        "points": [{"B": 0, "M": 2, "S": 0, "row_bytes": 16, "vec_bytes": 4, "buf_bytes": 500}],
    }))
    r3a = _run_lean(["check-parametric", "--grid-file", str(g_mismatch), "--json"])
    assert r3a.returncode == 1, r3a.stdout + r3a.stderr
    d3a = json.loads(r3a.stdout)
    assert d3a["verified"] is False
    assert d3a["counterexample"]["reason"] == "vector_alignment_broken", d3a

    # 3b. Custom grid OOB counterexample: w=b128, vec_bytes=16, row_bytes=16, buf_bytes=500 -> lane 31 reaches 512!
    g_oob = tmp_path / "grid_oob.json"
    g_oob.write_text(json.dumps({
        "arch": "sm90",
        "width": "b128",
        "points": [{"B": 0, "M": 4, "S": 0, "row_bytes": 16, "vec_bytes": 16, "buf_bytes": 500}],
    }))
    r3b = _run_lean(["check-parametric", "--grid-file", str(g_oob), "--json"])
    assert r3b.returncode == 1, r3b.stdout + r3b.stderr
    d3b = json.loads(r3b.stdout)
    assert d3b["verified"] is False
    assert d3b["counterexample"]["reason"] in ("buffer_span_mismatch", "out_of_bounds_access"), d3b

    # 3c. Custom grid misaligned row_bytes=12 for b128 -> MUST FAIL alignment check!
    g_misalign = tmp_path / "grid_misalign.json"
    g_misalign.write_text(json.dumps({
        "arch": "sm90",
        "width": "b128",
        "points": [{"B": 0, "M": 4, "S": 0, "row_bytes": 12, "vec_bytes": 16, "buf_bytes": 1024}],
    }))
    r3c = _run_lean(["check-parametric", "--grid-file", str(g_misalign), "--json"])
    assert r3c.returncode == 1, r3c.stdout + r3c.stderr
    d3c = json.loads(r3c.stdout)
    assert d3c["verified"] is False
    assert d3c["counterexample"]["reason"] == "vector_alignment_broken", d3c

    # 3d. Malformed grid point MUST return exit 2 instead of silently dropping!
    g_bad = tmp_path / "grid_malformed.json"
    g_bad.write_text(json.dumps({
        "arch": "sm90",
        "width": "b128",
        "points": [
            {"B": 3, "M": 4, "S": 3, "row_bytes": 128},
            {"B": 3, "M": 4},
        ],
    }))
    r3d = _run_lean(["check-parametric", "--grid-file", str(g_bad), "--json"])
    assert r3d.returncode == 2, r3d.stdout + r3d.stderr
    assert "malformed" in r3d.stderr.lower(), r3d.stderr

    # 3e. --stride-param with --emit-cert MUST fail loudly (exit 2) instead of silently skipping cert!
    r3e = _run_lean(["check-parametric", "--stride-param", "N", "--emit-cert", str(tmp_path / "sp.lean")])
    assert r3e.returncode == 2, r3e.stdout + r3e.stderr

    # 4. Conflicting PTX site MUST NOT emit `"lean_verified": true`!
    p_conf = tmp_path / "conf_prov.ptx"
    p_conf.write_text(""".version 8.7
.target sm_90a
.address_size 64
.visible .entry conf_prov_k() {
    .shared .align 16 .b8 smem[8192];
    .reg .b32 %r<4>;
    mov.u32 %r1, %tid.x;
    shl.b32 %r2, %r1, 7;
    ld.shared.u32 %r3, [%r2];
    ret;
}
""")
    r4 = _run_lean(["audit-ptx", str(p_conf), "--arch", "sm_90a", "--json"])
    assert r4.returncode == 0
    s4 = json.loads(r4.stdout)["kernels"][0]["smem_site_reports"][0]
    assert s4["bank_conflict_free"] is False
    assert s4["evaluator"] == "tilecert_lean_native"
    assert s4["cert_replayed"] is False
    assert "lean_verified" not in s4


def test_p0_v3_soundness_and_frontend_counterexamples(tmp_path: Path, verify_lean_cert):
    """Permanent negative regressions for every P0.1-P0.9 counterexample:
    right-shift period shrinking, uniform-abstraction alignment sampling,
    parametric unresolved-guard compaction & total_wavefronts, AMD CDNA4 store
    repair, AMD symbolic dual-request ds_read2_b64, whitespace JSON parsing,
    AMD b256 rejection, vacuous elem_bytes>=period padding, CFG %q / @%p exit,
    and uniform JSON provenance."""
    # P0.1: a(l, p) = 4*l*(1 + 2*p + ((p >> 5) & 1)) -> conflicts at p=32 (word stride 66, 2-way)!
    p_shr5 = tmp_path / "shr5_mul4.ptx"
    p_shr5.write_text(""".version 8.7
.target sm_90a
.address_size 64
.visible .entry shr5_mul4_k(.param .u32 p_n) {
    .shared .align 16 .b8 smem[16384];
    .reg .b32 %r<12>;
    mov.u32 %r1, %tid.x;
    ld.param.u32 %r2, [p_n];
    shl.b32 %r3, %r2, 1;
    shr.u32 %r4, %r2, 5;
    and.b32 %r5, %r4, 1;
    add.u32 %r6, %r3, %r5;
    add.u32 %r7, %r6, 1;
    mul.lo.u32 %r8, %r1, %r7;
    shl.b32 %r9, %r8, 2;
    ld.shared.u32 %r10, [%r9];
    ret;
}
""")
    r1 = _run_lean(["audit-ptx", str(p_shr5), "--arch", "sm_90a", "--strict", "--json"])
    assert r1.returncode == 1, r1.stdout + r1.stderr
    ps1 = json.loads(r1.stdout)["kernels"][0]["parametric_sites"][0]
    assert ps1["verdict"] == "CONDITIONAL_BCF", ps1
    assert ps1["worst_way"] >= 2, ps1
    assert ps1["evaluator"] == "tilecert_lean_native" and ps1["cert_replayed"] is False

    # P0.2: u = p / 5, a(l, p) = 4*l*(1 + (u & 1)) + ((u + 1) & 2) -> aligned 2-way conflict at u=3 (p=16)!
    p_div5 = tmp_path / "unif_div5.ptx"
    p_div5.write_text(""".version 8.7
.target sm_90a
.address_size 64
.visible .entry unif_div5_k(.param .u32 p_n) {
    .shared .align 16 .b8 smem[16384];
    .reg .b32 %r<14>;
    mov.u32 %r1, %tid.x;
    ld.param.u32 %r2, [p_n];
    div.u32 %r3, %r2, 5;
    and.b32 %r4, %r3, 1;
    add.u32 %r5, %r4, 1;
    mul.lo.u32 %r6, %r1, %r5;
    shl.b32 %r7, %r6, 2;
    add.u32 %r8, %r3, 1;
    and.b32 %r9, %r8, 2;
    add.u32 %r10, %r7, %r9;
    ld.shared.u32 %r11, [%r10];
    ret;
}
""")
    r2 = _run_lean(["audit-ptx", str(p_div5), "--arch", "sm_90a", "--strict", "--json"])
    assert r2.returncode == 1, r2.stdout + r2.stderr
    ps2 = json.loads(r2.stdout)["kernels"][0]["parametric_sites"][0]
    assert ps2["verdict"] != "ALWAYS_BCF", ps2

    # P0.3a: Parametric b128 load a(l, p) = 16*(l + (p & 1)) under unresolved lane-dependent FP predicate -> MUST detect compacted conflict!
    p_comp = tmp_path / "param_comp_guard.ptx"
    p_comp.write_text(""".version 8.7
.target sm_90a
.address_size 64
.visible .entry param_comp_k(.param .u32 p_n) {
    .shared .align 16 .b8 smem[16384];
    .reg .b32 %r<12>;
    .reg .f32 %f<4>;
    .reg .pred %p<2>;
    mov.u32 %r1, %tid.x;
    ld.param.u32 %r2, [p_n];
    cvt.rn.f32.u32 %f1, %r1;
    setp.gt.f32 %p1, %f1, 0f00000000;
    and.b32 %r3, %r2, 1;
    add.u32 %r4, %r1, %r3;
    shl.b32 %r5, %r4, 4;
    @%p1 ld.shared.v4.u32 {%r6, %r7, %r8, %r9}, [%r5];
    ret;
}
""")
    r3a = _run_lean(["audit-ptx", str(p_comp), "--arch", "sm_90a", "--strict", "--json"])
    assert r3a.returncode == 1, r3a.stdout + r3a.stderr
    ps3a = json.loads(r3a.stdout)["kernels"][0]["parametric_sites"][0]
    assert ps3a["verdict"] != "ALWAYS_BCF", ps3a

    # P0.3b: Concrete compacted b128 load (0x11111111) reports total_wavefronts == 4 (NOT 6)!
    p_wf = tmp_path / "comp_wf4.ptx"
    p_wf.write_text(""".version 8.7
.target sm_90a
.address_size 64
.visible .entry comp_wf4_k() {
    .shared .align 16 .b8 smem[4096];
    .reg .b32 %r<10>;
    .reg .pred %p<2>;
    mov.u32 %r1, %tid.x;
    and.b32 %r2, %r1, 3;
    setp.eq.u32 %p1, %r2, 0;
    shl.b32 %r3, %r1, 4;
    @%p1 ld.shared.v4.u32 {%r4, %r5, %r6, %r7}, [%r3];
    ret;
}
""")
    r3b = _run_lean(["audit-ptx", str(p_wf), "--arch", "sm_90a", "--json"])
    assert r3b.returncode == 0
    s3b = json.loads(r3b.stdout)["kernels"][0]["smem_site_reports"][0]
    assert s3b["excess_wavefronts"] == 2 and s3b["total_wavefronts"] == 4, s3b

    # P0.4: CDNA4 b64 store a(l) = 256*(l%16) + 8*(l/16) in 4096B LDS -> MUST NOT suggest Swizzle<4,4,4>!
    amd_st = tmp_path / "cdna4_b64_store.s"
    amd_st_cert = tmp_path / "cdna4_b64_store_cert.lean"
    amd_st.write_text("""\t.amdgcn_target "amdgcn-amd-amdhsa--gfx950"
\t.globl\tcdna4_st_k
\t.type\tcdna4_st_k,@function
cdna4_st_k:
\tv_and_b32_e32 v1, 15, v0
\tv_lshlrev_b32_e32 v1, 8, v1
\tv_lshrrev_b32_e32 v2, 4, v0
\tv_lshlrev_b32_e32 v2, 3, v2
\tv_add_u32_e32 v3, v1, v2
\tds_write_b64 v3, v[4:5]
\ts_endpgm
\t.amdhsa_group_segment_fixed_size 4096
""")
    r4 = _run_lean(["audit-amdgpu", str(amd_st), "--arch", "gfx950", "--suggest-fix", "--emit-cert", str(amd_st_cert), "--json"])
    assert r4.returncode in (0, 1), r4.stdout + r4.stderr
    d4 = json.loads(r4.stdout)
    assert len(d4.get("suggested_fixes", [])) == 1, d4
    for fx in d4["suggested_fixes"]:
        assert "Swizzle<4,4,4>" not in fx["fix"], fx
        assert "CDNA4:60->0" in fx["fix"], fx
    cert4_txt = amd_st_cert.read_text()
    assert "Swizzle<4,4,4>" not in cert4_txt, cert4_txt
    assert "MaskedAmdLdsConflictFree .cdna4 .store .b64" in cert4_txt, cert4_txt
    verify_lean_cert(amd_st_cert)

    # P0.5: CDNA4 symbolic dual-request ds_read2_b64 a(l, p) = 16*(l%16) + 8*(p & 1) -> MUST detect 32-bank conflict!
    amd_dual = tmp_path / "cdna4_dual_sym.s"
    amd_dual.write_text("""\t.amdgcn_target "amdgcn-amd-amdhsa--gfx950"
\t.globl\tcdna4_dual_sym_k
\t.type\tcdna4_dual_sym_k,@function
cdna4_dual_sym_k:
\ts_load_dword s4, s[0:1], 0x10
\ts_waitcnt lgkmcnt(0)
\tv_and_b32_e32 v1, 15, v0
\tv_lshlrev_b32_e32 v1, 4, v1
\tv_and_b32_e32 v2, 1, s4
\tv_lshlrev_b32_e32 v2, 3, v2
\tv_add_u32_e32 v3, v1, v2
\tds_read2_b64 v[4:7], v3 offset0:0 offset1:1
\ts_endpgm
""")
    r5 = _run_lean(["audit-amdgpu", str(amd_dual), "--arch", "gfx950", "--strict", "--json"])
    assert r5.returncode == 1, r5.stdout + r5.stderr
    ps5 = json.loads(r5.stdout)["kernels"][0]["parametric_sites"][0]
    assert ps5["verdict"] != "ALWAYS_BCF", ps5
    assert ps5["worst_way"] >= 2, ps5

    # P0.6a: Whitespace before colon `"buf_bytes" :16` MUST be honored (NOT defaulted to 512B)!
    g_ws = tmp_path / "grid_ws_colon.json"
    g_ws.write_text('{"arch":"sm90","width":"b128","points":[{"B":0,"M":4,"S":0,"row_bytes":16,"vec_bytes":16,"buf_bytes" :16}]}')
    r6a = _run_lean(["check-parametric", "--grid-file", str(g_ws), "--json"])
    assert r6a.returncode == 1, r6a.stdout + r6a.stderr
    d6a = json.loads(r6a.stdout)
    assert d6a["verified"] is False
    assert d6a["counterexample"]["reason"] == "out_of_bounds_access", d6a

    # P0.6b: AMD b256 MUST be rejected with exit 2 (not silently narrowed to b128)!
    r6b = _run_lean(["check-parametric", "--stride-param", "N", "--arch", "cdna4", "--width", "b256"])
    assert r6b.returncode == 2, r6b.stdout + r6b.stderr
    r6c = _run_lean(["optimize-parametric", "--kind", "pad", "--arch", "cdna4", "--width", "b256"])
    assert r6c.returncode == 2, r6c.stdout + r6c.stderr

    # P0.7: Vacuous elem_bytes >= period (256 >= 128) MUST return exit 1 (unsolved), NOT all_clean=True!
    r7 = _run_lean(["optimize-parametric", "--kind", "pad", "--arch", "sm90", "--width", "b32", "--elem-bytes", "256", "--json"])
    assert r7.returncode == 1, r7.stdout + r7.stderr
    assert json.loads(r7.stdout)["synthesized"] is False

    # P0.8a: CFG predicate named `%q` overwritten by unmodeled float `setp.eq.f32` MUST NOT emit CFG BCF cert!
    p_qpred = tmp_path / "cfg_qpred.ptx"
    c_qpred = tmp_path / "cfg_qpred_cert.lean"
    p_qpred.write_text(""".version 8.7
.target sm_90a
.address_size 64
.visible .entry cfg_qpred_k(.param .f32 p_x, .param .f32 p_y) {
    .shared .align 16 .b8 smem[4096];
    .reg .b32 %r<10>;
    .reg .f32 %f<4>;
    .reg .pred %q;
    mov.u32 %r0, %tid.x;
    ld.param.f32 %f0, [p_x];
    ld.param.f32 %f1, [p_y];
    setp.eq.u32 %q, %r0, %r0;
    setp.eq.f32 %q, %f0, %f1;
    shl.b32 %r2, %r0, 4;
    @%q ld.shared.v4.u32 {%r4, %r5, %r6, %r7}, [%r2];
    ret;
}
""")
    _run_lean(["audit-ptx", str(p_qpred), "--arch", "sm_90a", "--emit-cert", str(c_qpred)])
    assert "ptx_cfg_cert_theorem" not in c_qpred.read_text(), c_qpred.read_text()

    # P0.8b: Predicated `@%p exit` before contiguous b128 load MUST force compaction (no false CFG BCF cert)!
    p_pexit = tmp_path / "cfg_pexit.ptx"
    c_pexit = tmp_path / "cfg_pexit_cert.lean"
    p_pexit.write_text(""".version 8.7
.target sm_90a
.address_size 64
.visible .entry cfg_pexit_k(.param .f32 p_x) {
    .shared .align 16 .b8 smem[4096];
    .reg .b32 %r<10>;
    .reg .f32 %f<4>;
    .reg .pred %p<2>;
    mov.u32 %r0, %tid.x;
    ld.param.f32 %f0, [p_x];
    setp.gt.f32 %p1, %f0, 0f00000000;
    @%p1 exit;
    shl.b32 %r2, %r0, 4;
    ld.shared.v4.u32 {%r4, %r5, %r6, %r7}, [%r2];
    ret;
}
""")
    _run_lean(["audit-ptx", str(p_pexit), "--arch", "sm_90a", "--emit-cert", str(c_pexit)])
    assert "ptx_cfg_cert_theorem" not in c_pexit.read_text(), c_pexit.read_text()

    # P0.9: --stride-param --json carries explicit native provenance
    r9 = _run_lean(["check-parametric", "--stride-param", "N", "--arch", "sm90", "--width", "b32", "--json"])
    assert r9.returncode == 0
    d9 = json.loads(r9.stdout)
    assert d9["evaluator"] == "tilecert_lean_native" and d9["cert_replayed"] is False, d9


def test_cfg_emit_uniform_multisym_movpred_bfe_and_pruning(tmp_path: Path, verify_lean_cert):
    """Regression & soundness tests for multi-repo whole-CFG lowering upgrades:
    1. Loop-carried uniform address (FlashMLA pattern) emits & replays ptx_cfg_cert_theorem.
    2. Multi-symbol .shared (PyTorch pattern) binds secondary scalar to .uniform & replays.
    3. Negative soundness: secondary .shared symbol with atomic or lane-dependent offset MUST NOT emit CFG cert.
    4. mov.pred %p, -1 and bfe.u32 lowering + float cvt invalidation soundness.
    """
    # 1. Uniform loop-carried broadcast load (FlashMLA pattern) + multi-symbol scalar (PyTorch pattern) + mov.pred -1 + bfe.u32
    p_ok = tmp_path / "cfg_uniform_ok.ptx"
    c_ok = tmp_path / "cfg_uniform_ok_cert.lean"
    p_ok.write_text(""".version 8.7
.target sm_90a
.address_size 64
.visible .entry cfg_uniform_ok_k(.param .u32 p_n) {
    .shared .align 16 .b8 buf[1024];
    .shared .align 4 .u32 scalar_flag;
    .reg .b32 %r<16>;
    .reg .pred %p<4>;
    mov.u32 %r0, %tid.x;
    mov.pred %p1, -1;
    bfe.u32 %r1, %r0, 0, 5;
    shl.b32 %r2, %r1, 2;
    mov.u32 %r3, buf;
    add.s32 %r4, %r3, %r2;
    @%p1 st.shared.u32 [%r4], %r0;
    st.shared.u32 [scalar_flag], %r0;
    ld.shared.u32 %r9, [scalar_flag];
    mov.u32 %r5, buf;
$L_LOOP:
    ld.shared.u32 %r6, [%r5];
    add.s32 %r5, %r5, 4;
    ld.param.u32 %r7, [p_n];
    setp.lt.u32 %p2, %r5, %r7;
    @%p2 bra $L_LOOP;
    ret;
}
""")
    _run_lean(["audit-ptx", str(p_ok), "--arch", "sm_90a", "--emit-cert", str(c_ok)])
    txt_ok = c_ok.read_text()
    assert "ptx_cfg_cert_theorem" in txt_ok, txt_ok
    assert ".withUniformReg" in txt_ok, txt_ok
    assert ".uniform" in txt_ok, txt_ok
    verify_lean_cert(c_ok)

    # 2. Negative soundness: atomic access on secondary .uniform .shared symbol MUST NOT emit CFG cert
    p_atom = tmp_path / "cfg_uniform_atomic_bad.ptx"
    c_atom = tmp_path / "cfg_uniform_atomic_bad_cert.lean"
    p_atom.write_text(""".version 8.7
.target sm_90a
.address_size 64
.visible .entry cfg_uniform_atomic_bad_k() {
    .shared .align 16 .b8 buf[1024];
    .shared .align 4 .u32 scalar_cnt;
    .reg .b32 %r<8>;
    mov.u32 %r0, %tid.x;
    shl.b32 %r1, %r0, 2;
    mov.u32 %r2, buf;
    add.s32 %r3, %r2, %r1;
    st.shared.u32 [%r3], %r0;
    atom.shared.add.u32 %r4, [scalar_cnt], 1;
    ret;
}
""")
    _run_lean(["audit-ptx", str(p_atom), "--arch", "sm_90a", "--emit-cert", str(c_atom)])
    assert "ptx_cfg_cert_theorem" not in c_atom.read_text(), c_atom.read_text()

    # 3. Negative soundness: float cvt.rn.f32.s32 MUST invalidate destination (not be lowered as integer .mov!)
    p_fcvt = tmp_path / "cfg_fcvt_bad.ptx"
    c_fcvt = tmp_path / "cfg_fcvt_bad_cert.lean"
    p_fcvt.write_text(""".version 8.7
.target sm_90a
.address_size 64
.visible .entry cfg_fcvt_bad_k() {
    .shared .align 16 .b8 buf[4096];
    .reg .b32 %r<8>;
    .reg .f32 %f<4>;
    mov.u32 %r0, %tid.x;
    shl.b32 %r1, %r0, 2;
    cvt.rn.f32.s32 %f0, %r1;
    mov.b32 %r2, %f0;
    ld.shared.u32 %r3, [%r2];
    ret;
}
""")
    _run_lean(["audit-ptx", str(p_fcvt), "--arch", "sm_90a", "--emit-cert", str(c_fcvt)])
    assert "ptx_cfg_cert_theorem" not in c_fcvt.read_text(), c_fcvt.read_text()
