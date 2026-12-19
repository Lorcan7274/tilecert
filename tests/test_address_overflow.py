"""Tests for Phase 1: Address-sink 32-bit integer overflow, shift UB, and address div-by-zero."""

from __future__ import annotations

import json
import subprocess
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
LEAN_CLI = REPO_ROOT / ".lake" / "build" / "bin" / "tilecert-lean"


def _run_ptx_overflow(ptx_text: str, tmp_path: Path, extra_args: list[str] | None = None, name: str = "test.ptx"):
    p = tmp_path / name
    p.write_text(ptx_text, encoding="utf-8")
    cmd = [str(LEAN_CLI), "audit-ptx", str(p), "--arch", "sm_90a", "--check-overflow", "--json"]
    if extra_args:
        cmd += extra_args
    r = subprocess.run(cmd, capture_output=True, text=True, check=False)
    assert r.stdout.strip().startswith("{"), f"non-JSON stdout (rc={r.returncode}):\n{r.stdout}\n{r.stderr}"
    return r.returncode, json.loads(r.stdout)


def test_sglang_style_int32_offset_overflow_parametric_and_proved(tmp_path: Path):
    """32-bit mul.lo.s32 over two runtime params widened via cvt.s64.s32 -> global ptr."""
    ptx = """\
.version 8.7
.target sm_90a
.address_size 64
.visible .entry merge_states_bug(
    .param .u64 p_out,
    .param .u32 p_batch,
    .param .u32 p_stride
) {
    .reg .b32 %r<8>;
    .reg .b64 %rd<6>;
    ld.param.u64 %rd1, [p_out];
    ld.param.u32 %r1, [p_batch];
    ld.param.u32 %r2, [p_stride];
    mov.u32 %r3, %tid.x;
    mul.lo.s32 %r4, %r1, %r2;
    add.s32 %r5, %r4, %r3;
    cvt.s64.s32 %rd2, %r5;
    shl.b64 %rd3, %rd2, 2;
    add.s64 %rd4, %rd1, %rd3;
    st.global.u32 [%rd4], %r3;
    ret;
}
"""
    # 1. Without --assume: emits parametric INT32-OFFSET-OVERFLOW warning (not error)
    rc, doc = _run_ptx_overflow(ptx, tmp_path)
    assert rc == 0
    k = doc["kernels"][0]
    ovs = k["overflow_findings"]
    assert len(ovs) == 1
    assert ovs[0]["kind"] == "INT32-OFFSET-OVERFLOW"
    assert ovs[0]["rule_id"] == "tilecert/int32-offset-overflow"
    assert ovs[0]["proved"] is False
    assert any("INT32-OFFSET-OVERFLOW" in w for w in k["warnings"])

    # 2. With concrete overflowing --assume bounds: PROVED error (rc=1)
    rc2, doc2 = _run_ptx_overflow(
        ptx, tmp_path, extra_args=["--assume", "p_batch=100000", "--assume", "p_stride=30000"], name="proved.ptx"
    )
    assert rc2 == 1
    k2 = doc2["kernels"][0]
    assert k2["overflow_findings"][0]["proved"] is True
    assert any("INT32-OFFSET-OVERFLOW" in e for e in k2["errors"])

    # 3. With safe bounded --assume: 0 findings!
    rc3, doc3 = _run_ptx_overflow(
        ptx, tmp_path, extra_args=["--assume", "p_batch=1024", "--assume", "p_stride=4096"], name="safe.ptx"
    )
    assert rc3 == 0
    assert doc3["kernels"][0]["overflow_findings"] == []


def test_cuvs_style_shift_ub_proved_and_sarif(tmp_path: Path):
    """32-bit shl.b32 with shift >= 32 feeding a memory address sink -> PROVED SHIFT-UB."""
    ptx = """\
.version 8.7
.target sm_90a
.address_size 64
.visible .entry shift_ub_k(.param .u64 p_out) {
    .reg .b32 %r<6>;
    .reg .b64 %rd<4>;
    ld.param.u64 %rd1, [p_out];
    mov.u32 %r1, %tid.x;
    shl.b32 %r2, %r1, 32;
    cvt.u64.u32 %rd2, %r2;
    add.s64 %rd3, %rd1, %rd2;
    st.global.u32 [%rd3], %r1;
    ret;
}
"""
    rc, doc = _run_ptx_overflow(ptx, tmp_path)
    assert rc == 1
    k = doc["kernels"][0]
    assert any(ov["kind"] == "SHIFT-UB" and ov["proved"] is True for ov in k["overflow_findings"])
    assert any("SHIFT-UB" in e for e in k["errors"])

    # Also verify SARIF rule ID emission
    p = tmp_path / "test.ptx"
    rs = subprocess.run(
        [str(LEAN_CLI), "audit-ptx", str(p), "--arch", "sm_90a", "--check-overflow", "--format", "sarif"],
        capture_output=True, text=True, check=False,
    )
    sarif = json.loads(rs.stdout)
    rids = [res["ruleId"] for res in sarif["runs"][0]["results"]]
    assert "tilecert/shift-ub" in rids


def test_vllm_style_div_by_zero_unguarded_vs_guarded(tmp_path: Path):
    """Provable `--assume p_kv=0` and unguarded computed divisor flag DIV-BY-ZERO;
    dominating guard and bare `ld.param` dimension pass without noise."""
    ptx_param = """\
.version 8.7
.target sm_90a
.address_size 64
.visible .entry div_param(.param .u64 p_out, .param .u32 p_kv) {
    .reg .b32 %r<6>;
    .reg .b64 %rd<4>;
    ld.param.u64 %rd1, [p_out];
    ld.param.u32 %r1, [p_kv];
    mov.u32 %r2, %tid.x;
    div.u32 %r3, %r2, %r1;
    mul.wide.u32 %rd2, %r3, 4;
    add.s64 %rd3, %rd1, %rd2;
    st.global.u32 [%rd3], %r2;
    ret;
}
"""
    # Bare ld.param dimension without --assume p_kv=0: no false-positive spam
    rc_clean, doc_clean = _run_ptx_overflow(ptx_param, tmp_path, name="div_param_clean.ptx")
    assert rc_clean == 0
    assert doc_clean["kernels"][0]["overflow_findings"] == []

    # With --assume p_kv=0: PROVED DIV-BY-ZERO error (rc=1)
    rc_z, doc_z = _run_ptx_overflow(ptx_param, tmp_path, extra_args=["--assume", "p_kv=0"], name="div_zero.ptx")
    assert rc_z == 1
    assert any(ov["kind"] == "DIV-BY-ZERO" and ov["proved"] is True for ov in doc_z["kernels"][0]["overflow_findings"])

    # Computed divisor containing 0 (`tid.x & 3`) without guard -> WARN DIV-BY-ZERO
    ptx_comp_bad = """\
.version 8.7
.target sm_90a
.address_size 64
.visible .entry div_comp_bad(.param .u64 p_out) {
    .reg .b32 %r<6>;
    .reg .b64 %rd<4>;
    ld.param.u64 %rd1, [p_out];
    mov.u32 %r2, %tid.x;
    and.b32 %r1, %r2, 3;
    div.u32 %r3, %r2, %r1;
    mul.wide.u32 %rd2, %r3, 4;
    add.s64 %rd3, %rd1, %rd2;
    st.global.u32 [%rd3], %r2;
    ret;
}
"""
    rc_cb, doc_cb = _run_ptx_overflow(ptx_comp_bad, tmp_path, name="div_comp_bad.ptx")
    assert rc_cb == 0
    assert any(ov["kind"] == "DIV-BY-ZERO" and ov["proved"] is False for ov in doc_cb["kernels"][0]["overflow_findings"])

    # Same computed divisor WITH dominating `setp.eq` zero-guard -> 0 findings!
    ptx_guarded = """\
.version 8.7
.target sm_90a
.address_size 64
.visible .entry div_ok(.param .u64 p_out) {
    .reg .pred %p<2>;
    .reg .b32 %r<6>;
    .reg .b64 %rd<4>;
    ld.param.u64 %rd1, [p_out];
    mov.u32 %r2, %tid.x;
    and.b32 %r1, %r2, 3;
    setp.eq.u32 %p1, %r1, 0;
    @%p1 bra EXIT;
    div.u32 %r3, %r2, %r1;
    mul.wide.u32 %rd2, %r3, 4;
    add.s64 %rd3, %rd1, %rd2;
    st.global.u32 [%rd3], %r2;
EXIT:
    ret;
}
"""
    rc2, doc2 = _run_ptx_overflow(ptx_guarded, tmp_path, name="div_ok.ptx")
    assert rc2 == 0
    assert doc2["kernels"][0]["overflow_findings"] == []


def test_anti_fp_safe_widening_masked_1d_grid_and_non_address_hash(tmp_path: Path):
    """Negative anti-FP suite: 64-bit mul.wide, masked index, bare 1D grid, and non-address hash."""
    ptx = """\
.version 8.7
.target sm_90a
.address_size 64
.visible .entry safe_patterns(
    .param .u64 p_out,
    .param .u32 p_batch,
    .param .u32 p_stride
) {
    .reg .b32 %r<16>;
    .reg .b64 %rd<12>;
    ld.param.u64 %rd1, [p_out];
    ld.param.u32 %r1, [p_batch];
    ld.param.u32 %r2, [p_stride];
    mov.u32 %r3, %tid.x;
    mov.u32 %r4, %ctaid.x;
    mov.u32 %r5, %ntid.x;

    // 1. Safe 64-bit mul.wide.s32
    mul.wide.s32 %rd2, %r1, %r2;
    shl.b64 %rd3, %rd2, 2;
    add.s64 %rd4, %rd1, %rd3;

    // 2. Masked 32-bit offset (& 0x3ff)
    mul.lo.u32 %r6, %r1, %r2;
    and.b32 %r7, %r6, 1023;
    cvt.u64.u32 %rd5, %r7;
    add.s64 %rd6, %rd4, %rd5;

    // 3. Bare 1D grid index (ctaid.x * ntid.x + tid.x)
    mad.lo.s32 %r8, %r4, %r5, %r3;
    mul.wide.s32 %rd7, %r8, 4;
    add.s64 %rd8, %rd6, %rd7;

    // 4. Non-address payload hash with 32-bit wrap & wide shift (NOT feeding any address!)
    mul.lo.u32 %r9, %r1, %r2;
    shl.b32 %r10, %r9, 33;
    xor.b32 %r11, %r10, %r3;

    st.global.u32 [%rd8], %r11;
    ret;
}
"""
    rc, doc = _run_ptx_overflow(ptx, tmp_path)
    assert rc == 0
    k = doc["kernels"][0]
    assert k["overflow_findings"] == [], f"false positives: {k['overflow_findings']}"
    assert k["errors"] == []


# ---------------------------------------------------------------------------
# Slice 3A: NVIDIA SASS address-sink overflow & shift-UB tests
# ---------------------------------------------------------------------------


def _run_sass_overflow(sass_text: str, tmp_path: Path, extra_args: list[str] | None = None, name: str = "test.sass"):
    p = tmp_path / name
    p.write_text(sass_text, encoding="utf-8")
    cmd = [str(LEAN_CLI), "audit-sass", str(p), "--arch", "sm_90a", "--check-overflow", "--json"]
    if extra_args:
        cmd += extra_args
    r = subprocess.run(cmd, capture_output=True, text=True, check=False)
    assert r.stdout.strip().startswith("{"), f"non-JSON stdout (rc={r.returncode}):\n{r.stdout}\n{r.stderr}"
    return r.returncode, json.loads(r.stdout)


def test_sass_int32_offset_overflow_vs_imad_wide_and_shift_ub(tmp_path: Path):
    """SASS 32-bit IMAD + LEA.HI.X.SX32 flags INT32-OFFSET-OVERFLOW; IMAD.WIDE is safe;
    SHF.L.U32 with shift>=32 flags PROVED SHIFT-UB; non-address hash & LOP3 mask stay silent."""
    sass_bad = """\
\tcode for sm_90a
\tFunction : sass_overflow_bug
/*0000*/                   S2R R0, SR_CTAID.X ;
/*0010*/                   IMAD R2, R0, c[0x0][0x170], RZ ;
/*0020*/                   LEA R4, P0, R2, c[0x0][0x160], 0x2 ;
/*0030*/                   LEA.HI.X.SX32 R5, R2, c[0x0][0x164], RZ, 0x2, P0 ;
/*0040*/                   LDG.E R6, [R4.64] ;
/*0050*/                   EXIT ;
"""
    rc, doc = _run_sass_overflow(sass_bad, tmp_path, name="sass_bad.sass")
    assert rc == 0
    k = doc["kernels"][0]
    assert len(k["overflow_findings"]) == 1
    assert k["overflow_findings"][0]["kind"] == "INT32-OFFSET-OVERFLOW"
    assert k["overflow_findings"][0]["proved"] is False
    assert any("INT32-OFFSET-OVERFLOW" in w for w in k["warnings"])

    # Concrete provable 32-bit overflow in SASS -> PROVED error (rc=1)
    sass_proved = """\
\tcode for sm_90a
\tFunction : sass_proved_overflow
/*0000*/                   MOV R0, 0x10000 ;
/*0010*/                   MOV R1, 0x10000 ;
/*0020*/                   IMAD R2, R0, R1, RZ ;
/*0030*/                   LEA R4, P0, R2, c[0x0][0x160], 0x2 ;
/*0040*/                   LEA.HI.X.SX32 R5, R2, c[0x0][0x164], RZ, 0x2, P0 ;
/*0050*/                   LDG.E R6, [R4.64] ;
/*0060*/                   EXIT ;
"""
    rc_p, doc_p = _run_sass_overflow(sass_proved, tmp_path, name="sass_proved.sass")
    assert rc_p == 1
    kp = doc_p["kernels"][0]
    assert any(ov["kind"] == "INT32-OFFSET-OVERFLOW" and ov["proved"] is True for ov in kp["overflow_findings"])
    assert any("INT32-OFFSET-OVERFLOW" in e for e in kp["errors"])

    # Provable shift UB in SASS + SARIF check
    sass_shift = """\
\tcode for sm_90a
\tFunction : sass_shift_ub
/*0000*/                   S2R R0, SR_TID.X ;
/*0010*/                   SHF.L.U32 R2, R0, 0x20, RZ ;
/*0020*/                   LDS R3, [R2] ;
/*0030*/                   EXIT ;
"""
    rc_s, doc_s = _run_sass_overflow(sass_shift, tmp_path, name="sass_shift.sass")
    assert rc_s == 1
    assert any(ov["kind"] == "SHIFT-UB" and ov["proved"] is True for ov in doc_s["kernels"][0]["overflow_findings"])

    rs = subprocess.run(
        [str(LEAN_CLI), "audit-sass", str(tmp_path / "sass_shift.sass"), "--arch", "sm_90a", "--check-overflow", "--format", "sarif"],
        capture_output=True, text=True, check=False,
    )
    sarif = json.loads(rs.stdout)
    assert "tilecert/shift-ub" in [res["ruleId"] for res in sarif["runs"][0]["results"]]

    # Safe SASS: IMAD.WIDE + LOP3 mask clamp + bare 1D grid + non-address hash -> 0 findings!
    sass_safe = """\
\tcode for sm_90a
\tFunction : sass_safe_patterns
/*0000*/                   S2R R0, SR_CTAID.X ;
/*0010*/                   S2R R1, SR_TID.X ;
/*0020*/                   IMAD.WIDE R4, R0, c[0x0][0x170], c[0x0][0x160] ;
/*0030*/                   IMAD R2, R0, c[0x0][0x170], RZ ;
/*0040*/                   LOP3.LUT R3, R2, 0x3f, RZ, 0xc0, !PT ;
/*0050*/                   LEA R6, P0, R3, R4, 0x2 ;
/*0060*/                   LEA.HI.X.SX32 R7, R3, R5, RZ, 0x2, P0 ;
/*0070*/                   IMAD R9, R0, c[0x0][0x170], RZ ;
/*0080*/                   SHF.L.U32 R10, R9, 0x21, RZ ;
/*0090*/                   STG.E [R6.64], R10 ;
/*00a0*/                   EXIT ;
"""
    rc_ok, doc_ok = _run_sass_overflow(sass_safe, tmp_path, name="sass_safe.sass")
    assert rc_ok == 0
    assert doc_ok["kernels"][0]["overflow_findings"] == []


# ---------------------------------------------------------------------------
# Slice 3B: AMDGPU CDNA3/CDNA4 address-sink overflow & shift-UB tests
# ---------------------------------------------------------------------------


def _run_amd_overflow(asm_text: str, tmp_path: Path, extra_args: list[str] | None = None, name: str = "test.s"):
    p = tmp_path / name
    p.write_text(asm_text, encoding="utf-8")
    cmd = [str(LEAN_CLI), "audit-amdgpu", str(p), "--arch", "gfx942", "--check-overflow", "--json"]
    if extra_args:
        cmd += extra_args
    r = subprocess.run(cmd, capture_output=True, text=True, check=False)
    assert r.stdout.strip().startswith("{"), f"non-JSON stdout (rc={r.returncode}):\n{r.stdout}\n{r.stderr}"
    return r.returncode, json.loads(r.stdout)


def test_amdgpu_int32_offset_overflow_vs_mul_hi_and_shift_ub(tmp_path: Path):
    """AMDGPU 32-bit v_mul_lo_u32 + v_ashrrev_i32 sign-ext flags INT32-OFFSET-OVERFLOW;
    true 64-bit v_mul_lo_u32 + v_mul_hi_u32 is safe; v_lshlrev_b32 shift>=32 flags SHIFT-UB."""
    amd_bad = """\
.amdgcn_target "amdgcn-amd-amdhsa--gfx942"
.amdhsa_kernel amd_overflow_bug
  .amdhsa_group_segment_fixed_size 0
.end_amdhsa_kernel
amd_overflow_bug:
  s_load_dwordx2 s[4:5], s[0:1], 0x0
  s_load_dword s6, s[0:1], 0x10
  s_load_dword s7, s[0:1], 0x14
  v_mov_b32 v2, s6
  v_mul_lo_u32 v3, v2, s7
  v_ashrrev_i32 v4, 31, v3
  v_lshlrev_b64 v[3:4], 2, v[3:4]
  v_add_co_u32 v3, vcc, s4, v3
  v_addc_co_u32 v4, vcc, s5, v4, vcc
  global_load_dword v5, v[3:4], off
  s_endpgm
"""
    rc, doc = _run_amd_overflow(amd_bad, tmp_path, name="amd_bad.s")
    assert rc == 0
    k = doc["kernels"][0]
    assert len(k["overflow_findings"]) == 1
    assert k["overflow_findings"][0]["kind"] == "INT32-OFFSET-OVERFLOW"
    assert k["overflow_findings"][0]["proved"] is False

    # Concrete provable 32-bit overflow -> PROVED error (rc=1)
    amd_proved = """\
.amdgcn_target "amdgcn-amd-amdhsa--gfx942"
.amdhsa_kernel amd_proved_overflow
  .amdhsa_group_segment_fixed_size 0
.end_amdhsa_kernel
amd_proved_overflow:
  s_load_dwordx2 s[4:5], s[0:1], 0x0
  v_mov_b32 v1, 65536
  v_mov_b32 v2, 65536
  v_mul_lo_u32 v3, v1, v2
  v_ashrrev_i32 v4, 31, v3
  v_add_co_u32 v3, vcc, s4, v3
  v_addc_co_u32 v4, vcc, s5, v4, vcc
  global_load_dword v5, v[3:4], off
  s_endpgm
"""
    rc_p, doc_p = _run_amd_overflow(amd_proved, tmp_path, name="amd_proved.s")
    assert rc_p == 1
    assert any(ov["kind"] == "INT32-OFFSET-OVERFLOW" and ov["proved"] is True for ov in doc_p["kernels"][0]["overflow_findings"])

    # Provable shift UB on AMDGPU (`v_lshlrev_b32 dst, 32, src`) + SARIF check
    amd_shift = """\
.amdgcn_target "amdgcn-amd-amdhsa--gfx942"
.amdhsa_kernel amd_shift_ub
  .amdhsa_group_segment_fixed_size 256
.end_amdhsa_kernel
amd_shift_ub:
  v_lshlrev_b32 v2, 32, v0
  ds_read_b32 v3, v2
  s_endpgm
"""
    rc_s, doc_s = _run_amd_overflow(amd_shift, tmp_path, name="amd_shift.s")
    assert rc_s == 1
    assert any(ov["kind"] == "SHIFT-UB" and ov["proved"] is True for ov in doc_s["kernels"][0]["overflow_findings"])

    rs = subprocess.run(
        [str(LEAN_CLI), "audit-amdgpu", str(tmp_path / "amd_shift.s"), "--arch", "gfx942", "--check-overflow", "--format", "sarif"],
        capture_output=True, text=True, check=False,
    )
    sarif = json.loads(rs.stdout)
    assert "tilecert/shift-ub" in [res["ruleId"] for res in sarif["runs"][0]["results"]]

    # Safe AMDGPU: true 64-bit mul_lo + mul_hi, masked v_and_b32, and non-address hash -> 0 findings!
    amd_safe = """\
.amdgcn_target "amdgcn-amd-amdhsa--gfx942"
.amdhsa_kernel amd_safe_patterns
  .amdhsa_group_segment_fixed_size 0
.end_amdhsa_kernel
amd_safe_patterns:
  s_load_dwordx2 s[4:5], s[0:1], 0x0
  s_load_dword s6, s[0:1], 0x10
  s_load_dword s7, s[0:1], 0x14
  v_mov_b32 v2, s6
  v_mul_lo_u32 v3, v2, s7
  v_mul_hi_u32 v4, v2, s7
  v_add_co_u32 v3, vcc, s4, v3
  v_addc_co_u32 v4, vcc, s5, v4, vcc
  v_mul_lo_u32 v8, v2, s7
  v_and_b32 v8, v8, 63
  v_mov_b32 v9, 0
  v_add_co_u32 v3, vcc, v3, v8
  v_addc_co_u32 v4, vcc, v4, v9, vcc
  v_lshlrev_b32 v10, 33, v0
  global_store_dword v[3:4], v10, off
  s_endpgm
"""
    rc_ok, doc_ok = _run_amd_overflow(amd_safe, tmp_path, name="amd_safe.s")
    assert rc_ok == 0
    assert doc_ok["kernels"][0]["overflow_findings"] == []

    # Safe LLVM 64x64 multiply lowering (HipKittens pattern):
    # `s_mul_i32 s17, s28, s4` + `s_mul_hi_i32 s16, s28, s4` -> true 64-bit pair (s17, s16),
    # then cross-term `s_mul_hi_u32 s21, s17, s30` + `s_mul_i32 s17, s17, s30` -> 0 findings!
    amd_safe_64x64 = """\
.amdgcn_target "amdgcn-amd-amdhsa--gfx950"
.amdhsa_kernel amd_safe_64x64
  .amdhsa_group_segment_fixed_size 0
.end_amdhsa_kernel
amd_safe_64x64:
  s_load_dwordx2 s[12:13], s[0:1], 0x30
  s_load_dwordx4 s[28:31], s[0:1], 0x40
  s_mul_i32 s17, s28, s4
  s_mul_hi_i32 s16, s28, s4
  s_mul_i32 s20, s17, s31
  s_mul_hi_u32 s21, s17, s30
  s_add_i32 s20, s21, s20
  s_mul_i32 s16, s16, s30
  s_add_i32 s20, s20, s16
  s_mul_i32 s17, s17, s30
  s_add_u32 s16, s17, 0
  s_addc_u32 s17, s20, 0
  s_lshl_b64 s[16:17], s[16:17], 1
  s_add_u32 s12, s12, s16
  s_addc_u32 s13, s13, s17
  v_mov_b32 v2, s12
  v_mov_b32 v3, s13
  global_load_dword v4, v[2:3], off
  s_endpgm
"""
    rc_64, doc_64 = _run_amd_overflow(amd_safe_64x64, tmp_path, name="amd_safe_64x64.s")
    assert rc_64 == 0
    assert doc_64["kernels"][0]["overflow_findings"] == []


# ---------------------------------------------------------------------------
# Slice 4: --emit-cert Lean 4 kernel-checked certificates (PTX, SASS, AMDGPU)
# ---------------------------------------------------------------------------


def test_emit_cert_verified_address_bounds_ptx_sass_amd(tmp_path: Path, verify_lean_cert):
    """--check-overflow --emit-cert emits kernel-checkable IntRangeModel theorems for PTX, SASS, and AMDGPU."""
    ptx = """\
.version 8.7
.target sm_90a
.address_size 64
.visible .entry cert_ptx_bounds(.param .u64 p_out) {
    .reg .b32 %r<6>;
    .reg .b64 %rd<4>;
    ld.param.u64 %rd1, [p_out];
    mov.u32 %r1, %tid.x;
    shl.b32 %r2, %r1, 2;
    cvt.u64.u32 %rd2, %r2;
    add.s64 %rd3, %rd1, %rd2;
    st.global.u32 [%rd3], %r1;
    ret;
}
"""
    ptx_f = tmp_path / "cert.ptx"
    ptx_cert = tmp_path / "cert_ptx.lean"
    ptx_f.write_text(ptx, encoding="utf-8")
    r1 = subprocess.run(
        [str(LEAN_CLI), "audit-ptx", str(ptx_f), "--arch", "sm_90a", "--check-overflow", "--emit-cert", str(ptx_cert)],
        capture_output=True, text=True, check=False,
    )
    assert r1.returncode == 0, r1.stderr
    ptx_txt = verify_lean_cert(ptx_cert)
    assert "IntRange.shiftSafe_sound" in ptx_txt
    assert "IntRange.fitsU32_sound" in ptx_txt
    assert "AllAddrChecksSafe" in ptx_txt
    assert "checkAddrProgSafe_sound" in ptx_txt

    sass = """\
\tcode for sm_90a
\tFunction : cert_sass_bounds
/*0000*/                   S2R R0, SR_TID.X ;
/*0010*/                   SHF.L.U32 R2, R0, 0x2, RZ ;
/*0020*/                   LEA R4, P0, R2, c[0x0][0x160], 0x2 ;
/*0030*/                   LEA.HI.X.SX32 R5, R2, c[0x0][0x164], RZ, 0x2, P0 ;
/*0040*/                   LDG.E R6, [R4.64] ;
/*0050*/                   EXIT ;
"""
    sass_f = tmp_path / "cert.sass"
    sass_cert = tmp_path / "cert_sass.lean"
    sass_f.write_text(sass, encoding="utf-8")
    r2 = subprocess.run(
        [str(LEAN_CLI), "audit-sass", str(sass_f), "--arch", "sm_90a", "--check-overflow", "--emit-cert", str(sass_cert)],
        capture_output=True, text=True, check=False,
    )
    assert r2.returncode == 0, r2.stderr
    sass_txt = verify_lean_cert(sass_cert)
    assert "IntRange.shiftSafe_sound" in sass_txt
    assert "IntRange.fitsS32_sound" in sass_txt
    assert "AllAddrChecksSafe" in sass_txt
    assert "checkAddrProgSafe_sound" in sass_txt

    amd = """\
.amdgcn_target "amdgcn-amd-amdhsa--gfx942"
.amdhsa_kernel cert_amd_bounds
  .amdhsa_group_segment_fixed_size 0
.end_amdhsa_kernel
cert_amd_bounds:
  s_load_dwordx2 s[4:5], s[0:1], 0x0
  v_lshlrev_b32 v2, 2, v0
  v_ashrrev_i32 v3, 31, v2
  v_add_co_u32 v2, vcc, s4, v2
  v_addc_co_u32 v3, vcc, s5, v3, vcc
  global_load_dword v4, v[2:3], off
  s_endpgm
"""
    amd_f = tmp_path / "cert.s"
    amd_cert = tmp_path / "cert_amd.lean"
    amd_f.write_text(amd, encoding="utf-8")
    r3 = subprocess.run(
        [str(LEAN_CLI), "audit-amdgpu", str(amd_f), "--arch", "gfx942", "--check-overflow", "--emit-cert", str(amd_cert)],
        capture_output=True, text=True, check=False,
    )
    assert r3.returncode == 0, r3.stderr
    amd_txt = verify_lean_cert(amd_cert)
    assert "IntRange.shiftSafe_sound" in amd_txt
    assert "IntRange.fitsS32_sound" in amd_txt
    assert "AllAddrChecksSafe" in amd_txt
    assert "checkAddrProgSafe_sound" in amd_txt


# ---------------------------------------------------------------------------
# Hardening regression tests: default-on, --no-check-overflow, register reuse,
# and 64-bit mul_lo + mul_hi pairing across PTX and SASS
# ---------------------------------------------------------------------------


def test_overflow_default_on_and_opt_out_flag(tmp_path: Path):
    """Address-sink overflow checks run by default (WARN non-fatal) and respect --no-check-overflow."""
    ptx = """\
.version 8.7
.target sm_90a
.address_size 64
.visible .entry default_on_bug(.param .u64 p_out, .param .u32 p_n, .param .u32 p_stride) {
    .reg .b32 %r<6>;
    .reg .b64 %rd<4>;
    ld.param.u64 %rd1, [p_out];
    ld.param.u32 %r1, [p_n];
    ld.param.u32 %r2, [p_stride];
    mul.lo.s32 %r3, %r1, %r2;
    cvt.s64.s32 %rd2, %r3;
    add.s64 %rd3, %rd1, %rd2;
    st.global.u32 [%rd3], %r1;
    ret;
}
"""
    p = tmp_path / "default_on.ptx"
    p.write_text(ptx, encoding="utf-8")

    # Default (no --check-overflow flag): WARN emitted, rc == 0
    r_def = subprocess.run(
        [str(LEAN_CLI), "audit-ptx", str(p), "--arch", "sm_90a", "--json"],
        capture_output=True, text=True, check=False,
    )
    assert r_def.returncode == 0
    doc_def = json.loads(r_def.stdout)
    assert len(doc_def["kernels"][0]["overflow_findings"]) == 1
    assert doc_def["kernels"][0]["overflow_findings"][0]["proved"] is False

    # Opt-out (--no-check-overflow): 0 overflow findings
    r_off = subprocess.run(
        [str(LEAN_CLI), "audit-ptx", str(p), "--arch", "sm_90a", "--no-check-overflow", "--json"],
        capture_output=True, text=True, check=False,
    )
    assert r_off.returncode == 0
    doc_off = json.loads(r_off.stdout)
    assert doc_off["kernels"][0]["overflow_findings"] == []


def test_hardening_ptx_reg_reuse_and_mul_hi_pairing_and_sass_imad_hi(tmp_path: Path):
    """Hardening: PTX kill-on-def register reuse, PTX mul.lo+mul.hi pairing, and SASS IMAD+IMAD.HI pairing."""
    # 1. PTX: %r4 first holds a non-address 32-bit param*param multiply, then is overwritten by
    #    ld.global (unmodeled) before widening into an address -> must NOT inherit stale taint!
    ptx_reuse = """\
.version 8.7
.target sm_90a
.address_size 64
.visible .entry ptx_reg_reuse(
    .param .u64 p_in,
    .param .u64 p_out,
    .param .u32 p_a,
    .param .u32 p_b
) {
    .reg .b32 %r<8>;
    .reg .b64 %rd<6>;
    ld.param.u64 %rd1, [p_in];
    ld.param.u64 %rd2, [p_out];
    ld.param.u32 %r1, [p_a];
    ld.param.u32 %r2, [p_b];
    mul.lo.u32 %r4, %r1, %r2;
    ld.global.u32 %r4, [%rd1];
    cvt.u64.u32 %rd3, %r4;
    add.s64 %rd4, %rd2, %rd3;
    st.global.u32 [%rd4], %r1;
    ret;
}
"""
    rc1, doc1 = _run_ptx_overflow(ptx_reuse, tmp_path, name="ptx_reuse.ptx")
    assert rc1 == 0
    assert doc1["kernels"][0]["overflow_findings"] == []

    # 2. PTX: true 64-bit mul.lo.u32 + mul.hi.u32 pair where BOTH halves feed the address -> 0 findings!
    ptx_pair = """\
.version 8.7
.target sm_90a
.address_size 64
.visible .entry ptx_mul_hi_pair(.param .u64 p_out, .param .u32 p_a, .param .u32 p_b) {
    .reg .b32 %r<8>;
    .reg .b64 %rd<8>;
    ld.param.u64 %rd1, [p_out];
    ld.param.u32 %r1, [p_a];
    ld.param.u32 %r2, [p_b];
    mul.lo.u32 %r3, %r1, %r2;
    mul.hi.u32 %r4, %r1, %r2;
    cvt.u64.u32 %rd2, %r3;
    cvt.u64.u32 %rd4, %r4;
    shl.b64 %rd5, %rd4, 32;
    add.s64 %rd6, %rd2, %rd5;
    add.s64 %rd3, %rd1, %rd6;
    st.global.u32 [%rd3], %r1;
    ret;
}
"""
    rc2, doc2 = _run_ptx_overflow(ptx_pair, tmp_path, name="ptx_pair.ptx")
    assert rc2 == 0
    assert doc2["kernels"][0]["overflow_findings"] == []

    # 3. SASS: 64-bit IMAD + IMAD.HI.U32 pair on same operands -> 0 findings!
    sass_pair = """\
\tcode for sm_90a
\tFunction : sass_imad_hi_pair
/*0000*/                   S2R R0, SR_CTAID.X ;
/*0010*/                   IMAD R2, R0, c[0x0][0x170], RZ ;
/*0020*/                   IMAD.HI.U32 R3, R0, c[0x0][0x170], RZ ;
/*0030*/                   LEA R4, P0, R2, c[0x0][0x160], 0x2 ;
/*0040*/                   LEA.HI.X.SX32 R5, R2, c[0x0][0x164], R3, 0x2, P0 ;
/*0050*/                   LDG.E R6, [R4.64] ;
/*0060*/                   EXIT ;
"""
    rc3, doc3 = _run_sass_overflow(sass_pair, tmp_path, name="sass_pair.sass")
    assert rc3 == 0
    assert doc3["kernels"][0]["overflow_findings"] == []


# ---------------------------------------------------------------------------
# Multi-warp Barrier / SMEM Initialization Soundness Certificates
# ---------------------------------------------------------------------------


def test_emit_cert_multi_warp_barrier_init_soundness(tmp_path: Path, verify_lean_cert):
    """2-warp PTX kernel writing sh[tid.x] -> bar.sync 0 -> warp 0 reading sh[tid.x + 32]
    verifies with 0 uninit errors and emits a kernel-checkable AllBarrierReadsInitialized theorem."""
    ptx = """\
.version 8.7
.target sm_90a
.address_size 64
.visible .entry multi_warp_bar_cert(.param .u64 p_out) {
    .shared .align 16 .b8 sh[256];
    .reg .b32 %r<8>;
    .reg .b64 %rd<4>;
    ld.param.u64 %rd1, [p_out];
    mov.u32 %r1, %tid.x;
    shl.b32 %r2, %r1, 2;
    mov.u32 %r3, sh;
    add.s32 %r4, %r3, %r2;
    st.shared.u32 [%r4], %r1;
    bar.sync 0;
    add.s32 %r5, %r4, 128;
    ld.shared.u32 %r6, [%r5];
    st.global.u32 [%rd1], %r6;
    ret;
}
"""
    p = tmp_path / "bar_cert.ptx"
    cert = tmp_path / "bar_cert.lean"
    p.write_text(ptx, encoding="utf-8")
    r = subprocess.run(
        [str(LEAN_CLI), "audit-ptx", str(p), "--arch", "sm_90a", "--assume", "ntid.x=64", "--emit-cert", str(cert), "--json"],
        capture_output=True, text=True, check=False,
    )
    assert r.returncode == 0, f"stderr={r.stderr}\nstdout={r.stdout}"
    doc = json.loads(r.stdout)
    assert doc["kernels"][0]["errors"] == []
    cert_txt = verify_lean_cert(cert)
    assert "AllBarrierReadsInitialized" in cert_txt
    assert "checkBarrierProgSafe_sound" in cert_txt


# ---------------------------------------------------------------------------
# Triton .ttgir Address-Sink Overflow, Shift-UB, Div-by-Zero & Certificates
# ---------------------------------------------------------------------------


def _run_ttgir(ttgir_text: str, tmp_path: Path, extra_args: list[str] | None = None, name: str = "test.ttgir"):
    p = tmp_path / name
    p.write_text(ttgir_text, encoding="utf-8")
    cmd = [str(LEAN_CLI), "audit-ttgir", str(p), "--arch", "sm_90a", "--json"]
    if extra_args:
        cmd += extra_args
    r = subprocess.run(cmd, capture_output=True, text=True, check=False)
    assert r.stdout.strip().startswith("{"), f"non-JSON stdout (rc={r.returncode}):\n{r.stdout}\n{r.stderr}"
    return r.returncode, json.loads(r.stdout)


def test_ttgir_int32_overflow_shift_ub_div0_and_safe_widening(tmp_path: Path, verify_lean_cert):
    """Triton .ttgir flags 32-bit pid*stride -> tt.addptr wrap, proved shift UB, proved div0;
    safe 64-bit extsi->muli & masked/non-address ops stay clean; --emit-cert proves AllAddrChecksSafe."""
    # 1. Classic Triton 32-bit pid * stride -> tt.splat -> tt.addptr warning + SARIF + --no-check-overflow
    ttgir_warn = """\
module attributes {"ttg.num-warps" = 4 : i32} {
  tt.func public @triton_i32_wrap(%ptr: !tt.ptr<bf16>, %stride: i32) {
    %pid = tt.get_program_id x : i32
    %off = arith.muli %pid, %stride : i32
    %rng = tt.make_range {end = 128 : i32, start = 0 : i32} : tensor<128xi32>
    %splat = tt.splat %off : i32 -> tensor<128xi32>
    %idx = arith.addi %splat, %rng : tensor<128xi32>
    %ptrs = tt.addptr %ptr, %idx : tensor<128x!tt.ptr<bf16>>, tensor<128xi32>
    %v = tt.load %ptrs : tensor<128x!tt.ptr<bf16>>
    tt.return
  }
}
"""
    rc_w, doc_w = _run_ttgir(ttgir_warn, tmp_path, name="warn.ttgir")
    assert rc_w == 0
    assert len(doc_w["overflow_findings"]) == 1
    assert doc_w["overflow_findings"][0]["kind"] == "INT32-OFFSET-OVERFLOW"
    assert doc_w["overflow_findings"][0]["proved"] is False
    assert any("INT32-OFFSET-OVERFLOW" in w for w in doc_w["warnings"])

    # SARIF rule ID + opt-out check
    rs = subprocess.run(
        [str(LEAN_CLI), "audit-ttgir", str(tmp_path / "warn.ttgir"), "--arch", "sm_90a", "--format", "sarif"],
        capture_output=True, text=True, check=False,
    )
    sarif = json.loads(rs.stdout)
    assert "tilecert/int32-offset-overflow" in [res["ruleId"] for res in sarif["runs"][0]["results"]]

    rc_off, doc_off = _run_ttgir(ttgir_warn, tmp_path, extra_args=["--no-check-overflow"], name="warn_off.ttgir")
    assert rc_off == 0
    assert doc_off["overflow_findings"] == []

    # 2. Concrete provable 32-bit overflow + shift UB + div0 -> rc=1 PROVED errors
    ttgir_proved = """\
module attributes {"ttg.num-warps" = 4 : i32} {
  tt.func public @triton_proved(%ptr: !tt.ptr<f32>) {
    %c65536 = arith.constant 65536 : i32
    %c32 = arith.constant 32 : i32
    %c0 = arith.constant 0 : i32
    %big = arith.muli %c65536, %c65536 : i32
    %ext = arith.extsi %big : i32 to i64
    %sh = arith.shli %c65536, %c32 : i32
    %dv = arith.divsi %sh, %c0 : i32
    %dv64 = arith.extsi %dv : i32 to i64
    %tot = arith.addi %ext, %dv64 : i64
    %p = tt.addptr %ptr, %tot : !tt.ptr<f32>, i64
    %v = tt.load %p : !tt.ptr<f32>
    tt.return
  }
}
"""
    rc_p, doc_p = _run_ttgir(ttgir_proved, tmp_path, name="proved.ttgir")
    assert rc_p == 1
    kinds = {(ov["kind"], ov["proved"]) for ov in doc_p["overflow_findings"]}
    assert ("INT32-OFFSET-OVERFLOW", True) in kinds
    assert ("SHIFT-UB", True) in kinds
    assert ("DIV-BY-ZERO", True) in kinds

    # 3. Safe 64-bit widening + bounded make_range + non-address hash -> 0 findings + kernel-checked cert!
    ttgir_safe = """\
module attributes {"ttg.num-warps" = 4 : i32} {
  tt.func public @triton_safe(%ptr: !tt.ptr<f32>, %stride: i32) {
    %pid = tt.get_program_id x : i32
    %pid64 = arith.extsi %pid : i32 to i64
    %s64 = arith.extsi %stride : i32 to i64
    %off64 = arith.muli %pid64, %s64 : i64
    %rng = tt.make_range {end = 128 : i32, start = 0 : i32} : tensor<128xi32>
    %c2 = arith.constant 2 : i32
    %scaled = arith.shli %rng, %c2 : tensor<128xi32>
    %p1 = tt.addptr %ptr, %off64 : !tt.ptr<f32>, i64
    %p2 = tt.addptr %p1, %scaled : tensor<128x!tt.ptr<f32>>, tensor<128xi32>
    %c33 = arith.constant 33 : i32
    %hash = arith.shli %pid, %c33 : i32
    tt.store %p2, %hash : tensor<128x!tt.ptr<f32>>
    tt.return
  }
}
"""
    cert = tmp_path / "ttgir_safe_cert.lean"
    rc_ok, doc_ok = _run_ttgir(ttgir_safe, tmp_path, extra_args=["--emit-cert", str(cert)], name="safe.ttgir")
    assert rc_ok == 0
    assert doc_ok["overflow_findings"] == []
    cert_txt = verify_lean_cert(cert)
    assert "AllAddrChecksSafe" in cert_txt
    assert "checkAddrProgSafe_sound" in cert_txt


def test_adversarial_review_fixes_cp_async_barrier_and_ttgir_func_isolation(tmp_path: Path):
    """Regression tests for critical review findings:
    1. `cp.async.wait_group` / `bar.arrive` must NOT be treated as CTA-wide barriers or certified.
    2. TTGIR multi-function SSA names (`%0`, `%1`) must NOT leak across `tt.func` boundaries.
    3. TTGIR `tt.make_tensor_ptr` 32-bit offsets are checked, and `arith.shrsi` is not treated as unsigned.
    """
    # 1. PTX: `cp.async` + `cp.async.wait_group 0` (no `bar.sync`) must NOT emit AllBarrierReadsInitialized
    ptx_async_no_bar = """\
.version 8.7
.target sm_90a
.address_size 64
.visible .entry async_missing_bar(.param .u64 p_in, .param .u64 p_out) {
    .shared .align 16 .b8 sh[256];
    .reg .b32 %r<8>;
    .reg .b64 %rd<6>;
    ld.param.u64 %rd1, [p_in];
    ld.param.u64 %rd2, [p_out];
    mov.u32 %r1, %tid.x;
    shl.b32 %r2, %r1, 2;
    mov.u32 %r3, sh;
    add.s32 %r4, %r3, %r2;
    cp.async.ca.shared.global [%r4], [%rd1], 4;
    cp.async.commit_group;
    cp.async.wait_group 0;
    add.s32 %r5, %r4, 128;
    ld.shared.u32 %r6, [%r5];
    st.global.u32 [%rd2], %r6;
    ret;
}
"""
    p_async = tmp_path / "async_no_bar.ptx"
    c_async = tmp_path / "async_no_bar.lean"
    p_async.write_text(ptx_async_no_bar, encoding="utf-8")
    r_a = subprocess.run(
        [str(LEAN_CLI), "audit-ptx", str(p_async), "--arch", "sm_90a", "--assume", "ntid.x=64", "--emit-cert", str(c_async), "--json"],
        capture_output=True, text=True, check=False,
    )
    assert r_a.returncode == 0
    assert "AllBarrierReadsInitialized" not in c_async.read_text(encoding="utf-8")

    # 2. TTGIR cross-function SSA isolation: func_a binds `%0 = 4`, func_b uses `%0` from unmodeled op
    #    (must NOT inherit `%0 == 4` from func_a -> must NOT falsely certify func_b's shift or widening!).
    ttgir_two_funcs = """\
module attributes {"ttg.num-warps" = 4 : i32} {
  tt.func public @func_a(%ptr: !tt.ptr<f32>) {
    %0 = arith.constant 4 : i32
    %p = tt.addptr %ptr, %0 : !tt.ptr<f32>, i32
    %v = tt.load %p : !tt.ptr<f32>
    tt.return
  }
  tt.func public @func_b(%ptr: !tt.ptr<f32>, %s: i32) {
    %pid = tt.get_program_id x : i32
    %off = arith.muli %pid, %s : i32
    %tp = tt.make_tensor_ptr %ptr, [%s, %s], [%s, %s], [%off, %pid] : !tt.ptr<tensor<64x64xf32>>
    %v = tt.load %tp : !tt.ptr<tensor<64x64xf32>>
    tt.return
  }
}
"""
    rc_tf, doc_tf = _run_ttgir(ttgir_two_funcs, tmp_path, name="two_funcs.ttgir")
    assert rc_tf == 0
    # Must catch `tt.make_tensor_ptr` 32-bit offset overflow in func_b!
    assert any(ov["kind"] == "INT32-OFFSET-OVERFLOW" and ov["opcode"] == "tt.make_tensor_ptr" for ov in doc_tf["overflow_findings"])


def test_round2_review_counterexamples_barriers_signed_shifts_cfg_kills(tmp_path: Path):
    """Regression tests for round-2 adversarial counterexamples:
    1. Counted (`bar.sync 1, 64`) and predicated (`@%p1 bar.sync 0`) barriers must NOT emit
       full-CTA `AllBarrierReadsInitialized` certificates.
    2. Signed `shr.s32` over `[2^31, 2^32)` must NOT be treated as unsigned or emit a
       `checkNonZero` certificate for `div.s32` (exact hardware-wrap counterexample).
    3. Loop-carried `add.s32 %r_i, %r_i, 1000000` must NOT be falsely certified as constant
       or emit `AllAddrChecksSafe` bounds for `%r_i`.
    4. Concrete add overflow (`0xffffffff + 1`) widened by `cvt.u64.u32` IS caught, while
       correlated subtraction (`a - a`) does NOT produce a false hard error.
    5. Multi-function `.ttgir` emits one combined `AllAddrChecksSafe` covering both functions,
       and `arith.remsi` on `[2^31, 2^32)` is not treated as unsigned.
    """
    # 1a. Counted barrier `bar.sync 1, 64` must fail closed on CTA barrier certificate
    ptx_counted_bar = """\
.version 8.7
.target sm_90a
.address_size 64
.visible .entry counted_bar_k(.param .u64 p_out) {
    .shared .align 16 .b8 sh[256];
    .reg .b32 %r<8>;
    .reg .b64 %rd<4>;
    ld.param.u64 %rd1, [p_out];
    mov.u32 %r1, %tid.x;
    shl.b32 %r2, %r1, 2;
    mov.u32 %r3, sh;
    add.s32 %r4, %r3, %r2;
    st.shared.u32 [%r4], %r1;
    bar.sync 1, 64;
    add.s32 %r5, %r4, 128;
    ld.shared.u32 %r6, [%r5];
    st.global.u32 [%rd1], %r6;
    ret;
}
"""
    p_cb = tmp_path / "counted_bar.ptx"
    c_cb = tmp_path / "counted_bar.lean"
    p_cb.write_text(ptx_counted_bar, encoding="utf-8")
    r_cb = subprocess.run(
        [str(LEAN_CLI), "audit-ptx", str(p_cb), "--arch", "sm_90a", "--assume", "ntid.x=64", "--emit-cert", str(c_cb), "--json"],
        capture_output=True, text=True, check=False,
    )
    assert r_cb.returncode == 0
    assert "AllBarrierReadsInitialized" not in c_cb.read_text(encoding="utf-8")

    # 1b. Predicated barrier `@%p1 bar.sync 0` must fail closed on CTA barrier certificate
    ptx_pred_bar = ptx_counted_bar.replace("bar.sync 1, 64;", "setp.lt.u32 %p1, %r1, 32;\n    @%p1 bar.sync 0;").replace(".reg .b32 %r<8>;", ".reg .pred %p<2>;\n    .reg .b32 %r<8>;")
    p_pb = tmp_path / "pred_bar.ptx"
    c_pb = tmp_path / "pred_bar.lean"
    p_pb.write_text(ptx_pred_bar, encoding="utf-8")
    r_pb = subprocess.run(
        [str(LEAN_CLI), "audit-ptx", str(p_pb), "--arch", "sm_90a", "--assume", "ntid.x=64", "--emit-cert", str(c_pb), "--json"],
        capture_output=True, text=True, check=False,
    )
    assert r_pb.returncode == 0
    assert "AllBarrierReadsInitialized" not in c_pb.read_text(encoding="utf-8")

    # 2. Signed `shr.s32` over [0, 1023 * 4194304] -> wraps negative in s32 -> must NOT certify checkNonZero!
    ptx_signed_shr_div = """\
.version 8.7
.target sm_90a
.address_size 64
.visible .entry signed_shr_wrap_k(.param .u64 p_in, .param .u64 p_out) {
    .reg .b32 %r<8>;
    .reg .b64 %rd<6>;
    ld.param.u64 %rd1, [p_in];
    ld.param.u64 %rd2, [p_out];
    mov.u32 %r1, %tid.x;
    mul.lo.s32 %r2, %r1, 4194304;
    shr.s32 %r3, %r2, 22;
    add.s32 %r4, %r3, 1;
    div.s32 %r5, %r1, %r4;
    cvt.s64.s32 %rd3, %r5;
    shl.b64 %rd4, %rd3, 2;
    add.s64 %rd5, %rd1, %rd4;
    ld.global.u32 %r6, [%rd5];
    st.global.u32 [%rd2], %r6;
    ret;
}
"""
    p_ss = tmp_path / "signed_shr_wrap.ptx"
    c_ss = tmp_path / "signed_shr_wrap.lean"
    p_ss.write_text(ptx_signed_shr_div, encoding="utf-8")
    r_ss = subprocess.run(
        [str(LEAN_CLI), "audit-ptx", str(p_ss), "--arch", "sm_90a", "--assume", "ntid.x=1024", "--emit-cert", str(c_ss), "--json"],
        capture_output=True, text=True, check=False,
    )
    assert r_ss.returncode == 0
    cert_ss = c_ss.read_text(encoding="utf-8")
    assert "checkNonZero" not in cert_ss

    # 3. Loop-carried counter `add.s32 %r_i, %r_i, 1000000` must NOT be falsely certified as constant!
    ptx_loop_carried = """\
.version 8.7
.target sm_90a
.address_size 64
.visible .entry loop_carried_k(.param .u64 p_in, .param .u64 p_out, .param .u32 p_n) {
    .reg .pred %p<2>;
    .reg .b32 %r<8>;
    .reg .b64 %rd<6>;
    ld.param.u64 %rd1, [p_in];
    ld.param.u64 %rd2, [p_out];
    ld.param.u32 %r7, [p_n];
    mov.u32 %r1, 0;
L_LOOP:
    add.s32 %r1, %r1, 1000000;
    cvt.s64.s32 %rd3, %r1;
    add.s64 %rd4, %rd1, %rd3;
    ld.global.u32 %r2, [%rd4];
    st.global.u32 [%rd2], %r2;
    setp.lt.u32 %p1, %r1, %r7;
    @%p1 bra L_LOOP;
    ret;
}
"""
    p_lc = tmp_path / "loop_carried.ptx"
    c_lc = tmp_path / "loop_carried.lean"
    p_lc.write_text(ptx_loop_carried, encoding="utf-8")
    r_lc = subprocess.run(
        [str(LEAN_CLI), "audit-ptx", str(p_lc), "--arch", "sm_90a", "--emit-cert", str(c_lc), "--json"],
        capture_output=True, text=True, check=False,
    )
    assert r_lc.returncode == 0
    cert_lc = c_lc.read_text(encoding="utf-8")
    assert "checkFitsS32" not in cert_lc
    assert "AllAddrChecksSafe" not in cert_lc

    # 4a. Concrete add overflow (`0xffffffff + 1`) widened by `cvt.u64.u32` MUST be flagged
    ptx_add_ov = """\
.version 8.7
.target sm_90a
.address_size 64
.visible .entry concrete_add_ov_k(.param .u64 p_in, .param .u64 p_out) {
    .reg .b32 %r<6>;
    .reg .b64 %rd<6>;
    ld.param.u64 %rd1, [p_in];
    ld.param.u64 %rd2, [p_out];
    mov.u32 %r1, 4294967295;
    add.u32 %r2, %r1, 1;
    cvt.u64.u32 %rd3, %r2;
    add.s64 %rd4, %rd1, %rd3;
    ld.global.u32 %r3, [%rd4];
    st.global.u32 [%rd2], %r3;
    ret;
}
"""
    p_ao = tmp_path / "concrete_add_ov.ptx"
    p_ao.write_text(ptx_add_ov, encoding="utf-8")
    r_ao = subprocess.run(
        [str(LEAN_CLI), "audit-ptx", str(p_ao), "--arch", "sm_90a", "--json"],
        capture_output=True, text=True, check=False,
    )
    assert r_ao.returncode == 1
    doc_ao = json.loads(r_ao.stdout)
    assert any(ov["kind"] == "INT32-OFFSET-OVERFLOW" and ov["proved"] for ov in doc_ao["kernels"][0]["overflow_findings"])

    # 4b. Correlated subtraction (`a - a` where `a = tid * 4194304`) must NOT produce a false hard error!
    ptx_sub_corr = """\
.version 8.7
.target sm_90a
.address_size 64
.visible .entry correlated_sub_k(.param .u64 p_in, .param .u64 p_out) {
    .reg .b32 %r<6>;
    .reg .b64 %rd<6>;
    ld.param.u64 %rd1, [p_in];
    ld.param.u64 %rd2, [p_out];
    mov.u32 %r1, %tid.x;
    mul.lo.s32 %r2, %r1, 4194304;
    sub.s32 %r3, %r2, %r2;
    cvt.s64.s32 %rd3, %r3;
    add.s64 %rd4, %rd1, %rd3;
    ld.global.u32 %r4, [%rd4];
    st.global.u32 [%rd2], %r4;
    ret;
}
"""
    p_sc = tmp_path / "correlated_sub.ptx"
    p_sc.write_text(ptx_sub_corr, encoding="utf-8")
    r_sc = subprocess.run(
        [str(LEAN_CLI), "audit-ptx", str(p_sc), "--arch", "sm_90a", "--assume", "ntid.x=1024", "--json"],
        capture_output=True, text=True, check=False,
    )
    assert r_sc.returncode == 0
    doc_sc = json.loads(r_sc.stdout)
    assert not any(ov["proved"] for ov in doc_sc["kernels"][0]["overflow_findings"])

    # 5. Multi-function TTGIR emits a combined IR cert covering checks from BOTH functions
    ttgir_two_safe = """\
module attributes {"ttg.num-warps" = 4 : i32} {
  tt.func public @func_1(%ptr: !tt.ptr<f32>) {
    %0 = tt.make_range {end = 64 : i32, start = 0 : i32} : tensor<64xi32>
    %c4 = arith.constant 4 : i32
    %1 = arith.muli %0, %c4 : tensor<64xi32>
    %p = tt.addptr %ptr, %1 : !tt.ptr<f32>, tensor<64xi32>
    %v = tt.load %p : !tt.ptr<f32>
    tt.return
  }
  tt.func public @func_2(%ptr: !tt.ptr<f32>) {
    %0 = tt.make_range {end = 128 : i32, start = 0 : i32} : tensor<128xi32>
    %c8 = arith.constant 8 : i32
    %1 = arith.muli %0, %c8 : tensor<128xi32>
    %p = tt.addptr %ptr, %1 : !tt.ptr<f32>, tensor<128xi32>
    %v = tt.load %p : !tt.ptr<f32>
    tt.return
  }
}
"""
    p_t2 = tmp_path / "two_safe.ttgir"
    c_t2 = tmp_path / "two_safe.lean"
    p_t2.write_text(ttgir_two_safe, encoding="utf-8")
    r_t2 = subprocess.run(
        [str(LEAN_CLI), "audit-ttgir", str(p_t2), "--arch", "sm_90a", "--emit-cert", str(c_t2), "--json"],
        capture_output=True, text=True, check=False,
    )
    assert r_t2.returncode == 0
    cert_t2 = c_t2.read_text(encoding="utf-8")
    assert "AllAddrChecksSafe" in cert_t2
    # Both func_1 (`checkFitsS32`) and func_2 (`checkFitsS32`) must appear in the combined IR
    assert cert_t2.count("checkFitsS32") >= 2


def test_round3_review_counterexamples_maxntid_brx_skipped_bar_and_labels(tmp_path: Path):
    """Regression tests for round-3 adversarial counterexamples:
    1. `.maxntid 256, 1, 1` bounds total threads (not `tid.y = 0`): `sub 1, tid.y; div`
       must NOT receive a `checkNonZero` certificate.
    2. Indirect branch `brx.idx` jumping over a fallthrough `mov %r_d, 1` must fail
       closed and NOT emit `AllAddrChecksSafe` / `checkNonZero`.
    3. Forward branch jumping over `bar.sync 0` (`@%p bra L_SKIP`) must fail closed and
       NOT emit `AllBarrierReadsInitialized`.
    4. SASS `nvdisasm` symbolic loop label `` `(.L_x_1) `` kills loop-carried updates.
    5. AMDGPU LLVM loop header `.LBB0_1: ; =>This Inner Loop Header` kills loop-carried updates.
    6. TTGIR `arith.remsi` on values in `[2^31, 2^32)` does not emit `modConst`.
    """
    # 1. `.maxntid 256, 1, 1` with `1 - %tid.y` divisor -> dim3(16,16) allows tid.y=1 -> div0!
    ptx_maxntid_tidy = """\
.version 8.7
.target sm_90a
.address_size 64
.visible .entry maxntid_tidy_k(.param .u64 p_in, .param .u64 p_out)
.maxntid 256, 1, 1
{
    .reg .b32 %r<8>;
    .reg .b64 %rd<6>;
    ld.param.u64 %rd1, [p_in];
    ld.param.u64 %rd2, [p_out];
    mov.u32 %r1, %tid.y;
    sub.s32 %r2, 1, %r1;
    mov.u32 %r3, %tid.x;
    div.s32 %r4, %r3, %r2;
    cvt.s64.s32 %rd3, %r4;
    add.s64 %rd4, %rd1, %rd3;
    ld.global.u32 %r5, [%rd4];
    st.global.u32 [%rd2], %r5;
    ret;
}
"""
    p1 = tmp_path / "maxntid_tidy.ptx"
    c1 = tmp_path / "maxntid_tidy.lean"
    p1.write_text(ptx_maxntid_tidy, encoding="utf-8")
    r1 = subprocess.run(
        [str(LEAN_CLI), "audit-ptx", str(p1), "--arch", "sm_90a", "--emit-cert", str(c1), "--json"],
        capture_output=True, text=True, check=False,
    )
    assert r1.returncode == 0
    assert "checkNonZero" not in c1.read_text(encoding="utf-8")

    # 2. PTX `brx.idx` jumping over `mov.u32 %r_d, 1` fallthrough must fail closed
    ptx_brx = """\
.version 8.7
.target sm_90a
.address_size 64
.visible .entry brx_indirect_k(.param .u64 p_in, .param .u64 p_out) {
    .reg .b32 %r<8>;
    .reg .b64 %rd<6>;
    ld.param.u64 %rd1, [p_in];
    ld.param.u64 %rd2, [p_out];
    mov.u32 %r1, %tid.x;
    mov.u32 %r2, 0;
    mov.u32 %r3, 0;
    brx.idx %r3, targets;
    mov.u32 %r2, 1;
L_USE:
    div.u32 %r4, %r1, %r2;
    cvt.u64.u32 %rd3, %r4;
    add.s64 %rd4, %rd1, %rd3;
    ld.global.u32 %r5, [%rd4];
    st.global.u32 [%rd2], %r5;
    ret;
}
"""
    p2 = tmp_path / "brx_indirect.ptx"
    c2 = tmp_path / "brx_indirect.lean"
    p2.write_text(ptx_brx, encoding="utf-8")
    r2 = subprocess.run(
        [str(LEAN_CLI), "audit-ptx", str(p2), "--arch", "sm_90a", "--emit-cert", str(c2), "--json"],
        capture_output=True, text=True, check=False,
    )
    assert r2.returncode == 0
    cert2 = c2.read_text(encoding="utf-8")
    assert "checkNonZero" not in cert2
    assert "AllAddrChecksSafe" not in cert2

    # 3. Skipped `bar.sync 0` jumped over by `@%p1 bra L_SKIP` must NOT emit barrier cert
    ptx_skip_bar = """\
.version 8.7
.target sm_90a
.address_size 64
.visible .entry skipped_bar_k(.param .u64 p_out, .param .u32 p_flag) {
    .shared .align 16 .b8 sh[256];
    .reg .pred %p<2>;
    .reg .b32 %r<8>;
    .reg .b64 %rd<4>;
    ld.param.u64 %rd1, [p_out];
    ld.param.u32 %r7, [p_flag];
    mov.u32 %r1, %tid.x;
    shl.b32 %r2, %r1, 2;
    mov.u32 %r3, sh;
    add.s32 %r4, %r3, %r2;
    st.shared.u32 [%r4], %r1;
    setp.ne.u32 %p1, %r7, 0;
    @%p1 bra L_SKIP;
    bar.sync 0;
L_SKIP:
    add.s32 %r5, %r4, 128;
    ld.shared.u32 %r6, [%r5];
    st.global.u32 [%rd1], %r6;
    ret;
}
"""
    p3 = tmp_path / "skipped_bar.ptx"
    c3 = tmp_path / "skipped_bar.lean"
    p3.write_text(ptx_skip_bar, encoding="utf-8")
    r3 = subprocess.run(
        [str(LEAN_CLI), "audit-ptx", str(p3), "--arch", "sm_90a", "--assume", "ntid.x=64", "--emit-cert", str(c3), "--json"],
        capture_output=True, text=True, check=False,
    )
    assert r3.returncode == 0
    assert "AllBarrierReadsInitialized" not in c3.read_text(encoding="utf-8")

    # 4. SASS `nvdisasm` symbolic loop label `` `(.L_x_1) `` kills loop-carried `R2`
    sass_nvdisasm_loop = """\
.headerflags @"EF_CUDA_SM90"
.section .text.nvdisasm_loop_k,"ax",@progbits
        /*0000*/ MOV R2, 0x0 ;
.L_x_1:
        /*0010*/ IADD3 R2, R2, 0x100000, RZ ;
        /*0020*/ SHF.R.S32.HI R3, RZ, 0x1f, R2 ;
        /*0030*/ LDG.E R4, [R2.64] ;
        /*0040*/ @P0 BRA `(.L_x_1) ;
        /*0050*/ EXIT ;
"""
    p4 = tmp_path / "nvdisasm_loop.sass"
    c4 = tmp_path / "nvdisasm_loop.lean"
    p4.write_text(sass_nvdisasm_loop, encoding="utf-8")
    r4 = subprocess.run(
        [str(LEAN_CLI), "audit-sass", str(p4), "--emit-cert", str(c4), "--json"],
        capture_output=True, text=True, check=False,
    )
    assert r4.returncode == 0
    cert4 = c4.read_text(encoding="utf-8")
    assert "checkFitsS32" not in cert4
    assert "AllAddrChecksSafe" not in cert4

    # 5. AMDGPU LLVM loop header `.LBB0_1:  ; =>This Inner Loop Header` kills loop-carried `v4`
    amd_llvm_loop = """\
\t.amdgcn_target "amdgcn-amd-amdhsa--gfx942"
\t.globl\tllvm_loop_k
llvm_loop_k:
\tv_mov_b32_e32 v4, 0
.LBB0_1:                                ; =>This Inner Loop Header: Depth=1
\tv_add_u32_e32 v4, 0x100000, v4
\tv_ashrrev_i32_e32 v5, 31, v4
\tglobal_load_dword v6, v[4:5], off
\ts_cbranch_scc1 .LBB0_1
\ts_endpgm
"""
    p5 = tmp_path / "amd_llvm_loop.s"
    c5 = tmp_path / "amd_llvm_loop.lean"
    p5.write_text(amd_llvm_loop, encoding="utf-8")
    r5 = subprocess.run(
        [str(LEAN_CLI), "audit-amdgpu", str(p5), "--arch", "cdna3", "--emit-cert", str(c5), "--json"],
        capture_output=True, text=True, check=False,
    )
    assert r5.returncode == 0
    cert5 = c5.read_text(encoding="utf-8")
    assert "checkFitsS32" not in cert5
    assert "AllAddrChecksSafe" not in cert5

    # 6. TTGIR `arith.remsi` on `[0, 1023 * 4194304]` must NOT emit `modConst` or `checkNonZero`
    ttgir_remsi = """\
module attributes {"ttg.num-warps" = 4 : i32} {
  tt.func public @remsi_wrap_k(%ptr: !tt.ptr<f32>) {
    %0 = tt.make_range {end = 1024 : i32, start = 0 : i32} : tensor<1024xi32>
    %c = arith.constant 4194304 : i32
    %1 = arith.muli %0, %c : tensor<1024xi32>
    %c16 = arith.constant 16 : i32
    %2 = arith.remsi %1, %c16 : tensor<1024xi32>
    %c1 = arith.constant 1 : i32
    %3 = arith.addi %2, %c1 : tensor<1024xi32>
    %4 = arith.divsi %0, %3 : tensor<1024xi32>
    %p = tt.addptr %ptr, %4 : !tt.ptr<f32>, tensor<1024xi32>
    %v = tt.load %p : !tt.ptr<f32>
    tt.return
  }
}
"""
    p6 = tmp_path / "remsi_wrap.ttgir"
    c6 = tmp_path / "remsi_wrap.lean"
    p6.write_text(ttgir_remsi, encoding="utf-8")
    r6 = subprocess.run(
        [str(LEAN_CLI), "audit-ttgir", str(p6), "--arch", "sm_90a", "--emit-cert", str(c6), "--json"],
        capture_output=True, text=True, check=False,
    )
    assert r6.returncode == 0
    cert6 = c6.read_text(encoding="utf-8")
    assert "modConst" not in cert6
    # Only the literal constant divisor `%c16 = 16` of `remsi` may be certified non-zero;
    # `%3 = %2 + 1` (divisor of `divsi`) must be killed and NOT certified non-zero.
    assert cert6.count("checkNonZero") == 1


def test_cert_coverage_manifest_and_ttgir_strict_mode(tmp_path: Path):
    """Verify explicit `cert_coverage` JSON manifest, refused-certificate reporting,
    and `audit-ttgir --strict` + typed SARIF classification."""
    # 1. PTX `brx.idx` must report `addr_ir_cert == "refused_truncated_or_cfg"` in `cert_coverage`
    ptx_brx = """\
.version 8.7
.target sm_90a
.address_size 64
.visible .entry cov_brx_k(.param .u64 p_in, .param .u64 p_out) {
    .reg .b32 %r<6>;
    .reg .b64 %rd<6>;
    ld.param.u64 %rd1, [p_in];
    ld.param.u64 %rd2, [p_out];
    mov.u32 %r1, %tid.x;
    mov.u32 %r2, 0;
    brx.idx %r2, targets;
L_USE:
    cvt.u64.u32 %rd3, %r1;
    add.s64 %rd4, %rd1, %rd3;
    ld.global.u32 %r3, [%rd4];
    st.global.u32 [%rd2], %r3;
    ret;
}
"""
    p_brx = tmp_path / "cov_brx.ptx"
    p_brx.write_text(ptx_brx, encoding="utf-8")
    r_brx = subprocess.run(
        [str(LEAN_CLI), "audit-ptx", str(p_brx), "--arch", "sm_90a", "--json"],
        capture_output=True, text=True, check=False,
    )
    assert r_brx.returncode == 0
    k_brx = json.loads(r_brx.stdout)["kernels"][0]
    assert k_brx["cert_coverage"]["addr_ir_cert"] == "refused_truncated_or_cfg"

    # 2. TTGIR with unmodeled `arith.select` in address slice: passes normally, fails `--strict`
    #    with typed `tilecert/strict-coverage` SARIF rule and `cert_coverage.unmodeled_ops >= 1`.
    ttgir_unm = """\
module attributes {"ttg.num-warps" = 4 : i32} {
  tt.func public @unmodeled_select_k(%ptr: !tt.ptr<f32>, %cond: i1) {
    %c0 = arith.constant 0 : i32
    %c4 = arith.constant 4 : i32
    %off = arith.select %cond, %c0, %c4 : i32
    %p = tt.addptr %ptr, %off : !tt.ptr<f32>, i32
    %v = tt.load %p : !tt.ptr<f32>
    tt.return
  }
}
"""
    p_unm = tmp_path / "unmodeled_select.ttgir"
    p_unm.write_text(ttgir_unm, encoding="utf-8")
    r_norm = subprocess.run(
        [str(LEAN_CLI), "audit-ttgir", str(p_unm), "--arch", "sm_90a", "--json"],
        capture_output=True, text=True, check=False,
    )
    assert r_norm.returncode == 0
    doc_norm = json.loads(r_norm.stdout)
    assert doc_norm["cert_coverage"]["unmodeled_ops"] >= 1

    r_strict = subprocess.run(
        [str(LEAN_CLI), "audit-ttgir", str(p_unm), "--arch", "sm_90a", "--strict", "--format", "sarif"],
        capture_output=True, text=True, check=False,
    )
    assert r_strict.returncode == 1
    sarif_s = json.loads(r_strict.stdout)
    rids = [res["ruleId"] for res in sarif_s["runs"][0]["results"]]
    assert "tilecert/strict-coverage" in rids
    assert "tilecert/bounds-violation" not in rids
