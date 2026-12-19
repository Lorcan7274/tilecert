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
