"""Tests for formally verified loop-carried cross-warp SMEM WAR race detection."""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

from tilecert.baseline import _classify_err

REPO_ROOT = Path(__file__).resolve().parent.parent


def _run_audit_json(
    target_path: Path, *extra: str, arch: str = "sm_90"
) -> tuple[subprocess.CompletedProcess[str], dict]:
    json_path = target_path.with_suffix(".report.json")
    res = subprocess.run(
        [
            sys.executable,
            "-m",
            "tilecert",
            "audit",
            str(target_path),
            "--arch",
            arch,
            "--json",
            str(json_path),
            *extra,
        ],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        timeout=60,
    )
    data = json.loads(json_path.read_text(encoding="utf-8"))
    return res, data


_PTX_LOOP_WAR_BUGGY = """\
.version 8.5
.target sm_90
.address_size 64

.visible .entry loop_war_buggy(.param .u64 out_ptr, .param .u32 n_iters)
.maxntid 128, 1, 1
{
    .reg .pred %p<2>;
    .reg .b32 %r<16>;
    .reg .f32 %f<4>;
    .shared .align 16 .b8 sh_buf[512];

    mov.u32 %r0, %tid.x;
    shl.b32 %r1, %r0, 2;
    add.u32 %r2, %r0, 32;
    and.b32 %r3, %r2, 127;
    shl.b32 %r4, %r3, 2;
    mov.u32 %r5, sh_buf;
    add.u32 %r6, %r5, %r1;
    add.u32 %r7, %r5, %r4;
    mov.u32 %r8, 0;
    ld.param.u32 %r9, [n_iters];
    mov.f32 %f0, 0f00000000;

$L_loop:
    st.shared.f32 [%r6], %f0;
    bar.sync 0;
    ld.shared.f32 %f1, [%r7];
    add.f32 %f0, %f0, %f1;
    add.s32 %r8, %r8, 1;
    setp.lt.s32 %p1, %r8, %r9;
    @%p1 bra $L_loop;

    ret;
}
"""

_PTX_LOOP_WAR_FIXED = _PTX_LOOP_WAR_BUGGY.replace(
    "    add.s32 %r8, %r8, 1;",
    "    bar.sync 0;\n    add.s32 %r8, %r8, 1;",
)

_PTX_WMMA_BF16_GENERIC_BUGGY = """\
.version 8.5
.target sm_90
.address_size 64

.extern .shared .align 16 .b8 smem_bytes[];

.visible .entry wmma_bf16_loop_war(.param .u32 n_iters)
.maxntid 32, 4, 1
{
    .reg .pred %p<2>;
    .reg .b32 %r<24>;
    .reg .b64 %rd<4>;
    .reg .f32 %f<4>;

    mov.u32 %r0, %tid.x;
    mov.u32 %r1, %tid.y;
    shl.b32 %r2, %r1, 5;
    add.u32 %r3, %r2, %r0;
    shl.b32 %r4, %r3, 4;
    mov.u32 %r5, smem_bytes;
    add.u32 %r6, %r5, %r4;
    mov.u32 %r7, 512;
    add.u32 %r8, %r5, %r7;
    cvta.shared.u64 %rd1, %r8;
    mov.u32 %r9, 32;
    mov.u32 %r10, 0;
    ld.param.u32 %r11, [n_iters];
    mov.f32 %f0, 0f00000000;

$L_k_loop:
    st.shared.v4.f32 [%r6], {%f0, %f0, %f0, %f0};
    bar.sync 0;
    wmma.load.a.sync.aligned.row.m16n16k16.bf16 {%r12, %r13, %r14, %r15}, [%rd1], %r9;
    add.s32 %r10, %r10, 1;
    setp.lt.s32 %p1, %r10, %r11;
    @%p1 bra $L_k_loop;

    ret;
}
"""

_PTX_DOUBLE_BUFFERED_SAFE = """\
.version 8.5
.target sm_90
.address_size 64

.visible .entry double_buffered_safe(.param .u32 n_iters)
.maxntid 128, 1, 1
{
    .reg .pred %p<2>;
    .reg .b32 %r<16>;
    .reg .f32 %f<4>;
    .shared .align 16 .b8 sh_buf[1024];

    mov.u32 %r0, %tid.x;
    shl.b32 %r1, %r0, 2;
    mov.u32 %r5, sh_buf;
    mov.u32 %r8, 0;
    ld.param.u32 %r9, [n_iters];
    mov.f32 %f0, 0f00000000;

$L_loop:
    and.b32 %r10, %r8, 1;
    shl.b32 %r11, %r10, 9;
    add.u32 %r12, %r5, %r11;
    add.u32 %r6, %r12, %r1;
    st.shared.f32 [%r6], %f0;
    bar.sync 0;
    xor.b32 %r13, %r10, 1;
    shl.b32 %r14, %r13, 9;
    add.u32 %r15, %r5, %r14;
    add.u32 %r7, %r15, %r1;
    ld.shared.f32 %f1, [%r7];
    add.s32 %r8, %r8, 1;
    setp.lt.s32 %p1, %r8, %r9;
    @%p1 bra $L_loop;

    ret;
}
"""

_PTX_DISJOINT_BUFFERS_SAFE = """\
.version 8.5
.target sm_90
.address_size 64

.extern .shared .align 16 .b8 smem_bytes[];

.visible .entry disjoint_subbuffers_safe(.param .u32 n_iters)
.maxntid 128, 1, 1
{
    .reg .pred %p<2>;
    .reg .b32 %r<16>;
    .reg .f32 %f<4>;

    mov.u32 %r0, %tid.x;
    shl.b32 %r1, %r0, 2;
    mov.u32 %r5, smem_bytes;
    add.u32 %r6, %r5, %r1;
    add.u32 %r7, %r6, 4096;
    mov.u32 %r8, 0;
    ld.param.u32 %r9, [n_iters];
    mov.f32 %f0, 0f00000000;

$L_loop:
    st.shared.f32 [%r6], %f0;
    bar.sync 0;
    ld.shared.f32 %f1, [%r7];
    add.s32 %r8, %r8, 1;
    setp.lt.s32 %p1, %r8, %r9;
    @%p1 bra $L_loop;

    ret;
}
"""

_PTX_WARP_PRIVATE_SAFE = """\
.version 8.5
.target sm_90
.address_size 64

.visible .entry warp_private_safe(.param .u32 n_iters)
.maxntid 128, 1, 1
{
    .reg .pred %p<2>;
    .reg .b32 %r<16>;
    .reg .f32 %f<4>;
    .shared .align 16 .b8 sh_buf[512];

    mov.u32 %r0, %tid.x;
    shl.b32 %r1, %r0, 2;
    mov.u32 %r5, sh_buf;
    add.u32 %r6, %r5, %r1;
    mov.u32 %r8, 0;
    ld.param.u32 %r9, [n_iters];
    mov.f32 %f0, 0f00000000;

$L_loop:
    st.shared.f32 [%r6], %f0;
    bar.sync 0;
    ld.shared.f32 %f1, [%r6];
    add.s32 %r8, %r8, 1;
    setp.lt.s32 %p1, %r8, %r9;
    @%p1 bra $L_loop;

    ret;
}
"""

_PTX_SINGLE_WARP_SAFE = _PTX_LOOP_WAR_BUGGY.replace(
    ".maxntid 128, 1, 1",
    ".maxntid 32, 1, 1",
)

_PTX_MBARRIER_SAFE = """\
.version 8.5
.target sm_90
.address_size 64

.visible .entry mbarrier_pipeline_safe(.param .u32 n_iters)
.maxntid 128, 1, 1
{
    .reg .pred %p<3>;
    .reg .b32 %r<16>;
    .reg .f32 %f<4>;
    .shared .align 16 .b8 sh_buf[512];
    .shared .align 8 .b64 mbar[1];

    mov.u32 %r0, %tid.x;
    shl.b32 %r1, %r0, 2;
    add.u32 %r2, %r0, 32;
    and.b32 %r3, %r2, 127;
    shl.b32 %r4, %r3, 2;
    mov.u32 %r5, sh_buf;
    add.u32 %r6, %r5, %r1;
    add.u32 %r7, %r5, %r4;
    mov.u32 %r8, 0;
    ld.param.u32 %r9, [n_iters];
    mov.u32 %r10, mbar;
    mov.f32 %f0, 0f00000000;

$L_loop:
    st.shared.f32 [%r6], %f0;
    bar.sync 0;
    ld.shared.f32 %f1, [%r7];
    mbarrier.try_wait.parity.shared.b64 %p2, [%r10], 0;
    add.s32 %r8, %r8, 1;
    setp.lt.s32 %p1, %r8, %r9;
    @%p1 bra $L_loop;

    ret;
}
"""


def test_ptx_loop_war_race_detected_json_sarif_and_lean_cert(tmp_path: Path, verify_lean_cert) -> None:
    ptx = tmp_path / "loop_war_buggy.ptx"
    ptx.write_text(_PTX_LOOP_WAR_BUGGY, encoding="utf-8")
    sarif_path = tmp_path / "report.sarif"
    cert_path = tmp_path / "LoopWarCert.lean"

    res, data = _run_audit_json(ptx, "--sarif", str(sarif_path), "--emit-cert", str(cert_path))
    assert res.returncode != 0
    kernels = data["files"][0]["kernels"]
    assert len(kernels) == 1
    k = kernels[0]
    assert not k["ok"]
    assert any(e.startswith("LOOP-WAR-RACE") for e in k["errors"]), k["errors"]
    lws = k["loop_war_findings"]
    assert len(lws) == 1
    assert lws[0]["base_sym"] == "sh_buf"
    assert lws[0]["evaluator"] == "tilecert_lean_native"
    assert lws[0]["cert_replayed"] is False
    assert "lean_verified" not in lws[0]
    assert lws[0]["overlap_lo"] < lws[0]["overlap_hi"]

    sarif = json.loads(sarif_path.read_text(encoding="utf-8"))
    rule_ids = {r["ruleId"] for r in sarif["runs"][0]["results"]}
    assert "tilecert/loop-war-race" in rule_ids

    cert_text = verify_lean_cert(cert_path)
    assert "checkLoopWarRaceFree_false_implies_race" in cert_text
    assert "TraceWarRaceFree 2" in cert_text


def test_ptx_loop_war_fixed_with_trailing_barrier_passes(tmp_path: Path) -> None:
    ptx = tmp_path / "loop_war_fixed.ptx"
    ptx.write_text(_PTX_LOOP_WAR_FIXED, encoding="utf-8")
    res, data = _run_audit_json(ptx)
    assert res.returncode == 0, res.stdout + res.stderr
    k = data["files"][0]["kernels"][0]
    assert k["ok"]
    assert k["loop_war_findings"] == []
    assert not any("LOOP-WAR-RACE" in e for e in k["errors"])


def test_ptx_wmma_generic_bf16_loop_war_detected(tmp_path: Path) -> None:
    ptx = tmp_path / "wmma_bf16_war.ptx"
    ptx.write_text(_PTX_WMMA_BF16_GENERIC_BUGGY, encoding="utf-8")
    res, data = _run_audit_json(ptx)
    assert res.returncode != 0
    k = data["files"][0]["kernels"][0]
    assert len(k["loop_war_findings"]) == 1
    assert k["loop_war_findings"][0]["base_sym"] == "smem_bytes"
    assert "wmma.load" in k["loop_war_findings"][0]["read_op"]


def test_ptx_loop_war_negatives_have_zero_false_positives(tmp_path: Path) -> None:
    cases = [
        ("double_buffered", _PTX_DOUBLE_BUFFERED_SAFE),
        ("disjoint_subbuffers", _PTX_DISJOINT_BUFFERS_SAFE),
        ("warp_private", _PTX_WARP_PRIVATE_SAFE),
        ("single_warp", _PTX_SINGLE_WARP_SAFE),
        ("mbarrier_pipeline", _PTX_MBARRIER_SAFE),
    ]
    for name, src in cases:
        ptx = tmp_path / f"{name}.ptx"
        ptx.write_text(src, encoding="utf-8")
        _, data = _run_audit_json(ptx)
        k = data["files"][0]["kernels"][0]
        assert k["loop_war_findings"] == [], f"Unexpected LOOP-WAR-RACE FP on {name}: {k['loop_war_findings']}"
        assert not any("LOOP-WAR-RACE" in e for e in k["errors"]), f"Unexpected error on {name}: {k['errors']}"


def test_baseline_classifies_loop_war_race() -> None:
    msg = (
        "LOOP-WAR-RACE (pc=10 `ld.shared.f32` vs pc=5 `st.shared.f32`, "
        "loop hdr pc=4, `sh_buf` bytes [128, 256)): cross-warp SMEM write-after-read race"
    )
    assert _classify_err(msg) == "loop_war_race"


_AMD_LOOP_WAR_BUGGY = """\
\t.text
\t.globl amd_loop_war_buggy
\t.type amd_loop_war_buggy,@function
amd_loop_war_buggy:
\t.amdhsa_group_segment_fixed_size 1024
\tv_lshlrev_b32_e32 v2, 2, v0
\tv_and_b32_e32 v3, 63, v0
\tv_lshlrev_b32_e32 v3, 2, v3
\ts_mov_b32 s4, 0
.LBB0_1:
\tds_write_b32 v2, v4
\ts_waitcnt lgkmcnt(0)
\ts_barrier
\tds_read_b32 v5, v3
\ts_waitcnt lgkmcnt(0)
\ts_add_u32 s4, s4, 1
\ts_cmp_lt_u32 s4, s2
\ts_cbranch_scc1 .LBB0_1
\ts_endpgm
.amdgpu_metadata
---
amdhsa.kernels:
  - .name: amd_loop_war_buggy
    .group_segment_fixed_size: 1024
    .max_flat_workgroup_size: 256
    .wavefront_size: 64
...
.end_amdgpu_metadata
"""

_AMD_LOOP_WAR_FIXED = _AMD_LOOP_WAR_BUGGY.replace(
    "\ts_add_u32 s4, s4, 1",
    "\ts_barrier\n\ts_add_u32 s4, s4, 1",
)

_AMD_DIRECT_LDS_BUGGY = """\
\t.text
\t.globl amd_direct_lds_war_buggy
\t.type amd_direct_lds_war_buggy,@function
amd_direct_lds_war_buggy:
\t.amdhsa_group_segment_fixed_size 2048
\ts_mov_b32 m0, 0
\tv_lshlrev_b32_e32 v2, 2, v0
\tv_and_b32_e32 v3, 63, v0
\tv_lshlrev_b32_e32 v3, 2, v3
\ts_mov_b32 s4, 0
.LBB0_1:
\tbuffer_load_dword v2, s[8:11], 0 offen lds
\ts_waitcnt vmcnt(0)
\ts_barrier
\tds_read_b32 v5, v3
\ts_waitcnt lgkmcnt(0)
\ts_add_u32 s4, s4, 1
\ts_cmp_lt_u32 s4, s2
\ts_cbranch_scc1 .LBB0_1
\ts_endpgm
.amdgpu_metadata
---
amdhsa.kernels:
  - .name: amd_direct_lds_war_buggy
    .group_segment_fixed_size: 2048
    .max_flat_workgroup_size: 256
    .wavefront_size: 64
...
.end_amdgpu_metadata
"""

_AMD_GUARDED_LEADING_BARRIER_SAFE = """\
\t.text
\t.globl amd_guarded_lead_bar_safe
\t.type amd_guarded_lead_bar_safe,@function
amd_guarded_lead_bar_safe:
\t.amdhsa_group_segment_fixed_size 1024
\tv_lshlrev_b32_e32 v2, 2, v0
\tv_add_u32_e32 v3, 64, v0
\tv_and_b32_e32 v3, 127, v3
\tv_lshlrev_b32_e32 v3, 2, v3
\ts_mov_b32 s4, 0
.LBB0_1:
\ts_cmp_eq_u32 s4, 0
\ts_cbranch_scc1 .LBB0_3
.LBB0_2:
\ts_barrier
.LBB0_3:
\tds_write_b32 v2, v4
\ts_waitcnt lgkmcnt(0)
\ts_barrier
\tds_read_b32 v5, v3
\ts_waitcnt lgkmcnt(0)
\ts_add_u32 s4, s4, 1
\ts_cmp_lt_u32 s4, s2
\ts_cbranch_scc1 .LBB0_1
\ts_endpgm
.amdgpu_metadata
---
amdhsa.kernels:
  - .name: amd_guarded_lead_bar_safe
    .group_segment_fixed_size: 1024
    .max_flat_workgroup_size: 256
    .wavefront_size: 64
...
.end_amdgpu_metadata
"""

_AMD_DOUBLE_BUFFERED_SAFE = """\
\t.text
\t.globl amd_double_buf_safe
\t.type amd_double_buf_safe,@function
amd_double_buf_safe:
\t.amdhsa_group_segment_fixed_size 2048
\tv_lshlrev_b32_e32 v2, 2, v0
\tv_add_u32_e32 v3, 64, v0
\tv_and_b32_e32 v3, 127, v3
\tv_lshlrev_b32_e32 v3, 2, v3
\ts_mov_b32 s4, 0
.LBB0_1:
\tds_write_b32 v2, v4
\ts_waitcnt lgkmcnt(0)
\ts_barrier
\tds_read_b32 v5, v3
\ts_waitcnt lgkmcnt(0)
\tv_xor_b32_e32 v2, 0x200, v2
\tv_xor_b32_e32 v3, 0x200, v3
\ts_add_u32 s4, s4, 1
\ts_cmp_lt_u32 s4, s2
\ts_cbranch_scc1 .LBB0_1
\ts_endpgm
.amdgpu_metadata
---
amdhsa.kernels:
  - .name: amd_double_buf_safe
    .group_segment_fixed_size: 2048
    .max_flat_workgroup_size: 256
    .wavefront_size: 64
...
.end_amdgpu_metadata
"""

_AMD_WAVE_PRIVATE_1D_SAFE = """\
\t.text
\t.globl amd_wave_private_1d_safe
\t.type amd_wave_private_1d_safe,@function
amd_wave_private_1d_safe:
\t.amdhsa_group_segment_fixed_size 1024
\tv_lshlrev_b32_e32 v2, 2, v0
\ts_mov_b32 s4, 0
.LBB0_1:
\tds_write_b32 v2, v4
\ts_waitcnt lgkmcnt(0)
\ts_barrier
\tds_read_b32 v5, v2
\ts_waitcnt lgkmcnt(0)
\ts_add_u32 s4, s4, 1
\ts_cmp_lt_u32 s4, s2
\ts_cbranch_scc1 .LBB0_1
\ts_endpgm
.amdgpu_metadata
---
amdhsa.kernels:
  - .name: amd_wave_private_1d_safe
    .group_segment_fixed_size: 1024
    .max_flat_workgroup_size: 256
    .wavefront_size: 64
...
.end_amdgpu_metadata
"""

_AMD_WAVE_PRIVATE_2D_SAFE = """\
\t.text
\t.globl amd_wave_private_2d_safe
\t.type amd_wave_private_2d_safe,@function
amd_wave_private_2d_safe:
\t.amdhsa_group_segment_fixed_size 2048
\t.amdhsa_system_vgpr_workitem_id 1
\tv_and_b32_e32 v2, 0x3ff, v0
\tv_lshrrev_b32_e32 v3, 10, v0
\tv_lshlrev_b32_e32 v3, 8, v3
\tv_lshl_add_u32 v2, v2, 2, v3
\ts_mov_b32 s4, 0
.LBB0_1:
\tds_write_b32 v2, v4
\ts_waitcnt lgkmcnt(0)
\ts_barrier
\tds_read_b32 v5, v2
\ts_waitcnt lgkmcnt(0)
\ts_add_u32 s4, s4, 1
\ts_cmp_lt_u32 s4, s2
\ts_cbranch_scc1 .LBB0_1
\ts_endpgm
.amdgpu_metadata
---
amdhsa.kernels:
  - .name: amd_wave_private_2d_safe
    .group_segment_fixed_size: 2048
    .max_flat_workgroup_size: 256
    .wavefront_size: 64
...
.end_amdgpu_metadata
"""

_AMD_SINGLE_WAVE_SAFE = _AMD_LOOP_WAR_BUGGY.replace(
    ".max_flat_workgroup_size: 256",
    ".max_flat_workgroup_size: 64",
)

_AMD_INTERLEAVED_EXACT_LANES_SAFE = """\
\t.text
\t.globl amd_interleaved_lanes_safe
\t.type amd_interleaved_lanes_safe,@function
amd_interleaved_lanes_safe:
\t.amdhsa_group_segment_fixed_size 2048
\tv_and_b32_e32 v2, 63, v0
\tv_lshrrev_b32_e32 v3, 6, v0
\tv_lshlrev_b32_e32 v2, 3, v2
\tv_lshl_add_u32 v2, v3, 2, v2
\ts_mov_b32 s4, 0
.LBB0_1:
\tds_write_b32 v2, v4
\ts_waitcnt lgkmcnt(0)
\ts_barrier
\tds_read_b32 v5, v2
\ts_waitcnt lgkmcnt(0)
\ts_add_u32 s4, s4, 1
\ts_cmp_lt_u32 s4, s2
\ts_cbranch_scc1 .LBB0_1
\ts_endpgm
.amdgpu_metadata
---
amdhsa.kernels:
  - .name: amd_interleaved_lanes_safe
    .group_segment_fixed_size: 2048
    .max_flat_workgroup_size: 128
    .wavefront_size: 64
...
.end_amdgpu_metadata
"""


def test_amdgpu_loop_war_race_detected_json_sarif_and_lean_cert(tmp_path: Path, verify_lean_cert) -> None:
    asm = tmp_path / "amd_loop_war_buggy.s"
    asm.write_text(_AMD_LOOP_WAR_BUGGY, encoding="utf-8")
    sarif_path = tmp_path / "amd_report.sarif"
    cert_path = tmp_path / "AmdLoopWarCert.lean"

    res, data = _run_audit_json(
        asm, "--sarif", str(sarif_path), "--emit-cert", str(cert_path), arch="gfx950"
    )
    assert res.returncode != 0
    k = data["files"][0]["kernels"][0]
    assert not k["ok"]
    assert any(e.startswith("LOOP-WAR-RACE") for e in k["errors"]), k["errors"]
    lws = k["loop_war_findings"]
    assert len(lws) == 1
    assert lws[0]["base_sym"] == "lds"
    assert lws[0]["evaluator"] == "tilecert_lean_native"
    assert lws[0]["cert_replayed"] is False
    assert "lean_verified" not in lws[0]
    assert lws[0]["overlap_lo"] < lws[0]["overlap_hi"]

    sarif = json.loads(sarif_path.read_text(encoding="utf-8"))
    rule_ids = {r["ruleId"] for r in sarif["runs"][0]["results"]}
    assert "tilecert/loop-war-race" in rule_ids

    cert_text = verify_lean_cert(cert_path)
    assert "checkLoopWarRaceFree_false_implies_race" in cert_text
    assert "TraceWarRaceFree 2" in cert_text


def test_amdgpu_loop_war_fixed_with_trailing_s_barrier_passes(tmp_path: Path) -> None:
    asm = tmp_path / "amd_loop_war_fixed.s"
    asm.write_text(_AMD_LOOP_WAR_FIXED, encoding="utf-8")
    res, data = _run_audit_json(asm, arch="gfx950")
    assert res.returncode == 0, res.stdout + res.stderr
    k = data["files"][0]["kernels"][0]
    assert k["ok"]
    assert k["loop_war_findings"] == []
    assert not any("LOOP-WAR-RACE" in e for e in k["errors"])


def test_amdgpu_direct_to_lds_buffer_load_loop_war_detected(tmp_path: Path) -> None:
    asm = tmp_path / "amd_direct_lds_buggy.s"
    asm.write_text(_AMD_DIRECT_LDS_BUGGY, encoding="utf-8")
    res, data = _run_audit_json(asm, arch="gfx950")
    assert res.returncode != 0
    k = data["files"][0]["kernels"][0]
    assert len(k["loop_war_findings"]) == 1
    assert "buffer_load" in k["loop_war_findings"][0]["write_op"]


def test_amdgpu_loop_war_negatives_have_zero_false_positives(tmp_path: Path) -> None:
    cases = [
        ("guarded_leading_barrier", _AMD_GUARDED_LEADING_BARRIER_SAFE),
        ("double_buffered", _AMD_DOUBLE_BUFFERED_SAFE),
        ("wave_private_1d", _AMD_WAVE_PRIVATE_1D_SAFE),
        ("wave_private_2d", _AMD_WAVE_PRIVATE_2D_SAFE),
        ("single_wave", _AMD_SINGLE_WAVE_SAFE),
        ("interleaved_exact_lanes", _AMD_INTERLEAVED_EXACT_LANES_SAFE),
    ]
    for name, src in cases:
        asm = tmp_path / f"{name}.s"
        asm.write_text(src, encoding="utf-8")
        _, data = _run_audit_json(asm, arch="gfx950")
        k = data["files"][0]["kernels"][0]
        assert k["loop_war_findings"] == [], f"Unexpected AMDGPU LOOP-WAR-RACE FP on {name}: {k['loop_war_findings']}"
        assert not any("LOOP-WAR-RACE" in e for e in k["errors"]), f"Unexpected error on {name}: {k['errors']}"
