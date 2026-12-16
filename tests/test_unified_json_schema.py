"""Cross-ISA unified JSON schema & verification_boundary tests (Ticket #23)."""

from __future__ import annotations

import json
import subprocess
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
BIN = REPO_ROOT / ".lake" / "build" / "bin" / "tilecert-lean"

UNIFIED_KEYS = {
    "ok",
    "smem_sites_total",
    "resolved_sites",
    "conflicts",
    "hot_conflicts",
    "hot_spills",
    "errors",
    "warnings",
    "verification_boundary",
}


def _assert_unified_record(rec: dict, *, expect_hot_spills: int, expect_conflicts: int):
    missing = UNIFIED_KEYS - set(rec.keys())
    assert not missing, f"missing unified keys: {missing} in {sorted(rec.keys())}"
    assert isinstance(rec["ok"], bool)
    assert isinstance(rec["smem_sites_total"], int)
    assert isinstance(rec["resolved_sites"], int)
    assert rec["conflicts"] == expect_conflicts
    assert isinstance(rec["hot_conflicts"], int)
    assert rec["hot_spills"] == expect_hot_spills
    assert isinstance(rec["errors"], list)
    assert isinstance(rec["warnings"], list)
    vb = rec["verification_boundary"]
    assert isinstance(vb, dict)
    assert isinstance(vb.get("proved"), list) and len(vb["proved"]) >= 1
    assert isinstance(vb.get("static_guardrails"), list)


def test_unified_json_schema_across_all_four_isa_frontends(tmp_path: Path):
    # 1. audit-ptx
    ptx = tmp_path / "k.ptx"
    ptx.write_text(
        """
.version 8.5
.target sm_90a
.address_size 64
.visible .entry ptx_k() {
    .shared .align 16 .b8 smem[4096];
    .reg .u32 %r<5>;
    mov.u32 %r0, %tid.x;
    shl.b32 %r1, %r0, 2;
    mov.u32 %r3, smem;
    add.u32 %r4, %r3, %r1;
    ld.shared.u32 %r2, [%r4];
    ret;
}
""",
        encoding="utf-8",
    )
    r_ptx = subprocess.run([str(BIN), "audit-ptx", str(ptx), "--json"], capture_output=True, text=True, check=False)
    assert r_ptx.returncode == 0, r_ptx.stderr
    k_ptx = json.loads(r_ptx.stdout)["kernels"][0]
    _assert_unified_record(k_ptx, expect_hot_spills=0, expect_conflicts=0)
    assert k_ptx["smem_sites_total"] == 1
    assert k_ptx["resolved_sites"] == 1

    # 2. audit-sass (with 2 hot-loop LDL/STL spills)
    sass = tmp_path / "k.sass"
    sass.write_text(
        """
arch = sm_90a
		Function : sass_k
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  IMAD.SHL.U32 R1, R0, 0x4, RZ ;
        /*0020*/  LDS R4, [R1] ;
        /*0030*/  STL [R2], R4 ;
        /*0040*/  LDL R5, [R2] ;
        /*0050*/  BRA 0x20 ;
        /*0060*/  EXIT ;
""",
        encoding="utf-8",
    )
    r_sass = subprocess.run([str(BIN), "audit-sass", str(sass), "--json"], capture_output=True, text=True, check=False)
    assert r_sass.returncode == 0, r_sass.stderr
    k_sass = json.loads(r_sass.stdout)["kernels"][0]
    _assert_unified_record(k_sass, expect_hot_spills=2, expect_conflicts=0)
    assert k_sass["smem_sites_total"] == 1
    assert k_sass["resolved_sites"] == 1
    assert "hot_loop_ldl_stl_spills" in k_sass["verification_boundary"]["static_guardrails"]

    # 3. audit-amdgpu (with 2 hot-loop scratch spills)
    amd = tmp_path / "k.s"
    amd.write_text(
        """
	.text
	.globl	amd_k
	.type	amd_k,@function
amd_k:
	v_lshlrev_b32_e32 v1, 2, v0
.LBB0_1:
	ds_read_b32 v2, v1
	scratch_load_dword v3, off, s32 offset:16
	scratch_store_dword off, v3, s32 offset:16
	s_cbranch_scc0 .LBB0_1
	s_endpgm
.Lfunc_end0:
""",
        encoding="utf-8",
    )
    r_amd = subprocess.run(
        [str(BIN), "audit-amdgpu", str(amd), "--arch", "gfx942", "--json"],
        capture_output=True,
        text=True,
        check=False,
    )
    assert r_amd.returncode == 0, r_amd.stderr
    k_amd = json.loads(r_amd.stdout)["kernels"][0]
    _assert_unified_record(k_amd, expect_hot_spills=2, expect_conflicts=0)
    assert k_amd["smem_sites_total"] == 1
    assert k_amd["resolved_sites"] == 1
    assert "hot_loop_scratch_spills" in k_amd["verification_boundary"]["static_guardrails"]

    # 4. audit-ttgir
    ttgir = tmp_path / "k.ttgir"
    ttgir.write_text(
        """
#shared = #ttg.swizzled_shared<{vec = 8, perPhase = 1, maxPhase = 8, order = [1, 0]}>
module attributes {"ttg.target" = "cuda:90", "ttg.num-warps" = 4 : i32} {
  tt.func public @ttgir_k() {
    %0 = ttg.local_alloc : () -> !ttg.memdesc<64x64xf16, #shared, #ttg.shared_memory, mutable>
    tt.return
  }
}
""",
        encoding="utf-8",
    )
    r_ttg = subprocess.run([str(BIN), "audit-ttgir", str(ttgir), "--json"], capture_output=True, text=True, check=False)
    assert r_ttg.returncode == 0, r_ttg.stderr
    m_ttg = json.loads(r_ttg.stdout)
    _assert_unified_record(m_ttg, expect_hot_spills=0, expect_conflicts=0)
    assert m_ttg["smem_sites_total"] == 1
    assert m_ttg["resolved_sites"] == 1
