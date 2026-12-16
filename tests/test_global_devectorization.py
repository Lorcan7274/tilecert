"""Tests for hot-loop & contiguous global load/store de-vectorization guardrails (Ticket #21)."""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
BIN = REPO_ROOT / ".lake" / "build" / "bin" / "tilecert-lean"
TILECERT_CLI = [sys.executable, "-m", "tilecert.cli"]


def test_sass_global_devectorization_bursts_and_negative_controls(tmp_path: Path):
    sass = tmp_path / "gdevec.sass"
    sass.write_text(
        """
arch = sm_90a
		Function : bad_global_devec
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  LDG.E.U16 R4, desc[UR6][R2.64] ;
        /*0020*/  LDG.E.U16 R5, desc[UR6][R2.64+0x2] ;
        /*0030*/  LDG.E.U16 R6, desc[UR6][R2.64+0x4] ;
        /*0040*/  LDG.E.U16 R7, desc[UR6][R2.64+0x6] ;
        /*0050*/  STG.E.U8 desc[UR6][R8.64], R4 ;
        /*0060*/  STG.E.U8 desc[UR6][R8.64+0x1], R5 ;
        /*0070*/  STG.E.U8 desc[UR6][R8.64+0x2], R6 ;
        /*0080*/  STG.E.U8 desc[UR6][R8.64+0x3], R7 ;
        /*0090*/  BRA 0x50 ;
        /*00a0*/  EXIT ;

		Function : clean_negative_controls
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  LDG.E.U8 R4, desc[UR6][R2.64] ;
        /*0020*/  LDG.E.U8 R5, desc[UR6][R2.64+0x1] ;
        /*0030*/  STG.E.U16 desc[UR6][R8.64], R4 ;
        /*0040*/  STG.E.U16 desc[UR6][R8.64+0x4], R5 ;
        /*0050*/  STG.E.U16 desc[UR6][R8.64+0x8], R6 ;
        /*0060*/  STG.E.U16 desc[UR6][R8.64+0xc], R7 ;
        /*0070*/  STG.E.U16 desc[UR6][R10.64], R4 ;
        /*0080*/  STG.E.U16 desc[UR6][R10.64+0x2], R5 ;
        /*0090*/  IADD3 R10, R10, 0x4, RZ ;
        /*00a0*/  STG.E.U16 desc[UR6][R10.64+0x4], R6 ;
        /*00b0*/  STG.E.U16 desc[UR6][R10.64+0x6], R7 ;
        /*00c0*/  EXIT ;
""",
        encoding="utf-8",
    )
    r = subprocess.run([str(BIN), "audit-sass", str(sass), "--json"], capture_output=True, text=True, check=False)
    assert r.returncode == 0, r.stderr
    ks = {k["name"]: k for k in json.loads(r.stdout)["kernels"]}

    kb = ks["bad_global_devec"]
    assert kb["global_devec_bursts"] == 2
    assert kb["stats"]["global_devec_hot_bursts"] == 1
    assert kb["stats"]["ldg_narrow"] == 4
    assert kb["stats"]["stg_narrow"] == 4
    assert any("GLOBAL-DEVEC (hot loop): 4x contiguous 1B `STG`" in w for w in kb["warnings"])
    assert any("GLOBAL-DEVEC: 4x contiguous 2B `LDG`" in w for w in kb["warnings"])
    assert "global_devectorization" in kb["verification_boundary"]["static_guardrails"]

    # Negative controls: <=3 ops, non-adjacent stride, and mutated base register must NOT warn
    kc = ks["clean_negative_controls"]
    assert kc["global_devec_bursts"] == 0
    assert not any("GLOBAL-DEVEC" in w for w in kc["warnings"])

    # SARIF rule check
    rs = subprocess.run(
        [str(BIN), "audit-sass", str(sass), "--format", "sarif"],
        capture_output=True,
        text=True,
        check=False,
    )
    assert rs.returncode == 0, rs.stderr
    sarif = json.loads(rs.stdout)
    rules = {res["ruleId"] for res in sarif["runs"][0]["results"]}
    assert "tilecert/global-devectorization" in rules


def test_amdgpu_global_devectorization_bursts_and_sarif(tmp_path: Path):
    asm = tmp_path / "amd_gdevec.s"
    asm.write_text(
        """
	.text
	.globl	amd_bad_global_devec
	.type	amd_bad_global_devec,@function
amd_bad_global_devec:
	global_load_ushort v4, v[2:3], off
	global_load_ushort v5, v[2:3], off offset:2
	global_load_ushort v6, v[2:3], off offset:4
	global_load_ushort v7, v[2:3], off offset:6
.LBB0_1:
	global_store_byte v[8:9], v4, off
	global_store_byte v[8:9], v5, off offset:1
	global_store_byte v[8:9], v6, off offset:2
	global_store_byte v[8:9], v7, off offset:3
	s_cbranch_scc0 .LBB0_1
	s_endpgm
.Lfunc_end0:

	.globl	amd_clean_mutated_base
	.type	amd_clean_mutated_base,@function
amd_clean_mutated_base:
	global_store_short v[8:9], v4, off
	global_store_short v[8:9], v5, off offset:2
	v_add_u32_e32 v8, 4, v8
	global_store_short v[8:9], v6, off offset:4
	global_store_short v[8:9], v7, off offset:6
	s_endpgm
.Lfunc_end1:
""",
        encoding="utf-8",
    )
    r = subprocess.run(
        [str(BIN), "audit-amdgpu", str(asm), "--arch", "gfx942", "--json"],
        capture_output=True,
        text=True,
        check=False,
    )
    assert r.returncode == 0, r.stderr
    ks = {k["name"]: k for k in json.loads(r.stdout)["kernels"]}

    kb = ks["amd_bad_global_devec"]
    assert kb["global_devec_bursts"] == 2
    assert any("GLOBAL-DEVEC (hot loop): 4x contiguous 1B `global_store`" in w for w in kb["warnings"])
    assert any("GLOBAL-DEVEC: 4x contiguous 2B `global_load`" in w for w in kb["warnings"])
    assert "global_devectorization" in kb["verification_boundary"]["static_guardrails"]

    kc = ks["amd_clean_mutated_base"]
    assert kc["global_devec_bursts"] == 0
    assert not any("GLOBAL-DEVEC" in w for w in kc["warnings"])

    rs = subprocess.run(
        [str(BIN), "audit-amdgpu", str(asm), "--arch", "gfx942", "--format", "sarif"],
        capture_output=True,
        text=True,
        check=False,
    )
    assert rs.returncode == 0, rs.stderr
    sarif = json.loads(rs.stdout)
    rules = {res["ruleId"] for res in sarif["runs"][0]["results"]}
    assert "tilecert/global-devectorization" in rules


def test_compare_flags_global_devectorization_regression(tmp_path: Path):
    before = tmp_path / "before.sass"
    after = tmp_path / "after.sass"
    before.write_text(
        """
arch = sm_90a
		Function : store_kernel
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  STG.E.64 desc[UR6][R8.64], R4 ;
        /*0020*/  EXIT ;
""",
        encoding="utf-8",
    )
    after.write_text(
        """
arch = sm_90a
		Function : store_kernel
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  STG.E.U16 desc[UR6][R8.64], R4 ;
        /*0020*/  STG.E.U16 desc[UR6][R8.64+0x2], R5 ;
        /*0030*/  STG.E.U16 desc[UR6][R8.64+0x4], R6 ;
        /*0040*/  STG.E.U16 desc[UR6][R8.64+0x6], R7 ;
        /*0050*/  EXIT ;
""",
        encoding="utf-8",
    )
    rc = subprocess.run(
        [*TILECERT_CLI, "compare", str(before), str(after), "--json"],
        capture_output=True,
        text=True,
        check=False,
    )
    assert rc.returncode == 1, rc.stdout + rc.stderr
    rep = json.loads(rc.stdout)
    assert rep["passed"] is False
    assert rep["kernels"][0]["global_devectorization_regression"] is True
    assert rep["kernels"][0]["status"] == "GLOBAL_DEVEC_REGRESSION"
