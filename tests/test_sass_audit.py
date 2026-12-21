"""End-to-end tests for native NVIDIA SASS auditing (`tilecert-lean audit-sass`)."""

import json
import subprocess
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
BIN = REPO_ROOT / ".lake" / "build" / "bin" / "tilecert-lean"
TILECERT_CLI = [sys.executable, "-m", "tilecert.cli"]


def run_sass(sass_text: str, *extra_args: str, tmp_path: Path):
    p = tmp_path / "test.sass"
    p.write_text(sass_text)
    return subprocess.run(
        [str(BIN), "audit-sass", str(p), *extra_args],
        capture_output=True,
        text=True,
        check=False,
    )


def test_sass_sm120_smem_and_global_coalesced(tmp_path: Path):
    """SM120 shared memory staging + descriptor-addressed LDG/STG coalescing."""
    sass = """
Fatbin elf code:
================
arch = sm_120
	.target	sm_120
		Function : vector_smem_sm120
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  S2UR UR4, SR_CTAID.X ;
        /*0020*/  LDC R9, c[0x0][0x360] ;
        /*0030*/  IMAD R5, R9, UR4, R0 ;
        /*0040*/  LDC.64 R2, c[0x0][0x380] ;
        /*0050*/  LDCU.64 UR6, c[0x0][0x358] ;
        /*0060*/  IMAD.WIDE R2, R5, 0x4, R2 ;
        /*0070*/  LDG.E R3, desc[UR6][R2.64] ;
        /*0080*/  S2UR UR5, SR_CgaCtaId ;
        /*0090*/  UMOV UR4, 0x400 ;
        /*00a0*/  ULEA UR4, UR5, UR4, 0x18 ;
        /*00b0*/  LEA R7, R0, UR4, 0x2 ;
        /*00c0*/  STS [R7], R3 ;
        /*00d0*/  LDS R8, [R7] ;
        /*00e0*/  STG.E desc[UR6][R2.64], R8 ;
        /*00f0*/  EXIT ;
"""
    r = run_sass(sass, "--check-global", "--json", tmp_path=tmp_path)
    assert r.returncode == 0, r.stderr
    data = json.loads(r.stdout)
    assert len(data["kernels"]) == 1
    k = data["kernels"][0]
    assert k["arch"] == "sm_120"
    assert k["conflict_sites"] == 0
    assert k["unresolved_sites"] == 0
    assert k["error_sites"] == 0
    assert len(k["sites"]) == 2
    assert all(s["bank_conflict_free"] for s in k["sites"])
    assert len(k["global_sites"]) == 2
    assert all(g["coalesced"] and g["distinct_sectors"] == 4 for g in k["global_sites"])


def test_sass_sm89_scaled_reg_addressing(tmp_path: Path):
    """SM89 `[R11.X4]` register-scaled shared memory addressing."""
    sass = """
arch = sm_89
		Function : vector_smem_sm89
        /*0000*/  S2R R11, SR_TID.X ;
        /*0010*/  STS [R11.X4], R6 ;
        /*0020*/  IMAD.SHL.U32 R4, R11, 0x4, RZ ;
        /*0030*/  LDS R5, [R4] ;
        /*0040*/  EXIT ;
"""
    r = run_sass(sass, "--json", tmp_path=tmp_path)
    assert r.returncode == 0, r.stderr
    k = json.loads(r.stdout)["kernels"][0]
    assert k["conflict_sites"] == 0
    assert k["error_sites"] == 0
    assert len(k["sites"]) == 2
    assert all(s["bank_conflict_free"] and not s["misaligned"] for s in k["sites"])


def test_sass_stsm_and_lds128_conflict_plus_swizzle_fix(tmp_path: Path):
    """SM120a STSM.16.M88.4 and LDS.128 at 32B stride cause 2-way conflict; Swizzle<3,4,3> fixes it."""
    sass = """
arch = sm_120a
		Function : stsm_epilogue_stride32
        /*0000*/  S2R R17, SR_TID.X ;
        /*0010*/  S2UR UR5, SR_CgaCtaId ;
        /*0020*/  UMOV UR4, 0x400 ;
        /*0030*/  ULEA UR4, UR5, UR4, 0x18 ;
        /*0040*/  LEA R0, R17, UR4, 0x5 ;
        /*0050*/  STSM.16.M88.4 [R0], R4 ;
        /*0060*/  LDS.128 R12, [R0] ;
        /*0070*/  EXIT ;
"""
    r = run_sass(sass, "--suggest-fix", tmp_path=tmp_path)
    assert r.returncode == 0, r.stderr
    assert "maxWay=2 excess=4" in r.stdout
    assert "FIX: Swizzle<3,4,3>" in r.stdout


def test_sass_lop3_xor_swizzle_eliminates_conflict(tmp_path: Path):
    """LOP3.LUT (0x3c = a ^ b) XOR swizzle eliminates 32-way bank conflict in SASS."""
    sass = """
arch = sm_90a
		Function : swizzled_col_load
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  IMAD.SHL.U32 R1, R0, 0x80, RZ ;
        /*0020*/  IMAD.SHL.U32 R2, R0, 0x4, RZ ;
        /*0030*/  LOP3.LUT R2, R2, 0x7c, RZ, 0xc0, !PT ;
        /*0040*/  LOP3.LUT R3, R1, R2, RZ, 0x3c, !PT ;
        /*0050*/  LDS R4, [R3] ;
        /*0060*/  EXIT ;
"""
    r = run_sass(sass, "--json", tmp_path=tmp_path)
    assert r.returncode == 0, r.stderr
    k = json.loads(r.stdout)["kernels"][0]
    assert k["conflict_sites"] == 0
    assert len(k["sites"]) == 1
    assert k["sites"][0]["bank_conflict_free"]


def test_sass_detects_ptxas_lds64_split_and_hot_spills(tmp_path: Path):
    """Detects consecutive +4B LDS.32 splits (FBGEMM#6979) and PATTERN-09 hot-loop LDL/STL spills."""
    sass = """
arch = sm_90a
		Function : fbgemm_split_lds32_and_spill
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  IMAD.SHL.U32 R1, R0, 0x8, RZ ;
        /*0020*/  LDS R4, [R1] ;
        /*0030*/  LDS R5, [R1+0x4] ;
        /*0040*/  STL [R2], R4 ;
        /*0050*/  LDL R6, [R2] ;
        /*0060*/  BRA 0x20 ;
        /*0070*/  EXIT ;
"""
    r = run_sass(sass, "--json", tmp_path=tmp_path)
    assert r.returncode == 0, r.stderr
    k = json.loads(r.stdout)["kernels"][0]
    assert k["stats"]["lds_32"] == 2
    assert k["stats"]["ldl_spills"] == 1
    assert k["stats"]["stl_spills"] == 1
    assert k["stats"]["hot_spills"] == 2
    assert any("LDS.64" in w for w in k["warnings"])
    assert any("PATTERN-09" in w for w in k["warnings"])


def test_sass_emit_cert_typechecks(tmp_path: Path, verify_lean_cert):
    """Emitted SASS Lean 4 certificate typechecks independently via `lake env lean`."""
    sass = """
arch = sm_120
		Function : clean_lds128_cert
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  LEA R1, R0, RZ, 0x4 ;
        /*0020*/  LDS.128 R4, [R1] ;
        /*0030*/  EXIT ;
"""
    cert_path = tmp_path / "SassCert.lean"
    r = run_sass(sass, "--emit-cert", str(cert_path), tmp_path=tmp_path)
    assert r.returncode == 0, r.stderr
    assert cert_path.exists()
    cert_txt = verify_lean_cert(cert_path)
    assert "MaskedBankConflictFree .load .b128" in cert_txt


def test_sass_sm120_pipelined_uiadd3_voteu_and_predicated_ldgsts(tmp_path: Path):
    """SM120 2-predicate UIADD3, VOTEU.ALL, @!P0 predicated LDGSTS, and dead @!PT LDS filtering."""
    sass = """
arch = sm_120
		Function : pipelined_tile_kernel
        /*0010*/  S2R R20, SR_TID.X ;
        /*0020*/  S2UR UR6, SR_CgaCtaId ;
        /*0040*/  UMOV UR4, 0x400 ;
        /*0050*/  UIADD3 UR5, UPT, UPT, UR4, 0x400, URZ ;
        /*0080*/  ULEA UR7, UR6, UR4, 0x18 ;
        /*0090*/  ULEA UR5, UR6, UR5, 0x18 ;
        /*00a0*/  ISETP.GT.U32.AND P0, PT, R20.reuse, 0xf, PT ;
        /*00c0*/  SHF.L.U32 R0, R20, 0x4, RZ ;
        /*00e0*/  LOP3.LUT R6, R0, 0xf0, RZ, 0xc0, !PT ;
        /*0100*/  IADD R7, R0, UR7 ;
        /*0110*/  VOTEU.ALL UP0, P0 ;
        /*0120*/  @!P0 IADD R9, R0.reuse, UR5 ;
        /*0130*/  @!PT LDS RZ, [RZ] ;
        /*0160*/  LDGSTS.E.LTC128B.128 [R7], desc[UR8][R2.64] ;
        /*0170*/  @!UP0 UIADD3 UR4, UPT, UPT, UR4, 0x400, URZ ;
        /*0180*/  @!P0 LDGSTS.E.LTC128B.128 [R9], desc[UR8][R4.64] ;
        /*0190*/  @!UP0 ULEA UR4, UR6, UR4, 0x18 ;
        /*01c0*/  @!P0 IADD R21, R0, UR4 ;
        /*01d0*/  @!P0 LDGSTS.E.LTC128B.128 [R21+0x100], desc[UR8][R4.64+0x100] ;
        /*0240*/  LDSM.16.M88.2 R10, [R6+UR5] ;
        /*0250*/  LDSM.16.M88.4 R12, [R0+UR7] ;
        /*02f0*/  EXIT ;
"""
    r = run_sass(sass, "--json", tmp_path=tmp_path)
    assert r.returncode == 0, r.stderr
    k = json.loads(r.stdout)["kernels"][0]
    assert k["unresolved_sites"] == 0
    assert k["conflict_sites"] == 0
    assert k["stats"]["lds_32"] == 0  # dead @!PT LDS filtered
    assert len(k["sites"]) == 5  # 3 LDGSTS + 2 LDSM, all resolved and BCF
    assert all(s["resolved"] and s["bank_conflict_free"] for s in k["sites"])


def test_sass_suggest_fix_cert_typechecks(tmp_path: Path, verify_lean_cert):
    """`audit-sass --suggest-fix --emit-cert` emits kernel-checked Swizzle.Valid + BCF theorems."""
    sass = """
arch = sm_120a
		Function : stsm_conflict_fix_cert
        /*0000*/  S2R R17, SR_TID.X ;
        /*0010*/  UMOV UR4, 0x400 ;
        /*0020*/  LEA R0, R17, UR4, 0x5 ;
        /*0030*/  STSM.16.M88.4 [R0], R4 ;
        /*0040*/  EXIT ;
"""
    cert_path = tmp_path / "SassFixCert.lean"
    r = run_sass(sass, "--suggest-fix", "--emit-cert", str(cert_path), tmp_path=tmp_path)
    assert r.returncode == 0, r.stderr
    txt = verify_lean_cert(cert_path)
    assert "suggested_swizzle_valid" in txt
    assert "suggested_swizzle_bcf" in txt


def test_python_cli_audit_and_compare_sass(tmp_path: Path):
    """Python CLI `tilecert audit` and `tilecert compare` support `.sass` directly."""
    before_sass = tmp_path / "before.sass"
    after_sass = tmp_path / "after.sass"
    before_sass.write_text("""
arch = sm_90a
		Function : vec_kernel
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  IMAD.SHL.U32 R1, R0, 0x8, RZ ;
        /*0020*/  LDS.64 R4, [R1] ;
        /*0030*/  EXIT ;
""")
    after_sass.write_text("""
arch = sm_90a
		Function : vec_kernel
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  IMAD.SHL.U32 R1, R0, 0x8, RZ ;
        /*0020*/  LDS R4, [R1] ;
        /*0030*/  LDS R5, [R1+0x4] ;
        /*0040*/  EXIT ;
""")
    ra = subprocess.run([*TILECERT_CLI, "audit", str(before_sass)], capture_output=True, text=True, check=False)
    assert ra.returncode == 0, ra.stdout + ra.stderr
    assert "vec_kernel" in ra.stdout

    rc = subprocess.run([*TILECERT_CLI, "diff", str(before_sass), str(after_sass), "--json"], capture_output=True, text=True, check=False)
    assert rc.returncode == 1, rc.stdout + rc.stderr
    cmp_doc = json.loads(rc.stdout)
    assert cmp_doc["passed"] is False
    assert cmp_doc["kernels"][0]["vectorization_regression"] is True


def test_sass_sm90a_leahi_signed_div_bias_fbgemm_pattern(tmp_path: Path):
    """SM90a `SHF.R.S32.HI` + `LEA.HI` signed `tid / 2^k` division bias (FBGEMM#6979 pattern)."""
    sass = """
arch = sm_90a
		Function : leahi_div_bias_kernel
        /*0010*/  S2R R0, SR_TID.X ;
        /*0020*/  SHF.R.S32.HI R3, RZ, 0x1f, R0 ;
        /*0030*/  LEA.HI R2, R3, R0, RZ, 0x2 ;
        /*0040*/  SHF.R.S32.HI R4, RZ, 0x2, R2 ;
        /*0050*/  UMOV UR4, 0x400 ;
        /*0060*/  LEA R7, R4, UR4, 0x7 ;
        /*0070*/  LDS.128 R12, [R7] ;
        /*0080*/  EXIT ;
"""
    r = run_sass(sass, "--json", tmp_path=tmp_path)
    assert r.returncode == 0, r.stderr
    k = json.loads(r.stdout)["kernels"][0]
    assert k["unresolved_sites"] == 0
    assert len(k["sites"]) == 1
    assert k["sites"][0]["resolved"] is True
    assert k["sites"][0]["max_way"] == 2


def test_sass_sm120a_annotations_and_viadd_prmt_sgxt(tmp_path: Path):
    """SM120a `&wr=...`/`?trans1` scoreboard annotations + VIADD/SGXT/CS2R parse cleanly."""
    sass = """
	code for sm_120a
		Function : sm120a_annotated_kernel
        /*0000*/  S2R R0, SR_TID.X                                                ?trans1;
        /*0010*/  CS2R R8, SRZ                                                    ?WAIT3_END_GROUP;
        /*0020*/  SGXT.U32 R1, R0, 0x5                                            ?trans1;
        /*0030*/  VIADD R2, R1, R8                                                ?trans1;
        /*0040*/  LEA R4, R2, RZ, 0x4                                             ?trans1;
        /*0050*/  LDS.128 R4, [R4+0xe0]                               &wr=0x1     ?trans1;
        /*0060*/  EXIT                                                            ?trans1;
"""
    r = run_sass(sass, "--json", tmp_path=tmp_path)
    assert r.returncode == 0, r.stderr
    k = json.loads(r.stdout)["kernels"][0]
    assert k["arch"] == "sm_120a"
    assert k["unresolved_sites"] == 0
    assert k["conflict_sites"] == 0
    assert k["error_sites"] == 0


def test_sass_leahi_3op_cub_padding_no_false_conflict(tmp_path: Path):
    """3-operand `LEA.HI.SX32 Rd, Ra, Rb, 0x1b` implements CUB `idx + (idx >> 5)` padding."""
    sass = """
	code for sm_90a
		Function : cub_warp_transpose_padded
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  LEA R1, R0, RZ, 0x4 ;
        /*0020*/  LEA.HI.SX32 R1, R1, R1, 0x1b ;
        /*0030*/  LEA R1, R1, RZ, 0x2 ;
        /*0040*/  LDS R4, [R1] ;
        /*0050*/  EXIT ;
"""
    r = run_sass(sass, "--json", tmp_path=tmp_path)
    assert r.returncode == 0, r.stderr
    k = json.loads(r.stdout)["kernels"][0]
    assert k["unresolved_sites"] == 0
    assert k["conflict_sites"] == 0


def test_sass_stsm_x2_pointer_lane_mask_no_false_write_race(tmp_path: Path):
    """`STSM.16.M88.2` only uses lanes 0..15 pointers (lanes 16..31 ignored by hardware)."""
    sass = """
	code for sm_120a
		Function : stsm_x2_kernel
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  LOP3.LUT R1, R0, 0xf, RZ, 0xc0, !PT ;
        /*0020*/  LEA R2, R1, RZ, 0x4 ;
        /*0030*/  STSM.16.M88.2 [R2], R4 ;
        /*0040*/  EXIT ;
"""
    r = run_sass(sass, "--json", tmp_path=tmp_path)
    assert r.returncode == 0, r.stderr
    k = json.loads(r.stdout)["kernels"][0]
    assert k["unresolved_sites"] == 0
    assert k["error_sites"] == 0
    assert k["sites"][0]["active_lanes"] == 16
    assert k["sites"][0]["write_race"] is False


def test_sass_arch_code_for_sm89_and_first_party_filter(tmp_path: Path):
    """Detects `code for sm_89` and filters CUB vendor kernels under `--first-party-only`."""
    sass = """
	code for sm_89
		Function : _ZN3cub17CUB_200802_SM_89012VendorKernelEv
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  LDS R2, [R0] ;
        /*0020*/  EXIT ;
		Function : first_party_kernel
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  LEA R1, R0, RZ, 0x2 ;
        /*0020*/  LDS R2, [R1] ;
        /*0030*/  EXIT ;
"""
    r = run_sass(sass, "--first-party-only", "--json", tmp_path=tmp_path)
    assert r.returncode == 0, r.stderr
    ks = json.loads(r.stdout)["kernels"]
    assert len(ks) == 1
    assert ks[0]["name"] == "first_party_kernel"
    assert ks[0]["arch"] == "sm_89"
    assert ks[0]["conflict_sites"] == 0


def test_sass_uniform_sts_after_branch_no_false_write_race(tmp_path: Path):
    """Warp-leader uniform `STS [UR7+0x1c0]` after a branch is not flagged as a 32-lane write race."""
    sass = """
	code for sm_100a
		Function : warp_specialized_uniform_sts
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  UMOV UR7, 0x100 ;
        /*0020*/  @!P0 BRA 0x40 ;
        /*0030*/  STS [UR7+0x1c0], R4 ;
        /*0040*/  EXIT ;
"""
    r = run_sass(sass, "--json", tmp_path=tmp_path)
    assert r.returncode == 0, r.stderr
    k = json.loads(r.stdout)["kernels"][0]
    assert k["error_sites"] == 0
    assert k["sites"][0]["write_race"] is False


def test_sass_unresolved_coverage_and_hot_only_exit(tmp_path):
    """`smem_sites_sliced` tracks resolved sites only, and `--hot-only` filters exit keys."""
    sass = """
\tcode for sm_90a
\tFunction : cold_conflict_and_unresolved
\t/*0000*/ S2R R0, SR_TID.X ;
\t/*0010*/ IMAD.SHL.U32 R1, R0, 0x80, RZ ;
\t/*0020*/ LDS R2, [R1] ;
\t/*0030*/ LDS R3, [R99] ;
\t/*0040*/ EXIT ;
"""
    p = tmp_path / "cold.sass"
    p.write_text(sass)
    empty_base = tmp_path / "base.json"
    empty_base.write_text('{"findings": []}\n')

    r_all = subprocess.run(
        [str(BIN), "audit-sass", str(p), "--baseline", str(empty_base), "--json"],
        capture_output=True, text=True, check=False,
    )
    assert r_all.returncode == 1
    k = json.loads(r_all.stdout)["kernels"][0]
    assert k["smem_sites_total"] == 2
    assert k["resolved_sites"] == 1
    assert k["smem_sites_sliced"] == 1
    assert "smem_site_reports" not in k

    r_hot = subprocess.run(
        [str(BIN), "audit-sass", str(p), "--baseline", str(empty_base), "--hot-only", "--json"],
        capture_output=True, text=True, check=False,
    )
    assert r_hot.returncode == 0

    r_strict = subprocess.run(
        [str(BIN), "audit-sass", str(p), "--strict", "--json"],
        capture_output=True, text=True, check=False,
    )
    assert r_strict.returncode == 1


def test_sass_imad_hi_barrett_division(tmp_path: Path):
    """Exact 64-bit signed `IMAD.HI` and unsigned `IMAD.HI.U32` resolve magic-number div/mod."""
    sass = """
	code for sm_90a
		Function : barrett_div_kernel
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  IMAD.HI.U32 R1, R0, 0xaaaaaaab, RZ ;
        /*0020*/  SHF.R.U32.HI R1, RZ, 0x1, R1 ;
        /*0030*/  IMAD R2, -R1, 0x3, R0 ;
        /*0040*/  LEA R3, R2, RZ, 0x2 ;
        /*0050*/  LDS R4, [R3] ;
        /*0060*/  IADD3 R5, R0, 0xb0, RZ ;
        /*0070*/  IMAD.HI R6, R5, -0x4de9bd37, R5 ;
        /*0080*/  SHF.R.S32.HI R6, RZ, 0x7, R6 ;
        /*0090*/  LEA R7, R6, RZ, 0x2 ;
        /*00a0*/  LDS R8, [R7] ;
        /*00b0*/  EXIT ;
"""
    r = run_sass(sass, "--json", tmp_path=tmp_path)
    assert r.returncode == 0, r.stderr
    k = json.loads(r.stdout)["kernels"][0]
    assert k["unresolved_sites"] == 0
    assert len(k["sites"]) == 2
    # Both `tid % 3 * 4` (broadcasts across 3 words) and `(tid + 176) / 184 * 4` (0 or 4) are BCF!
    assert k["conflict_sites"] == 0
    assert all(s["resolved"] and s["bank_conflict_free"] for s in k["sites"])


def test_sass_const_bank_param_no_zero_annihilation_and_parametric(tmp_path: Path):
    """`c[0x0][off]` runtime stride never zero-annihilates and triggers exact mod-128B parametric check."""
    sass = """
	code for sm_90a
		Function : param_stride_kernel
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  LDC R9, c[0x0][0x168] ;
        /*0020*/  IMAD R4, R0, R9, RZ ;
        /*0030*/  LEA R4, R4, RZ, 0x2 ;
        /*0040*/  LDS R5, [R4] ;
        /*0050*/  EXIT ;
"""
    r = run_sass(sass, "--json", tmp_path=tmp_path)
    assert r.returncode == 0, r.stderr
    k = json.loads(r.stdout)["kernels"][0]
    assert k["unresolved_sites"] == 0
    assert k["smem_sites_total"] == 1
    assert k["smem_sites_sliced"] == 0
    assert k["resolved_sites"] == 1
    assert len(k["parametric_sites"]) == 1
    ps = k["parametric_sites"][0]
    assert ps["param_name"] == "c[0x0][0x168]"
    assert ps["verdict"] == "CONDITIONAL_BCF"
    assert ps["worst_way"] == 32
    assert ps["periodicity_proved"] is True


def test_sass_shfl_bfly_idx_up_down(tmp_path: Path):
    """Concrete 32-lane `SHFL.{BFLY,IDX,UP,DOWN}` resolves shuffle-computed SMEM addresses."""
    sass = """
	code for sm_90a
		Function : shfl_smem_kernel
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  SHFL.BFLY PT, R1, R0, 0x1, 0x1f ;
        /*0020*/  LEA R2, R1, RZ, 0x2 ;
        /*0030*/  LDS R4, [R2] ;
        /*0040*/  SHFL.IDX PT, R3, R2, RZ, 0x1f ;
        /*0050*/  LDS R5, [R3] ;
        /*0060*/  SHFL.UP PT, R6, R0, 0x1, RZ ;
        /*0070*/  SHFL.DOWN PT, R7, R0, 0x1, 0x1f ;
        /*0080*/  LEA R8, R6, RZ, 0x2 ;
        /*0090*/  LEA R9, R7, RZ, 0x2 ;
        /*00a0*/  LDS R10, [R8] ;
        /*00b0*/  LDS R11, [R9] ;
        /*00c0*/  EXIT ;
"""
    r = run_sass(sass, "--json", tmp_path=tmp_path)
    assert r.returncode == 0, r.stderr
    k = json.loads(r.stdout)["kernels"][0]
    assert k["unresolved_sites"] == 0
    assert k["conflict_sites"] == 0
    assert len(k["sites"]) == 4
    assert all(s["resolved"] and s["bank_conflict_free"] for s in k["sites"])


def test_sass_cfg_diamond_join_dead_branch_and_warpspec(tmp_path: Path):
    """CFG prevents post-EXIT poison, resolves warpspecialized BRA.U roles, and joins differing defs soundly."""
    sass = """
	code for sm_100a
		Function : cfg_warpspec_and_join
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  S2UR UR0, SR_WARPID ;
        /*0020*/  LEA R4, R0, RZ, 0x2 ;
        /*0030*/  UISETP.EQ.AND UP0, UPT, UR0, URZ, UPT ;
        /*0040*/  BRA.U !UP0, 0x80 ;
        /*0050*/  LDS R4, [R4] ;
        /*0060*/  MOV R4, R99 ;
        /*0070*/  EXIT ;
        /*0080*/  LDS R5, [R4] ;
        /*0090*/  @P6 BRA 0xc0 ;
        /*00a0*/  LEA R10, R0, RZ, 0x2 ;
        /*00b0*/  BRA 0xd0 ;
        /*00c0*/  LEA R10, R0, RZ, 0x3 ;
        /*00d0*/  LDS R11, [R10] ;
        /*00e0*/  EXIT ;
"""
    r = run_sass(sass, "--json", tmp_path=tmp_path)
    assert r.returncode == 0, r.stderr
    k = json.loads(r.stdout)["kernels"][0]
    # Site 0 (0x50 producer) and Site 1 (0x80 consumer, NOT poisoned by 0x60/0x70 EXIT) both resolve BCF!
    # Site 2 (0xd0 join of differing R10 defs under unknown P6) soundly stays unresolved.
    assert len(k["sites"]) == 3
    assert k["sites"][0]["pc"] == 0x50 and k["sites"][0]["resolved"] and k["sites"][0]["bank_conflict_free"]
    assert k["sites"][1]["pc"] == 0x80 and k["sites"][1]["resolved"] and k["sites"][1]["bank_conflict_free"]
    assert k["sites"][2]["pc"] == 0xd0 and not k["sites"][2]["resolved"]


def test_sass_lineinfo_json_sarif_and_text(tmp_path: Path):
    """`-lineinfo` `//## File "...", line N` maps SASS sites to source files in JSON, SARIF, and text."""
    sass = """
	code for sm_90a
		Function : lineinfo_conflict_kernel
	//## File "/workspace/kernels/my_gemm.cu", line 142
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  IMAD.SHL.U32 R1, R0, 0x80, RZ ;
	//## File "/workspace/kernels/tile.cuh", line 88, inlined at "/workspace/kernels/my_gemm.cu", line 145
        /*0020*/  LDS R4, [R1] ;
        /*0030*/  EXIT ;
"""
    rj = run_sass(sass, "--json", tmp_path=tmp_path)
    assert rj.returncode == 0, rj.stderr
    s0 = json.loads(rj.stdout)["kernels"][0]["sites"][0]
    assert s0["source_file"] == "/workspace/kernels/tile.cuh"
    assert s0["source_line"] == 88

    rs = run_sass(sass, "--format", "sarif", tmp_path=tmp_path)
    assert rs.returncode == 0, rs.stderr
    sarif = json.loads(rs.stdout)
    loc = sarif["runs"][0]["results"][0]["locations"][0]["physicalLocation"]
    assert loc["artifactLocation"]["uri"] == "/workspace/kernels/tile.cuh"
    assert loc["region"]["startLine"] == 88

    rt = run_sass(sass, tmp_path=tmp_path)
    assert rt.returncode == 0, rt.stderr
    assert "@ /workspace/kernels/tile.cuh:88" in rt.stdout


def test_sass_lop3_pred_dst_and_isetp_combiner(tmp_path: Path):
    """7-operand `LOP3.LUT P2, RZ, ...` writes predicate `P2` for subsequent `@!P2 LDS` masking."""
    sass = """
	code for sm_100a
		Function : lop3_pred_dst_kernel
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  LOP3.LUT P2, RZ, R0, 0x10, RZ, 0xc0, !PT ;
        /*0020*/  @!P2 LEA R4, R0, RZ, 0x2 ;
        /*0030*/  @!P2 LDS R5, [R4] ;
        /*0040*/  EXIT ;
"""
    r = run_sass(sass, "--json", tmp_path=tmp_path)
    assert r.returncode == 0, r.stderr
    k = json.loads(r.stdout)["kernels"][0]
    assert k["unresolved_sites"] == 0
    assert k["conflict_sites"] == 0
    assert k["sites"][0]["active_lanes"] == 16
    assert k["sites"][0]["bank_conflict_free"] is True


def test_sass_brx_switch_jump_table_and_sibling_scoping(tmp_path: Path):
    """Sibling `BRX` switches resolve orphaned post-`EXIT` case blocks without cross-switch poisoning."""
    sass = """
	code for sm_100a
		Function : brx_sibling_switches
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  LEA R15, R0, RZ, 0x2 ;
        /*0020*/  @P5 BRA 0x80 ;
        /*0030*/  LDC R6, c[0x2][R0+0x18] ;
        /*0040*/  BRX R6 -0x50 ;
        /*0050*/  LDS R10, [R15] ;
        /*0060*/  EXIT ;
        /*0070*/  LDS R11, [R15+0x80] ;
        /*0078*/  EXIT ;
        /*0080*/  LEA R6, R0, RZ, 0x2 ;
        /*0090*/  LDC R8, c[0x2][R0+0x28] ;
        /*00a0*/  BRX R8 -0xb0 ;
        /*00b0*/  LDS R12, [R6] ;
        /*00c0*/  EXIT ;
"""
    r = run_sass(sass, "--json", tmp_path=tmp_path)
    assert r.returncode == 0, r.stderr
    k = json.loads(r.stdout)["kernels"][0]
    assert k["unresolved_sites"] == 0
    assert k["conflict_sites"] == 0
    assert len(k["sites"]) == 3
    assert all(s["resolved"] and s["bank_conflict_free"] for s in k["sites"])


def test_sass_plop3_and_viaddmnmx_popc_flo_redux(tmp_path: Path):
    """`PLOP3.LUT`, `VIADDMNMX.U32`, `POPC`, `FLO.U32`, and `REDUX.MAX.U32` evaluate concretely."""
    sass = """
	code for sm_100a
		Function : plop3_and_int_ops
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  S2UR UR0, SR_WARPID ;
        /*0020*/  UISETP.EQ.AND UP3, UPT, UR0, URZ, UPT ;
        /*0030*/  PLOP3.LUT P0, PT, PT, PT, UP3, 0x80, 0x8 ;
        /*0040*/  VIADDMNMX.U32 R2, R0, 0x0, 0x1f, !PT ;
        /*0050*/  POPC R3, R2 ;
        /*0060*/  FLO.U32 R4, 0x10 ;
        /*0070*/  REDUX.MAX.U32 UR4, R2 ;
        /*0080*/  IADD3 R5, R2, R4, UR4 ;
        /*0090*/  LEA R6, R5, RZ, 0x2 ;
        /*00a0*/  @P0 LDS R8, [R6] ;
        /*00b0*/  EXIT ;
"""
    r = run_sass(sass, "--json", tmp_path=tmp_path)
    assert r.returncode == 0, r.stderr
    k = json.loads(r.stdout)["kernels"][0]
    assert k["unresolved_sites"] == 0
    assert k["conflict_sites"] == 0
    assert k["sites"][0]["active_lanes"] == 32
    assert k["sites"][0]["bank_conflict_free"] is True


def test_sass_stl_ldl_stack_slot_forwarding(tmp_path: Path):
    """Spilled SMEM address register forwarded across `STL [R1+off]` / `LDL [R1+off]`."""
    sass = """
	code for sm_90a
		Function : stl_ldl_address_spill
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  LEA R4, R0, RZ, 0x2 ;
        /*0020*/  STL [R1+0x10], R4 ;
        /*0030*/  MOV R4, R99 ;
        /*0040*/  LDL R7, [R1+0x10] ;
        /*0050*/  LDS R8, [R7] ;
        /*0060*/  EXIT ;
"""
    r = run_sass(sass, "--json", tmp_path=tmp_path)
    assert r.returncode == 0, r.stderr
    k = json.loads(r.stdout)["kernels"][0]
    assert k["unresolved_sites"] == 0
    assert k["conflict_sites"] == 0
    assert k["stats"]["stl_spills"] == 1
    assert k["stats"]["ldl_spills"] == 1
    assert k["sites"][0]["resolved"] and k["sites"][0]["bank_conflict_free"]


def test_python_cli_sass_mode_cu_ptx_binary_and_wrap_nvcc(tmp_path: Path):
    """`tilecert audit --sass` works seamlessly on `.cu`, `.ptx`, `.so` (forcing SASS over PTX), and `wrap-nvcc --sass`."""
    import os
    import stat

    sample_sass = """
	code for sm_90a
		Function : cli_sass_mode_kernel
	//## File "/workspace/src/my_kernel.cu", line 77
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  LEA R1, R0, RZ, 0x2 ;
        /*0020*/  LDS R4, [R1] ;
        /*0030*/  EXIT ;
"""
    # Tiny stub binaries simulating nvcc, ptxas, nvdisasm -g, and cuobjdump
    def make_exec(name: str, body: str) -> str:
        p = tmp_path / name
        p.write_text("#!/usr/bin/env bash\nset -e\n" + body + "\n")
        p.chmod(p.stat().st_mode | stat.S_IXUSR)
        return str(p)

    fake_nvcc = make_exec(
        "fake_nvcc",
        'out=""\nwhile [ $# -gt 0 ]; do\n  if [ "$1" = "-o" ]; then out="$2"; shift 2; continue; fi\n  shift\ndone\n[ -n "$out" ] && printf "FAKE_CUBIN" > "$out"\n',
    )
    fake_ptxas = make_exec(
        "fake_ptxas",
        'out=""\nwhile [ $# -gt 0 ]; do\n  if [ "$1" = "-o" ]; then out="$2"; shift 2; continue; fi\n  shift\ndone\n[ -n "$out" ] && printf "FAKE_CUBIN" > "$out"\n',
    )
    fake_nvdisasm = make_exec("fake_nvdisasm", f"cat <<'EOF'\n{sample_sass}\nEOF")
    fake_cuobjdump = make_exec(
        "fake_cuobjdump",
        f'if [ "$1" = "--dump-sass" ]; then cat <<\'EOF\'\n{sample_sass}\nEOF\nelse echo ".version 8.0"; fi',
    )

    env = os.environ.copy()
    env.update({
        "TILECERT_REAL_NVCC": fake_nvcc,
        "TILECERT_PTXAS": fake_ptxas,
        "TILECERT_NVDISASM": fake_nvdisasm,
        "TILECERT_CUOBJDUMP": fake_cuobjdump,
    })

    cu_f = tmp_path / "k.cu"
    cu_f.write_text("__global__ void cli_sass_mode_kernel() {}\n")
    ptx_f = tmp_path / "k.ptx"
    ptx_f.write_text(".version 8.4\n.target sm_90a\n.address_size 64\n")
    so_f = tmp_path / "libdual.so"
    so_f.write_bytes(b"FAKE_ELF")

    # 1. `.cu` with `--sass` preserves `-lineinfo` via nvdisasm -g
    j_cu = tmp_path / "cu.json"
    r1 = subprocess.run([*TILECERT_CLI, "audit", "--sass", str(cu_f), "--json", str(j_cu)], env=env, capture_output=True, text=True)
    assert r1.returncode == 0, r1.stdout + r1.stderr
    k1 = json.loads(j_cu.read_text())["files"][0]["kernels"][0]
    assert k1["name"] == "cli_sass_mode_kernel"
    assert k1["sites"][0]["source_file"] == "/workspace/src/my_kernel.cu"
    assert k1["sites"][0]["source_line"] == 77

    # 2. `.ptx` with `--sass` assembles via ptxas and audits SASS
    j_ptx = tmp_path / "ptx.json"
    r2 = subprocess.run([*TILECERT_CLI, "audit", "--sass", str(ptx_f), "--json", str(j_ptx)], env=env, capture_output=True, text=True)
    assert r2.returncode == 0, r2.stdout + r2.stderr
    assert json.loads(j_ptx.read_text())["files"][0]["kernels"][0]["name"] == "cli_sass_mode_kernel"

    # 3. `.so` with `--sass` forces SASS even if PTX exists
    j_so = tmp_path / "so.json"
    r3 = subprocess.run([*TILECERT_CLI, "audit", "--sass", str(so_f), "--json", str(j_so)], env=env, capture_output=True, text=True)
    assert r3.returncode == 0, r3.stdout + r3.stderr
    assert json.loads(j_so.read_text())["files"][0]["kernels"][0]["name"] == "cli_sass_mode_kernel"

    # 4. `wrap nvcc --sass` writes SASS audit report
    rep_dir = tmp_path / "wrap_reps"
    obj_out = tmp_path / "k.o"
    r4 = subprocess.run(
        [*TILECERT_CLI, "wrap", "nvcc", "--sass", "--report-dir", str(rep_dir), "--", "-c", str(cu_f), "-o", str(obj_out)],
        env=env, capture_output=True, text=True,
    )
    assert r4.returncode == 0, r4.stdout + r4.stderr
    reps = list(rep_dir.glob("*.json"))
    assert len(reps) == 1
    assert json.loads(reps[0].read_text())["kernels"][0]["name"] == "cli_sass_mode_kernel"


def test_sass_loop_multi_iter_catches_k1_misalignment_and_respects_trip_bound(tmp_path: Path):
    """Multi-iteration loop IV pass catches `k=1` misalignment (`LDS.64` +4B step) while respecting `k<1` exit."""
    sass_bug = """
	code for sm_90a
		Function : loop_k1_misalign
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  MOV R4, RZ ;
        /*0020*/  MOV R5, RZ ;
        /*0030*/  LEA R7, R0, R4, 0x3 ;
        /*0040*/  LDS.64 R8, [R7] ;
        /*0050*/  IADD3 R4, R4, 0x4, RZ ;
        /*0060*/  IADD3 R5, R5, 0x1, RZ ;
        /*0070*/  ISETP.LT.U32.AND P0, PT, R5, 0x4, PT ;
        /*0080*/  @P0 BRA 0x30 ;
        /*0090*/  EXIT ;
"""
    r = run_sass(sass_bug, "--json", tmp_path=tmp_path)
    assert r.returncode == 1, r.stderr
    k = json.loads(r.stdout)["kernels"][0]
    assert k["error_sites"] == 1
    assert k["sites"][0]["misaligned"] is True

    # Trip count = 1 (`R5 < 1` is false after k=0 -> R5=1): must NOT run k=1!
    sass_one = sass_bug.replace("0x4, PT", "0x1, PT")
    r2 = run_sass(sass_one, "--json", tmp_path=tmp_path)
    assert r2.returncode == 0, r2.stderr
    k2 = json.loads(r2.stdout)["kernels"][0]
    assert k2["error_sites"] == 0
    assert k2["sites"][0]["misaligned"] is False


def test_sass_nonzero_tidy_and_warpid_feasible_probing(tmp_path: Path):
    """Non-zero `SR_TID.Y=1` and `SR_WARPID=1` probes catch row/warp-stride traps without false-firing on warp-0-only blocks."""
    sass = """
	code for sm_100a
		Function : tidy_and_warpid_probe
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  S2R R1, SR_TID.Y ;
        /*0020*/  S2UR UR0, SR_WARPID ;
        /*0030*/  IMAD R2, R1, 0x4, RZ ;
        /*0040*/  LEA R3, R0, R2, 0x3 ;
        /*0050*/  LDS.64 R4, [R3] ;
        /*0060*/  UISETP.EQ.AND UP0, UPT, UR0, URZ, UPT ;
        /*0070*/  BRA.U !UP0, 0xb0 ;
        /*0080*/  IMAD R6, UR0, 0x4, RZ ;
        /*0090*/  LEA R7, R0, R6, 0x3 ;
        /*00a0*/  LDS.64 R8, [R7] ;
        /*00a8*/  EXIT ;
        /*00b0*/  IMAD R9, UR0, 0x80, RZ ;
        /*00c0*/  IMAD R10, R0, 0x80, R9 ;
        /*00d0*/  LDS R11, [R10] ;
        /*00e0*/  EXIT ;
"""
    r = run_sass(sass, "--json", tmp_path=tmp_path)
    assert r.returncode == 1, r.stderr
    k = json.loads(r.stdout)["kernels"][0]
    assert len(k["sites"]) == 3
    # Site 0 (0x50): aligned for tid.y=0, MISALIGNED for tid.y=1 -> caught!
    assert k["sites"][0]["pc"] == 0x50 and k["sites"][0]["misaligned"] is True
    # Site 1 (0xa0): inside `warpid == 0`-only block -> NOT falsely flagged by warpid=1 probe!
    assert k["sites"][1]["pc"] == 0xa0 and k["sites"][1]["misaligned"] is False and k["sites"][1]["bank_conflict_free"] is True
    # Site 2 (0xd0): inside `warpid >= 1` consumer block -> 32-way bank conflict caught!
    assert k["sites"][2]["pc"] == 0xd0 and k["sites"][2]["max_way"] == 32


def test_sass_no_false_race_or_atomic_contention_on_elected_and_unknown_guard(tmp_path: Path):
    """Post-branch warp-uniform `.vec` `STS`, unknown-guard `@!P3 LDGSTS`, and elected `ATOMS [UR4]` do not false-fire,
    while unbranched unguarded overlapping `STS` is still caught as a write race."""
    sass_clean = """
	code for sm_100a
		Function : elected_and_guarded_stores
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  SHF.R.U32.HI R1, RZ, 0x5, R0 ;
        /*0020*/  UMOV UR4, 0x400 ;
        /*0030*/  @!P3 LDGSTS.E.LTC128B [UR4], desc[UR8][R2.64] ;
        /*0040*/  @!P4 BRA 0x80 ;
        /*0050*/  LEA R5, R1, UR4, 0x2 ;
        /*0060*/  STS [R5], R4 ;
        /*0070*/  ATOMS.OR RZ, [UR4], R6 ;
        /*0080*/  EXIT ;
"""
    r = run_sass(sass_clean, "--json", tmp_path=tmp_path)
    assert r.returncode == 0, r.stderr
    k = json.loads(r.stdout)["kernels"][0]
    assert k["error_sites"] == 0
    assert k["conflict_sites"] == 0
    assert all(not s["write_race"] and s["bank_conflict_free"] for s in k["sites"])

    sass_real_race = """
	code for sm_90a
		Function : unguarded_write_race
        /*0000*/  UMOV UR4, 0x400 ;
        /*0010*/  STS [UR4], R4 ;
        /*0020*/  EXIT ;
"""
    r2 = run_sass(sass_real_race, "--json", tmp_path=tmp_path)
    assert r2.returncode == 1, r2.stderr
    k2 = json.loads(r2.stdout)["kernels"][0]
    assert k2["error_sites"] == 1
    assert k2["sites"][0]["write_race"] is True


def test_sass_vs_ptx_differential_agreement(tmp_path: Path):
    """Differential cross-check: `audit-ptx` and `audit-sass` agree exactly across 5 layout classes."""
    cases = [
        (
            "contig_b32",
            """
.version 8.4
.target sm_90a
.address_size 64
.visible .entry k_contig(.param .u64 out) {
  .shared .align 16 .b8 smem[4096];
  .reg .u32 %r<5>; .reg .u64 %rd<2>;
  mov.u32 %r0, %tid.x;
  shl.b32 %r1, %r0, 2;
  mov.u32 %r2, smem;
  add.s32 %r3, %r2, %r1;
  ld.shared.u32 %r4, [%r3];
  ld.param.u64 %rd0, [out];
  st.global.u32 [%rd0], %r4;
  ret;
}
""",
            """
code for sm_90a
Function : k_contig
  /*0000*/ S2R R0, SR_TID.X ;
  /*0010*/ LEA R1, R0, RZ, 0x2 ;
  /*0020*/ LDS R4, [R1] ;
  /*0030*/ EXIT ;
""",
            (True, 1, 0),
        ),
        (
            "conflict_32way_b32",
            """
.version 8.4
.target sm_90a
.address_size 64
.visible .entry k_conf32(.param .u64 out) {
  .shared .align 16 .b8 smem[8192];
  .reg .u32 %r<5>; .reg .u64 %rd<2>;
  mov.u32 %r0, %tid.x;
  shl.b32 %r1, %r0, 7;
  mov.u32 %r2, smem;
  add.s32 %r3, %r2, %r1;
  ld.shared.u32 %r4, [%r3];
  ld.param.u64 %rd0, [out];
  st.global.u32 [%rd0], %r4;
  ret;
}
""",
            """
code for sm_90a
Function : k_conf32
  /*0000*/ S2R R0, SR_TID.X ;
  /*0010*/ IMAD.SHL.U32 R1, R0, 0x80, RZ ;
  /*0020*/ LDS R4, [R1] ;
  /*0030*/ EXIT ;
""",
            (False, 32, 31),
        ),
        (
            "swizzled_b32",
            """
.version 8.4
.target sm_90a
.address_size 64
.visible .entry k_swiz(.param .u64 out) {
  .shared .align 16 .b8 smem[8192];
  .reg .u32 %r<8>; .reg .u64 %rd<2>;
  mov.u32 %r0, %tid.x;
  shl.b32 %r1, %r0, 7;
  shl.b32 %r2, %r0, 2;
  and.b32 %r3, %r2, 124;
  xor.b32 %r4, %r1, %r3;
  mov.u32 %r5, smem;
  add.s32 %r6, %r5, %r4;
  ld.shared.u32 %r7, [%r6];
  ld.param.u64 %rd0, [out];
  st.global.u32 [%rd0], %r7;
  ret;
}
""",
            """
code for sm_90a
Function : k_swiz
  /*0000*/ S2R R0, SR_TID.X ;
  /*0010*/ IMAD.SHL.U32 R1, R0, 0x80, RZ ;
  /*0020*/ IMAD.SHL.U32 R2, R0, 0x4, RZ ;
  /*0030*/ LOP3.LUT R2, R2, 0x7c, RZ, 0xc0, !PT ;
  /*0040*/ LOP3.LUT R3, R1, R2, RZ, 0x3c, !PT ;
  /*0050*/ LDS R4, [R3] ;
  /*0060*/ EXIT ;
""",
            (True, 1, 0),
        ),
        (
            "conflict_2way_b128",
            """
.version 8.4
.target sm_90a
.address_size 64
.visible .entry k_b128(.param .u64 out) {
  .shared .align 16 .b8 smem[4096];
  .reg .u32 %r<8>; .reg .u64 %rd<2>;
  mov.u32 %r0, %tid.x;
  shl.b32 %r1, %r0, 5;
  mov.u32 %r2, smem;
  add.s32 %r3, %r2, %r1;
  ld.shared.v4.u32 {%r4, %r5, %r6, %r7}, [%r3];
  ld.param.u64 %rd0, [out];
  st.global.u32 [%rd0], %r4;
  ret;
}
""",
            """
code for sm_90a
Function : k_b128
  /*0000*/ S2R R0, SR_TID.X ;
  /*0010*/ LEA R1, R0, RZ, 0x5 ;
  /*0020*/ LDS.128 R4, [R1] ;
  /*0030*/ EXIT ;
""",
            (False, 2, 4),
        ),
    ]

    for tag, ptx_txt, sass_txt, expected in cases:
        ptx_p = tmp_path / f"{tag}.ptx"
        sass_p = tmp_path / f"{tag}.sass"
        ptx_p.write_text(ptx_txt)
        sass_p.write_text(sass_txt)
        rp = subprocess.run([str(BIN), "audit-ptx", str(ptx_p), "--arch", "sm_90a", "--json"], capture_output=True, text=True)
        rs = subprocess.run([str(BIN), "audit-sass", str(sass_p), "--json"], capture_output=True, text=True)
        assert rp.returncode == 0, rp.stderr
        assert rs.returncode == 0, rs.stderr
        sp = json.loads(rp.stdout)["kernels"][0]["smem_site_reports"][0]
        ss = json.loads(rs.stdout)["kernels"][0]["sites"][0]
        got_p = (sp["max_way"] == 1 and sp["excess_wavefronts"] == 0, sp["max_way"], sp["excess_wavefronts"])
        got_s = (ss["bank_conflict_free"], ss["max_way"], ss["excess_wavefronts"])
        assert got_p == expected, f"{tag} PTX mismatch: {got_p} != {expected}"
        assert got_s == expected, f"{tag} SASS mismatch: {got_s} != {expected}"
        assert got_p == got_s

    # 5. Parametric runtime stride: both PTX (`ld.param`) and SASS (`c[0x0][0x168]`) agree on CONDITIONAL_BCF + worst_way=32
    ptx_param = tmp_path / "param.ptx"
    ptx_param.write_text("""
.version 8.4
.target sm_90a
.address_size 64
.visible .entry k_param(.param .u32 stride, .param .u64 out) {
  .shared .align 16 .b8 smem[16384];
  .reg .u32 %r<7>; .reg .u64 %rd<2>;
  mov.u32 %r0, %tid.x;
  ld.param.u32 %r1, [stride];
  mul.lo.u32 %r2, %r0, %r1;
  shl.b32 %r3, %r2, 2;
  mov.u32 %r4, smem;
  add.s32 %r5, %r4, %r3;
  ld.shared.u32 %r6, [%r5];
  ld.param.u64 %rd0, [out];
  st.global.u32 [%rd0], %r6;
  ret;
}
""")
    sass_param = tmp_path / "param.sass"
    sass_param.write_text("""
code for sm_90a
Function : k_param
  /*0000*/ S2R R0, SR_TID.X ;
  /*0010*/ LDC R1, c[0x0][0x168] ;
  /*0020*/ IMAD R2, R0, R1, RZ ;
  /*0030*/ LEA R2, R2, RZ, 0x2 ;
  /*0040*/ LDS R5, [R2] ;
  /*0050*/ EXIT ;
""")
    rp = subprocess.run([str(BIN), "audit-ptx", str(ptx_param), "--arch", "sm_90a", "--json"], capture_output=True, text=True)
    rs = subprocess.run([str(BIN), "audit-sass", str(sass_param), "--json"], capture_output=True, text=True)
    assert rp.returncode == 0 and rs.returncode == 0
    pp = json.loads(rp.stdout)["kernels"][0]["parametric_sites"][0]
    ps = json.loads(rs.stdout)["kernels"][0]["parametric_sites"][0]
    assert pp["verdict"] == ps["verdict"] == "CONDITIONAL_BCF"
    assert pp["worst_way"] == ps["worst_way"] == 32


def test_sass_cert_skips_elected_atomic_and_strict_fails_conditional_param(tmp_path: Path, verify_lean_cert):
    """`--emit-cert` skips heuristically-suppressed elected `ATOMS` so Lean typechecks,
    and `--strict` fails closed on `CONDITIONAL_BCF` parametric `c[0x0]` strides."""
    sass_atom = """
	code for sm_100a
		Function : elected_atomic_plus_clean_lds
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  UMOV UR4, 0x400 ;
        /*0020*/  @!P4 BRA 0x50 ;
        /*0030*/  ATOMS.OR RZ, [UR4], R6 ;
        /*0040*/  LEA R1, R0, UR4, 0x2 ;
        /*0050*/  LDS R4, [R1] ;
        /*0060*/  EXIT ;
"""
    cert_path = tmp_path / "ElectedCert.lean"
    r = run_sass(sass_atom, "--emit-cert", str(cert_path), tmp_path=tmp_path)
    assert r.returncode == 0, r.stderr
    verify_lean_cert(cert_path, require_theorems=False)

    sass_param = """
	code for sm_90a
		Function : strict_param_kernel
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  LDC R9, c[0x0][0x168] ;
        /*0020*/  IMAD R4, R0, R9, RZ ;
        /*0030*/  LEA R4, R4, RZ, 0x2 ;
        /*0040*/  LDS R5, [R4] ;
        /*0050*/  EXIT ;
"""
    rs = run_sass(sass_param, "--strict", "--json", tmp_path=tmp_path)
    assert rs.returncode == 1


def test_sass_simt_early_exit_and_divergent_bra_reconvergence(tmp_path: Path):
    """`@P0 EXIT` narrows `activeWarpMask` to surviving lanes (CUB half-warp sort pattern),
    and divergent `@P0 BRA` reconverges the full 32-lane mask at the CFG join block."""
    # Pattern from CUB DeviceSegmentedSortFallbackKernel: lanes 16..31 exit, lanes 0..15
    # store to `0x400 + (tid.x % 16) * 4` with zero write race and 16 active lanes.
    sass_exit = """
	code for sm_90a
		Function : cub_half_warp_early_exit
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  ISETP.GT.U32.AND P0, PT, R0, 0xf, PT ;
        /*0020*/  @P0 EXIT ;
        /*0030*/  IMAD.SHL.U32 R4, R0, 0x4, RZ ;
        /*0040*/  LOP3.LUT R4, R4, 0x3c, RZ, 0xc0, !PT ;
        /*0050*/  STS [R4+0x400], R22 ;
        /*0060*/  EXIT ;
"""
    r1 = run_sass(sass_exit, "--json", tmp_path=tmp_path)
    assert r1.returncode == 0, r1.stderr
    k1 = json.loads(r1.stdout)["kernels"][0]
    assert k1["error_sites"] == 0
    assert k1["conflict_sites"] == 0
    assert k1["sites"][0]["active_lanes"] == 16
    assert k1["sites"][0]["write_race"] is False

    # Divergent branch: lanes 0..15 take branch, lanes 16..31 fall through, then both
    # reconverge at 0x60 where all 32 lanes execute LDS [tid.x * 4].
    sass_bra = """
	code for sm_90a
		Function : divergent_bra_reconverge
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  LEA R1, R0, RZ, 0x2 ;
        /*0020*/  ISETP.LT.U32.AND P0, PT, R0, 0x10, PT ;
        /*0030*/  @P0 BRA 0x50 ;
        /*0040*/  BRA 0x60 ;
        /*0050*/  NOP ;
        /*0060*/  LDS R4, [R1] ;
        /*0070*/  EXIT ;
"""
    r2 = run_sass(sass_bra, "--json", tmp_path=tmp_path)
    assert r2.returncode == 0, r2.stderr
    k2 = json.loads(r2.stdout)["kernels"][0]
    assert k2["error_sites"] == 0
    assert k2["conflict_sites"] == 0
    assert k2["sites"][0]["active_lanes"] == 32


def test_sass_nvdisasm_section_split_and_symbolic_labels(tmp_path: Path):
    """`nvdisasm` `.headerflags EF_CUDA_SM*`, `.section .text.<name>`, and ``BRA `(.L_x_*)``
    symbolic labels split multi-kernel cubins cleanly and recover loop/CFG edges."""
    sass = """
	.headerflags	@"EF_CUDA_TEXMODE_UNIFIED EF_CUDA_64BIT_ADDRESS EF_CUDA_SM90"
	.section	.text.kernel_alpha,"ax",@progbits
	.sectioninfo	@"SHI_REGISTERS=24"
kernel_alpha:
.L_x_0:
	/*0000*/  S2R R0, SR_TID.X ;
	/*0010*/  MOV R4, RZ ;
.L_x_1:
	/*0020*/  LEA R7, R0, R4, 0x2 ;
	/*0030*/  LDS R8, [R7] ;
	/*0040*/  LDL R9, [R1+0x8] ;
	/*0050*/  IADD3 R4, R4, 0x80, RZ ;
	/*0060*/  @P0 BRA `(.L_x_1) ;
	/*0070*/  EXIT ;
	.section	.nv.info,"",@progbits
	.align	4
	.section	.text.kernel_beta,"ax",@progbits
kernel_beta:
	/*0000*/  S2R R0, SR_TID.X ;
	/*0010*/  IMAD.SHL.U32 R1, R0, 0x80, RZ ;
	/*0020*/  LDS R4, [R1] ;
	/*0030*/  EXIT ;
"""
    r = run_sass(sass, "--json", tmp_path=tmp_path)
    assert r.returncode == 0, r.stderr
    ks = json.loads(r.stdout)["kernels"]
    assert [k["name"] for k in ks] == ["kernel_alpha", "kernel_beta"]
    assert ks[0]["arch"] == "sm_90"
    assert ks[0]["sites"][0]["in_loop"] is True
    assert ks[0]["stats"]["hot_spills"] == 1
    assert ks[0]["conflict_sites"] == 0
    assert ks[1]["conflict_sites"] == 1
    assert ks[1]["sites"][0]["max_way"] == 32


def test_sass_blackwell_global_256bit_coalescing(tmp_path: Path):
    """Blackwell 256-bit global ops (`STG.E.NA.EFL2.256`, `LDG.E.256`) use 32 bytes/lane."""
    sass = """
	code for sm_100a
		Function : blackwell_256b_global
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  IMAD.SHL.U32 R2, R0, 0x20, RZ ;
        /*0020*/  STG.E.NA.EFL2.256 desc[UR6][R2.64], R4 ;
        /*0030*/  IADD3 R3, R2, 0x10, RZ ;
        /*0040*/  LDG.E.256 R8, desc[UR6][R3.64] ;
        /*0050*/  EXIT ;
"""
    r = run_sass(sass, "--check-global", "--json", tmp_path=tmp_path)
    assert r.returncode == 0, r.stderr
    gs = json.loads(r.stdout)["kernels"][0]["global_sites"]
    assert len(gs) == 2
    assert gs[0]["bytes_per_lane"] == 32
    assert gs[0]["distinct_sectors"] == 32
    assert gs[0]["optimal_sectors"] == 32
    assert gs[0]["coalesced"] is True
    assert gs[1]["bytes_per_lane"] == 32
    assert gs[1]["distinct_sectors"] == 33
    assert gs[1]["optimal_sectors"] == 32
    assert gs[1]["coalesced"] is False


def test_sass_tma_alignment_and_arch_conformance(tmp_path: Path):
    """TMA/bulk-copy (`UTMALDG`/`UTMASTG`/`UBLKCP`) enforces 16B SMEM alignment & SM90+ arch."""
    # Valid 16B-aligned UTMALDG, UTMASTG, UBLKCP.S.G, and UBLKCP.G.S (including dynamic ULOP3+UIADD3 known-bits)
    sass_ok = """
	code for sm_100a
		Function : tma_aligned_ok
        /*0000*/  UMOV UR4, 0x1000 ;
        /*0010*/  UTMALDG.2D [UR4], [UR10], desc[UR12] ;
        /*0020*/  ULOP3.LUT UR6, UR20, 0xfffffff0, URZ, 0xc0, !UPT ;
        /*0030*/  UIADD3 UR6, UPT, UPT, UR6, 0x400, URZ ;
        /*0040*/  UTMASTG.2D [UR6], [UR10] ;
        /*0050*/  UBLKCP.S.G [UR4], [UR14], UR16 ;
        /*0060*/  UBLKCP.G.S [UR14], [UR6], UR16 ;
        /*0070*/  EXIT ;
"""
    r_ok = run_sass(sass_ok, "--json", tmp_path=tmp_path)
    assert r_ok.returncode == 0, r_ok.stderr
    k_ok = json.loads(r_ok.stdout)["kernels"][0]
    assert k_ok["error_sites"] == 0
    assert k_ok["stats"]["tma"] == 4
    assert len(k_ok["tma_sites"]) == 4
    assert all(t["ok"] and t["aligned_16"] is True for t in k_ok["tma_sites"])
    assert [t["direction"] for t in k_ok["tma_sites"]] == ["load", "store", "load", "store"]

    # Misaligned concrete (+4B) and dynamic-known-bits (+8B) TMA ops fail closed
    sass_bad = """
	code for sm_90a
		Function : tma_misaligned_bad
        /*0000*/  UMOV UR4, 0x1004 ;
        /*0010*/  UTMALDG.2D [UR4], [UR10], desc[UR12] ;
        /*0020*/  ULOP3.LUT UR6, UR20, 0xfffffff0, URZ, 0xc0, !UPT ;
        /*0030*/  UIADD3 UR6, UPT, UPT, UR6, 0x408, URZ ;
        /*0040*/  UTMASTG.2D [UR6], [UR10] ;
        /*0050*/  EXIT ;
"""
    r_bad = run_sass(sass_bad, "--json", tmp_path=tmp_path)
    assert r_bad.returncode == 1
    k_bad = json.loads(r_bad.stdout)["kernels"][0]
    assert k_bad["error_sites"] == 2
    assert all((not t["ok"]) and t["aligned_16"] is False for t in k_bad["tma_sites"])

    # TMA on sm_89 (Ada) rejected
    sass_arch = """
	code for sm_89
		Function : tma_wrong_arch
        /*0000*/  UMOV UR4, 0x1000 ;
        /*0010*/  UTMALDG.2D [UR4], [UR10], desc[UR12] ;
        /*0020*/  EXIT ;
"""
    r_arch = run_sass(sass_arch, "--json", tmp_path=tmp_path)
    assert r_arch.returncode == 1
    assert "unsupported on" in json.loads(r_arch.stdout)["kernels"][0]["tma_sites"][0]["errors"][0]


def test_sass_hopper_wgmma_64bit_descriptor_and_cert(tmp_path: Path):
    """Hopper `HGMMA` `gdesc[URn]` is universally certified via `KnownBits32`+`checkWgmmaDescKbBool_sound`."""
    # Exact ThunderKittens SM90 SASS pattern (dynamic SMEM start_addr in UR10, masked with 0x3fff)
    sass_ok = """
	code for sm_90a
		Function : hopper_wgmma_ok
        /*0000*/  ULOP3.LUT UR12, UR10, 0x3fff, URZ, 0xc0, !UPT ;
        /*0010*/  ULOP3.LUT UR12, UR12, 0x10000, URZ, 0xfc, !UPT ;
        /*0020*/  UMOV UR13, 0xc0000010 ;
        /*0030*/  HGMMA.64x64x16.F32.BF16 R56, gdesc[UR12], RZ, !UPT, gsb0 ;
        /*0040*/  EXIT ;
"""
    cert_path = tmp_path / "WgmmaCert.lean"
    r_ok = run_sass(sass_ok, "--json", "--emit-cert", str(cert_path), tmp_path=tmp_path)
    assert r_ok.returncode == 0, r_ok.stderr
    k_ok = json.loads(r_ok.stdout)["kernels"][0]
    assert k_ok["error_sites"] == 0
    assert len(k_ok["descriptor_sites"]) == 1
    ds = k_ok["descriptor_sites"][0]
    assert ds["kind"] == "wgmma"
    assert ds["reg"] == "UR12"
    assert ds["status"] == "certified"
    assert ds["ok"] is True
    assert ds["swizzle_mode"] == "SWIZZLE_32B"
    assert ds["sbo_bytes"] == 256
    assert ds["lbo_bytes"] == 16
    assert "checkWgmmaDescKbBool_sound" in cert_path.read_text(encoding="utf-8")

    # Invalid Hopper descriptors: reserved bit set, SBO = 0, and wrong arch (sm_100a)
    sass_bad = """
	code for sm_90a
		Function : hopper_wgmma_bad
        /*0000*/  UMOV UR12, 0x00014000 ;
        /*0010*/  UMOV UR13, 0x40000010 ;
        /*0020*/  HGMMA.64x64x16.F32.BF16 R56, gdesc[UR12], RZ, !UPT, gsb0 ;
        /*0030*/  UMOV UR14, 0x00010000 ;
        /*0040*/  UMOV UR15, 0x40000000 ;
        /*0050*/  HGMMA.64x64x16.F32.BF16 R56, gdesc[UR14], RZ, !UPT, gsb0 ;
        /*0060*/  EXIT ;
"""
    r_bad = run_sass(sass_bad, "--json", tmp_path=tmp_path)
    assert r_bad.returncode == 1
    k_bad = json.loads(r_bad.stdout)["kernels"][0]
    assert k_bad["error_sites"] == 2
    assert "reserved bits" in k_bad["descriptor_sites"][0]["errors"][0]
    assert "SBO" in k_bad["descriptor_sites"][1]["errors"][0]


def test_sass_blackwell_umma_descriptors_and_tmem_bounds_and_hazards(tmp_path: Path):
    """Blackwell `UTC*MMA`/`UTCCP` descriptors & `LDTM`/`STTM` TMEM bounds + `STTM -> UTC*MMA` fence hazard."""
    # Valid CUTLASS SM100 pattern: UTCQMMA (SWIZZLE_128B, version=1, sbo=1024) + UTCCP + STTM + FENCE + LDTM
    sass_ok = """
	code for sm_100a
		Function : blackwell_umma_tmem_ok
        /*0000*/  ULOP3.LUT UR42, UR10, 0x3fff, URZ, 0xc0, !UPT ;
        /*0010*/  UMOV UR43, 0x40004040 ;
        /*0020*/  UMOV UR45, 0x80004020 ;
        /*0030*/  STTM.x64 tmem[0x100], R4 ;
        /*0040*/  FENCE.VIEW.ASYNC.T ;
        /*0050*/  UTCQMMA gdesc[UR42], gdesc[UR44], tmem[0x100], tmem[0x140], idesc[UR31], !UPT ;
        /*0060*/  UMOV UR9, 0x4008 ;
        /*0070*/  UTCCP.T.S.2CTA.4x32dp128bit tmem[0x180], gdesc[UR8] ;
        /*0080*/  LDTM.x64 R4, tmem[0x1c0] ;
        /*0090*/  EXIT ;
"""
    r_ok = run_sass(sass_ok, "--json", tmp_path=tmp_path)
    assert r_ok.returncode == 0, r_ok.stderr
    k_ok = json.loads(r_ok.stdout)["kernels"][0]
    assert k_ok["error_sites"] == 0
    descs = k_ok["descriptor_sites"]
    assert len(descs) == 3
    assert descs[0]["status"] == "certified" and descs[0]["swizzle_mode"] == "SWIZZLE_128B" and descs[0]["sbo_bytes"] == 1024
    assert descs[1]["status"] == "verified_hi32" and descs[1]["swizzle_mode"] == "SWIZZLE_64B" and descs[1]["sbo_bytes"] == 512
    assert descs[2]["status"] == "verified_hi32" and descs[2]["swizzle_mode"] == "INTERLEAVE" and descs[2]["sbo_bytes"] == 128
    tmems = k_ok["tmem_sites"]
    assert len(tmems) == 5
    assert all(tm["ok"] and tm["in_bounds"] is True and not tm["wait_hazard"] for tm in tmems)

    # Invalid Blackwell cases: version=0, illegal layout_type=3, TMEM col OOB (480+64>512),
    # TMEM row OOB (row=128), .PACK16B doubling OOB, and missing FENCE.VIEW.ASYNC.T between STTM and UTCHMMA
    sass_bad = """
	code for sm_100a
		Function : blackwell_umma_tmem_bad
        /*0000*/  UMOV UR43, 0x40000040 ;
        /*0010*/  UMOV UR45, 0x60004040 ;
        /*0020*/  STTM.x64 tmem[0x1e0], R4 ;
        /*0030*/  UTCHMMA.2CTA gdesc[UR42], gdesc[UR44], tmem[0x00800000], idesc[UR31], !UPT ;
        /*0040*/  LDTM.16dp128bit.x64.PACK16B R4, tmem[0x10] ;
        /*0050*/  EXIT ;
"""
    r_bad = run_sass(sass_bad, "--json", tmp_path=tmp_path)
    assert r_bad.returncode == 1
    k_bad = json.loads(r_bad.stdout)["kernels"][0]
    assert k_bad["error_sites"] >= 5
    d_errs = [e for d in k_bad["descriptor_sites"] for e in d["errors"]]
    t_errs = [e for tm in k_bad["tmem_sites"] for e in tm["errors"]]
    assert any("version=0 != 1" in e for e in d_errs)
    assert any("illegal layout_type=3" in e for e in d_errs)
    assert any("cols [480, 544) out of bounds" in e for e in t_errs)
    assert any("STTM followed by UTC*MMA" in e for e in t_errs)
    assert any("row=128 out of bounds" in e for e in t_errs)
    assert any("cols [16, 528) out of bounds" in e for e in t_errs)

    # GeForce Blackwell (sm_120) does NOT support tcgen05 / TMEM
    sass_sm120 = """
	code for sm_120
		Function : geforce_no_tmem
        /*0000*/  LDTM.x32 R4, tmem[0x0] ;
        /*0010*/  EXIT ;
"""
    r_120 = run_sass(sass_sm120, "--json", tmp_path=tmp_path)
    assert r_120.returncode == 1
    assert "unsupported on" in json.loads(r_120.stdout)["kernels"][0]["tmem_sites"][0]["errors"][0]


def test_sass_predicated_r2ur_invalidates_stale_ur_descriptor(tmp_path: Path):
    """3-operand `R2UR P1, UR9, R133` overwrites `UR9` instead of leaking stale constants into `gdesc[UR8]`."""
    sass = """
	code for sm_90a
		Function : r2ur_pred_dst_no_stale_desc
        /*0000*/  UMOV UR9, 0x14f00000 ;
        /*0010*/  R2UR P1, UR9, R133 ;
        /*0020*/  HGMMA.64x128x16.F32.BF16 R24, R120, gdesc[UR8].tnspB, R24 ;
        /*0030*/  EXIT ;
"""
    r = run_sass(sass, "--json", tmp_path=tmp_path)
    assert r.returncode == 0, r.stderr
    k = json.loads(r.stdout)["kernels"][0]
    assert k["error_sites"] == 0
    assert k["descriptor_sites"][0]["status"] == "unresolved"


def test_sass_idempotent_shfl_bfly_reduction_sts_vs_real_write_race(tmp_path: Path):
    """Post-`SHFL.BFLY` identical-value warp/sub-warp reduction `STS` is idempotent; partial/non-reduced collides."""
    sass = """
	code for sm_90a
		Function : triton_bfly_reduction_sts
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  LOP3.LUT R11, R0, 0x18, RZ, 0xc0, !PT ;
        /*0020*/  SHFL.BFLY PT, R7, R6, 0x4, 0x1f ;
        /*0030*/  FADD R7, R6, R7 ;
        /*0040*/  SHFL.BFLY PT, R4, R7, 0x2, 0x1f ;
        /*0050*/  FADD R10, R7, R4 ;
        /*0060*/  SHFL.BFLY PT, R13, R10, 0x1, 0x1f ;
        /*0070*/  FADD R13, R10, R13 ;
        /*0080*/  STS [R11], R13 ;
        /*0090*/  STS [R11], R10 ;
        /*00a0*/  STS [R11], R0 ;
        /*00b0*/  EXIT ;
"""
    r = run_sass(sass, "--json", tmp_path=tmp_path)
    assert r.returncode == 1
    k = json.loads(r.stdout)["kernels"][0]
    # pc=0x80: R13 reduced across XOR bits 4|2|1 = 0x7 matching 8-lane groups (R11 = tid & 0x18) -> idempotent!
    # pc=0x90: R10 only reduced across XOR bits 4|2 = 0x6 (missing bit 0!) -> REAL write race!
    # pc=0xa0: R0 = tid.x (not reduced at all) -> REAL write race!
    assert len(k["sites"]) == 3
    assert k["sites"][0]["pc"] == 0x80 and k["sites"][0]["write_race"] is False
    assert k["sites"][1]["pc"] == 0x90 and k["sites"][1]["write_race"] is True
    assert k["sites"][2]["pc"] == 0xa0 and k["sites"][2]["write_race"] is True
    assert k["error_sites"] == 2


def test_sass_emit_cert_full_parity_typechecks(tmp_path: Path, verify_lean_cert):
    """`--emit-cert` emits kernel-checkable Lean 4 certs for BCF, WRF, idempotent STS, descriptors (certified+hi32), TMA, and TMEM."""
    sass = """
	code for sm_100a
		Function : full_cert_parity_kernel
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  LEA R1, R0, RZ, 0x2 ;
        /*0020*/  LDS R2, [R1] ;
        /*0030*/  STS [R1], R2 ;
        /*0040*/  LOP3.LUT R11, R0, 0x18, RZ, 0xc0, !PT ;
        /*0050*/  SHFL.BFLY PT, R7, R6, 0x4, 0x1f ;
        /*0060*/  FADD R7, R6, R7 ;
        /*0070*/  SHFL.BFLY PT, R4, R7, 0x2, 0x1f ;
        /*0080*/  FADD R10, R7, R4 ;
        /*0090*/  SHFL.BFLY PT, R13, R10, 0x1, 0x1f ;
        /*00a0*/  FADD R13, R10, R13 ;
        /*00b0*/  STS [R11], R13 ;
        /*00c0*/  ULOP3.LUT UR6, UR20, 0xfffffff0, URZ, 0xc0, !UPT ;
        /*00d0*/  UIADD3 UR6, UPT, UPT, UR6, 0x400, URZ ;
        /*00e0*/  UTMALDG.2D [UR6], [UR10], desc[UR12] ;
        /*00f0*/  ULOP3.LUT UR42, UR10, 0x3fff, URZ, 0xc0, !UPT ;
        /*0100*/  UMOV UR43, 0x40004040 ;
        /*0110*/  UMOV UR45, 0x80004020 ;
        /*0120*/  STTM.x64 tmem[0x100], R4 ;
        /*0130*/  FENCE.VIEW.ASYNC.T ;
        /*0140*/  UTCQMMA gdesc[UR42], gdesc[UR44], tmem[0x100], tmem[0x140], idesc[UR31], !UPT ;
        /*0150*/  LDTM.x64 R4, tmem[0x1c0] ;
        /*0160*/  EXIT ;

	code for sm_90a
		Function : hopper_hi32_cert_kernel
        /*0000*/  UMOV UR13, 0xc0000010 ;
        /*0010*/  HGMMA.64x64x16.F32.BF16 R56, gdesc[UR12], RZ, !UPT, gsb0 ;
        /*0020*/  EXIT ;
"""
    cert_path = tmp_path / "FullSassParityCert.lean"
    r = run_sass(sass, "--json", "--emit-cert", str(cert_path), tmp_path=tmp_path)
    assert r.returncode == 0, r.stderr
    cert_text = cert_path.read_text(encoding="utf-8")
    code_lines = [ln for ln in cert_text.splitlines() if not ln.lstrip().startswith(("Zero ", "/--", "/-!", "-/", "Auto-", "Independently"))]
    code_body = "\n".join(code_lines)
    assert "sorry" not in code_body and "native_decide" not in code_body
    assert "import TileCert.Isa.Soundness" in cert_text
    assert "MaskedBankConflictFree" in cert_text
    assert "MaskedWarpByteWriteRaceFree" in cert_text
    assert "IdempotentWarpByteStoreSafe" in cert_text
    assert "checkIdempotentBroadcastStore_sound" in cert_text
    assert "checkWgmmaDescHiKbBool_sound" in cert_text
    assert "checkUmmaDescKbBool_sound" in cert_text
    assert "checkUmmaDescHiKbBool_sound" in cert_text
    assert "sass_tma_align16_sound" in cert_text
    assert "sass_tmem_bounds_sound" in cert_text
    # Independently typecheck the emitted Lean 4 certificate with Lean's kernel!
    verify_lean_cert(cert_path)


def test_sass_uiadd3_64_hopper_wgmma_desc_and_lds_broadcast_sts128(tmp_path: Path):
    """Inductor `UIADD3.64` Hopper `HGMMA` descriptor pair & `LDS`-broadcast `STS.128` produce zero false positives."""
    sass = """
	code for sm_90a
		Function : inductor_triton_mm_and_red
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  SHF.R.U32.HI UR24, URZ, 0x4, UR20 ;
        /*0020*/  UMOV UR25, URZ ;
        /*0030*/  UMOV UR8, 0x4000006 ;
        /*0040*/  UMOV UR9, 0x40000040 ;
        /*0050*/  UIADD3.64 UR4, UR24, UR8, URZ ;
        /*0060*/  HGMMA.64x128x16.F32.BF16 R88, gdesc[UR4].tnspB, R88 ;
        /*0070*/  LOP3.LUT R2, R0, 0x18, RZ, 0xc0, !PT ;
        /*0080*/  LDS R4, [R2] ;
        /*0090*/  LDS R5, [R2+0x10] ;
        /*00a0*/  LDS R6, [R2+0x20] ;
        /*00b0*/  LDS R7, [R2+0x30] ;
        /*00c0*/  IMAD.SHL.U32 R15, R2, 0x4, RZ ;
        /*00d0*/  STS.128 [R15], R4 ;
        /*00e0*/  EXIT ;
"""
    r = run_sass(sass, "--json", tmp_path=tmp_path)
    assert r.returncode == 0, r.stderr
    k = json.loads(r.stdout)["kernels"][0]
    assert k["error_sites"] == 0, k
    ds = k["descriptor_sites"][0]
    assert ds["ok"] is True
    assert ds["status"] == "verified_hi32"
    assert ds["swizzle_mode"] == "SWIZZLE_128B"
    assert ds["sbo_bytes"] == 1024
    sts_site = [s for s in k["sites"] if s["opcode"] == "STS.128"][0]
    assert sts_site["write_race"] is False


def test_sass_sm100_elect_voteu_utcqmma_tmem(tmp_path: Path):
    """Blackwell `ELECT` + `VOTEU.ANY` + `@UP2 UMOV` must not leave stale TMEM descriptor in `UTCQMMA.2CTA`."""
    sass = """
	code for sm_100f
		Function : blackwell_elect_utcqmma_tmem
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  ISETP.LT.U32.AND P0, PT, R0, RZ, PT ;
        /*0020*/  UMOV UR20, 0x13400 ;
        /*0030*/  UMOV UR32, 0x4000040 ;
        /*0040*/  ELECT P0, URZ, PT ;
        /*0050*/  VOTEU.ANY UP2, P0 ;
        /*0060*/  VOTEU.ANY UP3, P0 ;
        /*0070*/  @UP2 UMOV UR20, 0x0 ;
        /*0080*/  @UP2 UMOV UR32, 0x0 ;
        /*0090*/  @UP2 UMOV UR21, 0x30c00290 ;
        /*00a0*/  @UP2 UMOV UR9, 0x40004040 ;
        /*00b0*/  @UP2 UMOV UR19, 0x40004040 ;
        /*00c0*/  @UP3 UTCQMMA.2CTA gdesc[UR8], gdesc[UR18], tmem[UR40], tmem[UR20], idesc[UR21], tmem[UR12], UPT ;
        /*00d0*/  @UP3 UTCQMMA.2CTA gdesc[UR8], gdesc[UR18], tmem[UR38], tmem[UR32], idesc[UR21], tmem[UR12], UPT ;
        /*00e0*/  EXIT ;
"""
    r = run_sass(sass, "--arch", "sm_100", "--json", tmp_path=tmp_path)
    assert r.returncode == 0, r.stderr
    k = json.loads(r.stdout)["kernels"][0]
    assert k["error_sites"] == 0, k["errors"]
    checked = [t for t in k["tmem_sites"] if t["in_bounds"] is not None]
    assert len(checked) == 2
    assert all(t["row"] == 0 and t["col"] == 0 and t["in_bounds"] is True and t["ok"] is True for t in checked)


def test_sass_sm100_call_rel_and_rebased_stack_local_forwarding(tmp_path: Path):
    """Blackwell `CALL.REL.NOINC` + `LDC R1, c[0x0][0x37c]` / `local_window_base` rebasing resolves SMEM sites."""
    sass = """
	code for sm_100f
		Function : blackwell_call_rel_rebased_stack
        /*0000*/  LDC R1, c[0x0][0x37c] ;
        /*0010*/  VIADD R1, R1, 0xfffffdd8 ;
        /*0020*/  R2UR UR8, R1 ;
        /*0030*/  S2R R2, SR_TID.X ;
        /*0040*/  S2R R3, SR_CgaCtaId ;
        /*0050*/  LDCU UR15, c[0x0][0x2f8] ;
        /*0060*/  UIADD3 UR15, UP0, UPT, UR8, UR15, URZ ;
        /*0070*/  IMAD.U32 R68, RZ, RZ, UR15 ;
        /*0080*/  VIADD R68, R68, 0xd0 ;
        /*0090*/  MOV R0, 0x400 ;
        /*00a0*/  LEA R0, R3, R0, 0x18 ;
        /*00b0*/  STL.64 [R1+0x110], R2 ;
        /*00c0*/  MOV R84, R0 ;
        /*00d0*/  CALL.REL.NOINC 0x200 ;
        /*00e0*/  EXIT ;
        /*0200*/  LDCU UR13, c[0x0][0x2f8] ;
        /*0210*/  VIADD R75, R68, -UR13 ;
        /*0220*/  MOV R76, R84 ;
        /*0230*/  LDL R5, [R75+0x40] ;
        /*0240*/  IMAD R13, R5, 0x4, R76 ;
        /*0250*/  STS [R13+0x12000], R8 ;
        /*0260*/  RET.ABS.NODEC R74 0x0 ;
"""
    r = run_sass(sass, "--arch", "sm_100", "--json", tmp_path=tmp_path)
    assert r.returncode == 0, r.stderr
    k = json.loads(r.stdout)["kernels"][0]
    assert k["smem_sites_total"] == 1
    assert k["resolved_sites"] == 1
    assert k["unresolved_sites"] == 0
    assert k["conflict_sites"] == 0
    assert k["error_sites"] == 0


def test_sass_three_valued_isetp_or_prunes_write_race_marlin_and_splitkv(tmp_path: Path):
    """3-valued `KnownBits32` predicates soundly prune Marlin & PyTorch splitkv `ISETP.*.OR` false write races while preserving real races."""
    sass = """
	code for sm_90a
		Function : marlin_isetp_or_stride4
        /*0000*/  S2R R29, SR_TID.X ;
        /*0010*/  LOP3.LUT P0, RZ, R29, 0x3, RZ, 0xc0, !PT ;
        /*0020*/  ISETP.GE.U32.OR P0, PT, R29, R84, P0 ;
        /*0030*/  @P0 BRA 0x80 ;
        /*0040*/  SHF.R.U32.HI R11, RZ, 0x2, R29 ;
        /*0050*/  UMOV UR10, 0x400 ;
        /*0060*/  LEA R11, R11, UR10, 0x4 ;
        /*0070*/  STS.128 [R11], R16 ;
        /*0080*/  EXIT ;

		Function : splitkv_isetp_or_halfwarp
        /*0000*/  S2R R4, SR_TID.X ;
        /*0010*/  LDC R2, c[0x0][0x3cc] ;
        /*0020*/  LOP3.LUT R5, R4, 0x3, RZ, 0xc0, !PT ;
        /*0030*/  ISETP.GE.AND P0, PT, R5, R2, PT ;
        /*0040*/  ISETP.GT.OR P0, PT, R4, 0xf, P0 ;
        /*0050*/  @P0 BRA 0x90 ;
        /*0060*/  LOP3.LUT R17, R4, 0xf, RZ, 0xc0, !PT ;
        /*0070*/  IMAD.SHL.U32 R17, R17, 0x4, RZ ;
        /*0080*/  STS [R17], R6 ;
        /*0090*/  EXIT ;

		Function : unguarded_real_write_race_negative_control
        /*0000*/  S2R R4, SR_TID.X ;
        /*0010*/  LOP3.LUT R17, R4, 0xf, RZ, 0xc0, !PT ;
        /*0020*/  IMAD.SHL.U32 R17, R17, 0x4, RZ ;
        /*0030*/  STS [R17], R6 ;
        /*0040*/  EXIT ;
"""
    r = run_sass(sass, "--json", tmp_path=tmp_path)
    # Exit code 1 because `unguarded_real_write_race_negative_control` has a real write race
    assert r.returncode == 1, r.stderr
    ks = {k["name"]: k for k in json.loads(r.stdout)["kernels"]}

    k_marlin = ks["marlin_isetp_or_stride4"]
    assert k_marlin["error_sites"] == 0
    assert k_marlin["sites"][0]["active_lanes"] == 8
    assert k_marlin["sites"][0]["write_race"] is False

    k_splitkv = ks["splitkv_isetp_or_halfwarp"]
    assert k_splitkv["error_sites"] == 0
    assert k_splitkv["sites"][0]["active_lanes"] == 16
    assert k_splitkv["sites"][0]["write_race"] is False

    k_race = ks["unguarded_real_write_race_negative_control"]
    assert k_race["error_sites"] == 1
    assert k_race["sites"][0]["active_lanes"] == 32
    assert k_race["sites"][0]["write_race"] is True


def test_sass_cudaexplorer_sm90_sm100_sm120_isa_coverage(tmp_path: Path):
    """Verify SM90/SM100/SM103/SM120 SASS gaps audited against cudaexplorer/sass-isa schemas:
    - UTMAREDG / UBLKRED.G.S 16B SMEM alignment & TMA stats
    - UBMSK / UBREV / UPOPC / UIABS concrete uniform address tracking
    - UR2UP uniform predicate updates without clobbering UR regs
    - UTCATOMSWS / SYNCS / UCLEA / MOV64IUR sound destination invalidation
    - FSETP / DSETP / HSETP2 / UFSETP pred-only ops do NOT clobber source regs
    - JMXU indirect jump & BMMA MMA counter
    """
    sass = """
	code for sm_100a
		Function : tma_reduce_and_uniform_bits_ok
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  UMOV UR4, 0x400 ;
        /*0020*/  UMOV UR6, 0x800 ;
        /*0030*/  UTMAREDG.1D.ADD [UR4], [UR10] ;
        /*0040*/  UBLKRED.G.S.ADD [UR12], [UR6], UR16 ;
        /*0050*/  UBMSK UR2, 0x4, 0x4 ;
        /*0060*/  UPOPC UR3, UR2 ;
        /*0070*/  UBREV UR5, 0x80000000 ;
        /*0080*/  UIABS UR7, 0xfffffffc ;
        /*0090*/  UIADD3 UR8, UPT, UPT, UR2, UR3, UR7 ;
        /*00a0*/  FSETP.LT.AND P1, PT, R0, R9, PT ;
        /*00b0*/  DSETP.GT.AND P2, PT, R0, R10, PT ;
        /*00c0*/  HSETP2.EQ.AND P3, PT, R0.H0_H0, R11.H0_H0, PT ;
        /*00d0*/  UFSETP.LT.AND UP2, UPT, UR8, UR9, UPT ;
        /*00e0*/  UMOV UR32, 0x2 ;
        /*00f0*/  UR2UP UPR, UR32, 0x6 ;
        /*0100*/  @UP2 UMOV UR8, 0x1 ;
        /*0110*/  LEA R1, R0, UR8, 0x2 ;
        /*0120*/  LDS R2, [R1] ;
        /*0130*/  EXIT ;

		Function : tma_reduce_misaligned_fail
        /*0000*/  UMOV UR4, 0x408 ;
        /*0010*/  UMOV UR6, 0x804 ;
        /*0020*/  UTMAREDG.1D.ADD [UR4], [UR10] ;
        /*0030*/  UBLKRED.G.S.ADD [UR12], [UR6], UR16 ;
        /*0040*/  EXIT ;

		Function : syncs_utcatomsws_uclea_mov64iur_invalidation
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  UMOV UR20, 0x400 ;
        /*0020*/  UTCATOMSWS.FIND_AND_SET.ALIGN UP1, UR20, UR22 ;
        /*0030*/  LDS R4, [UR20] ;
        /*0040*/  MOV R10, 0x10 ;
        /*0050*/  MOV R11, 0x20 ;
        /*0060*/  SYNCS.ARRIVE.TRANS64 R10, [UR53], R22 ;
        /*0070*/  LDS R5, [R11] ;
        /*0080*/  UMOV UR30, 0x100 ;
        /*0090*/  UMOV UR31, 0x200 ;
        /*00a0*/  UCLEA UR30, UP3, UR30, 0x4, 0x2 ;
        /*00b0*/  LDS R6, [UR31] ;
        /*00c0*/  MOV R14, 0x40 ;
        /*00d0*/  MOV R15, 0x80 ;
        /*00e0*/  MOV64IUR R14, UR40 ;
        /*00f0*/  LDS R7, [R15] ;
        /*0100*/  EXIT ;

	code for sm_90a
		Function : bmma_and_jmxu_kernel
        /*0000*/  S2R R0, SR_TID.X ;
        /*0010*/  BMMA.168256.AND.POPC R4, R8, R12, R4 ;
        /*0020*/  JMXU.INC.U P0, UR0 ;
        /*0030*/  LEA R1, R0, RZ, 0x2 ;
        /*0040*/  LDS R2, [R1] ;
        /*0050*/  EXIT ;
"""
    r = run_sass(sass, "--json", tmp_path=tmp_path)
    # Exit code 1 because `tma_reduce_misaligned_fail` has 2 misaligned TMA sites
    assert r.returncode == 1, r.stderr
    ks = {k["name"]: k for k in json.loads(r.stdout)["kernels"]}

    # 1. UTMAREDG + UBLKRED aligned, UBMSK/UPOPC/UBREV/UIABS concrete, FSETP/UFSETP don't clobber R0/UR8,
    #    UR2UP sets UP1=true, UP2=false so `@UP2 UMOV UR8, 0x1` is dead and UR8 stays 0xf0+4+4 = 0xf8 (4B-aligned!)
    k1 = ks["tma_reduce_and_uniform_bits_ok"]
    assert k1["error_sites"] == 0, k1
    assert k1["stats"]["tma"] == 2
    assert len(k1["tma_sites"]) == 2
    assert all(ts["ok"] is True and ts["aligned_16"] is True and ts["direction"] == "store" for ts in k1["tma_sites"])
    assert k1["resolved_sites"] == 1
    assert k1["conflict_sites"] == 0
    assert k1["sites"][0]["misaligned"] is False

    # 2. Misaligned UTMAREDG (0x408) & UBLKRED.G.S (0x804) caught
    k2 = ks["tma_reduce_misaligned_fail"]
    assert k2["error_sites"] == 2
    assert len(k2["tma_sites"]) == 2
    assert all(ts["ok"] is False and ts["aligned_16"] is False for ts in k2["tma_sites"])

    # 3. Sound invalidation: UTCATOMSWS invalidates UR20, SYNCS.ARRIVE.TRANS64 invalidates R10..R11,
    #    UCLEA invalidates UR30..UR31, MOV64IUR invalidates R14..R15 -> all 4 LDS sites must be unresolved!
    k3 = ks["syncs_utcatomsws_uclea_mov64iur_invalidation"]
    assert k3["smem_sites_total"] == 4
    assert k3["resolved_sites"] == 0
    assert k3["unresolved_sites"] == 4

    # 4. BMMA counted in mma stats & JMXU indirect jump propagates state into post-jump block
    k4 = ks["bmma_and_jmxu_kernel"]
    assert k4["stats"]["mma"] == 1
    assert k4["resolved_sites"] == 1
    assert k4["conflict_sites"] == 0
    assert k4["error_sites"] == 0
