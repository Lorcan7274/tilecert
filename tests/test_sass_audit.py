"""End-to-end tests for native NVIDIA SASS auditing (`tilecert-lean audit-sass`)."""

import json
import subprocess
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
BIN = REPO_ROOT / ".lake" / "build" / "bin" / "tilecert-lean"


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


def test_sass_emit_cert_typechecks(tmp_path: Path):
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
    cert_txt = cert_path.read_text()
    assert "MaskedBankConflictFree .load .b128" in cert_txt
    code_lines = [ln for ln in cert_txt.splitlines() if "Zero `sorry`" not in ln]
    code_body = "\n".join(code_lines)
    assert "sorry" not in code_body and "native_decide" not in code_body
    tc = subprocess.run(
        ["lake", "env", "lean", str(cert_path)],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    assert tc.returncode == 0, tc.stdout + tc.stderr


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


def test_sass_suggest_fix_cert_typechecks(tmp_path: Path):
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
    txt = cert_path.read_text()
    assert "suggested_swizzle_valid" in txt
    assert "suggested_swizzle_bcf" in txt
    tc = subprocess.run(
        ["lake", "env", "lean", str(cert_path)],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    assert tc.returncode == 0, tc.stdout + tc.stderr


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
    py = str(REPO_ROOT / ".venv" / "bin" / "tilecert")
    ra = subprocess.run([py, "audit", str(before_sass)], capture_output=True, text=True, check=False)
    assert ra.returncode == 0, ra.stdout + ra.stderr
    assert "vec_kernel" in ra.stdout

    rc = subprocess.run([py, "compare", str(before_sass), str(after_sass), "--json"], capture_output=True, text=True, check=False)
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
