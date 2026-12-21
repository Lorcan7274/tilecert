"""Tests for shared LoopWarCommon engine, SASS Loop-WAR detection, and Blackwell SASS opcodes."""

from __future__ import annotations

import json
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_BIN = ROOT / ".lake" / "build" / "bin" / "tilecert-lean"


def _run_lean(args: list[str], stdin_text: str | None = None) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [str(LEAN_BIN), *args],
        input=stdin_text,
        text=True,
        capture_output=True,
        check=False,
    )


def test_blackwell_sass_new_opcodes_utcmxqmma_ldt_stt_ldcu() -> None:
    sass_ok = """
\tcode for sm_100a
\tFunction : test_mx_tmem
\t/*0000*/ LDCU UR4, c[0x0][0x160] ;
\t/*0010*/ UMOV UR6, 0x0 ;
\t/*0020*/ STT.16dp256bit.x1 [tmem[UR6]], R0 ;
\t/*0030*/ FENCE.VIEW.ASYNC.T ;
\t/*0040*/ UTCMXQMMA gdesc[UR4], gdesc[UR4], [tmem[UR6]] ;
\t/*0050*/ LDT.16dp256bit.x1 R2, [tmem[UR6]] ;
\t/*0060*/ EXIT ;
"""
    r_ok = _run_lean(["audit-sass", "-", "--json"], stdin_text=sass_ok)
    data = json.loads(r_ok.stdout)["kernels"][0]
    assert data["stats"]["mma"] >= 1
    assert data["stats"]["tmem"] >= 2

    sass_bad = sass_ok.replace("code for sm_100a", "code for sm_120")
    r_bad = _run_lean(["audit-sass", "-", "--json"], stdin_text=sass_bad)
    assert r_bad.returncode == 1
    bad_data = json.loads(r_bad.stdout)["kernels"][0]
    assert any("unsupported" in e for e in bad_data["errors"])


def test_sass_loop_war_detects_missing_trailing_bar_and_accepts_fix(tmp_path: Path) -> None:
    sass_buggy = """
\tcode for sm_90a
\tFunction : buggy_loop_war
\t/*0000*/ S2R R0, SR_TID.X ;
\t/*0010*/ IMAD.SHL.U32 R2, R0, 0x4, RZ ;
\t/*0020*/ MOV R4, 0x0 ;
\t/*0030*/ STS [R2], R4 ;
\t/*0040*/ BAR.SYNC 0x0 ;
\t/*0050*/ LOP3.LUT R3, R2, 0x80, RZ, 0x3c, !PT ;
\t/*0060*/ LDS R5, [R3] ;
\t/*0070*/ IADD3 R4, R4, 0x1, RZ ;
\t/*0080*/ ISETP.LT.U32.AND P0, PT, R4, 0x8, PT ;
\t/*0090*/ @P0 BRA 0x30 ;
\t/*00a0*/ EXIT ;
"""
    cert_path = tmp_path / "sass_war_cert.lean"
    r_bug = _run_lean(
        ["audit-sass", "-", "--json", "--emit-cert", str(cert_path)],
        stdin_text=sass_buggy,
    )
    assert r_bug.returncode == 1, r_bug.stdout + r_bug.stderr
    k = json.loads(r_bug.stdout)["kernels"][0]
    assert k["ok"] is False
    assert k["cert_coverage"]["barrier_cert"] == "counterexample_proved"
    assert len(k["loop_war_findings"]) == 1
    assert k["loop_war_findings"][0]["overlap_lo"] == 128
    assert k["loop_war_findings"][0]["overlap_hi"] == 256
    assert "checkLoopWarRaceFree_false_implies_race" in cert_path.read_text()

    sass_fixed = sass_buggy.replace(
        "\t/*0070*/ IADD3 R4, R4, 0x1, RZ ;",
        "\t/*0068*/ BAR.SYNC 0x0 ;\n\t/*0070*/ IADD3 R4, R4, 0x1, RZ ;",
    )
    r_fix = _run_lean(["audit-sass", "-", "--json"], stdin_text=sass_fixed)
    assert r_fix.returncode == 0, r_fix.stdout + r_fix.stderr
    k_fix = json.loads(r_fix.stdout)["kernels"][0]
    assert k_fix["ok"] is True
    assert k_fix["loop_war_findings"] == []


def test_sass_loop_war_skips_double_buffered_loop() -> None:
    sass_db = """
\tcode for sm_90a
\tFunction : double_buffered_loop
\t/*0000*/ S2R R0, SR_TID.X ;
\t/*0010*/ IMAD.SHL.U32 R2, R0, 0x4, RZ ;
\t/*0020*/ MOV R4, 0x0 ;
\t/*0028*/ MOV R6, 0x0 ;
\t/*0030*/ IADD3 R7, R2, R6, RZ ;
\t/*0038*/ STS [R7], R4 ;
\t/*0040*/ BAR.SYNC 0x0 ;
\t/*0050*/ LOP3.LUT R3, R7, 0x80, RZ, 0x3c, !PT ;
\t/*0060*/ LDS R5, [R3] ;
\t/*0068*/ LOP3.LUT R6, R6, 0x400, RZ, 0x3c, !PT ;
\t/*0070*/ IADD3 R4, R4, 0x1, RZ ;
\t/*0080*/ ISETP.LT.U32.AND P0, PT, R4, 0x8, PT ;
\t/*0090*/ @P0 BRA 0x30 ;
\t/*00a0*/ EXIT ;
"""
    r = _run_lean(["audit-sass", "-", "--json"], stdin_text=sass_db)
    assert r.returncode == 0, r.stdout + r.stderr
    assert json.loads(r.stdout)["kernels"][0]["loop_war_findings"] == []
