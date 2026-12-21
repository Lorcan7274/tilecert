"""Tests for the pure-Lean binary SPIR-V (.spv) compute-shader & kernel frontend."""

from __future__ import annotations

import json
import os
import struct
import subprocess
import sys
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


def _spv_inst(opcode: int, *words: int) -> list[int]:
    return [((len(words) + 1) << 16) | opcode, *words]


def _spv_str(s: str) -> list[int]:
    b = s.encode("utf-8") + b"\x00"
    while len(b) % 4 != 0:
        b += b"\x00"
    return list(struct.unpack(f"<{len(b)//4}I", b))


def _encode_spv(insts: list[list[int]], bound: int = 100) -> bytes:
    words = [0x07230203, 0x00010600, 0, bound, 0]
    for ins in insts:
        words.extend(ins)
    return struct.pack(f"<{len(words)}I", *words)


def _build_spv_col_read(stride_elems: int, xor_swizzle: bool = False) -> bytes:
    insts = [
        _spv_inst(15, 5, 17, *_spv_str("col_read"), 15),
        _spv_inst(16, 17, 17, 32, 1, 1),
        _spv_inst(5, 16, *_spv_str("sh")),
        _spv_inst(71, 15, 11, 27),
        _spv_inst(19, 1),
        _spv_inst(33, 2, 1),
        _spv_inst(21, 3, 32, 0),
        _spv_inst(22, 4, 32),
        _spv_inst(23, 5, 3, 3),
        _spv_inst(32, 6, 1, 5),
        _spv_inst(32, 7, 1, 3),
        _spv_inst(43, 3, 8, 32),
        _spv_inst(43, 3, 9, stride_elems),
        _spv_inst(43, 3, 10, 0),
        _spv_inst(28, 11, 4, 9),
        _spv_inst(28, 12, 11, 8),
        _spv_inst(32, 13, 4, 12),
        _spv_inst(32, 14, 4, 4),
        _spv_inst(59, 6, 15, 1),
        _spv_inst(59, 13, 16, 4),
        _spv_inst(54, 1, 17, 0, 2),
        _spv_inst(248, 18),
        _spv_inst(65, 7, 19, 15, 10),
        _spv_inst(61, 3, 20, 19),
    ]
    if xor_swizzle:
        insts.append(_spv_inst(198, 3, 21, 20, 10))
        insts.append(_spv_inst(65, 14, 22, 16, 20, 21))
    else:
        insts.append(_spv_inst(65, 14, 22, 16, 20, 10))
    insts += [
        _spv_inst(61, 4, 23, 22),
        _spv_inst(253),
        _spv_inst(56),
    ]
    return _encode_spv(insts)


def _build_spv_loop_war(with_tail_barrier: bool) -> bytes:
    insts = [
        _spv_inst(15, 5, 17, *_spv_str("spv_loop_war"), 15),
        _spv_inst(16, 17, 17, 64, 1, 1),
        _spv_inst(5, 16, *_spv_str("tile_sh")),
        _spv_inst(71, 15, 11, 27),
        _spv_inst(19, 1),
        _spv_inst(33, 2, 1),
        _spv_inst(21, 3, 32, 0),
        _spv_inst(22, 4, 32),
        _spv_inst(20, 30),
        _spv_inst(23, 5, 3, 3),
        _spv_inst(32, 6, 1, 5),
        _spv_inst(32, 7, 1, 3),
        _spv_inst(43, 3, 8, 64),
        _spv_inst(43, 3, 9, 32),
        _spv_inst(43, 3, 10, 0),
        _spv_inst(43, 3, 31, 2),
        _spv_inst(43, 3, 32, 264),
        _spv_inst(43, 4, 33, 0x3F800000),
        _spv_inst(41, 30, 34),
        _spv_inst(28, 12, 4, 8),
        _spv_inst(32, 13, 4, 12),
        _spv_inst(32, 14, 4, 4),
        _spv_inst(59, 6, 15, 1),
        _spv_inst(59, 13, 16, 4),
        _spv_inst(54, 1, 17, 0, 2),
        _spv_inst(248, 18),
        _spv_inst(65, 7, 19, 15, 10),
        _spv_inst(61, 3, 20, 19),
        _spv_inst(198, 3, 21, 20, 9),
        _spv_inst(65, 14, 22, 16, 20),
        _spv_inst(65, 14, 23, 16, 21),
        _spv_inst(249, 40),
        _spv_inst(248, 40),
        _spv_inst(62, 22, 33),
        _spv_inst(224, 31, 31, 32),
        _spv_inst(61, 4, 24, 23),
    ]
    if with_tail_barrier:
        insts.append(_spv_inst(224, 31, 31, 32))
    insts += [
        _spv_inst(250, 34, 40, 41),
        _spv_inst(248, 41),
        _spv_inst(253),
        _spv_inst(56),
    ]
    return _encode_spv(insts)


def test_spirv_multi_vendor_bank_conflicts_and_cert(tmp_path: Path) -> None:
    spv_bad = tmp_path / "col32.spv"
    spv_pad = tmp_path / "col33.spv"
    spv_xor = tmp_path / "col_xor.spv"
    cert_out = tmp_path / "spv_cert.lean"
    spv_bad.write_bytes(_build_spv_col_read(32))
    spv_pad.write_bytes(_build_spv_col_read(33))
    spv_xor.write_bytes(_build_spv_col_read(32, xor_swizzle=True))

    for arch, exp_way in [("sm_90a", 32), ("gfx1100", 32), ("gfx1200", 32), ("xe", 16)]:
        r = _run_lean(["audit-spirv", str(spv_bad), "--arch", arch, "--json"])
        assert r.returncode == 0, r.stdout + r.stderr
        k = json.loads(r.stdout)["kernels"][0]
        assert k["conflicts"] == 1
        assert k["sites"][0]["max_way"] == exp_way

    r_pad = _run_lean(["audit-spirv", str(spv_pad), "--arch", "sm_90a", "--json", "--emit-cert", str(cert_out)])
    assert r_pad.returncode == 0, r_pad.stdout + r_pad.stderr
    assert json.loads(r_pad.stdout)["kernels"][0]["conflicts"] == 0
    assert "MaskedBankConflictFree" in cert_out.read_text()

    r_xor = _run_lean(["audit-spirv", str(spv_xor), "--arch", "xe", "--json"])
    assert r_xor.returncode == 0, r_xor.stdout + r_xor.stderr
    assert json.loads(r_xor.stdout)["kernels"][0]["conflicts"] == 0

    py_json = tmp_path / "py_spv.json"
    r_py = subprocess.run(
        [sys.executable, "-m", "tilecert", "audit", str(spv_pad), "--json", str(py_json)],
        cwd=str(ROOT),
        env={**os.environ, "PYTHONPATH": str(ROOT / "python")},
        text=True,
        capture_output=True,
        check=False,
    )
    assert r_py.returncode == 0, r_py.stdout + r_py.stderr
    py_doc = json.loads(py_json.read_text())
    py_files = py_doc["files"] if isinstance(py_doc, dict) and "files" in py_doc else py_doc
    assert py_files[0]["kernels"][0]["conflicts"] == 0


def test_spirv_loop_war_detection(tmp_path: Path) -> None:
    spv_bug = tmp_path / "loop_bug.spv"
    spv_fix = tmp_path / "loop_fix.spv"
    spv_bug.write_bytes(_build_spv_loop_war(with_tail_barrier=False))
    spv_fix.write_bytes(_build_spv_loop_war(with_tail_barrier=True))

    r_bug = _run_lean(["audit-spirv", str(spv_bug), "--arch", "sm_90a", "--json"])
    assert r_bug.returncode == 1, r_bug.stdout + r_bug.stderr
    kb = json.loads(r_bug.stdout)["kernels"][0]
    assert kb["ok"] is False
    assert kb["cert_coverage"]["barrier_cert"] == "counterexample_proved"
    assert len(kb["loop_war_findings"]) == 1

    r_fix = _run_lean(["audit-spirv", str(spv_fix), "--arch", "sm_90a", "--json"])
    assert r_fix.returncode == 0, r_fix.stdout + r_fix.stderr
    kf = json.loads(r_fix.stdout)["kernels"][0]
    assert kf["ok"] is True
    assert kf["loop_war_findings"] == []
