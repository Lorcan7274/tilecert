"""Tests for NVIDIA sm_101 / sm_110 (Jetson AGX Thor) and sm_107 (early Rubin) support."""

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


def test_sm110_sm101_sm107_arch_aliases_and_smem_cap() -> None:
    for alias, expected in [
        ("sm_110a", "ARCH=SM110"),
        ("sm_110f", "ARCH=SM110"),
        ("sm_101", "ARCH=SM110"),
        ("sm_101a", "ARCH=SM110"),
        ("thor", "ARCH=SM110"),
        ("sm_107a", "ARCH=SM107"),
    ]:
        r = _run_lean(["check", "--arch", alias, "--layout", "Swizzle<3,4,3>", "--elem-bytes", "2"])
        assert r.returncode == 0, f"{alias}: {r.stdout}\n{r.stderr}"
        assert expected in r.stdout

    # 192 KiB SMEM fits on sm_110a / sm_107a (228 KiB) but exceeds sm_120a (100 KiB)
    ptx_192k = """
.version 8.8
.target sm_110a
.address_size 64
.visible .entry thor_smem()
{
    .shared .align 128 .b8 buf[196608];
    ret;
}
"""
    for arch in ("sm_110a", "sm_101a", "sm_107a"):
        r_ok = _run_lean(["audit-ptx", "-", "--arch", arch, "--json"], stdin_text=ptx_192k)
        assert r_ok.returncode == 0, f"{arch}: {r_ok.stdout}\n{r_ok.stderr}"
        assert json.loads(r_ok.stdout)["kernels"][0]["ok"] is True

    r_fail = _run_lean(["audit-ptx", "-", "--arch", "sm_120a", "--json"], stdin_text=ptx_192k)
    assert r_fail.returncode == 1
    assert any("102400B" in e for e in json.loads(r_fail.stdout)["kernels"][0]["errors"])


def test_sm110_tma_and_tcgen05_acceptance() -> None:
    for arch in ("sm_110a", "sm_107a"):
        r_tma = _run_lean(
            [
                "check-tma",
                "--arch", arch,
                "--mode", "b128_32B",
                "--base", "0",
                "--lbo", "128",
                "--sbo", "1024",
                "--row-bytes", "128",
            ]
        )
        assert r_tma.returncode == 0, f"{arch}: {r_tma.stdout}\n{r_tma.stderr}"
