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
    for arch in ("sm_110a", "sm_101a", "sm_107a"):
        r_ok = _run_lean(
            ["check-tma", "--arch", arch, "--mode", "SW128_32B", "--base", "1024"]
        )
        assert r_ok.returncode == 0, f"{arch}: {r_ok.stdout}\n{r_ok.stderr}"
        r_bad = _run_lean(
            ["check-tma", "--arch", arch, "--mode", "SW128_32B", "--base", "128"]
        )
        assert r_bad.returncode == 1, f"{arch} misaligned should fail: {r_bad.stdout}\n{r_bad.stderr}"
        r_64b = _run_lean(
            ["check-tma", "--arch", arch, "--mode", "SW128_64B", "--base", "1024"]
        )
        assert r_64b.returncode == 0, f"{arch} SW128_64B: {r_64b.stdout}\n{r_64b.stderr}"

    # Verify check-parametric accepts sm110/sm101/sm107
    for arch in ("sm110", "sm101", "sm107"):
        rp = _run_lean(
            ["check-parametric", "--preset", "quack-capped", "--arch", arch, "--json"]
        )
        assert rp.returncode == 0, f"parametric {arch}: {rp.stdout}\n{rp.stderr}"


def test_sm110_ttgir_and_sass_target_detection() -> None:
    ttgir = """
#shared = #ttg.nvmma_shared<{swizzlingByteWidth = 128, transposed = false, elementBitWidth = 16}>
module attributes {"ttg.num-warps" = 4 : i32, "ttg.target" = "cuda:110"} {
  tt.func public @thor_gemm() {
    %0 = ttg.local_alloc : () -> !ttg.memdesc<128x128xf16, #shared, #ttg.shared_memory>
    tt.return
  }
}
"""
    for arch in ("auto", "sm_110a", "sm_101a", "sm_107a"):
        rt = _run_lean(["audit-ttgir", "-", "--arch", arch, "--json"], stdin_text=ttgir)
        assert rt.returncode == 0, f"ttgir {arch}: {rt.stdout}\n{rt.stderr}"

    sass_110 = """
Fatbin elf code:
================
arch = sm_110a
code version = [1,7]
\tFunction : thor_clean
\t.headerflags @"EF_CUDA_TEXMODE_UNIFIED"
\t/*0000*/ S2R R0, SR_TID.X ;
\t/*0010*/ SHL R1, R0, 0x2 ;
\t/*0020*/ STS [R1], R2 ;
\t/*0030*/ EXIT ;
"""
    rs = _run_lean(["audit-sass", "-", "--arch", "auto", "--json"], stdin_text=sass_110)
    assert rs.returncode == 0, f"sass auto sm_110a: {rs.stdout}\n{rs.stderr}"
