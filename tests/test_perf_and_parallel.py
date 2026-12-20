"""Regression tests for single-pass --sarif-out, LPT parallel audit determinism, and CC caching."""

from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

from tilecert.lean_runner import _find_lean_cli
from tilecert.toolchain import _load_compile_commands_flags, _read_head

REPO_ROOT = Path(__file__).resolve().parent.parent

_MIN_PTX = """\
.version 8.5
.target sm_90
.address_size 64

.visible .entry {name}()
.maxntid 32, 1, 1
{{
    .reg .b32 %r<4>;
    .reg .f32 %f<2>;
    .shared .align 16 .b8 sh[256];
    mov.u32 %r0, %tid.x;
    shl.b32 %r1, %r0, 2;
    mov.u32 %r2, sh;
    add.u32 %r3, %r2, %r1;
    mov.f32 %f0, 0f00000000;
    st.shared.f32 [%r3], %f0;
    bar.sync 0;
    ld.shared.f32 %f1, [%r3];
    ret;
}}
"""


def test_single_pass_sarif_out_matches_format_sarif(tmp_path: Path) -> None:
    lean_cli = _find_lean_cli()
    assert lean_cli is not None
    ptx = tmp_path / "k.ptx"
    ptx.write_text(_MIN_PTX.format(name="k_single"), encoding="utf-8")
    sarif_file = tmp_path / "out.sarif"

    r1 = subprocess.run(
        [lean_cli, "audit-ptx", str(ptx), "--arch", "sm_90", "--json", "--sarif-out", str(sarif_file)],
        capture_output=True,
        text=True,
        timeout=30,
    )
    assert r1.returncode == 0, r1.stderr
    j_doc = json.loads(r1.stdout)
    assert len(j_doc["kernels"]) == 1
    assert sarif_file.is_file()
    s1 = json.loads(sarif_file.read_text(encoding="utf-8"))

    r2 = subprocess.run(
        [lean_cli, "audit-ptx", str(ptx), "--arch", "sm_90", "--format", "sarif"],
        capture_output=True,
        text=True,
        timeout=30,
    )
    assert r2.returncode == 0
    s2 = json.loads(r2.stdout)
    assert s1 == s2


def test_parallel_audit_preserves_deterministic_order(tmp_path: Path) -> None:
    files = []
    # Vary file sizes (via comments) so LPT submission order differs from alphabetical order
    for idx, pad in enumerate([10, 5000, 100, 2500]):
        p = tmp_path / f"f{idx}.ptx"
        p.write_text(f"// {'x' * pad}\n" + _MIN_PTX.format(name=f"k_{idx}"), encoding="utf-8")
        files.append(str(p))

    j1 = tmp_path / "serial.json"
    j2 = tmp_path / "parallel.json"
    r1 = subprocess.run(
        [sys.executable, "-m", "tilecert", "audit", *files, "--arch", "sm_90", "-j", "1", "-q", "--json", str(j1)],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        timeout=60,
    )
    r2 = subprocess.run(
        [sys.executable, "-m", "tilecert", "audit", *files, "--arch", "sm_90", "-j", "4", "-q", "--json", str(j2)],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        timeout=60,
    )
    assert r1.returncode == 0 and r2.returncode == 0
    d1 = json.loads(j1.read_text(encoding="utf-8"))
    d2 = json.loads(j2.read_text(encoding="utf-8"))
    assert d1 == d2
    assert [f["source_file"] for f in d2["files"]] == files


def test_read_head_and_compile_commands_cache(tmp_path: Path) -> None:
    big = tmp_path / "big.txt"
    big.write_text("HEADER_LINE\n" + "A" * 50000, encoding="utf-8")
    head = _read_head(str(big), 64)
    assert head.startswith("HEADER_LINE\n")
    assert len(head) == 64

    cu = tmp_path / "kern.cu"
    cu.write_text("__global__ void f() {}\n", encoding="utf-8")
    cc = tmp_path / "compile_commands.json"
    cc.write_text(
        json.dumps([{"directory": str(tmp_path), "file": "kern.cu", "command": "nvcc -IincA -DFOO=1 -std=c++20 kern.cu"}]),
        encoding="utf-8",
    )
    incs1, defs1, std1 = _load_compile_commands_flags(str(cc), str(cu))
    assert defs1 == ["FOO=1"] and std1 == "c++20" and any(p.endswith("incA") for p in incs1)

    # Update compile_commands.json with bumped mtime and ensure cache refreshes
    cc.write_text(
        json.dumps([{"directory": str(tmp_path), "file": "kern.cu", "command": "nvcc -IincB -DBAR=2 -std=c++17 kern.cu"}]),
        encoding="utf-8",
    )
    st = os.stat(cc)
    os.utime(cc, ns=(st.st_atime_ns, st.st_mtime_ns + 1_000_000_000))
    incs2, defs2, std2 = _load_compile_commands_flags(str(cc), str(cu))
    assert defs2 == ["BAR=2"] and std2 == "c++17" and any(p.endswith("incB") for p in incs2)


_MIN_AMD_MULTI = "\n".join(
    f"""\
\t.text
\t.globl\tk_amd_{i}
\t.type\tk_amd_{i},@function
k_amd_{i}:
\tv_lshlrev_b32_e32 v1, 2, v0
\tds_write_b32 v1, v2
\ts_waitcnt lgkmcnt(0)
\ts_barrier
\tds_read_b32 v3, v1
\ts_endpgm
"""
    for i in range(6)
)

_MIN_SASS_MULTI = "\n".join(
    f"""\
\tFunction : k_sass_{i}
\t.headerflags    @"EF_CUDA_TEXMODE_UNIFIED EF_CUDA_64BIT_ADDRESS EF_CUDA_SM90"
        /*0000*/                   S2R R0, SR_TID.X ;
        /*0010*/                   SHF.L.U32 R1, R0, 0x2, RZ ;
        /*0020*/                   STS [R1], R2 ;
        /*0030*/                   BAR.SYNC 0x0 ;
        /*0040*/                   LDS R3, [R1] ;
        /*0050*/                   EXIT ;
"""
    for i in range(6)
)


def test_threads_flag_and_env_determinism(tmp_path: Path) -> None:
    lean_cli = _find_lean_cli()
    assert lean_cli is not None

    ptx_multi = tmp_path / "multi.ptx"
    ptx_multi.write_text(
        ".version 8.5\n.target sm_90\n.address_size 64\n"
        + "\n".join(
            _MIN_PTX.format(name=f"k_ptx_{i}").split(".address_size 64\n", 1)[1]
            for i in range(6)
        ),
        encoding="utf-8",
    )
    amd_multi = tmp_path / "multi.s"
    amd_multi.write_text(_MIN_AMD_MULTI, encoding="utf-8")
    sass_multi = tmp_path / "multi.sass"
    sass_multi.write_text(_MIN_SASS_MULTI, encoding="utf-8")

    cases = [
        (["audit-ptx", str(ptx_multi), "--arch", "sm_90", "--json"], 6),
        (["audit-amdgpu", str(amd_multi), "--arch", "gfx942", "--json"], 6),
        (["audit-sass", str(sass_multi), "--arch", "sm_90", "--json"], 6),
    ]
    for base_cmd, expected_k in cases:
        r1 = subprocess.run(
            [lean_cli, *base_cmd, "--threads", "1"],
            capture_output=True,
            text=True,
            timeout=30,
        )
        r4 = subprocess.run(
            [lean_cli, *base_cmd, "--threads", "4"],
            capture_output=True,
            text=True,
            timeout=30,
        )
        env = dict(os.environ)
        env["TILECERT_THREADS"] = "2"
        r_env = subprocess.run(
            [lean_cli, *base_cmd],
            capture_output=True,
            text=True,
            timeout=30,
            env=env,
        )
        assert r1.returncode == 0, f"{base_cmd} --threads 1 failed: {r1.stderr}"
        assert r4.returncode == 0, f"{base_cmd} --threads 4 failed: {r4.stderr}"
        assert r_env.returncode == 0, f"{base_cmd} TILECERT_THREADS=2 failed: {r_env.stderr}"
        assert r1.stdout == r4.stdout, f"Mismatch between --threads 1 and 4 for {base_cmd}"
        assert r1.stdout == r_env.stdout, f"Mismatch for TILECERT_THREADS=2 for {base_cmd}"
        doc = json.loads(r1.stdout)
        assert len(doc["kernels"]) == expected_k
