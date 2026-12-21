"""Tests for the pure-Lean binary SPIR-V (.spv) compute-shader & kernel frontend."""

from __future__ import annotations

import json
import os
import struct
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
LEAN_BIN = ROOT / ".lake" / "build" / "bin" / "tilecert-lean"
LLVM_BIN = Path(
    "/home/dan/.local/share/tilecert-toolkits/rocm-venv/lib/python3.12/"
    "site-packages/_rocm_sdk_core/lib/llvm/bin"
)
ROCM_CLANG = LLVM_BIN / "clang"
LLVM_SPIRV = LLVM_BIN / "amd-llvm-spirv"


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


@pytest.mark.skipif(
    not (ROCM_CLANG.is_file() and LLVM_SPIRV.is_file()),
    reason="local clang + amd-llvm-spirv not installed",
)
def test_real_llvm_opencl_spirv_binary_multi_vendor(tmp_path: Path) -> None:
    cl_src = tmp_path / "kernels.cl"
    bc_path = tmp_path / "kernels.bc"
    spv_path = tmp_path / "kernels.spv"
    cl_src.write_text(
        """
typedef unsigned int uint;
typedef float float4 __attribute__((ext_vector_type(4)));
extern size_t __attribute__((overloadable)) get_local_id(uint dim);
extern void __attribute__((overloadable)) barrier(uint flags);
#define CLK_LOCAL_MEM_FENCE 1

__kernel void k1_unpadded(__global const float* in, __global float* out) {
    __local float tile[32][32];
    uint tid = (uint)get_local_id(0);
    uint r = tid & 31, c = tid >> 5;
    tile[c][r] = in[tid];
    barrier(CLK_LOCAL_MEM_FENCE);
    out[tid] = tile[r][c];
}

__kernel void k2_padded(__global const float* in, __global float* out) {
    __local float tile[32][33];
    uint tid = (uint)get_local_id(0);
    uint r = tid & 31, c = tid >> 5;
    tile[c][r] = in[tid];
    barrier(CLK_LOCAL_MEM_FENCE);
    out[tid] = tile[r][c];
}

__kernel void k3_xor(__global const float* in, __global float* out) {
    __local float tile[32][32];
    uint tid = (uint)get_local_id(0);
    uint r = tid & 31, c = tid >> 5;
    tile[c][r ^ c] = in[tid];
    barrier(CLK_LOCAL_MEM_FENCE);
    out[tid] = tile[r][c ^ r];
}

__kernel void k4_b128(__global const float4* in, __global float4* out) {
    __local float4 tile[64];
    uint tid = (uint)get_local_id(0);
    tile[tid] = in[tid];
    barrier(CLK_LOCAL_MEM_FENCE);
    out[tid] = tile[tid ^ 32];
}

__kernel void k5_war(__global const float* in, __global float* out, int iters) {
    __local float buf[64];
    uint tid = (uint)get_local_id(0);
    float acc = 0.0f;
    for (int k = 0; k < iters; ++k) {
        buf[tid] = in[k * 64 + tid];
        barrier(CLK_LOCAL_MEM_FENCE);
        acc += buf[tid ^ 32];
    }
    out[tid] = acc;
}

__kernel void k6_dbuf(__global const float* in, __global float* out, int iters) {
    __local float buf[2][64];
    uint tid = (uint)get_local_id(0);
    float acc = 0.0f;
    for (int k = 0; k < iters; ++k) {
        int s = k & 1;
        buf[s][tid] = in[k * 64 + tid];
        barrier(CLK_LOCAL_MEM_FENCE);
        acc += buf[s][tid ^ 32];
    }
    out[tid] = acc;
}
"""
    )
    c1 = subprocess.run(
        [str(ROCM_CLANG), "-x", "cl", "--target=spir64", "-cl-std=CL2.0",
         "-O2", "-emit-llvm", "-c", str(cl_src), "-o", str(bc_path)],
        capture_output=True, text=True, check=False,
    )
    assert c1.returncode == 0, c1.stderr
    c2 = subprocess.run(
        [str(LLVM_SPIRV), str(bc_path), "-o", str(spv_path)],
        capture_output=True, text=True, check=False,
    )
    assert c2.returncode == 0, c2.stderr

    for arch, exp_k1_way, exp_k5_lw in [
        ("sm_90a", 32, 1),
        ("gfx1200", 32, 1),
        ("gfx942", 32, 0),
        ("xe", 16, 0),
        ("xe32", 32, 1),
    ]:
        r = _run_lean(["audit-spirv", str(spv_path), "--arch", arch, "--json"])
        assert r.returncode in (0, 1), f"{arch}: {r.stderr}"
        by_name = {k["name"]: k for k in json.loads(r.stdout)["kernels"]}
        assert by_name["k1_unpadded"]["workgroup_bytes"] == 4096
        assert [s["max_way"] for s in by_name["k1_unpadded"]["sites"]] == [1, exp_k1_way]
        assert [s["max_way"] for s in by_name["k2_padded"]["sites"]] == [1, 1]
        assert [s["max_way"] for s in by_name["k3_xor"]["sites"]] == [1, 1]
        assert [s["access_bytes"] for s in by_name["k4_b128"]["sites"]] == [16, 16]
        assert len(by_name["k5_war"]["loop_war_findings"]) == exp_k5_lw
        assert len(by_name["k6_dbuf"]["loop_war_findings"]) == 0
