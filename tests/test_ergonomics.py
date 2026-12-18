"""Tests for TileCert developer ergonomics:
- Closed-loop `--suggest-fix` in JSON, SARIF, and kernel-checked `--emit-cert` (PTX & AMDGPU)
- One-command `tilecert audit` on `.cu`, `.hip`, `.ptx`, `.s`, `.ttgir` with DWARF `.loc` SARIF mapping
- `tilecert audit-triton` `.ttgir` capture & audit
- `scripts/tilecert-hipcc` and `action.yml`
"""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[1]
LEAN_CLI = REPO_ROOT / ".lake" / "build" / "bin" / "tilecert-lean"
PY = sys.executable

CONFLICT_PTX = """\
.version 8.0
.target sm_90a
.address_size 64
.file 1 "demo_kernel.cu"
.visible .entry stride128_conflict(
    .param .u64 out
) {
    .shared .align 16 .b8 smem[8192];
    .reg .u32 %r<6>;
    .reg .f32 %f<2>;
    .loc 1 42 5
    mov.u32 %r0, %tid.x;
    mul.lo.u32 %r1, %r0, 128;
    mov.u32 %r2, smem;
    add.u32 %r3, %r2, %r1;
    st.shared.f32 [%r3], %f0;
    ld.shared.f32 %f1, [%r3];
    ret;
}
"""

CONFLICT_AMD_S = """\
\t.amdgcn_target "amdgcn-amd-amdhsa--gfx942"
\t.globl\tamd_stride128_conflict
\t.p2align\t8
\t.type\tamd_stride128_conflict,@function
amd_stride128_conflict:
\tv_lshlrev_b32_e32 v1, 7, v0
\tds_write_b32 v1, v3
\ts_waitcnt lgkmcnt(0)
\tds_read_b32 v2, v1
\ts_waitcnt lgkmcnt(0)
\ts_endpgm
.amdhsa_kernel amd_stride128_conflict
  .amdhsa_group_segment_fixed_size 8192
.end_amdhsa_kernel
"""

SAMPLE_TTGIR = """\
#shared = #ttg.nvmma_shared<{swizzlingByteWidth = 128, transposed = false, elementBitWidth = 16}>
module attributes {"ttg.num-warps" = 4 : i32, "ttg.threads-per-warp" = 32 : i32, "ttg.target" = "cuda:90"} {
  tt.func public @triton_ok() {
    %0 = ttg.local_alloc : () -> !ttg.memdesc<64x64xf16, #shared, #ttg.shared_memory, mutable>
    tt.return
  }
}
"""


def test_ptx_suggest_fix_json_and_lean_cert(tmp_path: Path, verify_lean_cert) -> None:
    ptx = tmp_path / "conflict.ptx"
    cert = tmp_path / "FixCert.lean"
    ptx.write_text(CONFLICT_PTX)

    res = subprocess.run(
        [str(LEAN_CLI), "audit-ptx", str(ptx), "--arch", "sm_90a", "--suggest-fix", "--json", "--emit-cert", str(cert)],
        text=True, capture_output=True, check=True,
    )
    data = json.loads(res.stdout)
    fixes = data.get("suggested_fixes") or []
    assert len(fixes) == 2, data
    assert "PAD_ROW_STRIDE(+4B" in fixes[0]["fix"]
    assert cert.is_file()
    cert_txt = verify_lean_cert(cert)
    assert "k0_pc4_suggested_pad_bcf" in cert_txt


def test_amd_suggest_fix_json_and_lean_cert(tmp_path: Path, verify_lean_cert) -> None:
    asm = tmp_path / "conflict.s"
    cert = tmp_path / "AmdFixCert.lean"
    asm.write_text(CONFLICT_AMD_S)

    res = subprocess.run(
        [str(LEAN_CLI), "audit-amdgpu", str(asm), "--arch", "gfx942", "--suggest-fix", "--json", "--emit-cert", str(cert)],
        text=True, capture_output=True,
    )
    assert res.returncode in (0, 1), res.stderr
    data = json.loads(res.stdout)
    fixes = data.get("suggested_fixes") or []
    assert len(fixes) >= 1, data
    assert cert.is_file()
    cert_txt = verify_lean_cert(cert)
    assert "suggested_fix_bcf" in cert_txt


def test_one_command_audit_cu_and_hip_with_dwarf_sarif(tmp_path: Path) -> None:
    clang = shutil.which("clang++") or shutil.which("clang++-18")
    if not clang:
        pytest.skip("clang++ not available")

    cu = tmp_path / "sample_conflict.cu"
    cu.write_text(
        "extern \"C\" __global__ void cu_stride32(float* out) {\n"
        "  __shared__ float sm[32 * 32];\n"
        "  int tid = threadIdx.x;\n"
        "  sm[tid * 32] = (float)tid;\n"
        "  asm volatile(\"bar.sync 0;\" ::: \"memory\");\n"
        "  out[tid] = sm[tid * 32];\n"
        "}\n"
    )
    hip = tmp_path / "sample_conflict.hip"
    hip.write_text(
        "extern \"C\" __global__ void hip_stride32(float* out) {\n"
        "  __shared__ float sm[64 * 32];\n"
        "  int tid = __builtin_amdgcn_workitem_id_x();\n"
        "  sm[tid * 32] = (float)tid;\n"
        "  __builtin_amdgcn_s_barrier();\n"
        "  out[tid] = sm[tid * 32];\n"
        "}\n"
    )
    sarif_out = tmp_path / "merged.sarif"
    json_out = tmp_path / "merged.json"

    res = subprocess.run(
        [
            PY, "-m", "tilecert.cli", "audit",
            str(cu), str(hip),
            "--compiler", "clang",
            "--sarif", str(sarif_out),
            "--json", str(json_out),
        ],
        cwd=str(tmp_path), text=True, capture_output=True,
    )
    # audit-amdgpu reports 32-way LDS bank conflicts as errors (exit code 1),
    # while compile_errors must be 0 and both files must produce verified fixes + DWARF SARIF.
    assert "compile_errors=0" in res.stdout, res.stdout + res.stderr
    assert "verified_fixes=4" in res.stdout, res.stdout + res.stderr

    sarif = json.loads(sarif_out.read_text())
    assert sarif["version"] == "2.1.0"
    results = sarif["runs"][0]["results"]
    assert len(results) >= 2, sarif
    uris = {r["locations"][0]["physicalLocation"]["artifactLocation"]["uri"] for r in results}
    assert "sample_conflict.cu" in uris
    assert "sample_conflict.hip" in uris
    # Verify DWARF line numbers mapped to real source lines (> 1)
    lines = [r["locations"][0]["physicalLocation"]["region"]["startLine"] for r in results]
    assert any(ln >= 4 for ln in lines), results
    # Verify suggested fixes embedded in SARIF messages
    assert any("suggested fix:" in r["message"]["text"] for r in results), results


def test_clang_cuda_shim_supports_headers_vectors_and_fp16_bf16(tmp_path: Path) -> None:
    clang = shutil.which("clang++") or shutil.which("clang++-18")
    if not clang:
        pytest.skip("clang++ not available")

    cu = tmp_path / "vec_bf16.cu"
    cu.write_text(
        "#include <cuda_runtime.h>\n"
        "#include <cuda_fp16.h>\n"
        "#include <cuda_bf16.h>\n"
        "extern \"C\" __global__ void vec_conflict(const float4* __restrict__ in, float4* __restrict__ out, const __nv_bfloat16* scale) {\n"
        "  __shared__ float4 sm[32 * 8];\n"
        "  int tid = threadIdx.x;\n"
        "  float4 v = __ldg(in + tid);\n"
        "  v.x += (float)(__half(1.0f)) + (float)scale[0];\n"
        "  sm[tid * 2] = v;\n"
        "  __syncthreads();\n"
        "  out[tid] = sm[tid];\n"
        "}\n"
    )
    res = subprocess.run(
        [PY, "-m", "tilecert.cli", "audit", str(cu), "--arch", "sm_90a", "--compiler", "clang", "--suggest-fix"],
        cwd=str(tmp_path), text=True, capture_output=True,
    )
    assert "compile_errors=0" in res.stdout, res.stdout + res.stderr
    assert "conflicts=" in res.stdout and "conflicts=0" not in res.stdout, res.stdout + res.stderr


def test_audit_triton_dir_and_command(tmp_path: Path) -> None:
    dump_dir = tmp_path / "ttgir_dump"
    dump_dir.mkdir()
    (dump_dir / "kern.ttgir").write_text(SAMPLE_TTGIR)
    sarif_out = tmp_path / "triton.sarif"

    # Mode 1: --dir
    r1 = subprocess.run(
        [PY, "-m", "tilecert.cli", "triton", "--dir", str(dump_dir), "--sarif", str(sarif_out)],
        cwd=str(tmp_path), text=True, capture_output=True,
    )
    assert r1.returncode == 0, r1.stdout + r1.stderr
    assert "files=1" in r1.stdout and "errors=0" in r1.stdout
    assert sarif_out.is_file()

    # Mode 2: -- <command> writing a .ttgir into TRITON_DUMP_DIR
    writer = tmp_path / "emit_ttgir.py"
    writer.write_text(
        "import os, pathlib\n"
        f"p = pathlib.Path(os.environ['TRITON_DUMP_DIR']) / 'gen.ttgir'\n"
        f"p.write_text({SAMPLE_TTGIR!r})\n"
    )
    r2 = subprocess.run(
        [PY, "-m", "tilecert.cli", "triton", "--", PY, str(writer)],
        cwd=str(tmp_path), text=True, capture_output=True,
    )
    assert r2.returncode == 0, r2.stdout + r2.stderr
    assert "files=1" in r2.stdout and "errors=0" in r2.stdout


def test_hipcc_wrapper_and_github_action_exist() -> None:
    hipcc_wrap = REPO_ROOT / "scripts" / "tilecert-hipcc"
    assert hipcc_wrap.is_file() and os.access(hipcc_wrap, os.X_OK)
    action_yml = REPO_ROOT / "action.yml"
    assert action_yml.is_file()
    txt = action_yml.read_text()
    assert "using: 'composite'" in txt
    assert "upload-sarif" in txt
    assert "tilecert-lean-linux-x86_64.tar.gz" in txt
    assert "suggest-fix" in txt
    assert "compile_cu_to_ptx" in txt and "compile_hip_to_asm" in txt


def _run_action_audit_step(tmp_path: Path, env_overrides: dict) -> tuple[subprocess.CompletedProcess, dict]:
    """Extract and run the exact embedded Python audit script from action.yml."""
    import re
    import textwrap
    txt = (REPO_ROOT / "action.yml").read_text()
    m = re.search(r"python3 - <<'PYEOF'\n(.*?)\n\s*PYEOF", txt, flags=re.S)
    assert m, "Could not locate embedded Python block in action.yml"
    script = textwrap.dedent(m.group(1))
    gh_out = tmp_path / f"gh_out_{abs(hash(tuple(sorted(env_overrides.items()))))}.txt"
    gh_out.write_text("")
    env = os.environ.copy()
    env.update({
        "PYTHONPATH": str(REPO_ROOT / "python"),
        "TILECERT_BIN": str(LEAN_CLI),
        "TILECERT_ACTION_PATH": str(REPO_ROOT),
        "INPUT_ARCH": "auto",
        "INPUT_BASELINE": "",
        "INPUT_SARIF_OUTPUT": str(tmp_path / "action.sarif"),
        "INPUT_VERSION": "v0.4.3",
        "INPUT_SUGGEST_FIX": "true",
        "INPUT_STRICT": "false",
        "INPUT_HOT_ONLY": "false",
        "INPUT_EMIT_CERT_DIR": "",
        "GITHUB_OUTPUT": str(gh_out),
    })
    env.update(env_overrides)
    proc = subprocess.run([PY, "-c", script], cwd=str(tmp_path), env=env, text=True, capture_output=True)
    outputs = {}
    for ln in gh_out.read_text().splitlines():
        if "=" in ln:
            k, v = ln.split("=", 1)
            outputs[k] = v
    return proc, outputs


def test_github_action_all_three_setups_end_to_end(tmp_path: Path) -> None:
    """Verify all 3 documented GitHub Action setups directly against action.yml:
    1) Legacy baseline created via `tilecert audit --json` + new regression with suggested fix in SARIF
    2) Post-build .ptx + .ttgir (CDNA4 conflict caught in Action!) + hot-only filtering
    3) Proof-carrying CI with emit-cert-dir + strict=true"""
    ptx_path = tmp_path / "legacy.ptx"
    ptx_path.write_text(CONFLICT_PTX)
    ttgir_bad = tmp_path / "cdna4_bad.ttgir"
    ttgir_bad.write_text(
        "#shared = #ttg.swizzled_shared<{vec = 1, perPhase = 1, maxPhase = 8, order = [1, 0]}>\n"
        'module attributes {"ttg.num-warps" = 4 : i32, "ttg.threads-per-warp" = 64 : i32} {\n'
        "  tt.func public @bad_cdna4_kernel() {\n"
        "    %0 = ttg.local_alloc : () -> !ttg.memdesc<64x64xf16, #shared, #ttg.shared_memory, mutable>\n"
        "    tt.return\n"
        "  }\n"
        "}\n"
    )
    clean_ptx = tmp_path / "clean.ptx"
    clean_ptx.write_text(
        ".version 8.0\n.target sm_90a\n.address_size 64\n"
        ".visible .entry clean_k() {\n"
        "  .shared .align 16 .b8 smem[256];\n"
        "  .reg .u32 %r<5>;\n"
        "  mov.u32 %r0, %tid.x;\n"
        "  shl.b32 %r1, %r0, 2;\n"
        "  mov.u32 %r2, smem;\n"
        "  add.u32 %r3, %r2, %r1;\n"
        "  st.shared.u32 [%r3], %r0;\n"
        "  bar.sync 0;\n"
        "  ld.shared.u32 %r4, [%r3];\n"
        "  ret;\n"
        "}\n"
    )

    # Setup 1: Generate baseline via `tilecert audit --json`, confirm unchanged passes,
    # and confirm a new conflict in SARIF includes the verified suggested fix.
    base_json = tmp_path / "baseline.json"
    r_base = subprocess.run(
        [PY, "-m", "tilecert.cli", "audit", str(ptx_path), "--arch", "sm_90a", "--json", str(base_json)],
        cwd=str(tmp_path), text=True, capture_output=True,
    )
    assert r_base.returncode == 0 and base_json.is_file(), r_base.stdout + r_base.stderr

    p1, out1 = _run_action_audit_step(tmp_path, {
        "INPUT_FILES": str(ptx_path),
        "INPUT_ARCH": "sm_90a",
        "INPUT_BASELINE": str(base_json),
        "INPUT_SARIF_OUTPUT": str(tmp_path / "s1.sarif"),
    })
    assert p1.returncode == 0, p1.stdout + p1.stderr
    assert out1["passed"] == "true" and out1["new_findings"] == "0", out1

    p1_no_base, out1_nb = _run_action_audit_step(tmp_path, {
        "INPUT_FILES": str(ptx_path),
        "INPUT_ARCH": "sm_90a",
        "INPUT_SARIF_OUTPUT": str(tmp_path / "s1_nb.sarif"),
    })
    assert p1_no_base.returncode == 0 and out1_nb["passed"] == "false", out1_nb
    sarif1 = json.loads((tmp_path / "s1_nb.sarif").read_text())
    msgs1 = [r["message"]["text"] for r in sarif1["runs"][0]["results"]]
    assert any("suggested fix:" in m for m in msgs1), msgs1

    # Setup 2: Post-build .ttgir CDNA4 bank conflict caught in Action + hot-only skips non-loop PTX conflict.
    p2, out2 = _run_action_audit_step(tmp_path, {
        "INPUT_FILES": str(ttgir_bad),
        "INPUT_ARCH": "gfx950",
        "INPUT_SARIF_OUTPUT": str(tmp_path / "s2_ttgir.sarif"),
    })
    assert p2.returncode == 0 and out2["passed"] == "false" and int(out2["new_findings"]) >= 1, (p2.stdout, out2)
    sarif2 = json.loads((tmp_path / "s2_ttgir.sarif").read_text())
    assert sarif2["runs"][0]["results"][0]["locations"][0]["physicalLocation"]["region"]["startLine"] == 4

    p2_hot, out2_hot = _run_action_audit_step(tmp_path, {
        "INPUT_FILES": str(ptx_path),
        "INPUT_ARCH": "sm_90a",
        "INPUT_HOT_ONLY": "true",
        "INPUT_SARIF_OUTPUT": str(tmp_path / "s2_hot.sarif"),
    })
    assert p2_hot.returncode == 0 and out2_hot["passed"] == "true" and out2_hot["new_findings"] == "0", out2_hot

    # Setup 3: Proof-carrying CI with emit-cert-dir + strict=true emits standalone Lean cert.
    cert_dir = tmp_path / "certs"
    p3, out3 = _run_action_audit_step(tmp_path, {
        "INPUT_FILES": str(clean_ptx),
        "INPUT_ARCH": "sm_90a",
        "INPUT_STRICT": "true",
        "INPUT_EMIT_CERT_DIR": str(cert_dir),
        "INPUT_SARIF_OUTPUT": str(tmp_path / "s3.sarif"),
    })
    assert p3.returncode == 0 and out3["passed"] == "true", (p3.stdout, p3.stderr, out3)
    cert_file = cert_dir / "clean_cert.lean"
    assert cert_file.is_file() and "theorem " in cert_file.read_text()


def test_github_action_parametric_summary_and_preconditions(tmp_path: Path) -> None:
    """Verify action.yml counts parametric sites as covered (PASS, not UNVERIFIED),
    prints param_bcf/param_cond/param_conf, and writes the Parametric Preconditions table."""
    param_ptx = tmp_path / "param_k.ptx"
    param_ptx.write_text(""".version 8.7
.target sm_90a
.address_size 64
.visible .entry param_mixed_k(.param .u32 p_off, .param .u32 p_stride) {
    .shared .align 16 .b8 smem[16384];
    .reg .b32 %r<12>;
    mov.u32 %r1, %tid.x;
    ld.param.u32 %r2, [p_off];
    ld.param.u32 %r3, [p_stride];
    min.u32 %r4, %r2, 16;
    shl.b32 %r5, %r4, 2;
    shl.b32 %r6, %r1, 2;
    add.u32 %r7, %r5, %r6;
    ld.shared.u32 %r8, [%r7];
    mul.lo.u32 %r9, %r1, %r3;
    shl.b32 %r10, %r9, 2;
    st.shared.u32 [%r10], %r8;
    ret;
}
""")
    summary_md = tmp_path / "step_summary.md"
    summary_md.write_text("")
    p, out = _run_action_audit_step(tmp_path, {
        "INPUT_FILES": str(param_ptx),
        "INPUT_ARCH": "sm_90a",
        "INPUT_SARIF_OUTPUT": str(tmp_path / "param.sarif"),
        "GITHUB_STEP_SUMMARY": str(summary_md),
    })
    assert p.returncode == 0 and out["passed"] == "true", (p.stdout, p.stderr, out)
    assert "TileCert Audit PASS:" in p.stdout, p.stdout
    assert "sites=2/2" in p.stdout, p.stdout
    assert "param_bcf=1 param_cond=1 param_conf=0" in p.stdout, p.stdout
    md_txt = summary_md.read_text()
    assert "Parametric Preconditions (`CONDITIONAL_BCF`)" in md_txt, md_txt
    assert "p_stride % 2 == 1" in md_txt, md_txt
    assert "32-way" in md_txt, md_txt


def test_compiler_discovery_respects_sdk_env_vars(tmp_path: Path, monkeypatch) -> None:
    from tilecert import cli as tc_cli

    fake_cuda = tmp_path / "cuda"
    fake_rocm = tmp_path / "rocm"
    (fake_cuda / "bin").mkdir(parents=True)
    (fake_rocm / "bin").mkdir(parents=True)
    nvcc_bin = fake_cuda / "bin" / "nvcc"
    hipcc_bin = fake_rocm / "bin" / "hipcc"
    nvcc_bin.write_text("#!/bin/sh\n")
    hipcc_bin.write_text("#!/bin/sh\n")
    nvcc_bin.chmod(0o755)
    hipcc_bin.chmod(0o755)

    monkeypatch.setenv("CUDA_HOME", str(fake_cuda))
    monkeypatch.setenv("ROCM_PATH", str(fake_rocm))
    monkeypatch.delenv("TILECERT_REAL_NVCC", raising=False)
    monkeypatch.delenv("TILECERT_REAL_HIPCC", raising=False)
    monkeypatch.setattr(tc_cli.shutil, "which", lambda _name: None)

    assert tc_cli._find_tool("TILECERT_REAL_NVCC", tc_cli._nvcc_candidates()) == str(nvcc_bin)
    assert tc_cli._find_tool("TILECERT_REAL_HIPCC", tc_cli._hipcc_candidates()) == str(hipcc_bin)


def test_directory_scan_skips_host_archives_and_rust_target(tmp_path: Path) -> None:
    from tilecert import cli as tc_cli

    # Host-only Rust archive inside target/ and top-level host static library
    rust_dir = tmp_path / "target" / "release" / "deps"
    rust_dir.mkdir(parents=True)
    (rust_dir / "libcrc_fast.a").write_bytes(b"!<arch>\nhost-only-rust-archive")
    (rust_dir / "ignored.cu").write_text("__global__ void ignored() {}\n")

    host_a = tmp_path / "libhost_ffi.a"
    host_a.write_bytes(b"!<arch>\nhost-only-c-ffi-library")

    # Archive containing an embedded NVIDIA fatbinary marker SHOULD be picked up
    gpu_a = tmp_path / "libgpu_kernels.a"
    gpu_a.write_bytes(b"!<arch>\x00\x00.nv_fatbin\x00dummy")

    # Plain .ptx SHOULD be picked up
    ptx = tmp_path / "kern.ptx"
    ptx.write_text(".version 8.0\n.target sm_90a\n")

    expanded = tc_cli._expand_targets([str(tmp_path)])
    names = {Path(p).name for p in expanded}
    assert "kern.ptx" in names
    assert "libgpu_kernels.a" in names
    assert "libhost_ffi.a" not in names
    assert "libcrc_fast.a" not in names
    assert "ignored.cu" not in names

    # Explicit file path on CLI still passes through even if host-only
    explicit = tc_cli._expand_targets([str(host_a)])
    assert explicit == [str(host_a)]


def test_compile_error_formatting_and_darwin_llvm_priority(monkeypatch) -> None:
    from tilecert import cli as tc_cli

    hip_msg = tc_cli._format_compile_error(
        "clang (LLVM option parsing): Unknown command line argument '-amdgpu-internalize-symbols'.",
        "hip",
    )
    assert "AMDGPU backend" in hip_msg and "brew install llvm" in hip_msg

    for sample in (
        "error: unable to create target: 'No available targets are compatible with triple \"nvptx64-nvidia-cuda\"'",
        "error: unable to create target: 'No available targets are compatible with triple 'nvptx64-nvidia-cuda''",
    ):
        nv_msg = tc_cli._format_compile_error(sample, "cuda")
        assert "NVPTX backend" in nv_msg and "brew install llvm" in nv_msg

    hip_triple_msg = tc_cli._format_compile_error(
        'error: unable to create target: \'No available targets are compatible with triple "amdgcn-amd-amdhsa"\'',
        "hip",
    )
    assert "AMDGPU backend" in hip_triple_msg and "brew install llvm" in hip_triple_msg

    hdr_msg = tc_cli._format_compile_error(
        "allreduce.cu:1:10: fatal error: 'kittens.cuh' file not found",
        "cuda",
    )
    assert "Hint: external header 'kittens.cuh' not found" in hdr_msg
    assert "--compile-commands" in hdr_msg

    monkeypatch.setattr(tc_cli.sys, "platform", "darwin")
    cands = tc_cli._clang_candidates()
    assert cands[0] == "/opt/homebrew/opt/llvm/bin/clang++"
    assert cands.index("/opt/homebrew/opt/llvm/bin/clang++") < cands.index("clang++")
    obj_cands = tc_cli._llvm_objdump_candidates()
    assert obj_cands[0] == "/opt/homebrew/opt/llvm/bin/llvm-objdump"

    # On macOS, _darwin_sdk_flags() passes -isysroot <SDK> (+ -idirafter <SDK>/usr/include)
    # so Homebrew LLVM finds macOS C SDK headers during HIP/AMDGPU device compiles.
    from tilecert import toolchain as tc_toolchain

    monkeypatch.setattr(tc_toolchain, "_DARWIN_SDK_FLAGS_CACHE", None)
    monkeypatch.setenv("SDKROOT", "/usr")
    sdk_flags = tc_cli._darwin_sdk_flags()
    assert sdk_flags[:2] == ["-isysroot", "/usr"]
    monkeypatch.setattr(tc_toolchain, "_DARWIN_SDK_FLAGS_CACHE", None)


def test_minimal_cuda_shim_covers_standalone_runtime_types(tmp_path: Path) -> None:
    from tilecert import cli as tc_cli

    shim = tc_cli._MINIMAL_CUDA_SHIM
    for sym in (
        "CUDART_VERSION",
        "struct dim3",
        "cudaStream_t",
        "CUstream",
        "uchar2",
        "uchar3",
        "ulonglong2",
        "cudaMemcpyHostToDevice",
        "cudaConfigureCall",
        "cudaTextureObject_t",
        "fmaxf",
        "fminf",
    ):
        assert sym in shim, f"Missing {sym} in _MINIMAL_CUDA_SHIM"

    # End-to-end compile test via clang++ shim when a CUDA-capable clang++ is available.
    # Includes <cmath>, <cstdlib>, and <vector> to guard against __host__/__device__
    # overload collisions with system headers (e.g. macOS SDK <math.h> / <_stdlib.h>).
    cu = tmp_path / "standalone_video.cu"
    cu.write_text(
        "#include <cmath>\n"
        "#include <cstdlib>\n"
        "#include <vector>\n"
        "#include <cuda_runtime.h>\n"
        "__constant__ float mat[4];\n"
        "__global__ void conv_k(uint8_t* dst, const uint8_t* src, int n) {\n"
        "  int x = blockIdx.x * blockDim.x + threadIdx.x;\n"
        "  if (x < n) {\n"
        "    uchar2 p{0, src[x]};\n"
        "    float v = fminf(fmaxf(fabsf((float)p.y), 0.0f), 255.0f);\n"
        "    dst[x] = (uint8_t)(v + (float)abs(x & 1));\n"
        "  }\n"
        "}\n"
        "int ver() { return CUDART_VERSION; }\n"
        "void launch(uint8_t* d, const uint8_t* s, int n, cudaStream_t st) {\n"
        "  size_t bytes = static_cast<size_t>(n);\n"
        "  (void)bytes;\n"
        "  cudaMemcpyToSymbolAsync(mat, s, sizeof(mat), 0, cudaMemcpyHostToDevice, st);\n"
        "  dim3 blk(16, 16); dim3 grd((n + 15) / 16, 1);\n"
        "  conv_k<<<grd, blk, 0, st>>>(d, s, n);\n"
        "}\n"
    )
    out_ptx = tmp_path / "standalone_video.ptx"
    ok, _arch, err = tc_cli.compile_cu_to_ptx(str(cu), str(out_ptx), arch="sm_90", compiler="clang")
    if not ok and ("NVPTX backend" in err or "not found" in err):
        pytest.skip(f"clang++ without NVPTX backend: {err}")
    assert ok, err
    assert ".entry" in out_ptx.read_text()

    # Standalone HIP compile test with #include <hip/hip_runtime.h> + hipLaunchKernelGGL
    hip = tmp_path / "standalone_hbm.hip"
    hip.write_text(
        "#include <hip/hip_runtime.h>\n"
        "#include <vector>\n"
        "__global__ void copy_k(const float* src, float* dst, size_t n) {\n"
        "  size_t idx = (size_t)blockIdx.x * blockDim.x + threadIdx.x;\n"
        "  size_t stride = (size_t)gridDim.x * blockDim.x;\n"
        "  for (size_t i = idx; i < n; i += stride) dst[i] = src[i];\n"
        "}\n"
        "void launch_hip(size_t n) {\n"
        "  hipDeviceProp_t p{};\n"
        "  hipGetDeviceProperties(&p, 0);\n"
        "  int cap = p.maxThreadsPerMultiProcessor / (p.warpSize ? p.warpSize : 64);\n"
        "  (void)cap;\n"
        "  float *a = nullptr, *b = nullptr;\n"
        "  hipMalloc(&a, n * sizeof(float));\n"
        "  hipMalloc(&b, n * sizeof(float));\n"
        "  hipLaunchKernelGGL(copy_k, dim3(64), dim3(256), 0, 0, a, b, n);\n"
        "  hipDeviceSynchronize();\n"
        "}\n"
    )
    out_s = tmp_path / "standalone_hbm.s"
    ok_h, _arch_h, err_h = tc_cli.compile_hip_to_asm(str(hip), str(out_s), arch="gfx942", compiler="clang")
    if not ok_h and ("AMDGPU backend" in err_h or "not found" in err_h):
        pytest.skip(f"clang++ without AMDGPU backend: {err_h}")
    assert ok_h, err_h
    assert "copy_k" in out_s.read_text()

    # If a .hip file fails after including <hip/hip_runtime.h>, report the real error
    # (never clobber it with a trailing no-shim retry saying 'hip/hip_runtime.h' not found).
    bad_hip = tmp_path / "missing_sym.hip"
    bad_hip.write_text(
        "#include <hip/hip_runtime.h>\n"
        "__global__ void bad_k() { __totally_unknown_hip_symbol__(); }\n"
    )
    ok_bad, _arch_bad, err_bad = tc_cli.compile_hip_to_asm(str(bad_hip), str(tmp_path / "bad.s"), arch="gfx942", compiler="clang")
    assert not ok_bad
    assert "__totally_unknown_hip_symbol__" in err_bad
    assert "hip/hip_runtime.h" not in err_bad


def test_compiler_lowered_ownership_tagging_and_user_only_filter(tmp_path: Path) -> None:
    # 1. Create a fake autotuned Triton Python kernel with tl.sum() on line 5
    py_src = tmp_path / "triton_reduce.py"
    py_src.write_text(
        "@triton.autotune(configs=[], key=['N'])\n"
        "@triton.jit\n"
        "def reduce_k(x_ptr):\n"
        "    x = tl.load(x_ptr)\n"
        "    y = tl.sum(x, axis=0)\n"
    )
    triton_ptx = tmp_path / "triton_lowered.ptx"
    triton_ptx.write_text(
        CONFLICT_PTX.replace('demo_kernel.cu', str(py_src)).replace('.loc 1 42 5', '.loc 1 5 5')
    )
    user_ptx = tmp_path / "user_cuda.ptx"
    user_ptx.write_text(CONFLICT_PTX)

    # Default audit tags Triton .py site as compiler-lowered and .cu site as user-layout
    j_triton = tmp_path / "triton.json"
    r1 = subprocess.run(
        [PY, "-m", "tilecert", "audit", str(triton_ptx), "--arch", "sm_90a", "--json", str(j_triton)],
        text=True, capture_output=True, check=True,
    )
    assert "[compiler-lowered: triton-reduce-lowering+autotuned]" in r1.stdout
    assert "compiler_lowered=2" in r1.stdout
    doc = json.loads(j_triton.read_text())
    k0 = doc["files"][0]["kernels"][0]
    assert k0["compiler_lowered_conflicts"] == 2
    assert k0["user_layout_conflicts"] == 0
    bad_sites = [s for s in k0["smem_site_reports"] if not s.get("bank_conflict_free", True)]
    assert all(s["ownership"] == "compiler-lowered" for s in bad_sites)
    assert all(s["ownership_reason"] == "triton-reduce-lowering+autotuned" for s in bad_sites)

    # --user-only omits compiler-lowered conflicts so --fail-on-conflict passes on Triton lowering
    r2 = subprocess.run(
        [PY, "-m", "tilecert", "audit", str(triton_ptx), "--arch", "sm_90a", "--user-only", "--fail-on-conflict"],
        text=True, capture_output=True,
    )
    assert r2.returncode == 0, r2.stdout + r2.stderr
    assert "conflicts=0" in r2.stdout

    # --user-only still catches and fails on explicit user CUDA (.cu) conflicts
    j_user = tmp_path / "user.json"
    r3 = subprocess.run(
        [PY, "-m", "tilecert", "audit", str(user_ptx), "--arch", "sm_90a", "--user-only", "--fail-on-conflict", "--json", str(j_user)],
        text=True, capture_output=True,
    )
    assert r3.returncode == 1, r3.stdout + r3.stderr
    uk0 = json.loads(j_user.read_text())["files"][0]["kernels"][0]
    assert uk0["user_layout_conflicts"] == 2
    assert uk0["compiler_lowered_conflicts"] == 0


def test_stripped_binary_and_cdna4_triton_lowering_attribution(tmp_path: Path) -> None:
    import tilecert.cli as tc_cli

    # 1. Stripped PTX with TorchInductor kernel prefix (no .py DWARF info)
    inductor_ptx = tmp_path / "inductor_stripped.ptx"
    inductor_ptx.write_text(
        CONFLICT_PTX.replace("stride128_conflict", "triton_red_fused_sum_0")
        .replace('.file 1 "demo_kernel.cu"\n', "")
        .replace(".loc 1 42 5\n", "")
    )
    j_ind = tmp_path / "ind.json"
    r_ind = subprocess.run(
        [PY, "-m", "tilecert", "audit", str(inductor_ptx), "--arch", "sm_90a", "--json", str(j_ind)],
        text=True, capture_output=True, check=True,
    )
    assert "[compiler-lowered: torchinductor-triton-lowering]" in r_ind.stdout
    ik0 = json.loads(j_ind.read_text())["files"][0]["kernels"][0]
    assert ik0["compiler_lowered_conflicts"] == 2
    assert ik0["user_layout_conflicts"] == 0

    # 2. Stripped PTX with sibling Triton cache .ttgir file (no .py DWARF, arbitrary kernel name)
    cache_dir = tmp_path / "triton_cache"
    cache_dir.mkdir()
    (cache_dir / "solve_tril.ttgir").write_text("// stub triton ttgir\n")
    cache_ptx = cache_dir / "solve_tril.ptx"
    cache_ptx.write_text(
        CONFLICT_PTX.replace('.file 1 "demo_kernel.cu"\n', "").replace(".loc 1 42 5\n", "")
    )
    j_cache = tmp_path / "cache.json"
    r_cache = subprocess.run(
        [PY, "-m", "tilecert", "audit", str(cache_ptx), "--arch", "sm_90a", "--json", str(j_cache)],
        text=True, capture_output=True, check=True,
    )
    assert "[compiler-lowered: triton-binary-lowering]" in r_cache.stdout
    ck0 = json.loads(j_cache.read_text())["files"][0]["kernels"][0]
    assert ck0["compiler_lowered_conflicts"] == 2

    # 3. CDNA4 (gfx950) 2-way <=32-bit Triton LDS conflict gets explicit triton-cdna4-32bank-lowering tag,
    #    while b128 or user-layout HIP kernels do NOT.
    cdna4_doc = {
        "kernels": [
            {
                "name": "solve_tril_16x16_kernel",
                "arch": "cdna4",
                "lds_site_reports": [
                    {"pc": 10, "opcode": "ds_read_b32", "bank_conflict_free": False, "max_way": 2},
                    {"pc": 15, "opcode": "ds_read2st64_b32", "bank_conflict_free": False, "max_way": 2},
                    {"pc": 20, "opcode": "ds_read_b128", "bank_conflict_free": False, "max_way": 2},
                ],
            }
        ]
    }
    tc_cli._annotate_ownership("audit-amdgpu", cdna4_doc, artifact_provenance="triton-binary-lowering")
    r0, r_st64, r1 = cdna4_doc["kernels"][0]["lds_site_reports"]
    assert r0["ownership"] == "compiler-lowered"
    assert r0["ownership_reason"] == "triton-cdna4-32bank-lowering"
    assert r_st64["ownership"] == "compiler-lowered"
    assert r_st64["ownership_reason"] == "triton-cdna4-32bank-lowering"
    assert r1["ownership"] == "compiler-lowered"
    assert r1["ownership_reason"] == "triton-binary-lowering"

    # Control: user HIP kernel on CDNA4 with 2-way ds_read_b32 stays user-layout
    hip_doc = {
        "kernels": [
            {
                "name": "my_hip_kernel",
                "arch": "cdna4",
                "lds_site_reports": [
                    {"pc": 10, "opcode": "ds_read_b32", "bank_conflict_free": False, "max_way": 2},
                ],
            }
        ]
    }
    tc_cli._annotate_ownership("audit-amdgpu", hip_doc, artifact_provenance=None)
    assert hip_doc["kernels"][0]["lds_site_reports"][0]["ownership"] == "user-layout"
    assert "ownership_reason" not in hip_doc["kernels"][0]["lds_site_reports"][0]
