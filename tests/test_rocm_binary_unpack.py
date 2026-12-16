"""Tests for zero-GPU prebuilt ROCm binary unpacking (.hsaco, .co, .so HIP fatbin & CCOB)."""

from __future__ import annotations

import json
import os
import stat
import struct
import subprocess
import sys
import zlib
from pathlib import Path

from tilecert import cli as tc_cli

TILECERT_CLI = [sys.executable, "-m", "tilecert.cli"]


def _make_fake_amdgpu_elf(ef_mach: int = 0x4E, payload_tag: bytes = b"TEST") -> bytes:
    """Build a minimal 64-bit little-endian EM_AMDGPU ELF header + tag bytes."""
    buf = bytearray(64 + len(payload_tag))
    buf[0:4] = b"\x7fELF"
    buf[4] = 2  # ELFCLASS64
    buf[5] = 1  # ELFDATA2LSB
    buf[6] = 1  # EV_CURRENT
    struct.pack_into("<H", buf, 16, 3)  # ET_DYN
    struct.pack_into("<H", buf, 18, 224)  # EM_AMDGPU
    struct.pack_into("<I", buf, 48, ef_mach)  # e_flags (EF_AMDGPU_MACH)
    buf[64:] = payload_tag
    return bytes(buf)


def _make_offload_bundle(entries: list[tuple[str, bytes]]) -> bytes:
    """Build a valid uncompressed `__CLANG_OFFLOAD_BUNDLE__` binary."""
    magic = b"__CLANG_OFFLOAD_BUNDLE__"
    hdr_size = 24 + 8 + sum(24 + len(tr.encode("ascii")) for tr, _ in entries)
    header = bytearray(magic)
    header += struct.pack("<Q", len(entries))
    cur_off = hdr_size
    payloads = bytearray()
    for tr, data in entries:
        tb = tr.encode("ascii")
        header += struct.pack("<QQQ", cur_off, len(data), len(tb))
        header += tb
        payloads += data
        cur_off += len(data)
    return bytes(header + payloads)


def _make_ccob(bundle: bytes, version: int = 2) -> bytes:
    """Wrap an uncompressed offload bundle in an LLVM `CCOB` zlib-compressed container."""
    comp = zlib.compress(bundle)
    if version == 2:
        total_sz = 24 + len(comp)
        hdr = struct.pack("<4sHHIIQ", b"CCOB", 2, 0, total_sz, len(bundle), 0x123456789ABCDEF0)
    elif version == 3:
        total_sz = 32 + len(comp)
        hdr = struct.pack("<4sHHQQQ", b"CCOB", 3, 0, total_sz, len(bundle), 0x123456789ABCDEF0)
    else:
        raise ValueError(version)
    return hdr + comp


def test_detect_amdgpu_elf_arch():
    assert tc_cli._detect_amdgpu_elf_arch(_make_fake_amdgpu_elf(0x4E)) == "gfx942"
    assert tc_cli._detect_amdgpu_elf_arch(_make_fake_amdgpu_elf(0x4F)) == "gfx950"
    assert tc_cli._detect_amdgpu_elf_arch(_make_fake_amdgpu_elf(0x3F)) == "gfx90a"
    # x86_64 ELF (e_machine = 62) must NOT be detected as AMDGPU
    x86 = bytearray(_make_fake_amdgpu_elf(0x4E))
    struct.pack_into("<H", x86, 18, 62)
    assert tc_cli._detect_amdgpu_elf_arch(bytes(x86)) is None


def test_extract_uncompressed_hip_fatbin_so_and_arch_selection(tmp_path: Path):
    elf_90a = _make_fake_amdgpu_elf(0x3F, b"K90A")
    elf_942 = _make_fake_amdgpu_elf(0x4E, b"K942")
    elf_950 = _make_fake_amdgpu_elf(0x4F, b"K950")
    bundle = _make_offload_bundle([
        ("host-x86_64-unknown-linux-gnu", b"HOST_DUMMY" * 16),
        ("hipv4-amdgcn-amd-amdhsa--gfx90a", elf_90a),
        ("hipv4-amdgcn-amd-amdhsa--gfx942:sramecc+:xnack-", elf_942),
        ("hipv4-amdgcn-amd-amdhsa--gfx950", elf_950),
    ])
    fake_so = tmp_path / "libfake_hip.so"
    fake_so.write_bytes(b"\x7fELF" + b"\x00" * 60 + b".hip_fatbin\x00" + bundle + b"\x00" * 16)

    assert tc_cli._is_rocm_binary(str(fake_so)) is True

    # Auto arch prefers CDNA3 gfx942
    out_auto = tmp_path / "out_auto"
    out_auto.mkdir()
    cos_auto, err = tc_cli._extract_hip_code_objects(str(fake_so), str(out_auto), 0, arch="auto")
    assert err is None
    assert len(cos_auto) == 1
    assert cos_auto[0][1] == "gfx942"
    assert Path(cos_auto[0][0]).read_bytes() == elf_942

    # Explicit cdna4 selects gfx950
    out_c4 = tmp_path / "out_c4"
    out_c4.mkdir()
    cos_c4, err = tc_cli._extract_hip_code_objects(str(fake_so), str(out_c4), 1, arch="cdna4")
    assert err is None
    assert len(cos_c4) == 1
    assert cos_c4[0][1] == "gfx950"
    assert Path(cos_c4[0][0]).read_bytes() == elf_950


def test_extract_ccob_v2_and_v3_deduplicated(tmp_path: Path):
    elf_942 = _make_fake_amdgpu_elf(0x4E, b"CCOB_PAYLOAD")
    bundle = _make_offload_bundle([("hipv4-amdgcn-amd-amdhsa--gfx942", elf_942)])
    ccob_v2 = _make_ccob(bundle, version=2)
    ccob_v3 = _make_ccob(bundle, version=3)

    # Embed both v2 and v3 carrying the same code object: must extract and deduplicate to 1
    fake_so = tmp_path / "libccob_hip.so"
    fake_so.write_bytes(b"\x7fELF" + b"\x00" * 60 + ccob_v2 + b"\x00" * 32 + ccob_v3)

    assert tc_cli._is_rocm_binary(str(fake_so)) is True
    out_dir = tmp_path / "out"
    out_dir.mkdir()
    cos, err = tc_cli._extract_hip_code_objects(str(fake_so), str(out_dir), 0, arch="auto")
    assert err is None
    assert len(cos) == 1
    assert cos[0][1] == "gfx942"
    assert Path(cos[0][0]).read_bytes() == elf_942

    # Plain non-ROCm x86 ELF is NOT flagged as ROCm
    plain_so = tmp_path / "libplain.so"
    x86 = bytearray(128)
    x86[0:4] = b"\x7fELF"
    struct.pack_into("<H", x86, 18, 62)
    plain_so.write_bytes(bytes(x86))
    assert tc_cli._is_rocm_binary(str(plain_so)) is False


def test_end_to_end_audit_rocm_ccob_so_via_llvm_objdump(tmp_path: Path):
    """End-to-end `tilecert audit libdemo_hip.so --json` unpacks CCOB -> llvm-objdump -> audit-amdgpu."""
    elf_942 = _make_fake_amdgpu_elf(0x4E, b"DEMO_ROCM_KERNEL")
    bundle = _make_offload_bundle([("hipv4-amdgcn-amd-amdhsa--gfx942", elf_942)])
    fake_so = tmp_path / "libdemo_hip.so"
    fake_so.write_bytes(b"\x7fELF" + b"\x00" * 60 + _make_ccob(bundle, version=2))

    # Minimal fake llvm-objdump emitting real CDNA3 llvm-objdump -d format with a loop spill + LDS bank conflict
    fake_objdump = tmp_path / "fake-llvm-objdump"
    fake_objdump.write_text(
        """#!/bin/sh
cat <<'EOF'
demo.hsaco:	file format elf64-amdgpu

Disassembly of section .text:

0000000000001000 <demo_rocm_wheel_kernel>:
	v_lshlrev_b32_e32 v1, 7, v0                        // 000000001000: 34020087
	ds_read_b32 v2, v1                                 // 000000001004: D8D80000 02000001
	scratch_load_dword v3, off, s32 offset:16          // 00000000100C: DC500010 037F0020
	scratch_store_dword off, v3, s32 offset:16         // 000000001014: DC700010 007F0320
	s_cbranch_scc0 65529                               // 00000000101C: BF84FFF9
	s_endpgm                                           // 000000001020: BF810000
EOF
""",
        encoding="utf-8",
    )
    fake_objdump.chmod(fake_objdump.stat().st_mode | stat.S_IXUSR)

    env = dict(os.environ)
    env["TILECERT_LLVM_OBJDUMP"] = str(fake_objdump)
    out_json = tmp_path / "audit.json"
    r = subprocess.run(
        [*TILECERT_CLI, "audit", str(fake_so), "--json", str(out_json)],
        capture_output=True,
        text=True,
        env=env,
        check=False,
    )
    assert r.returncode == 1, r.stdout + r.stderr
    assert "FIX: Swizzle<5,2,5>" in r.stdout
    doc = json.loads(out_json.read_text(encoding="utf-8"))
    kernels = doc["files"][0]["kernels"]
    assert len(kernels) == 1
    k = kernels[0]
    assert k["name"] == "demo_rocm_wheel_kernel"
    assert k["lds_sites_bank_conflicts"] >= 1
    assert k["scratch_load_ops"] == 1
    assert k["scratch_store_ops"] == 1
    assert k["scratch_hot_ops"] == 2


def test_direct_hsaco_cdna4_auto_arch_and_tab_objdump(tmp_path: Path):
    """Standalone `.hsaco` with `EF_AMDGPU_MACH = 0x4f` auto-selects CDNA4 (`gfx950`) and handles tab-prefixed objdump."""
    hsaco = tmp_path / "kernel_cdna4.hsaco"
    hsaco.write_bytes(_make_fake_amdgpu_elf(0x4F, b"CDNA4_DIRECT"))

    fake_objdump = tmp_path / "fake-llvm-objdump-c4"
    fake_objdump.write_text(
        """#!/bin/sh
cat <<'EOF'
kernel_cdna4.hsaco:	file format elf64-amdgpu

Disassembly of section .text:

0000000000002000 <cdna4_clean_kernel>:
  2000:	v_lshlrev_b32_e32 v1, 2, v0                        // 000000002000: 34020082
  2004:	ds_read_b32 v2, v1                                 // 000000002004: D8D80000 02000001
  200C:	s_endpgm                                           // 00000000200C: BF810000
EOF
""",
        encoding="utf-8",
    )
    fake_objdump.chmod(fake_objdump.stat().st_mode | stat.S_IXUSR)

    env = dict(os.environ)
    env["TILECERT_LLVM_OBJDUMP"] = str(fake_objdump)
    out_json = tmp_path / "c4.json"
    r = subprocess.run(
        [*TILECERT_CLI, "audit-binary", str(hsaco), "--json", str(out_json)],
        capture_output=True,
        text=True,
        env=env,
        check=False,
    )
    assert r.returncode == 0, r.stdout + r.stderr
    doc = json.loads(out_json.read_text(encoding="utf-8"))
    k = doc[0] if isinstance(doc, list) else doc["files"][0]["kernels"][0]
    assert k["name"] == "cdna4_clean_kernel"
    assert k["arch"] == "cdna4"
    assert k["lds_sites_total"] == 1
    assert k["lds_sites_verified_bcf"] == 1
    assert k["lds_sites_bank_conflicts"] == 0
