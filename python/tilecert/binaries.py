"""Binary unpacking & disassembly for NVIDIA (.cubin/.fatbin/.so/.o/.a) and AMD (.hsaco/.co/.so)."""

from __future__ import annotations

import hashlib
import io
import mmap
import os
import re
import shutil
import struct
import subprocess
import zlib
from pathlib import Path
from typing import Dict, List, Optional, Tuple

from tilecert.toolchain import (
    _cuobjdump_candidates,
    _detect_ptx_arch,
    _disassemble_binary_to_sass as _disassemble_binary_to_sass,
    _find_tool,
    _llvm_objdump_candidates,
    _normalize_rocm_arch as _normalize_rocm_arch,
    _nvdisasm_candidates,
)

NVIDIA_BIN_EXTS = (".cubin", ".fatbin", ".o", ".so", ".a")
AMD_BIN_EXTS = (".hsaco", ".co")


def parse_sass_smem_ops(sass_text: str) -> Dict[str, Dict[str, int]]:
    """Parse `cuobjdump --dump-sass` or `nvdisasm` output into per-kernel SMEM op histograms.
    Distinguishes scalar (`LDS.32`/`STS.32`) vs vectorized (`LDS.64`/`LDS.128`/`STS.64`/`STS.128`)
    and matrix (`LDSM`/`STSM`) instructions to catch `ptxas` vectorization/fusion regressions."""
    kernels: Dict[str, Dict[str, int]] = {}
    cur_kernel: Optional[str] = None

    def ensure_kernel(name: str) -> Dict[str, int]:
        if name not in kernels:
            kernels[name] = {
                "lds_8": 0, "lds_16": 0, "lds_32": 0, "lds_64": 0, "lds_128": 0,
                "sts_8": 0, "sts_16": 0, "sts_32": 0, "sts_64": 0, "sts_128": 0,
                "ldsm": 0, "stsm": 0, "total": 0,
            }
        return kernels[name]

    fn_re = re.compile(r"^\s*Function\s*:\s*(\S+)")
    glob_re = re.compile(r"^\s*\.global\s+(\S+)")
    lbl_re = re.compile(r"^([A-Za-z_][A-Za-z0-9_.$]*):\s*$")
    inst_re = re.compile(r"^\s*(?:/\*[0-9a-fA-F]+\*/\s*)?(?:@!?[A-Za-z0-9_]+\s+)?([A-Z][A-Z0-9_.]+)\b")

    for ln in sass_text.splitlines():
        m = fn_re.match(ln)
        if m:
            cur_kernel = m.group(1)
            ensure_kernel(cur_kernel)
            continue
        m = glob_re.match(ln)
        if m:
            cur_kernel = m.group(1)
            ensure_kernel(cur_kernel)
            continue
        m = lbl_re.match(ln)
        if m and not m.group(1).startswith((".L", "BB")):
            cur_kernel = m.group(1)
            ensure_kernel(cur_kernel)
            continue
        m = inst_re.match(ln)
        if not m:
            continue
        op = m.group(1)
        parts = op.split(".")
        base = parts[0]
        mods = set(parts[1:])
        key: Optional[str] = None
        if base == "LDSM":
            key = "ldsm"
        elif base == "STSM":
            key = "stsm"
        elif base == "LDS":
            if "128" in mods or "U128" in mods:
                key = "lds_128"
            elif "64" in mods or "U64" in mods:
                key = "lds_64"
            elif "16" in mods or "U16" in mods or "S16" in mods:
                key = "lds_16"
            elif "8" in mods or "U8" in mods or "S8" in mods:
                key = "lds_8"
            else:
                key = "lds_32"
        elif base == "STS":
            if "128" in mods or "U128" in mods:
                key = "sts_128"
            elif "64" in mods or "U64" in mods:
                key = "sts_64"
            elif "16" in mods or "U16" in mods or "S16" in mods:
                key = "sts_16"
            elif "8" in mods or "U8" in mods or "S8" in mods:
                key = "sts_8"
            else:
                key = "sts_32"
        if key is not None:
            kn = cur_kernel or "<sass>"
            d = ensure_kernel(kn)
            d[key] += 1
            d["total"] += 1
    return kernels


def _extract_sass_smem_ops(fpath: str) -> Optional[Dict[str, Dict[str, int]]]:
    """Disassemble an NVIDIA binary (`.cubin`/`.o`/`.so`) via `cuobjdump --dump-sass` or `nvdisasm`."""
    cuobjdump = _find_tool("TILECERT_CUOBJDUMP", _cuobjdump_candidates())
    if cuobjdump:
        r = subprocess.run([cuobjdump, "--dump-sass", fpath], text=True, capture_output=True)
        if r.returncode == 0 and r.stdout.strip():
            parsed = parse_sass_smem_ops(r.stdout)
            if parsed:
                return parsed
    nvdisasm = _find_tool("TILECERT_NVDISASM", _nvdisasm_candidates())
    if nvdisasm and fpath.lower().endswith(".cubin"):
        r = subprocess.run([nvdisasm, fpath], text=True, capture_output=True)
        if r.returncode == 0 and r.stdout.strip():
            parsed = parse_sass_smem_ops(r.stdout)
            if parsed:
                return parsed
    return None


def _split_cuobjdump_ptx(dump_text: str) -> List[Tuple[str, str]]:
    sections: List[Tuple[str, str]] = []
    cur: List[str] = []
    in_ptx = False
    for ln in dump_text.splitlines():
        if re.match(r"^\s*\.version\s+\d+\.\d+", ln):
            if in_ptx and cur:
                txt = "\n".join(cur)
                sections.append((_detect_ptx_arch(txt), txt))
            cur = [ln]
            in_ptx = True
        elif in_ptx:
            if ln.startswith(("Fatbin ", "=====")):
                txt = "\n".join(cur)
                sections.append((_detect_ptx_arch(txt), txt))
                cur = []
                in_ptx = False
            else:
                cur.append(ln)
    if in_ptx and cur:
        txt = "\n".join(cur)
        sections.append((_detect_ptx_arch(txt), txt))
    return sections


_AMDGPU_EF_MACH_TO_GFX: Dict[int, str] = {
    0x28: "gfx900",
    0x2C: "gfx906",
    0x3C: "gfx908",
    0x3F: "gfx90a",
    0x4C: "gfx940",
    0x4D: "gfx941",
    0x4E: "gfx942",
    0x4F: "gfx950",
    0x36: "gfx1030",
    0x46: "gfx1100",
    0x47: "gfx1101",
    0x48: "gfx1102",
    0x4A: "gfx1103",
    0x44: "gfx1200",
    0x45: "gfx1201",
}

_CLANG_OFFLOAD_MAGIC = b"__CLANG_OFFLOAD_BUNDLE__"
_CCOB_MAGIC = b"CCOB"



def _detect_amdgpu_elf_arch(data: bytes | memoryview) -> Optional[str]:
    """Return canonical `gfx*` arch if `data` is an AMDGPU ELF (`EM_AMDGPU == 224`), else `None`."""
    if len(data) < 52 or bytes(data[:4]) != b"\x7fELF":
        return None
    ei_class = data[4]
    e_machine = struct.unpack_from("<H", data, 18)[0]
    if e_machine != 224:  # EM_AMDGPU
        return None
    e_flags_off = 48 if ei_class == 2 else 36
    if len(data) >= e_flags_off + 4:
        e_flags = struct.unpack_from("<I", data, e_flags_off)[0]
        return _AMDGPU_EF_MACH_TO_GFX.get(e_flags & 0xFF, "gfx942")
    return "gfx942"


def _extract_gfx_from_triple(triple: str) -> Optional[str]:
    m = re.search(r"(gfx[0-9a-z]+)", triple.lower())
    return m.group(1) if m else None


def _parse_clang_offload_bundle(buf: bytes | memoryview) -> List[Tuple[str, bytes]]:
    """Parse an uncompressed `__CLANG_OFFLOAD_BUNDLE__` buffer into `[(gfx_arch, hsaco_bytes), ...]`."""
    n = len(buf)
    if n < 32 or bytes(buf[:24]) != _CLANG_OFFLOAD_MAGIC:
        return []
    num_bundles = struct.unpack_from("<Q", buf, 24)[0]
    if num_bundles == 0 or num_bundles > 1024:
        return []
    cur = 32
    entries: List[Tuple[str, int, int]] = []
    for _ in range(num_bundles):
        if cur + 24 > n:
            return []
        off, sz, tlen = struct.unpack_from("<QQQ", buf, cur)
        cur += 24
        if tlen > 4096 or cur + tlen > n:
            return []
        triple = bytes(buf[cur : cur + tlen]).decode("ascii", errors="ignore")
        cur += tlen
        entries.append((triple, off, sz))
    out: List[Tuple[str, bytes]] = []
    for triple, off, sz in entries:
        if sz < 64 or off + sz > n:
            continue
        if "amdgcn" not in triple.lower() and "hip" not in triple.lower():
            continue
        payload = bytes(buf[off : off + sz])
        elf_arch = _detect_amdgpu_elf_arch(payload)
        if elf_arch is None:
            continue
        gfx = _extract_gfx_from_triple(triple) or elf_arch
        out.append((gfx, payload))
    return out


def _decompress_zstd(payload: bytes, max_output_size: int = 0) -> Optional[bytes]:
    try:
        import zstandard  # type: ignore

        dctx = zstandard.ZstdDecompressor()
        try:
            if max_output_size > 0:
                return dctx.decompress(payload, max_output_size=max_output_size)
            return dctx.decompress(payload)
        except Exception:
            with dctx.stream_reader(io.BytesIO(payload)) as reader:
                return reader.read()
    except ImportError:
        pass
    zstd_bin = shutil.which("zstd")
    if zstd_bin:
        r = subprocess.run([zstd_bin, "-dc"], input=payload, capture_output=True)
        if r.returncode == 0 and r.stdout:
            return r.stdout
    return None


def _decompress_ccob_at(mm: bytes | mmap.mmap, pos: int) -> Tuple[Optional[bytes], int]:
    """Decompress a single LLVM `CCOB` (v1/v2/v3) compressed offload bundle starting at `pos`.
    Returns `(uncompressed_bundle_bytes_or_None, next_scan_offset)`."""
    n = len(mm)
    if pos + 20 > n or mm[pos : pos + 4] != _CCOB_MAGIC:
        return None, pos + 4
    ver, method = struct.unpack_from("<HH", mm, pos + 4)
    if ver not in (1, 2, 3) or method not in (0, 1):
        return None, pos + 4
    if ver == 1:
        hdr_sz = 20
        uncomp_sz = struct.unpack_from("<I", mm, pos + 8)[0]
        total_sz = min(n - pos, max(uncomp_sz + 64, 4096))
    elif ver == 2:
        if pos + 24 > n:
            return None, pos + 4
        hdr_sz = 24
        total_sz, uncomp_sz = struct.unpack_from("<II", mm, pos + 8)
    else:  # ver == 3
        if pos + 32 > n:
            return None, pos + 4
        hdr_sz = 32
        total_sz, uncomp_sz = struct.unpack_from("<QQ", mm, pos + 8)
    if total_sz <= hdr_sz or pos + total_sz > n or uncomp_sz == 0 or uncomp_sz > 512 * 1024 * 1024:
        return None, pos + 4
    comp = bytes(mm[pos + hdr_sz : pos + total_sz])
    raw: Optional[bytes] = None
    if method == 0:
        try:
            raw = zlib.decompress(comp)
        except Exception:
            raw = None
    elif method == 1:
        raw = _decompress_zstd(comp, max_output_size=uncomp_sz)
    if raw and raw.startswith(_CLANG_OFFLOAD_MAGIC):
        return raw, pos + total_sz
    return None, pos + 4


def _is_rocm_binary(fpath: str) -> bool:
    """Fast mmap-backed detection of AMDGPU `.hsaco`/`.co` ELFs or HIP fatbin `.so`/`.o`/`.a` binaries."""
    low = fpath.lower()
    if low.endswith(AMD_BIN_EXTS):
        return True
    try:
        st_size = os.path.getsize(fpath)
        if st_size < 52:
            return False
        with open(fpath, "rb") as f:
            hdr = f.read(64)
            if _detect_amdgpu_elf_arch(hdr) is not None:
                return True
            with mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as mm:
                if mm.find(b".hip_fatbin") != -1 or mm.find(_CLANG_OFFLOAD_MAGIC) != -1:
                    return True
                # Verify a real CCOB header (not accidental ASCII "CCOB")
                pos = 0
                while True:
                    idx = mm.find(_CCOB_MAGIC, pos)
                    if idx == -1 or idx + 24 > st_size:
                        return False
                    ver, method = struct.unpack_from("<HH", mm, idx + 4)
                    if ver in (1, 2, 3) and method in (0, 1):
                        if ver == 2 and idx + 28 <= st_size:
                            tot, uncomp = struct.unpack_from("<II", mm, idx + 8)
                            if 24 < tot <= st_size - idx and 0 < uncomp <= 512 * 1024 * 1024:
                                return True
                        elif ver == 3 and idx + 36 <= st_size:
                            tot, uncomp = struct.unpack_from("<QQ", mm, idx + 8)
                            if 32 < tot <= st_size - idx and 0 < uncomp <= 512 * 1024 * 1024:
                                return True
                        elif ver == 1:
                            return True
                    pos = idx + 4
    except OSError:
        return False


def _select_rocm_code_objects(
    objs: List[Tuple[str, bytes]], arch: str
) -> List[Tuple[str, bytes]]:
    """Filter extracted `(gfx_arch, hsaco_bytes)` pairs by requested `arch` (or CDNA3/CDNA4 priority for `auto`)."""
    if not objs:
        return []
    if arch != "auto":
        want = _normalize_rocm_arch(arch)
        matched = [(g, b) for g, b in objs if g == want]
        return matched if matched else [(want, b) for _, b in objs]
    # Auto-arch priority: prefer CDNA3 (`gfx942`) / CDNA4 (`gfx950`), then CDNA2 (`gfx90a`), then any `gfx9*`
    for pref in ("gfx942", "gfx950", "gfx90a", "gfx908"):
        matched = [(g, b) for g, b in objs if g == pref]
        if matched:
            return matched
    gfx9 = [(g, b) for g, b in objs if g.startswith("gfx9")]
    return gfx9 if gfx9 else objs


def _extract_hip_code_objects(
    fpath: str, tmpdir: str, idx: int, arch: str = "auto"
) -> Tuple[List[Tuple[str, str]], Optional[str]]:
    """Extract AMDGPU `.hsaco` ELF code objects from a `.hsaco`, `.co`, `.so`, `.o`, or `.a` binary.
    Handles direct `EM_AMDGPU` ELFs, uncompressed `__CLANG_OFFLOAD_BUNDLE__`, and `CCOB` (zlib/zstd) bundles.
    Returns `([(hsaco_path, eff_gfx_arch), ...], error_msg)`."""
    try:
        st_size = os.path.getsize(fpath)
    except OSError as e:
        return [], f"cannot read {fpath}: {e}"
    is_direct_ext = fpath.lower().endswith(AMD_BIN_EXTS)
    if st_size < 52:
        if is_direct_ext:
            eff = "gfx942" if arch == "auto" else _normalize_rocm_arch(arch)
            return [(fpath, eff)], None
        return [], f"{fpath} is too small to contain an AMDGPU code object"

    with open(fpath, "rb") as f:
        hdr = f.read(64)
        direct_arch = _detect_amdgpu_elf_arch(hdr)
        if direct_arch is not None:
            eff = direct_arch if arch == "auto" else _normalize_rocm_arch(arch)
            return [(fpath, eff)], None
        if is_direct_ext:
            eff = "gfx942" if arch == "auto" else _normalize_rocm_arch(arch)
            return [(fpath, eff)], None

        found: List[Tuple[str, bytes]] = []
        seen_hashes: set[bytes] = set()
        ccob_seen = 0
        ccob_ok = 0

        with mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as mm:
            # 1. Scan uncompressed `__CLANG_OFFLOAD_BUNDLE__` entries
            pos = 0
            while True:
                p0 = mm.find(_CLANG_OFFLOAD_MAGIC, pos)
                if p0 == -1:
                    break
                # Bound slice to next bundle or end of file (capped at 256 MiB for safety)
                next_p = mm.find(_CLANG_OFFLOAD_MAGIC, p0 + 24)
                end = min(st_size, next_p if next_p != -1 else st_size, p0 + 256 * 1024 * 1024)
                for g, payload in _parse_clang_offload_bundle(memoryview(mm)[p0:end]):
                    h = hashlib.sha256(payload).digest()
                    if h not in seen_hashes:
                        seen_hashes.add(h)
                        found.append((g, payload))
                pos = p0 + 24

            # 2. Scan compressed `CCOB` (v1/v2/v3, zlib/zstd) offload bundles
            pos = 0
            while True:
                p0 = mm.find(_CCOB_MAGIC, pos)
                if p0 == -1:
                    break
                raw_bundle, next_pos = _decompress_ccob_at(mm, p0)
                if raw_bundle is not None:
                    ccob_seen += 1
                    ccob_ok += 1
                    for g, payload in _parse_clang_offload_bundle(raw_bundle):
                        h = hashlib.sha256(payload).digest()
                        if h not in seen_hashes:
                            seen_hashes.add(h)
                            found.append((g, payload))
                else:
                    # Track if this looked like a valid zstd CCOB we lacked a decoder for
                    if p0 + 8 <= st_size:
                        ver, method = struct.unpack_from("<HH", mm, p0 + 4)
                        if ver in (1, 2, 3) and method == 1:
                            ccob_seen += 1
                pos = max(next_pos, p0 + 4)

    if not found:
        if ccob_seen > 0 and ccob_ok == 0:
            return [], f"found {ccob_seen} zstd-compressed CCOB HIP fatbin bundle(s) in {fpath}, but neither Python `zstandard` nor `zstd` CLI is installed"
        return [], f"no AMDGPU code objects found in {fpath}"

    selected = _select_rocm_code_objects(found, arch)
    out: List[Tuple[str, str]] = []
    stem = Path(fpath).stem
    for ci, (g, payload) in enumerate(selected):
        co_path = os.path.join(tmpdir, f"{idx}_{ci}_{stem}_{g}.hsaco")
        Path(co_path).write_bytes(payload)
        out.append((co_path, g))
    return out, None


def _unpack_binary(
    fpath: str, tmpdir: str, idx: int, arch: str, prefer_sass: bool = False
) -> Tuple[List[Tuple[str, str, str]], Optional[str]]:
    """Unpack `.cubin`/`.so`/`.o` via `cuobjdump`/`nvdisasm` or ROCm `.hsaco`/`.co`/`.so`/`.o` via `llvm-objdump`.
    Returns `(list of (subcmd, artifact_path, eff_arch), error_msg)`."""
    low = fpath.lower()
    want_rocm = (
        low.endswith(AMD_BIN_EXTS)
        or arch.strip().lower().startswith(("gfx", "cdna"))
        or (not prefer_sass and _is_rocm_binary(fpath))
    )
    if want_rocm:
        objdump = _find_tool("TILECERT_LLVM_OBJDUMP", _llvm_objdump_candidates())
        if not objdump:
            return [], f"llvm-objdump not found to disassemble {fpath}"
        code_objs, err = _extract_hip_code_objects(fpath, tmpdir, idx, arch=arch)
        if err or not code_objs:
            return [], err or f"no AMDGPU code objects extracted from {fpath}"
        out_rocm: List[Tuple[str, str, str]] = []
        stem = Path(fpath).stem
        for ci, (co_path, eff_gfx) in enumerate(code_objs):
            r = subprocess.run([objdump, "-d", co_path], text=True, capture_output=True)
            if r.returncode != 0 or not r.stdout.strip():
                continue
            out_s = os.path.join(tmpdir, f"{idx}_{ci}_{stem}_{eff_gfx}.s")
            Path(out_s).write_text(r.stdout)
            out_rocm.append(("audit-amdgpu", out_s, eff_gfx))
        if not out_rocm:
            return [], f"llvm-objdump produced no AMDGPU disassembly for {fpath}"
        return out_rocm, None

    if prefer_sass:
        out_sass = os.path.join(tmpdir, f"{idx}_{Path(fpath).stem}.sass")
        ok, err = _disassemble_binary_to_sass(fpath, out_sass)
        if not ok:
            return [], f"SASS disassembly failed on {fpath}: {err}"
        return [("audit-sass", out_sass, arch)], None

    cuobjdump = _find_tool("TILECERT_CUOBJDUMP", _cuobjdump_candidates())
    if not cuobjdump:
        return [], f"cuobjdump not found to unpack {fpath}"
    r = subprocess.run([cuobjdump, "--dump-ptx", fpath], text=True, capture_output=True)
    if r.returncode != 0:
        return [], f"cuobjdump failed on {fpath}: {r.stderr.strip()}"
    sections = _split_cuobjdump_ptx(r.stdout)
    out: List[Tuple[str, str, str]] = []
    for si, (sec_arch, sec_txt) in enumerate(sections):
        p = os.path.join(tmpdir, f"{idx}_{si}_{Path(fpath).stem}.ptx")
        Path(p).write_text(sec_txt)
        out.append(("audit-ptx", p, sec_arch if arch == "auto" else arch))
    # Fallback for stripped NVIDIA `.cubin`/`.so`/`.o` binaries with no embedded PTX:
    # disassemble directly to SASS and audit via `tilecert-lean audit-sass`.
    if not out:
        out_sass = os.path.join(tmpdir, f"{idx}_{Path(fpath).stem}.sass")
        ok, _ = _disassemble_binary_to_sass(fpath, out_sass)
        if ok:
            out.append(("audit-sass", out_sass, arch))
    return out, None
