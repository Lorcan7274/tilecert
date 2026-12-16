#!/usr/bin/env python3
"""Build a self-contained platform-tagged TileCert wheel bundling `tilecert-lean`.

Produces a PEP 427 wheel (e.g. `tilecert-0.3.0-py3-none-manylinux_2_17_x86_64.whl`)
with zero external build dependencies beyond the Python standard library.
"""

from __future__ import annotations

import argparse
import base64
import hashlib
import os
import re
import subprocess
import sys
import zipfile
from pathlib import Path
from typing import Dict, List, Tuple

try:
    import tomllib  # type: ignore[import-not-found]
except ModuleNotFoundError:  # Python 3.10 fallback
    tomllib = None  # type: ignore[assignment]

REPO_ROOT = Path(__file__).resolve().parent.parent


def _sha256_record(data: bytes) -> str:
    digest = hashlib.sha256(data).digest()
    return "sha256=" + base64.urlsafe_b64encode(digest).rstrip(b"=").decode("ascii")


def _max_glibc_version(binary: Path) -> Tuple[int, int] | None:
    try:
        out = subprocess.run(
            ["objdump", "-T", str(binary)],
            capture_output=True,
            text=True,
            check=False,
        ).stdout
    except FileNotFoundError:
        return None
    vers = [(int(a), int(b)) for a, b in re.findall(r"GLIBC_(\d+)\.(\d+)", out)]
    return max(vers) if vers else None


def _load_project_meta(pyproject_path: Path) -> Dict[str, object]:
    text = pyproject_path.read_text(encoding="utf-8")
    if tomllib is not None:
        return tomllib.loads(text)["project"]
    # Minimal stdlib fallback for Python 3.10 (parses [project], [project.urls], [project.scripts])
    import ast
    section = ""
    proj: Dict[str, object] = {"urls": {}, "scripts": {}, "classifiers": [], "keywords": [], "dependencies": []}
    lines = text.splitlines()
    i = 0
    while i < len(lines):
        raw = lines[i].strip()
        i += 1
        if not raw or raw.startswith("#"):
            continue
        if raw.startswith("[") and raw.endswith("]"):
            section = raw[1:-1].strip()
            continue
        if "=" not in raw or not section.startswith("project"):
            continue
        k, v = [p.strip() for p in raw.split("=", 1)]
        while v.count("[") > v.count("]") and i < len(lines):
            v += " " + lines[i].strip()
            i += 1
        try:
            val = ast.literal_eval(v)
        except Exception:
            continue
        if section == "project":
            proj[k] = val
        elif section == "project.urls":
            proj["urls"][k] = val  # type: ignore[index]
        elif section == "project.scripts":
            proj["scripts"][k] = val  # type: ignore[index]
    return proj


def _build_metadata(proj: dict, readme_text: str) -> str:
    lines = [
        "Metadata-Version: 2.1",
        f"Name: {proj['name']}",
        f"Version: {proj['version']}",
        f"Summary: {proj['description']}",
        "License: MIT",
    ]
    for label, url in proj.get("urls", {}).items():
        lines.append(f"Project-URL: {label}, {url}")
    if proj.get("keywords"):
        lines.append(f"Keywords: {','.join(proj['keywords'])}")
    for clf in proj.get("classifiers", []):
        lines.append(f"Classifier: {clf}")
    if proj.get("requires-python"):
        lines.append(f"Requires-Python: {proj['requires-python']}")
    lines.append("Description-Content-Type: text/markdown")
    for dep in proj.get("dependencies", []):
        lines.append(f"Requires-Dist: {dep}")
    lines.append("")
    lines.append(readme_text)
    return "\n".join(lines) + ("\n" if not readme_text.endswith("\n") else "")


def build_wheel(binary: Path, out_dir: Path, plat_tag: str, check_glibc: bool = True) -> Path:
    if not binary.is_file():
        raise FileNotFoundError(f"tilecert-lean binary not found: {binary}")
    if check_glibc:
        m_ml = re.search(r"manylinux_(\d+)_(\d+)", plat_tag)
        if m_ml:
            ceil_ver = (int(m_ml.group(1)), int(m_ml.group(2)))
            max_ver = _max_glibc_version(binary)
            if max_ver is not None and max_ver > ceil_ver:
                raise RuntimeError(
                    f"Binary {binary} requires GLIBC_{max_ver[0]}.{max_ver[1]}, exceeding {plat_tag}"
                )

    proj = _load_project_meta(REPO_ROOT / "pyproject.toml")
    name = proj["name"]
    version = proj["version"]
    dist_info = f"{name}-{version}.dist-info"

    out_dir.mkdir(parents=True, exist_ok=True)
    wheel_path = out_dir / f"{name}-{version}-py3-none-{plat_tag}.whl"

    records: List[Tuple[str, str, int]] = []

    def add_bytes(zf: zipfile.ZipFile, arcname: str, data: bytes, mode: int = 0o644) -> None:
        zi = zipfile.ZipInfo(arcname, date_time=(2026, 1, 1, 0, 0, 0))
        zi.compress_type = zipfile.ZIP_DEFLATED
        zi.external_attr = (0o100000 | mode) << 16
        zf.writestr(zi, data)
        records.append((arcname, _sha256_record(data), len(data)))

    pkg_dir = REPO_ROOT / "python" / "tilecert"
    py_files = sorted(p for p in pkg_dir.rglob("*.py") if "__pycache__" not in p.parts)

    with zipfile.ZipFile(wheel_path, "w", compression=zipfile.ZIP_DEFLATED) as zf:
        for pyf in py_files:
            rel = pyf.relative_to(REPO_ROOT / "python").as_posix()
            add_bytes(zf, rel, pyf.read_bytes(), mode=0o644)

        # Bundle native tilecert-lean binary with 0755 executable permissions
        add_bytes(zf, "tilecert/bin/tilecert-lean", binary.read_bytes(), mode=0o755)

        readme_text = (REPO_ROOT / "README.md").read_text(encoding="utf-8")
        add_bytes(zf, f"{dist_info}/METADATA", _build_metadata(proj, readme_text).encode("utf-8"))

        wheel_meta = "\n".join([
            "Wheel-Version: 1.0",
            "Generator: tilecert-build-wheel",
            "Root-Is-Purelib: false",
            f"Tag: py3-none-{plat_tag}",
            "",
        ])
        add_bytes(zf, f"{dist_info}/WHEEL", wheel_meta.encode("utf-8"))

        scripts = proj.get("scripts", {})
        ep_lines = ["[console_scripts]"] + [f"{k} = {v}" for k, v in scripts.items()] + [""]
        add_bytes(zf, f"{dist_info}/entry_points.txt", "\n".join(ep_lines).encode("utf-8"))

        lic = REPO_ROOT / "LICENSE"
        if lic.is_file():
            add_bytes(zf, f"{dist_info}/LICENSE", lic.read_bytes())

        rec_lines = [f"{path},{h},{sz}" for path, h, sz in records]
        rec_lines.append(f"{dist_info}/RECORD,,")
        rec_bytes = ("\n".join(rec_lines) + "\n").encode("utf-8")
        zi = zipfile.ZipInfo(f"{dist_info}/RECORD", date_time=(2026, 1, 1, 0, 0, 0))
        zi.compress_type = zipfile.ZIP_DEFLATED
        zi.external_attr = (0o100644) << 16
        zf.writestr(zi, rec_bytes)

    return wheel_path


def main(argv: List[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Build platform-tagged TileCert wheel with bundled tilecert-lean.")
    ap.add_argument(
        "--binary",
        type=Path,
        default=REPO_ROOT / ".lake" / "build" / "bin" / "tilecert-lean",
        help="Path to compiled tilecert-lean executable",
    )
    ap.add_argument(
        "--out-dir",
        type=Path,
        default=REPO_ROOT / "dist" / "release",
        help="Output directory for the built .whl",
    )
    ap.add_argument(
        "--plat-tag",
        default="manylinux_2_17_x86_64",
        help="PEP 425 platform tag (default: manylinux_2_17_x86_64)",
    )
    ap.add_argument(
        "--no-glibc-check",
        action="store_true",
        help="Skip objdump GLIBC symbol ceiling verification",
    )
    args = ap.parse_args(argv)
    whl = build_wheel(args.binary, args.out_dir, args.plat_tag, check_glibc=not args.no_glibc_check)
    print(f"Built wheel: {whl} ({os.path.getsize(whl) / (1024 * 1024):.1f} MiB)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
