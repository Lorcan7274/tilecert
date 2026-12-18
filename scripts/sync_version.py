#!/usr/bin/env python3
"""Single-source-of-truth version manager for TileCert.

The canonical version lives in `VERSION` at the repository root.
Static metadata files across Python, Lean 4, GitHub Actions, and docs mirror it:
  - pyproject.toml
  - python/tilecert/__init__.py
  - lakefile.toml
  - TileCertCLI.lean
  - action.yml
  - README.md

Usage:
  python3 scripts/sync_version.py --check        # fail if any mirror differs from VERSION
  python3 scripts/sync_version.py --set 0.5.1    # write VERSION and update all mirrors
  python3 scripts/sync_version.py                # sync all mirrors to current VERSION
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
VERSION_FILE = REPO_ROOT / "VERSION"
SEMVER_RE = re.compile(r"^\d+\.\d+\.\d+(?:-[0-9A-Za-z.-]+)?$")

# (relative_path, regex_with_group1_prefix_group2_ver_group3_suffix, expected_count)
TARGETS: list[tuple[str, re.Pattern[str], int]] = [
    (
        "pyproject.toml",
        re.compile(r'(?m)^(version\s*=\s*")([^"]+)(")$'),
        1,
    ),
    (
        "python/tilecert/__init__.py",
        re.compile(r'(?m)^(__version__\s*=\s*")([^"]+)(")$'),
        1,
    ),
    (
        "lakefile.toml",
        re.compile(r'(?m)^(version\s*=\s*")([^"]+)(")$'),
        1,
    ),
    (
        "TileCertCLI.lean",
        re.compile(r'(?m)^(private def tilecertVersion : String := ")([^"]+)(")$'),
        1,
    ),
    (
        "action.yml",
        re.compile(r"(?m)(default:\s*'v)([^']+)(')"),
        1,
    ),
    (
        "action.yml",
        re.compile(r"(?m)(e\.g\. v)(\d+\.\d+\.\d+)( or latest)"),
        1,
    ),
    (
        "action.yml",
        re.compile(r"(?m)(like 'v)(\d+\.\d+\.\d+)('\)\.)"),
        1,
    ),
    (
        "README.md",
        re.compile(r"(?m)^(\s*version\s*=\s*\{)([^}]+)(\},)$"),
        1,
    ),
]


def read_canonical_version() -> str:
    if not VERSION_FILE.is_file():
        raise SystemExit(f"ERROR: canonical version file missing: {VERSION_FILE}")
    ver = VERSION_FILE.read_text(encoding="utf-8").strip()
    if not SEMVER_RE.match(ver):
        raise SystemExit(f"ERROR: invalid semver in VERSION: {ver!r}")
    return ver


def check_or_sync(ver: str, *, write: bool) -> int:
    mismatches: list[str] = []
    # Group rules per file so multi-pattern files (e.g. action.yml) are read/written once.
    by_file: dict[str, list[tuple[re.Pattern[str], int]]] = {}
    for rel, pat, expected_n in TARGETS:
        by_file.setdefault(rel, []).append((pat, expected_n))

    for rel, rules in by_file.items():
        path = REPO_ROOT / rel
        if not path.is_file():
            mismatches.append(f"{rel}: file not found")
            continue
        text = path.read_text(encoding="utf-8")
        updated = text
        for pat, expected_n in rules:
            matches = list(pat.finditer(updated))
            if len(matches) != expected_n:
                mismatches.append(
                    f"{rel}: pattern {pat.pattern!r} matched {len(matches)} time(s), expected {expected_n}"
                )
                continue
            for m in matches:
                if m.group(2) != ver:
                    mismatches.append(f"{rel}: found {m.group(2)!r}, expected {ver!r}")
            if write:
                updated = pat.sub(lambda m: f"{m.group(1)}{ver}{m.group(3)}", updated)
        if write and updated != text:
            path.write_text(updated, encoding="utf-8")

    if write:
        print(f"Synced version {ver} across {len(by_file)} file(s).")
        return 0
    if mismatches:
        print(f"FAIL: version mismatch against VERSION ({ver}):", file=sys.stderr)
        for msg in mismatches:
            print(f"  - {msg}", file=sys.stderr)
        print("Run `python3 scripts/sync_version.py` to sync all mirrors.", file=sys.stderr)
        return 1
    print(f"PASS: all {len(by_file)} version mirrors match VERSION ({ver})")
    return 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Check or sync TileCert version from VERSION.")
    ap.add_argument("--check", action="store_true", help="Exit non-zero if any mirror differs from VERSION")
    ap.add_argument("--set", dest="set_ver", default=None, help="Set VERSION to X.Y.Z and sync all mirrors")
    args = ap.parse_args(argv)

    if args.set_ver is not None:
        new_ver = args.set_ver.strip().lstrip("v")
        if not SEMVER_RE.match(new_ver):
            raise SystemExit(f"ERROR: invalid semver {args.set_ver!r}")
        VERSION_FILE.write_text(new_ver + "\n", encoding="utf-8")
        return check_or_sync(new_ver, write=True)

    ver = read_canonical_version()
    return check_or_sync(ver, write=not args.check)


if __name__ == "__main__":
    raise SystemExit(main())
