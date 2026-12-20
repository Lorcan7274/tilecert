"""Locate and invoke the native `tilecert-lean` verification binary."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple


def _resolve_repo_root() -> str:
    here = Path(__file__).resolve().parent
    for cand in (here.parent, here.parent.parent, here.parent.parent.parent):
        if (cand / "lakefile.toml").is_file() or (cand / ".lake").is_dir():
            return str(cand)
    return str(here.parent.parent)


REPO_ROOT = _resolve_repo_root()
BUNDLED_LEAN_CLI = os.path.join(os.path.dirname(os.path.abspath(__file__)), "bin", "tilecert-lean")
LEAN_CLI = os.path.join(REPO_ROOT, ".lake", "build", "bin", "tilecert-lean")


def available_cpus() -> int:
    """Return usable CPU count respecting Linux affinity masks / cgroups (`taskset`, Docker, CI)."""
    try:
        aff = os.sched_getaffinity(0)
        if aff:
            return max(1, len(aff))
    except (AttributeError, OSError):
        pass
    return max(1, os.cpu_count() or 4)


def _is_executable_file(path: Optional[str]) -> bool:
    return bool(path and os.path.isfile(path) and os.access(path, os.X_OK))


def _lean_cli_missing_msg() -> str:
    return (
        f"ERROR: `tilecert-lean` executable not found (checked TILECERT_LEAN_CLI, {BUNDLED_LEAN_CLI}, {LEAN_CLI}, and PATH). "
        "Install a prebuilt wheel (`pip install tilecert`), download a release tarball from "
        "https://github.com/djsaunde/tilecert/releases, or build from source with `LEAN_NUM_THREADS=2 lake build`."
    )


def _find_lean_cli() -> Optional[str]:
    env_cli = os.environ.get("TILECERT_LEAN_CLI")
    if _is_executable_file(env_cli):
        return env_cli
    if _is_executable_file(BUNDLED_LEAN_CLI):
        return BUNDLED_LEAN_CLI
    if _is_executable_file(LEAN_CLI):
        return LEAN_CLI
    found = shutil.which("tilecert-lean")
    if _is_executable_file(found):
        try:
            if sys.argv and os.path.realpath(found) == os.path.realpath(sys.argv[0]):
                return None
        except OSError:
            pass
        return found
    return None


def main_lean_proxy(argv: Optional[List[str]] = None) -> int:
    """Console-script proxy so `pip install tilecert` also exposes `tilecert-lean` directly."""
    cli = _find_lean_cli()
    if not cli:
        print(_lean_cli_missing_msg(), file=sys.stderr)
        return 2
    args = sys.argv[1:] if argv is None else list(argv)
    if argv is None:
        os.execv(cli, [cli, *args])
    proc = subprocess.run([cli, *args], check=False)
    return proc.returncode


def _split_eq_flags(args: List[str]) -> List[str]:
    out: List[str] = []
    for a in args:
        if a.startswith("--") and "=" in a:
            k, v = a.split("=", 1)
            out.extend([k, v])
        else:
            out.append(a)
    return out


def _delegate_lean(subcmd: str, rest: List[str]) -> int:
    cli = _find_lean_cli()
    if not cli:
        print(_lean_cli_missing_msg(), file=sys.stderr)
        return 2
    return subprocess.run([cli, subcmd] + _split_eq_flags(rest)).returncode



def _run_lean_audit(
    lean_cli: str,
    subcmd: str,
    artifact_path: str,
    arch: Optional[str],
    suggest_fix: bool,
    hot_only: bool,
    strict: bool,
    assumes: List[str],
    cert_path: Optional[str],
    want_sarif: bool,
    first_party_only: bool = False,
    check_global: bool = False,
    check_overflow: bool = True,
    lint: bool = False,
    threads: Optional[int] = None,
) -> Tuple[int, Optional[Dict[str, Any]], Optional[Dict[str, Any]], str]:
    def build_flags(with_cert: bool) -> List[str]:
        fl: List[str] = [artifact_path]
        if arch and arch != "auto":
            fl += ["--arch", arch]
        if suggest_fix:
            fl.append("--suggest-fix")
        if hot_only and subcmd in ("audit-ptx", "audit-amdgpu", "audit-sass"):
            fl.append("--hot-only")
        if first_party_only and subcmd in ("audit-ptx", "audit-amdgpu", "audit-sass"):
            fl.append("--first-party-only")
        if check_global and subcmd in ("audit-ptx", "audit-amdgpu", "audit-sass"):
            fl.append("--check-global")
        if not check_overflow and subcmd in ("audit-ptx", "audit-sass", "audit-amdgpu", "audit-ttgir"):
            fl.append("--no-check-overflow")
        if lint and subcmd in ("audit-ptx", "audit-amdgpu", "audit-sass"):
            fl.append("--lint")
        if strict and subcmd in ("audit-ptx", "audit-amdgpu", "audit-sass"):
            fl.append("--strict")
        if subcmd in ("audit-ptx", "audit-amdgpu"):
            for a in assumes:
                fl += ["--assume", a]
        if threads and threads > 0 and subcmd in ("audit-ptx", "audit-amdgpu", "audit-sass"):
            fl += ["--threads", str(threads)]
        if with_cert and cert_path:
            fl += ["--emit-cert", cert_path]
        return fl

    sarif_tmp: Optional[str] = None
    if want_sarif:
        fd, sarif_tmp = tempfile.mkstemp(prefix="tilecert_sarif_", suffix=".sarif")
        os.close(fd)
    try:
        cmd = [lean_cli, subcmd] + build_flags(True) + ["--json"]
        if sarif_tmp is not None:
            cmd += ["--sarif-out", sarif_tmp]
        r_json = subprocess.run(cmd, text=True, capture_output=True)
        # Backward-compat fallback if an external older `tilecert-lean` rejects `--sarif-out`
        used_single_pass = sarif_tmp is not None
        if used_single_pass and r_json.returncode == 2 and "unknown flag '--sarif-out'" in r_json.stderr:
            used_single_pass = False
            r_json = subprocess.run([lean_cli, subcmd] + build_flags(True) + ["--json"], text=True, capture_output=True)
        j_obj: Optional[Dict[str, Any]] = None
        if r_json.stdout.strip().startswith("{"):
            try:
                j_obj = json.loads(r_json.stdout)
            except json.JSONDecodeError:
                j_obj = None

        s_obj: Optional[Dict[str, Any]] = None
        if want_sarif and j_obj is not None:
            if used_single_pass and sarif_tmp and os.path.isfile(sarif_tmp):
                try:
                    raw_s = Path(sarif_tmp).read_text(encoding="utf-8")
                    if raw_s.strip().startswith("{"):
                        s_obj = json.loads(raw_s)
                except (OSError, json.JSONDecodeError):
                    s_obj = None
            else:
                r_sarif = subprocess.run([lean_cli, subcmd] + build_flags(False) + ["--format", "sarif"], text=True, capture_output=True)
                if r_sarif.stdout.strip().startswith("{"):
                    try:
                        s_obj = json.loads(r_sarif.stdout)
                    except json.JSONDecodeError:
                        s_obj = None
        return r_json.returncode, j_obj, s_obj, r_json.stderr.strip()
    finally:
        if sarif_tmp:
            try:
                os.unlink(sarif_tmp)
            except OSError:
                pass
